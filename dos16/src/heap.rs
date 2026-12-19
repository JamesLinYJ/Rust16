//! Coalescing free-list near-memory heap allocator implementing [`core::alloc::GlobalAlloc`].
//!
//! [`DosAllocator`] manages the free heap region with:
//! - Address-ordered immediate forward/backward coalescing and in-place `realloc`.
//! - A 16-byte stack-canary guard band (`0xA55A` × 8) immediately above the heap ceiling.
//! - A dynamic live-`SP`/`ESP` watermark guard on every allocation so the heap can
//!   never encroach on the live stack (`alloc_end <= min(heap_end, live_sp - STACK_GUARD_BYTES)`).
//! - A zero-allocation, re-entrancy-safe emergency OOM/stack-overflow abort path writing
//!   directly to DOS stderr (handle 2) and terminating cleanly with exit code `101`.

use crate::raw;
use core::alloc::{GlobalAlloc, Layout};
use core::cell::UnsafeCell;
use core::mem::{align_of, size_of};
use core::ptr;

/// Default stack headroom (bytes) reserved below `SP`/`stack_top` on 16-bit DOS.
pub const DEFAULT_STACK_RESERVE: u16 = 6144;

/// Minimum live distance (bytes) enforced between the top of any heap allocation
/// and the live CPU stack pointer (`SP` on 16-bit, `ESP` on 32-bit).
pub const STACK_GUARD_BYTES: usize = 2048;

/// Length in bytes of the stack-heap guard canary band.
pub const CANARY_LEN: usize = 16;

/// 16-bit little-endian canary pattern (`0xA55A`) tiled across [`CANARY_LEN`] bytes.
pub const CANARY_WORD: u16 = 0xA55A;

/// Byte pattern written to the 16-byte guard band between the heap ceiling and stack.
pub const CANARY_BYTES: [u8; CANARY_LEN] = [
    0x5A, 0xA5, 0x5A, 0xA5, 0x5A, 0xA5, 0x5A, 0xA5, 0x5A, 0xA5, 0x5A, 0xA5, 0x5A, 0xA5, 0x5A, 0xA5,
];

/// Header placed immediately before every returned allocation (`user_ptr - size_of::<AllocHeader>()`).
///
/// Storing `(block_start, block_size)` directly before `user_ptr` allows `dealloc`
/// and `realloc` to recover exact block boundaries for any requested alignment with
/// only 4 bytes of overhead on 16-bit DOS (8 bytes on 32-bit PM).
#[repr(C)]
#[derive(Clone, Copy)]
struct AllocHeader {
    block_start: usize,
    block_size: usize,
}

/// Intrusive node stored at the start of every free block (address-sorted singly-linked list).
#[repr(C)]
struct FreeNode {
    size: usize,
    next: *mut FreeNode,
}

const NODE_ALIGN: usize = align_of::<FreeNode>();
const HDR_SIZE: usize = size_of::<AllocHeader>();
const HDR_ALIGN: usize = align_of::<AllocHeader>();
const MIN_BLOCK_SIZE: usize = if size_of::<FreeNode>() > HDR_SIZE {
    size_of::<FreeNode>()
} else {
    HDR_SIZE
};

#[inline]
const fn align_up(addr: usize, align: usize) -> Option<usize> {
    let mask = align.wrapping_sub(1);
    match addr.checked_add(mask) {
        Some(v) => Some(v & !mask),
        None => None,
    }
}

#[inline]
const fn align_down(addr: usize, align: usize) -> usize {
    addr & !align.wrapping_sub(1)
}

/// Snapshot of [`FreeListHeap`] utilization and fragmentation.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct HeapStats {
    pub total_bytes: usize,
    pub used_bytes: usize,
    pub free_bytes: usize,
    pub free_blocks: usize,
}

/// Address-sorted coalescing free-list heap allocator with optional canary guard band
/// and dynamic upper-bound enforcement.
pub struct FreeListHeap {
    head: *mut FreeNode,
    heap_start: usize,
    heap_end: usize,
    canary_addr: usize,
    total_bytes: usize,
    used_bytes: usize,
    initialized: bool,
}

impl FreeListHeap {
    /// Construct an empty, uninitialized heap.
    pub const fn empty() -> Self {
        Self {
            head: ptr::null_mut(),
            heap_start: 0,
            heap_end: 0,
            canary_addr: 0,
            total_bytes: 0,
            used_bytes: 0,
            initialized: false,
        }
    }

    /// Initialize the heap over the contiguous memory region `[start .. start + size)`.
    ///
    /// # Safety
    /// Caller must ensure `[start .. start + size)` is valid, writable, non-aliased
    /// memory that lives for the lifetime of all allocations from this heap.
    pub unsafe fn init(&mut self, start: usize, size: usize) {
        self.head = ptr::null_mut();
        self.heap_start = 0;
        self.heap_end = 0;
        self.canary_addr = 0;
        self.total_bytes = 0;
        self.used_bytes = 0;
        self.initialized = true;

        let Some(aligned_start) = align_up(start, NODE_ALIGN) else {
            return;
        };
        let Some(raw_end) = start.checked_add(size) else {
            return;
        };
        let aligned_end = align_down(raw_end, NODE_ALIGN);
        if aligned_end <= aligned_start {
            return;
        }
        let usable = aligned_end - aligned_start;
        if usable < MIN_BLOCK_SIZE {
            return;
        }
        let node = aligned_start as *mut FreeNode;
        unsafe {
            ptr::write(
                node,
                FreeNode {
                    size: usable,
                    next: ptr::null_mut(),
                },
            );
        }
        self.head = node;
        self.heap_start = aligned_start;
        self.heap_end = aligned_end;
        self.total_bytes = usable;
    }

    /// Initialize the heap over `[start .. start + size)`, reserving the top
    /// [`CANARY_LEN`] bytes as a `0xA55A` stack-overflow guard band.
    ///
    /// # Safety
    /// Caller must ensure `[start .. start + size)` is valid, writable, non-aliased
    /// memory that lives for the lifetime of all allocations from this heap.
    pub unsafe fn init_with_canary(&mut self, start: usize, size: usize) {
        self.head = ptr::null_mut();
        self.heap_start = 0;
        self.heap_end = 0;
        self.canary_addr = 0;
        self.total_bytes = 0;
        self.used_bytes = 0;
        self.initialized = true;

        let Some(aligned_start) = align_up(start, NODE_ALIGN) else {
            return;
        };
        let Some(raw_end) = start.checked_add(size) else {
            return;
        };
        let aligned_end = align_down(raw_end, NODE_ALIGN);
        if aligned_end <= aligned_start {
            return;
        }
        let total = aligned_end - aligned_start;
        if total < CANARY_LEN + MIN_BLOCK_SIZE {
            return;
        }
        let canary_at = aligned_end - CANARY_LEN;
        let usable = canary_at - aligned_start;
        unsafe {
            let mut i = 0usize;
            while i < CANARY_LEN {
                ptr::write_volatile((canary_at + i) as *mut u8, CANARY_BYTES[i]);
                i += 1;
            }
            let node = aligned_start as *mut FreeNode;
            ptr::write(
                node,
                FreeNode {
                    size: usable,
                    next: ptr::null_mut(),
                },
            );
            self.head = node;
        }
        self.heap_start = aligned_start;
        self.heap_end = canary_at;
        self.canary_addr = canary_at;
        self.total_bytes = usable;
    }

    /// Returns `true` once [`Self::init`] or [`Self::init_with_canary`] has been called.
    #[inline]
    pub const fn is_initialized(&self) -> bool {
        self.initialized
    }

    /// Lower bound of the managed heap region.
    #[inline]
    pub const fn heap_start(&self) -> usize {
        self.heap_start
    }

    /// Exclusive upper bound of the managed heap region (below the canary band if present).
    #[inline]
    pub const fn heap_end(&self) -> usize {
        self.heap_end
    }

    /// Address of the 16-byte stack canary band, or `0` if initialized without a canary.
    #[inline]
    pub const fn canary_addr(&self) -> usize {
        self.canary_addr
    }

    /// Verify that all 16 bytes of the stack-overflow guard canary remain intact.
    #[inline]
    pub fn check_canary(&self) -> bool {
        if self.canary_addr == 0 {
            return true;
        }
        let mut i = 0usize;
        while i < CANARY_LEN {
            let b = unsafe { ptr::read_volatile((self.canary_addr + i) as *const u8) };
            if b != CANARY_BYTES[i] {
                return false;
            }
            i += 1;
        }
        true
    }

    /// Inspect current heap usage and free-block count.
    pub fn stats(&self) -> HeapStats {
        let mut free_bytes = 0usize;
        let mut free_blocks = 0usize;
        let mut cur = self.head;
        while !cur.is_null() {
            unsafe {
                free_bytes += (*cur).size;
                free_blocks += 1;
                cur = (*cur).next;
            }
        }
        HeapStats {
            total_bytes: self.total_bytes,
            used_bytes: self.used_bytes,
            free_bytes,
            free_blocks,
        }
    }

    /// Allocate memory satisfying `layout`, returning null on OOM.
    #[inline]
    pub fn alloc(&mut self, layout: Layout) -> *mut u8 {
        self.alloc_bounded(layout, usize::MAX)
    }

    /// Allocate memory satisfying `layout` while enforcing `block_end <= max_end`.
    ///
    /// Used by [`DosAllocator`] to enforce a live-`SP` watermark guard so heap blocks
    /// can never encroach on the active stack even during deep call chains.
    pub fn alloc_bounded(&mut self, layout: Layout, max_end: usize) -> *mut u8 {
        if layout.size() == 0 {
            return layout.align() as *mut u8;
        }
        let req_align = layout.align().max(HDR_ALIGN).max(NODE_ALIGN);
        let mut prev: *mut FreeNode = ptr::null_mut();
        let mut cur = self.head;

        while !cur.is_null() {
            let node_addr = cur as usize;
            let node_size = unsafe { (*cur).size };
            let Some(node_end) = node_addr.checked_add(node_size) else {
                prev = cur;
                cur = unsafe { (*cur).next };
                continue;
            };
            let next = unsafe { (*cur).next };

            let Some(min_user) = node_addr.checked_add(HDR_SIZE) else {
                prev = cur;
                cur = next;
                continue;
            };
            let Some(user_addr) = align_up(min_user, req_align) else {
                prev = cur;
                cur = next;
                continue;
            };
            let Some(raw_end) = user_addr.checked_add(layout.size()) else {
                prev = cur;
                cur = next;
                continue;
            };
            let Some(mut alloc_end) = align_up(raw_end, NODE_ALIGN) else {
                prev = cur;
                cur = next;
                continue;
            };

            let hdr_addr = user_addr - HDR_SIZE;
            let prefix_len = hdr_addr - node_addr;

            // Split off a prefix free block when large enough for a FreeNode.
            let (block_start, has_prefix) = if prefix_len >= MIN_BLOCK_SIZE {
                (hdr_addr, true)
            } else {
                (node_addr, false)
            };

            if alloc_end - block_start < MIN_BLOCK_SIZE {
                let Some(min_end) = block_start.checked_add(MIN_BLOCK_SIZE) else {
                    prev = cur;
                    cur = next;
                    continue;
                };
                alloc_end = min_end;
            }
            if alloc_end > node_end || alloc_end > max_end {
                prev = cur;
                cur = next;
                continue;
            }

            // Split off a suffix free block when large enough for a FreeNode.
            // Never absorb a tiny suffix if doing so would cross `max_end`.
            let suffix_len = node_end - alloc_end;
            let (block_end, suffix_node) = if suffix_len >= MIN_BLOCK_SIZE {
                let snode = alloc_end as *mut FreeNode;
                unsafe {
                    ptr::write(
                        snode,
                        FreeNode {
                            size: suffix_len,
                            next,
                        },
                    );
                }
                (alloc_end, snode)
            } else if node_end <= max_end {
                (node_end, next)
            } else {
                prev = cur;
                cur = next;
                continue;
            };

            if has_prefix {
                // Keep `cur` in place with shrunk prefix size pointing to `suffix_node`.
                unsafe {
                    (*cur).size = prefix_len;
                    (*cur).next = suffix_node;
                }
            } else if prev.is_null() {
                self.head = suffix_node;
            } else {
                unsafe {
                    (*prev).next = suffix_node;
                }
            }

            let block_size = block_end - block_start;
            unsafe {
                ptr::write(
                    hdr_addr as *mut AllocHeader,
                    AllocHeader {
                        block_start,
                        block_size,
                    },
                );
            }
            self.used_bytes += block_size;
            return user_addr as *mut u8;
        }

        ptr::null_mut()
    }

    /// Deallocate `ptr` previously returned by [`Self::alloc`] or [`Self::realloc`],
    /// immediately coalescing adjacent free blocks.
    ///
    /// # Safety
    /// `ptr` must be a live allocation from this heap with matching `layout`.
    pub unsafe fn dealloc(&mut self, ptr: *mut u8, layout: Layout) {
        if layout.size() == 0 || ptr.is_null() {
            return;
        }
        let hdr_addr = (ptr as usize) - HDR_SIZE;
        let hdr = unsafe { ptr::read(hdr_addr as *const AllocHeader) };
        self.used_bytes = self.used_bytes.saturating_sub(hdr.block_size);
        unsafe { self.insert_free(hdr.block_start, hdr.block_size) };
    }

    /// Resize `ptr` to `new_size`, growing or shrinking in place whenever possible.
    ///
    /// # Safety
    /// `ptr` must be a live allocation from this heap with matching `old_layout`.
    #[inline]
    pub unsafe fn realloc(&mut self, ptr: *mut u8, old_layout: Layout, new_size: usize) -> *mut u8 {
        unsafe { self.realloc_bounded(ptr, old_layout, new_size, usize::MAX) }
    }

    /// Resize `ptr` to `new_size` while enforcing `block_end <= max_end`.
    ///
    /// # Safety
    /// `ptr` must be a live allocation from this heap with matching `old_layout`.
    pub unsafe fn realloc_bounded(
        &mut self,
        ptr: *mut u8,
        old_layout: Layout,
        new_size: usize,
        max_end: usize,
    ) -> *mut u8 {
        if old_layout.size() == 0 {
            let Ok(new_layout) = Layout::from_size_align(new_size, old_layout.align()) else {
                return ptr::null_mut();
            };
            return self.alloc_bounded(new_layout, max_end);
        }
        if new_size == 0 {
            unsafe { self.dealloc(ptr, old_layout) };
            return old_layout.align() as *mut u8;
        }
        let Ok(new_layout) = Layout::from_size_align(new_size, old_layout.align()) else {
            return ptr::null_mut();
        };
        if ptr.is_null() {
            return self.alloc_bounded(new_layout, max_end);
        }

        let user_addr = ptr as usize;
        let hdr_addr = user_addr - HDR_SIZE;
        let mut hdr = unsafe { ptr::read(hdr_addr as *const AllocHeader) };
        let Some(block_end) = hdr.block_start.checked_add(hdr.block_size) else {
            return ptr::null_mut();
        };
        let current_cap = block_end - user_addr;

        // Fast path 1: already fits (and optionally split excess tail back to free list).
        if new_size <= current_cap {
            if let Some(raw_end) = user_addr.checked_add(new_size)
                && let Some(mut desired_end) = align_up(raw_end, NODE_ALIGN)
            {
                if desired_end - hdr.block_start < MIN_BLOCK_SIZE {
                    desired_end = hdr.block_start + MIN_BLOCK_SIZE;
                }
                if desired_end < block_end && block_end - desired_end >= MIN_BLOCK_SIZE {
                    let freed = block_end - desired_end;
                    hdr.block_size -= freed;
                    unsafe {
                        ptr::write(hdr_addr as *mut AllocHeader, hdr);
                        self.used_bytes = self.used_bytes.saturating_sub(freed);
                        self.insert_free(desired_end, freed);
                    }
                }
            }
            return ptr;
        }

        // Fast path 2: absorb immediately following free block in place (respecting `max_end`).
        if let Some(raw_end) = user_addr.checked_add(new_size)
            && let Some(desired_end) = align_up(raw_end, NODE_ALIGN)
            && desired_end <= max_end
        {
            let mut prev: *mut FreeNode = ptr::null_mut();
            let mut cur = self.head;
            while !cur.is_null() && (cur as usize) < block_end {
                prev = cur;
                cur = unsafe { (*cur).next };
            }
            if !cur.is_null() && (cur as usize) == block_end {
                let next_size = unsafe { (*cur).size };
                let next_next = unsafe { (*cur).next };
                if let Some(combined_end) = block_end.checked_add(next_size)
                    && combined_end >= desired_end
                {
                    let rem = combined_end - desired_end;
                    let can_expand = if rem >= MIN_BLOCK_SIZE {
                        Some((desired_end, true))
                    } else if combined_end <= max_end {
                        Some((combined_end, false))
                    } else {
                        None
                    };
                    if let Some((new_end, split_rem)) = can_expand {
                        let replacement = if split_rem {
                            let snode = desired_end as *mut FreeNode;
                            unsafe {
                                ptr::write(
                                    snode,
                                    FreeNode {
                                        size: rem,
                                        next: next_next,
                                    },
                                );
                            }
                            snode
                        } else {
                            next_next
                        };
                        if prev.is_null() {
                            self.head = replacement;
                        } else {
                            unsafe {
                                (*prev).next = replacement;
                            }
                        }
                        let added = new_end - block_end;
                        hdr.block_size += added;
                        self.used_bytes += added;
                        unsafe {
                            ptr::write(hdr_addr as *mut AllocHeader, hdr);
                        }
                        return ptr;
                    }
                }
            }
        }

        // Fallback: allocate new block within `max_end`, copy prefix, free old block.
        let new_ptr = self.alloc_bounded(new_layout, max_end);
        if new_ptr.is_null() {
            return ptr::null_mut();
        }
        let copy_len = old_layout.size().min(new_size);
        unsafe {
            ptr::copy_nonoverlapping(ptr, new_ptr, copy_len);
            self.dealloc(ptr, old_layout);
        }
        new_ptr
    }

    unsafe fn insert_free(&mut self, start: usize, size: usize) {
        let mut prev: *mut FreeNode = ptr::null_mut();
        let mut cur = self.head;
        while !cur.is_null() && (cur as usize) < start {
            prev = cur;
            cur = unsafe { (*cur).next };
        }

        let merged_start = start;
        let mut merged_size = size;
        let mut merged_next = cur;

        // Forward coalesce with `cur` if contiguous.
        if !cur.is_null() && merged_start.checked_add(merged_size) == Some(cur as usize) {
            unsafe {
                merged_size += (*cur).size;
                merged_next = (*cur).next;
            }
        }

        // Backward coalesce with `prev` if contiguous.
        if !prev.is_null()
            && (prev as usize).checked_add(unsafe { (*prev).size }) == Some(merged_start)
        {
            unsafe {
                (*prev).size += merged_size;
                (*prev).next = merged_next;
            }
            return;
        }

        let node = merged_start as *mut FreeNode;
        unsafe {
            ptr::write(
                node,
                FreeNode {
                    size: merged_size,
                    next: merged_next,
                },
            );
        }
        if prev.is_null() {
            self.head = node;
        } else {
            unsafe {
                (*prev).next = node;
            }
        }
    }
}

/// Global allocator for 16-bit real-mode and 32-bit protected-mode DOS programs.
///
/// Enforces a 16-byte stack-overflow guard canary above the heap ceiling and a
/// dynamic live-`SP`/`ESP` watermark check on every allocation so heavy memory
/// pressure can never corrupt the stack or freeze DOS.
pub struct DosAllocator {
    heap: UnsafeCell<FreeListHeap>,
    stack_reserve: u16,
}

// DOS execution is single-threaded.
unsafe impl Sync for DosAllocator {}

impl DosAllocator {
    /// Create a new [`DosAllocator`] reserving [`DEFAULT_STACK_RESERVE`] bytes for the stack.
    pub const fn new() -> Self {
        Self::new_with_stack_reserve(DEFAULT_STACK_RESERVE)
    }

    /// Create a new [`DosAllocator`] with a custom stack reserve (in bytes).
    pub const fn new_with_stack_reserve(stack_reserve: u16) -> Self {
        Self {
            heap: UnsafeCell::new(FreeListHeap::empty()),
            stack_reserve,
        }
    }

    #[inline]
    unsafe fn with_heap<R>(&self, f: impl FnOnce(&mut FreeListHeap) -> R) -> R {
        let heap = unsafe { &mut *self.heap.get() };
        if !heap.is_initialized() {
            let (start, ceiling) = raw::heap_bounds(self.stack_reserve);
            let size = ceiling.saturating_sub(start);
            unsafe { heap.init_with_canary(start, size) };
        }
        f(heap)
    }

    #[inline]
    fn live_limit(heap: &FreeListHeap) -> usize {
        let sp = raw::stack_ptr_usize();
        sp.saturating_sub(STACK_GUARD_BYTES).min(heap.heap_end())
    }

    /// Return current [`HeapStats`] (initializes the heap if not yet initialized).
    pub fn stats(&self) -> HeapStats {
        unsafe { self.with_heap(|h| h.stats()) }
    }

    /// Return the exclusive upper address of the managed heap (below the canary band).
    pub fn heap_end(&self) -> usize {
        unsafe { self.with_heap(|h| h.heap_end()) }
    }

    /// Verify that the stack-overflow guard canary above the heap is intact.
    pub fn canary_intact(&self) -> bool {
        unsafe { self.with_heap(|h| h.check_canary()) }
    }
}

impl Default for DosAllocator {
    fn default() -> Self {
        Self::new()
    }
}

unsafe impl GlobalAlloc for DosAllocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        unsafe {
            self.with_heap(|h| {
                if !h.check_canary() {
                    emergency_abort(b"FATAL: stack overflow (heap canary corrupted)\r\n");
                }
                let limit = Self::live_limit(h);
                h.alloc_bounded(layout, limit)
            })
        }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe {
            self.with_heap(|h| {
                if !h.check_canary() {
                    emergency_abort(b"FATAL: stack overflow (heap canary corrupted)\r\n");
                }
                h.dealloc(ptr, layout);
            });
        }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        unsafe {
            self.with_heap(|h| {
                if !h.check_canary() {
                    emergency_abort(b"FATAL: stack overflow (heap canary corrupted)\r\n");
                }
                let limit = Self::live_limit(h);
                h.realloc_bounded(ptr, layout, new_size, limit)
            })
        }
    }
}

/// Write a static message directly to DOS stderr (handle 2) with **zero heap allocation**
/// and **zero `core::fmt`** overhead, release all tracked XMS/EMS handles, and terminate
/// immediately with exit code `101`.
#[inline(never)]
pub fn emergency_abort(msg: &[u8]) -> ! {
    crate::extmem::release_all_handles();
    if !msg.is_empty() {
        unsafe {
            let _ = raw::write_handle_raw_slice(crate::io::STDERR_HANDLE, msg);
        }
    }
    raw::exit(101)
}

/// Format an unsigned integer in decimal into `buf` without `core::fmt` or heap allocation.
pub(crate) fn push_usize_dec(buf: &mut [u8], pos: &mut usize, mut val: usize) {
    let mut digits = [0u8; 20];
    let mut n = 0usize;
    if val == 0 {
        digits[0] = b'0';
        n = 1;
    } else {
        while val > 0 && n < digits.len() {
            digits[n] = b'0' + (val % 10) as u8;
            val /= 10;
            n += 1;
        }
    }
    while n > 0 && *pos < buf.len() {
        n -= 1;
        buf[*pos] = digits[n];
        *pos += 1;
    }
}

/// Format an OOM diagnostic into a stack buffer (zero heap allocation, zero `core::fmt`),
/// write it directly to DOS stderr (handle 2), and terminate cleanly with exit code `101`.
pub fn oom_abort(size: usize, align: usize) -> ! {
    let mut buf = [0u8; 80];
    let mut pos = 0usize;
    let push_bytes = |dst: &mut [u8], p: &mut usize, src: &[u8]| {
        let mut i = 0usize;
        while i < src.len() && *p < dst.len() {
            dst[*p] = src[i];
            *p += 1;
            i += 1;
        }
    };
    push_bytes(&mut buf, &mut pos, b"OOM: failed to allocate ");
    push_usize_dec(&mut buf, &mut pos, size);
    push_bytes(&mut buf, &mut pos, b" bytes (align ");
    push_usize_dec(&mut buf, &mut pos, align);
    push_bytes(&mut buf, &mut pos, b")\r\n");
    emergency_abort(&buf[..pos])
}

/// Query utilization statistics of `dos16`'s built-in global allocator
/// (available when the `alloc` Cargo feature is enabled).
#[cfg(all(feature = "alloc", not(test)))]
#[inline]
pub fn stats() -> HeapStats {
    crate::global_heap_stats()
}

/// Verify that `dos16`'s built-in global allocator stack-overflow guard canary is intact
/// (available when the `alloc` Cargo feature is enabled).
#[cfg(all(feature = "alloc", not(test)))]
#[inline]
pub fn canary_intact() -> bool {
    crate::global_heap_canary_intact()
}

/// Register [`DosAllocator`] as the crate's `#[global_allocator]`.
///
/// Use `dos16::enable_alloc!()` for the default 6 KiB stack reserve, or
/// `dos16::enable_alloc!(8192)` to specify a custom stack reserve in bytes.
/// Note: when `dos16`'s `alloc` Cargo feature is enabled, `dos16` already registers
/// a `#[global_allocator]` automatically.
#[macro_export]
macro_rules! enable_alloc {
    () => {
        #[global_allocator]
        static __DOS16_GLOBAL_ALLOC: $crate::heap::DosAllocator = $crate::heap::DosAllocator::new();
    };
    ($reserve:expr) => {
        #[global_allocator]
        static __DOS16_GLOBAL_ALLOC: $crate::heap::DosAllocator =
            $crate::heap::DosAllocator::new_with_stack_reserve($reserve);
    };
}
