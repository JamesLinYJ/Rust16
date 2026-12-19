//! Real-mode far pointers, OS-reserve-bounded DOS conventional memory blocks
//! (`INT 21h/48h–4Ah`), a managed [`DosPool`], system memory diagnostics,
//! and a lightweight near bump arena allocator (`NearArena`).

pub use crate::extmem::{
    EMS_PAGE_SIZE, EMS_RESERVE_PAGES, EmsBlock, EmsInfo, ExtMem, ExtMemBackend, ExtMemError,
    ExtMemProbe, XMS_RESERVE_KB, XmsBlock, XmsInfo,
};
pub use crate::io::DosError;
use crate::raw::{self, Regs16};

/// Default conventional DOS memory reserved for DOS/`COMMAND.COM` headroom:
/// `1024` paragraphs = `16 KiB` (`16384` bytes).
///
/// [`DosBlock::alloc_capped`] and [`DosPool`] always refuse allocations that would
/// reduce largest free conventional memory below the configured reserve, so even
/// saturating 100% of safe 640 KB memory never starves or freezes DOS.
pub const SYSTEM_RESERVE_PARAS: u16 = 1024;

/// Size in paragraphs (16 bytes) of a DOS Memory Control Block (MCB) header
/// consumed whenever `INT 21h/48h` splits a free conventional memory block.
pub const DOS_MCB_HEADER_PARAS: u16 = 1;

/// Query the largest contiguous free conventional DOS memory block in 16-byte
/// paragraphs (`INT 21h/48h` with `BX = 0xFFFF`).
pub fn free_conventional_paras() -> u16 {
    let mut regs = Regs16::new();
    regs.ax = 0x4800;
    regs.bx = u16::MAX;
    unsafe { raw::int21(&mut regs) };
    if regs.carry() {
        regs.bx
    } else {
        // Hypothetical >1 MiB conventional RAM: immediately release the probe block.
        let mut free_regs = Regs16::new();
        free_regs.ax = 0x4900;
        free_regs.es = regs.ax;
        unsafe { raw::int21(&mut free_regs) };
        u16::MAX
    }
}

/// Compute the maximum paragraph allocation allowed from `avail_paras` while
/// strictly preserving at least `reserve_paras` free paragraphs for DOS.
#[inline]
pub const fn max_capped_alloc_paras(avail_paras: u16, reserve_paras: u16) -> u16 {
    avail_paras.saturating_sub(reserve_paras)
}

/// Return `true` iff requesting `req_paras` paragraphs from `avail_paras` free
/// paragraphs is non-zero and leaves at least `reserve_paras` free for DOS.
#[inline]
pub const fn capped_alloc_allowed(avail_paras: u16, req_paras: u16, reserve_paras: u16) -> bool {
    req_paras > 0 && req_paras <= max_capped_alloc_paras(avail_paras, reserve_paras)
}

/// Snapshot of process heap, stack headroom, conventional DOS memory, and XMS memory.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SystemMemoryInfo {
    /// Total managed near/flat heap capacity in bytes (`0` if `alloc` feature is disabled).
    pub heap_total_bytes: usize,
    /// Currently allocated heap bytes.
    pub heap_used_bytes: usize,
    /// Currently free heap bytes.
    pub heap_free_bytes: usize,
    /// Live CPU stack pointer (`SP` in RM16, `ESP` in PM32).
    pub live_sp: usize,
    /// Exclusive upper bound of the managed heap (`0` if `alloc` is disabled).
    pub heap_end: usize,
    /// Current live distance in bytes between the managed heap ceiling and `live_sp`.
    pub stack_headroom_bytes: usize,
    /// `true` iff the 16-byte `0xA55A` stack-overflow guard canary above the heap is intact.
    pub canary_intact: bool,
    /// Largest contiguous free conventional DOS block in 16-byte paragraphs.
    pub conv_free_paras: u16,
    /// Largest contiguous free conventional DOS block in KiB (`conv_free_paras / 64`).
    pub conv_free_kb: u32,
    /// XMS extended memory allocated to this process in KiB (`0` in RM16).
    pub xms_kb: u32,
    /// `true` if executing in 32-bit protected mode (`PM32`), `false` in RM16.
    pub is_pm32: bool,
}

/// Query a live snapshot of heap, stack headroom, stack canary, conventional RAM,
/// and XMS memory availability.
pub fn system_memory_info() -> SystemMemoryInfo {
    let conv_free_paras = free_conventional_paras();
    let live_sp = raw::stack_ptr_usize();
    let xms_kb = raw::xms_kb();
    let is_pm32 = raw::is_pm32();

    #[cfg(all(feature = "alloc", not(test)))]
    let (heap_total_bytes, heap_used_bytes, heap_free_bytes, heap_end, canary_intact) = {
        let s = crate::global_heap_stats();
        (
            s.total_bytes,
            s.used_bytes,
            s.free_bytes,
            crate::global_heap_end(),
            crate::global_heap_canary_intact(),
        )
    };

    #[cfg(not(all(feature = "alloc", not(test))))]
    let (heap_total_bytes, heap_used_bytes, heap_free_bytes, heap_end, canary_intact) = (
        0usize,
        0usize,
        0usize,
        raw::heap_bounds(crate::heap::DEFAULT_STACK_RESERVE).0,
        true,
    );

    let stack_headroom_bytes = live_sp.saturating_sub(heap_end);

    SystemMemoryInfo {
        heap_total_bytes,
        heap_used_bytes,
        heap_free_bytes,
        live_sp,
        heap_end,
        stack_headroom_bytes,
        canary_intact,
        conv_free_paras,
        conv_free_kb: (conv_free_paras as u32) / 64,
        xms_kb,
        is_pm32,
    }
}

/// A 16:16 real-mode far address (`seg:off`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FarPtr {
    pub seg: u16,
    pub off: u16,
}

impl FarPtr {
    /// Color VGA/CGA 80×25 text framebuffer at `B800:0000`.
    pub const VGA_TEXT: Self = Self {
        seg: 0xB800,
        off: 0x0000,
    };

    /// Construct a far pointer from segment and offset.
    #[inline]
    pub const fn new(seg: u16, off: u16) -> Self {
        Self { seg, off }
    }

    /// Construct a far pointer referencing a near address in the current `DGROUP` (RM16).
    #[inline]
    pub fn from_near(ptr: *const u8) -> Self {
        Self {
            seg: raw::ds_seg(),
            off: ptr as usize as u16,
        }
    }

    /// Construct a far pointer referencing a mutable near address in `DGROUP` (RM16).
    #[inline]
    pub fn from_near_mut(ptr: *mut u8) -> Self {
        Self {
            seg: raw::ds_seg(),
            off: ptr as usize as u16,
        }
    }

    /// Advance the offset within the same 64 KiB segment (wrapping).
    #[inline]
    pub const fn add(self, bytes: u16) -> Self {
        Self {
            seg: self.seg,
            off: self.off.wrapping_add(bytes),
        }
    }

    /// Read one byte at `self`.
    ///
    /// # Safety
    /// Address must be readable in real mode.
    #[inline]
    pub unsafe fn peek8(self) -> u8 {
        unsafe { raw::far_peek8(self.seg, self.off) }
    }

    /// Write one byte at `self`.
    ///
    /// # Safety
    /// Address must be writable and safe to modify.
    #[inline]
    pub unsafe fn poke8(self, val: u8) {
        unsafe { raw::far_poke8(self.seg, self.off, val) }
    }

    /// Read one 16-bit little-endian word at `self`.
    ///
    /// # Safety
    /// Address must be readable in real mode.
    #[inline]
    pub unsafe fn peek16(self) -> u16 {
        unsafe { raw::far_peek16(self.seg, self.off) }
    }

    /// Write one 16-bit little-endian word at `self`.
    ///
    /// # Safety
    /// Address must be writable and safe to modify.
    #[inline]
    pub unsafe fn poke16(self, val: u16) {
        unsafe { raw::far_poke16(self.seg, self.off, val) }
    }

    /// Copy `dst.len()` bytes from real-mode `self` into the active address space
    /// (`DGROUP` in RM16, flat 32-bit XMS in PM32).
    ///
    /// # Safety
    /// Source range must be readable and must not overlap `dst`.
    #[inline]
    pub unsafe fn copy_to_near(self, dst: &mut [u8]) {
        unsafe { raw::rm_read(self.seg, self.off, dst) }
    }

    /// Copy `src.len()` bytes from the active address space (`DGROUP` in RM16,
    /// flat 32-bit XMS in PM32) to real-mode `self`.
    ///
    /// # Safety
    /// Destination range must be writable and must not overlap `src`.
    #[inline]
    pub unsafe fn copy_from_near(self, src: &[u8]) {
        unsafe { raw::rm_write(self.seg, self.off, src) }
    }

    /// Copy `len` bytes from `self` to `dst`.
    ///
    /// # Safety
    /// Ranges must be valid and non-overlapping.
    #[inline]
    pub unsafe fn copy_to_far(self, dst: FarPtr, len: u16) {
        unsafe { raw::far_copy(dst.seg, dst.off, self.seg, self.off, len) }
    }
}

/// An owned DOS conventional memory allocation (`INT 21h/48h`), freed automatically on drop (`49h`).
pub struct DosBlock {
    seg: u16,
    paragraphs: u16,
}

impl DosBlock {
    /// Allocate `paragraphs` (16-byte units) of DOS conventional memory (`INT 21h/48h`).
    pub fn alloc(paragraphs: u16) -> Result<Self, DosError> {
        if paragraphs == 0 {
            return Err(DosError::OUT_OF_MEMORY);
        }
        let mut regs = Regs16::new();
        regs.ax = 0x4800;
        regs.bx = paragraphs;
        unsafe { raw::int21(&mut regs) };
        if regs.carry() {
            Err(DosError(regs.ax))
        } else {
            Ok(Self {
                seg: regs.ax,
                paragraphs,
            })
        }
    }

    /// Allocate `paragraphs` of DOS conventional memory only if at least `reserve_paras`
    /// free paragraphs remain for DOS/`COMMAND.COM` after the allocation (accounting for
    /// DOS's 1-paragraph MCB split header whenever `reserve_paras > 0`).
    pub fn alloc_capped(paragraphs: u16, reserve_paras: u16) -> Result<Self, DosError> {
        let avail = free_conventional_paras();
        let effective_reserve = if reserve_paras > 0 {
            reserve_paras.saturating_add(DOS_MCB_HEADER_PARAS)
        } else {
            0
        };
        if !capped_alloc_allowed(avail, paragraphs, effective_reserve) {
            return Err(DosError::OUT_OF_MEMORY);
        }
        Self::alloc(paragraphs)
    }

    /// Allocate `paragraphs` of conventional memory while preserving [`SYSTEM_RESERVE_PARAS`]
    /// (`16 KiB`) for DOS headroom.
    #[inline]
    pub fn alloc_safe(paragraphs: u16) -> Result<Self, DosError> {
        Self::alloc_capped(paragraphs, SYSTEM_RESERVE_PARAS)
    }

    /// Allocate at least `bytes` of DOS conventional memory (rounded up to 16-byte paragraphs).
    pub fn alloc_bytes(bytes: u32) -> Result<Self, DosError> {
        let paras = bytes.div_ceil(16);
        if paras == 0 || paras > (u16::MAX as u32) {
            return Err(DosError::OUT_OF_MEMORY);
        }
        Self::alloc(paras as u16)
    }

    /// Allocate at least `bytes` of conventional memory while preserving at least
    /// `reserve_paras` free paragraphs for DOS.
    pub fn alloc_bytes_capped(bytes: u32, reserve_paras: u16) -> Result<Self, DosError> {
        let paras = bytes.div_ceil(16);
        if paras == 0 || paras > (u16::MAX as u32) {
            return Err(DosError::OUT_OF_MEMORY);
        }
        Self::alloc_capped(paras as u16, reserve_paras)
    }

    /// Attempt to resize this block in-place (`INT 21h/4Ah`).
    pub fn resize(&mut self, new_paragraphs: u16) -> Result<(), DosError> {
        let mut regs = Regs16::new();
        regs.ax = 0x4A00;
        regs.bx = new_paragraphs;
        regs.es = self.seg;
        unsafe { raw::int21(&mut regs) };
        if regs.carry() {
            Err(DosError(regs.ax))
        } else {
            self.paragraphs = new_paragraphs;
            Ok(())
        }
    }

    /// Resize this block in-place while enforcing `reserve_paras` OS headroom when growing.
    pub fn resize_capped(
        &mut self,
        new_paragraphs: u16,
        reserve_paras: u16,
    ) -> Result<(), DosError> {
        if new_paragraphs > self.paragraphs {
            let delta = new_paragraphs - self.paragraphs;
            let avail = free_conventional_paras();
            let effective_reserve = if reserve_paras > 0 {
                reserve_paras.saturating_add(DOS_MCB_HEADER_PARAS)
            } else {
                0
            };
            if !capped_alloc_allowed(avail, delta, effective_reserve) {
                return Err(DosError::OUT_OF_MEMORY);
            }
        }
        self.resize(new_paragraphs)
    }

    #[inline]
    pub const fn segment(&self) -> u16 {
        self.seg
    }

    #[inline]
    pub const fn paragraphs(&self) -> u16 {
        self.paragraphs
    }

    #[inline]
    pub const fn byte_len(&self) -> u32 {
        (self.paragraphs as u32) * 16
    }

    #[inline]
    pub const fn as_far_ptr(&self) -> FarPtr {
        FarPtr::new(self.seg, 0)
    }

    /// Bounds-checked read from `offset` inside this block into `dst`.
    pub fn read(&self, offset: u16, dst: &mut [u8]) -> bool {
        if dst.len() > (u16::MAX as usize) {
            return false;
        }
        let end = (offset as u32) + (dst.len() as u32);
        if end > self.byte_len() || end > 0x1_0000 {
            return false;
        }
        unsafe { self.as_far_ptr().add(offset).copy_to_near(dst) };
        true
    }

    /// Bounds-checked write from `src` into `offset` inside this block.
    pub fn write(&mut self, offset: u16, src: &[u8]) -> bool {
        if src.len() > (u16::MAX as usize) {
            return false;
        }
        let end = (offset as u32) + (src.len() as u32);
        if end > self.byte_len() || end > 0x1_0000 {
            return false;
        }
        unsafe { self.as_far_ptr().add(offset).copy_from_near(src) };
        true
    }

    /// Bounds-checked read from an arbitrary 32-bit `offset` (including `>= 64 KiB`
    /// multi-segment conventional blocks) into `dst`.
    pub fn read_at(&self, offset: u32, dst: &mut [u8]) -> bool {
        let Some(end) = offset.checked_add(dst.len() as u32) else {
            return false;
        };
        if end > self.byte_len() {
            return false;
        }
        let mut done = 0usize;
        while done < dst.len() {
            let cur = offset + (done as u32);
            let seg = self.seg.wrapping_add((cur >> 4) as u16);
            let off = (cur & 0x0F) as u16;
            let chunk = (dst.len() - done).min(0x8000);
            unsafe { raw::rm_read(seg, off, &mut dst[done..done + chunk]) };
            done += chunk;
        }
        true
    }

    /// Bounds-checked write from `src` into an arbitrary 32-bit `offset` (including
    /// `>= 64 KiB` multi-segment conventional blocks).
    pub fn write_at(&mut self, offset: u32, src: &[u8]) -> bool {
        let Some(end) = offset.checked_add(src.len() as u32) else {
            return false;
        };
        if end > self.byte_len() {
            return false;
        }
        let mut done = 0usize;
        while done < src.len() {
            let cur = offset + (done as u32);
            let seg = self.seg.wrapping_add((cur >> 4) as u16);
            let off = (cur & 0x0F) as u16;
            let chunk = (src.len() - done).min(0x8000);
            unsafe { raw::rm_write(seg, off, &src[done..done + chunk]) };
            done += chunk;
        }
        true
    }
}

impl Drop for DosBlock {
    fn drop(&mut self) {
        if self.seg != 0 {
            let mut regs = Regs16::new();
            regs.ax = 0x4900;
            regs.es = self.seg;
            unsafe { raw::int21(&mut regs) };
            self.seg = 0;
        }
    }
}

/// Fixed-capacity RAII pool of OS-reserve-bounded [`DosBlock`] allocations.
///
/// Guarantees that every conventional memory allocation respects `reserve_paras`
/// (default [`SYSTEM_RESERVE_PARAS`] = 16 KiB) and frees all live blocks cleanly
/// on [`Self::clear`] or [`Drop`].
pub struct DosPool<const N: usize = 16> {
    slots: [Option<DosBlock>; N],
    reserve_paras: u16,
}

impl<const N: usize> DosPool<N> {
    /// Create an empty pool that always keeps `reserve_paras` paragraphs free for DOS.
    pub const fn new(reserve_paras: u16) -> Self {
        Self {
            slots: [const { None }; N],
            reserve_paras,
        }
    }

    /// Create an empty pool reserving [`SYSTEM_RESERVE_PARAS`] (`16 KiB`) for DOS.
    #[inline]
    pub const fn with_default_reserve() -> Self {
        Self::new(SYSTEM_RESERVE_PARAS)
    }

    /// Configured OS reserve in 16-byte paragraphs.
    #[inline]
    pub const fn reserve_paras(&self) -> u16 {
        self.reserve_paras
    }

    /// Allocate `paragraphs` of conventional memory into a free slot.
    ///
    /// Returns the slot index on success or [`DosError::OUT_OF_MEMORY`] if the pool
    /// is full or DOS free memory would drop below `self.reserve_paras`.
    pub fn alloc(&mut self, paragraphs: u16) -> Result<usize, DosError> {
        let mut slot_idx = None;
        let mut i = 0usize;
        while i < N {
            if self.slots[i].is_none() {
                slot_idx = Some(i);
                break;
            }
            i += 1;
        }
        let Some(idx) = slot_idx else {
            return Err(DosError::OUT_OF_MEMORY);
        };
        let block = DosBlock::alloc_capped(paragraphs, self.reserve_paras)?;
        self.slots[idx] = Some(block);
        Ok(idx)
    }

    /// Allocate at least `bytes` of conventional memory into a free slot.
    pub fn alloc_bytes(&mut self, bytes: u32) -> Result<usize, DosError> {
        let paras = bytes.div_ceil(16);
        if paras == 0 || paras > (u16::MAX as u32) {
            return Err(DosError::OUT_OF_MEMORY);
        }
        self.alloc(paras as u16)
    }

    /// Free the block stored in `slot`, returning `true` if a block was present.
    pub fn free(&mut self, slot: usize) -> bool {
        if slot >= N {
            return false;
        }
        self.slots[slot].take().is_some()
    }

    /// Release all blocks currently held by this pool in reverse slot order.
    pub fn clear(&mut self) {
        let mut i = N;
        while i > 0 {
            i -= 1;
            self.slots[i] = None;
        }
    }

    /// Borrow the [`DosBlock`] at `slot`.
    #[inline]
    pub fn get(&self, slot: usize) -> Option<&DosBlock> {
        if slot < N {
            self.slots[slot].as_ref()
        } else {
            None
        }
    }

    /// Mutably borrow the [`DosBlock`] at `slot`.
    #[inline]
    pub fn get_mut(&mut self, slot: usize) -> Option<&mut DosBlock> {
        if slot < N {
            self.slots[slot].as_mut()
        } else {
            None
        }
    }

    /// Number of currently live [`DosBlock`]s in this pool.
    pub fn active_blocks(&self) -> usize {
        let mut count = 0usize;
        let mut i = 0usize;
        while i < N {
            if self.slots[i].is_some() {
                count += 1;
            }
            i += 1;
        }
        count
    }

    /// Total paragraphs currently held across all live blocks in this pool.
    pub fn allocated_paragraphs(&self) -> u32 {
        let mut total = 0u32;
        let mut i = 0usize;
        while i < N {
            if let Some(ref blk) = self.slots[i] {
                total += blk.paragraphs() as u32;
            }
            i += 1;
        }
        total
    }

    /// Total bytes currently held across all live blocks in this pool.
    #[inline]
    pub fn allocated_bytes(&self) -> u32 {
        self.allocated_paragraphs() * 16
    }
}

impl<const N: usize> Default for DosPool<N> {
    fn default() -> Self {
        Self::with_default_reserve()
    }
}

/// Lightweight bump allocator operating over free heap memory (between `bss_end`
/// and the stack on RM16, or the XMS heap on PM32) or over a caller-provided slice.
pub struct NearArena {
    start: usize,
    pos: usize,
    end: usize,
}

impl NearArena {
    /// Claim the free process heap region while reserving `stack_reserve` bytes on RM16.
    ///
    /// # Safety
    /// Only one `NearArena` backed by process free memory may exist at a time,
    /// and it must not coexist with the `alloc` global allocator.
    pub unsafe fn from_dgroup_free(stack_reserve: u16) -> Self {
        let (start, end) = raw::heap_bounds(stack_reserve);
        Self {
            start,
            pos: start,
            end,
        }
    }

    /// Create a bump arena backed by an existing near byte slice.
    #[inline]
    pub fn from_slice(buf: &mut [u8]) -> Self {
        let start = buf.as_mut_ptr() as usize;
        let end = start + buf.len();
        Self {
            start,
            pos: start,
            end,
        }
    }

    /// Bytes currently allocated from this arena.
    #[inline]
    pub const fn used(&self) -> usize {
        self.pos - self.start
    }

    /// Bytes remaining in this arena.
    #[inline]
    pub const fn remaining(&self) -> usize {
        self.end - self.pos
    }

    /// Reset the arena, freeing all prior allocations.
    ///
    /// # Safety
    /// Caller must ensure no references returned by prior allocations are still live.
    #[inline]
    pub unsafe fn reset(&mut self) {
        self.pos = self.start;
    }

    /// Allocate `len` bytes aligned to `align` (must be a power of two, or `0` for byte alignment).
    pub fn alloc_bytes(&mut self, len: usize, align: usize) -> Option<&mut [u8]> {
        let a = if align == 0 { 1 } else { align };
        if !a.is_power_of_two() {
            return None;
        }
        let mask = a - 1;
        let aligned = (self.pos.checked_add(mask)?) & !mask;
        let next = aligned.checked_add(len)?;
        if next > self.end {
            return None;
        }
        self.pos = next;
        let ptr = aligned as *mut u8;
        Some(unsafe { core::slice::from_raw_parts_mut(ptr, len) })
    }

    /// Allocate and initialize a single value `T` inside this arena.
    pub fn alloc_val<T>(&mut self, val: T) -> Option<&mut T> {
        let size = core::mem::size_of::<T>();
        let align = core::mem::align_of::<T>();
        let bytes = self.alloc_bytes(size, align)?;
        let ptr = bytes.as_mut_ptr() as *mut T;
        unsafe {
            ptr.write(val);
            Some(&mut *ptr)
        }
    }
}
