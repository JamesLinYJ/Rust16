//! Extended (XMS 2.0/3.0), Expanded (LIM EMS 3.2/4.0), and auto-cascading
//! multi-tier DOS memory management with zero-leak emergency handle cleanup.
//!
//! [`ExtMem::alloc_best`] actively utilizes the best memory available on the
//! host machine without ever crashing or freezing DOS:
//!
//! 1. **32-bit Protected-Mode Flat XMS** (`PM32_FLAT`) when running under `--hybrid` on 386+ with XMS.
//! 2. **16-bit Real-Mode XMS 2.0/3.0** (`XMS16`) via `INT 2Fh/4300h -> 4310h` and `CALL FAR`
//!    on 286/386 real mode with HIMEM/XMS, preserving [`XMS_RESERVE_KB`] (64 KiB) for DOS.
//! 3. **16-bit Real-Mode LIM EMS 3.2/4.0** (`EMS16`) via safe IVT+`"EMMXXXX0"`-guarded `INT 67h`
//!    on 8086/286/386 with EMS, preserving [`EMS_RESERVE_PAGES`] (2 pages = 32 KiB) for DOS.
//! 4. **Capped 640 KB Conventional DOS RAM** (`CONV640K`) via [`DosBlock::alloc_bytes_capped`],
//!    preserving [`SYSTEM_RESERVE_PARAS`](crate::mem::SYSTEM_RESERVE_PARAS) (16 KiB) for DOS.
//!
//! Every active 16-bit XMS and EMS handle is tracked in a fixed static zero-allocation
//! emergency registry (`MAX_TRACKED_HANDLES = 16`). [`release_all_handles`] runs
//! automatically on normal exit, [`crate::env::exit`], `#[panic_handler]`, and
//! [`crate::heap::emergency_abort`]/[`crate::heap::oom_abort`], guaranteeing **zero leaked
//! XMS KB and zero leaked EMS pages** even after an unhandled panic or OOM abort.

use crate::io::DosError;
use crate::mem::{self, DosBlock, SYSTEM_RESERVE_PARAS};
use crate::raw::{self, Regs16};
use core::cell::UnsafeCell;
use core::fmt;

/// Size in bytes of one LIM EMS logical/physical page (`16 KiB`).
pub const EMS_PAGE_SIZE: usize = 16_384;

/// Default unallocated LIM EMS pages reserved for DOS/TSRs (`2` pages = `32 KiB`).
pub const EMS_RESERVE_PAGES: u16 = 2;

/// Default free XMS kilobytes reserved for DOS/HMA/buffers (`64 KiB`).
pub const XMS_RESERVE_KB: u16 = 64;

/// Real-mode IVT byte offset of interrupt vector `67h` (`0x67 * 4 = 0x019C`).
pub const EMS_IVT_OFF_ADDR: u16 = 0x019C;

/// Real-mode IVT byte offset of interrupt vector `2Fh` (`0x2F * 4 = 0x00BC`).
pub const MULTIPLEX_IVT_OFF_ADDR: u16 = 0x00BC;

/// Offset of the 8-byte `"EMMXXXX0"` device driver name inside the `INT 67h` handler segment.
pub const EMS_DEVICE_SIG_OFF: u16 = 0x000A;

/// LIM EMS 3.2/4.0 character device signature (`"EMMXXXX0"`).
pub const EMS_DEVICE_SIG: [u8; 8] = *b"EMMXXXX0";

/// Maximum simultaneous live XMS or EMS handles tracked per process by the zero-leak registry.
pub const MAX_TRACKED_HANDLES: usize = 16;

// ---------------------------------------------------------------------------
// Pure Arithmetic / Safety Helpers (unit-tested and formally verified)
// ---------------------------------------------------------------------------

/// Verify a real-mode IVT `(seg, off)` vector is safe to inspect/invoke.
///
/// Rejects both `0000:0000` (uninstalled vector on bare 8086) and any segment-0
/// vector pointing into the IVT/BIOS Data Area (`0000:0000..0000:0500`).
#[inline]
pub const fn ems_ivt_valid(seg: u16, _off: u16) -> bool {
    seg != 0
}

/// Compute the maximum allocatable units (`pages` or `KB`) while strictly preserving
/// at least `reserve` free units for DOS.
#[inline]
pub const fn max_capped_units(avail: u16, reserve: u16) -> u16 {
    avail.saturating_sub(reserve)
}

/// Return `true` iff allocating `req` units from `avail` free units is non-zero and
/// leaves at least `reserve` free units for DOS.
#[inline]
pub const fn capped_units_allowed(avail: u16, req: u16, reserve: u16) -> bool {
    req > 0 && req <= max_capped_units(avail, reserve)
}

/// Compute `(logical_page, in_page_offset, chunk_len)` for one LIM EMS transfer
/// step starting at `offset` with `remaining` bytes left.
///
/// Guarantees `in_page_offset < EMS_PAGE_SIZE`, `in_page_offset + chunk_len <= EMS_PAGE_SIZE`,
/// and `chunk_len > 0` whenever `remaining > 0`.
#[inline]
pub const fn ems_chunk_step(offset: u32, remaining: usize) -> (u16, u16, usize) {
    let page_sz = EMS_PAGE_SIZE as u32;
    let page = (offset / page_sz) as u16;
    let in_page = (offset % page_sz) as usize;
    let avail = EMS_PAGE_SIZE - in_page;
    let chunk = if remaining < avail { remaining } else { avail };
    (page, in_page as u16, chunk)
}

/// 3-phase even-aligned XMS `AH=0Bh` transfer plan covering `[offset .. offset + len)`.
///
/// Because XMS 2.0 requires `EmbMoveStruct.length` to be even (and even XMS offsets
/// maximize compatibility across HIMEM.SYS/HIMEMX/DOSBox-X), odd leading/trailing
/// bytes are staged through a 2-byte aligned window while the interior moves directly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct XmsMovePlan {
    /// If `Some(even_off)`, transfer byte 0 via the high byte (`pair[1]`) of `[even_off..even_off+2)`.
    pub lead_even_off: Option<u32>,
    /// Even XMS byte offset of the interior bulk move.
    pub bulk_off: u32,
    /// Even byte count of the interior bulk move (`0` if none).
    pub bulk_len: usize,
    /// Offset inside the caller's slice where the interior bulk move starts (`0` or `1`).
    pub bulk_slice_start: usize,
    /// If `Some(even_off)`, transfer the final byte via the low byte (`pair[0]`) of `[even_off..even_off+2)`.
    pub tail_even_off: Option<u32>,
    /// Index inside the caller's slice of the trailing odd byte.
    pub tail_slice_idx: usize,
}

/// Build an even-aligned, even-length [`XmsMovePlan`] for `[offset .. offset + len)`.
///
/// Precondition for in-bounds execution: `block_byte_len` is even (`kb * 1024`) and
/// `offset + len <= block_byte_len`.
#[inline]
pub const fn plan_xms_move(offset: u32, len: usize) -> XmsMovePlan {
    if len == 0 {
        return XmsMovePlan {
            lead_even_off: None,
            bulk_off: offset,
            bulk_len: 0,
            bulk_slice_start: 0,
            tail_even_off: None,
            tail_slice_idx: 0,
        };
    }

    let (lead_even_off, cur_off, slice_pos) = if (offset & 1) != 0 {
        (Some(offset - 1), offset + 1, 1usize)
    } else {
        (None, offset, 0usize)
    };

    let rem = len - slice_pos;
    let bulk_len = rem & !1usize;
    let after_bulk_off = cur_off + (bulk_len as u32);
    let after_bulk_pos = slice_pos + bulk_len;

    let tail_even_off = if after_bulk_pos < len {
        Some(after_bulk_off)
    } else {
        None
    };

    XmsMovePlan {
        lead_even_off,
        bulk_off: cur_off,
        bulk_len,
        bulk_slice_start: slice_pos,
        tail_even_off,
        tail_slice_idx: after_bulk_pos,
    }
}

/// Pure 4-tier cascade selection: `PM32 Flat -> RM16 XMS -> RM16 EMS -> Capped Conv640K`.
#[inline]
pub const fn select_backend(
    pm32_avail: u32,
    xms_avail: u32,
    ems_avail: u32,
    conv_avail: u32,
    req_bytes: u32,
) -> Option<ExtMemBackend> {
    if req_bytes == 0 {
        return None;
    }
    if pm32_avail >= req_bytes {
        Some(ExtMemBackend::Pm32Flat)
    } else if xms_avail >= req_bytes {
        Some(ExtMemBackend::Xms16)
    } else if ems_avail >= req_bytes {
        Some(ExtMemBackend::Ems16)
    } else if conv_avail >= req_bytes {
        Some(ExtMemBackend::Conv640K)
    } else {
        None
    }
}

/// Packed 16-byte XMS 2.0 Extended Memory Move Structure (`AH = 0Bh`, `DS:SI`).
///
/// Packed layout matches the 16-bit XMS specification identically on 16-bit, 32-bit,
/// and 64-bit targets (`size_of == 16`).
#[repr(C, packed)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct EmbMoveStruct {
    /// Number of bytes to transfer (MUST be even).
    pub length: u32,
    /// Source XMS handle (`0` = conventional real-mode `seg:off` in `src_offset`).
    pub src_handle: u16,
    /// Source 32-bit XMS byte offset, or `((seg as u32) << 16) | (off as u32)` when `src_handle == 0`.
    pub src_offset: u32,
    /// Destination XMS handle (`0` = conventional real-mode `seg:off` in `dst_offset`).
    pub dst_handle: u16,
    /// Destination 32-bit XMS byte offset, or `((seg as u32) << 16) | (off as u32)` when `dst_handle == 0`.
    pub dst_offset: u32,
}

const _: () = assert!(core::mem::size_of::<EmbMoveStruct>() == 16);

// ---------------------------------------------------------------------------
// Zero-Allocation Fixed-Capacity Handle Table (Emergency Zero-Leak Registry)
// ---------------------------------------------------------------------------

/// Fixed-capacity static handle tracker (`N <= 16`) with O(1) bitmask occupancy.
pub struct HandleTable {
    slots: [u16; MAX_TRACKED_HANDLES],
    active_mask: u16,
}

impl HandleTable {
    pub const fn new() -> Self {
        Self {
            slots: [0; MAX_TRACKED_HANDLES],
            active_mask: 0,
        }
    }

    /// Returns `true` if at least one tracking slot is free.
    #[inline]
    pub const fn has_free_slot(&self) -> bool {
        self.active_mask != u16::MAX
    }

    /// Number of currently tracked live handles.
    #[inline]
    pub const fn len(&self) -> usize {
        self.active_mask.count_ones() as usize
    }

    /// Returns `true` if no handles are currently tracked.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.active_mask == 0
    }

    /// Record `handle` into the first free slot, returning `true` on success.
    pub fn insert(&mut self, handle: u16) -> bool {
        let mut i = 0usize;
        while i < MAX_TRACKED_HANDLES {
            let bit = 1u16 << i;
            if (self.active_mask & bit) == 0 {
                self.slots[i] = handle;
                self.active_mask |= bit;
                return true;
            }
            i += 1;
        }
        false
    }

    /// Remove the first matching `handle`, returning `true` if found.
    pub fn remove(&mut self, handle: u16) -> bool {
        let mut i = 0usize;
        while i < MAX_TRACKED_HANDLES {
            let bit = 1u16 << i;
            if (self.active_mask & bit) != 0 && self.slots[i] == handle {
                self.active_mask &= !bit;
                self.slots[i] = 0;
                return true;
            }
            i += 1;
        }
        false
    }

    /// Atomically pop one tracked handle (clearing its slot before returning so
    /// re-entrant cleanup can never double-free the same handle).
    pub fn pop_any(&mut self) -> Option<u16> {
        let mut i = MAX_TRACKED_HANDLES;
        while i > 0 {
            i -= 1;
            let bit = 1u16 << i;
            if (self.active_mask & bit) != 0 {
                let h = self.slots[i];
                self.active_mask &= !bit;
                self.slots[i] = 0;
                return Some(h);
            }
        }
        None
    }
}

impl Default for HandleTable {
    fn default() -> Self {
        Self::new()
    }
}

struct RegistryState {
    #[cfg(not(all(target_pointer_width = "32", target_os = "none")))]
    xms_entry_seg: u16,
    #[cfg(not(all(target_pointer_width = "32", target_os = "none")))]
    xms_entry_off: u16,
    xms_handles: HandleTable,
    ems_handles: HandleTable,
}

struct SyncRegistry(UnsafeCell<RegistryState>);

// DOS execution is strictly single-threaded.
unsafe impl Sync for SyncRegistry {}

static REGISTRY: SyncRegistry = SyncRegistry(UnsafeCell::new(RegistryState {
    #[cfg(not(all(target_pointer_width = "32", target_os = "none")))]
    xms_entry_seg: 0,
    #[cfg(not(all(target_pointer_width = "32", target_os = "none")))]
    xms_entry_off: 0,
    xms_handles: HandleTable::new(),
    ems_handles: HandleTable::new(),
}));

/// Count of currently tracked live 16-bit XMS and EMS handles `(xms_count, ems_count)`.
#[inline]
pub fn tracked_handle_counts() -> (usize, usize) {
    let reg = unsafe { &*REGISTRY.0.get() };
    (reg.xms_handles.len(), reg.ems_handles.len())
}

/// Immediately release ALL tracked 16-bit XMS and EMS handles with **zero heap allocation**.
///
/// Safe to call repeatedly (idempotent and re-entrancy-safe: each handle is cleared
/// from the registry before invoking the driver free call). Automatically called on
/// normal exit, [`crate::env::exit`], `#[panic_handler]`, and [`crate::heap::emergency_abort`].
pub fn release_all_handles() {
    #[cfg(not(all(target_pointer_width = "32", target_os = "none")))]
    {
        let reg = unsafe { &mut *REGISTRY.0.get() };
        let (xseg, xoff) = (reg.xms_entry_seg, reg.xms_entry_off);
        while let Some(handle) = reg.xms_handles.pop_any() {
            if xseg != 0 || xoff != 0 {
                let mut regs = Regs16::new();
                regs.ax = 0x0A00; // XMS Free Extended Memory Block
                regs.dx = handle;
                unsafe { raw::far_call_regs(xseg, xoff, &mut regs) };
            }
        }
        while let Some(handle) = reg.ems_handles.pop_any() {
            let mut regs = Regs16::new();
            regs.ax = 0x4500; // LIM EMS Deallocate Pages
            regs.dx = handle;
            unsafe { raw::int67(&mut regs) };
        }
    }
}

// ---------------------------------------------------------------------------
// Error & Metadata Types
// ---------------------------------------------------------------------------

/// Errors returned by [`EmsBlock`], [`XmsBlock`], and [`ExtMem`] operations.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ExtMemError {
    /// Requested size was zero or exceeded addressable backend limits.
    InvalidSize,
    /// Requested backend (XMS/EMS) is not installed or unavailable in this mode.
    Unavailable,
    /// Insufficient free memory while preserving the configured OS reserve headroom.
    OutOfMemory,
    /// Transfer `(offset, len)` exceeded the allocated block's byte length.
    OutOfBounds,
    /// Fixed emergency tracking registry reached [`MAX_TRACKED_HANDLES`].
    HandleTableFull,
    /// LIM EMS driver returned non-zero status code in `AH`.
    EmsStatus(u8),
    /// XMS driver returned error code in `BL` (`AX == 0`).
    XmsStatus(u8),
    /// Underlying DOS conventional memory error (`INT 21h/48h`).
    Dos(DosError),
}

impl fmt::Display for ExtMemError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::InvalidSize => write!(f, "invalid extended memory size"),
            Self::Unavailable => write!(f, "extended/expanded memory driver unavailable"),
            Self::OutOfMemory => write!(f, "insufficient extended memory (OS reserve protected)"),
            Self::OutOfBounds => write!(f, "extended memory transfer out of bounds"),
            Self::HandleTableFull => write!(f, "tracked XMS/EMS handle table full"),
            Self::EmsStatus(s) => write!(f, "EMS error status {s:#04x}"),
            Self::XmsStatus(s) => write!(f, "XMS error status {s:#04x}"),
            Self::Dos(e) => write!(f, "{e}"),
        }
    }
}

impl fmt::Debug for ExtMemError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(self, f)
    }
}

/// Active backing tier selected by [`ExtMem`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ExtMemBackend {
    /// 32-bit protected-mode flat XMS heap (`--hybrid` on 386+ with XMS).
    Pm32Flat,
    /// 16-bit real-mode XMS 2.0/3.0 extended memory block (`INT 2Fh` + `CALL FAR`).
    Xms16,
    /// 16-bit real-mode LIM EMS 3.2/4.0 expanded memory handle (`INT 67h`).
    Ems16,
    /// Reserve-capped 640 KB DOS conventional memory block (`INT 21h/48h`).
    Conv640K,
}

impl ExtMemBackend {
    /// Short human-readable tier tag (`"PM32_FLAT"`, `"XMS16"`, `"EMS16"`, `"CONV640K"`).
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Pm32Flat => "PM32_FLAT",
            Self::Xms16 => "XMS16",
            Self::Ems16 => "EMS16",
            Self::Conv640K => "CONV640K",
        }
    }
}

/// Snapshot of installed LIM EMS 3.2/4.0 driver state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EmsInfo {
    /// Real-mode segment of the 64 KiB EMS page frame (`INT 67h/41h`).
    pub page_frame_seg: u16,
    /// Currently unallocated 16 KiB logical pages (`INT 67h/42h` `BX`).
    pub free_pages: u16,
    /// Total installed 16 KiB logical pages (`INT 67h/42h` `DX`).
    pub total_pages: u16,
    /// BCD EMS driver version (`INT 67h/46h` `AL`, e.g. `0x40` = 4.0).
    pub version_bcd: u8,
}

impl EmsInfo {
    /// Maximum pages allocatable while keeping [`EMS_RESERVE_PAGES`] free for DOS.
    #[inline]
    pub const fn safe_alloc_pages(self) -> u16 {
        max_capped_units(self.free_pages, EMS_RESERVE_PAGES)
    }

    /// Maximum bytes allocatable while keeping [`EMS_RESERVE_PAGES`] free for DOS.
    #[inline]
    pub const fn safe_alloc_bytes(self) -> u32 {
        (self.safe_alloc_pages() as u32) * (EMS_PAGE_SIZE as u32)
    }
}

/// Snapshot of installed 16-bit XMS 2.0/3.0 driver state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct XmsInfo {
    /// Far entry segment of the XMS driver (`INT 2Fh/4310h` `ES`).
    pub entry_seg: u16,
    /// Far entry offset of the XMS driver (`INT 2Fh/4310h` `BX`).
    pub entry_off: u16,
    /// BCD XMS specification version (`AH=00h` `AX`, e.g. `0x0200` / `0x0300`).
    pub version_bcd: u16,
    /// Largest contiguous free extended memory block in KiB (`AH=08h` `AX`).
    pub largest_free_kb: u16,
    /// Total free extended memory in KiB (`AH=08h` `DX`).
    pub total_free_kb: u16,
}

impl XmsInfo {
    /// Maximum KiB allocatable while keeping [`XMS_RESERVE_KB`] free for DOS.
    #[inline]
    pub const fn safe_alloc_kb(self) -> u16 {
        max_capped_units(self.largest_free_kb, XMS_RESERVE_KB)
    }

    /// Maximum bytes allocatable while keeping [`XMS_RESERVE_KB`] free for DOS.
    #[inline]
    pub const fn safe_alloc_bytes(self) -> u32 {
        (self.safe_alloc_kb() as u32) * 1024
    }
}

// ---------------------------------------------------------------------------
// LIM EMS 3.2/4.0 Driver & Owned `EmsBlock`
// ---------------------------------------------------------------------------

/// Safely probe for a LIM EMS 3.2/4.0 driver without ever invoking a null `INT 67h` vector.
///
/// Returns `None` in 32-bit PM, when IVT `0000:019Ch` has segment `0`, when
/// `seg:000Ah` does not equal `"EMMXXXX0"`, or when `INT 67h/40h..42h` fails.
pub fn ems_detect() -> Option<EmsInfo> {
    #[cfg(all(target_pointer_width = "32", target_os = "none"))]
    {
        None
    }
    #[cfg(not(all(target_pointer_width = "32", target_os = "none")))]
    {
        if raw::is_pm32() {
            return None;
        }
        let off = unsafe { raw::far_peek16(0x0000, EMS_IVT_OFF_ADDR) };
        let seg = unsafe { raw::far_peek16(0x0000, EMS_IVT_OFF_ADDR + 2) };
        if !ems_ivt_valid(seg, off) {
            return None;
        }
        let mut sig = [0u8; 8];
        unsafe { raw::rm_read(seg, EMS_DEVICE_SIG_OFF, &mut sig) };
        if sig != EMS_DEVICE_SIG {
            return None;
        }

        // AH=40h: Get EMM status (AH == 0 means operational).
        let mut r = Regs16::new();
        r.ax = 0x4000;
        unsafe { raw::int67(&mut r) };
        if r.ah() != 0 {
            return None;
        }

        // AH=41h: Get Page Frame Segment -> BX.
        let mut r = Regs16::new();
        r.ax = 0x4100;
        unsafe { raw::int67(&mut r) };
        if r.ah() != 0 || r.bx == 0 {
            return None;
        }
        let page_frame_seg = r.bx;

        // AH=42h: Get Unallocated Page Count -> BX = free, DX = total.
        let mut r = Regs16::new();
        r.ax = 0x4200;
        unsafe { raw::int67(&mut r) };
        if r.ah() != 0 {
            return None;
        }
        let free_pages = r.bx;
        let total_pages = r.dx;

        // AH=46h: Get EMM Version -> AL (BCD).
        let mut r = Regs16::new();
        r.ax = 0x4600;
        unsafe { raw::int67(&mut r) };
        let version_bcd = if r.ah() == 0 { r.al() } else { 0x32 };

        Some(EmsInfo {
            page_frame_seg,
            free_pages,
            total_pages,
            version_bcd,
        })
    }
}

/// Owned LIM EMS 3.2/4.0 expanded memory handle (`INT 67h/43h`), automatically freed on `Drop` (`45h`)
/// and registered in the zero-leak emergency cleanup table.
pub struct EmsBlock {
    handle: u16,
    pages: u16,
    page_frame_seg: u16,
    active: bool,
}

impl EmsBlock {
    /// Allocate `pages` (16 KiB each) of EMS memory while preserving at least
    /// `reserve_pages` unallocated pages for DOS.
    pub fn alloc_capped(pages: u16, reserve_pages: u16) -> Result<Self, ExtMemError> {
        if pages == 0 {
            return Err(ExtMemError::InvalidSize);
        }
        let Some(info) = ems_detect() else {
            return Err(ExtMemError::Unavailable);
        };
        if !capped_units_allowed(info.free_pages, pages, reserve_pages) {
            return Err(ExtMemError::OutOfMemory);
        }
        let reg = unsafe { &mut *REGISTRY.0.get() };
        if !reg.ems_handles.has_free_slot() {
            return Err(ExtMemError::HandleTableFull);
        }

        let mut r = Regs16::new();
        r.ax = 0x4300;
        r.bx = pages;
        unsafe { raw::int67(&mut r) };
        if r.ah() != 0 {
            return Err(ExtMemError::EmsStatus(r.ah()));
        }
        let handle = r.dx;
        let _ = reg.ems_handles.insert(handle);

        Ok(Self {
            handle,
            pages,
            page_frame_seg: info.page_frame_seg,
            active: true,
        })
    }

    /// Allocate `pages` of EMS memory keeping [`EMS_RESERVE_PAGES`] (32 KiB) free for DOS.
    #[inline]
    pub fn alloc_safe(pages: u16) -> Result<Self, ExtMemError> {
        Self::alloc_capped(pages, EMS_RESERVE_PAGES)
    }

    /// Allocate at least `bytes` of EMS memory keeping `reserve_pages` free for DOS.
    pub fn alloc_bytes_capped(bytes: u32, reserve_pages: u16) -> Result<Self, ExtMemError> {
        if bytes == 0 {
            return Err(ExtMemError::InvalidSize);
        }
        let pages = bytes.div_ceil(EMS_PAGE_SIZE as u32);
        if pages > (u16::MAX as u32) {
            return Err(ExtMemError::OutOfMemory);
        }
        Self::alloc_capped(pages as u16, reserve_pages)
    }

    #[inline]
    pub const fn handle(&self) -> u16 {
        self.handle
    }

    #[inline]
    pub const fn pages(&self) -> u16 {
        self.pages
    }

    #[inline]
    pub const fn page_frame_seg(&self) -> u16 {
        self.page_frame_seg
    }

    #[inline]
    pub const fn byte_len(&self) -> u32 {
        (self.pages as u32) * (EMS_PAGE_SIZE as u32)
    }

    fn map_page(&self, logical_page: u16) -> Result<(), ExtMemError> {
        let mut r = Regs16::new();
        r.ax = 0x4400; // AH=44h Map Logical Page -> AL=0 (physical page 0)
        r.bx = logical_page;
        r.dx = self.handle;
        unsafe { raw::int67(&mut r) };
        if r.ah() != 0 {
            Err(ExtMemError::EmsStatus(r.ah()))
        } else {
            Ok(())
        }
    }

    /// Bounds-checked read across arbitrary 16 KiB EMS page boundaries into `dst`.
    pub fn read(&self, offset: u32, dst: &mut [u8]) -> Result<(), ExtMemError> {
        let Some(end) = offset.checked_add(dst.len() as u32) else {
            return Err(ExtMemError::OutOfBounds);
        };
        if end > self.byte_len() {
            return Err(ExtMemError::OutOfBounds);
        }
        let mut done = 0usize;
        while done < dst.len() {
            let (page, in_page, chunk) = ems_chunk_step(offset + (done as u32), dst.len() - done);
            self.map_page(page)?;
            unsafe { raw::rm_read(self.page_frame_seg, in_page, &mut dst[done..done + chunk]) };
            done += chunk;
        }
        Ok(())
    }

    /// Bounds-checked write from `src` across arbitrary 16 KiB EMS page boundaries.
    pub fn write(&mut self, offset: u32, src: &[u8]) -> Result<(), ExtMemError> {
        let Some(end) = offset.checked_add(src.len() as u32) else {
            return Err(ExtMemError::OutOfBounds);
        };
        if end > self.byte_len() {
            return Err(ExtMemError::OutOfBounds);
        }
        let mut done = 0usize;
        while done < src.len() {
            let (page, in_page, chunk) = ems_chunk_step(offset + (done as u32), src.len() - done);
            self.map_page(page)?;
            unsafe { raw::rm_write(self.page_frame_seg, in_page, &src[done..done + chunk]) };
            done += chunk;
        }
        Ok(())
    }
}

impl Drop for EmsBlock {
    fn drop(&mut self) {
        if self.active {
            self.active = false;
            let reg = unsafe { &mut *REGISTRY.0.get() };
            let _ = reg.ems_handles.remove(self.handle);
            let mut r = Regs16::new();
            r.ax = 0x4500;
            r.dx = self.handle;
            unsafe { raw::int67(&mut r) };
            self.handle = 0;
            self.pages = 0;
        }
    }
}

// ---------------------------------------------------------------------------
// 16-Bit XMS 2.0/3.0 Driver & Owned `XmsBlock`
// ---------------------------------------------------------------------------

/// Safely probe for a 16-bit XMS 2.0/3.0 driver (`INT 2Fh/4300h -> 4310h`).
///
/// Returns `None` in 32-bit PM, when IVT `2Fh` is null, or when no XMS driver responds.
pub fn xms_detect() -> Option<XmsInfo> {
    #[cfg(all(target_pointer_width = "32", target_os = "none"))]
    {
        None
    }
    #[cfg(not(all(target_pointer_width = "32", target_os = "none")))]
    {
        if raw::is_pm32() {
            return None;
        }
        let ivt_off = unsafe { raw::far_peek16(0x0000, MULTIPLEX_IVT_OFF_ADDR) };
        let ivt_seg = unsafe { raw::far_peek16(0x0000, MULTIPLEX_IVT_OFF_ADDR + 2) };
        if !ems_ivt_valid(ivt_seg, ivt_off) {
            return None;
        }

        // INT 2Fh AX=4300h -> AL == 0x80 if XMS driver installed.
        let mut r = Regs16::new();
        r.ax = 0x4300;
        unsafe { raw::int2f(&mut r) };
        if r.al() != 0x80 {
            return None;
        }

        // INT 2Fh AX=4310h -> ES:BX = far entry point of XMS driver.
        let mut r = Regs16::new();
        r.ax = 0x4310;
        unsafe { raw::int2f(&mut r) };
        let entry_seg = r.es;
        let entry_off = r.bx;
        if entry_seg == 0 && entry_off == 0 {
            return None;
        }

        let reg = unsafe { &mut *REGISTRY.0.get() };
        reg.xms_entry_seg = entry_seg;
        reg.xms_entry_off = entry_off;

        // XMS AH=00h: Get XMS Version -> AX = BCD version.
        let mut r = Regs16::new();
        r.ax = 0x0000;
        unsafe { raw::far_call_regs(entry_seg, entry_off, &mut r) };
        let version_bcd = r.ax;

        // XMS AH=08h: Query Free Extended Memory -> AX = largest free KB, DX = total free KB.
        let mut r = Regs16::new();
        r.ax = 0x0800;
        unsafe { raw::far_call_regs(entry_seg, entry_off, &mut r) };
        let (largest_free_kb, total_free_kb) = if r.ax == 0 && r.bl() >= 0x80 {
            (0, 0)
        } else {
            (r.ax, r.dx)
        };

        Some(XmsInfo {
            entry_seg,
            entry_off,
            version_bcd,
            largest_free_kb,
            total_free_kb,
        })
    }
}

/// Owned 16-bit XMS 2.0/3.0 extended memory block (`AH=09h`), automatically freed on `Drop`
/// (`AH=0Ah`) and tracked in the zero-leak emergency cleanup registry.
pub struct XmsBlock {
    handle: u16,
    kb: u16,
    entry_seg: u16,
    entry_off: u16,
    active: bool,
}

impl XmsBlock {
    /// Allocate `kb` KiB of 16-bit XMS memory while preserving at least `reserve_kb` KiB for DOS.
    pub fn alloc_capped(kb: u16, reserve_kb: u16) -> Result<Self, ExtMemError> {
        if kb == 0 {
            return Err(ExtMemError::InvalidSize);
        }
        let Some(info) = xms_detect() else {
            return Err(ExtMemError::Unavailable);
        };
        if !capped_units_allowed(info.largest_free_kb, kb, reserve_kb) {
            return Err(ExtMemError::OutOfMemory);
        }
        let reg = unsafe { &mut *REGISTRY.0.get() };
        if !reg.xms_handles.has_free_slot() {
            return Err(ExtMemError::HandleTableFull);
        }

        let mut r = Regs16::new();
        r.ax = 0x0900; // XMS Allocate Extended Memory Block
        r.dx = kb;
        unsafe { raw::far_call_regs(info.entry_seg, info.entry_off, &mut r) };
        if r.ax != 1 {
            return Err(ExtMemError::XmsStatus(r.bl()));
        }
        let handle = r.dx;
        let _ = reg.xms_handles.insert(handle);

        Ok(Self {
            handle,
            kb,
            entry_seg: info.entry_seg,
            entry_off: info.entry_off,
            active: true,
        })
    }

    /// Allocate `kb` KiB of XMS memory keeping [`XMS_RESERVE_KB`] (64 KiB) free for DOS.
    #[inline]
    pub fn alloc_safe(kb: u16) -> Result<Self, ExtMemError> {
        Self::alloc_capped(kb, XMS_RESERVE_KB)
    }

    /// Allocate at least `bytes` of XMS memory keeping `reserve_kb` KiB free for DOS.
    pub fn alloc_bytes_capped(bytes: u32, reserve_kb: u16) -> Result<Self, ExtMemError> {
        if bytes == 0 {
            return Err(ExtMemError::InvalidSize);
        }
        let kb = bytes.div_ceil(1024);
        if kb > (u16::MAX as u32) {
            return Err(ExtMemError::OutOfMemory);
        }
        Self::alloc_capped(kb as u16, reserve_kb)
    }

    #[inline]
    pub const fn handle(&self) -> u16 {
        self.handle
    }

    #[inline]
    pub const fn kb(&self) -> u16 {
        self.kb
    }

    #[inline]
    pub const fn byte_len(&self) -> u32 {
        (self.kb as u32) * 1024
    }

    fn emb_move(&self, mv: &EmbMoveStruct) -> Result<(), ExtMemError> {
        let mut r = Regs16::new();
        r.ax = 0x0B00; // XMS Move Extended Memory Block (DS:SI = EmbMoveStruct)
        r.ds = raw::ds_seg();
        r.si = (mv as *const EmbMoveStruct) as usize as u16;
        unsafe { raw::far_call_regs(self.entry_seg, self.entry_off, &mut r) };
        if r.ax != 1 {
            Err(ExtMemError::XmsStatus(r.bl()))
        } else {
            Ok(())
        }
    }

    #[inline]
    fn near_far_ptr(ptr: *const u8) -> u32 {
        ((raw::ds_seg() as u32) << 16) | ((ptr as usize as u16) as u32)
    }

    fn read_even_raw(&self, even_xms_off: u32, dst: &mut [u8]) -> Result<(), ExtMemError> {
        let mv = EmbMoveStruct {
            length: dst.len() as u32,
            src_handle: self.handle,
            src_offset: even_xms_off,
            dst_handle: 0,
            dst_offset: Self::near_far_ptr(dst.as_mut_ptr()),
        };
        self.emb_move(&mv)
    }

    fn write_even_raw(&self, even_xms_off: u32, src: &[u8]) -> Result<(), ExtMemError> {
        let mv = EmbMoveStruct {
            length: src.len() as u32,
            src_handle: 0,
            src_offset: Self::near_far_ptr(src.as_ptr()),
            dst_handle: self.handle,
            dst_offset: even_xms_off,
        };
        self.emb_move(&mv)
    }

    /// Bounds-checked read from arbitrary `offset` and length (including odd offsets
    /// and odd lengths!) via XMS `AH=0Bh`.
    pub fn read(&self, offset: u32, dst: &mut [u8]) -> Result<(), ExtMemError> {
        let Some(end) = offset.checked_add(dst.len() as u32) else {
            return Err(ExtMemError::OutOfBounds);
        };
        if end > self.byte_len() {
            return Err(ExtMemError::OutOfBounds);
        }
        let plan = plan_xms_move(offset, dst.len());
        if let Some(even_off) = plan.lead_even_off {
            let mut pair = [0u8; 2];
            self.read_even_raw(even_off, &mut pair)?;
            dst[0] = pair[1];
        }
        if plan.bulk_len > 0 {
            let start = plan.bulk_slice_start;
            self.read_even_raw(plan.bulk_off, &mut dst[start..start + plan.bulk_len])?;
        }
        if let Some(even_off) = plan.tail_even_off {
            let mut pair = [0u8; 2];
            self.read_even_raw(even_off, &mut pair)?;
            dst[plan.tail_slice_idx] = pair[0];
        }
        Ok(())
    }

    /// Bounds-checked write to arbitrary `offset` and length (including odd offsets
    /// and odd lengths!) via XMS `AH=0Bh`, preserving neighboring bytes via read-modify-write.
    pub fn write(&mut self, offset: u32, src: &[u8]) -> Result<(), ExtMemError> {
        let Some(end) = offset.checked_add(src.len() as u32) else {
            return Err(ExtMemError::OutOfBounds);
        };
        if end > self.byte_len() {
            return Err(ExtMemError::OutOfBounds);
        }
        let plan = plan_xms_move(offset, src.len());
        if let Some(even_off) = plan.lead_even_off {
            let mut pair = [0u8; 2];
            self.read_even_raw(even_off, &mut pair)?;
            pair[1] = src[0];
            self.write_even_raw(even_off, &pair)?;
        }
        if plan.bulk_len > 0 {
            let start = plan.bulk_slice_start;
            self.write_even_raw(plan.bulk_off, &src[start..start + plan.bulk_len])?;
        }
        if let Some(even_off) = plan.tail_even_off {
            let mut pair = [0u8; 2];
            self.read_even_raw(even_off, &mut pair)?;
            pair[0] = src[plan.tail_slice_idx];
            self.write_even_raw(even_off, &pair)?;
        }
        Ok(())
    }
}

impl Drop for XmsBlock {
    fn drop(&mut self) {
        if self.active {
            self.active = false;
            let reg = unsafe { &mut *REGISTRY.0.get() };
            let _ = reg.xms_handles.remove(self.handle);
            let mut r = Regs16::new();
            r.ax = 0x0A00; // XMS Free Extended Memory Block
            r.dx = self.handle;
            unsafe { raw::far_call_regs(self.entry_seg, self.entry_off, &mut r) };
            self.handle = 0;
            self.kb = 0;
        }
    }
}

// ---------------------------------------------------------------------------
// Unified Auto-Cascading `ExtMem` (`PM32 -> XMS16 -> EMS16 -> Conv640K`)
// ---------------------------------------------------------------------------

/// Live snapshot of all 4 DOS memory tiers and safe allocatable capacities.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExtMemProbe {
    pub pm32_heap_free_bytes: u32,
    pub xms_present: bool,
    pub xms_free_kb: u16,
    pub xms_safe_kb: u16,
    pub ems_present: bool,
    pub ems_free_pages: u16,
    pub ems_safe_pages: u16,
    pub ems_page_frame: u16,
    pub conv_free_paras: u16,
    pub conv_safe_bytes: u32,
    pub preferred_backend: ExtMemBackend,
}

/// Probe all available DOS memory tiers without mutating allocations.
pub fn probe() -> ExtMemProbe {
    let conv_free_paras = mem::free_conventional_paras();
    let effective_conv_reserve = SYSTEM_RESERVE_PARAS.saturating_add(mem::DOS_MCB_HEADER_PARAS);
    let conv_safe_paras = mem::max_capped_alloc_paras(conv_free_paras, effective_conv_reserve);
    let conv_safe_bytes = (conv_safe_paras as u32) * 16;

    let pm32_heap_free_bytes = if raw::is_pm32() {
        #[cfg(all(feature = "alloc", not(test)))]
        {
            crate::global_heap_stats().free_bytes.min(u32::MAX as usize) as u32
        }
        #[cfg(not(all(feature = "alloc", not(test))))]
        {
            0
        }
    } else {
        0
    };

    let xms = xms_detect();
    let ems = ems_detect();
    let xms_safe_bytes = xms.map_or(0, XmsInfo::safe_alloc_bytes);
    let ems_safe_bytes = ems.map_or(0, EmsInfo::safe_alloc_bytes);

    let preferred_backend = select_backend(
        pm32_heap_free_bytes,
        xms_safe_bytes,
        ems_safe_bytes,
        conv_safe_bytes,
        1,
    )
    .unwrap_or(ExtMemBackend::Conv640K);

    ExtMemProbe {
        pm32_heap_free_bytes,
        xms_present: xms.is_some(),
        xms_free_kb: xms.map_or(0, |x| x.largest_free_kb),
        xms_safe_kb: xms.map_or(0, XmsInfo::safe_alloc_kb),
        ems_present: ems.is_some(),
        ems_free_pages: ems.map_or(0, |e| e.free_pages),
        ems_safe_pages: ems.map_or(0, EmsInfo::safe_alloc_pages),
        ems_page_frame: ems.map_or(0, |e| e.page_frame_seg),
        conv_free_paras,
        conv_safe_bytes,
        preferred_backend,
    }
}

enum ExtMemInner {
    #[cfg(feature = "alloc")]
    Pm32Flat(alloc::vec::Vec<u8>),
    Xms16(XmsBlock),
    Ems16(EmsBlock),
    Conv640K(DosBlock),
}

/// Unified auto-cascading memory allocation backed by the best safe DOS tier
/// (`PM32_FLAT -> XMS16 -> EMS16 -> CONV640K`) with deterministic RAII cleanup.
pub struct ExtMem {
    inner: ExtMemInner,
    len: u32,
}

impl ExtMem {
    /// Query the maximum single safe allocation (in bytes) across active tiers.
    pub fn max_available_bytes() -> u32 {
        let p = probe();
        let xms_b = (p.xms_safe_kb as u32) * 1024;
        let ems_b = (p.ems_safe_pages as u32) * (EMS_PAGE_SIZE as u32);
        let mut best = p.pm32_heap_free_bytes;
        if xms_b > best {
            best = xms_b;
        }
        if ems_b > best {
            best = ems_b;
        }
        if p.conv_safe_bytes > best {
            best = p.conv_safe_bytes;
        }
        best
    }

    /// Allocate `bytes` from the highest-priority tier that safely satisfies the request
    /// while preserving every tier's OS headroom reserve:
    /// `PM32 Flat XMS -> RM16 XMS -> RM16 EMS -> Capped 640 KB Conventional`.
    pub fn alloc_best(bytes: u32) -> Result<Self, ExtMemError> {
        if bytes == 0 {
            return Err(ExtMemError::InvalidSize);
        }

        // Tier 1: 32-bit Protected-Mode Flat XMS heap.
        if raw::is_pm32() {
            // Intentionally use fallible `try_reserve_exact` instead of `vec![0; sz]` so
            // OOM cascades cleanly to lower tiers rather than aborting.
            #[cfg(feature = "alloc")]
            #[allow(clippy::slow_vector_initialization)]
            if let Ok(sz) = usize::try_from(bytes) {
                let mut buf = alloc::vec::Vec::new();
                if buf.try_reserve_exact(sz).is_ok() {
                    buf.resize(sz, 0);
                    return Ok(Self {
                        inner: ExtMemInner::Pm32Flat(buf),
                        len: bytes,
                    });
                }
            }
        } else {
            // Tier 2: 16-bit Real-Mode XMS 2.0/3.0 (64 KiB OS reserve).
            if let Ok(blk) = XmsBlock::alloc_bytes_capped(bytes, XMS_RESERVE_KB) {
                return Ok(Self {
                    inner: ExtMemInner::Xms16(blk),
                    len: bytes,
                });
            }
            // Tier 3: 16-bit Real-Mode LIM EMS 3.2/4.0 (2 pages = 32 KiB OS reserve).
            if let Ok(blk) = EmsBlock::alloc_bytes_capped(bytes, EMS_RESERVE_PAGES) {
                return Ok(Self {
                    inner: ExtMemInner::Ems16(blk),
                    len: bytes,
                });
            }
        }

        // Tier 4: Capped 640 KB DOS Conventional RAM (16 KiB OS reserve).
        match DosBlock::alloc_bytes_capped(bytes, SYSTEM_RESERVE_PARAS) {
            Ok(blk) => Ok(Self {
                inner: ExtMemInner::Conv640K(blk),
                len: bytes,
            }),
            Err(DosError::OUT_OF_MEMORY) => Err(ExtMemError::OutOfMemory),
            Err(e) => Err(ExtMemError::Dos(e)),
        }
    }

    /// Active memory tier backing this allocation.
    #[inline]
    pub fn backend(&self) -> ExtMemBackend {
        match self.inner {
            #[cfg(feature = "alloc")]
            ExtMemInner::Pm32Flat(_) => ExtMemBackend::Pm32Flat,
            ExtMemInner::Xms16(_) => ExtMemBackend::Xms16,
            ExtMemInner::Ems16(_) => ExtMemBackend::Ems16,
            ExtMemInner::Conv640K(_) => ExtMemBackend::Conv640K,
        }
    }

    /// Logical requested byte capacity of this allocation.
    #[inline]
    pub const fn len(&self) -> u32 {
        self.len
    }

    /// Returns `true` if `self.len() == 0`.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Underlying backing capacity in bytes (rounded up to tier page/KB/paragraph granularity).
    #[inline]
    pub fn capacity_bytes(&self) -> u32 {
        match &self.inner {
            #[cfg(feature = "alloc")]
            ExtMemInner::Pm32Flat(v) => v.len() as u32,
            ExtMemInner::Xms16(b) => b.byte_len(),
            ExtMemInner::Ems16(b) => b.byte_len(),
            ExtMemInner::Conv640K(b) => b.byte_len(),
        }
    }

    /// Bounds-checked read from arbitrary 32-bit `offset` into `dst`.
    pub fn read(&self, offset: u32, dst: &mut [u8]) -> Result<(), ExtMemError> {
        let Some(end) = offset.checked_add(dst.len() as u32) else {
            return Err(ExtMemError::OutOfBounds);
        };
        if end > self.len {
            return Err(ExtMemError::OutOfBounds);
        }
        match &self.inner {
            #[cfg(feature = "alloc")]
            ExtMemInner::Pm32Flat(v) => {
                let s = offset as usize;
                let e = s + dst.len();
                dst.copy_from_slice(&v[s..e]);
                Ok(())
            }
            ExtMemInner::Xms16(b) => b.read(offset, dst),
            ExtMemInner::Ems16(b) => b.read(offset, dst),
            ExtMemInner::Conv640K(b) => {
                if b.read_at(offset, dst) {
                    Ok(())
                } else {
                    Err(ExtMemError::OutOfBounds)
                }
            }
        }
    }

    /// Bounds-checked write from `src` to arbitrary 32-bit `offset`.
    pub fn write(&mut self, offset: u32, src: &[u8]) -> Result<(), ExtMemError> {
        let Some(end) = offset.checked_add(src.len() as u32) else {
            return Err(ExtMemError::OutOfBounds);
        };
        if end > self.len {
            return Err(ExtMemError::OutOfBounds);
        }
        match &mut self.inner {
            #[cfg(feature = "alloc")]
            ExtMemInner::Pm32Flat(v) => {
                let s = offset as usize;
                let e = s + src.len();
                v[s..e].copy_from_slice(src);
                Ok(())
            }
            ExtMemInner::Xms16(b) => b.write(offset, src),
            ExtMemInner::Ems16(b) => b.write(offset, src),
            ExtMemInner::Conv640K(b) => {
                if b.write_at(offset, src) {
                    Ok(())
                } else {
                    Err(ExtMemError::OutOfBounds)
                }
            }
        }
    }
}
