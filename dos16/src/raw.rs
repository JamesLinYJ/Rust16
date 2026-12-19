//! Low-level bindings to the `rust16` DOS runtime (`RT.OBJ` in 16-bit real mode,
//! and the `Dos32BootInfo` trampoline table at `0x0000_0800` in 32-bit protected mode).
//!
//! All interrupt helpers execute real-mode BIOS/DOS interrupts while preserving
//! the active runtime's segment/register invariants.

/// Fixed flat virtual address of [`Dos32BootInfo`] in 32-bit protected mode (`--hybrid`).
pub const DOS32_BOOT_INFO_ADDR: usize = 0x0000_0800;

/// Default flat virtual entry address of the 32-bit protected-mode payload (`_start32`).
pub const DOS32_ENTRY_ADDR: usize = 0x0000_1000;

/// Little-endian magic number (`b"D32\x01"`) stored in [`Dos32BootInfo::magic`].
pub const DOS32_BOOT_MAGIC: u32 = 0x0132_3344;

/// 16-bit x86 real-mode register packet passed to [`int21`], [`int10`],
/// [`int16`], and [`int1a`].
///
/// In 32-bit protected mode (`PM32`), passing `ds == 0` or `es == 0` defaults
/// to the launcher's 4 KiB real-mode bounce buffer segment (`bounce_seg`).
#[repr(C)]
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Regs16 {
    pub ax: u16,
    pub bx: u16,
    pub cx: u16,
    pub dx: u16,
    pub si: u16,
    pub di: u16,
    pub bp: u16,
    pub ds: u16,
    pub es: u16,
    pub flags: u16,
}

impl Regs16 {
    /// Carry flag bit in x86 `FLAGS`.
    pub const CF: u16 = 0x0001;
    /// Zero flag bit in x86 `FLAGS`.
    pub const ZF: u16 = 0x0040;

    /// Create a zeroed register packet with `DS` and `ES` initialized to the
    /// active real-mode data segment (`DGROUP` in RM16, `bounce_seg` in PM32).
    #[inline]
    pub fn new() -> Self {
        let seg = ds_seg();
        Self {
            ax: 0,
            bx: 0,
            cx: 0,
            dx: 0,
            si: 0,
            di: 0,
            bp: 0,
            ds: seg,
            es: seg,
            flags: 0,
        }
    }

    /// Create an all-zero register packet (including `ds = 0`, `es = 0`).
    #[inline]
    pub const fn zeroed() -> Self {
        Self {
            ax: 0,
            bx: 0,
            cx: 0,
            dx: 0,
            si: 0,
            di: 0,
            bp: 0,
            ds: 0,
            es: 0,
            flags: 0,
        }
    }

    /// Returns `true` if the Carry Flag (`CF`) was set by the interrupt.
    #[inline]
    pub const fn carry(&self) -> bool {
        (self.flags & Self::CF) != 0
    }

    /// Returns `true` if the Zero Flag (`ZF`) was set by the interrupt.
    #[inline]
    pub const fn zero(&self) -> bool {
        (self.flags & Self::ZF) != 0
    }

    #[inline]
    pub const fn al(&self) -> u8 {
        self.ax as u8
    }

    #[inline]
    pub const fn ah(&self) -> u8 {
        (self.ax >> 8) as u8
    }

    #[inline]
    pub const fn bl(&self) -> u8 {
        self.bx as u8
    }

    #[inline]
    pub const fn bh(&self) -> u8 {
        (self.bx >> 8) as u8
    }

    #[inline]
    pub const fn cl(&self) -> u8 {
        self.cx as u8
    }

    #[inline]
    pub const fn ch(&self) -> u8 {
        (self.cx >> 8) as u8
    }

    #[inline]
    pub const fn dl(&self) -> u8 {
        self.dx as u8
    }

    #[inline]
    pub const fn dh(&self) -> u8 {
        (self.dx >> 8) as u8
    }

    #[inline]
    pub fn set_ax_bytes(&mut self, ah: u8, al: u8) {
        self.ax = ((ah as u16) << 8) | (al as u16);
    }
}

/// Boot-info and 32-bit `cdecl` trampoline table populated by the `--hybrid`
/// launcher at flat virtual address [`DOS32_BOOT_INFO_ADDR`] (`0x0000_0800`).
///
/// Exact size is `112` bytes (`0x70`) with 4-byte alignment and zero padding.
/// Trampoline pointers are stored as 32-bit flat addresses so the struct layout
/// is identical across 16-bit, 32-bit, and 64-bit host builds.
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dos32BootInfo {
    /// Must equal [`DOS32_BOOT_MAGIC`] (`0x0132_3344`).
    pub magic: u32,
    /// ABI version (`1`).
    pub version: u32,
    /// Flat virtual entry address (`0x0000_1000`).
    pub entry_va: u32,
    /// Loaded 32-bit payload byte length.
    pub prog32_size: u32,
    /// Flat address immediately past `.bss`.
    pub bss_end: u32,
    /// 4 KiB-aligned start of managed 32-bit XMS heap.
    pub heap_base: u32,
    /// Exclusive upper bound of managed 32-bit heap (`stack_bottom - 4096`).
    pub heap_end: u32,
    /// Initial `ESP` top of 32-bit stack.
    pub stack_top: u32,
    /// Bottom of 64 KiB 32-bit stack (`stack_top - 65536`).
    pub stack_bottom: u32,
    /// Physical base address of locked XMS memory block.
    pub xms_base_phys: u32,
    /// Size of locked XMS allocation in KiB.
    pub xms_kb: u32,
    /// Free conventional DOS memory observed at launch in KiB.
    pub conv_free_kb: u32,
    /// Process DOS Program Segment Prefix (PSP) real-mode segment.
    pub psp_seg: u16,
    /// Real-mode segment of the 4 KiB conventional bounce buffer.
    pub bounce_seg: u16,
    /// Byte length of the real-mode bounce buffer (`4096`).
    pub bounce_size: u32,
    /// `1` if a hardware x87 FPU (387+) was detected, `0` otherwise.
    pub has_x87: u8,
    /// `1` when executing in 32-bit protected mode (`PM32`).
    pub is_pm32: u8,
    /// Reserved alignment field (`0`).
    pub _reserved: u16,
    /// `extern "C" fn(*mut Regs16)` for `INT 21h`.
    pub int21_fn: u32,
    /// `extern "C" fn(*mut Regs16)` for `INT 10h`.
    pub int10_fn: u32,
    /// `extern "C" fn(*mut Regs16)` for `INT 16h`.
    pub int16_fn: u32,
    /// `extern "C" fn(*mut Regs16)` for `INT 1Ah`.
    pub int1a_fn: u32,
    /// `extern "C" fn(handle: u32, ptr: *const u8, len: u32) -> i32`.
    pub write_handle_fn: u32,
    /// `extern "C" fn(seg: u32, off: u32) -> u32`.
    pub far_peek8_fn: u32,
    /// `extern "C" fn(seg: u32, off: u32, val: u32)`.
    pub far_poke8_fn: u32,
    /// `extern "C" fn(seg: u32, off: u32) -> u32`.
    pub far_peek16_fn: u32,
    /// `extern "C" fn(seg: u32, off: u32, val: u32)`.
    pub far_poke16_fn: u32,
    /// `extern "C" fn(dst_seg: u32, dst_off: u32, src_seg: u32, src_off: u32, len: u32)`.
    pub far_copy_fn: u32,
    /// `extern "C" fn(src_seg: u32, src_off: u32, dst: *mut u8, len: u32)`.
    pub rm_read_fn: u32,
    /// `extern "C" fn(dst_seg: u32, dst_off: u32, src: *const u8, len: u32)`.
    pub rm_write_fn: u32,
    /// `extern "C" fn(code: u32) -> !`.
    pub exit_fn: u32,
}

const _: () = assert!(core::mem::size_of::<Dos32BootInfo>() == 0x70);

// ---------------------------------------------------------------------------
// 16-bit Real-Mode (`RT.OBJ`) backend (also used for 64-bit host typechecking)
// ---------------------------------------------------------------------------

#[cfg(not(all(target_pointer_width = "32", target_os = "none")))]
mod imp {
    use super::Regs16;

    unsafe extern "C" {
        fn rust16_int21(regs: *mut Regs16);
        fn rust16_int10(regs: *mut Regs16);
        fn rust16_int16(regs: *mut Regs16);
        fn rust16_int1a(regs: *mut Regs16);
        fn rust16_int2f(regs: *mut Regs16);
        fn rust16_int67(regs: *mut Regs16);
        fn rust16_far_call_regs(entry_seg: u16, entry_off: u16, regs: *mut Regs16);
        fn rust16_psp_seg() -> u16;
        fn rust16_ds() -> u16;
        fn rust16_bss_end() -> u16;
        fn rust16_sp() -> u16;
        fn rust16_stack_top() -> u16;
        fn rust16_far_peek8(seg: u16, off: u16) -> u8;
        fn rust16_far_poke8(seg: u16, off: u16, val: u8);
        fn rust16_far_peek16(seg: u16, off: u16) -> u16;
        fn rust16_far_poke16(seg: u16, off: u16, val: u16);
        fn rust16_far_copy(dst_seg: u16, dst_off: u16, src_seg: u16, src_off: u16, len: u16);
        fn rust16_write_handle(handle: u16, ptr: *const u8, len: u16) -> i16;
        fn rust16_has_x87() -> u8;
        fn rust16_is_pm32() -> u8;
        fn rust16_exit(code: u8) -> !;
    }

    #[inline]
    pub unsafe fn int21(regs: &mut Regs16) {
        unsafe { rust16_int21(regs as *mut Regs16) }
    }

    #[inline]
    pub unsafe fn int10(regs: &mut Regs16) {
        unsafe { rust16_int10(regs as *mut Regs16) }
    }

    #[inline]
    pub unsafe fn int16(regs: &mut Regs16) {
        unsafe { rust16_int16(regs as *mut Regs16) }
    }

    #[inline]
    pub unsafe fn int1a(regs: &mut Regs16) {
        unsafe { rust16_int1a(regs as *mut Regs16) }
    }

    #[inline]
    pub unsafe fn int2f(regs: &mut Regs16) {
        unsafe { rust16_int2f(regs as *mut Regs16) }
    }

    #[inline]
    pub unsafe fn int67(regs: &mut Regs16) {
        unsafe { rust16_int67(regs as *mut Regs16) }
    }

    #[inline]
    pub unsafe fn far_call_regs(entry_seg: u16, entry_off: u16, regs: &mut Regs16) {
        unsafe { rust16_far_call_regs(entry_seg, entry_off, regs as *mut Regs16) }
    }

    #[inline]
    pub fn psp_seg() -> u16 {
        unsafe { rust16_psp_seg() }
    }

    #[inline]
    pub fn ds_seg() -> u16 {
        unsafe { rust16_ds() }
    }

    #[inline]
    pub fn bounce_seg() -> u16 {
        ds_seg()
    }

    #[inline]
    pub fn bounce_size() -> usize {
        0
    }

    #[inline]
    pub fn bss_end() -> u16 {
        unsafe { rust16_bss_end() }
    }

    #[inline]
    pub fn stack_ptr() -> u16 {
        unsafe { rust16_sp() }
    }

    #[inline]
    pub fn stack_top() -> u16 {
        unsafe { rust16_stack_top() }
    }

    #[inline]
    pub fn stack_ptr_usize() -> usize {
        stack_ptr() as usize
    }

    #[inline]
    pub fn heap_bounds(stack_reserve_16: u16) -> (usize, usize) {
        let start = bss_end() as usize;
        let top = stack_top();
        let sp = stack_ptr();
        let ceiling = top.min(sp).saturating_sub(stack_reserve_16) as usize;
        (start, ceiling.max(start))
    }

    #[inline]
    pub fn has_x87() -> bool {
        unsafe { rust16_has_x87() != 0 }
    }

    #[inline]
    pub fn is_pm32() -> bool {
        unsafe { rust16_is_pm32() != 0 }
    }

    #[inline]
    pub fn xms_kb() -> u32 {
        0
    }

    #[inline]
    pub fn xms_base_phys() -> u32 {
        0
    }

    #[inline]
    pub unsafe fn far_peek8(seg: u16, off: u16) -> u8 {
        unsafe { rust16_far_peek8(seg, off) }
    }

    #[inline]
    pub unsafe fn far_poke8(seg: u16, off: u16, val: u8) {
        unsafe { rust16_far_poke8(seg, off, val) }
    }

    #[inline]
    pub unsafe fn far_peek16(seg: u16, off: u16) -> u16 {
        unsafe { rust16_far_peek16(seg, off) }
    }

    #[inline]
    pub unsafe fn far_poke16(seg: u16, off: u16, val: u16) {
        unsafe { rust16_far_poke16(seg, off, val) }
    }

    #[inline]
    pub unsafe fn far_copy(dst_seg: u16, dst_off: u16, src_seg: u16, src_off: u16, len: u16) {
        if len == 0 {
            return;
        }
        unsafe { rust16_far_copy(dst_seg, dst_off, src_seg, src_off, len) }
    }

    #[inline]
    pub unsafe fn rm_read(src_seg: u16, src_off: u16, dst: &mut [u8]) {
        if dst.is_empty() {
            return;
        }
        let len = dst.len().min(u16::MAX as usize) as u16;
        unsafe {
            rust16_far_copy(
                ds_seg(),
                dst.as_mut_ptr() as usize as u16,
                src_seg,
                src_off,
                len,
            );
        }
    }

    #[inline]
    pub unsafe fn rm_write(dst_seg: u16, dst_off: u16, src: &[u8]) {
        if src.is_empty() {
            return;
        }
        let len = src.len().min(u16::MAX as usize) as u16;
        unsafe {
            rust16_far_copy(
                dst_seg,
                dst_off,
                ds_seg(),
                src.as_ptr() as usize as u16,
                len,
            );
        }
    }

    #[inline]
    pub unsafe fn write_handle_raw(handle: u16, ptr: *const u8, len: u16) -> i16 {
        if len == 0 {
            return 0;
        }
        unsafe { rust16_write_handle(handle, ptr, len) }
    }

    #[inline]
    pub unsafe fn write_handle_raw_slice(handle: u16, buf: &[u8]) -> i32 {
        if buf.is_empty() {
            return 0;
        }
        let len = buf.len().min(32767) as u16;
        unsafe { rust16_write_handle(handle, buf.as_ptr(), len) as i32 }
    }

    #[inline]
    pub fn exit(code: u8) -> ! {
        unsafe { rust16_exit(code) }
    }
}

// ---------------------------------------------------------------------------
// 32-bit Protected-Mode (`Dos32BootInfo` at `0x0000_0800`) backend
// ---------------------------------------------------------------------------

#[cfg(all(target_pointer_width = "32", target_os = "none"))]
mod imp {
    use super::{DOS32_BOOT_INFO_ADDR, Dos32BootInfo, Regs16};

    #[inline]
    pub fn boot_info() -> &'static Dos32BootInfo {
        unsafe { &*(DOS32_BOOT_INFO_ADDR as *const Dos32BootInfo) }
    }

    #[inline]
    pub unsafe fn int21(regs: &mut Regs16) {
        let f: unsafe extern "C" fn(*mut Regs16) = unsafe {
            core::mem::transmute::<usize, unsafe extern "C" fn(*mut Regs16)>(
                boot_info().int21_fn as usize,
            )
        };
        unsafe { f(regs as *mut Regs16) }
    }

    #[inline]
    pub unsafe fn int10(regs: &mut Regs16) {
        let f: unsafe extern "C" fn(*mut Regs16) = unsafe {
            core::mem::transmute::<usize, unsafe extern "C" fn(*mut Regs16)>(
                boot_info().int10_fn as usize,
            )
        };
        unsafe { f(regs as *mut Regs16) }
    }

    #[inline]
    pub unsafe fn int16(regs: &mut Regs16) {
        let f: unsafe extern "C" fn(*mut Regs16) = unsafe {
            core::mem::transmute::<usize, unsafe extern "C" fn(*mut Regs16)>(
                boot_info().int16_fn as usize,
            )
        };
        unsafe { f(regs as *mut Regs16) }
    }

    #[inline]
    pub unsafe fn int1a(regs: &mut Regs16) {
        let f: unsafe extern "C" fn(*mut Regs16) = unsafe {
            core::mem::transmute::<usize, unsafe extern "C" fn(*mut Regs16)>(
                boot_info().int1a_fn as usize,
            )
        };
        unsafe { f(regs as *mut Regs16) }
    }

    #[inline]
    pub unsafe fn int2f(_regs: &mut Regs16) {}

    #[inline]
    pub unsafe fn int67(_regs: &mut Regs16) {}

    #[inline]
    pub unsafe fn far_call_regs(_entry_seg: u16, _entry_off: u16, _regs: &mut Regs16) {}

    #[inline]
    pub fn psp_seg() -> u16 {
        boot_info().psp_seg
    }

    #[inline]
    pub fn ds_seg() -> u16 {
        boot_info().bounce_seg
    }

    #[inline]
    pub fn bounce_seg() -> u16 {
        boot_info().bounce_seg
    }

    #[inline]
    pub fn bounce_size() -> usize {
        boot_info().bounce_size as usize
    }

    #[inline]
    pub fn bss_end() -> u16 {
        boot_info().bss_end as u16
    }

    #[inline]
    pub fn stack_ptr() -> u16 {
        stack_ptr_usize() as u16
    }

    #[inline]
    pub fn stack_top() -> u16 {
        boot_info().stack_top as u16
    }

    #[inline]
    pub fn stack_ptr_usize() -> usize {
        let esp: usize;
        unsafe {
            core::arch::asm!(
                "mov {}, esp",
                out(reg) esp,
                options(nomem, nostack, preserves_flags),
            );
        }
        esp
    }

    #[inline]
    pub fn heap_bounds(_stack_reserve_16: u16) -> (usize, usize) {
        let info = boot_info();
        let start = info.heap_base as usize;
        let end = info.heap_end as usize;
        (start, end.max(start))
    }

    #[inline]
    pub fn has_x87() -> bool {
        boot_info().has_x87 != 0
    }

    #[inline]
    pub fn is_pm32() -> bool {
        boot_info().is_pm32 != 0
    }

    #[inline]
    pub fn xms_kb() -> u32 {
        boot_info().xms_kb
    }

    #[inline]
    pub fn xms_base_phys() -> u32 {
        boot_info().xms_base_phys
    }

    #[inline]
    pub unsafe fn far_peek8(seg: u16, off: u16) -> u8 {
        let f: unsafe extern "C" fn(u32, u32) -> u32 = unsafe {
            core::mem::transmute::<usize, unsafe extern "C" fn(u32, u32) -> u32>(
                boot_info().far_peek8_fn as usize,
            )
        };
        unsafe { f(seg as u32, off as u32) as u8 }
    }

    #[inline]
    pub unsafe fn far_poke8(seg: u16, off: u16, val: u8) {
        let f: unsafe extern "C" fn(u32, u32, u32) = unsafe {
            core::mem::transmute::<usize, unsafe extern "C" fn(u32, u32, u32)>(
                boot_info().far_poke8_fn as usize,
            )
        };
        unsafe { f(seg as u32, off as u32, val as u32) }
    }

    #[inline]
    pub unsafe fn far_peek16(seg: u16, off: u16) -> u16 {
        let f: unsafe extern "C" fn(u32, u32) -> u32 = unsafe {
            core::mem::transmute::<usize, unsafe extern "C" fn(u32, u32) -> u32>(
                boot_info().far_peek16_fn as usize,
            )
        };
        unsafe { f(seg as u32, off as u32) as u16 }
    }

    #[inline]
    pub unsafe fn far_poke16(seg: u16, off: u16, val: u16) {
        let f: unsafe extern "C" fn(u32, u32, u32) = unsafe {
            core::mem::transmute::<usize, unsafe extern "C" fn(u32, u32, u32)>(
                boot_info().far_poke16_fn as usize,
            )
        };
        unsafe { f(seg as u32, off as u32, val as u32) }
    }

    #[inline]
    pub unsafe fn far_copy(dst_seg: u16, dst_off: u16, src_seg: u16, src_off: u16, len: u16) {
        if len == 0 {
            return;
        }
        let f: unsafe extern "C" fn(u32, u32, u32, u32, u32) = unsafe {
            core::mem::transmute::<usize, unsafe extern "C" fn(u32, u32, u32, u32, u32)>(
                boot_info().far_copy_fn as usize,
            )
        };
        unsafe {
            f(
                dst_seg as u32,
                dst_off as u32,
                src_seg as u32,
                src_off as u32,
                len as u32,
            )
        }
    }

    #[inline]
    pub unsafe fn rm_read(src_seg: u16, src_off: u16, dst: &mut [u8]) {
        if dst.is_empty() {
            return;
        }
        let f: unsafe extern "C" fn(u32, u32, *mut u8, u32) = unsafe {
            core::mem::transmute::<usize, unsafe extern "C" fn(u32, u32, *mut u8, u32)>(
                boot_info().rm_read_fn as usize,
            )
        };
        unsafe {
            f(
                src_seg as u32,
                src_off as u32,
                dst.as_mut_ptr(),
                dst.len() as u32,
            )
        }
    }

    #[inline]
    pub unsafe fn rm_write(dst_seg: u16, dst_off: u16, src: &[u8]) {
        if src.is_empty() {
            return;
        }
        let f: unsafe extern "C" fn(u32, u32, *const u8, u32) = unsafe {
            core::mem::transmute::<usize, unsafe extern "C" fn(u32, u32, *const u8, u32)>(
                boot_info().rm_write_fn as usize,
            )
        };
        unsafe {
            f(
                dst_seg as u32,
                dst_off as u32,
                src.as_ptr(),
                src.len() as u32,
            )
        }
    }

    #[inline]
    pub unsafe fn write_handle_raw(handle: u16, ptr: *const u8, len: u16) -> i16 {
        if len == 0 {
            return 0;
        }
        let f: unsafe extern "C" fn(u32, *const u8, u32) -> i32 = unsafe {
            core::mem::transmute::<usize, unsafe extern "C" fn(u32, *const u8, u32) -> i32>(
                boot_info().write_handle_fn as usize,
            )
        };
        unsafe { f(handle as u32, ptr, len as u32) as i16 }
    }

    #[inline]
    pub unsafe fn write_handle_raw_slice(handle: u16, buf: &[u8]) -> i32 {
        if buf.is_empty() {
            return 0;
        }
        let f: unsafe extern "C" fn(u32, *const u8, u32) -> i32 = unsafe {
            core::mem::transmute::<usize, unsafe extern "C" fn(u32, *const u8, u32) -> i32>(
                boot_info().write_handle_fn as usize,
            )
        };
        let len = buf.len().min(0x4000_0000) as u32;
        unsafe { f(handle as u32, buf.as_ptr(), len) }
    }

    #[inline]
    pub fn exit(code: u8) -> ! {
        let f: unsafe extern "C" fn(u32) -> ! = unsafe {
            core::mem::transmute::<usize, unsafe extern "C" fn(u32) -> !>(
                boot_info().exit_fn as usize,
            )
        };
        unsafe { f(code as u32) }
    }
}

/// Borrow the launcher's [`Dos32BootInfo`] table when executing in 32-bit protected mode.
#[cfg(all(target_pointer_width = "32", target_os = "none"))]
#[inline]
pub fn boot_info() -> &'static Dos32BootInfo {
    imp::boot_info()
}

/// Invoke DOS `INT 21h` with the given register packet.
///
/// # Safety
/// Caller must uphold the DOS interrupt preconditions for the chosen `AH`/`AX`
/// service and ensure any pointers in registers refer to valid real-mode memory.
#[inline]
pub unsafe fn int21(regs: &mut Regs16) {
    unsafe { imp::int21(regs) }
}

/// Invoke BIOS video `INT 10h` with the given register packet.
///
/// # Safety
/// Caller must uphold BIOS `INT 10h` preconditions.
#[inline]
pub unsafe fn int10(regs: &mut Regs16) {
    unsafe { imp::int10(regs) }
}

/// Invoke BIOS keyboard `INT 16h` with the given register packet.
///
/// # Safety
/// Caller must uphold BIOS `INT 16h` preconditions.
#[inline]
pub unsafe fn int16(regs: &mut Regs16) {
    unsafe { imp::int16(regs) }
}

/// Invoke BIOS clock/timer `INT 1Ah` with the given register packet.
///
/// # Safety
/// Caller must uphold BIOS `INT 1Ah` preconditions.
#[inline]
pub unsafe fn int1a(regs: &mut Regs16) {
    unsafe { imp::int1a(regs) }
}

/// Invoke DOS multiplex interrupt `INT 2Fh` (16-bit real mode; no-op in PM32).
///
/// # Safety
/// Caller must verify the target `INT 2Fh` handler exists and uphold its ABI.
#[inline]
pub unsafe fn int2f(regs: &mut Regs16) {
    unsafe { imp::int2f(regs) }
}

/// Invoke LIM EMS `INT 67h` (16-bit real mode; no-op in PM32).
///
/// # Safety
/// Caller MUST verify a valid EMS driver is installed (non-null IVT vector at
/// `0000:019Ch` and `"EMMXXXX0"` device signature at `seg:000Ah`) before calling!
#[inline]
pub unsafe fn int67(regs: &mut Regs16) {
    unsafe { imp::int67(regs) }
}

/// Execute a 16-bit real-mode `CALL FAR entry_seg:entry_off` with `*regs` loaded
/// and capture all returned registers + `FLAGS` back into `*regs` (no-op in PM32).
///
/// # Safety
/// `entry_seg:entry_off` must be a valid 16-bit far procedure (e.g., XMS driver entry).
#[inline]
pub unsafe fn far_call_regs(entry_seg: u16, entry_off: u16, regs: &mut Regs16) {
    unsafe { imp::far_call_regs(entry_seg, entry_off, regs) }
}

/// Return the segment address of this process's DOS Program Segment Prefix (PSP).
#[inline]
pub fn psp_seg() -> u16 {
    imp::psp_seg()
}

/// Return the active real-mode data segment (`DGROUP` in RM16, `bounce_seg` in PM32).
#[inline]
pub fn ds_seg() -> u16 {
    imp::ds_seg()
}

/// Return the real-mode bounce buffer segment (`bounce_seg` in PM32, `DGROUP` in RM16).
#[inline]
pub fn bounce_seg() -> u16 {
    imp::bounce_seg()
}

/// Return the real-mode bounce buffer size in bytes (`4096` in PM32, `0` in RM16).
#[inline]
pub fn bounce_size() -> usize {
    imp::bounce_size()
}

/// Return the near offset immediately past `.bss` (low 16 bits in PM32).
#[inline]
pub fn bss_end() -> u16 {
    imp::bss_end()
}

/// Return the current 16-bit stack pointer `SP` (low 16 bits of `ESP` in PM32).
#[inline]
pub fn stack_ptr() -> u16 {
    imp::stack_ptr()
}

/// Return the initial top-of-stack offset (low 16 bits in PM32).
#[inline]
pub fn stack_top() -> u16 {
    imp::stack_top()
}

/// Return the live CPU stack pointer (`SP` in RM16, `ESP` in PM32) as `usize`.
#[inline]
pub fn stack_ptr_usize() -> usize {
    imp::stack_ptr_usize()
}

/// Return `(heap_start, heap_end)` bounds for the managed allocator.
///
/// In 16-bit real mode this spans `[bss_end .. min(stack_top, SP) - stack_reserve_16)`.
/// In 32-bit protected mode this uses the launcher's XMS `[heap_base .. heap_end)`.
#[inline]
pub fn heap_bounds(stack_reserve_16: u16) -> (usize, usize) {
    imp::heap_bounds(stack_reserve_16)
}

/// Returns `true` if a hardware x87 FPU (8087 / 80287 / 80387+) was detected at startup.
#[inline]
pub fn has_x87() -> bool {
    imp::has_x87()
}

/// Returns `true` if executing in 32-bit protected mode (`PM32`), `false` in 16-bit real mode.
#[inline]
pub fn is_pm32() -> bool {
    imp::is_pm32()
}

/// Return XMS extended memory allocated to this process in KiB (`0` in RM16).
#[inline]
pub fn xms_kb() -> u32 {
    imp::xms_kb()
}

/// Return physical base address of the locked XMS block (`0` in RM16).
#[inline]
pub fn xms_base_phys() -> u32 {
    imp::xms_base_phys()
}

/// Read one byte from real-mode address `seg:off`.
///
/// # Safety
/// `seg:off` must be readable in real mode.
#[inline]
pub unsafe fn far_peek8(seg: u16, off: u16) -> u8 {
    unsafe { imp::far_peek8(seg, off) }
}

/// Write one byte to real-mode address `seg:off`.
///
/// # Safety
/// `seg:off` must be writable and must not corrupt DOS or program state.
#[inline]
pub unsafe fn far_poke8(seg: u16, off: u16, val: u8) {
    unsafe { imp::far_poke8(seg, off, val) }
}

/// Read one little-endian 16-bit word from real-mode address `seg:off`.
///
/// # Safety
/// `seg:off..off+2` must be readable in real mode.
#[inline]
pub unsafe fn far_peek16(seg: u16, off: u16) -> u16 {
    unsafe { imp::far_peek16(seg, off) }
}

/// Write one little-endian 16-bit word to real-mode address `seg:off`.
///
/// # Safety
/// `seg:off..off+2` must be writable and must not corrupt DOS or program state.
#[inline]
pub unsafe fn far_poke16(seg: u16, off: u16, val: u16) {
    unsafe { imp::far_poke16(seg, off, val) }
}

/// Copy `len` bytes from real-mode `src_seg:src_off` to real-mode `dst_seg:dst_off`.
///
/// # Safety
/// Source and destination ranges must be valid and non-overlapping (forward copy).
#[inline]
pub unsafe fn far_copy(dst_seg: u16, dst_off: u16, src_seg: u16, src_off: u16, len: u16) {
    unsafe { imp::far_copy(dst_seg, dst_off, src_seg, src_off, len) }
}

/// Copy `dst.len()` bytes from real-mode `src_seg:src_off` into the process's
/// native address space (`DGROUP` in RM16, flat 32-bit XMS in PM32).
///
/// # Safety
/// Real-mode source range `src_seg:src_off..+dst.len()` must be readable and
/// must not overlap `dst`.
#[inline]
pub unsafe fn rm_read(src_seg: u16, src_off: u16, dst: &mut [u8]) {
    unsafe { imp::rm_read(src_seg, src_off, dst) }
}

/// Copy `src.len()` bytes from the process's native address space (`DGROUP` in RM16,
/// flat 32-bit XMS in PM32) to real-mode `dst_seg:dst_off`.
///
/// # Safety
/// Real-mode destination range `dst_seg:dst_off..+src.len()` must be writable and
/// must not overlap `src`.
#[inline]
pub unsafe fn rm_write(dst_seg: u16, dst_off: u16, src: &[u8]) {
    unsafe { imp::rm_write(dst_seg, dst_off, src) }
}

/// Write up to `len` (`<= 32767`) bytes directly to DOS `handle`.
///
/// Returns non-negative byte count on success, or `-dos_error` on failure.
/// Returns `0` immediately when `len == 0` so DOS `INT 21h/40h` (`CX = 0`)
/// cannot truncate the file.
///
/// # Safety
/// `ptr..ptr+len` must be valid for reads in the active address space.
#[inline]
pub unsafe fn write_handle_raw(handle: u16, ptr: *const u8, len: u16) -> i16 {
    unsafe { imp::write_handle_raw(handle, ptr, len) }
}

/// Write `buf` directly to DOS `handle` via the active runtime's fast path
/// (auto-chunked through the 4 KiB RM bounce buffer in PM32).
///
/// Returns non-negative byte count on success, or `-dos_error` on failure.
///
/// # Safety
/// `handle` must be a valid DOS file handle.
#[inline]
pub unsafe fn write_handle_raw_slice(handle: u16, buf: &[u8]) -> i32 {
    unsafe { imp::write_handle_raw_slice(handle, buf) }
}

/// Terminate the DOS process immediately with `ERRORLEVEL = code` via `INT 21h/4Ch`
/// (cleanly switching PM->RM, disabling A20, and freeing XMS first in PM32).
#[inline]
pub fn exit(code: u8) -> ! {
    imp::exit(code)
}
