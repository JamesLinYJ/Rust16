//! Output one hexadecimal result and elapsed BIOS timer ticks for each call.
//! Only the measured routine runs between the two timer samples.
#[cfg(target_pointer_width = "16")]
#[inline(never)]
fn ticks() -> u32 {
    let (hi, lo): (u16, u16);
    unsafe {
        core::arch::asm!("xor ah, ah", "int 0x1a",
            out("ax") _, out("cx") hi, out("dx") lo, options(nostack));
    }
    u32::from(hi) << 16 | u32::from(lo)
}

#[cfg(target_pointer_width = "16")]
fn hex(value: u32) {
    unsafe extern "Rust" {
        fn putch(c: u16) -> u16;
    }
    for k in (0..8).rev() {
        let v = ((value >> (4 * k)) & 15) as u16;
        unsafe { putch(if v < 10 { 48 + v } else { 55 + v }) };
    }
}

#[inline(never)]
pub fn measure(work: fn(u16) -> u32, rounds: u16) {
    #[cfg(target_pointer_width = "16")]
    let start = ticks();
    let result = work(core::hint::black_box(rounds));
    #[cfg(target_pointer_width = "16")]
    {
        let elapsed = ticks().wrapping_sub(start);
        unsafe extern "Rust" {
            fn putch(c: u16) -> u16;
        }
        hex(result);
        unsafe {
            putch(32);
        }
        hex(elapsed);
        unsafe {
            putch(13);
            putch(10);
        }
    }
    #[cfg(not(target_pointer_width = "16"))]
    println!("{result:08X}");
}

#[cfg(target_pointer_width = "16")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    unsafe { core::arch::asm!("mov ax, 4c65h", "int 21h", options(noreturn)) }
}
