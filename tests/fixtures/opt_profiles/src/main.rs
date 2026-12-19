#![no_std]
#![no_main]

unsafe extern "Rust" {
    fn putch(c: u16) -> u16;
}

#[unsafe(no_mangle)]
pub fn main16() -> u16 {
    let level = env!("LEVEL").as_bytes()[0];
    let debug = if cfg!(debug_assertions) { b'D' } else { b'R' };
    for c in [b'O', level, b' ', debug, b' ', b'O', b'K'] {
        unsafe { putch(u16::from(c)) };
    }
    0
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    loop {}
}
