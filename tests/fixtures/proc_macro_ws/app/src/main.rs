#![no_std]
#![no_main]

use pm_macros::{TagName, make_magic};

include!(concat!(env!("OUT_DIR"), "/generated.rs"));

unsafe extern "Rust" {
    fn putch(c: u16) -> u16;
}

fn write_bytes(s: &[u8]) {
    let mut i = 0;
    while i < s.len() {
        unsafe {
            putch(u16::from(s[i]));
        }
        i += 1;
    }
}

#[derive(TagName)]
struct DosDevice {
    id: u16,
}

#[cfg(has_build_rs)]
const HAS_CFG: bool = true;
#[cfg(not(has_build_rs))]
const HAS_CFG: bool = false;

#[unsafe(no_mangle)]
pub fn main16() -> u16 {
    let dev = DosDevice { id: make_magic!() };
    if !HAS_CFG
        || BUILD_RS_CODE != 777
        || dev.id != 0x2A2A
        || dev.tag_name().as_bytes() != b"DosDevice"
    {
        write_bytes(b"PM FAIL\r\n");
        return 1;
    }
    #[cfg(feature = "bonus")]
    write_bytes(b"PM_BONUS PASS\r\n");
    #[cfg(not(feature = "bonus"))]
    write_bytes(b"PM_DEFAULT PASS\r\n");
    0
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    write_bytes(b"PM PANIC\r\n");
    loop {}
}
