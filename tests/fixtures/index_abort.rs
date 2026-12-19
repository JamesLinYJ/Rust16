//! Each argument must hit a real bounds or divide assertion.
//! Reading past a table or continuing after a failed check prints '!'.
#![no_std]
#![no_main]
use core::hint::black_box;

unsafe extern "Rust" {
    fn putch(c: u16) -> u16;
    fn rust16_psp_seg() -> u16;
    fn rust16_far_peek8(seg: u16, off: u16) -> u8;
}

#[inline(never)]
fn choose(x: u16, key: u8) -> u16 {
    let table = black_box([0x1122u16; 63]);
    match key {
        b'A' => table[(x & 63) as usize],
        b'B' => table[(x % 64) as usize],
        b'C' => table[((x & 31) * 2 + 1) as usize],
        b'D' => {
            let mut n = x & 31;
            let p = black_box(&raw mut n);
            unsafe {
                *p = x;
            }
            table[n as usize]
        }
        b'E' => {
            let mut n = x & 31;
            if black_box(true) {
                n = x;
            }
            table[n as usize]
        }
        b'F' => table[black_box(-1i16) as usize],
        b'G' => table[(x.wrapping_sub(64)) as usize],
        b'H' => {
            let mut n = x & 31;
            for _ in 0..black_box(2u16) {
                n = n.wrapping_add(16);
            }
            table[n as usize]
        }
        b'I' => table[((x as u8) as u16) as usize],
        b'J' => return 0xfe42 / (x & 64),
        b'K' => return 0xa125 % ((x & 63).wrapping_sub(63)),
        b'L' => (black_box(u32::MAX) / ((x & 64) as u32)) as u16,
        b'M' => (black_box(u64::MAX) % ((x & 64) as u64)) as u16,
        b'N' => (black_box(u128::MAX) / ((x & 64) as u128)) as u16,
        b'O' => (black_box(u128::MAX) % ((x & 64) as u128)) as u16,
        _ => return 0,
    }
}

#[unsafe(no_mangle)]
pub fn main16() -> u16 {
    let psp = unsafe { rust16_psp_seg() };
    let len = u16::from(unsafe { rust16_far_peek8(psp, 0x80) });
    let key = unsafe { rust16_far_peek8(psp, 0x80 + len) };
    unsafe { putch(u16::from(key)) };
    black_box(choose(black_box(63), key));
    unsafe { putch(b'!' as u16) };
    0
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    unsafe { core::arch::asm!("mov ax, 4c65h", "int 21h", options(noreturn)) }
}
