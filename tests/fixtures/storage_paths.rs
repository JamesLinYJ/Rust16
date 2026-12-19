//! Same typed integer operations on the host and the 16-bit backend.
//! All overflow and shift behavior is explicit.
#![cfg_attr(target_pointer_width = "16", no_std, no_main)]

use core::hint::black_box;

#[inline(never)]
fn select(a: u16, b: u16) -> u16 {
    if a < b { a.wrapping_sub(1) } else { b ^ 0xa103 }
}

#[inline(never)]
fn narrow(x: u32) -> u8 {
    x.wrapping_mul(0x1020_3041) as u8
}

#[inline(never)]
fn scaled(x: i16, y: i16) -> i32 {
    i32::from(x).wrapping_mul(i32::from(y)).wrapping_add(123)
}

#[inline(never)]
fn pair(x: u16, y: u16) -> u16 {
    if y == 0 {
        return x;
    }
    select(y, x)
}

#[inline(never)]
fn modify(p: &mut u16, mask: u16) -> u16 {
    let orig = *p;
    *p = orig.wrapping_add(mask);
    orig.rotate_left(3)
}

#[inline(never)]
fn keep(x: u16, y: u16) -> u16 {
    let a = x.wrapping_mul(23);
    let b = y.rotate_left(u32::from(x & 15));
    let c = a ^ b;
    let d = c.wrapping_add(y);
    #[cfg(target_pointer_width = "16")]
    let (sum, diff) = {
        let sum: u16;
        let diff: u16;
        // Separate simultaneous inputs and late outputs overlap in AX.
        unsafe {
            core::arch::asm!(
                "mov dx, ax",
                "add ax, cx",
                "sub dx, cx",
                in("ax") a,
                in("cx") b,
                lateout("ax") sum,
                lateout("dx") diff,
                options(nomem, nostack)
            );
        }
        (sum, diff)
    };
    #[cfg(not(target_pointer_width = "16"))]
    let (sum, diff) = (a.wrapping_add(b), a.wrapping_sub(b));
    sum.wrapping_mul(c) ^ diff.wrapping_add(d)
}

pub fn exercise(seed: u32) -> u32 {
    let mut x = black_box(seed);
    let mut y = 0x85e7u16;
    let mut words = [0xaaaa, 0x1090, 0x8000, 0xffff];
    for i in 0..73u16 {
        let lo = x as u16;
        let hi = (x >> 16) as u16;
        let idx = usize::from((lo ^ i) & 3);
        let z = keep(lo, hi);
        let m = modify(black_box(&mut words[idx]), z);
        let flag = u16::from((m as i16) >= (lo as i16));
        let q = pair(m ^ y, hi);
        let product = scaled(q as i16, (lo | 1) as i16);
        y = q ^ u16::from(narrow(x)) ^ words[idx] ^ flag;
        x = (product as u32)
            .wrapping_add(u32::from(y) << 16)
            .wrapping_add(x.rotate_right(u32::from(i & 31)));
    }
    x ^ u32::from(y)
}

#[cfg(target_pointer_width = "16")]
#[unsafe(no_mangle)]
pub fn main16() -> u16 {
    unsafe extern "Rust" {
        fn putch(c: u16) -> u16;
    }
    for seed in [0, 1, 0x8000_0000, 0xff00_00ff, 0xffff_ffff] {
        let x = exercise(seed);
        for j in (0..8).rev() {
            let digit = ((x >> (j * 4)) & 15) as u16;
            unsafe { putch(if digit < 10 { 48 + digit } else { 55 + digit }) };
        }
        unsafe { putch(32) };
    }
    0
}

#[cfg(target_pointer_width = "16")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    loop {}
}
