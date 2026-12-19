//! Structural conversions across the scalar and hidden-result ABIs.
//! The output incorporates low, middle and high words (including sign fill).
#![cfg_attr(target_pointer_width = "16", no_std, no_main)]
use core::hint::black_box;
#[path = "workload_io.rs"]
mod io;

#[inline(never)]
fn digest128(x: u128) -> u32 {
    let a = x as u32;
    let b = (x >> 32) as u32;
    let c = (x >> 64) as u32;
    let d = (x >> 96) as u32;
    a.wrapping_add(b.rotate_left(7)) ^ c.wrapping_sub(d.rotate_left(19))
}

#[inline(never)]
fn signed_inputs(a: i8, b: i16, c: i32, d: i64) -> u128 {
    (a as u128)
        .wrapping_sub(b as u128)
        .wrapping_add((c as u128) ^ !(d as u128))
}

#[inline(never)]
fn unsigned_inputs(a: u8, b: u16, c: u32, d: u64) -> u128 {
    u128::from(a)
        .wrapping_sub(u128::from(b))
        .wrapping_add(u128::from(c) ^ u128::from(!d))
}

#[inline(never)]
fn widen(n: u16) -> u32 {
    let mut h = 0u32;
    let mut k = black_box(0x8000_0000_0000_0000u64);
    for i in 0..n {
        let a = i as u8;
        let b = (k >> 48) as u16;
        let c = k as u32;
        h = h.rotate_left(3) ^ digest128(signed_inputs(a as i8, b as i16, c as i32, k as i64));
        h = h.wrapping_add(digest128(unsigned_inputs(a, b, c, k)));
        k = k.wrapping_add(0x8357_1ac4_7fff_ffff);
    }
    h
}

#[inline(never)]
fn split(x: u128) -> u32 {
    let a = black_box(x as u8);
    let b = black_box(x as u16);
    let c = black_box(x as u32);
    let d = black_box(x as u64);
    u32::from(a) ^ u32::from(b).rotate_left(3) ^ c.rotate_left(5) ^ (d >> 32) as u32
}
#[inline(never)]
fn truncate(n: u16) -> u32 {
    let mut h = 0u32;
    let mut k = black_box(u128::MAX);
    for _ in 0..n {
        h = h.rotate_left(9) ^ split(k);
        k = k.wrapping_add(0x78a5_15ce_0000_8000_0ffc_e154_300d_fa01);
    }
    h
}

#[inline(never)]
fn reverse_sign(x: f64) -> f64 {
    -x
}

#[inline(never)]
fn complement(x: u128) -> u128 {
    !x
}

#[inline(never)]
fn unary(n: u16) -> u32 {
    let mut h = 0u32;
    let mut k = black_box(1u128 << 127);
    for i in 0..n {
        let raw = match i & 15 {
            0 => 0,
            1 => 1 << 63,
            2 => 0x7ff0_0000_0000_0000,
            3 => 0x7ff8_0001_4567_89ab,
            4 => 1,
            5 => u64::MAX,
            _ => k as u64,
        };
        let r = reverse_sign(f64::from_bits(raw)).to_bits();
        h = h.rotate_left(11) ^ digest128(complement(k));
        h = h.wrapping_add(r as u32) ^ ((r >> 32) as u32).rotate_left(1);
        k = k.wrapping_add(0x8123_4567_89ab_cdef_8000_0000_0000_0001);
    }
    h
}

fn run() {
    io::measure(widen, 512);
    io::measure(truncate, 1024);
    io::measure(unary, 512);
}

#[cfg(not(target_pointer_width = "16"))]
fn main() {
    run();
}

#[cfg(target_pointer_width = "16")]
#[unsafe(no_mangle)]
pub fn main16() -> u16 {
    run();
    0
}
