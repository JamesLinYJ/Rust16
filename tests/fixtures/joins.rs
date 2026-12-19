//! Late predecessors must invalidate an earlier constant or code selection.
#![cfg_attr(target_pointer_width = "16", no_std, no_main)]
use core::hint::black_box;

#[path = "workload_io.rs"]
mod io;

#[inline(never)]
fn wrapping_mul(a: u64, b: u64) -> u64 {
    a.wrapping_add(b) ^ 0x9e37_9b97
}

#[inline(never)]
fn diamond(a: u64, b: u16) -> u64 {
    let factor;
    if b & 1 == 0 {
        factor = 7;
    } else if b & 2 == 0 {
        factor = 255 << 16;
    } else {
        factor = (b as u64) + 1;
    }
    a.wrapping_mul(factor)
        ^ a.wrapping_div(factor)
        ^ factor.wrapping_mul(a.rotate_right(11))
        ^ wrapping_mul(a, 7)
}

#[inline(never)]
fn backedge(mut a: u128, count: u16) -> u128 {
    let mut factor = 257u128;
    for k in 0..count {
        let p = a.wrapping_mul(factor);
        let r = a % factor;
        a = p.rotate_right(39) ^ (r << 16);
        factor = if k & 1 == 0 { 3 << 32 } else { 601 };
    }
    a
}

#[inline(never)]
fn borrowed(x: u64, salt: u16) -> u64 {
    let mut divisor = 3u64;
    let p = black_box(&raw mut divisor);
    // The pointer targets this initialized local for the entire call.
    unsafe {
        *p = u64::from(salt) + 5;
    }
    x.wrapping_div(divisor) ^ x.wrapping_mul(divisor)
}

#[inline(never)]
fn project(input: &(i128, i128), out: &mut (i128, i128)) {
    out.0 = input.0.wrapping_mul(65535 << 32);
    out.1 = input.1.wrapping_div(-1);
}

#[inline(never)]
fn joins(n: u16) -> u32 {
    let mut h = 0u64;
    for i in 0..n {
        let x = black_box(u64::MAX.wrapping_sub((i as u64) << 37));
        let y = backedge((x as u128) << 64 | x as u128, (i & 3) + 1);
        h = h.rotate_left(11) ^ diamond(x, i) ^ borrowed(x, i);
        h = h.wrapping_add((y >> 64) as u64 ^ y as u64);
    }
    h as u32 ^ (h >> 32) as u32
}

#[inline(never)]
fn flags(n: u16) -> u32 {
    let mut h = 0u32;
    for i in 0..n {
        let x = black_box(match i & 7 {
            0 => i128::MIN,
            1 => i128::MIN + 1,
            2 => i128::MAX,
            3 => -1,
            4 => 0,
            5 => 1,
            _ => 0x7654_0123_ef43_8899_0000_468d_ab13_77b9i128 >> (i & 15),
        });
        let mut out = (0, 0);
        project(&(x, x), &mut out);
        let (q, a) = x.overflowing_div(-1);
        let (r, b) = x.overflowing_rem(-1);
        let c = (x as u128).overflowing_div(257 << 32);
        let d = (x as u128).overflowing_rem(37);
        let e = (x as i64).overflowing_rem(-1).1;
        let f = (x as i64).overflowing_div(1);
        h = h.rotate_left(9) ^ (q ^ r ^ f.0 as i128) as u32;
        h = h.wrapping_add((out.0 >> 64) as u32 ^ (out.1 >> 96) as u32);
        h ^= (c.0 ^ d.0) as u32;
        h ^= u32::from(a)
            | u32::from(b) << 1
            | u32::from(c.1) << 2
            | u32::from(d.1) << 3
            | u32::from(e) << 4
            | u32::from(f.1) << 5;
    }
    h
}

fn run() {
    io::measure(joins, 16);
    io::measure(flags, 16);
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
