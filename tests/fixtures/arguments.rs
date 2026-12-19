//! Odd and even aggregates, by-value scalar arguments, indirect calls and sret.
#![cfg_attr(target_pointer_width = "16", no_std, no_main)]
use core::hint::black_box;
#[path = "workload_io.rs"]
mod io;

#[derive(Clone, Copy)]
#[repr(C)]
pub struct Small(u16, u16, u16);
#[derive(Clone, Copy)]
#[repr(C)]
pub struct Pair(Small, Small);
#[derive(Clone, Copy)]
#[repr(C)]
pub struct Odd([u8; 7]);

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn mix_argument(x: u64, salt: u16) -> u16 {
    let a = (x as u16).wrapping_add((x >> 32) as u16);
    let b = (x >> 16) as u16 ^ (x >> 48) as u16;
    (salt ^ a.rotate_left(3)).wrapping_add(b.rotate_left(9))
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn consume_argument(salt: u16, x: u128, y: u64) -> u16 {
    mix_argument(
        y,
        mix_argument(x as u64, mix_argument((x >> 64) as u64, salt)),
    )
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn pack_argument(a: Small, x: u64, b: Pair, y: Odd, salt: u16) -> Pair {
    let r = mix_argument(x, salt);
    let p = u16::from(y.0[1]) | (u16::from(y.0[6]) << 8);
    let q = u16::from(y.0[0] ^ y.0[2] ^ y.0[3] ^ y.0[4] ^ y.0[5]);
    Pair(
        Small(r ^ a.1, b.1.2.wrapping_add(a.0), b.1.0.rotate_left(3) ^ a.2),
        Small(p ^ b.0.0, q ^ b.0.2 ^ r, b.1.1.wrapping_add(b.0.1)),
    )
}

#[inline(never)]
fn indirect(n: u16) -> u32 {
    let f = black_box(mix_argument as extern "C" fn(u64, u16) -> u16);
    let mut x = black_box(0x7181_3456_9987_0102u64);
    let mut h = 0x56ab_1234u32;
    for i in 0..n {
        let k = f(x, i);
        x = x
            .wrapping_add(0xfee1_dab0_1234_8765)
            .wrapping_add(u64::from(k));
        h = h.rotate_left(5).wrapping_add(u32::from(k)) ^ u32::from(mix_argument(x, k));
    }
    h
}

#[inline(never)]
fn constants(n: u16) -> u32 {
    let mut h = 0x1166_4455u32;
    for i in 0..n {
        let k = consume_argument(i ^ h as u16, 0, u64::MAX);
        let t = consume_argument(k, 0x80ff_3210_80ff_3210_80ff_3210_80ff_3210, 1);
        let r = consume_argument(
            t,
            0x0021_0020_0021_0020_001f_001e_001e_001f,
            0x1122_33ff_ffff_8000,
        );
        let z = consume_argument(
            r,
            0xff00_0001_3456_789a_bcde_dcba_0010_0081,
            0xff7f_ff80_007f_0080,
        );
        h = h
            .rotate_left(7)
            .wrapping_add(u32::from(t) << 16 | u32::from(z));
    }
    h
}

#[inline(never)]
fn structures(n: u16) -> u32 {
    let mut b = Pair(Small(7, 11, 18), Small(29, 47, 76));
    let mut h = 0x1997_0713u32;
    for i in 0..n {
        let a = Small(h as u16, i, (h >> 16) as u16);
        let odd = Odd([h as u8, 1, 2, 3, 4, 5, i as u8]);
        let x = (u64::from(h) << 32) | u64::from(!h);
        b = pack_argument(a, x, b, odd, i ^ 0x5732);
        h = h.rotate_left(3).wrapping_add(u32::from(b.1.2 ^ b.0.0)) ^ (u32::from(b.0.2) << 16);
    }
    h ^ u32::from(b.1.0 ^ b.1.1 ^ b.0.1)
}

fn run() {
    io::measure(indirect, 1536);
    io::measure(constants, 320);
    io::measure(structures, 768);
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
