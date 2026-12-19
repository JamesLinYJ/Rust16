//! General table lookups with envelopes established by masks, division,
//! narrowing and non-wrapping arithmetic. Compare to the native Rust source.
#![cfg_attr(target_pointer_width = "16", no_std, no_main)]
use core::hint::black_box;

#[path = "workload_io.rs"]
mod io;

#[inline(never)]
fn masked(table: &[u16; 64], mut x: u16, n: u16) -> u32 {
    let mut h = 0u32;
    for _ in 0..n {
        let a = table[(x & 63) as usize];
        let b = table[((x >> 10) ^ (x & 15)) as usize];
        let c = table[((x & 15) * 4 + 3) as usize];
        let d = table[((x >> 11) | 32) as usize];
        h = h
            .rotate_left(7)
            .wrapping_add(u32::from(a ^ c) << 16 | u32::from(b ^ d));
        x = x.wrapping_mul(25173).wrapping_add(13849);
    }
    h
}

#[inline(never)]
fn residues(table: &[u16; 37], mut x: u16, n: u16) -> u32 {
    let mut h = 0u32;
    for _ in 0..n {
        let a = table[(x % 37) as usize];
        let b = table[(36 - x % 37) as usize];
        let c = table[(x / 1772) as usize];
        let d = table[((x & 63) / 2) as usize];
        h = h
            .rotate_left(9)
            .wrapping_add(u32::from(a ^ b) << 16 | u32::from(c ^ d));
        x = x.rotate_left(5).wrapping_add(32771);
    }
    h
}

#[inline(never)]
fn casts(table: &[u16; 256], mut x: u32, n: u16) -> u32 {
    let mut h = 0u32;
    for _ in 0..n {
        let a = table[x as u8 as usize];
        let b = table[(x >> 24) as usize];
        let c = table[((x >> 8) as u8 ^ x as u8) as usize];
        let y = (x as u16) & 127;
        let d = table[((y << 1) + 1) as usize];
        h = h
            .rotate_left(13)
            .wrapping_add(u32::from(a ^ d) << 16 | u32::from(c ^ b));
        x = x.rotate_left(11).wrapping_add(0x0b99_18e3);
    }
    h
}

#[inline(never)]
fn nonzero(mut x: u16, n: u16) -> u32 {
    let mut h = 0u32;
    for i in 0..n {
        let q = x / (i | 1);
        let r = i % ((x & 255) + 1);
        h = h
            .rotate_left(5)
            .wrapping_add(u32::from(q) << 16 | u32::from(r));
        x = x.wrapping_add(0x900d);
    }
    h
}

#[inline(never)]
fn table<const N: usize>() -> [u16; N] {
    let mut t = [0; N];
    let mut x = black_box(0x7831u16);
    for item in &mut t {
        x = x.rotate_left(3).wrapping_add(0x5a91);
        *item = x;
    }
    t
}

fn mask_lookup(n: u16) -> u32 {
    masked(&table(), black_box(u16::MAX), n)
}
fn mod_lookup(n: u16) -> u32 {
    residues(&table(), black_box(u16::MAX), n)
}
fn byte_lookup(n: u16) -> u32 {
    casts(&table(), black_box(u32::MAX), n)
}
fn quotients(n: u16) -> u32 {
    nonzero(black_box(0xfff1), n)
}

fn run() {
    io::measure(mask_lookup, 2048);
    io::measure(mod_lookup, 2048);
    io::measure(byte_lookup, 2048);
    io::measure(quotients, 2048);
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
