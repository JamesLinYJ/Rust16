//! Test and time 32-bit constant and variable shifts using native Rust as
//! the oracle. Keep small, large and mixed runtime counts separate.
#![cfg_attr(target_pointer_width = "16", no_std, no_main)]

use core::hint::black_box;

#[path = "workload_io.rs"]
mod io;

#[inline(never)]
fn variable(rounds: u16, mask: u16, base: u16) -> u32 {
    let mut x = black_box(0x9957_1234u32);
    let mut result = 0u32;
    for i in 0..rounds {
        let count = (i & mask) | base;
        x = x.wrapping_add(0x9e37_79b9);
        result = result.wrapping_add(x << (count as u8));
        result ^= x >> count;
        result = result.wrapping_sub(((x as i32) >> u32::from(count)) as u32);
    }
    result
}

fn small(rounds: u16) -> u32 {
    variable(rounds, 3, 0)
}

fn large(rounds: u16) -> u32 {
    variable(rounds, 15, 16)
}

fn mixed(rounds: u16) -> u32 {
    variable(rounds, 31, 0)
}

#[inline(never)]
fn constant(rounds: u16) -> u32 {
    let mut x = black_box(0x73bf_e315u32);
    let mut h = 0u32;
    for _ in 0..rounds {
        x = x.wrapping_add(0xa513_8079);
        macro_rules! shifts {
            ($($n:literal),+) => {$({
                h = h.wrapping_add(x << $n);
                h ^= x >> $n;
                h = h.wrapping_sub(((x as i32) >> $n) as u32);
            })+};
        }
        shifts!(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
        shifts!(
            16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31
        );
    }
    h
}

#[inline(never)]
fn high_word(rounds: u16) -> u32 {
    let mut x = black_box(0x4792_ffffu32);
    let mut h = 0u32;
    for _ in 0..rounds {
        x = x.wrapping_add(0x9101_0000);
        h = h.wrapping_add(x.wrapping_sub(0x10000));
        x = x.wrapping_sub(0x7ffe_0000);
        h ^= x.wrapping_add(0x8000_0000);
    }
    h
}

fn run() {
    io::measure(small, 3000);
    io::measure(large, 1600);
    io::measure(mixed, 2048);
    io::measure(constant, 90);
    io::measure(high_word, 3000);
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
