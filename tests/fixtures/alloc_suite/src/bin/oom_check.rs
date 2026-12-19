//! Deliberately exhausts the 64 KiB `DGROUP` near heap using three valid
//! (`<= isize::MAX = 32,767`, total 84,000 B > 64 KiB) allocations to exercise
//! the real `__rust_alloc_error_handler` -> `dos16` panic handler path (stderr + exit 101).
#![no_std]
#![no_main]

extern crate alloc;

use alloc::vec::Vec;
use core::hint::black_box;

dos16::entry!(main);

fn main() -> u8 {
    let a: Vec<u8> = Vec::with_capacity(black_box(28_000));
    let b: Vec<u8> = Vec::with_capacity(black_box(28_000));
    let c: Vec<u8> = Vec::with_capacity(black_box(28_000));
    let _ = black_box((a, b, c));
    0
}
