//! Unsigned and signed division and remainder with runtime divisors. Vary the
//! high nonzero limb, include exact divisions, signed minima and both signs.
#![cfg_attr(target_pointer_width = "16", no_std, no_main)]

use core::hint::black_box;
#[path = "workload_io.rs"]
mod io;

macro_rules! divisions {
    ($run:ident, $fold:ident, $u:ty, $s:ty) => {
        #[inline(never)]
        fn $fold(mut x: $u) -> u32 {
            let mut h = 0u32;
            for _ in 0..(<$u>::BITS / 32) {
                h = h.rotate_left(7).wrapping_add(x as u32);
                x >>= 32;
            }
            h
        }

        #[inline(never)]
        fn $run(rounds: u16, group: u16) -> u32 {
            let mut x = black_box(0xe32a_47be_c921_d743_652a_17f3_cc50_0191u128 as $u);
            let mut acc = 0u32;
            for i in 0..rounds {
                x = x.wrapping_add(0xaf32_d2c4_a78f_158e_b63d_70bc_8471_53c9u128 as $u);
                let low = match i & 7 {
                    0 => 1,
                    1 => 2,
                    2 => 3,
                    3 => 0x7fff,
                    4 => 0x8000,
                    5 => 0xffff,
                    _ => x as u16 | 1,
                } as $u;
                let d = match group {
                    0 => low,
                    1 => ((low << 16) | ((x as u16) as $u)) << (<$u>::BITS / 2 - 32),
                    2 => (low << (<$u>::BITS - 16)) | (x >> 16),
                    _ => low << (16 * (u32::from(i) & (<$u>::BITS / 16 - 1))),
                };
                let a = black_box(match i & 15 {
                    0 => <$s>::MIN as $u,
                    1 => 0,
                    2 => <$u>::MAX,
                    3 => d,
                    4 => d.wrapping_sub(1),
                    5 => d.wrapping_add(1),
                    _ => x,
                });
                let b = black_box(d);
                let sa = a as $s;
                let sb = black_box(if i & 1 == 0 {
                    (b as $s).wrapping_neg()
                } else {
                    b as $s
                });
                for value in [
                    a / b,
                    a % b,
                    sa.wrapping_div(sb) as $u,
                    sa.wrapping_rem(sb) as $u,
                ] {
                    acc = acc.rotate_left(3).wrapping_add($fold(value));
                }
            }
            acc
        }
    };
}

divisions!(run64, fold64, u64, i64);
divisions!(run128, fold128, u128, i128);

fn word64(n: u16) -> u32 {
    run64(n, 0)
}
fn middle64(n: u16) -> u32 {
    run64(n, 1)
}
fn full64(n: u16) -> u32 {
    run64(n, 2)
}
fn mixed64(n: u16) -> u32 {
    run64(n, 3)
}
fn word128(n: u16) -> u32 {
    run128(n, 0)
}
fn middle128(n: u16) -> u32 {
    run128(n, 1)
}
fn full128(n: u16) -> u32 {
    run128(n, 2)
}
fn mixed128(n: u16) -> u32 {
    run128(n, 3)
}

fn run() {
    io::measure(word64, 64);
    io::measure(middle64, 64);
    io::measure(full64, 64);
    io::measure(mixed64, 64);
    io::measure(word128, 24);
    io::measure(middle128, 24);
    io::measure(full128, 24);
    io::measure(mixed128, 24);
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
