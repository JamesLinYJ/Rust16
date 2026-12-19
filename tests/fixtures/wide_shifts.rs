//! Wide shifts with counts from every part of the period. Workloads keep
//! both outputs live and fold all limbs after the timed arithmetic.
#![cfg_attr(target_pointer_width = "16", no_std, no_main)]

use core::hint::black_box;

#[path = "workload_io.rs"]
mod io;

macro_rules! shifts {
    ($run:ident, $fixed:ident, $u:ty, $s:ty) => {
        #[inline(never)]
        fn $run(rounds: u16, base: u8, mask: u8) -> u32 {
            let mut x = black_box(0x9999_7ae0_ff23_2fea_579b_e3f2_3a91_e147u128 as $u);
            let mut hash = 0 as $u;
            for i in 0..rounds {
                x = x.wrapping_add(0x9e37_79b9_6c2a_9f17_66ad_ac00_fe3e_1b8fu128 as $u);
                let count = (i as u8 & mask) | base;
                hash = hash.wrapping_add(x << count);
                hash ^= x >> (count as u32);
                hash = hash.wrapping_sub(((x as $s) >> u16::from(count)) as $u);
            }
            let mut h = 0u32;
            for k in 0..(<$u>::BITS / 32) {
                h = h.wrapping_mul(33).wrapping_add((hash >> (k * 32)) as u32);
            }
            h
        }

        #[inline(never)]
        fn $fixed(rounds: u16) -> u32 {
            let mut x = black_box(0x9021_2366_986e_3274_cf9f_e447_9fed_778fu128 as $u);
            let mut hash = 0 as $u;
            for _ in 0..rounds {
                x = x.wrapping_add(0x9607_cae0_ff0b_7fea_579b_e3f2_3a91_e147u128 as $u);
                hash = hash.wrapping_add(x << 16);
                hash ^= x >> 32;
                hash = hash.wrapping_sub(((x as $s) >> (<$u>::BITS - 16)) as $u);
                hash ^= x << (<$u>::BITS - 5);
                hash = hash.wrapping_add(x >> (<$u>::BITS - 23));
                hash ^= ((x as $s) >> 19) as $u;
            }
            let mut h = 0u32;
            for k in 0..(<$u>::BITS / 32) {
                h = h.wrapping_mul(33).wrapping_add((hash >> (k * 32)) as u32);
            }
            h
        }
    };
}

shifts!(dynamic64, fixed64, u64, i64);
shifts!(dynamic128, fixed128, u128, i128);

fn small64(n: u16) -> u32 {
    dynamic64(n, 0, 3)
}
fn mixed64(n: u16) -> u32 {
    dynamic64(n, 0, 63)
}
fn large64(n: u16) -> u32 {
    dynamic64(n, 48, 15)
}
fn small128(n: u16) -> u32 {
    dynamic128(n, 0, 3)
}
fn mixed128(n: u16) -> u32 {
    dynamic128(n, 0, 127)
}
fn large128(n: u16) -> u32 {
    dynamic128(n, 112, 15)
}

fn run() {
    io::measure(small64, 640);
    io::measure(mixed64, 256);
    io::measure(large64, 224);
    io::measure(fixed64, 160);
    io::measure(small128, 400);
    io::measure(mixed128, 128);
    io::measure(large128, 112);
    io::measure(fixed128, 72);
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
