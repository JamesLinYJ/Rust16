//! Scalar and wide bit operations. Counts include zero, both sides of
//! the word boundary, every masked count, and values wider than a byte.
#![cfg_attr(target_pointer_width = "16", no_std, no_main)]

use core::hint::black_box;

#[path = "workload_io.rs"]
mod io;

#[inline(never)]
fn mix(state: u32, bits: u32) -> u32 {
    state.wrapping_add(bits).wrapping_mul(33) ^ (state >> 7)
}

#[inline(never)]
fn small_rotations(rounds: u16) -> u32 {
    let mut h = 0;
    for i in 0..rounds {
        let x = black_box(i.wrapping_mul(49339).wrapping_add(3923));
        let y = x as u8;
        let n = u32::from(i).wrapping_mul(0x0110_0041);
        h = mix(
            h,
            x.rotate_left(n) as u32 ^ ((x.rotate_right(n) as u32) << 16),
        );
        h = mix(
            h,
            y.rotate_right(n) as u32 ^ ((y.rotate_left(n) as u32) << 8),
        );
        h = mix(
            h,
            x.rotate_right(1) as u32 ^ ((x.rotate_left(8) as u32) << 16),
        );
        h = mix(
            h,
            x.rotate_left(15) as u32 ^ ((x.rotate_right(5) as u32) << 16),
        );
    }
    h
}

#[inline(never)]
fn double_rotations(rounds: u16) -> u32 {
    let mut h = 0;
    for i in 0..rounds {
        let x = black_box(0x9341_e72du32.wrapping_mul(u32::from(i)));
        let n = u32::from(i).wrapping_mul(0x8030_0127);
        h = mix(h, x.rotate_left(n));
        h = mix(h, x.rotate_right(!n));
    }
    h
}

#[inline(never)]
fn constants(rounds: u16) -> u32 {
    let mut h = 0;
    for i in 0..rounds {
        let x = black_box(0x5d2c_17b1u32.wrapping_add(u32::from(i).wrapping_mul(0x1678_8193)));
        macro_rules! rotations {
            ($($n:literal),+) => {$({
                h = mix(h, x.rotate_left($n));
                h = mix(h, x.rotate_right($n));
            })+};
        }
        rotations!(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15);
        rotations!(
            16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31
        );
        rotations!(32, 33, 63, 255, 256, 0xffff_ffff);
    }
    h
}

#[inline(never)]
fn bit_counts(rounds: u16) -> u32 {
    let mut h = 0;
    for i in 0..rounds {
        let n = u32::from(i);
        let v = 1u32 << (n & 31);
        let x = black_box(match i & 3 {
            0 => n.wrapping_mul(0x9156_3a19),
            1 => v,
            2 => !v,
            _ => 0,
        });
        macro_rules! feed {
            ($x:expr) => {{
                let val = $x;
                h = mix(
                    h,
                    val.leading_zeros() | (val.trailing_zeros() << 8) | (val.count_ones() << 16),
                );
                h = mix(h, val.reverse_bits() as u32);
                h = mix(h, val.swap_bytes() as u32);
            }};
        }
        feed!(x as u8);
        feed!(x as u16);
        feed!(x);
    }
    h
}

#[inline(never)]
fn wide(rounds: u16) -> u32 {
    let mut h = 0;
    for i in 0..rounds {
        let x = black_box(0x907f_80de_a915_572du64.wrapping_mul(u64::from(i)));
        let n = u32::from(i).wrapping_mul(117);
        let a = x.rotate_left(n) ^ x.rotate_right(16) ^ x.reverse_bits();
        let y = (u128::from(x) << 64) | u128::from(!x);
        let b = y.rotate_right(n) ^ y.rotate_left(83) ^ y.swap_bytes();
        let t = a ^ (b >> 64) as u64 ^ b as u64;
        h = mix(h, (t >> 32) as u32);
        h = mix(h, t as u32);
    }
    h
}

#[inline(never)]
fn wide_counts(rounds: u16) -> u32 {
    let mut h = 0;
    for i in 0..rounds {
        let mask = 1u128 << ((i / 5) & 127);
        let x = black_box(match i % 5 {
            0 => 0,
            1 => mask,
            2 => !mask,
            3 => 0x60da_2875_af27_063a_2108_1027_0461_0257u128 ^ mask,
            _ => !0,
        });
        macro_rules! count {
            ($v:expr) => {{
                let v = $v;
                h = mix(
                    h,
                    v.leading_zeros() | (v.trailing_zeros() << 8) | (v.count_ones() << 16),
                );
                let r = v.reverse_bits();
                h = mix(h, (r >> 32) as u32 ^ r as u32);
            }};
        }
        count!(x as u64);
        count!(x);
    }
    h
}

fn run() {
    io::measure(small_rotations, 1300);
    io::measure(double_rotations, 1600);
    io::measure(constants, 45);
    io::measure(bit_counts, 512);
    io::measure(wide, 128);
    io::measure(wide_counts, 640);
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
