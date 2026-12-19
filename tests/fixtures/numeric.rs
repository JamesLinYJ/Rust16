//! Native and DOS oracles for saturating values, wide ALU results and
//! checked flags. Cases deliberately include both signs and both limits.
#![cfg_attr(target_pointer_width = "16", no_std, no_main)]

use core::hint::black_box;
#[path = "workload_io.rs"]
mod io;

#[inline(never)]
fn mix(h: u32, v: u32) -> u32 {
    h.wrapping_mul(33).wrapping_add(v) ^ (h >> 11)
}

macro_rules! narrow {
    ($name:ident, $unsigned:ty, $signed:ty) => {
        #[inline(never)]
        fn $name(rounds: u16) -> u32 {
            let mut h = 0u32;
            let mut a = black_box(0x89ab_fe56u32);
            let mut b = black_box(0xcda0_9837u32);
            for i in 0..rounds {
                a = a.wrapping_mul(129).wrapping_add(391);
                b = b.wrapping_mul(7).wrapping_add(31);
                let x = match i & 7 {
                    0 => 0,
                    1 => <$signed>::MAX as $unsigned,
                    2 => <$signed>::MIN as $unsigned,
                    3 => <$unsigned>::MAX,
                    _ => a as $unsigned,
                };
                let y = if i & 8 != 0 { b as $unsigned } else { 1 };
                let s = x as $signed;
                let t = y as $signed;
                h = mix(h, x.saturating_add(y) as u32);
                h = mix(h, x.saturating_sub(y) as u32);
                h = mix(h, s.saturating_add(t) as u32);
                h = mix(h, s.saturating_sub(t) as u32);
                h = mix(h, s.saturating_add(7) as u32);
                h = mix(h, t.saturating_sub(-43) as u32);
                h = mix(h, x.min(y) as u32 ^ (s.max(t) as u32).rotate_left(16));
            }
            h
        }
    };
}

narrow!(bytes, u8, i8);
narrow!(words, u16, i16);
narrow!(dwords, u32, i32);

macro_rules! wide {
    ($name:ident, $unsigned:ty, $signed:ty) => {
        #[inline(never)]
        fn $name(rounds: u16) -> u32 {
            let mut h = 0u32;
            let mut a = black_box(0x9c17_1720_7fff_55aa_9ff9_aa01_2e58_ab00u128 as $unsigned);
            let mut b = black_box(0x60af_8001_7fff_01ee_ffff_7fff_0654_3089u128 as $unsigned);
            for i in 0..rounds {
                a = a.wrapping_add(b)
                    ^ (0x8000_ffff_0000_00ff_7fff_ffff_0000_0001u128 as $unsigned);
                b = b.wrapping_sub(0x92d9_7072_a1c0_081fu64 as $unsigned);
                let x = match i & 7 {
                    0 => 0,
                    1 => <$signed>::MIN as $unsigned,
                    2 => <$signed>::MAX as $unsigned,
                    3 => <$unsigned>::MAX,
                    _ => a,
                };
                let y = if i & 8 != 0 { b } else { 1 };
                let s = x as $signed;
                let t = y as $signed;
                let (sum, carry) = x.overflowing_add(y);
                let (diff, borrow) = x.overflowing_sub(y);
                let (ss, of1) = s.overflowing_add(t);
                let (sd, of2) = s.overflowing_sub(t);
                let flags = u32::from(carry)
                    | (u32::from(borrow) << 1)
                    | (u32::from(of1) << 2)
                    | (u32::from(of2) << 3);
                h = mix(h, flags);
                let mut z = (sum | (sd as $unsigned)) ^ (diff & (ss as $unsigned));
                z = z.wrapping_add(x.saturating_add(y)) ^ y.saturating_sub(x);
                z = z.wrapping_sub(s.saturating_sub(t) as $unsigned)
                    | (s.saturating_add(t) as $unsigned);
                let q = (z ^ x.min(y)).wrapping_add(s.max(t) as $unsigned);
                for k in 0..(<$unsigned>::BITS / 32) {
                    h = mix(h, (q >> (k * 32)) as u32);
                    h = mix(h, (a >> (k * 32)) as u32);
                }
            }
            h
        }
    };
}

wide!(long, u64, i64);
wide!(double, u128, i128);

fn run() {
    io::measure(bytes, 800);
    io::measure(words, 800);
    io::measure(dwords, 700);
    io::measure(long, 128);
    io::measure(double, 96);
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
