//! Predicates over raw IEEE-754 encodings. Each loop includes signed zeros,
//! subnormal and normal boundaries, infinities and several NaN payloads.
#![cfg_attr(target_pointer_width = "16", no_std, no_main)]
use core::hint::black_box;
#[path = "workload_io.rs"]
mod io;

macro_rules! predicate_workload {
    ($eval:ident,$kernel:ident,$ty:ty,$bits:ty,$delta:expr) => {
        #[inline(never)]
        fn $eval(x: $ty) -> u16 {
            let mut out = 0u16;
            macro_rules! add {
                ($p:expr) => {
                    out = out.rotate_left(1) ^ u16::from($p)
                };
            }
            add!(x.is_nan());
            add!(x == 0.0);
            add!(x != -0.0);
            add!(x > 0.0);
            add!(0.0 <= x);
            add!(x < -0.0);
            add!(x <= 0.0);
            add!(x >= 1.0);
            add!(x < 1.0);
            add!(x > -1.0);
            add!(x <= -1.0);
            add!(x == -2.5);
            add!(x != <$ty>::INFINITY);
            add!(x >= <$ty>::NEG_INFINITY);
            add!(x <= <$ty>::INFINITY);
            add!(x < <$ty>::from_bits(1));
            if x > 4.0 {
                out = out.wrapping_add(113);
            }
            if x < -2.75 || x >= 2.75 {
                out = out.rotate_left(7);
            }
            if x <= <$ty>::from_bits((1.0 as $ty).to_bits() + $delta) {
                out ^= 0x4f92;
            }
            if -0.001231 >= x {
                out = out.wrapping_mul(31);
            }
            out
        }

        #[inline(never)]
        fn $kernel(n: u16) -> u32 {
            let sign: $bits = 1 << (<$bits>::BITS - 1);
            let one: $bits = (1.0 as $ty).to_bits();
            let inf = <$ty>::INFINITY.to_bits();
            let normal = <$ty>::MIN_POSITIVE.to_bits();
            let t = (2.75 as $ty).to_bits();
            let mut bits = black_box(1 as $bits);
            let mut h = 0x7a72_0a01u32;
            for i in 0..n {
                let p = match i & 31 {
                    0 => 0,
                    1 => 1,
                    2 => 2,
                    3 => normal - 1,
                    4 => normal,
                    5 => normal + 1,
                    6 => one - 1,
                    7 => one,
                    8 => one + 1,
                    9 => one + $delta - 1,
                    10 => one + $delta,
                    11 => one + $delta + 1,
                    12 => t - 1,
                    13 => t,
                    14 => t + 1,
                    15 => (2.5 as $ty).to_bits(),
                    16 => (4.0 as $ty).to_bits(),
                    17 => (4.0 as $ty).to_bits() + 1,
                    18 => inf - 1,
                    19 => inf,
                    20 => inf + 1,
                    21 => inf + (normal >> 1),
                    22 => sign - 1,
                    23 => (0.001231 as $ty).to_bits(),
                    _ => bits & (sign - 1),
                };
                let x = <$ty>::from_bits(if i & 32 == 0 { p } else { p | sign });
                let acc = $eval(x);
                h = h.rotate_left(7).wrapping_add(u32::from(acc)) ^ u32::from(i);
                bits = bits.rotate_left(11) ^ (h as $bits);
            }
            h
        }
    };
}
predicate_workload!(class32, order32, f32, u32, 0x1234);
predicate_workload!(class64, order64, f64, u64, 0x1133_99ab_4567);

#[inline(never)]
fn bounds(x: f32, y: f64) -> u16 {
    if x > 0.0 && x <= 1.0 {
        if y >= 0.0 && y <= 1.0 { 11 } else { 71 }
    } else if x < -2.0 && y.is_nan() {
        23
    } else if !x.is_nan() && y < -1.0 {
        37
    } else {
        59
    }
}

#[inline(never)]
fn branches(n: u16) -> u32 {
    let mut k = black_box(0xa0a7_0021u32);
    let mut h = 7u32;
    for i in 0..n {
        let x = f32::from_bits(k);
        let y = if i & 7 == 1 {
            f64::NAN
        } else {
            f64::from_bits((u64::from(k.rotate_left(9)) << 32) | u64::from(i))
        };
        let v = bounds(x, y);
        h = h.rotate_left(3).wrapping_add(u32::from(v));
        k = k.rotate_left(7) ^ h;
    }
    h
}
fn run() {
    io::measure(order32, 320);
    io::measure(order64, 320);
    io::measure(branches, 1280);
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
