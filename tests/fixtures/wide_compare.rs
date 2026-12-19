//! Both long equal prefixes and short-circuiting high words. Include
//! signed order, reversed operands, exact endpoints and near-boundaries.
#![cfg_attr(target_pointer_width = "16", no_std, no_main)]
use core::hint::black_box;
#[path = "workload_io.rs"]
mod io;

macro_rules! ordered {
    ($f:ident,$kernel:ident,$u:ty,$s:ty) => {
        #[inline(never)]
        fn $f(x: $u, y: $u) -> u16 {
            let (a, b) = (x as $s, y as $s);
            let mut t = (x.cmp(&y) as i8 as u8) as u16;
            t = t.rotate_left(5) ^ (a.cmp(&b) as i8 as u8) as u16;
            for v in [
                x < y,
                x <= y,
                x > y,
                x >= y,
                x == y,
                x != y,
                a < b,
                a <= b,
                a > b,
                a >= b,
            ] {
                t = t.rotate_left(3) ^ u16::from(v);
            }
            t
        }
        #[inline(never)]
        fn $kernel(n: u16) -> u32 {
            let mut x = black_box(<$u>::MAX);
            let mut h = 0u32;
            for i in 0..n {
                let y = match i & 7 {
                    0 => x,
                    1 => x.wrapping_add(1),
                    2 => x.wrapping_sub(65535),
                    3 => x ^ (1 << (<$u>::BITS - 1)),
                    4 => x ^ (1 << 32),
                    5 => 1 << (<$u>::BITS - 1),
                    6 => !x,
                    _ => 0,
                };
                // Rotate plus addition prevents periodic XOR cancellation
                // when the order pattern repeats at the word boundary.
                h = h.rotate_left(7).wrapping_add(u32::from($f(x, y))) ^ u32::from(i);
                x = x.wrapping_add((0x8021_ffff_7fff_1234_fffe_9876_0010_0001u128) as $u);
            }
            h
        }
    };
}
ordered!(pairs64, ordered64, u64, i64);
ordered!(pairs128, ordered128, u128, i128);

#[inline(never)]
fn limits(x: u128) -> u16 {
    let s = x as i128;
    let mut h = 0u16;
    for v in [
        x <= u16::MAX as u128,
        x <= u32::MAX as u128,
        x <= u64::MAX as u128,
        x < 1 << 112,
        x >= 1 << 96,
        x > 0x1234_0000_ffff,
        x == 0,
        x != u128::MAX,
        s < 0,
        s >= 0,
        s < i32::MIN as i128,
        s >= i64::MIN as i128,
        s <= i32::MAX as i128,
        -65536i128 > s,
        (0x8123_0000_0000u128) <= x,
        s != i128::MIN,
    ] {
        h = (h << 1) | u16::from(v);
    }
    h
}

#[inline(never)]
fn boundaries(n: u16) -> u32 {
    let mut h = 0u32;
    for i in 0..n {
        let mut x = 1u128 << ((i as u32) & 127);
        if i & 128 != 0 {
            x = x.wrapping_neg();
        }
        for k in [x, x.wrapping_add(1), x.wrapping_sub(1)] {
            h = h.rotate_left(9).wrapping_add(u32::from(limits(k)));
        }
    }
    h
}

// Classify two signed ranges by their endpoints. Exercise both equal
// prefixes and differences in the most significant lane, with short-circuit
// control flow in addition to materialized boolean results above.
#[inline(never)]
fn classify(a: i128, b: i128, c: i128, d: i128) -> u16 {
    if b < c || d < a {
        return 1;
    }
    if a == c && b == d {
        return 2;
    }
    if a <= c && b >= d {
        return 3;
    }
    if c <= a && d >= b {
        return 4;
    }
    if a < 0 && c >= 0 { 5 } else { 6 }
}

#[inline(never)]
fn intervals(n: u16) -> u32 {
    let mut h = 0x3482_a761u32;
    let stride = black_box(1i128 << 72);
    for i in 0..n {
        let a = if i & 15 == 5 {
            -50 // The interval crosses zero and partly overlaps [0, stride].
        } else {
            i128::from((i & 127) as i16 - 64) * stride
        };
        let b = a + 101;
        let (c, d) = match i & 7 {
            0 => (a, b),
            1 => (a - stride, b - stride),
            2 => (a + 1, b),
            3 => (a, b + 2),
            4 => (a + 7, b + 7),
            5 => (0, stride),
            6 => (b, b + 2),
            _ => (a - 3, b - 1),
        };
        let x = classify(a, b, c, d);
        let y = classify(c, d, a, b);
        h = h.rotate_left(5).wrapping_add(u32::from((x << 8) | y)) ^ u32::from(i);
    }
    h
}

fn run() {
    io::measure(ordered64, 768);
    io::measure(ordered128, 768);
    io::measure(boundaries, 256);
    io::measure(intervals, 384);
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
