//! Exact native-vs-target arithmetic checks. Compile through bench-general.py.
//! Every divisor, including each negative power of two, is a runtime test.
#![cfg_attr(target_pointer_width = "16", no_std, no_main)]

use core::hint::black_box;

const EDGES: [u32; 24] = [
    0,
    1,
    2,
    3,
    7,
    127,
    128,
    129,
    255,
    256,
    32767,
    32768,
    32769,
    65534,
    65535,
    65536,
    65537,
    0x7fff_ffff,
    0x8000_0000,
    0x8000_0001,
    0xffff_0000,
    0xffff_0001,
    0xffff_fffe,
    0xffff_ffff,
];

#[inline(always)]
fn accumulate(sum: u32, value: u32) -> u32 {
    sum.rotate_left(5).wrapping_add(value ^ 0xb174_1f8d)
}

macro_rules! divrem {
    ($sum:ident, $a:expr, $($b:expr),+ $(,)?) => {{
        let x = $a;
        $(
            $sum = accumulate($sum, (x / $b) as u32);
            $sum = accumulate($sum, (x % $b) as u32);
        )+
    }};
}

#[inline(never)]
fn narrow(rounds: u16) -> u32 {
    let mut h = 0u32;
    for round in 0..rounds {
        for &x in black_box(&EDGES) {
            let n = (x as u16).wrapping_add(round.wrapping_mul(4093));
            divrem!(h, n as i8, -128, -7, -2, 2, 4, 5, 64, 127);
            divrem!(h, n as u8, 2, 10, 128, 255);
            divrem!(
                h, n as i16, -32768, -256, -11, -2, 2, 8, 127, 128, 256, 8192
            );
            divrem!(h, n, 2, 10, 256, 32768, 65535);
        }
    }
    h
}

#[inline(never)]
fn constants(rounds: u16) -> u32 {
    let mut h = 0u32;
    for round in 0..rounds {
        for &x in black_box(&EDGES) {
            let n = x.wrapping_sub(u32::from(round).wrapping_mul(0x4210_8421));
            divrem!(
                h,
                n,
                2,
                3,
                7,
                10,
                1000,
                32767,
                32768,
                65535,
                65536,
                65537,
                0x8000_0000
            );
            divrem!(
                h,
                n as i32,
                i32::MIN,
                -65536,
                -257,
                -128,
                -2,
                2,
                7,
                128,
                256,
                32768,
                65536,
                1 << 19,
                1 << 30
            );
        }
    }
    h
}

#[inline(never)]
fn variable(rounds: u16) -> u32 {
    let mut h = 0u32;
    for round in 0..rounds {
        let edges = black_box(&EDGES);
        for &x in edges {
            let n = x.wrapping_add(u32::from(round).wrapping_mul(0x1389_3039));
            for &y in edges {
                if y != 0 {
                    divrem!(h, n, y);
                    let a = n as i32;
                    let b = y as i32;
                    h = accumulate(h, a.wrapping_div(b) as u32);
                    h = accumulate(h, a.wrapping_rem(b) as u32);
                    let b = b as i16;
                    if b != 0 {
                        h = accumulate(h, (a as i16).wrapping_div(b) as u32);
                        h = accumulate(h, (a as i16).wrapping_rem(b) as u32);
                    }
                }
            }
        }
    }
    h
}

#[inline(never)]
fn products(rounds: u16) -> u32 {
    let mut h = 0u32;
    for round in 0..rounds {
        for &x in black_box(&EDGES) {
            let n = x.wrapping_add(u32::from(round).wrapping_mul(0x1212_0123));
            macro_rules! mul {
                ($($factor:expr),+) => {$(
                    h = accumulate(h, n.wrapping_mul($factor));
                    h = accumulate(h, u32::from((n as u16).wrapping_mul($factor as u16)));
                )+};
            }
            mul!(
                2,
                3,
                5,
                6,
                7,
                9,
                10,
                14,
                15,
                17,
                31,
                64,
                127,
                255,
                256,
                257,
                32768,
                65535,
                u32::MAX
            );
        }
    }
    h
}

#[path = "workload_io.rs"]
mod io;

fn run() {
    io::measure(narrow, 8);
    io::measure(constants, 2);
    io::measure(variable, 1);
    io::measure(products, 8);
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
