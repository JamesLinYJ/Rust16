//! Hidden outputs with carry chains, mixed branches and destinations
//! that are also arguments. Observations include every returned byte.
#![cfg_attr(target_pointer_width = "16", no_std, no_main)]
use core::hint::black_box;
#[path = "workload_io.rs"]
mod io;

macro_rules! test_width {
    ($u:ty,$wide:ident,$add:ident,$sub:ident,$mix:ident,$consume:ident,$select:ident) => {
        #[inline(never)]
        fn $add(a: $u, b: $u) -> $u {
            a.wrapping_add(b)
        }

        #[inline(never)]
        fn $sub(a: $u, b: $u) -> $u {
            a.wrapping_sub(b)
        }

        #[inline(never)]
        fn $mix(a: $u, b: $u) -> $u {
            let c = (a | b).wrapping_sub(a & b);
            (!c) ^ a
        }

        #[inline(never)]
        fn $consume(input: &$u, rhs: $u) -> $u {
            input.wrapping_sub(rhs)
        }

        #[inline(never)]
        fn $select(a: $u, b: $u, k: u16) -> $u {
            match k & 7 {
                0 => a,
                1 => !b,
                2 => a.wrapping_neg(),
                3 => a ^ b,
                4 => a.wrapping_add(b),
                5 => a.wrapping_sub(b),
                6 => a & b,
                _ => a | b,
            }
        }

        #[inline(never)]
        fn $wide(rounds: u16) -> u32 {
            let mut h = 0u32;
            let mut a = black_box(<$u>::MAX);
            let mut b = black_box(1);
            for i in 0..rounds {
                a = $add(a, b);
                b = $sub(b, a);
                let third = $mix(a, b);
                let picked = $select(a, b, i);
                b = $consume(&b, third);
                let result = $add(picked, b);
                let mut v = result;
                for _ in 0..(<$u>::BITS / 32) {
                    h = h.rotate_left(7) ^ (v as u32);
                    v >>= 32;
                }
                a = match i & 7 {
                    0 => 0,
                    1 => 1,
                    2 => <$u>::MAX,
                    3 => 1 << (<$u>::BITS - 1),
                    4 => 65535,
                    5 => 1 << 32,
                    _ => result,
                };
                b = b.wrapping_add(0xfedc_ffff_0000_eeee);
            }
            h
        }
    };
}

test_width!(u64, run64, add64, sub64, mix64, consume64, select64);
test_width!(u128, run128, add128, sub128, mix128, consume128, select128);

fn run() {
    io::measure(run64, 1024);
    io::measure(run128, 768);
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
