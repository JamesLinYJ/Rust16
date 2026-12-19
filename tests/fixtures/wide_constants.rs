//! Scaling by one base-65536 digit (including a nonzero word position).
//! Unrelated constants and signed division exercise the ordinary fallback.
#![cfg_attr(target_pointer_width = "16", no_std, no_main)]
use core::hint::black_box;
#[path = "workload_io.rs"]
mod io;

macro_rules! scales {
    ($u:ty, $s:ty, $digits:ident, $shifted:ident, $products:ident, $other:ident, $fold:ident) => {
        #[inline(never)]
        fn $fold(mut x: $u) -> u32 {
            let mut hash = 0u32;
            for _ in 0..(<$u>::BITS / 32) {
                hash = hash.rotate_left(9).wrapping_add(x as u32);
                x >>= 32;
            }
            hash
        }

        #[inline(never)]
        fn $digits(n: u16) -> u32 {
            let mut x = black_box(<$u>::MAX);
            let mut h = 0u32;
            for _ in 0..n {
                let a = black_box(x);
                let q = a / 10;
                let r = a % 10;
                let w = a / 65535;
                let t = a % 32769;
                h = h.rotate_left(5) ^ $fold(q ^ (r << 9) ^ w ^ (t << 16));
                x = x.wrapping_add(0x2107_6319_eb1d_5953_7104_a5b7_7514_1b3du128 as $u);
            }
            h
        }

        #[inline(never)]
        fn $shifted(n: u16) -> u32 {
            let mut x = black_box(<$s>::MIN as $u);
            let mut h = 0u32;
            for _ in 0..n {
                let a = black_box(x);
                let q = a / (63 << 16);
                let r = a % (257 << 32);
                let w = a / (1 << (<$u>::BITS - 9));
                let t = a % (1 << (<$u>::BITS - 1));
                h = h.rotate_left(5) ^ $fold(q ^ r ^ w ^ t);
                x = x.wrapping_add(0x9201_9532_b315_21b9_f41a_452e_0814_2a53u128 as $u);
            }
            h
        }

        #[inline(never)]
        fn $products(n: u16) -> u32 {
            let mut x = black_box(<$u>::MAX);
            let mut h = 0u32;
            for _ in 0..n {
                let a = black_box(x);
                let p = a.wrapping_mul(1000);
                let q = (a as $s).wrapping_mul(32771 << 16) as $u;
                let r = (65535 as $u).wrapping_mul(a);
                let s = a.wrapping_mul(1 << (<$u>::BITS - 16));
                h = h.rotate_left(5) ^ $fold(p ^ q ^ r ^ s);
                x = x.wrapping_sub(0x8713_9b70_4ae2_4e23_1304_feca_0206_86a1u128 as $u);
            }
            h
        }

        #[inline(never)]
        fn $other(n: u16) -> u32 {
            let mut x = black_box(<$s>::MIN as $u);
            let mut h = 0u32;
            for _ in 0..n {
                let a = black_box(x);
                let q = a / 1_000_003;
                let r = (a as $s).wrapping_rem(-97);
                let s = (a as $s).wrapping_div(-1);
                let u = (a as $s).wrapping_div(255);
                h = h.rotate_left(5) ^ $fold(q ^ r as $u ^ s as $u ^ u as $u);
                x = x.wrapping_sub(0x6207_9b10_53e7_2345_58a0_9163_f219_584fu128 as $u);
            }
            h
        }
    };
}

scales!(u64, i64, digits64, shifted64, products64, other64, fold64);
scales!(
    u128,
    i128,
    digits128,
    shifted128,
    products128,
    other128,
    fold128
);

fn run() {
    io::measure(digits64, 320);
    io::measure(shifted64, 128);
    io::measure(products64, 384);
    io::measure(other64, 96);
    io::measure(digits128, 240);
    io::measure(shifted128, 64);
    io::measure(products128, 112);
    io::measure(other128, 40);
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
