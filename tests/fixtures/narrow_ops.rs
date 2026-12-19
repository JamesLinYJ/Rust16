//! Runtime coefficients, varying high words and endpoints. Use the same
//! source on the host and guest. Never assume a nonzero input to the kernel.
#![cfg_attr(target_pointer_width = "16", no_std, no_main)]
use core::hint::black_box;
#[path = "workload_io.rs"]
mod io;

#[inline(never)]
fn coefficient(i: u16) -> u16 {
    black_box(match i & 7 {
        0 => 0,
        1 => 1,
        2 => 2,
        3 => 32767,
        4 => 32768,
        5 => 65534,
        6 => 65535,
        _ => i.wrapping_mul(51781),
    })
}

#[inline(never)]
fn vary32(n: u16) -> u32 {
    let mut h = 0u32;
    let mut x = black_box(u32::MAX);
    for i in 0..n {
        let c = coefficient(i);
        let d = u32::from(c | 1);
        let half = u32::from(c | 32768);
        let top = x & 0x7fff_ffff;
        for v in [
            x / d,
            x % d,
            top / half,
            top % half,
            (x >> 16) / d,
            (x & 65535) % d,
            x.wrapping_mul(u32::from(c)),
            (x & 65535).wrapping_mul(u32::from(c)),
            (x & 65535) / (x | 65536),
            (x & 65535) % (x | 65536),
        ] {
            h = h.rotate_left(7).wrapping_add(v);
        }
        x = x.wrapping_add(0x8123_fff1);
    }
    h
}

macro_rules! wide {
    ($run:ident,$u:ty,$c:ty,$bits:expr) => {
        #[inline(never)]
        fn $run(n: u16) -> u32 {
            let mut h = 0u32;
            let mut x = black_box(<$u>::MAX);
            for i in 0..n {
                let b = coefficient(i);
                let v = black_box(((u32::from(b) << 16) | u32::from(b.rotate_left(3))) as $c);
                let d = <$u>::from(v | 1);
                let half = <$u>::from(v | (1 << ($bits - 1)));
                let top = x >> 1;
                let small = x >> (<$u>::BITS - $bits);
                let two = x >> (<$u>::BITS - 2 * $bits);
                for mut value in [
                    x / d,
                    x % d,
                    top / half,
                    top % half,
                    two / half,
                    two % half,
                    x.wrapping_mul(<$u>::from(v)),
                    <$u>::from(v).wrapping_mul(x),
                    small.wrapping_mul(<$u>::from(v)),
                    two.wrapping_mul(<$u>::from(v)),
                    small / (x | (1 << $bits)),
                    small % (x | (1 << $bits)),
                ] {
                    for _ in 0..(<$u>::BITS / 32) {
                        h = h.rotate_left(3).wrapping_add(value as u32);
                        value >>= 32;
                    }
                }
                x = x.wrapping_add(0x9334_ffff_0000_0123_9234_edcb_1234_5679u128 as $u);
            }
            h
        }
    };
}
wide!(word64, u64, u16, 16);
wide!(word128, u128, u16, 16);
wide!(pair128, u128, u32, 32);

fn run() {
    io::measure(vary32, 768);
    io::measure(word64, 192);
    io::measure(word128, 96);
    io::measure(pair128, 96);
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
