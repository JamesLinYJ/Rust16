//! Separate cheap, near-power-of-two, negative and large coefficients.
//! Every input is live and every residue contributes to the checksum.
#![cfg_attr(target_pointer_width = "16", no_std, no_main)]
use core::hint::black_box;
#[path = "workload_io.rs"]
mod io;

macro_rules! group {
    ($name:ident, $n:ty, $($k:expr),+) => {
        #[inline(never)]
        fn $name(rounds: u16) -> u32 {
            let mut a = black_box(0x903a_0bcfu32 as $n);
            let mut b = black_box(0x3275_2267u32 as $n);
            let mut checksum = 0;
            for i in 0..rounds {
                $(
                    a = a.wrapping_mul($k as $n).wrapping_add(b);
                    b ^= a.wrapping_add(i as $n);
                )+
                checksum = (checksum ^ (a as u32)).wrapping_add(b as u32);
            }
            checksum
        }
    };
}
group!(byte, u8, 3, 7, 10, 12, 13, 15, 17, 21, 31, 67, 97, 251, 254);
group!(
    word, u16, 3, 7, 10, 12, 13, 15, 17, 21, 31, 67, 97, 251, 254
);
group!(
    dword, u32, 3, 7, 10, 12, 13, 15, 17, 21, 31, 67, 97, 251, 254
);
group!(negative, i32, -2, -3, -4, -5, -7, -9, -12, -15, -21, -53);
group!(
    cross,
    u32,
    65535,
    65537,
    131073,
    65539,
    196609,
    0xffff_0001,
    0xfffe_0001,
    0xfaeb_bc93
);

fn run() {
    io::measure(byte, 1800);
    io::measure(word, 1800);
    io::measure(dword, 1000);
    io::measure(negative, 900);
    io::measure(cross, 1000);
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
