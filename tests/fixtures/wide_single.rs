//! Compile twice with only the quotient or only the remainder. The host
//! constructs cases and exact expectations as constant data. All candidate
//! results are evaluated at run time and compared at their full width.
#![no_std]
#![no_main]

use core::hint::black_box;

unsafe extern "Rust" {
    fn putch(c: u16) -> u16;
    fn rust16_psp_seg() -> u16;
    fn rust16_far_peek8(seg: u16, off: u16) -> u8;
}

macro_rules! calc {
    ($a:expr, $b:expr) => {{
        #[cfg(remainder)]
        let y = ($a).wrapping_rem($b);
        #[cfg(not(remainder))]
        let y = ($a).wrapping_div($b);
        y
    }};
}

macro_rules! exercise {
    ($run:ident, $u:ty, $s:ty) => {
        #[inline(never)]
        fn $run() -> bool {
            const COUNT: usize = 160;
            static CASES: [[$u; 4]; COUNT] = {
                let mut cases = [[0; 4]; COUNT];
                let mut state = 0xbe37_9261_5acd_e719_d08b_16c2_54f3_3021u128;
                let mut i = 0;
                while i < COUNT {
                    state = state
                        .wrapping_mul(0xdeef_167a_9878_2f19_5acb_b273_3317_0145)
                        .wrapping_add(53);
                    let limb = (i / 16) % (<$u>::BITS as usize / 16);
                    let mask = <$u>::MAX >> (<$u>::BITS - 16 * (1 + limb as u32));
                    let d = match i % 16 {
                        0 | 1 => 1,
                        2 | 3 => <$u>::MAX,
                        4 => 0x8000,
                        5 => 0xffff,
                        6 => 1 << (16 * limb),
                        7 => mask,
                        8 => <$s>::MIN as $u,
                        _ => (state as $u & mask) | (1 << (16 * limb)),
                    };
                    let a = match i % 16 {
                        0 | 2 | 4 => <$s>::MIN as $u,
                        1 | 3 | 5 | 6 => <$u>::MAX,
                        7 => 0,
                        8 => d,
                        9 => d.wrapping_sub(1),
                        10 => d.wrapping_add(1),
                        _ => state.rotate_left(61) as $u,
                    };
                    cases[i] = [a, d, calc!(a, d), calc!(a as $s, d as $s) as $u];
                    i += 1;
                }
                cases
            };
            for case in &CASES {
                let a = black_box(case[0]);
                let d = black_box(case[1]);
                if calc!(a, d) != case[2] || calc!(a as $s, d as $s) as $u != case[3] {
                    return false;
                }
            }
            true
        }
    };
}

exercise!(check64, u64, i64);
exercise!(check128, u128, i128);

#[unsafe(no_mangle)]
pub fn main16() -> u16 {
    let psp = unsafe { rust16_psp_seg() };
    let len = u16::from(unsafe { rust16_far_peek8(psp, 0x80) });
    if len != 0 {
        let key = unsafe { rust16_far_peek8(psp, 0x80 + len) };
        unsafe { putch(u16::from(key)) };
        match key {
            b'A' => {
                black_box(calc!(black_box(1u64), black_box(0)));
            }
            b'B' => {
                black_box(calc!(black_box(-1i64), black_box(0)));
            }
            b'C' => {
                black_box(calc!(black_box(1u128), black_box(0)));
            }
            b'D' => {
                black_box(calc!(black_box(-1i128), black_box(0)));
            }
            _ => return 7,
        }
        unsafe { putch(b'!' as u16) };
    } else if check64() && check128() {
        unsafe { putch(b'Y' as u16) };
    } else {
        unsafe { putch(b'N' as u16) };
    }
    0
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    unsafe { core::arch::asm!("mov ax, 4c65h", "int 21h", options(noreturn)) }
}
