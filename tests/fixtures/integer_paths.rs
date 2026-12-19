//! Differential program shared by the host oracle and the no_std DOS guest.
#![cfg_attr(target_pointer_width = "16", no_std, no_main)]

use core::hint::black_box;

#[inline(never)]
fn sample(seed: u32) -> u32 {
    let mut source = seed;
    let early = source;
    source ^= 0x8765_4321;
    let shadow = early.wrapping_add(3);
    // The first predecessor knows the value of state. The back edge does not.
    let mut state = 0x8000u16;
    for n in 0..3 {
        state = ((state as i16 >> 3) as u16).wrapping_mul(13) ^ (seed >> (n * 5)) as u16;
    }
    black_box(source) ^ shadow ^ u32::from(state)
}

macro_rules! integer {
    ($name:ident, $unsigned:ty, $signed:ty) => {
        #[inline(never)]
        fn $name(u: $unsigned, v: $unsigned, k: u32) -> u32 {
            let a = u as $signed;
            let b = v as $signed;
            let divisor = (v | 3) as $signed;
            let divisor = if divisor == -1 { 7 } else { divisor };
            let div = a / divisor;
            let rem = a % divisor;
            let quo = u / (v | 1);
            let rest = u % (v | 1);
            let mul = a.wrapping_mul(b);
            let count = k & (<$unsigned>::BITS - 1);
            let left = u << count;
            let right = a >> count;
            let rotated = v.rotate_right(k);
            let flag = (a < b) as $unsigned | (((v <= u) as $unsigned) << 1);
            let r = (div as $unsigned)
                ^ (rem as $unsigned).wrapping_mul(41)
                ^ quo.wrapping_mul(105)
                ^ rest.wrapping_mul(29)
                ^ (mul as $unsigned)
                ^ (!left)
                ^ (right as $unsigned)
                ^ rotated
                ^ flag
                ^ ((a.wrapping_neg() as $unsigned) >> 3);
            let wide = r as u128;
            (wide as u32) ^ ((wide >> 32) as u32) ^ ((wide >> 64) as u32) ^ ((wide >> 96) as u32)
        }
    };
}

integer!(bits8, u8, i8);
integer!(bits16, u16, i16);
integer!(bits32, u32, i32);
integer!(bits64, u64, i64);
integer!(bits128, u128, i128);

#[inline(never)]
pub fn exercise() -> [u32; 10] {
    let mut r = [0u32; 10];
    let mut x = black_box(0x8719_0ead_u32);
    let mut y = black_box(0x6aee_5fc8_u32);
    for i in 0..29u32 {
        x = x.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        y = y.rotate_left(11) ^ x.wrapping_mul(7);
        let k = (i.wrapping_mul(7) ^ (i >> 2)) & 255;
        let a = (u64::from(x) << 32) | u64::from(y);
        let b = (u64::from(y) << 32) | u64::from(x);
        let big = (u128::from(a) << 64) | u128::from(b);
        let alt = if i & 1 == 0 {
            u128::from(a)
        } else {
            (u128::from(b) << 64) | u128::from(a)
        };
        r[0] = r[0].rotate_left(3) ^ bits8(x as u8, y as u8, k);
        r[1] = r[1].rotate_left(3) ^ bits16(x as u16, y as u16, k);
        r[2] = r[2].rotate_left(3) ^ bits32(x, y, k);
        r[3] = r[3].rotate_left(3) ^ bits64(a, b, k);
        r[4] = r[4].rotate_left(3) ^ bits128(big, alt, k);
        r[5] = r[5].rotate_left(3) ^ sample(x);
    }
    // Include all masked counts, zero, single bits, and values with both
    // signs. Test every word of the wide result, not just its low half.
    for k in 0..128u32 {
        let mask = black_box(1u128 << k);
        for bits in [
            mask,
            !mask,
            0,
            0x92b0_8475_19ae_1d21_ab3e_375f_0936_25dau128 ^ mask,
        ] {
            let n = k.wrapping_mul(0x0110_0105);
            macro_rules! check {
                ($v:expr) => {{
                    let v = $v;
                    let count =
                        v.leading_zeros() | (v.trailing_zeros() << 8) | (v.count_ones() << 16);
                    r[8] = (r[8] ^ count).wrapping_mul(97);
                    let b = (v.reverse_bits()
                        ^ v.rotate_left(n)
                        ^ v.rotate_right(!n)
                        ^ v.rotate_left(16)
                        ^ v.rotate_right(25)
                        ^ v.rotate_left(63)
                        ^ v.rotate_left(72)
                        ^ v.rotate_right(119)
                        ^ v.swap_bytes()) as u128;
                    for j in 0..4 {
                        r[9] = r[9].wrapping_mul(33) ^ (b >> (32 * j)) as u32;
                    }
                }};
            }
            check!(bits as u8);
            check!(bits as u16);
            check!(bits as u32);
            check!(bits as u64);
            check!(bits);
        }
    }
    // DOSBox-X CPU 8086 leaves DX = 0xffff for raw -32768 % 1.
    // Include both signs of the unit divisor, in particular after narrowing.
    for x in black_box([i16::MIN, -129, -1, 0, 1, 129, i16::MAX]) {
        for y in black_box([-32768i16, -257, -2, -1, 1, 2, 257, 32767]) {
            let q = x.wrapping_div(y) as u16;
            let m = x.wrapping_rem(y) as u16;
            r[6] = r[6].rotate_left(3) ^ (u32::from(q) << 16) ^ u32::from(m);
        }
    }
    for x in black_box([0, 1, 65535, 65536, 0x8000_0000, 0x8001_ffff, u32::MAX]) {
        for d in black_box([
            1,
            2,
            3,
            10,
            32767,
            65535,
            65536,
            65537,
            0x8000_0000,
            u32::MAX,
        ]) {
            let n = x as i32;
            let v = d as i32;
            for value in [
                x / d,
                x % d,
                n.wrapping_div(v) as u32,
                n.wrapping_rem(v) as u32,
            ] {
                r[7] = r[7].rotate_left(5).wrapping_add(value);
            }
        }
    }
    r
}

#[cfg(target_pointer_width = "16")]
#[unsafe(no_mangle)]
pub fn main16() -> u16 {
    unsafe extern "Rust" {
        fn putch(c: u16) -> u16;
    }
    for x in exercise() {
        for j in (0..8).rev() {
            let digit = ((x >> (j * 4)) & 15) as u16;
            unsafe { putch(if digit < 10 { 48 + digit } else { 55 + digit }) };
        }
        unsafe { putch(32) };
    }
    0
}

#[cfg(target_pointer_width = "16")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    unsafe { core::arch::asm!("mov ax, 4c65h", "int 21h", options(noreturn)) }
}
