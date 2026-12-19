//! Full-Rust verification fixture: complete `u128`/`i128` arithmetic,
//! negation, bitwise not/and/or/xor, shifts (const + runtime + wrapping),
//! mul/div/rem, checked/saturating/overflowing, bit intrinsics, switches, and `core::fmt`.
#![no_std]
#![no_main]

use core::cmp::Ordering;
use core::fmt::{self, Write};
use core::hint::black_box;

unsafe extern "Rust" {
    fn putch(c: u16) -> u16;
}

fn write_bytes(s: &[u8]) {
    let mut i = 0;
    while i < s.len() {
        unsafe {
            putch(u16::from(s[i]));
        }
        i += 1;
    }
}

fn fail(code: u16) -> u16 {
    write_bytes(b"I128 FAIL ");
    unsafe {
        putch(48 + (code % 10));
    }
    write_bytes(b"\r\n");
    code
}

struct BufWriter {
    buf: [u8; 256],
    len: usize,
}

impl BufWriter {
    const fn new() -> Self {
        Self {
            buf: [0u8; 256],
            len: 0,
        }
    }
    fn as_bytes(&self) -> &[u8] {
        &self.buf[..self.len]
    }
}

impl Write for BufWriter {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let b = s.as_bytes();
        if self.len + b.len() > self.buf.len() {
            return Err(fmt::Error);
        }
        self.buf[self.len..self.len + b.len()].copy_from_slice(b);
        self.len += b.len();
        Ok(())
    }
}

#[inline(never)]
fn test_add_sub_neg_not_bit() -> bool {
    const A: u128 = 0x0123_4567_89ab_cdef_fedc_ba98_7654_3210;
    const B: u128 = 0x0011_2233_4455_6677_8899_aabb_ccdd_eeff;
    const EXP_ADD: u128 = A.wrapping_add(B);
    const EXP_SUB: u128 = A.wrapping_sub(B);
    const EXP_AND: u128 = A & B;
    const EXP_OR: u128 = A | B;
    const EXP_XOR: u128 = A ^ B;
    const EXP_NOT: u128 = !A;

    let a = black_box(A);
    let b = black_box(B);
    let s = black_box(123_456_789_012_345_678_901_234_567_890i128);
    a.wrapping_add(b) == EXP_ADD
        && a.wrapping_sub(b) == EXP_SUB
        && (a & b) == EXP_AND
        && (a | b) == EXP_OR
        && (a ^ b) == EXP_XOR
        && (!a) == EXP_NOT
        && (-s) == -123_456_789_012_345_678_901_234_567_890i128
        && (-(-s)) == s
        && (-black_box(0i128)) == 0
}

#[inline(never)]
fn test_mul_div_rem() -> bool {
    const X: u128 = 0x0000_0001_2345_6789_abcd_ef01_2345_6789;
    const Y: u128 = 0x0000_0000_0000_0001_0000_0007_0000_0003;
    const EXP_MUL: u128 = X.wrapping_mul(Y);
    const EXP_UQ: u128 = X / Y;
    const EXP_UR: u128 = X % Y;

    const BIG: u128 = u128::MAX;
    const DIV: u128 = 1_000_000_000_000_000_003;
    const EXP_BQ: u128 = BIG / DIV;
    const EXP_BR: u128 = BIG % DIV;

    const SX: i128 = -100_000_000_000_000_000_000_000_000_007i128;
    const SY: i128 = 987_654_321_012_345i128;
    const EXP_SQ1: i128 = SX / SY;
    const EXP_SR1: i128 = SX % SY;
    const EXP_SQ2: i128 = SX / (-SY);
    const EXP_SR2: i128 = SX % (-SY);

    black_box(X).wrapping_mul(black_box(Y)) == EXP_MUL
        && black_box(X) / black_box(Y) == EXP_UQ
        && black_box(X) % black_box(Y) == EXP_UR
        && black_box(BIG) / black_box(DIV) == EXP_BQ
        && black_box(BIG) % black_box(DIV) == EXP_BR
        && black_box(SX) / black_box(SY) == EXP_SQ1
        && black_box(SX) % black_box(SY) == EXP_SR1
        && black_box(SX) / black_box(-SY) == EXP_SQ2
        && black_box(SX) % black_box(-SY) == EXP_SR2
}

#[inline(never)]
fn test_shifts() -> bool {
    const U: u128 = 0x0123_4567_89ab_cdef_1020_3040_5060_7080;
    const S: i128 = -0x0100_0000_0000_0000_0000_0000_0000i128;
    const SHL_37: u128 = U << 37;
    const SHR_37: u128 = U >> 37;
    const SHL_73: u128 = U << 73;
    const SHR_73: u128 = U >> 73;
    const SAR_52: i128 = S >> 52;

    black_box(U).wrapping_shl(black_box(0)) == U
        && black_box(U).wrapping_shl(black_box(37)) == SHL_37
        && black_box(U).wrapping_shr(black_box(37)) == SHR_37
        && black_box(U).wrapping_shl(black_box(73)) == SHL_73
        && black_box(U).wrapping_shr(black_box(73)) == SHR_73
        && black_box(U).wrapping_shl(black_box(128)) == U
        && black_box(U).wrapping_shr(black_box(128)) == U
        && black_box(S).wrapping_shr(black_box(52)) == SAR_52
}

#[inline(never)]
fn test_overflow_saturating_bits_cmp_switch() -> bool {
    let ovf_ok = black_box(u128::MAX - 2).overflowing_add(5) == (2, true)
        && black_box(2u128).overflowing_sub(5) == (u128::MAX - 2, true)
        && black_box(1u128 << 70).overflowing_mul(1u128 << 70) == (0, true)
        && black_box(1u128 << 60).checked_mul(1u128 << 60) == Some(1u128 << 120)
        && black_box(u128::MAX).saturating_add(10) == u128::MAX
        && black_box(10u128).saturating_sub(20) == 0
        && black_box(i128::MIN).saturating_sub(1) == i128::MIN;

    const P: u128 = 0x0001_0000_0000_0000_0000_0000_0000_0080;
    const EXP_BSWAP: u128 = P.swap_bytes();
    const EXP_ROTL: u128 = P.rotate_left(13);
    const EXP_ROTR: u128 = P.rotate_right(13);
    let bit_ok = black_box(P).trailing_zeros() == 7
        && black_box(P).leading_zeros() == 15
        && black_box(0u128).trailing_zeros() == 128
        && black_box(0u128).leading_zeros() == 128
        && black_box(P).count_ones() == 2
        && black_box(P).swap_bytes() == EXP_BSWAP
        && black_box(P).rotate_left(black_box(13)) == EXP_ROTL
        && black_box(P).rotate_right(black_box(13)) == EXP_ROTR;

    let cmp_ok = black_box(1u128 << 100).cmp(&black_box(1u128 << 99)) == Ordering::Greater
        && black_box(-1i128 << 100).cmp(&black_box(1i128 << 99)) == Ordering::Less
        && (black_box(-42i8) as i128) == -42
        && (black_box(P) as u16) == 0x0080;

    let sw = match black_box(1u128 << 80) {
        0 => 1u16,
        x if x == (1u128 << 80) => 42u16,
        _ => 99u16,
    };

    ovf_ok && bit_ok && cmp_ok && sw == 42
}

#[inline(never)]
fn test_fmt_128() -> bool {
    let mut w = BufWriter::new();
    let r = write!(
        w,
        "u={} i={} x={:x}",
        black_box(u128::MAX),
        black_box(i128::MIN),
        black_box(0xdead_beef_cafe_babe_0123_4567_89ab_cdefu128),
    );
    if r.is_err() {
        return false;
    }
    write_bytes(w.as_bytes());
    write_bytes(b"\r\n");
    w.as_bytes()
        == b"u=340282366920938463463374607431768211455 i=-170141183460469231731687303715884105728 x=deadbeefcafebabe0123456789abcdef"
}

#[unsafe(no_mangle)]
pub fn main16() -> u16 {
    if !test_add_sub_neg_not_bit() {
        return fail(1);
    }
    if !test_mul_div_rem() {
        return fail(2);
    }
    if !test_shifts() {
        return fail(3);
    }
    if !test_overflow_saturating_bits_cmp_switch() {
        return fail(4);
    }
    if !test_fmt_128() {
        return fail(5);
    }
    write_bytes(b"I128 PASS\r\n");
    0
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    write_bytes(b"I128 PANIC\r\n");
    loop {}
}
