//! MIR backend verification fixture: arithmetic, negation, 8/16/32/64-bit ops,
//! shifts (const + runtime + wrapping), checked/saturating/overflowing, cmp, casts, switches.
#![no_std]
#![no_main]

use core::cmp::Ordering;

unsafe extern "Rust" {
    fn putch(c: u16) -> u16;
}

fn write_str(s: &[u8]) {
    let mut i = 0;
    while i < s.len() {
        unsafe {
            putch(u16::from(s[i]));
        }
        i += 1;
    }
}

fn fail(code: u16) -> u16 {
    write_str(b"FAIL ");
    unsafe {
        if code >= 10 {
            putch(48 + (code / 10) % 10);
        }
        putch(48 + code % 10);
    }
    write_str(b"\r\n");
    code
}

#[inline(never)]
fn black_box<T>(x: T) -> T {
    core::hint::black_box(x)
}

#[inline(never)]
fn test_neg() -> bool {
    let a8: i8 = black_box(42);
    let b8: i8 = black_box(-19);
    let a16: i16 = black_box(12_345);
    let b16: i16 = black_box(-23_456);
    let a32: i32 = black_box(1_234_567);
    let b32: i32 = black_box(-9_876_543);
    let a64: i64 = black_box(0x0123_4567_89ab_cdef);
    let b64: i64 = black_box(-987_654_321_012);
    (-a8 == -42)
        && (-b8 == 19)
        && (-black_box(0i8) == 0)
        && (-a16 == -12_345)
        && (-b16 == 23_456)
        && (-a32 == -1_234_567)
        && (-b32 == 9_876_543)
        && (-a64 == -0x0123_4567_89ab_cdef)
        && (-b64 == 987_654_321_012)
        && (-black_box(0i64) == 0)
}

#[inline(never)]
fn test_8_16_32_div_rem() -> bool {
    let u8_ok = black_box(251u8) / black_box(13) == 19
        && black_box(251u8) % black_box(13) == 4
        && black_box(-100i8) / black_box(7) == -14
        && black_box(-100i8) % black_box(7) == -2;
    let u16_ok = black_box(60_000u16) / black_box(257) == 233
        && black_box(60_000u16) % black_box(257) == 119
        && black_box(-30_000i16) / black_box(13) == -2307
        && black_box(-30_000i16) % black_box(13) == -9;
    let u32_ok = black_box(0xdead_beefu32) / black_box(10_007) == 373_331
        && black_box(0xdead_beefu32) % black_box(10_007) == 5242
        && black_box(1_000_000u32) / black_box(1_000_001) == 0
        && black_box(1_000_000u32) % black_box(1_000_001) == 1_000_000;
    let i32_ok = black_box(-1_000_000i32) / black_box(97) == -10_309
        && black_box(-1_000_000i32) % black_box(97) == -27
        && black_box(1_000_000i32) / black_box(-97) == -10_309
        && black_box(1_000_000i32) % black_box(-97) == 27
        && black_box(-1_000_000i32) / black_box(-97) == 10_309
        && black_box(-1_000_000i32) % black_box(-97) == -27;
    u8_ok && u16_ok && u32_ok && i32_ok
}

#[inline(never)]
fn test_64_ops() -> bool {
    let a = black_box(0x0001_0002_0003_0004u64);
    let b = black_box(0x0000_0005_0006_0007u64);
    let add_ok = a.wrapping_add(b) == 0x0001_0007_0009_000b;
    let sub_ok = a.wrapping_sub(b) == 0x0000_fffc_fffc_fffd;
    let mul_ok = black_box(0x1234_5678_9abcu64).wrapping_mul(black_box(0x10_0003))
        == 0x0001_2345_6789_abcu64.wrapping_mul(0x10_0003);
    let bit_ok = (a & b) == 0x0000_0000_0002_0004
        && (a | b) == 0x0001_0007_0007_0007
        && (a ^ b) == 0x0001_0007_0005_0003
        && !black_box(0u64) == u64::MAX;

    let udiv_ok = black_box(1_000_000_000_000u64) / black_box(97) == 10_309_278_350
        && black_box(1_000_000_000_000u64) % black_box(97) == 50
        && black_box(u64::MAX) / black_box(65_537) == 281_470_681_808_895
        && black_box(u64::MAX) % black_box(65_537) == 0;
    let idiv_ok = black_box(-987_654_321_012i64) / black_box(100_003) == -9_876_246
        && black_box(-987_654_321_012i64) % black_box(100_003) == -92_274
        && black_box(-987_654_321_012i64) / black_box(-100_003) == 9_876_246
        && black_box(-987_654_321_012i64) % black_box(-100_003) == -92_274;

    add_ok && sub_ok && mul_ok && bit_ok && udiv_ok && idiv_ok
}

#[inline(never)]
fn test_shifts() -> bool {
    // Variable AND wrapping shifts — specifically catches unmasked 8086 CL shift counts!
    let k0 = black_box(0u32);
    let k3 = black_box(3u32);
    let k16 = black_box(16u32);
    let k20 = black_box(20u32);
    let k32 = black_box(32u32);
    let k64 = black_box(64u32);

    let s8 = black_box(0x13u8).wrapping_shl(k3) == 0x98
        && black_box(0x13u8).wrapping_shl(black_box(8)) == 0x13
        && black_box(-64i8).wrapping_shr(k3) == -8;
    let s16 = black_box(0x1234u16).wrapping_shl(k0) == 0x1234
        && black_box(0x1234u16).wrapping_shl(k3) == 0x91a0
        && black_box(0x1234u16).wrapping_shl(k16) == 0x1234
        && black_box(0x1234u16).wrapping_shr(k16) == 0x1234
        && black_box(-1024i16).wrapping_shr(k3) == -128;
    let s32 = black_box(0x1234_5678u32).wrapping_shl(k20) == 0x6780_0000
        && black_box(0x1234_5678u32).wrapping_shr(k20) == 0x0000_0123
        && black_box(0x1234_5678u32).wrapping_shl(k32) == 0x1234_5678
        && black_box(-0x1000_0000i32).wrapping_shr(k20) == -0x100;
    let s64 = black_box(0x0123_4567_89ab_cdefu64).wrapping_shl(k20) == 0x5678_9abc_def0_0000
        && black_box(0x0123_4567_89ab_cdefu64).wrapping_shr(k20) == 0x0000_0012_3456_789a
        && black_box(0x0123_4567_89ab_cdefu64).wrapping_shl(k64) == 0x0123_4567_89ab_cdef
        && black_box(-0x0100_0000_0000i64).wrapping_shr(k20) == -0x0010_0000;
    s8 && s16 && s32 && s64
}

#[inline(never)]
fn test_checked_saturating_overflowing() -> bool {
    let u8_ok = black_box(250u8).overflowing_add(10) == (4, true)
        && black_box(5u8).overflowing_sub(10) == (251, true)
        && black_box(20u8).overflowing_mul(20) == (144, true)
        && black_box(250u8).saturating_add(20) == 255
        && black_box(5u8).saturating_sub(20) == 0;
    let i16_ok = black_box(32_000i16).checked_add(1_000).is_none()
        && black_box(-32_000i16).checked_sub(1_000).is_none()
        && black_box(300i16).checked_mul(300).is_none()
        && black_box(-200i16).checked_mul(100) == Some(-20_000)
        && black_box(32_000i16).saturating_add(2_000) == i16::MAX
        && black_box(-32_000i16).saturating_sub(2_000) == i16::MIN;
    let u32_ok = black_box(u32::MAX - 5).overflowing_add(10) == (4, true)
        && black_box(10u32).overflowing_sub(20) == (u32::MAX - 9, true)
        && black_box(100_000u32).overflowing_mul(100_000).1
        && black_box(1_000u32).checked_mul(2_000) == Some(2_000_000);
    let u64_ok = black_box(u64::MAX - 3).overflowing_add(5) == (1, true)
        && black_box(3u64).overflowing_sub(5) == (u64::MAX - 1, true)
        && black_box(u64::MAX).saturating_add(1) == u64::MAX
        && black_box(10u64).saturating_sub(100) == 0;
    u8_ok && i16_ok && u32_ok && u64_ok
}

#[inline(never)]
fn test_cmp_casts_and_switches() -> bool {
    let cmp_ok = black_box(-5i8).cmp(&black_box(3)) == Ordering::Less
        && black_box(300u16).cmp(&black_box(300)) == Ordering::Equal
        && black_box(-1i32).cmp(&black_box(-2)) == Ordering::Greater
        && black_box(0x0001_0000_0000_0000u64).cmp(&black_box(0x0000_ffff_ffff_ffffu64))
            == Ordering::Greater
        && black_box(-0x0001_0000_0000_0001i64).cmp(&black_box(-0x0001_0000_0000_0000i64))
            == Ordering::Less;

    // Sign & zero extension chains
    let neg_byte: i8 = black_box(-42);
    let cast_ok = (neg_byte as i16) == -42
        && (neg_byte as i32) == -42
        && (neg_byte as i64) == -42
        && (black_box(0xfe_u8) as u64) == 254
        && (black_box(0x1234_5678_9abc_def0u64) as u16) == 0xdef0;

    // 64-bit switch
    let sw = match black_box(0x0001_0000_0000_0002u64) {
        0x0001_0000_0000_0001 => 1u16,
        0x0001_0000_0000_0002 => 2u16,
        0x0002_0000_0000_0002 => 3u16,
        _ => 99u16,
    };
    cmp_ok && cast_ok && sw == 2
}

#[unsafe(no_mangle)]
pub fn main16() -> u16 {
    if !test_neg() {
        return fail(1);
    }
    if !test_8_16_32_div_rem() {
        return fail(2);
    }
    if !test_64_ops() {
        return fail(3);
    }
    if !test_shifts() {
        return fail(4);
    }
    if !test_checked_saturating_overflowing() {
        return fail(5);
    }
    if !test_cmp_casts_and_switches() {
        return fail(6);
    }
    write_str(b"ARITH PASS\r\n");
    0
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    write_str(b"ARITH PANIC\r\n");
    loop {}
}
