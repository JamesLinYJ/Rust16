//! C-ABI entry points exercised through the release rust16-rustc binary.
//! No dereference of the synthetic addresses. Local array accesses are in bounds.
#![no_std]
#![allow(clippy::modulo_one)]

#[unsafe(no_mangle)]
pub extern "C" fn stride3(base: usize, i: isize) -> usize {
    (base as *const [u8; 3]).wrapping_offset(i) as usize
}

#[unsafe(no_mangle)]
pub extern "C" fn stride5_sub(base: usize, i: usize) -> usize {
    (base as *const [u8; 5]).wrapping_sub(i) as usize
}

#[unsafe(no_mangle)]
pub extern "C" fn stride16(base: usize, i: usize) -> usize {
    (base as *const [u16; 8]).wrapping_add(i) as usize
}

#[unsafe(no_mangle)]
pub extern "C" fn stride257(base: usize, i: isize) -> usize {
    (base as *const [u8; 257]).wrapping_offset(i) as usize
}

#[inline(never)]
fn step<const N: usize>(p: usize, i: isize) -> usize {
    (p as *const [u8; N]).wrapping_offset(i) as usize
}

#[unsafe(no_mangle)]
pub extern "C" fn compose(base: usize, i: isize, j: isize) -> usize {
    let p = step::<3>(base, i);
    if i < j {
        step::<5>(p, j).wrapping_add(base)
    } else {
        step::<16>(p, j) ^ base
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn pick(a: u16, b: u16, k: usize) -> u16 {
    let rows = [[b, a, b], [a, b, a]];
    rows[k & 1][1]
}

#[unsafe(no_mangle)]
pub extern "C" fn signed_sat(x: i16, y: i16) -> i16 {
    x.saturating_add(y)
}

#[unsafe(no_mangle)]
pub extern "C" fn unit_divisor(x: i16) -> i16 {
    x.wrapping_rem(1)
}

#[unsafe(no_mangle)]
pub extern "C" fn reduce(x: u16, y: u16) -> u16 {
    x.wrapping_mul(9).wrapping_add(y) ^ 0x52a7
}

#[unsafe(no_mangle)]
pub extern "C" fn rotate_shift(x: u16, n: u16) -> u16 {
    x.rotate_left(n as u32) ^ x.wrapping_shr(n as u32)
}

#[unsafe(no_mangle)]
pub extern "C" fn wide_rotate(x: u32, y: u32) -> u32 {
    x.wrapping_add(y).rotate_right(8)
}

#[repr(C)]
pub struct Result3(u16, u16, u16);

#[unsafe(no_mangle)]
pub extern "C" fn aggregate(x: u16, y: u16) -> Result3 {
    Result3(x.wrapping_sub(y), x ^ y, x.wrapping_add(y))
}

#[unsafe(no_mangle)]
pub extern "C" fn digit_quotient(a: u64) -> u64 {
    a / (37 << 16)
}

#[unsafe(no_mangle)]
pub extern "C" fn digit_remainder(a: u128) -> u128 {
    a % (257 << 64)
}

#[unsafe(no_mangle)]
pub extern "C" fn high_mask(a: u128) -> u128 {
    a % (1 << 103)
}

#[unsafe(no_mangle)]
pub extern "C" fn digit_product(a: u64) -> u64 {
    a.wrapping_mul(1000)
}

#[unsafe(no_mangle)]
pub extern "C" fn signed_product(a: i128) -> i128 {
    a.wrapping_mul(3 << 32)
}

#[unsafe(no_mangle)]
pub extern "C" fn negative_unit(a: i64) -> i64 {
    a.wrapping_div(-1)
}

#[unsafe(no_mangle)]
pub extern "C" fn div_overflow_flag(a: i128) -> u16 {
    a.overflowing_div(-1).1 as u16
}

#[unsafe(no_mangle)]
pub extern "C" fn div_overflow_pair(a: i64) -> u16 {
    let (value, overflow) = a.overflowing_div(-1);
    value as u16 ^ overflow as u16
}

#[unsafe(no_mangle)]
pub extern "C" fn power_quotient(a: u64) -> u64 {
    a / (1 << 19)
}

#[unsafe(no_mangle)]
pub extern "C" fn power_product(a: u128) -> u128 {
    a.wrapping_mul(1 << 15)
}

#[unsafe(no_mangle)]
pub extern "C" fn masked_triplet(a: u16, b: u16, k: usize) -> u16 {
    let rows = [a, b, a ^ b];
    rows[k & 3]
}

#[unsafe(no_mangle)]
pub extern "C" fn modulo_triplet(a: u16, b: u16, k: usize) -> u16 {
    let rows = [a, b, a ^ b];
    rows[k % 3]
}

#[unsafe(no_mangle)]
pub extern "C" fn offset_band(a: u16, b: u16) -> u16 {
    let index = (a as u8 as u16 >> 3) * 3 + 2;
    if index < 96 { b } else { a }
}

#[unsafe(no_mangle)]
pub extern "C" fn safe_quotient(x: u16, y: u16) -> u16 {
    x / (y | 1)
}

#[unsafe(no_mangle)]
pub extern "C" fn checked_quotient(x: u16, y: u16) -> u16 {
    x / (y & 15)
}

#[unsafe(no_mangle)]
pub extern "C" fn checked_negative(x: i16) -> i16 {
    x / -1
}

#[unsafe(no_mangle)]
pub extern "C" fn narrow_q(x: u16, y: u16) -> u32 {
    (x as u32) / (y as u32)
}

#[unsafe(no_mangle)]
pub extern "C" fn narrow_r(x: u16, y: u16) -> u32 {
    (x as u32) % (y as u32)
}

#[unsafe(no_mangle)]
pub extern "C" fn narrow_mul(x: u16, y: u16) -> u32 {
    (x as u32).wrapping_mul(y as u32)
}

#[unsafe(no_mangle)]
pub extern "C" fn narrow_identity(x: u16, y: u16) -> u16 {
    (x & 255) % (y | 256)
}

#[unsafe(no_mangle)]
pub extern "C" fn w8(x: u8) -> u64 {
    x as u64
}

#[unsafe(no_mangle)]
pub extern "C" fn w8s(x: i8) -> i128 {
    x as i128
}

#[unsafe(no_mangle)]
pub extern "C" fn w16(x: u16) -> u128 {
    x as u128
}

#[unsafe(no_mangle)]
pub extern "C" fn w16s(x: i16) -> i64 {
    x as i64
}

#[unsafe(no_mangle)]
pub extern "C" fn w32(x: u32) -> u128 {
    x as u128
}

#[unsafe(no_mangle)]
pub extern "C" fn w32s(x: i32) -> i64 {
    x as i64
}

#[unsafe(no_mangle)]
pub extern "C" fn w64(x: u64) -> u128 {
    x as u128
}

#[unsafe(no_mangle)]
pub extern "C" fn w64s(x: i64) -> i128 {
    x as i128
}

#[unsafe(no_mangle)]
pub extern "C" fn low8(x: u128) -> u8 {
    x as u8
}

#[unsafe(no_mangle)]
pub extern "C" fn low16(x: u64) -> u16 {
    x as u16
}

#[unsafe(no_mangle)]
pub extern "C" fn low32(x: u128) -> u32 {
    x as u32
}

#[unsafe(no_mangle)]
pub extern "C" fn low64(x: u128) -> u64 {
    x as u64
}

#[unsafe(no_mangle)]
pub extern "C" fn inv64(x: u64) -> u64 {
    !x
}

#[unsafe(no_mangle)]
pub extern "C" fn inv128(x: u128) -> u128 {
    !x
}

#[unsafe(no_mangle)]
pub extern "C" fn neg64(x: i64) -> i64 {
    x.wrapping_neg()
}

#[unsafe(no_mangle)]
pub extern "C" fn neg128(x: i128) -> i128 {
    x.wrapping_neg()
}

#[unsafe(no_mangle)]
pub extern "C" fn negf(x: f64) -> f64 {
    -x
}

#[unsafe(no_mangle)]
pub extern "C" fn passthrough(x: u128) -> u128 {
    x
}

#[unsafe(no_mangle)]
pub extern "C" fn end_add64(x: u64, y: u64) -> u64 {
    x.wrapping_add(y)
}

#[unsafe(no_mangle)]
pub extern "C" fn end_sub64(x: u64, y: u64) -> u64 {
    x.wrapping_sub(y)
}

#[unsafe(no_mangle)]
pub extern "C" fn end_xor64(x: u64, y: u64) -> u64 {
    x ^ y
}

#[unsafe(no_mangle)]
pub extern "C" fn end_and64(x: u64, y: u64) -> u64 {
    x & y
}

#[unsafe(no_mangle)]
pub extern "C" fn end_or64(x: u64, y: u64) -> u64 {
    x | y
}

#[unsafe(no_mangle)]
pub extern "C" fn end_add128(x: u128, y: u128) -> u128 {
    x.wrapping_add(y)
}

#[unsafe(no_mangle)]
pub extern "C" fn end_sub128(x: u128, y: u128) -> u128 {
    x.wrapping_sub(y)
}

#[unsafe(no_mangle)]
pub extern "C" fn end_xor128(x: u128, y: u128) -> u128 {
    x ^ y
}

#[unsafe(no_mangle)]
pub extern "C" fn end_and128(x: u128, y: u128) -> u128 {
    x & y
}

#[unsafe(no_mangle)]
pub extern "C" fn end_or128(x: u128, y: u128) -> u128 {
    x | y
}

#[unsafe(no_mangle)]
pub extern "C" fn end_reused(x: u128) -> u128 {
    x.wrapping_add(x)
}

#[unsafe(no_mangle)]
pub extern "C" fn end_branch(x: u128, y: u128) -> u128 {
    if x as u16 == 0 {
        x.wrapping_sub(y)
    } else {
        x ^ y
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn end_signed(x: i32) -> u128 {
    x as u128
}

#[unsafe(no_mangle)]
pub extern "C" fn end_reorder(x: u64, y: u64) -> u128 {
    (u128::from(x) << 64) | u128::from(y)
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_lt(x: u128, y: u128) -> bool {
    x < y
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_ge(x: u64, y: u64) -> bool {
    x >= y
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_sle(x: i128, y: i128) -> bool {
    x <= y
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_sgt(x: i64, y: i64) -> bool {
    x > y
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_eq(x: u128, y: u128) -> bool {
    x == y
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_ne(x: u64, y: u64) -> bool {
    x != y
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_neg(x: i128) -> bool {
    x < 0
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_lte16(x: u128) -> bool {
    x <= u16::MAX as u128
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_lte64(x: u128) -> bool {
    x <= u64::MAX as u128
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_left(x: i64) -> bool {
    -65536i64 > x
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_long(x: u128) -> bool {
    x >= 0x1234_1567_1898_0023_3149_0000_0000_0000
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_zero(x: u128) -> bool {
    x == 0
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_cmpu(x: u128, y: u128) -> u8 {
    x.cmp(&y) as i8 as u8
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_cmps(x: i128, y: i128) -> u8 {
    x.cmp(&y) as i8 as u8
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_wrap(x: u64, y: u64) -> bool {
    x.wrapping_add(y) < x
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_pick(x: u128, y: u128) -> u8 {
    if x > y { 9 } else { 37 }
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_signed(x: i128, y: i128) -> u16 {
    if x <= y { 27 } else { 38 }
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_equal(x: u64, y: u64) -> u16 {
    if x == y { 27 } else { 38 }
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_nonnegative(x: i128) -> u16 {
    if x >= 0 { 27 } else { 38 }
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_one_word(x: u128) -> u16 {
    if x < (1 << 112) { 27 } else { 38 }
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_cut(x: i128) -> u16 {
    if (3 << 80) > x { 27 } else { 38 }
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_chain(x: u128, y: u128) -> u16 {
    if x < y && y <= u64::MAX as u128 {
        27
    } else {
        38
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_require(x: i128, y: i128) -> u16 {
    assert!(x >= y);
    27
}

#[unsafe(no_mangle)]
pub extern "C" fn wc_require_small(x: u128) -> u16 {
    assert!(x <= u64::MAX as u128);
    38
}

// Observe complete by-value transfers through a second compiled function.
#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn arg64_callee(x: u64, salt: u16) -> u16 {
    let lo = (x as u16).wrapping_add((x >> 16) as u16);
    let hi = ((x >> 48) as u16).wrapping_sub((x >> 32) as u16);
    (lo ^ hi).wrapping_add(salt)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn arg128_callee(x: u128) -> u16 {
    arg64_callee(x as u64, arg64_callee((x >> 64) as u64, 7))
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn arg_small_callee(x: Result3) -> Result3 {
    Result3(x.1, x.2, x.0)
}

#[unsafe(no_mangle)]
pub extern "C" fn arg64(x: u64) -> u16 {
    arg64_callee(x, 0xfffe)
}

#[unsafe(no_mangle)]
pub extern "C" fn arg128(x: u128) -> u16 {
    arg128_callee(x)
}

#[unsafe(no_mangle)]
pub extern "C" fn arg_both(x: u64, y: u64) -> u16 {
    arg64_callee(x, arg64_callee(y, 3))
}

#[unsafe(no_mangle)]
pub extern "C" fn arg_literal(x: u16) -> u16 {
    arg64_callee(0x0080_ffff_0000_0001, x)
}

#[unsafe(no_mangle)]
pub extern "C" fn arg_three(x: Result3) -> Result3 {
    arg_small_callee(x)
}

#[unsafe(no_mangle)]
pub extern "C" fn fp_zero(x: f32) -> u16 {
    (x == -0.0) as u16
}

#[unsafe(no_mangle)]
pub extern "C" fn fp_above(x: f32) -> u16 {
    if 4.0 < x { 27 } else { 38 }
}

#[unsafe(no_mangle)]
pub extern "C" fn fp_below(x: f32) -> u16 {
    (x <= 2.5) as u16
}

#[unsafe(no_mangle)]
pub extern "C" fn fp_ordered(x: f64) -> u16 {
    (!x.is_nan()) as u16
}

#[unsafe(no_mangle)]
pub extern "C" fn fp_signed(x: f64) -> u16 {
    (x < -1.0) as u16
}

#[unsafe(no_mangle)]
pub extern "C" fn fp_cut(x: f64) -> u16 {
    (x >= f64::from_bits(0x3ff0_00ff_0011_9911)) as u16
}

#[unsafe(no_mangle)]
pub extern "C" fn fp_finite(x: f64) -> u16 {
    if f64::NEG_INFINITY < x && x < f64::INFINITY {
        27
    } else {
        38
    }
}
