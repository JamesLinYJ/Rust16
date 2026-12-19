//! Phase F Root-Cause Breaker Suite — Backend (H1, H2, H4, H5, H6):
//!   H1: Signed MIN / -1 and MIN % -1 wrapping/overflowing across i8..i128 (no #DE INT 0!)
//!   H2: Dynamic shift count masking (wrapping + raw BinOp::Shl/Shr) across 8/16/32/64/128-bit & 8086/286/386
//!   H4: Peephole [bp+d] vs *mut alias invalidation & cross-BB store liveness
//!   H5: IEEE-754 softfloat subnormal/subnormal, double-rounding, -0.0, invalid ops, sNaN
//!   H6: ptr::copy multi-byte stride overlap, ZST-interspersed args, dangling ZST const slices, cross-crate global_asm!
#![no_std]
#![no_main]

use core::hint::black_box;
use dos16::println;

dos16::entry!(main);

// --- H1: Signed MIN / -1 and MIN % -1 (wrapping & overflowing, i8..i128) ---
#[inline(never)]
fn test_h1_signed_min_div_neg1() -> bool {
    let ok8 = black_box(i8::MIN).wrapping_div(black_box(-1)) == i8::MIN
        && black_box(i8::MIN).wrapping_rem(black_box(-1)) == 0
        && black_box(i8::MIN).overflowing_div(black_box(-1)) == (i8::MIN, true)
        && black_box(i8::MIN).overflowing_rem(black_box(-1)) == (0, true);
    let ok16 = black_box(i16::MIN).wrapping_div(black_box(-1)) == i16::MIN
        && black_box(i16::MIN).wrapping_rem(black_box(-1)) == 0
        && black_box(i16::MIN).overflowing_div(black_box(-1)) == (i16::MIN, true)
        && black_box(i16::MIN).overflowing_rem(black_box(-1)) == (0, true);
    let ok32 = black_box(i32::MIN).wrapping_div(black_box(-1)) == i32::MIN
        && black_box(i32::MIN).wrapping_rem(black_box(-1)) == 0
        && black_box(i32::MIN).overflowing_div(black_box(-1)) == (i32::MIN, true)
        && black_box(i32::MIN).overflowing_rem(black_box(-1)) == (0, true);
    let ok64 = black_box(i64::MIN).wrapping_div(black_box(-1)) == i64::MIN
        && black_box(i64::MIN).wrapping_rem(black_box(-1)) == 0
        && black_box(i64::MIN).overflowing_div(black_box(-1)) == (i64::MIN, true)
        && black_box(i64::MIN).overflowing_rem(black_box(-1)) == (0, true);
    let ok128 = black_box(i128::MIN).wrapping_div(black_box(-1)) == i128::MIN
        && black_box(i128::MIN).wrapping_rem(black_box(-1)) == 0
        && black_box(i128::MIN).overflowing_div(black_box(-1)) == (i128::MIN, true)
        && black_box(i128::MIN).overflowing_rem(black_box(-1)) == (0, true);
    ok8 && ok16 && ok32 && ok64 && ok128
}

// --- H2: Dynamic shift count masking (wrapping + raw BinOp::Shl/Shr) on 8086 / 286 / 386 ---
#[inline(never)]
fn test_h2_dynamic_shift_masking() -> bool {
    const COUNTS: [u32; 17] = [
        0, 1, 7, 8, 15, 16, 17, 31, 32, 33, 63, 64, 65, 127, 128, 129, 255,
    ];
    for &raw_k in &COUNTS {
        let k = black_box(raw_k);
        let m8 = k & 7;
        let u8v = black_box(0xA5u8);
        let i8v = black_box(-0x5Bi8);
        if u8v.wrapping_shl(k) != (0xA5u8 << m8)
            || u8v.wrapping_shr(k) != (0xA5u8 >> m8)
            || i8v.wrapping_shr(k) != (-0x5Bi8 >> m8)
            || (u8v << k) != (0xA5u8 << m8)
            || (u8v >> k) != (0xA5u8 >> m8)
            || (i8v >> k) != (-0x5Bi8 >> m8)
        {
            println!("H2 8-bit fail at k={}", raw_k);
            return false;
        }
        let m16 = k & 15;
        let u16v = black_box(0xA53Cu16);
        let i16v = black_box(-0x5AC4i16);
        if u16v.wrapping_shl(k) != (0xA53Cu16 << m16)
            || u16v.wrapping_shr(k) != (0xA53Cu16 >> m16)
            || i16v.wrapping_shr(k) != (-0x5AC4i16 >> m16)
            || (u16v << k) != (0xA53Cu16 << m16)
            || (u16v >> k) != (0xA53Cu16 >> m16)
            || (i16v >> k) != (-0x5AC4i16 >> m16)
        {
            println!("H2 16-bit fail at k={}", raw_k);
            return false;
        }
        let m32 = k & 31;
        let u32v = black_box(0xA53C_1234u32);
        let i32v = black_box(-0x5AC3_EDCCi32);
        if u32v.wrapping_shl(k) != (0xA53C_1234u32 << m32)
            || u32v.wrapping_shr(k) != (0xA53C_1234u32 >> m32)
            || i32v.wrapping_shr(k) != (-0x5AC3_EDCCi32 >> m32)
            || (u32v << k) != (0xA53C_1234u32 << m32)
            || (u32v >> k) != (0xA53C_1234u32 >> m32)
            || (i32v >> k) != (-0x5AC3_EDCCi32 >> m32)
        {
            println!("H2 32-bit fail at k={}", raw_k);
            return false;
        }
        let m64 = k & 63;
        let u64v = black_box(0xA53C_1234_5678_9ABCu64);
        let i64v = black_box(-0x5AC3_EDCB_A987_6544i64);
        if u64v.wrapping_shl(k) != (0xA53C_1234_5678_9ABCu64 << m64)
            || u64v.wrapping_shr(k) != (0xA53C_1234_5678_9ABCu64 >> m64)
            || i64v.wrapping_shr(k) != (-0x5AC3_EDCB_A987_6544i64 >> m64)
            || (u64v << k) != (0xA53C_1234_5678_9ABCu64 << m64)
            || (u64v >> k) != (0xA53C_1234_5678_9ABCu64 >> m64)
        {
            println!("H2 64-bit fail at k={}", raw_k);
            return false;
        }
        let m128 = k & 127;
        let u128v = black_box(0xA53C_1234_5678_9ABC_DEF0_1357_2468_ACE0u128);
        let i128v = black_box(-0x5AC3_EDCB_A987_6543_210F_ECA8_DB97_5320i128);
        if u128v.wrapping_shl(k) != (0xA53C_1234_5678_9ABC_DEF0_1357_2468_ACE0u128 << m128)
            || u128v.wrapping_shr(k) != (0xA53C_1234_5678_9ABC_DEF0_1357_2468_ACE0u128 >> m128)
            || i128v.wrapping_shr(k) != (-0x5AC3_EDCB_A987_6543_210F_ECA8_DB97_5320i128 >> m128)
            || (u128v << k) != (0xA53C_1234_5678_9ABC_DEF0_1357_2468_ACE0u128 << m128)
            || (u128v >> k) != (0xA53C_1234_5678_9ABC_DEF0_1357_2468_ACE0u128 >> m128)
        {
            println!("H2 128-bit fail at k={}", raw_k);
            return false;
        }
    }
    true
}

// --- H4: Peephole [bp+d] vs *mut alias invalidation & cross-BB store liveness ---
#[inline(never)]
fn peephole_alias_16(init: u16, repl: u16) -> u16 {
    let mut local = init;
    let ptr: *mut u16 = &raw mut local;
    unsafe {
        local = init.wrapping_add(1);
        core::ptr::write(ptr, repl);
    }
    local
}

#[inline(never)]
fn peephole_alias_8_and_cross_bb(flag: bool, val: u8) -> (u8, u16) {
    let mut byte_slot: u8 = val;
    let ptr: *mut u8 = &raw mut byte_slot;
    let widened: u16 = u16::from(byte_slot);
    if flag {
        unsafe {
            core::ptr::write(ptr, val.wrapping_add(7));
        }
    }
    (byte_slot, widened)
}

#[inline(never)]
fn peephole_u8_store_cross_bb(x: u8, cond: bool) -> (u16, u8) {
    let b = x.wrapping_add(1);
    let w = u16::from(b);
    if cond { (w, b) } else { (w + 1, b) }
}

#[inline(never)]
fn peephole_stos_alias() -> u32 {
    let mut word: u32 = 0x1122_3344;
    let p = (&raw mut word) as *mut u8;
    unsafe {
        core::ptr::write_bytes(p, 0xAA, 4);
    }
    word
}

#[inline(never)]
fn test_h4_peephole_aliasing() -> bool {
    let r1 = peephole_alias_16(black_box(10), black_box(0xBEEF));
    let (b1, w1) = peephole_alias_8_and_cross_bb(black_box(false), black_box(0x42));
    let (b2, w2) = peephole_alias_8_and_cross_bb(black_box(true), black_box(0x42));
    let (cw1, cb1) = peephole_u8_store_cross_bb(black_box(41), black_box(true));
    let (cw2, cb2) = peephole_u8_store_cross_bb(black_box(41), black_box(false));
    let r3 = peephole_stos_alias();
    if r1 != 0xBEEF
        || b1 != 0x42
        || w1 != 0x42
        || b2 != 0x49
        || w2 != 0x42
        || cw1 != 42
        || cb1 != 42
        || cw2 != 43
        || cb2 != 42
        || r3 != 0xAAAA_AAAA
    {
        println!(
            "H4 fail: r1={:x} b1={:x} w1={:x} b2={:x} w2={:x} r3={:x}",
            r1, b1, w1, b2, w2, r3
        );
        return false;
    }
    true
}

// --- H5: IEEE-754 softfloat corner cases ---
#[inline(never)]
fn test_h5_ieee754_corners() -> bool {
    let sub1_32 = black_box(f32::from_bits(1));
    let sub7_32 = black_box(f32::from_bits(7));
    let sub2_32 = black_box(f32::from_bits(2));
    let sub1_64 = black_box(f64::from_bits(1));
    let sub7_64 = black_box(f64::from_bits(7));
    let sub2_64 = black_box(f64::from_bits(2));
    if (sub1_32 / sub1_32).to_bits() != 1.0f32.to_bits()
        || (sub7_32 / sub2_32).to_bits() != 3.5f32.to_bits()
        || (sub1_64 / sub1_64).to_bits() != 1.0f64.to_bits()
        || (sub7_64 / sub2_64).to_bits() != 3.5f64.to_bits()
    {
        println!("H5 subnormal div fail");
        return false;
    }

    const F32_PAIRS: [(u32, u32); 6] = [
        (0x0080_0001, 0x3f00_0001),
        (0x0040_0003, 0x3f40_0001),
        (0x0000_0003, 0x3f00_0000),
        (0x0000_0005, 0x3f00_0000),
        (0x0000_0007, 0x3f00_0000),
        (0x0080_0000, 0x3f00_0001),
    ];
    for &(ab, bb) in &F32_PAIRS {
        let exp = (f32::from_bits(ab) * f32::from_bits(bb)).to_bits();
        let got = (black_box(f32::from_bits(ab)) * black_box(f32::from_bits(bb))).to_bits();
        if got != exp {
            println!("H5 f32 underflow mul fail: got {:08x} exp {:08x}", got, exp);
            return false;
        }
    }
    const F64_PAIRS: [(u64, u64); 5] = [
        (0x0010_0000_0000_0001, 0x3fe0_0000_0000_0001),
        (0x0010_0000_0000_0000, 0x3fe0_0000_0000_0001),
        (3, 0x3fe0_0000_0000_0000),
        (5, 0x3fe0_0000_0000_0000),
        (7, 0x3fe0_0000_0000_0000),
    ];
    for &(ab, bb) in &F64_PAIRS {
        let exp = (f64::from_bits(ab) * f64::from_bits(bb)).to_bits();
        let got = (black_box(f64::from_bits(ab)) * black_box(f64::from_bits(bb))).to_bits();
        if got != exp {
            println!(
                "H5 f64 underflow mul fail: got {:016x} exp {:016x}",
                got, exp
            );
            return false;
        }
    }

    let pz32 = black_box(0.0f32);
    let nz32 = black_box(-0.0f32);
    let pz64 = black_box(0.0f64);
    let nz64 = black_box(-0.0f64);
    let sz_ok = (nz32 + nz32).to_bits() == 0x8000_0000
        && (nz32 + pz32).to_bits() == 0x0000_0000
        && (pz32 + nz32).to_bits() == 0x0000_0000
        && (nz32 - pz32).to_bits() == 0x8000_0000
        && (black_box(-3.5f32) - black_box(-3.5f32)).to_bits() == 0x0000_0000
        && (nz64 + nz64).to_bits() == 0x8000_0000_0000_0000
        && (nz64 + pz64).to_bits() == 0x0000_0000_0000_0000
        && (nz64 - pz64).to_bits() == 0x8000_0000_0000_0000
        && (black_box(-3.5f64) - black_box(-3.5f64)).to_bits() == 0x0000_0000_0000_0000;
    if !sz_ok {
        println!("H5 signed zero fail");
        return false;
    }

    let inf32 = black_box(f32::INFINITY);
    let inf64 = black_box(f64::INFINITY);
    let snan32 = black_box(f32::from_bits(0x7f80_0001));
    let snan64 = black_box(f64::from_bits(0x7ff0_0000_0000_0001));
    let q32 = |v: f32| v.is_nan() && (v.to_bits() & 0x0040_0000) != 0;
    let q64 = |v: f64| v.is_nan() && (v.to_bits() & 0x0008_0000_0000_0000) != 0;
    if !q32(pz32 / pz32)
        || !q32(inf32 - inf32)
        || !q32(inf32 * pz32)
        || !q32(inf32 / inf32)
        || !q32(snan32 + black_box(1.0f32))
        || !q32(snan32 * black_box(2.0f32))
        || !q32(snan32 / black_box(2.0f32))
        || !q64(pz64 / pz64)
        || !q64(inf64 - inf64)
        || !q64(inf64 * pz64)
        || !q64(inf64 / inf64)
        || !q64(snan64 + black_box(1.0f64))
        || !q64(snan64 * black_box(2.0f64))
        || !q64(snan64 / black_box(2.0f64))
    {
        println!("H5 qNaN / sNaN quieting fail");
        return false;
    }
    true
}

// --- H6: ptr::copy multi-byte stride overlap, ZST args, dangling ZST slices, cross-crate global_asm! ---
#[derive(Clone, Copy, PartialEq, Eq)]
struct Triple16(u16, u16, u16);

struct Empty;

#[inline(never)]
fn mixed_zst_args(a: u16, _z1: (), b: u32, _z2: [u8; 0], c: u16, _z3: Empty) -> u32 {
    u32::from(a) + b + u32::from(c)
}

const EMPTY_U32: &[u32] = &[];
const EMPTY_ZST: &[()] = &[];
static EMPTY_STR: &str = "";

#[inline(never)]
fn test_h6_copy_zst_empty_and_cross_crate_gasm() -> bool {
    let mut u32s = [10u32, 20, 30, 40, 50, 60];
    unsafe {
        core::ptr::copy(u32s.as_ptr(), u32s.as_mut_ptr().add(2), 4);
    }
    if u32s != [10, 20, 10, 20, 30, 40] {
        println!("H6 u32 forward overlap fail");
        return false;
    }
    unsafe {
        core::ptr::copy(u32s.as_ptr().add(2), u32s.as_mut_ptr().add(1), 4);
    }
    if u32s != [10, 10, 20, 30, 40, 40] {
        println!("H6 u32 backward overlap fail");
        return false;
    }

    let mut ts = [
        Triple16(1, 2, 3),
        Triple16(4, 5, 6),
        Triple16(7, 8, 9),
        Triple16(10, 11, 12),
    ];
    unsafe {
        core::ptr::copy(ts.as_ptr(), ts.as_mut_ptr().add(1), 3);
    }
    if ts
        != [
            Triple16(1, 2, 3),
            Triple16(1, 2, 3),
            Triple16(4, 5, 6),
            Triple16(7, 8, 9),
        ]
    {
        println!("H6 6B struct forward overlap fail");
        return false;
    }

    let z_res = mixed_zst_args(
        black_box(100),
        (),
        black_box(100_000),
        [],
        black_box(23),
        Empty,
    );
    let empty_ok = black_box(EMPTY_U32).is_empty()
        && black_box(EMPTY_ZST).is_empty()
        && black_box(EMPTY_STR).is_empty()
        && !black_box(EMPTY_U32).as_ptr().is_null()
        && !black_box(EMPTY_ZST).as_ptr().is_null();

    // Cross-crate global_asm! embedded inside upstream `gasm_lib` .rlib
    let gasm_val = unsafe { gasm_lib::gasm_lib_bump_and_add(black_box(12)) };
    let gasm_cnt = unsafe { core::ptr::read(&raw const gasm_lib::GASM_LIB_COUNTER) };
    let gasm_ok = gasm_val == 42 && gasm_cnt == 42;
    if !gasm_ok {
        println!(
            "H6 cross-crate global_asm fail: val={} cnt={}",
            gasm_val, gasm_cnt
        );
        return false;
    }

    z_res == 100_123 && empty_ok
}

fn main() -> u8 {
    let checks: [(&str, bool); 5] = [
        ("h1_signed_min_div_neg1", test_h1_signed_min_div_neg1()),
        ("h2_dynamic_shift_masking", test_h2_dynamic_shift_masking()),
        ("h4_peephole_aliasing", test_h4_peephole_aliasing()),
        ("h5_ieee754_corners", test_h5_ieee754_corners()),
        (
            "h6_copy_zst_empty_gasm",
            test_h6_copy_zst_empty_and_cross_crate_gasm(),
        ),
    ];
    let mut fails = 0u8;
    for (name, ok) in checks {
        if ok {
            println!("[PASS] {}", name);
        } else {
            println!("[FAIL] {}", name);
            fails += 1;
        }
    }
    if fails == 0 {
        println!("BACKEND BREAKERS ALL PASS");
    }
    fails
}
