//! Comprehensive 16-bit Rust codegen & runtime verification showcase:
//! signed negation, 8/16/32/64-bit math/div/rem/shifts, checked/saturating ops,
//! chained projections, >4B by-value args/returns, fn pointers + Option<fn()>,
//! closures, &dyn Trait dispatch, static/static mut, Drop order, and dos16::mem.
#![no_std]
#![no_main]

use core::cmp::Ordering;
use dos16::{mem, println};

dos16::entry!(main);

// --- 1. Signed negation & 8/16/32/64-bit arithmetic ---

#[inline(never)]
fn neg_i8(x: i8) -> i8 {
    -x
}

#[inline(never)]
fn neg_i16(x: i16) -> i16 {
    -x
}

#[inline(never)]
fn neg_i32(x: i32) -> i32 {
    -x
}

#[inline(never)]
fn neg_i64(x: i64) -> i64 {
    -x
}

#[inline(never)]
fn u32_ops(a: u32, b: u32) -> (u32, u32, u32, u32) {
    (a / b, a % b, a.wrapping_mul(b), (a >> 5) ^ (b << 3))
}

#[inline(never)]
fn i32_ops(a: i32, b: i32) -> (i32, i32) {
    (a / b, a % b)
}

#[inline(never)]
fn u64_add_sub_mul(a: u64, b: u64) -> (u64, u64, u64) {
    (a.wrapping_add(b), a.wrapping_sub(b), a.wrapping_mul(b))
}

#[inline(never)]
fn u64_div_rem(a: u64, b: u64) -> (u64, u64) {
    (a / b, a % b)
}

#[inline(never)]
fn i64_div_rem(a: i64, b: i64) -> (i64, i64) {
    (a / b, a % b)
}

#[inline(never)]
fn shifts_64(u: u64, s: i64, k: u32) -> (u64, u64, i64) {
    (u << k, u >> k, s >> k)
}

fn test_arithmetic() -> bool {
    let neg_ok = neg_i8(42) == -42
        && neg_i8(-17) == 17
        && neg_i16(12345) == -12345
        && neg_i32(1_000_000) == -1_000_000
        && neg_i64(9_876_543_210) == -9_876_543_210;

    let (q32, r32, m32, x32) = u32_ops(1_000_000, 97);
    let u32_ok = q32 == 10_309
        && r32 == 27
        && m32 == 97_000_000
        && x32 == ((1_000_000u32 >> 5) ^ (97u32 << 3));

    let (iq32, ir32) = i32_ops(-100_000, 7);
    let (iq32b, ir32b) = i32_ops(100_000, -7);
    let (iq32c, ir32c) = i32_ops(-100_000, -7);
    let i32_ok = iq32 == -14_285
        && ir32 == -5
        && iq32b == -14_285
        && ir32b == 5
        && iq32c == 14_285
        && ir32c == -5;

    const A64: u64 = 0x0001_0002_0003_0004;
    const B64: u64 = 0x0000_0000_0001_0005;
    const EXP_MUL64: u64 = A64.wrapping_mul(B64);
    const EXP_SHL64: u64 = 0x0123_4567_89AB_CDEFu64 << 20;
    const EXP_LSHR64: u64 = 0x0123_4567_89AB_CDEFu64 >> 20;
    const EXP_ASHR64: i64 = -0x0100_0000_0000i64 >> 20;

    let (add64, sub64, mul64) = u64_add_sub_mul(A64, B64);
    let u64_basic =
        add64 == 0x0001_0002_0004_0009 && sub64 == 0x0001_0002_0001_ffff && mul64 == EXP_MUL64;

    let (q64, r64) = u64_div_rem(1_000_000_000_000u64, 97);
    let (q64b, r64b) = u64_div_rem(u64::MAX, 65_537);
    let u64_div = q64 == 10_309_278_350 && r64 == 50 && q64b == 281_470_681_808_895 && r64b == 0;

    let (iq64, ir64) = i64_div_rem(-123_456_789_012i64, 1_000);
    let (iq64b, ir64b) = i64_div_rem(-123_456_789_012i64, -1_000);
    let i64_div = iq64 == -123_456_789 && ir64 == -12 && iq64b == 123_456_789 && ir64b == -12;

    let (shl, lshr, ashr) = shifts_64(0x0123_4567_89AB_CDEF, -0x0100_0000_0000i64, 20);
    let shift_ok = shl == EXP_SHL64 && lshr == EXP_LSHR64 && ashr == EXP_ASHR64;

    neg_ok && u32_ok && i32_ok && u64_basic && u64_div && i64_div && shift_ok
}

// --- 2. Checked / saturating / overflowing & Ord::cmp ---

#[inline(never)]
fn checked_suite(a: u16, b: u16, x: i32, y: i32) -> bool {
    a.checked_add(b) == Some(a + b)
        && u16::MAX.checked_add(1).is_none()
        && 5u16.checked_sub(10).is_none()
        && 300u16.checked_mul(300).is_none()
        && 200u16.checked_mul(200) == Some(40_000)
        && u16::MAX.saturating_add(50) == u16::MAX
        && 10u16.saturating_sub(25) == 0
        && 65_530u16.overflowing_add(10) == (4, true)
        && x.cmp(&y) == Ordering::Less
        && y.cmp(&x) == Ordering::Greater
        && x.cmp(&x) == Ordering::Equal
}

// --- 3. Chained projections, nested indexing, subslices, copy_from_slice, &Option ---

#[derive(Clone, Copy)]
struct Entry {
    tag: u8,
    value: u32,
}

#[inline(never)]
fn read_nested(
    entries: &[Entry],
    grid: &[[u16; 3]; 3],
    opt: &Option<u32>,
    i: usize,
    r: usize,
    c: usize,
) -> u32 {
    let mut total = (entries[i].tag as u32) + entries[i].value + (grid[r][c] as u32);
    if let Some(extra) = opt {
        total += *extra;
    }
    total
}

fn test_projections() -> bool {
    let entries = [
        Entry { tag: 1, value: 100 },
        Entry { tag: 2, value: 200 },
        Entry { tag: 3, value: 300 },
    ];
    let grid = [[10, 20, 30], [40, 50, 60], [70, 80, 90]];
    let opt = Some(500u32);
    let sum = read_nested(&entries, &grid, &opt, 1, 2, 1);

    let mut dst = [0u8; 6];
    let src = [11u8, 22, 33, 44, 55, 66];
    dst.copy_from_slice(&src);
    let slice_pat_ok = match &dst[..] {
        [first, mid @ .., last] => *first == 11 && *last == 66 && mid.len() == 4 && mid[2] == 44,
        _ => false,
    };

    sum == (2 + 200 + 80 + 500) && slice_pat_ok
}

// --- 4. Large (>4B) by-value args & returns ---

#[derive(Clone, Copy, PartialEq, Eq)]
struct Vec3 {
    x: i32,
    y: i32,
    z: i32,
}

#[inline(never)]
fn vec3_add(a: Vec3, b: Vec3) -> Vec3 {
    Vec3 {
        x: a.x + b.x,
        y: a.y + b.y,
        z: a.z + b.z,
    }
}

fn test_large_abi() -> bool {
    let v = vec3_add(
        Vec3 {
            x: 100_000,
            y: -50_000,
            z: 7,
        },
        Vec3 {
            x: -30_000,
            y: 80_000,
            z: -12,
        },
    );
    v == Vec3 {
        x: 70_000,
        y: 30_000,
        z: -5,
    }
}

// --- 5. Function pointers, Option<fn()>, closures, &dyn Trait ---

fn op_add(a: i32, b: i32) -> i32 {
    a + b
}

fn op_mul(a: i32, b: i32) -> i32 {
    a * b
}

#[inline(never)]
fn call_fn_ptr(f: fn(i32, i32) -> i32, a: i32, b: i32) -> i32 {
    f(a, b)
}

#[inline(never)]
fn call_opt_fn(f: Option<fn(i32, i32) -> i32>, a: i32, b: i32) -> i32 {
    match f {
        Some(func) => func(a, b),
        None => -1,
    }
}

trait Metric {
    fn tag(&self) -> &'static str;
    fn score(&self, weight: i32) -> i32;
}

struct Rect {
    w: i32,
    h: i32,
}

struct Scale {
    base: i32,
}

impl Metric for Rect {
    fn tag(&self) -> &'static str {
        "rect"
    }
    fn score(&self, weight: i32) -> i32 {
        self.w * self.h * weight
    }
}

impl Metric for Scale {
    fn tag(&self) -> &'static str {
        "scale"
    }
    fn score(&self, weight: i32) -> i32 {
        self.base + weight * 10
    }
}

#[inline(never)]
fn eval_dyn(m: &dyn Metric, weight: i32) -> (usize, i32) {
    (m.tag().len(), m.score(weight))
}

fn test_dispatch() -> bool {
    let fp1 = call_fn_ptr(op_add, 40, 2);
    let fp2 = call_fn_ptr(op_mul, 6, 7);
    let opt_some = call_opt_fn(Some(op_add), 10, 5);
    let opt_none = call_opt_fn(None, 10, 5);

    let r = Rect { w: 4, h: 5 };
    let s = Scale { base: 7 };
    let d1 = eval_dyn(&r, 3);
    let d2 = eval_dyn(&s, 3);

    let mut acc = 100i32;
    let mut bump = |delta: i32| {
        acc += delta;
        acc
    };
    let c1 = bump(23);
    let c2 = bump(-13);

    fp1 == 42
        && fp2 == 42
        && opt_some == 15
        && opt_none == -1
        && d1 == (4, 60)
        && d2 == (5, 37)
        && c1 == 123
        && c2 == 110
}

// --- 6. Statics, relocatable const tables & Drop order ---

static WORDS: [&str; 3] = ["alpha", "beta", "gamma"];
static mut DROP_LOG: [u8; 4] = [0; 4];
static mut DROP_LEN: usize = 0;

struct Guard(u8);

impl Drop for Guard {
    fn drop(&mut self) {
        unsafe {
            let len_ptr = &raw mut DROP_LEN;
            let idx = *len_ptr;
            if idx < 4 {
                let log_ptr = &raw mut DROP_LOG;
                (*log_ptr)[idx] = self.0;
                *len_ptr = idx + 1;
            }
        }
    }
}

fn test_statics_and_drop() -> bool {
    unsafe {
        core::ptr::write(&raw mut DROP_LEN, 0);
        core::ptr::write(&raw mut DROP_LOG, [0; 4]);
    }
    {
        let _g1 = Guard(1);
        let _g2 = Guard(2);
        let _g3 = Guard(3);
    }
    let len = unsafe { core::ptr::read(&raw const DROP_LEN) };
    let log = unsafe { core::ptr::read(&raw const DROP_LOG) };
    let table_ok = WORDS[0] == "alpha" && WORDS[1] == "beta" && WORDS[2] == "gamma";
    table_ok && len == 3 && log[0] == 3 && log[1] == 2 && log[2] == 1
}

// --- 7. dos16::mem (FarPtr, DosBlock & NearArena) ---

fn test_mem() -> bool {
    let mut backing = [0u8; 32];
    let mut arena = mem::NearArena::from_slice(&mut backing);
    let Some(slot) = arena.alloc_val(0xCAFEu16) else {
        return false;
    };
    let arena_ok = *slot == 0xCAFE && arena.used() >= 2;

    let mut dgroup_arena = unsafe { mem::NearArena::from_dgroup_free(2048) };
    let dgroup_ok = if let Some(v) = dgroup_arena.alloc_val(0x1357_2468u32) {
        *v == 0x1357_2468
    } else {
        false
    };

    let mut scratch = [0u8; 4];
    let fp = mem::FarPtr::from_near_mut(scratch.as_mut_ptr());
    let far_ok = unsafe {
        fp.poke8(0x5A);
        fp.add(2).poke16(0xBEEF);
        fp.peek8() == 0x5A && fp.add(2).peek16() == 0xBEEF
    };

    let block_ok = match mem::DosBlock::alloc(4) {
        Ok(mut blk) => {
            let msg = b"DOS16MEM";
            let mut out = [0u8; 8];
            blk.write(0, msg) && blk.read(0, &mut out) && &out == msg
        }
        Err(_) => false,
    };
    arena_ok && dgroup_ok && far_ok && block_ok
}

fn run_check(id: u8, name: &str, pass: bool, first_fail: &mut u8) {
    if pass {
        println!("[PASS] {}", name);
    } else {
        println!("[FAIL] {}", name);
        if *first_fail == 0 {
            *first_fail = id;
        }
    }
}

fn main() -> u8 {
    let mut fail = 0u8;
    run_check(1, "arithmetic_8_16_32_64", test_arithmetic(), &mut fail);
    run_check(
        2,
        "checked_saturating_cmp",
        checked_suite(100, 250, -50, 75),
        &mut fail,
    );
    run_check(3, "projections_slices_opts", test_projections(), &mut fail);
    run_check(4, "large_by_value_abi", test_large_abi(), &mut fail);
    run_check(5, "fn_ptr_closures_dyn", test_dispatch(), &mut fail);
    run_check(
        6,
        "statics_and_drop_order",
        test_statics_and_drop(),
        &mut fail,
    );
    run_check(7, "dos16_mem_allocators", test_mem(), &mut fail);

    if fail == 0 {
        println!("MATH64 ALL PASS");
    } else {
        println!("MATH64 FAILED AT {}", fail);
    }
    fail
}
