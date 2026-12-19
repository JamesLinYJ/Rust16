//! MIR backend + linker verification fixture:
//! - RODATA / DATA / BSS statics & relocatable &[&str] const tables
//! - fn pointers, Option<fn()> niche, indirect calls (>4B return too)
//! - capturing & non-capturing closures
//! - &dyn Trait vtables (multiple methods & concrete types)
//! - deterministic Drop execution order
//! - core bit/memory intrinsics (cttz, ctlz, ctpop, bswap, rotate, copy, write_bytes)
#![no_std]
#![no_main]

use core::mem::size_of;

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

// --- Statics in RODATA, DATA, and BSS ---
static WORDS: [&str; 3] = ["alpha", "beta", "gamma"];
static mut INIT_DATA: [u16; 3] = [0x1111, 0x2222, 0x3333];
static mut ZERO_BSS: [u8; 32] = [0u8; 32];
static mut DROP_LOG: [u8; 8] = [0u8; 8];
static mut DROP_LEN: usize = 0;

// --- Function pointers & static fn table ---
#[derive(Clone, Copy, PartialEq, Eq)]
struct Pair32 {
    lo: u32,
    hi: u32,
}

fn fn_add(a: u16, b: u16) -> u16 {
    a.wrapping_add(b)
}
fn fn_sub(a: u16, b: u16) -> u16 {
    a.wrapping_sub(b)
}
fn fn_big(a: u32, b: u32) -> Pair32 {
    Pair32 {
        lo: a + b,
        hi: a ^ b,
    }
}

static FN_TABLE: [fn(u16, u16) -> u16; 2] = [fn_add, fn_sub];

#[inline(never)]
fn invoke_opt_fn(f: Option<fn(u16, u16) -> u16>, a: u16, b: u16) -> u16 {
    match f {
        Some(g) => g(a, b),
        None => 0xffff,
    }
}

#[inline(never)]
fn invoke_big_fn(f: fn(u32, u32) -> Pair32, a: u32, b: u32) -> Pair32 {
    f(a, b)
}

// --- Closures ---
#[inline(never)]
fn run_fn_once<F: FnOnce(u16) -> u16>(f: F, x: u16) -> u16 {
    f(x)
}

#[inline(never)]
fn run_fn_mut<F: FnMut(u16) -> u16>(mut f: F, a: u16, b: u16) -> u16 {
    f(a) + f(b)
}

// --- &dyn Trait vtables ---
trait Accum {
    fn id(&self) -> u8;
    fn compute(&self, x: u32) -> u32;
    fn add_to(&mut self, delta: u32);
}

struct Linear {
    scale: u32,
    bias: u32,
}

struct XorAcc {
    mask: u32,
}

impl Accum for Linear {
    fn id(&self) -> u8 {
        1
    }
    fn compute(&self, x: u32) -> u32 {
        x * self.scale + self.bias
    }
    fn add_to(&mut self, delta: u32) {
        self.bias += delta;
    }
}

impl Accum for XorAcc {
    fn id(&self) -> u8 {
        2
    }
    fn compute(&self, x: u32) -> u32 {
        x ^ self.mask
    }
    fn add_to(&mut self, delta: u32) {
        self.mask ^= delta;
    }
}

#[inline(never)]
fn use_dyn(a: &mut dyn Accum, x: u32) -> (u8, u32) {
    a.add_to(5);
    (a.id(), a.compute(x))
}

// --- Drop ordering ---
struct Guard(u8);

impl Drop for Guard {
    #[inline(never)]
    fn drop(&mut self) {
        unsafe {
            let idx = *(&raw const DROP_LEN);
            if idx < 8 {
                (*(&raw mut DROP_LOG))[idx] = self.0;
                *(&raw mut DROP_LEN) = idx + 1;
            }
        }
    }
}

#[inline(never)]
fn exercise_drops(early: bool) {
    let _a = Guard(1);
    {
        let _b = Guard(2);
        let _c = Guard(3);
        if early {
            return; // Must drop _c, _b, _a in reverse order (3, 2, 1)!
        }
    }
    let _d = Guard(4);
}

// --- Core intrinsics ---
#[inline(never)]
fn test_intrinsics() -> bool {
    let x16 = core::hint::black_box(0x0080u16);
    let x32 = core::hint::black_box(0x1234_5678u32);
    let x64 = core::hint::black_box(0x0102_0304_0506_0708u64);

    let bit_ok = x16.trailing_zeros() == 7
        && x16.leading_zeros() == 8
        && core::hint::black_box(0u16).trailing_zeros() == 16
        && core::hint::black_box(0u16).leading_zeros() == 16
        && core::hint::black_box(0x55aau16).count_ones() == 8
        && core::hint::black_box(0x1234u16).swap_bytes() == 0x3412
        && x32.swap_bytes() == 0x7856_3412
        && x64.swap_bytes() == 0x0807_0605_0403_0201
        && core::hint::black_box(0x1234u16).rotate_left(4) == 0x2341
        && core::hint::black_box(0x1234u16).rotate_right(4) == 0x4123
        && x32.rotate_left(8) == 0x3456_7812
        && x32.rotate_right(8) == 0x7812_3456
        && x32.trailing_zeros() == 3
        && x32.leading_zeros() == 3
        && x32.count_ones() == 13;

    let mut mem = [0xaa_u8; 10];
    unsafe {
        core::ptr::write_bytes(mem.as_mut_ptr().add(2), 0x55, 4);
    }
    let wb_ok = mem == [0xaa, 0xaa, 0x55, 0x55, 0x55, 0x55, 0xaa, 0xaa, 0xaa, 0xaa];
    bit_ok && wb_ok
}

#[unsafe(no_mangle)]
pub fn main16() -> u16 {
    // 1. RODATA relocatable &[&str], DATA initialized values, BSS zeroing
    if WORDS[0].as_bytes() != b"alpha"
        || WORDS[1].as_bytes() != b"beta"
        || WORDS[2].as_bytes() != b"gamma"
    {
        return fail(1);
    }
    unsafe {
        if *(&raw const INIT_DATA) != [0x1111, 0x2222, 0x3333] {
            return fail(2);
        }
        (*(&raw mut INIT_DATA))[1] = 0x9999;
        if (*(&raw const INIT_DATA))[1] != 0x9999 {
            return fail(2);
        }
        let bss = &*(&raw const ZERO_BSS);
        let mut i = 0;
        while i < bss.len() {
            if bss[i] != 0 {
                return fail(3);
            }
            i += 1;
        }
    }

    // 2. Function pointers, Option<fn()> niche, >4B indirect return
    if size_of::<fn()>() != 2 || size_of::<Option<fn()>>() != 2 {
        return fail(4);
    }
    if FN_TABLE[0](10, 7) != 17 || FN_TABLE[1](10, 7) != 3 {
        return fail(5);
    }
    if invoke_opt_fn(Some(fn_add), 20, 22) != 42 || invoke_opt_fn(None, 20, 22) != 0xffff {
        return fail(6);
    }
    let big = invoke_big_fn(fn_big, 0x1000_0005, 0x0000_0003);
    if big
        != (Pair32 {
            lo: 0x1000_0008,
            hi: 0x1000_0006,
        })
    {
        return fail(7);
    }

    // 3. Closures (non-capturing coerced to fn, capturing FnMut & FnOnce)
    let coerced: fn(u16, u16) -> u16 = |x, y| x.wrapping_mul(y);
    if coerced(6, 7) != 42 {
        return fail(8);
    }
    let mut acc = 10u16;
    let m = run_fn_mut(
        |v| {
            acc += v;
            acc
        },
        3,
        4,
    );
    // first call: acc=13; second call: acc=17; sum=30
    if m != 30 || acc != 17 {
        return fail(9);
    }
    let base = 100u16;
    if run_fn_once(move |x| base + x, 23) != 123 {
        return fail(10);
    }

    // 4. &mut dyn Trait vtable dispatch
    let mut lin = Linear { scale: 3, bias: 10 };
    let mut xr = XorAcc { mask: 0x00ff };
    let (id1, v1) = use_dyn(&mut lin, 100); // bias=15 -> 315
    let (id2, v2) = use_dyn(&mut xr, 0x0f0f); // mask=0xfa -> 0x0ff5
    if id1 != 1 || v1 != 315 || id2 != 2 || v2 != (0x0f0f ^ (0x00ff ^ 5)) {
        return fail(11);
    }

    // 5. Drop ordering (normal + early return)
    exercise_drops(false); // logs: 3, 2, 4, 1
    exercise_drops(true); // logs: 3, 2, 1
    unsafe {
        let log = core::ptr::read(&raw const DROP_LOG);
        if *(&raw const DROP_LEN) != 7 || log[..7] != [3, 2, 4, 1, 3, 2, 1] {
            return fail(12);
        }
    }

    // 6. Core intrinsics
    if !test_intrinsics() {
        return fail(13);
    }

    write_str(b"STATICS DYN DROP PASS\r\n");
    0
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    write_str(b"STATICS PANIC\r\n");
    loop {}
}
