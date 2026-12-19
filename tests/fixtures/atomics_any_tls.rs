//! Full-Rust verification fixture:
//! - `core::sync::atomic::*` (AtomicBool, AtomicU8, AtomicI16, AtomicU16, AtomicUsize, AtomicPtr, AtomicU32)
//! - `core::any::Any` & `TypeId::of::<T>()` downcasting
//! - `#[repr(i64)]`, `#[repr(u128)]`, `#[repr(packed)]`
//! - Custom DST structs (`size_of_val`, `align_of_val`, unsizing)
//! - Trait upcasting (`&dyn Sub -> &dyn Base`)
//! - `#[thread_local]` statics
//! - Const generics, GATs, UTF-8 `str` chars, `Iterator` combinators, recursive `macro_rules!`
#![no_std]
#![no_main]
#![feature(thread_local)]

use core::any::{Any, TypeId};
use core::hint::black_box;
use core::mem::{align_of_val, size_of, size_of_val};
use core::sync::atomic::{
    AtomicBool, AtomicI16, AtomicPtr, AtomicU8, AtomicU16, AtomicU32, AtomicUsize, Ordering,
    compiler_fence, fence,
};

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
    write_bytes(b"ATOMICS FAIL ");
    unsafe {
        if code >= 10 {
            putch(48 + (code / 10) % 10);
        }
        putch(48 + code % 10);
    }
    write_bytes(b"\r\n");
    code
}

// --- 1. Atomics ---
static A_BOOL: AtomicBool = AtomicBool::new(false);
static A_U8: AtomicU8 = AtomicU8::new(10);
static A_I16: AtomicI16 = AtomicI16::new(-5);
static A_U16: AtomicU16 = AtomicU16::new(0x00f0);
static A_USIZE: AtomicUsize = AtomicUsize::new(100);
static A_U32: AtomicU32 = AtomicU32::new(1_000_000);

#[inline(never)]
fn test_atomics() -> bool {
    let b_ok = !A_BOOL.swap(true, Ordering::SeqCst)
        && A_BOOL.compare_exchange(true, false, Ordering::AcqRel, Ordering::Acquire) == Ok(true)
        && A_BOOL.compare_exchange(true, false, Ordering::SeqCst, Ordering::Relaxed) == Err(false);

    let u8_ok = A_U8.fetch_add(5, Ordering::SeqCst) == 10
        && A_U8.fetch_sub(3, Ordering::SeqCst) == 15
        && A_U8.fetch_max(20, Ordering::SeqCst) == 12
        && A_U8.fetch_min(7, Ordering::SeqCst) == 20
        && A_U8.load(Ordering::Acquire) == 7;

    let i16_ok = A_I16.fetch_add(2, Ordering::SeqCst) == -5
        && A_I16.fetch_min(-10, Ordering::SeqCst) == -3
        && A_I16.fetch_max(-2, Ordering::SeqCst) == -10
        && A_I16.load(Ordering::Relaxed) == -2;

    let u16_ok = A_U16.fetch_or(0x000a, Ordering::SeqCst) == 0x00f0
        && A_U16.fetch_and(0x00ff, Ordering::SeqCst) == 0x00fa
        && A_U16.fetch_xor(0x0055, Ordering::SeqCst) == 0x00fa
        && A_U16.fetch_nand(0x000f, Ordering::SeqCst) == 0x00af
        && A_U16.load(Ordering::SeqCst) == !(0x00af & 0x000f);

    let mut target = 42u16;
    let ptr_a = AtomicPtr::new(core::ptr::null_mut::<u16>());
    let ptr_ok = ptr_a.compare_exchange(
        core::ptr::null_mut(),
        &mut target,
        Ordering::SeqCst,
        Ordering::Relaxed,
    ) == Ok(core::ptr::null_mut())
        && unsafe { *ptr_a.load(Ordering::Acquire) } == 42;

    let u32_ok = A_U32.fetch_add(500_000, Ordering::SeqCst) == 1_000_000
        && A_U32.compare_exchange(1_500_000, 2_000_000, Ordering::SeqCst, Ordering::Relaxed)
            == Ok(1_500_000)
        && A_U32.load(Ordering::SeqCst) == 2_000_000;

    fence(Ordering::SeqCst);
    compiler_fence(Ordering::SeqCst);
    let usz_ok =
        A_USIZE.fetch_add(23, Ordering::Relaxed) == 100 && A_USIZE.load(Ordering::Relaxed) == 123;

    b_ok && u8_ok && i16_ok && u16_ok && ptr_ok && u32_ok && usz_ok
}

// --- 2. Any / TypeId ---
struct Alpha(u16);
struct Beta(u32);

#[inline(never)]
fn inspect_any(a: &dyn Any) -> u32 {
    if let Some(x) = a.downcast_ref::<Alpha>() {
        u32::from(x.0) + 10
    } else if let Some(y) = a.downcast_ref::<Beta>() {
        y.0 + 20
    } else {
        0
    }
}

#[inline(never)]
fn test_any_typeid() -> bool {
    let a = Alpha(32);
    let b = Beta(100_000);
    TypeId::of::<Alpha>() != TypeId::of::<Beta>()
        && TypeId::of::<Alpha>() == TypeId::of::<Alpha>()
        && inspect_any(&a) == 42
        && inspect_any(&b) == 100_020
        && inspect_any(&7u8) == 0
}

// --- 3. #[repr(i64)], #[repr(u128)], #[repr(packed)] ---
#[repr(i64)]
#[derive(Clone, Copy, PartialEq, Eq)]
enum Wide64 {
    Neg = -1_000_000_000_000,
    Zero = 0,
    Pos = 9_000_000_000_000,
}

#[repr(u128)]
#[derive(Clone, Copy, PartialEq, Eq)]
enum Wide128 {
    Small = 7,
    Huge = 0x0001_0000_0000_0000_0000_0000_0000_0042,
}

#[repr(packed)]
struct PackedHeader {
    magic: u8,
    len: u16,
    crc: u32,
    ts: u64,
}

#[inline(never)]
fn test_reprs() -> bool {
    let w64 = match black_box(Wide64::Neg) {
        Wide64::Neg => 1u16,
        Wide64::Zero => 2,
        Wide64::Pos => 3,
    };
    let w128 = match black_box(Wide128::Huge) {
        Wide128::Small => 1u16,
        Wide128::Huge => 2,
    };
    let mut p = PackedHeader {
        magic: 0xAB,
        len: 0x1234,
        crc: 0xdead_beef,
        ts: 0x0102_0304_0506_0708,
    };
    p.len = black_box(0x5678);
    let l = { p.len };
    let c = { p.crc };
    let t = { p.ts };
    w64 == 1
        && w128 == 2
        && size_of::<PackedHeader>() == 1 + 2 + 4 + 8
        && p.magic == 0xAB
        && l == 0x5678
        && c == 0xdead_beef
        && t == 0x0102_0304_0506_0708
}

// --- 4. Custom DST struct ---
#[repr(C)]
struct Packet<T: ?Sized> {
    hdr: u16,
    tag: u8,
    data: T,
}

#[inline(never)]
fn inspect_packet(p: &Packet<[u8]>) -> (usize, usize, u16) {
    let sum: u16 = p.data.iter().map(|&b| u16::from(b)).sum();
    (
        size_of_val(p),
        align_of_val(p),
        p.hdr + u16::from(p.tag) + sum,
    )
}

#[inline(never)]
fn test_custom_dst() -> bool {
    let pkt = Packet {
        hdr: 100,
        tag: 5,
        data: [1u8, 2, 3, 4, 5, 6],
    };
    let dst: &Packet<[u8]> = &pkt;
    // size_of_val: hdr(2) + tag(1) + data(6) = 9, rounded up to align 2 => 10
    let (sz, al, total) = inspect_packet(dst);
    sz == 10 && al == 2 && total == (100 + 5 + 21)
}

// --- 5. Trait upcasting (&dyn Sub -> &dyn Base) ---
trait Base {
    fn base_val(&self) -> u16;
}

trait Sub: Base {
    fn sub_val(&self) -> u16;
}

struct Widget {
    b: u16,
    s: u16,
}

impl Base for Widget {
    fn base_val(&self) -> u16 {
        self.b
    }
}

impl Sub for Widget {
    fn sub_val(&self) -> u16 {
        self.s
    }
}

#[inline(never)]
fn call_upcast(sub: &dyn Sub) -> (u16, u16) {
    let base: &dyn Base = sub;
    (sub.sub_val(), base.base_val())
}

#[inline(never)]
fn test_trait_upcast() -> bool {
    let w = Widget { b: 111, s: 222 };
    let (sv, bv) = call_upcast(&w);
    sv == 222 && bv == 111
}

// --- 6. #[thread_local] ---
#[thread_local]
static mut TLS_COUNTER: u32 = 1000;

#[inline(never)]
fn test_tls() -> bool {
    unsafe {
        let p = &raw mut TLS_COUNTER;
        let before = *p;
        *p = before + 234;
        before == 1000 && *p == 1234
    }
}

// --- 7. Const generics, GATs, UTF-8 str, Iterator combinators, macro_rules! ---
struct Ring<const N: usize> {
    buf: [u16; N],
}

impl<const N: usize> Ring<N> {
    fn sum(&self) -> u16 {
        self.buf.iter().copied().fold(0u16, u16::wrapping_add)
    }
}

trait LendingView {
    type Item<'a>
    where
        Self: 'a;
    fn first<'a>(&'a self) -> Self::Item<'a>;
}

impl<const N: usize> LendingView for Ring<N> {
    type Item<'a> = &'a u16;
    fn first<'a>(&'a self) -> &'a u16 {
        &self.buf[0]
    }
}

macro_rules! sum_exprs {
    ($x:expr) => { $x };
    ($x:expr, $($rest:expr),+ $(,)?) => { $x + sum_exprs!($($rest),+) };
}

#[inline(never)]
fn test_generics_utf8_iter_macros() -> bool {
    let r = Ring {
        buf: [10, 20, 30, 40],
    };
    let gat_ok = *r.first() == 10 && r.sum() == 100;

    let s = black_box("A€中🦀");
    let mut chars = ['\0'; 4];
    let mut count = 0usize;
    for ch in s.chars() {
        chars[count] = ch;
        count += 1;
    }
    let utf8_ok = count == 4 && s.len() == 1 + 3 + 3 + 4 && chars == ['A', '€', '中', '🦀'];

    let xs = [1u16, 2, 3, 4, 5, 6];
    let ys = [10u16, 20, 30, 40, 50, 60];
    let iter_sum: u16 = xs
        .iter()
        .zip(ys.iter().rev())
        .filter(|(a, _)| **a % 2 == 1)
        .map(|(a, b)| a * b)
        .sum();
    // (1*60) + (3*40) + (5*20) = 60 + 120 + 100 = 280
    let macro_ok = sum_exprs!(1u16, 2, 3, 4, 5, 6) == 21;

    gat_ok && utf8_ok && iter_sum == 280 && macro_ok
}

#[unsafe(no_mangle)]
pub fn main16() -> u16 {
    if !test_atomics() {
        return fail(1);
    }
    if !test_any_typeid() {
        return fail(2);
    }
    if !test_reprs() {
        return fail(3);
    }
    if !test_custom_dst() {
        return fail(4);
    }
    if !test_trait_upcast() {
        return fail(5);
    }
    if !test_tls() {
        return fail(6);
    }
    if !test_generics_utf8_iter_macros() {
        return fail(7);
    }
    write_bytes(b"ATOMICS ANY TLS PASS\r\n");
    0
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    write_bytes(b"ATOMICS PANIC\r\n");
    loop {}
}
