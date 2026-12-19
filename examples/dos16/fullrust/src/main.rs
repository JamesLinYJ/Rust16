//! Flagship Full-Rust-on-16-bit-DOS showcase exercising:
//! - `alloc`: `Vec`, `String`, `Box<dyn Trait>`, `BTreeMap`, `Rc`, `Arc`, `format!`
//! - IEEE-754 `f32`/`f64` arithmetic, NaN/Inf/-0.0, casts, and `core::fmt` float formatting
//! - Full 128-bit `u128`/`i128` arithmetic, shifts, and decimal formatting
//! - `async fn` / `.await`, `dos16::task::block_on`, `Pin<&mut dyn Future>`, `Drop` across `.await`
//! - `core::sync::atomic::*` (`AtomicBool`, `AtomicU16`, `AtomicU32`, `Arc<AtomicU16>`)
//! - `core::any::{Any, TypeId}` downcasting
//! - 16-bit real-mode `core::arch::asm!` (`in`/`out`/`inout` + DOS `INT 21h/30h`)
//! - `#[repr(packed)]`, custom DST struct, trait upcasting, `#[thread_local]`
//! - Const generics, GATs, multi-byte UTF-8 `str`, and `Iterator` combinators
#![no_std]
#![no_main]
#![feature(thread_local)]

extern crate alloc;

use alloc::boxed::Box;
use alloc::collections::BTreeMap;
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::any::{Any, TypeId};
use core::arch::asm;
use core::future::Future;
use core::pin::{Pin, pin};
use core::sync::atomic::{AtomicBool, AtomicU16, AtomicU32, Ordering};
use dos16::{env, println, task};

dos16::entry!(main);

// --- 1. Allocator & Collections (Vec, String, Box<dyn>, BTreeMap, Rc, Arc, format!) ---

trait Describable {
    fn score(&self) -> u32;
}

struct ItemA(u32);
struct ItemB(u16, u16);

impl Describable for ItemA {
    fn score(&self) -> u32 {
        self.0 * 3
    }
}

impl Describable for ItemB {
    fn score(&self) -> u32 {
        (self.0 as u32) + (self.1 as u32) * 10
    }
}

fn test_alloc_collections() -> bool {
    let mut nums: Vec<u16> = (1u16..=10).filter(|x| x % 2 == 1).map(|x| x * x).collect();
    // [1, 9, 25, 49, 81]
    nums.push(100);
    let vec_sum: u16 = nums.iter().copied().sum();

    let mut map: BTreeMap<&str, u32> = BTreeMap::new();
    map.insert("dos", 16);
    map.insert("rust", 2024);
    map.insert("x86", 8086);
    let map_ok = map.len() == 3
        && map.get("rust") == Some(&2024)
        && map.get("dos") == Some(&16)
        && !map.contains_key("missing");

    let boxed: [Box<dyn Describable>; 2] = [Box::new(ItemA(14)), Box::new(ItemB(7, 5))];
    let dyn_sum = boxed[0].score() + boxed[1].score(); // 42 + 57 = 99

    let rc1 = Rc::new(777u32);
    let rc2 = Rc::clone(&rc1);
    let rc_ok = Rc::strong_count(&rc1) == 2 && *rc2 == 777;

    let arc1 = Arc::new(AtomicU16::new(10));
    let arc2 = Arc::clone(&arc1);
    arc2.fetch_add(32, Ordering::SeqCst);
    let arc_ok = Arc::strong_count(&arc1) == 2 && arc1.load(Ordering::SeqCst) == 42;

    let mut s = String::from("rust16");
    s.push_str(":alloc=");
    let formatted = format!("{}{}", s, dyn_sum);

    // Coalescing churn stress: 64 alloc/free cycles.
    let mut churn_ok = true;
    for i in 0u16..64 {
        let mut tmp = Vec::with_capacity(((i % 16) + 4) as usize);
        for j in 0u16..((i % 16) + 4) {
            tmp.push(i.wrapping_add(j));
        }
        if tmp[0] != i || tmp.len() != ((i % 16) + 4) as usize {
            churn_ok = false;
            break;
        }
    }

    vec_sum == 265
        && map_ok
        && dyn_sum == 99
        && rc_ok
        && arc_ok
        && formatted == "rust16:alloc=99"
        && churn_ok
}

// --- 2. IEEE-754 f32 / f64 & float formatting ---

#[inline(never)]
fn calc_f32(a: f32, b: f32) -> (f32, f32, f32, f32) {
    (a + b, a - b, a * b, a / b)
}

#[inline(never)]
fn calc_f64(a: f64, b: f64) -> (f64, f64, f64, f64) {
    (a + b, -a, a * b, a / b)
}

#[inline(never)]
fn cast_i32_to_f64(n: i32) -> f64 {
    n as f64
}

fn test_floats() -> bool {
    let (sum, diff, prod, quot) = calc_f32(6.5f32, 2.0f32);
    let f32_ok = sum == 8.5f32 && diff == 4.5f32 && prod == 13.0f32 && quot == 3.25f32;

    let (dsum, dneg, dprod, dquot) = calc_f64(12.25f64, 4.0f64);
    let f64_ok = dsum == 16.25f64 && dneg == -12.25f64 && dprod == 49.0f64 && dquot == 3.0625f64;

    let nan = f32::NAN;
    let inf = 1.0f32 / 0.0f32;
    let neg_zero = -0.0f64;
    #[allow(clippy::eq_op, clippy::neg_cmp_op_on_partial_ord)]
    let special_ok = nan != nan
        && !(nan < 0.0)
        && !(nan > 0.0)
        && inf.is_infinite()
        && inf > 1.0e30
        && neg_zero == 0.0
        && (neg_zero.to_bits() >> 63) == 1;

    let cast_ok = (3.75f64 as i32) == 3
        && (-7.5f32 as i16) == -7
        && cast_i32_to_f64(42) == 42.0f64
        && (3.5f64 as f32) == 3.5f32;

    let txt = format!("{:.2},{:.3}", core::f32::consts::PI, -2.5f64);
    f32_ok && f64_ok && special_ok && cast_ok && txt == "3.14,-2.500"
}

// --- 3. Full 128-bit u128 / i128 ---

#[inline(never)]
fn ops_u128(a: u128, b: u128) -> (u128, u128, u128) {
    (a * b, a / b, a % b)
}

#[inline(never)]
fn ops_i128(a: i128, b: i128) -> (i128, i128, i128) {
    (-a, a / b, a % b)
}

#[inline(never)]
fn shifts_u128(v: u128, k: u32) -> (u128, u128) {
    (v << k, v >> k)
}

fn test_int128() -> bool {
    let a: u128 = 1_000_000_000_000_000_000_000_000u128; // 10^24
    let b: u128 = 97u128;
    let (prod, quot, rem) = ops_u128(a, b);
    let u_ok =
        prod == 97_000_000_000_000_000_000_000_000u128 && quot * b + rem == a && rem == 75u128;

    let (neg, iq, ir) = ops_i128(-1_000_000_000_000_000_000_000i128, 1000i128);
    let i_ok =
        neg == 1_000_000_000_000_000_000_000i128 && iq == -1_000_000_000_000_000_000i128 && ir == 0;

    let (shl, shr) = shifts_u128(1u128, 70);
    let sh_ok = shl == (1u128 << 70) && shr == 0 && shifts_u128(shl, 70).1 == 1;

    let fmt_ok = format!("{}", 340_282_366_920_938_463_463u128) == "340282366920938463463";
    u_ok && i_ok && sh_ok && fmt_ok
}

// --- 4. async fn / .await / Pin<&mut dyn Future> / Drop across .await ---

static ASYNC_DROPS: AtomicU16 = AtomicU16::new(0);

struct AsyncGuard(u16);

impl Drop for AsyncGuard {
    fn drop(&mut self) {
        ASYNC_DROPS.fetch_add(self.0, Ordering::SeqCst);
    }
}

async fn async_step(x: u32) -> u32 {
    let _guard = AsyncGuard(10);
    task::yield_now().await;
    x + 15
}

async fn async_pipeline(seed: u32) -> u32 {
    let _outer = AsyncGuard(3);
    let a = async_step(seed).await;
    task::yield_now().await;
    let b = async_step(a).await;
    b * 2
}

fn poll_dyn_future(mut fut: Pin<&mut dyn Future<Output = u32>>) -> u32 {
    loop {
        if let core::task::Poll::Ready(v) = task::poll_once(fut.as_mut()) {
            return v;
        }
    }
}

fn test_async() -> bool {
    ASYNC_DROPS.store(0, Ordering::SeqCst);
    // (6 + 15 + 15) * 2 = 72; drops = 10 + 10 + 3 = 23
    let r1 = task::block_on(async_pipeline(6));
    let drops1 = ASYNC_DROPS.load(Ordering::SeqCst);

    let fut = pin!(async {
        task::yield_now().await;
        123u32
    });
    let r2 = poll_dyn_future(fut);

    r1 == 72 && drops1 == 23 && r2 == 123
}

// --- 5. Atomics & Any / TypeId ---

fn inspect_any(v: &dyn Any) -> u32 {
    if let Some(&n) = v.downcast_ref::<u32>() {
        n + 1
    } else if let Some(&s) = v.downcast_ref::<&str>() {
        s.len() as u32
    } else {
        0
    }
}

fn test_atomics_and_any() -> bool {
    let flag = AtomicBool::new(false);
    let prev = flag.swap(true, Ordering::SeqCst);
    let a16 = AtomicU16::new(100);
    let old16 = a16.fetch_add(23, Ordering::SeqCst);
    let cas_ok = a16.compare_exchange(123, 200, Ordering::SeqCst, Ordering::SeqCst) == Ok(123);
    let a32 = AtomicU32::new(0x0001_0000);
    a32.fetch_or(0x0000_0055, Ordering::SeqCst);
    let atomic_ok = !prev
        && flag.load(Ordering::SeqCst)
        && old16 == 100
        && cas_ok
        && a16.load(Ordering::SeqCst) == 200
        && a32.load(Ordering::SeqCst) == 0x0001_0055;

    let n = 41u32;
    let text: &str = "dos16";
    let any_ok = TypeId::of::<u32>() != TypeId::of::<u16>()
        && TypeId::of::<u32>() == TypeId::of::<u32>()
        && inspect_any(&n) == 42
        && inspect_any(&text) == 5
        && inspect_any(&true) == 0;

    atomic_ok && any_ok
}

// --- 6. 16-bit real-mode inline assembly (core::arch::asm!) ---

#[inline(never)]
fn test_inline_asm() -> bool {
    let mut val: u16 = 17;
    let delta: u16 = 4;
    let doubled: u16;
    unsafe {
        asm!(
            "add ax, cx",
            "mov dx, ax",
            "shl dx, 1",
            inout("ax") val,
            in("cx") delta,
            lateout("dx") doubled,
            options(nomem, nostack),
        );
    }

    let dos_ver: u16;
    unsafe {
        asm!(
            "push bx",
            "mov ax, 0x3000",
            "int 0x21",
            "pop bx",
            lateout("ax") dos_ver,
            out("cx") _,
        );
    }
    let asm_major = (dos_ver & 0xFF) as u8;
    let asm_minor = (dos_ver >> 8) as u8;
    let (env_major, env_minor) = env::dos_version();

    val == 21 && doubled == 42 && asm_major >= 2 && (asm_major, asm_minor) == (env_major, env_minor)
}

// --- 7. #[repr(packed)], custom DST, trait upcasting, #[thread_local] ---

#[repr(C, packed)]
struct PackedHeader {
    kind: u8,
    magic: u32,
    port: u16,
}

struct Packet<T: ?Sized> {
    hdr: u16,
    body: T,
}

trait BaseInfo {
    fn base_code(&self) -> u16;
}

trait SubInfo: BaseInfo {
    fn sub_code(&self) -> u16;
}

struct Device {
    id: u16,
    rev: u16,
}

impl BaseInfo for Device {
    fn base_code(&self) -> u16 {
        self.id
    }
}

impl SubInfo for Device {
    fn sub_code(&self) -> u16 {
        self.rev
    }
}

#[inline(never)]
fn upcast_call(s: &dyn SubInfo) -> (u16, u16) {
    let b: &dyn BaseInfo = s;
    (b.base_code(), s.sub_code())
}

#[thread_local]
static mut TLS_VAL: u16 = 7;

fn test_types_and_tls() -> bool {
    let rec = PackedHeader {
        kind: 0xAA,
        magic: 0x1234_5678,
        port: 0x03F8,
    };
    let magic = { rec.magic };
    let port = { rec.port };
    let packed_ok = core::mem::size_of::<PackedHeader>() == 7
        && rec.kind == 0xAA
        && magic == 0x1234_5678
        && port == 0x03F8;

    let concrete = Packet {
        hdr: 0x55AA,
        body: [10u8, 20, 30, 40],
    };
    let dst: &Packet<[u8]> = &concrete;
    let dst_ok = core::mem::size_of_val(dst) == 6
        && dst.hdr == 0x55AA
        && dst.body.len() == 4
        && dst.body[3] == 40;

    let dev = Device { id: 0x8086, rev: 3 };
    let upcast_ok = upcast_call(&dev) == (0x8086, 3);

    let tls_before = unsafe { core::ptr::read(&raw const TLS_VAL) };
    unsafe { core::ptr::write(&raw mut TLS_VAL, tls_before + 35) };
    let tls_after = unsafe { core::ptr::read(&raw const TLS_VAL) };
    let tls_ok = tls_before == 7 && tls_after == 42;

    packed_ok && dst_ok && upcast_ok && tls_ok
}

// --- 8. Const generics, GATs, UTF-8 str & Iterator combinators ---

struct RingBuf<T: Copy, const N: usize> {
    data: [T; N],
    len: usize,
}

impl<T: Copy, const N: usize> RingBuf<T, N> {
    const fn new(fill: T) -> Self {
        Self {
            data: [fill; N],
            len: 0,
        }
    }

    fn push(&mut self, v: T) {
        if self.len < N {
            self.data[self.len] = v;
            self.len += 1;
        }
    }

    fn as_slice(&self) -> &[T] {
        &self.data[..self.len]
    }
}

trait LendingView {
    type Item<'a>
    where
        Self: 'a;

    fn view<'a>(&'a self) -> Self::Item<'a>;
}

impl<T: Copy, const N: usize> LendingView for RingBuf<T, N> {
    type Item<'a>
        = &'a [T]
    where
        Self: 'a;

    fn view(&self) -> &[T] {
        self.as_slice()
    }
}

fn test_generics_gats_utf8() -> bool {
    let mut ring = RingBuf::<u16, 4>::new(0);
    ring.push(5);
    ring.push(12);
    ring.push(25);
    let view = ring.view();
    let gat_sum: u16 = view.iter().copied().sum();

    let utf8 = "Rust16 € 中!";
    let char_count = utf8.chars().count();
    let euro = utf8.chars().nth(7);
    let han = utf8.chars().nth(9);
    let words: Vec<&str> = utf8.split(' ').collect();

    gat_sum == 42
        && char_count == 11
        && euro == Some('€')
        && han == Some('中')
        && words.len() == 3
        && words[0] == "Rust16"
        && words[1] == "€"
        && words[2] == "中!"
}

fn check(id: u8, name: &str, ok: bool, fail: &mut u8) {
    if ok {
        println!("[PASS] {}", name);
    } else {
        println!("[FAIL] {}", name);
        if *fail == 0 {
            *fail = id;
        }
    }
}

fn main() -> u8 {
    let mut fail = 0u8;
    check(1, "alloc_collections", test_alloc_collections(), &mut fail);
    check(2, "ieee754_floats_fmt", test_floats(), &mut fail);
    check(3, "int128_full", test_int128(), &mut fail);
    check(4, "async_await_block_on", test_async(), &mut fail);
    check(5, "atomics_and_any", test_atomics_and_any(), &mut fail);
    check(6, "inline_asm_16bit", test_inline_asm(), &mut fail);
    check(7, "packed_dst_upcast_tls", test_types_and_tls(), &mut fail);
    check(
        8,
        "const_generics_gats_utf8",
        test_generics_gats_utf8(),
        &mut fail,
    );

    if fail == 0 {
        println!("FULLRUST ALL PASS");
    } else {
        println!("FULLRUST FAILED AT {}", fail);
    }
    fail
}
