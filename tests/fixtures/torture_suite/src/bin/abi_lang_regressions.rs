//! Permanent Phase E regression suite covering audit fixes A1–A7, A9–A10, #67
//! and adversarial Rust 2024 ABI/aliasing/DST/closure/repr/atomic/asm probes.
#![no_std]
#![no_main]
#![allow(ambiguous_wide_pointer_comparisons)]

extern crate alloc;

use alloc::boxed::Box;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::arch::{asm, global_asm};
use core::cmp::Ordering;
use core::future::Future;
use core::hint::black_box;
use core::mem::{ManuallyDrop, size_of, size_of_val};
use core::num::{NonZeroU8, NonZeroU64, NonZeroU128};
use core::pin::Pin;
use core::sync::atomic::{AtomicI64, AtomicU64, Ordering as AtomOrd};
use dos16::{println, task};

dos16::entry!(main);

// --- A1: Wide pointer lexicographical ordering (data_ptr first, metadata second) ---
#[inline(never)]
fn test_a1_wide_ptrs() -> bool {
    let arr = [1u8, 2, 3, 4, 5];
    let p_lo_long: *const [u8] = black_box(&arr[0..4]); // (addr+0, len=4)
    let p_lo_short: *const [u8] = black_box(&arr[0..2]); // (addr+0, len=2)
    let p_hi_short: *const [u8] = black_box(&arr[1..3]); // (addr+1, len=2)
    let p_lo_short_2: *const [u8] = black_box(&arr[0..2]);

    // Data ptr takes precedence over metadata: (addr+0, 4) < (addr+1, 2)
    let data_first = p_lo_long < p_hi_short
        && p_hi_short > p_lo_long
        && p_lo_long <= p_hi_short
        && p_hi_short >= p_lo_long
        && p_lo_long.cmp(&p_hi_short) == Ordering::Less;
    // Equal data ptr breaks ties by metadata: (addr+0, 2) < (addr+0, 4)
    let meta_second = p_lo_short < p_lo_long
        && p_lo_short != p_lo_long
        && p_lo_short == p_lo_short_2
        && core::ptr::eq(p_lo_short, p_lo_short_2)
        && !core::ptr::eq(p_lo_short, p_lo_long)
        && p_lo_short.cmp(&p_lo_long) == Ordering::Less;

    fn id_fn<T>(x: T) -> T {
        x
    }
    fn inc_fn(x: u32) -> u32 {
        x + 1
    }
    let f1: fn(u32) -> u32 = black_box(id_fn::<u32>);
    let f2: fn(u32) -> u32 = black_box(id_fn::<u32>);
    let f3: fn(u32) -> u32 = black_box(inc_fn);
    let fn_ok = core::ptr::fn_addr_eq(f1, f2)
        && !core::ptr::fn_addr_eq(f1, f3)
        && f1(42) == 42
        && (p_lo_long as *const [i8]).len() == 4;
    data_first && meta_second && fn_ok
}

// --- A2 + #67: Over-aligned #[repr(align(16/32))] on stack, by-value arg, heap, RODATA/DATA/BSS ---
#[repr(align(16))]
#[derive(Clone, Copy)]
struct Aligned16(u32);

#[repr(align(32))]
#[derive(Clone, Copy)]
struct Aligned32(u32);

// Odd-sized preceding statics deliberately try to misalign the following aligned statics!
static PAD_RO: u8 = 0x5A;
static STATIC_RO_16: Aligned16 = Aligned16(0x1111_2222);
static STATIC_RO_32: Aligned32 = Aligned32(0x3333_4444);

static mut PAD_DATA: u8 = 0x77;
static mut STATIC_DATA_16: Aligned16 = Aligned16(0x5555_6666);

static mut PAD_BSS: u8 = 0;
static mut STATIC_BSS_16: Aligned16 = Aligned16(0);

#[inline(never)]
fn check_stack_and_arg_align(_pad: u8, by_val: Aligned16) -> bool {
    let local16 = Aligned16(42);
    let local32 = Aligned32(99);
    let p_arg = &by_val as *const Aligned16 as usize;
    let p16 = &local16 as *const Aligned16 as usize;
    let p32 = &local32 as *const Aligned32 as usize;
    (p_arg % 16 == 0)
        && (p16 % 16 == 0)
        && (p32 % 32 == 0)
        && by_val.0 == 0xCAFE_BABE
        && local16.0 == 42
        && local32.0 == 99
}

#[inline(never)]
fn test_a2_over_alignment() -> bool {
    let ro_ok = black_box(PAD_RO) == 0x5A
        && (&STATIC_RO_16 as *const Aligned16 as usize) % 16 == 0
        && (&STATIC_RO_32 as *const Aligned32 as usize) % 32 == 0
        && STATIC_RO_16.0 == 0x1111_2222
        && STATIC_RO_32.0 == 0x3333_4444;
    let data_bss_ok = unsafe {
        let _ = black_box(*(&raw const PAD_DATA));
        let _ = black_box(*(&raw const PAD_BSS));
        (&raw const STATIC_DATA_16 as usize) % 16 == 0
            && (&raw const STATIC_BSS_16 as usize) % 16 == 0
            && (*(&raw const STATIC_DATA_16)).0 == 0x5555_6666
            && (*(&raw const STATIC_BSS_16)).0 == 0
    };
    let bx16 = Box::new(Aligned16(7));
    let bx32 = Box::new(Aligned32(8));
    let heap_ok = (&*bx16 as *const Aligned16 as usize) % 16 == 0
        && (&*bx32 as *const Aligned32 as usize) % 32 == 0;
    let stack_ok = check_stack_and_arg_align(black_box(1), black_box(Aligned16(0xCAFE_BABE)));
    ro_ok && data_bss_ok && heap_ok && stack_ok
}

// --- A3: Custom DST struct with dyn Trait tail (align 2 AND align 4!) + size_of_val ---
trait Speak {
    fn val(&self) -> u32;
}
struct Dog2(u16);
impl Speak for Dog2 {
    fn val(&self) -> u32 {
        u32::from(self.0) * 2
    }
}
#[repr(align(4))]
struct Dog4(u32, u32);
impl Speak for Dog4 {
    fn val(&self) -> u32 {
        self.0 + self.1
    }
}

#[repr(C)]
struct Wrap<T: ?Sized> {
    tag: u8,
    inner: T,
}

#[inline(never)]
fn test_a3_custom_dst_dyn_and_unsize() -> bool {
    let w_arr = Wrap {
        tag: 5,
        inner: [1u8, 2, 3, 4],
    };
    let w_sl: &Wrap<[u8]> = black_box(&w_arr);
    let w2 = Wrap {
        tag: 9,
        inner: Dog2(11),
    };
    let w2_dyn: &Wrap<dyn Speak> = black_box(&w2);
    let w4 = Wrap {
        tag: 7,
        inner: Dog4(100_000, 23_456),
    };
    let w4_dyn: &Wrap<dyn Speak> = black_box(&w4);

    // w2: tag(1) -> align 2 -> offset 2 + size 2 = 4
    // w4: tag(1) -> align 4 -> offset 4 + size 8 = 12
    let dst_ok = w_sl.tag == 5
        && w_sl.inner.len() == 4
        && w2_dyn.tag == 9
        && w2_dyn.inner.val() == 22
        && size_of_val(w2_dyn) == 4
        && w4_dyn.tag == 7
        && w4_dyn.inner.val() == 123_456
        && size_of_val(w4_dyn) == 12;

    // Nested smart-pointer unsizing + ZST Vec<()>
    let b_sl: Box<[u16]> = Box::new([10u16, 20, 30, 40]);
    let rc_dyn: Rc<dyn Speak> = Rc::new(Dog2(21));
    let arc_dyn: Arc<dyn Speak> = Arc::new(Dog4(10, 32));
    let fut: Pin<Box<dyn Future<Output = u32>>> = Box::pin(async {
        task::yield_now().await;
        777u32
    });
    let mut zv: Vec<()> = Vec::new();
    for _ in 0..100 {
        zv.push(());
    }
    let z_ok = zv.len() == 100 && zv.pop() == Some(()) && zv.len() == 99;

    dst_ok
        && b_sl.iter().sum::<u16>() == 100
        && rc_dyn.val() == 42
        && arc_dyn.val() == 42
        && task::block_on(fut) == 777
        && z_ok
}

// --- A4 & A5: Wide niche Discriminant without wide locals + non-linear custom niche enum ---
#[inline(never)]
fn is_some_128(opt: &Option<NonZeroU128>) -> bool {
    opt.is_some()
}

#[inline(never)]
fn is_some_64(opt: &Option<NonZeroU64>) -> bool {
    opt.is_some()
}

#[repr(u16)]
enum NonLinearNiche {
    A = 10,
    B = 30,
    C(NonZeroU8) = 50,
    D = 90,
}

#[inline(never)]
fn classify_niche(e: &NonLinearNiche) -> u16 {
    let d_a = core::mem::discriminant(&NonLinearNiche::A);
    let d_b = core::mem::discriminant(&NonLinearNiche::B);
    let d_c = core::mem::discriminant(&NonLinearNiche::C(NonZeroU8::new(1).unwrap()));
    let d_d = core::mem::discriminant(&NonLinearNiche::D);
    let d_e = core::mem::discriminant(e);
    match e {
        NonLinearNiche::A if d_e == d_a && d_e != d_b => 10,
        NonLinearNiche::B if d_e == d_b && d_e != d_c => 30,
        NonLinearNiche::C(v) if d_e == d_c && d_e != d_d => 50 + u16::from(v.get()),
        NonLinearNiche::D if d_e == d_d && d_e != d_a => 90,
        _ => 999,
    }
}

#[inline(never)]
fn test_a4_a5_niches() -> bool {
    let nz128 = black_box(NonZeroU128::new(1u128 << 100));
    let none128: Option<NonZeroU128> = black_box(None);
    let nz64 = black_box(NonZeroU64::new(1u64 << 50));
    let none64: Option<NonZeroU64> = black_box(None);
    let a4_ok =
        is_some_128(&nz128) && !is_some_128(&none128) && is_some_64(&nz64) && !is_some_64(&none64);

    let a5_ok = classify_niche(black_box(&NonLinearNiche::A)) == 10
        && classify_niche(black_box(&NonLinearNiche::B)) == 30
        && classify_niche(black_box(&NonLinearNiche::C(NonZeroU8::new(7).unwrap()))) == 57
        && classify_niche(black_box(&NonLinearNiche::D)) == 90;

    let oob: Option<Option<bool>> = black_box(Some(Some(true)));
    let ob: Option<Box<dyn Speak>> = black_box(Some(Box::new(Dog2(5))));
    a4_ok
        && a5_ok
        && size_of::<Option<Option<bool>>>() == 1
        && oob == Some(Some(true))
        && ob.unwrap().val() == 10
}

// --- A6: Overflowing binop storing into from_end slice destination ---
#[inline(never)]
fn store_ovf_from_end(slice: &mut [(u16, bool)], a: u16, b: u16) {
    if let [.., last] = slice {
        *last = a.overflowing_add(b);
    }
}

#[inline(never)]
fn test_a6_from_end_overflow() -> bool {
    let mut pairs = [(0u16, false); 3];
    store_ovf_from_end(black_box(&mut pairs), black_box(65_530), black_box(10));
    pairs[2] == (4, true) && pairs[0] == (0, false)
}

// --- A7 & A9: clobber_abi("C"), #[used] static read via global_asm!, cyclic static ---
#[used]
#[unsafe(no_mangle)]
static USED_FOR_GLOBAL_ASM: u16 = 0xCAFE;

global_asm!(
    ".globl read_used_magic",
    "read_used_magic:",
    "mov ax, [USED_FOR_GLOBAL_ASM]",
    "retf",
);

unsafe extern "C" {
    fn read_used_magic() -> u16;
}

#[unsafe(no_mangle)]
pub extern "C" fn asm_add100(x: u16) -> u16 {
    x + 100
}

struct Node {
    id: u16,
    next: &'static Node,
}
static CYCLIC: Node = Node {
    id: 7,
    next: &CYCLIC,
};

fn bump_one(x: u16) -> u16 {
    x + 1
}
static mut MUT_FN: fn(u16) -> u16 = bump_one;
static mut MUT_SLICE: &[u8] = b"hello";

#[inline(never)]
fn test_a7_a9_asm_and_statics() -> bool {
    let fn_res: u16;
    let mut x = black_box(10u16);
    let out: u16;
    unsafe {
        asm!(
            "mov di, 0x8888",
            "add {0:x}, 32",
            "mov {1:x}, {0:x}",
            inlateout(reg) x,
            lateout(reg) out,
            out("di") _,
            options(nomem, nostack),
        );
        asm!(
            "mov ax, 23",
            "push ax",
            "call {f}",
            "add sp, 2",
            f = sym asm_add100,
            out("ax") fn_res,
            clobber_abi("C"),
        );
    }
    let used_val = unsafe { read_used_magic() };
    let cyclic_ok = CYCLIC.id == 7 && CYCLIC.next.next.next.id == 7;
    let mut_ok = unsafe { (*(&raw const MUT_FN))(41) == 42 && *(&raw const MUT_SLICE) == b"hello" };
    x == 42 && out == 42 && fn_res == 123 && used_val == 0xCAFE && cyclic_ok && mut_ok
}

// --- A10: Full 64-bit AtomicU64 & AtomicI64 ---
static ATOM_U64: AtomicU64 = AtomicU64::new(0x0000_0001_ffff_fffe);
static ATOM_I64: AtomicI64 = AtomicI64::new(-5_000_000_000);

#[inline(never)]
fn test_a10_atomics64() -> bool {
    let prev_add = ATOM_U64.fetch_add(5, AtomOrd::SeqCst);
    // 0x0000_0001_ffff_fffe + 5 = 0x0000_0002_0000_0003 (crosses 32-bit carry!)
    let after_add = ATOM_U64.load(AtomOrd::Acquire);
    let cas_ok = ATOM_U64.compare_exchange(
        0x0000_0002_0000_0003,
        0x0000_0003_0000_00f0,
        AtomOrd::AcqRel,
        AtomOrd::Relaxed,
    ) == Ok(0x0000_0002_0000_0003);
    let cas_fail = ATOM_U64.compare_exchange(0, 1, AtomOrd::SeqCst, AtomOrd::Relaxed)
        == Err(0x0000_0003_0000_00f0);
    let prev_or = ATOM_U64.fetch_or(0x0000_0000_0000_000f, AtomOrd::SeqCst);
    let prev_and = ATOM_U64.fetch_and(0x0000_0003_0000_0055, AtomOrd::SeqCst);
    let prev_xor = ATOM_U64.fetch_xor(0x0000_0001_0000_00ff, AtomOrd::SeqCst);
    let prev_sub = ATOM_U64.fetch_sub(0x0000_0000_0000_00aa, AtomOrd::SeqCst);
    let final_u64 = ATOM_U64.load(AtomOrd::SeqCst);

    let i_add = ATOM_I64.fetch_add(1_000_000_000, AtomOrd::SeqCst);
    let i_min = ATOM_I64.fetch_min(-10_000_000_000, AtomOrd::SeqCst);
    let i_max = ATOM_I64.fetch_max(-2_000_000_000, AtomOrd::SeqCst);
    let i_swap = ATOM_I64.swap(42, AtomOrd::SeqCst);

    prev_add == 0x0000_0001_ffff_fffe
        && after_add == 0x0000_0002_0000_0003
        && cas_ok
        && cas_fail
        && prev_or == 0x0000_0003_0000_00f0
        && prev_and == 0x0000_0003_0000_00ff
        && prev_xor == 0x0000_0003_0000_0055
        && prev_sub == 0x0000_0002_0000_00aa
        && final_u64 == 0x0000_0002_0000_0000
        && i_add == -5_000_000_000
        && i_min == -4_000_000_000
        && i_max == -10_000_000_000
        && i_swap == -2_000_000_000
        && ATOM_I64.load(AtomOrd::Relaxed) == 42
}

// --- Rust 2024 + sret aliasing + closures + packed/transparent/union ---
#[derive(Clone, Copy, PartialEq, Eq)]
struct Big24 {
    a: u32,
    b: u32,
    c: u32,
    d: u32,
    e: u32,
    f: u32,
}

#[inline(never)]
fn transform_ref(r: &Big24) -> Big24 {
    Big24 {
        a: r.f + 1,
        b: r.e + 2,
        c: r.d + 3,
        d: r.c + 4,
        e: r.b + 5,
        f: r.a + 6,
    }
}

#[repr(packed)]
struct PackedWide {
    tag: u8,
    u: u64,
    f: f64,
    w: u128,
}

union Mixed {
    f: f64,
    words: [u16; 4],
    s: ManuallyDrop<String>,
}

#[inline(never)]
fn test_rust2024_abi_and_reprs() -> bool {
    // sret self-aliasing via &x
    let mut x = black_box(Big24 {
        a: 10,
        b: 20,
        c: 30,
        d: 40,
        e: 50,
        f: 60,
    });
    x = transform_ref(&x);
    let sret_ok = x
        == Big24 {
            a: 61,
            b: 52,
            c: 43,
            d: 34,
            e: 25,
            f: 16,
        };

    // Box<dyn FnOnce> + async || {} + c"..." CStr
    let cap = 30u16;
    let f_once: Box<dyn FnOnce(u16) -> u16> = Box::new(move |v| v + cap);
    let bias = 100u16;
    let ac = async move |v: u16| -> u16 {
        task::yield_now().await;
        v + bias
    };
    let cs = black_box(c"hello dos");
    let r2024_ok = f_once(12) == 42
        && task::block_on(ac(23)) == 123
        && cs.to_bytes() == b"hello dos"
        && cs.to_str() == Ok("hello dos");

    // packed u64/f64/u128 + union
    let pw = PackedWide {
        tag: 9,
        u: 0x1122_3344_5566_7788,
        f: 12.5,
        w: 0x0102_0304_0506_0708_090a_0b0c_0d0e_0f10,
    };
    let u = Mixed { f: 1.0f64 };
    let mut us = Mixed {
        s: ManuallyDrop::new(String::from("union-str")),
    };
    let us_ok = unsafe { us.s.as_str() == "union-str" };
    unsafe {
        ManuallyDrop::drop(&mut us.s);
    }
    let repr_ok = size_of::<PackedWide>() == 33
        && { pw.u } == 0x1122_3344_5566_7788
        && { pw.f } == 12.5
        && { pw.w } == 0x0102_0304_0506_0708_090a_0b0c_0d0e_0f10
        && unsafe { u.words[3] } == 0x3ff0
        && us_ok;

    sret_ok && r2024_ok && repr_ok
}

fn main() -> u8 {
    let checks: [(&str, bool); 8] = [
        ("a1_wide_ptrs", test_a1_wide_ptrs()),
        ("a2_over_alignment", test_a2_over_alignment()),
        (
            "a3_custom_dst_dyn_unsize",
            test_a3_custom_dst_dyn_and_unsize(),
        ),
        ("a4_a5_niches", test_a4_a5_niches()),
        ("a6_from_end_overflow", test_a6_from_end_overflow()),
        ("a7_a9_asm_statics", test_a7_a9_asm_and_statics()),
        ("a10_atomics64", test_a10_atomics64()),
        ("rust2024_abi_reprs", test_rust2024_abi_and_reprs()),
    ];
    for (idx, (name, ok)) in checks.iter().enumerate() {
        if *ok {
            println!("[PASS] {}", name);
        } else {
            println!("[FAIL] {}", name);
            return (idx + 1) as u8;
        }
    }
    println!("ABI LANG REGRESSIONS ALL PASS");
    0
}
