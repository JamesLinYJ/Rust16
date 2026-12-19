//! Permanent Phase E regression suite covering `core`/`alloc` stdlib stress + A8 math intrinsics:
//! `dec2flt` (`str::parse::<f32/f64>`), `i128`/`u128` parse, `{:e}`/`{:E}` sci formatting,
//! A8 intrinsics (`read_via_copy`, `write_via_move`, `powi`, `sqrt`, `sin`, `cos`, `exp`, `log`),
//! `slice::sort` (driftsort), `BinaryHeap`, `LinkedList`, `BTreeSet`, cells, and Unicode `str`/`char`.
#![no_std]
#![no_main]
#![feature(core_intrinsics)]

extern crate alloc;

use alloc::collections::{BTreeSet, BinaryHeap, LinkedList};
use alloc::format;
use alloc::vec::Vec;
use core::cell::{Cell, LazyCell, OnceCell, RefCell};
use core::hint::black_box;
use dos16::println;

dos16::entry!(main);

#[inline(never)]
fn test_parse_and_sci_fmt() -> bool {
    let pi_ok = match black_box("3.14159265358979").parse::<f64>() {
        Ok(v) => (v - 3.14159265358979f64).abs() <= 1e-12,
        Err(_) => false,
    };
    let small_ok = match black_box("-1.25e-3").parse::<f32>() {
        Ok(v) => (v - (-0.00125f32)).abs() <= 1e-7,
        Err(_) => false,
    };
    let i128_ok =
        black_box("-170141183460469231731687303715884105728").parse::<i128>() == Ok(i128::MIN);
    let u128_ok =
        black_box("340282366920938463463374607431768211455").parse::<u128>() == Ok(u128::MAX);
    let sci = format!("{:e} {:E}", black_box(1234.5f64), black_box(-0.00625f32));
    pi_ok && small_ok && i128_ok && u128_ok && sci == "1.2345e3 -6.25E-3"
}

#[inline(never)]
fn test_a8_intrinsics() -> bool {
    let mut slot = 0x1234u32;
    let rw_ok = unsafe {
        let prev = core::intrinsics::read_via_copy(&slot);
        core::intrinsics::write_via_move(&mut slot, 0x5678_9abc);
        prev == 0x1234 && slot == 0x5678_9abc
    };
    let math_ok = unsafe {
        let p32 = core::intrinsics::powi(black_box(2.0f32), black_box(5));
        let p64 = core::intrinsics::powi(black_box(3.0f64), black_box(4));
        let sq = core::intrinsics::sqrt(black_box(9.0f64));
        let s0 = core::intrinsics::sin(black_box(0.0f64));
        let c0 = core::intrinsics::cos(black_box(0.0f64));
        let e0 = core::intrinsics::exp(black_box(0.0f64));
        let l1 = core::intrinsics::log(black_box(1.0f64));
        (p32 - 32.0f32).abs() < 1e-5
            && (p64 - 81.0f64).abs() < 1e-9
            && (sq - 3.0f64).abs() < 1e-9
            && s0.abs() < 1e-9
            && (c0 - 1.0f64).abs() < 1e-9
            && (e0 - 1.0f64).abs() < 1e-9
            && l1.abs() < 1e-9
    };
    rw_ok && math_ok
}

#[inline(never)]
fn test_sort_collections_cells_unicode() -> bool {
    let mut v: Vec<u16> = Vec::new();
    let mut x = 137u16;
    for _ in 0..48 {
        x = x.wrapping_mul(25173).wrapping_add(13849);
        v.push(x % 1000);
    }
    let mut v2 = v.clone();
    v.sort();
    v2.sort_unstable();
    let sort_ok = v == v2 && v.windows(2).all(|w| w[0] <= w[1]) && v.binary_search(&v[20]).is_ok();

    let mut heap = BinaryHeap::new();
    for n in [5u16, 1, 9, 3, 7] {
        heap.push(n);
    }
    let mut list = LinkedList::new();
    list.push_back(10u16);
    list.push_front(5);
    list.push_back(20);
    let mut set = BTreeSet::new();
    for n in [4u16, 2, 4, 1, 3] {
        set.insert(n);
    }
    let coll_ok = heap.pop() == Some(9)
        && heap.pop() == Some(7)
        && list.pop_front() == Some(5)
        && list.pop_back() == Some(20)
        && set.len() == 4
        && set.contains(&3);

    let c = Cell::new(1u16);
    c.set(c.get() + 41);
    let rc = RefCell::new(10u16);
    *rc.borrow_mut() += 5;
    let oc = OnceCell::new();
    let _ = oc.set(77u16);
    let lc = LazyCell::new(|| 123u16);
    let cell_ok = c.get() == 42 && *rc.borrow() == 15 && oc.get() == Some(&77) && *lc == 123;

    let rep = black_box("foo bar foo").replace("foo", "baz");
    let words: Vec<&str> = black_box("  one\t two\nthree  ")
        .split_whitespace()
        .collect();
    let up: Vec<char> = black_box('ß').to_uppercase().collect();
    let text_ok = rep == "baz bar baz"
        && words == ["one", "two", "three"]
        && up == ['S', 'S']
        && black_box('α').is_alphabetic()
        && !black_box('7').is_alphabetic();

    sort_ok && coll_ok && cell_ok && text_ok
}

fn main() -> u8 {
    if !test_parse_and_sci_fmt() {
        println!("[FAIL] parse_and_sci_fmt");
        return 1;
    }
    println!("[PASS] parse_and_sci_fmt");
    if !test_a8_intrinsics() {
        println!("[FAIL] a8_intrinsics");
        return 2;
    }
    println!("[PASS] a8_intrinsics");
    if !test_sort_collections_cells_unicode() {
        println!("[FAIL] sort_collections_cells_unicode");
        return 3;
    }
    println!("[PASS] sort_collections_cells_unicode");
    println!("STDLIB MATH REGRESSIONS ALL PASS");
    0
}
