//! Full-Rust verification fixture for `alloc` + `dos16` `#[global_allocator]`:
//! `Vec`, `String`, `Box<dyn Trait>` (with Drop), `BTreeMap`, `VecDeque`,
//! `Rc<RefCell<_>>`, `Arc<AtomicU16>`, `Cow`, `format!`, and a 200-cycle
//! alloc/free coalescing stress test exceeding total near heap capacity.
#![no_std]
#![no_main]

extern crate alloc;

use alloc::borrow::Cow;
use alloc::boxed::Box;
use alloc::collections::{BTreeMap, VecDeque};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::cell::RefCell;
use core::sync::atomic::{AtomicU16, Ordering};
use dos16::println;

dos16::entry!(main);

static BOX_DROPS: AtomicU16 = AtomicU16::new(0);

trait Compute {
    fn eval(&self, x: u32) -> u32;
}

struct AddMul {
    a: u32,
    b: u32,
}

impl Compute for AddMul {
    fn eval(&self, x: u32) -> u32 {
        x * self.a + self.b
    }
}

impl Drop for AddMul {
    fn drop(&mut self) {
        BOX_DROPS.fetch_add(1, Ordering::SeqCst);
    }
}

struct SubOnly(u32);

impl Compute for SubOnly {
    fn eval(&self, x: u32) -> u32 {
        x.wrapping_sub(self.0)
    }
}

impl Drop for SubOnly {
    fn drop(&mut self) {
        BOX_DROPS.fetch_add(10, Ordering::SeqCst);
    }
}

fn test_vec_and_deque() -> bool {
    let mut v: Vec<u32> = Vec::new();
    for i in (1u32..=20).rev() {
        v.push(i * 10);
    }
    v.sort_unstable();
    v.retain(|&x| x % 20 == 0);
    // [20, 40, ..., 200] -> 10 items, sum = 1100
    let sum: u32 = v.iter().copied().sum();
    let vec_ok = v.len() == 10 && v[0] == 20 && v[9] == 200 && sum == 1100;

    let mut dq: VecDeque<u16> = VecDeque::new();
    for i in 0u16..12 {
        if i % 2 == 0 {
            dq.push_back(i);
        } else {
            dq.push_front(i);
        }
    }
    // front->back: [11, 9, 7, 5, 3, 1, 0, 2, 4, 6, 8, 10]
    let dq_ok = dq.len() == 12
        && dq.pop_front() == Some(11)
        && dq.pop_back() == Some(10)
        && dq.pop_front() == Some(9)
        && dq.len() == 9;
    vec_ok && dq_ok
}

fn test_box_dyn_and_drop() -> bool {
    BOX_DROPS.store(0, Ordering::SeqCst);
    let total = {
        let mut objs: Vec<Box<dyn Compute>> = Vec::new();
        objs.push(Box::new(AddMul { a: 3, b: 7 }));
        objs.push(Box::new(SubOnly(5)));
        objs[0].eval(10) + objs[1].eval(20) // 37 + 15 = 52
    };
    total == 52 && BOX_DROPS.load(Ordering::SeqCst) == 11
}

fn test_btreemap_string_cow_format() -> bool {
    let mut map: BTreeMap<u16, String> = BTreeMap::new();
    for k in [50u16, 10, 40, 20, 30, 60, 15, 35, 25, 45] {
        map.insert(k, format!("v{:02}", k));
    }
    map.remove(&30);
    let keys: Vec<u16> = map.keys().copied().collect();
    let sorted_ok = keys == [10, 15, 20, 25, 35, 40, 45, 50, 60]
        && map.get(&25).map(String::as_str) == Some("v25")
        && map.get(&30).is_none();

    let mut cow: Cow<'static, str> = Cow::Borrowed("dos16");
    let was_borrowed = matches!(cow, Cow::Borrowed(_));
    cow.to_mut().push_str("-alloc");
    let cow_ok = was_borrowed && matches!(cow, Cow::Owned(_)) && cow == "dos16-alloc";

    let f = format!("n={} hex={:04x} s={}", 12345u32, 0xCAFEu16, cow);
    sorted_ok && cow_ok && f == "n=12345 hex=cafe s=dos16-alloc"
}

fn test_rc_and_arc() -> bool {
    let rc1 = Rc::new(RefCell::new(10u16));
    let rc2 = Rc::clone(&rc1);
    *rc2.borrow_mut() += 32;
    let rc_ok = Rc::strong_count(&rc1) == 2 && *rc1.borrow() == 42;
    drop(rc2);
    let rc_drop_ok = Rc::strong_count(&rc1) == 1;

    let arc1 = Arc::new(AtomicU16::new(100));
    let arc2 = Arc::clone(&arc1);
    let prev = arc2.fetch_add(55, Ordering::SeqCst);
    let arc_ok = prev == 100 && Arc::strong_count(&arc1) == 2 && arc1.load(Ordering::SeqCst) == 155;
    drop(arc2);
    let arc_drop_ok = Arc::strong_count(&arc1) == 1;

    rc_ok && rc_drop_ok && arc_ok && arc_drop_ok
}

fn test_coalescing_200_cycles() -> bool {
    // 200 cycles allocating varying 64B..1024B buffers (>100 KiB cumulative!)
    // inside a ~40-50 KiB DGROUP near heap proves free-list coalescing works.
    let mut checksum = 0u32;
    for cycle in 0u16..200 {
        let len_a = 64 + usize::from((cycle * 37) % 512);
        let len_b = 32 + usize::from((cycle * 53) % 384);
        let mut a: Vec<u8> = Vec::with_capacity(len_a);
        let mut b: Vec<u8> = Vec::with_capacity(len_b);
        a.resize(len_a, (cycle & 0xff) as u8);
        b.resize(len_b, ((cycle ^ 0x5a) & 0xff) as u8);
        checksum = checksum
            .wrapping_add(u32::from(a[0]))
            .wrapping_add(u32::from(a[len_a - 1]))
            .wrapping_add(u32::from(b[0]))
            .wrapping_add(u32::from(b[len_b - 1]));
        // Drop in alternating order to exercise both left & right coalescing!
        if cycle % 2 == 0 {
            drop(a);
            drop(b);
        } else {
            drop(b);
            drop(a);
        }
    }
    // Verify a single large contiguous 8 KiB allocation still succeeds after 200 cycles!
    let mut big: Vec<u8> = Vec::with_capacity(8192);
    big.resize(8192, 0xCC);
    big.len() == 8192 && big[0] == 0xCC && big[8191] == 0xCC && checksum > 0
}

fn main() -> u8 {
    if !test_vec_and_deque() {
        println!("ALLOC FAIL 1");
        return 1;
    }
    if !test_box_dyn_and_drop() {
        println!("ALLOC FAIL 2");
        return 2;
    }
    if !test_btreemap_string_cow_format() {
        println!("ALLOC FAIL 3");
        return 3;
    }
    if !test_rc_and_arc() {
        println!("ALLOC FAIL 4");
        return 4;
    }
    if !test_coalescing_200_cycles() {
        println!("ALLOC FAIL 5");
        return 5;
    }
    println!("ALLOC SUITE PASS");
    0
}
