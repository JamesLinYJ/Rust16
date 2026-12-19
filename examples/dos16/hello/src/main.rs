//! Showcase example exercising `dos16::println!` (`core::fmt`), enums,
//! `Option`/`Result`, closures, statics, and DOS environment/clock queries.
#![no_std]
#![no_main]

use dos16::{env, println, time};

dos16::entry!(main);

static BANNER: &str = "Hello from native 16-bit Rust on DOS!";
static GREETINGS: [&str; 3] = ["8086", "80286", "80386"];
static mut CALL_COUNT: u16 = 0;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Status {
    Ready(u16),
    Busy { code: u8, tag: u16 },
    Done,
}

fn describe(status: Status) -> Result<u16, &'static str> {
    unsafe {
        let ptr = &raw mut CALL_COUNT;
        *ptr = (*ptr).wrapping_add(1);
    }
    match status {
        Status::Ready(v) => Ok(v),
        Status::Busy { code, tag } => Ok((code as u16) * 16 + tag),
        Status::Done => Err("already finished"),
    }
}

#[inline(never)]
fn apply_twice<F: FnMut(u16) -> u16>(mut f: F, x: u16) -> u16 {
    let first = f(x);
    f(first)
}

fn main() -> u8 {
    println!("{}", BANNER);

    let (major, minor) = env::dos_version();
    let d = time::date();
    let t = time::time();
    let ticks = time::bios_ticks();
    println!(
        "DOS {}.{:02} | Date {:04}-{:02}-{:02} | Time {:02}:{:02}:{:02} | Ticks {}",
        major, minor, d.year, d.month, d.day, t.hour, t.minute, t.second, ticks
    );

    let items: [Option<Status>; 3] = [
        Some(Status::Ready(0x1A2B)),
        Some(Status::Busy { code: 3, tag: 7 }),
        Some(Status::Done),
    ];

    let mut sum = 0u16;
    for (idx, item) in items.iter().enumerate() {
        let label = GREETINGS[idx];
        match item {
            Some(st) => match describe(*st) {
                Ok(val) => {
                    sum = sum.wrapping_add(val);
                    println!("[{}] {}: {:?} => 0x{:04x} ({})", idx, label, st, val, val);
                }
                Err(msg) => {
                    println!("[{}] {}: {:?} => Err({})", idx, label, st, msg);
                }
            },
            None => println!("[{}] {}: None", idx, label),
        }
    }

    let mut bias = 5u16;
    let computed = apply_twice(
        |v| {
            bias += 2;
            v + bias
        },
        10,
    );
    // step 1: bias=7, v=17; step 2: bias=9, v=26
    let calls = unsafe { core::ptr::read(&raw const CALL_COUNT) };
    println!(
        "closure={} bias={} calls={} sum=0x{:04x}",
        computed, bias, calls, sum
    );

    let ok = major >= 2
        && sum == (0x1A2Bu16.wrapping_add(3 * 16 + 7))
        && computed == 26
        && bias == 9
        && calls == 3;
    if ok {
        println!("HELLO PASS");
        0
    } else {
        println!("HELLO FAIL");
        1
    }
}
