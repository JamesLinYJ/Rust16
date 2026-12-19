//! General-purpose benchmark inputs. The same source produces a native Rust
//! oracle and a DOS program. All index ranges fit in a 16-bit usize.
#![cfg_attr(target_pointer_width = "16", no_std, no_main)]

use core::hint::black_box;

#[inline(never)]
fn parse_numbers(rounds: u16) -> u32 {
    let records = black_box(b"17,-819,12345,0,77\n-4,67,-90,119,708\n86,55,-3141,1024,999\n");
    let mut total = 0i32;
    for _ in 0..rounds {
        let mut x = 0i32;
        let mut negative = false;
        for &b in records {
            match b {
                b'-' => negative = true,
                b'0'..=b'9' => x = x * 10 + i32::from(b - b'0'),
                _ => {
                    total = total
                        .rotate_left(1)
                        .wrapping_add(if negative { -x } else { x });
                    x = 0;
                    negative = false;
                }
            }
        }
    }
    total as u32
}

#[inline(never)]
fn sort_records(rounds: u16) -> u32 {
    let mut items = [0u16; 48];
    let mut seed = 11u16;
    let mut total = 0u32;
    for _ in 0..rounds {
        for slot in &mut items {
            seed = seed.wrapping_mul(25173).wrapping_add(13849);
            *slot = seed;
        }
        for i in 1..items.len() {
            let value = items[i];
            let mut j = i;
            while j > 0 && items[j - 1] > value {
                items[j] = items[j - 1];
                j -= 1;
            }
            items[j] = value;
        }
        for &item in &items {
            total = total.rotate_left(3).wrapping_add(u32::from(item));
        }
    }
    total
}

#[inline(never)]
fn compression(rounds: u16) -> u32 {
    let mut input = [0u8; 96];
    let mut packed = [0u8; 192];
    let mut total = 0u32;
    for turn in 0..rounds {
        for (i, slot) in input.iter_mut().enumerate() {
            *slot = ((i as u16 + turn) / 7 % 13) as u8;
        }
        let (mut read, mut written) = (0, 0);
        while read < input.len() {
            let start = read;
            let b = input[read];
            read += 1;
            while read < input.len() && input[read] == b {
                read += 1;
            }
            packed[written] = (read - start) as u8;
            packed[written + 1] = b;
            written += 2;
        }
        let mut pos = 0;
        for pair in packed[..written].chunks_exact(2) {
            for _ in 0..pair[0] {
                if input[pos] != pair[1] {
                    return u32::MAX;
                }
                total = total.rotate_left(5) ^ u32::from(pair[1]);
                pos += 1;
            }
        }
        if pos != input.len() {
            return u32::MAX;
        }
    }
    total
}

#[inline(never)]
fn graph(rounds: u16) -> u32 {
    let mut total = 0u32;
    let mut queue = [0u8; 64];
    for turn in 0..rounds {
        let mut distance = [u8::MAX; 64];
        let root = (turn as u8) & 63;
        distance[usize::from(root)] = 0;
        queue[0] = root;
        let (mut head, mut tail) = (0, 1);
        while head < tail {
            let v = queue[head];
            head += 1;
            let d = distance[usize::from(v)] + 1;
            for next in [(v + 1) & 63, (v + 13) & 63, (v * 3 + 1) & 63] {
                if distance[usize::from(next)] == u8::MAX {
                    distance[usize::from(next)] = d;
                    queue[tail] = next;
                    tail += 1;
                }
            }
        }
        for &d in &distance {
            total = total.rotate_left(1) ^ u32::from(d);
        }
    }
    total
}

#[inline(never)]
fn interpret(rounds: u16) -> u32 {
    let code = black_box([
        0x13u8, 0x2d, 0x34, 0x47, 0x52, 0x61, 0x71, 0x82, 0x16, 0x5b, 0x43, 0x25, 0x33, 0x60,
    ]);
    let mut slots = [5u16, 14, 100, 31];
    let mut a = 21u16;
    for _ in 0..rounds {
        for &byte in &code {
            let n = u16::from(byte & 15);
            match byte >> 4 {
                1 => a = a.wrapping_add(n),
                2 => a ^= n,
                3 => a = a.wrapping_mul(n),
                4 => a = a.rotate_left(u32::from(n)),
                5 => a = a.wrapping_sub(n),
                6 => slots[usize::from(n & 3)] = a,
                7 => a ^= slots[usize::from(n & 3)],
                _ => a = a.wrapping_add(slots[usize::from(n & 3)]),
            }
        }
    }
    u32::from(a) << 16 | u32::from(slots[1])
}

#[inline(never)]
fn filter(rounds: u16) -> u32 {
    let taps = black_box([3i16, -11, 37, 70, 37, -11, 3]);
    let mut samples = [0i16; 64];
    let mut total = 0u32;
    for t in 0..rounds {
        for (i, v) in samples.iter_mut().enumerate() {
            *v = (i as i16 * 31).wrapping_add(t as i16) % 97 - 48;
        }
        for i in 0..samples.len() - taps.len() + 1 {
            let mut y = 0i32;
            for j in 0..taps.len() {
                y += i32::from(taps[j]) * i32::from(samples[i + j]);
            }
            total = total.rotate_left(3).wrapping_add((y / 128) as u32);
        }
    }
    total
}

#[path = "workload_io.rs"]
mod io;

fn run() {
    io::measure(parse_numbers, 140);
    io::measure(sort_records, 12);
    io::measure(compression, 35);
    io::measure(graph, 25);
    io::measure(interpret, 450);
    io::measure(filter, 18);
}

#[cfg(not(target_pointer_width = "16"))]
fn main() {
    run();
}

#[cfg(target_pointer_width = "16")]
#[unsafe(no_mangle)]
pub fn main16() -> u16 {
    run();
    0
}
