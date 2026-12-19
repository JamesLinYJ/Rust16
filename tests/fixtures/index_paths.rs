//! Indexing through stack arrays, borrowed slices and thin pointers.
//! Mix byte, word, three-byte and dword strides with nested row indices.
#![cfg_attr(target_pointer_width = "16", no_std, no_main)]

#[path = "workload_io.rs"]
mod io;
use core::hint::black_box;

#[inline(never)]
fn scatter(words: &mut [u16; 128], seed: u16) -> u32 {
    let mut state = u32::from(seed);
    for i in 0..256u16 {
        let j = usize::from(i.wrapping_mul(seed) & 127);
        let k = 127 - j;
        words[j] = words[k].wrapping_add(i) ^ (state as u16);
        state = state.rotate_left(3) ^ u32::from(words[j]);
    }
    state
}

#[inline(never)]
fn triplets(p: *mut [u8; 3], bias: u16) -> u32 {
    let mut sum = 0u32;
    for i in 0..128u16 {
        let a = usize::from((i ^ bias) & 63);
        let b = 63 - a;
        // The caller supplies a live array with 64 elements. Both indices
        // are in 0..64, including the negative offsets from its last element.
        unsafe {
            let from = p.add(63).offset(-(a as isize));
            let to = p.add(a);
            (*to)[0] = (*from)[1] ^ i as u8;
            (*to)[1] = (*to)[0].wrapping_add((*from)[2]);
            (*to)[2] = (*p.add(b))[0] ^ bias as u8;
            sum = sum
                .rotate_left(5)
                .wrapping_add(u32::from((*to)[2]) + u32::from((*to)[1]));
        }
    }
    sum
}

#[inline(never)]
fn update(rows: &mut [[u32; 4]; 8], bytes: &mut [u8], seed: u16) -> u32 {
    let mut n = u32::from(seed);
    for i in 0..128u16 {
        let row = usize::from(i & 7);
        let col = usize::from((i >> 3) & 3);
        let x = usize::from((i ^ seed) & 127);
        n = n.rotate_left(2) ^ rows[row][col] ^ u32::from(bytes[x]);
        rows[row][col] = n.wrapping_add(u32::from(i));
        bytes[127 - x] = n as u8;
    }
    n
}

#[inline(never)]
fn exercise(rounds: u16) -> u32 {
    let mut words = [0xbeefu16; 128];
    let mut pixels = [[1u8, 5, 8]; 64];
    let mut rows = [[0x1357_9bdf; 4]; 8];
    let mut bytes = [73u8; 128];
    let mut total = 0u32;
    for i in 0..rounds {
        let k = i.wrapping_mul(273) | 1;
        total = total.wrapping_add(scatter(black_box(&mut words), k));
        total ^= triplets(black_box(pixels.as_mut_ptr()), k);
        total = total.wrapping_add(update(&mut rows, &mut bytes, k));
        let j = usize::from((total as u16) & 127);
        total ^= u32::from(words[j]) | (u32::from(bytes[j]) << 20);
    }
    total
}

fn run() {
    io::measure(exercise, 6);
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
