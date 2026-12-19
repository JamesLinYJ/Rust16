//! Deterministic Stage 2 performance benchmark for `rust16` covering 4 tight kernels
//! with exact checksums and BIOS tick (`INT 1Ah/00h`, 18.2 Hz) measurements:
//!   (a) 16-bit Sieve of Eratosthenes
//!   (b) 32-bit integer arithmetic & shift loop
//!   (c) `f32` Mandelbrot inner loop
//!   (d) `f64` dot-product loop
#![no_std]
#![no_main]

use core::arch::asm;
use core::fmt::{self, Write};
use core::hint::black_box;

unsafe extern "Rust" {
    fn putch(c: u16) -> u16;
}

struct Console;

impl Write for Console {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        for &b in s.as_bytes() {
            unsafe {
                if b == b'\n' {
                    putch(u16::from(b'\r'));
                }
                putch(u16::from(b));
            }
        }
        Ok(())
    }
}

#[inline(never)]
fn bios_ticks() -> u32 {
    let hi: u16;
    let lo: u16;
    unsafe {
        asm!(
            "xor ah, ah",
            "int 0x1a",
            out("ax") _,
            out("cx") hi,
            out("dx") lo,
            options(nomem, nostack),
        );
    }
    (u32::from(hi) << 16) | u32::from(lo)
}

#[inline(never)]
fn bench_sieve16(rounds: u16) -> u32 {
    const LIMIT: usize = 2000;
    let mut is_comp = [0u8; LIMIT + 1];
    let mut checksum = 0u32;
    let mut r = 0u16;
    while r < rounds {
        is_comp.fill(0);
        let mut p = 2usize;
        while p * p <= LIMIT {
            if is_comp[p] == 0 {
                let mut m = p * p;
                while m <= LIMIT {
                    is_comp[m] = 1;
                    m += p;
                }
            }
            p += 1;
        }
        let mut count = 0u32;
        let mut sum = 0u32;
        let mut i = 2usize;
        while i <= LIMIT {
            if is_comp[i] == 0 {
                count += 1;
                sum += i as u32;
            }
            i += 1;
        }
        checksum = checksum.wrapping_add(count ^ sum);
        r += 1;
    }
    checksum
}

#[inline(never)]
fn bench_int32(iters: u32) -> u32 {
    let mut s: u32 = 0x1234_5678;
    let mut acc: u32 = 0x9e37_79b9;
    let mut i = 0u32;
    while i < iters {
        s ^= s << 13;
        s ^= s >> 17;
        s ^= s << 5;
        acc = acc.wrapping_add(s.wrapping_mul(3) ^ (s >> 8) ^ (i << 1));
        i += 1;
    }
    acc ^ s
}

#[inline(never)]
fn bench_mandel_f32(w: u16, h: u16, max_iter: u16) -> u32 {
    let mut total = 0u32;
    let inv_w = 3.0f32 / (w as f32);
    let inv_h = 2.2f32 / (h as f32);
    let mut py = 0u16;
    while py < h {
        let cy = -1.1f32 + (py as f32) * inv_h;
        let mut px = 0u16;
        while px < w {
            let cx = -2.0f32 + (px as f32) * inv_w;
            let mut zr = 0.0f32;
            let mut zi = 0.0f32;
            let mut it = 0u16;
            while it < max_iter {
                let zr2 = zr * zr;
                let zi2 = zi * zi;
                if zr2 + zi2 > 4.0f32 {
                    break;
                }
                zi = (zr + zr) * zi + cy;
                zr = zr2 - zi2 + cx;
                it += 1;
            }
            total = total.wrapping_add(u32::from(it));
            px += 1;
        }
        py += 1;
    }
    total
}

#[inline(never)]
fn bench_dot_f64(rounds: u16) -> u64 {
    let mut a = [0.0f64; 32];
    let mut b = [0.0f64; 32];
    let mut i = 0usize;
    while i < 32 {
        a[i] = ((i as i32) - 16) as f64 * 0.25 + 1.125;
        b[i] = ((31 - i) as f64) * 0.125 - 0.5;
        i += 1;
    }
    let mut acc = 0.0f64;
    let mut r = 0u16;
    while r < rounds {
        let mut sum = 0.0f64;
        let mut k = 0usize;
        while k < 32 {
            sum = sum + a[k] * b[k];
            k += 1;
        }
        acc = acc + sum;
        r += 1;
    }
    acc.to_bits()
}

#[unsafe(no_mangle)]
pub fn main16() -> u16 {
    let mut out = Console;

    let t0 = bios_ticks();
    let c_sieve = bench_sieve16(black_box(40));
    let dt_sieve = bios_ticks().wrapping_sub(t0);

    let t1 = bios_ticks();
    let c_i32 = bench_int32(black_box(20_000));
    let dt_i32 = bios_ticks().wrapping_sub(t1);

    let t2 = bios_ticks();
    let c_f32 = bench_mandel_f32(black_box(48), black_box(16), black_box(24));
    let dt_f32 = bios_ticks().wrapping_sub(t2);

    let t3 = bios_ticks();
    let c_f64 = bench_dot_f64(black_box(100));
    let dt_f64 = bios_ticks().wrapping_sub(t3);

    let _ = writeln!(
        out,
        "sieve16:  checksum=0x{:08x} ticks={}",
        c_sieve, dt_sieve
    );
    let _ = writeln!(out, "int32:    checksum=0x{:08x} ticks={}", c_i32, dt_i32);
    let _ = writeln!(out, "mandel32: checksum=0x{:08x} ticks={}", c_f32, dt_f32);
    let _ = writeln!(out, "dot64:    checksum=0x{:016x} ticks={}", c_f64, dt_f64);
    let _ = writeln!(
        out,
        "BENCH DONE total_ticks={}",
        dt_sieve + dt_i32 + dt_f32 + dt_f64
    );
    0
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    let mut out = Console;
    let _ = writeln!(out, "BENCH PANIC");
    loop {}
}
