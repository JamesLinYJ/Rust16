//! Full-Rust verification fixture: IEEE-754 `f32`/`f64` softfloat arithmetic,
//! negation (-0.0 sign bit), NaN/Inf comparisons, Float<->Int & Float<->Float casts,
//! float methods/intrinsics, and `core::fmt` float formatting.
#![no_std]
#![no_main]

use core::cmp::Ordering;
use core::fmt::{self, Write};
use core::hint::black_box;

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
    write_bytes(b"FLOAT FAIL ");
    unsafe {
        if code >= 10 {
            putch(48 + (code / 10) % 10);
        }
        putch(48 + code % 10);
    }
    write_bytes(b"\r\n");
    code
}

struct BufWriter {
    buf: [u8; 256],
    len: usize,
}

impl BufWriter {
    const fn new() -> Self {
        Self {
            buf: [0u8; 256],
            len: 0,
        }
    }
    fn as_bytes(&self) -> &[u8] {
        &self.buf[..self.len]
    }
}

impl Write for BufWriter {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let b = s.as_bytes();
        if self.len + b.len() > self.buf.len() {
            return Err(fmt::Error);
        }
        self.buf[self.len..self.len + b.len()].copy_from_slice(b);
        self.len += b.len();
        Ok(())
    }
}

#[inline(never)]
fn test_f32_arith_and_neg() -> bool {
    let a = black_box(1.5f32);
    let b = black_box(2.25f32);
    let add = a + b == 3.75f32;
    let sub = black_box(10.0f32) - black_box(3.5f32) == 6.5f32;
    let mul = black_box(3.5f32) * black_box(4.0f32) == 14.0f32;
    let div = black_box(15.0f32) / black_box(4.0f32) == 3.75f32;
    let rem = black_box(7.5f32) % black_box(2.0f32) == 1.5f32;
    let nz = -black_box(0.0f32);
    let neg_ok = (-black_box(3.5f32)) == -3.5f32
        && (-black_box(-7.25f32)) == 7.25f32
        && nz.to_bits() == 0x8000_0000
        && nz == 0.0f32;
    add && sub && mul && div && rem && neg_ok
}

#[inline(never)]
fn test_f64_arith_and_neg() -> bool {
    let a = black_box(100.125f64);
    let b = black_box(23.375f64);
    let add = a + b == 123.5f64;
    let sub = a - b == 76.75f64;
    let mul = black_box(-12.5f64) * black_box(8.5f64) == -106.25f64;
    let div = black_box(355.0f64) / black_box(4.0f64) == 88.75f64;
    let rem = black_box(11.75f64) % black_box(3.0f64) == 2.75f64;
    let nz = -black_box(0.0f64);
    let neg_ok =
        (-black_box(42.5f64)) == -42.5f64 && nz.to_bits() == 0x8000_0000_0000_0000 && nz == 0.0f64;
    add && sub && mul && div && rem && neg_ok
}

#[inline(never)]
fn test_nan_inf_cmp() -> bool {
    let nan32 = black_box(f32::NAN);
    let nan64 = black_box(f64::NAN);
    let inf32 = black_box(1.0f32) / black_box(0.0f32);
    let ninf64 = black_box(-1.0f64) / black_box(0.0f64);

    let nan32_ok = !(nan32 == nan32)
        && (nan32 != nan32)
        && !(nan32 < 0.0)
        && !(nan32 <= 0.0)
        && !(nan32 > 0.0)
        && !(nan32 >= 0.0)
        && nan32.is_nan();
    let nan64_ok = !(nan64 == nan64)
        && (nan64 != nan64)
        && !(nan64 < 1.0)
        && !(nan64 > -1.0)
        && nan64.is_nan();
    let inf_ok = inf32.is_infinite()
        && inf32 > black_box(1e30f32)
        && ninf64.is_infinite()
        && ninf64 < black_box(-1e100f64)
        && (black_box(-0.0f64).total_cmp(&black_box(0.0f64)) == Ordering::Less)
        && (black_box(-2.5f32) < black_box(-1.5f32))
        && (black_box(-2.5f64) < black_box(1.5f64));
    nan32_ok && nan64_ok && inf_ok
}

#[inline(never)]
fn test_casts() -> bool {
    let f2i = (black_box(42.75f32) as u16) == 42
        && (black_box(-42.75f32) as i16) == -42
        && (black_box(-123456.9f64) as i32) == -123456
        && (black_box(987654.25f64) as u32) == 987654
        && (black_box(1_000_000_000_000.0f64) as u64) == 1_000_000_000_000
        && (black_box(-1_000_000_000_000.0f64) as i64) == -1_000_000_000_000
        && (black_box(f32::NAN) as i32) == 0
        && (black_box(f64::NAN) as u16) == 0
        && (black_box(1e30f64) as i16) == i16::MAX
        && (black_box(-1e30f64) as u16) == 0;

    let i2f = (black_box(-42i8) as f32) == -42.0f32
        && (black_box(60_000u16) as f32) == 60_000.0f32
        && (black_box(-1_000_000i32) as f64) == -1_000_000.0f64
        && (black_box(1_000_000_000_000u64) as f64) == 1_000_000_000_000.0f64;

    let f2f = (black_box(3.5f32) as f64) == 3.5f64
        && (black_box(-12.25f64) as f32) == -12.25f32
        && (black_box(f32::NAN) as f64).is_nan();

    f2i && i2f && f2f
}

#[inline(never)]
fn test_intrinsics_and_methods() -> bool {
    let abs_ok = black_box(-3.25f32).abs() == 3.25f32 && black_box(-99.5f64).abs() == 99.5f64;
    let copy_ok = black_box(3.25f32).copysign(black_box(-1.0)) == -3.25f32
        && black_box(-7.5f64).copysign(black_box(1.0)) == 7.5f64;
    let minmax_ok = black_box(2.0f32).min(black_box(5.0)) == 2.0f32
        && black_box(2.0f32).max(black_box(5.0)) == 5.0f32
        && black_box(f32::NAN).min(black_box(5.0)) == 5.0f32
        && black_box(-3.0f64).min(black_box(4.0)) == -3.0f64
        && black_box(-3.0f64).max(black_box(4.0)) == 4.0f64;
    let bits_ok = f32::from_bits(black_box(0x4049_0fdb)).to_bits() == 0x4049_0fdb
        && f64::from_bits(black_box(0x4009_21fb_5444_2d18)).to_bits() == 0x4009_21fb_5444_2d18;
    abs_ok && copy_ok && minmax_ok && bits_ok
}

#[inline(never)]
fn test_fmt_float() -> bool {
    let mut w = BufWriter::new();
    let res = write!(
        w,
        "f32={:.2} f64={:.4} neg={} inf={} nan={}",
        black_box(3.25f32),
        black_box(-12.125f64),
        black_box(-0.0f64),
        black_box(f64::INFINITY),
        black_box(f64::NAN),
    );
    if res.is_err() {
        return false;
    }
    write_bytes(w.as_bytes());
    write_bytes(b"\r\n");
    w.as_bytes() == b"f32=3.25 f64=-12.1250 neg=-0 inf=inf nan=NaN"
}

#[unsafe(no_mangle)]
pub fn main16() -> u16 {
    if !test_f32_arith_and_neg() {
        return fail(1);
    }
    if !test_f64_arith_and_neg() {
        return fail(2);
    }
    if !test_nan_inf_cmp() {
        return fail(3);
    }
    if !test_casts() {
        return fail(4);
    }
    if !test_intrinsics_and_methods() {
        return fail(5);
    }
    if !test_fmt_float() {
        return fail(6);
    }
    write_bytes(b"FLOAT PASS\r\n");
    0
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    write_bytes(b"FLOAT PANIC\r\n");
    loop {}
}
