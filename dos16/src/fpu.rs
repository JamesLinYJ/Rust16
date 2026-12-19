//! Runtime-dispatched x87 hardware FPU fast math helpers with bit-exact
//! IEEE-754 software fallbacks.
//!
//! - In **32-bit protected mode (`PM32`, `i386-unknown-dos` with `-x87`)**, functions in
//!   this module check [`crate::raw::has_x87`] at runtime and execute native
//!   80387 inline `asm!` when hardware x87 is present (using exception-masked
//!   precision-controlled CW `0x007F` for `f32` and `0x027F` for `f64`), falling
//!   back cleanly to software IEEE-754 math on bare 386SX/DX CPUs without an FPU.
//! - In **16-bit real mode (`RM16`)**, standard `+`, `-`, `*`, `/` operators are
//!   already auto-accelerated on 8087/287/387 by `rust16`'s backend runtime, so
//!   these helpers delegate directly while providing a bit-exact `#![no_std]`
//!   [`f32_sqrt`] and [`f64_sqrt`].

#[cfg(all(target_pointer_width = "32", target_arch = "x86", target_os = "none"))]
use crate::raw;

/// Exact integer square root `floor(sqrt(n))` for `u64` (pure shift-subtract, no division).
#[inline]
const fn isqrt_u64(n: u64) -> u64 {
    let mut rem = n;
    let mut root = 0u64;
    let mut bit = 1u64 << 62;
    while bit > rem {
        bit >>= 2;
    }
    while bit != 0 {
        if rem >= root + bit {
            rem -= root + bit;
            root = (root >> 1) + bit;
        } else {
            root >>= 1;
        }
        bit >>= 2;
    }
    root
}

/// Exact integer square root `floor(sqrt(n))` for `u128` (pure shift-subtract, no division).
#[inline]
const fn isqrt_u128(n: u128) -> u128 {
    let mut rem = n;
    let mut root = 0u128;
    let mut bit = 1u128 << 126;
    while bit > rem {
        bit >>= 2;
    }
    while bit != 0 {
        if rem >= root + bit {
            rem -= root + bit;
            root = (root >> 1) + bit;
        } else {
            root >>= 1;
        }
        bit >>= 2;
    }
    root
}

/// Bit-exact IEEE-754 round-to-nearest-even software `f32` square root (`no_std`).
pub fn soft_sqrt_f32(x: f32) -> f32 {
    let bits = x.to_bits();
    let sign = bits >> 31;
    let exp = (bits >> 23) & 0xFF;
    let frac = bits & 0x007F_FFFF;

    if exp == 0xFF {
        if frac != 0 || sign == 0 {
            return x; // NaN or +inf
        }
        return f32::NAN; // -inf
    }
    if exp == 0 && frac == 0 {
        return x; // +0.0 or -0.0
    }
    if sign != 0 {
        return f32::NAN;
    }

    let (mut e, mut m): (i32, u32) = if exp == 0 {
        let mut m = frac;
        let mut e = -126i32;
        while (m & (1u32 << 23)) == 0 {
            m <<= 1;
            e -= 1;
        }
        (e, m)
    } else {
        ((exp as i32) - 127, (1u32 << 23) | frac)
    };

    if (e & 1) != 0 {
        m <<= 1;
        e -= 1;
    }
    let out_exp = ((e >> 1) + 127) as u32;
    let q = isqrt_u64((m as u64) << 25);
    let sig = ((q >> 1) + (q & 1)) as u32;
    f32::from_bits((out_exp << 23) | (sig & 0x007F_FFFF))
}

/// Bit-exact IEEE-754 round-to-nearest-even software `f64` square root (`no_std`).
pub fn soft_sqrt_f64(x: f64) -> f64 {
    let bits = x.to_bits();
    let sign = bits >> 63;
    let exp = (bits >> 52) & 0x7FF;
    let frac = bits & 0x000F_FFFF_FFFF_FFFF;

    if exp == 0x7FF {
        if frac != 0 || sign == 0 {
            return x; // NaN or +inf
        }
        return f64::NAN; // -inf
    }
    if exp == 0 && frac == 0 {
        return x; // +0.0 or -0.0
    }
    if sign != 0 {
        return f64::NAN;
    }

    let (mut e, mut m): (i32, u64) = if exp == 0 {
        let mut m = frac;
        let mut e = -1022i32;
        while (m & (1u64 << 52)) == 0 {
            m <<= 1;
            e -= 1;
        }
        (e, m)
    } else {
        ((exp as i32) - 1023, (1u64 << 52) | frac)
    };

    if (e & 1) != 0 {
        m <<= 1;
        e -= 1;
    }
    let out_exp = ((e >> 1) + 1023) as u64;
    let q = isqrt_u128((m as u128) << 54);
    let sig = ((q >> 1) + (q & 1)) as u64;
    f64::from_bits((out_exp << 52) | (sig & 0x000F_FFFF_FFFF_FFFF))
}

#[cfg(all(target_pointer_width = "32", target_arch = "x86", target_os = "none"))]
mod x87 {
    const CW_F32: [u16; 2] = [0x007F, 0x037F];
    const CW_F64: [u16; 2] = [0x027F, 0x037F];

    #[inline]
    pub unsafe fn f32_add(a: f32, b: f32) -> f32 {
        let mut out = 0.0f32;
        unsafe {
            core::arch::asm!(
                "fldcw word ptr [{cw}]",
                "fld dword ptr [{a}]",
                "fadd dword ptr [{b}]",
                "fstp dword ptr [{out}]",
                "fldcw word ptr [{cw} + 2]",
                cw = in(reg) CW_F32.as_ptr(),
                a = in(reg) &a,
                b = in(reg) &b,
                out = in(reg) &mut out,
                options(nostack, preserves_flags),
            );
        }
        out
    }

    #[inline]
    pub unsafe fn f32_sub(a: f32, b: f32) -> f32 {
        let mut out = 0.0f32;
        unsafe {
            core::arch::asm!(
                "fldcw word ptr [{cw}]",
                "fld dword ptr [{a}]",
                "fsub dword ptr [{b}]",
                "fstp dword ptr [{out}]",
                "fldcw word ptr [{cw} + 2]",
                cw = in(reg) CW_F32.as_ptr(),
                a = in(reg) &a,
                b = in(reg) &b,
                out = in(reg) &mut out,
                options(nostack, preserves_flags),
            );
        }
        out
    }

    #[inline]
    pub unsafe fn f32_mul(a: f32, b: f32) -> f32 {
        let mut out = 0.0f32;
        unsafe {
            core::arch::asm!(
                "fldcw word ptr [{cw}]",
                "fld dword ptr [{a}]",
                "fmul dword ptr [{b}]",
                "fstp dword ptr [{out}]",
                "fldcw word ptr [{cw} + 2]",
                cw = in(reg) CW_F32.as_ptr(),
                a = in(reg) &a,
                b = in(reg) &b,
                out = in(reg) &mut out,
                options(nostack, preserves_flags),
            );
        }
        out
    }

    #[inline]
    pub unsafe fn f32_div(a: f32, b: f32) -> f32 {
        let mut out = 0.0f32;
        unsafe {
            core::arch::asm!(
                "fldcw word ptr [{cw}]",
                "fld dword ptr [{a}]",
                "fdiv dword ptr [{b}]",
                "fstp dword ptr [{out}]",
                "fldcw word ptr [{cw} + 2]",
                cw = in(reg) CW_F32.as_ptr(),
                a = in(reg) &a,
                b = in(reg) &b,
                out = in(reg) &mut out,
                options(nostack, preserves_flags),
            );
        }
        out
    }

    #[inline]
    pub unsafe fn f32_sqrt(a: f32) -> f32 {
        let mut out = 0.0f32;
        unsafe {
            core::arch::asm!(
                "fldcw word ptr [{cw}]",
                "fld dword ptr [{a}]",
                "fsqrt",
                "fstp dword ptr [{out}]",
                "fldcw word ptr [{cw} + 2]",
                cw = in(reg) CW_F32.as_ptr(),
                a = in(reg) &a,
                out = in(reg) &mut out,
                options(nostack, preserves_flags),
            );
        }
        out
    }

    #[inline]
    pub unsafe fn f64_add(a: f64, b: f64) -> f64 {
        let mut out = 0.0f64;
        unsafe {
            core::arch::asm!(
                "fldcw word ptr [{cw}]",
                "fld qword ptr [{a}]",
                "fadd qword ptr [{b}]",
                "fstp qword ptr [{out}]",
                "fldcw word ptr [{cw} + 2]",
                cw = in(reg) CW_F64.as_ptr(),
                a = in(reg) &a,
                b = in(reg) &b,
                out = in(reg) &mut out,
                options(nostack, preserves_flags),
            );
        }
        out
    }

    #[inline]
    pub unsafe fn f64_sub(a: f64, b: f64) -> f64 {
        let mut out = 0.0f64;
        unsafe {
            core::arch::asm!(
                "fldcw word ptr [{cw}]",
                "fld qword ptr [{a}]",
                "fsub qword ptr [{b}]",
                "fstp qword ptr [{out}]",
                "fldcw word ptr [{cw} + 2]",
                cw = in(reg) CW_F64.as_ptr(),
                a = in(reg) &a,
                b = in(reg) &b,
                out = in(reg) &mut out,
                options(nostack, preserves_flags),
            );
        }
        out
    }

    #[inline]
    pub unsafe fn f64_mul(a: f64, b: f64) -> f64 {
        let mut out = 0.0f64;
        unsafe {
            core::arch::asm!(
                "fldcw word ptr [{cw}]",
                "fld qword ptr [{a}]",
                "fmul qword ptr [{b}]",
                "fstp qword ptr [{out}]",
                "fldcw word ptr [{cw} + 2]",
                cw = in(reg) CW_F64.as_ptr(),
                a = in(reg) &a,
                b = in(reg) &b,
                out = in(reg) &mut out,
                options(nostack, preserves_flags),
            );
        }
        out
    }

    #[inline]
    pub unsafe fn f64_div(a: f64, b: f64) -> f64 {
        let mut out = 0.0f64;
        unsafe {
            core::arch::asm!(
                "fldcw word ptr [{cw}]",
                "fld qword ptr [{a}]",
                "fdiv qword ptr [{b}]",
                "fstp qword ptr [{out}]",
                "fldcw word ptr [{cw} + 2]",
                cw = in(reg) CW_F64.as_ptr(),
                a = in(reg) &a,
                b = in(reg) &b,
                out = in(reg) &mut out,
                options(nostack, preserves_flags),
            );
        }
        out
    }

    #[inline]
    pub unsafe fn f64_sqrt(a: f64) -> f64 {
        let mut out = 0.0f64;
        unsafe {
            core::arch::asm!(
                "fldcw word ptr [{cw}]",
                "fld qword ptr [{a}]",
                "fsqrt",
                "fstp qword ptr [{out}]",
                "fldcw word ptr [{cw} + 2]",
                cw = in(reg) CW_F64.as_ptr(),
                a = in(reg) &a,
                out = in(reg) &mut out,
                options(nostack, preserves_flags),
            );
        }
        out
    }
}

/// Hardware-accelerated (when x87 is present) single-precision addition `a + b`.
#[inline]
pub fn f32_add(a: f32, b: f32) -> f32 {
    #[cfg(all(target_pointer_width = "32", target_arch = "x86", target_os = "none"))]
    if raw::has_x87() {
        return unsafe { x87::f32_add(a, b) };
    }
    a + b
}

/// Hardware-accelerated (when x87 is present) single-precision subtraction `a - b`.
#[inline]
pub fn f32_sub(a: f32, b: f32) -> f32 {
    #[cfg(all(target_pointer_width = "32", target_arch = "x86", target_os = "none"))]
    if raw::has_x87() {
        return unsafe { x87::f32_sub(a, b) };
    }
    a - b
}

/// Hardware-accelerated (when x87 is present) single-precision multiplication `a * b`.
#[inline]
pub fn f32_mul(a: f32, b: f32) -> f32 {
    #[cfg(all(target_pointer_width = "32", target_arch = "x86", target_os = "none"))]
    if raw::has_x87() {
        let out = unsafe { x87::f32_mul(a, b) };
        // Guard against x87 extended-exponent double rounding at the subnormal/min-normal boundary.
        let exp = out.to_bits() & 0x7F80_0000;
        if exp > 0x0080_0000 {
            return out;
        }
    }
    a * b
}

/// Hardware-accelerated (when x87 is present) single-precision division `a / b`.
#[inline]
pub fn f32_div(a: f32, b: f32) -> f32 {
    #[cfg(all(target_pointer_width = "32", target_arch = "x86", target_os = "none"))]
    if raw::has_x87() {
        let out = unsafe { x87::f32_div(a, b) };
        let exp = out.to_bits() & 0x7F80_0000;
        if exp > 0x0080_0000 {
            return out;
        }
    }
    a / b
}

/// Hardware-accelerated (when x87 is present) single-precision square root `sqrt(a)`.
#[inline]
pub fn f32_sqrt(a: f32) -> f32 {
    #[cfg(all(target_pointer_width = "32", target_arch = "x86", target_os = "none"))]
    if raw::has_x87() {
        return unsafe { x87::f32_sqrt(a) };
    }
    soft_sqrt_f32(a)
}

/// Hardware-accelerated (when x87 is present) double-precision addition `a + b`.
#[inline]
pub fn f64_add(a: f64, b: f64) -> f64 {
    #[cfg(all(target_pointer_width = "32", target_arch = "x86", target_os = "none"))]
    if raw::has_x87() {
        return unsafe { x87::f64_add(a, b) };
    }
    a + b
}

/// Hardware-accelerated (when x87 is present) double-precision subtraction `a - b`.
#[inline]
pub fn f64_sub(a: f64, b: f64) -> f64 {
    #[cfg(all(target_pointer_width = "32", target_arch = "x86", target_os = "none"))]
    if raw::has_x87() {
        return unsafe { x87::f64_sub(a, b) };
    }
    a - b
}

/// Hardware-accelerated (when x87 is present) double-precision multiplication `a * b`.
#[inline]
pub fn f64_mul(a: f64, b: f64) -> f64 {
    #[cfg(all(target_pointer_width = "32", target_arch = "x86", target_os = "none"))]
    if raw::has_x87() {
        let out = unsafe { x87::f64_mul(a, b) };
        let exp = out.to_bits() & 0x7FF0_0000_0000_0000;
        if exp > 0x0010_0000_0000_0000 {
            return out;
        }
    }
    a * b
}

/// Hardware-accelerated (when x87 is present) double-precision division `a / b`.
#[inline]
pub fn f64_div(a: f64, b: f64) -> f64 {
    #[cfg(all(target_pointer_width = "32", target_arch = "x86", target_os = "none"))]
    if raw::has_x87() {
        let out = unsafe { x87::f64_div(a, b) };
        let exp = out.to_bits() & 0x7FF0_0000_0000_0000;
        if exp > 0x0010_0000_0000_0000 {
            return out;
        }
    }
    a / b
}

/// Hardware-accelerated (when x87 is present) double-precision square root `sqrt(a)`.
#[inline]
pub fn f64_sqrt(a: f64) -> f64 {
    #[cfg(all(target_pointer_width = "32", target_arch = "x86", target_os = "none"))]
    if raw::has_x87() {
        return unsafe { x87::f64_sqrt(a) };
    }
    soft_sqrt_f64(a)
}
