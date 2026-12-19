//! Same arithmetic oracle for explicit overflow checks on and off.
#![cfg_attr(target_pointer_width = "16", no_std, no_main)]

use core::hint::black_box;

#[inline(never)]
fn mix(h: u32, value: u32, overflow: bool) -> u32 {
    h.rotate_left(7).wrapping_add(value) ^ u32::from(overflow)
}

macro_rules! checked {
    ($name:ident, $ty:ty) => {
        #[inline(never)]
        fn $name(x: $ty, y: $ty, mut h: u32) -> u32 {
            for (v, overflow) in [
                x.overflowing_add(y),
                x.overflowing_sub(y),
                x.overflowing_mul(y),
                x.overflowing_add(29),
                x.overflowing_sub(64),
                x.overflowing_mul(3),
            ] {
                h = mix(h, v as u32, overflow);
            }
            // Guaranteed in range. With checks enabled these use MIR
            // overflow tuples whose booleans feed immediate assertions.
            let (a, b) = (x & 7, y & 7);
            let exact = ((a + b) * 3 + 16) - b;
            mix(h, exact as u32, false)
        }
    };
}

checked!(unsigned8, u8);
checked!(signed8, i8);
checked!(unsigned16, u16);
checked!(signed16, i16);
checked!(unsigned32, u32);
checked!(signed32, i32);

#[inline(never)]
fn replace(value: &mut i32, next: i32) {
    *value = next;
}

#[inline(never)]
fn products(x: u32, y: u32, mut h: u32) -> u32 {
    // Sign and zero extension give different high words. The signed
    // interpretation of the *target* alone cannot select MUL or IMUL.
    let (sx, sy) = (i32::from(x as i16), i32::from(y as i16));
    let (ux, uy) = (u32::from(x as u16), u32::from(y as u16));
    let (v, ov) = (ux as i32).overflowing_mul(uy as i32);
    h = mix(h, v as u32, ov);
    let (v, ov) = (sx as u32).overflowing_mul(sy as u32);
    h = mix(h, v, ov);
    let (v, ov) = sx.overflowing_mul(uy as i32);
    h = mix(h, v as u32, ov);
    let (v, ov) = i32::from(x as i8).overflowing_mul(sy);
    h = mix(h, v as u32, ov);
    let (v, ov) = u32::from(x as u8).overflowing_mul(uy);
    h = mix(h, v, ov);
    // A second definition, or a write through an escaped address,
    // invalidates the original bounds on this local.
    let mut changed = sx;
    if y & 1 != 0 {
        changed = x as i32;
    }
    h = mix(h, changed.wrapping_mul(sy) as u32, false);
    let mut aliased = sy;
    if x & 1 != 0 {
        replace(&mut aliased, y as i32);
    }
    mix(h, aliased.wrapping_mul(sx) as u32, false)
}

#[inline(never)]
pub fn exercise() -> [u32; 7] {
    let inputs = black_box([
        0,
        1,
        2,
        7,
        0x7f,
        0x80,
        0xff,
        0x100,
        0x7fff,
        0x8000,
        0x8001,
        0xfffe,
        0xffff,
        0x10000,
        0x7fff_ffff,
        0x8000_0000,
        0xffff_0000,
        0xffff_fffe,
        0xffff_ffffu32,
    ]);
    let mut h = [0u32; 7];
    for x in inputs {
        for &y in &inputs {
            h[0] = unsigned8(x as u8, y as u8, h[0]);
            h[1] = signed8(x as i8, y as i8, h[1]);
            h[2] = unsigned16(x as u16, y as u16, h[2]);
            h[3] = signed16(x as i16, y as i16, h[3]);
            h[4] = unsigned32(x, y, h[4]);
            h[5] = signed32(x as i32, y as i32, h[5]);
            h[6] = products(x, y, h[6]);
            let a = i32::from(x as i16);
            let b = i32::from(y as i16);
            h[6] = mix(h[6], (a * b) as u32, false);
            h[6] = mix(h[6], u32::from(x as u16) * u32::from(y as u16), false);
            h[6] = mix(
                h[6],
                a.wrapping_mul(u32::from(y as u16) as i32) as u32,
                false,
            );
        }
    }
    h
}

#[cfg(target_pointer_width = "16")]
#[unsafe(no_mangle)]
pub fn main16() -> u16 {
    unsafe extern "Rust" {
        fn putch(c: u16) -> u16;
        fn rust16_psp_seg() -> u16;
        fn rust16_far_peek8(seg: u16, off: u16) -> u8;
    }
    let psp = unsafe { rust16_psp_seg() };
    let len = u16::from(unsafe { rust16_far_peek8(psp, 0x80) });
    if len != 0 {
        let key = unsafe { rust16_far_peek8(psp, 0x80 + len) };
        unsafe { putch(u16::from(key)) };
        let result = match key {
            b'A' => (black_box(i16::MAX) + black_box(1)) as u32,
            b'B' => black_box(0u32) - 1,
            b'C' => (black_box(-128i8) * black_box(-1)) as u32,
            b'D' => black_box(u32::MAX) + black_box(1),
            b'E' => (black_box(u16::MAX) * 2) as u32,
            b'F' => (black_box(i32::MIN) - black_box(1)) as u32,
            b'G' => (i32::from(black_box(u16::MAX)) * i32::from(black_box(u16::MAX))) as u32,
            b'H' => (black_box(-1i16) as u32) * (black_box(-1i16) as u32),
            _ => return 7,
        };
        black_box(result);
        unsafe { putch(b'!' as u16) };
    } else {
        for x in exercise() {
            for j in (0..8).rev() {
                let v = ((x >> (j * 4)) & 15) as u16;
                unsafe { putch(if v < 10 { 48 + v } else { 55 + v }) };
            }
            unsafe { putch(32) };
        }
    }
    0
}

#[cfg(target_pointer_width = "16")]
#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    unsafe { core::arch::asm!("mov ax, 4c65h", "int 21h", options(noreturn)) }
}
