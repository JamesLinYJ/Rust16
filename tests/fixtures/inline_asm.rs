//! Full-Rust verification fixture: 16-bit real-mode `core::arch::asm!`
//! (`in`, `out`, `inout`, `lateout`, `const`, `sym`, local numeric labels,
//! real DOS `INT 21h/30h` syscall, and `att_syntax`).
#![no_std]
#![no_main]

use core::arch::asm;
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
    write_bytes(b"ASM FAIL ");
    unsafe {
        putch(48 + (code % 10));
    }
    write_bytes(b"\r\n");
    code
}

#[unsafe(no_mangle)]
static ASM_STATIC_VAL: u16 = 0x1234;

#[inline(never)]
fn asm_add_const(x: u16) -> u16 {
    let mut v = x;
    unsafe {
        asm!(
            "add {0}, {1}",
            inout(reg) v,
            const 42u16,
            options(pure, nomem, nostack),
        );
    }
    v
}

#[inline(never)]
fn asm_loop_sum(n: u16) -> u16 {
    let out: u16;
    unsafe {
        asm!(
            "xor ax, ax",
            "2:",
            "add ax, cx",
            "dec cx",
            "jnz 2b",
            inout("cx") n => _,
            lateout("ax") out,
            options(nomem, nostack),
        );
    }
    out
}

#[inline(never)]
fn asm_read_sym() -> u16 {
    let out: u16;
    unsafe {
        asm!(
            "mov ax, [{sym_val}]",
            sym_val = sym ASM_STATIC_VAL,
            out("ax") out,
            options(readonly, nostack),
        );
    }
    out
}

#[inline(never)]
fn asm_dos_version() -> (u8, u8) {
    let ver: u16;
    unsafe {
        asm!(
            "mov ah, 0x30",
            "int 0x21",
            out("ax") ver,
            out("bx") _,
            out("cx") _,
            options(nostack),
        );
    }
    ((ver & 0xff) as u8, (ver >> 8) as u8)
}

#[inline(never)]
fn asm_att_xor(a: u16, b: u16) -> u16 {
    let mut v = a;
    unsafe {
        asm!(
            "xorw {1}, {0}",
            inout(reg) v,
            in(reg) b,
            options(pure, nomem, nostack, att_syntax),
        );
    }
    v
}

#[unsafe(no_mangle)]
pub fn main16() -> u16 {
    if asm_add_const(black_box(100)) != 142 {
        return fail(1);
    }
    // 1 + 2 + ... + 12 = 78
    if asm_loop_sum(black_box(12)) != 78 {
        return fail(2);
    }
    if asm_read_sym() != 0x1234 {
        return fail(3);
    }
    let (maj, _min) = asm_dos_version();
    if maj < 2 {
        return fail(4);
    }
    if asm_att_xor(black_box(0x55aa), black_box(0x0ff0)) != 0x5a5a {
        return fail(5);
    }
    write_bytes(b"ASM PASS\r\n");
    0
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    write_bytes(b"ASM PANIC\r\n");
    loop {}
}
