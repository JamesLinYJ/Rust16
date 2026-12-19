//! Full-Rust verification fixture: `global_asm!`, `#[unsafe(naked)] naked_asm!`,
//! and `core::arch::asm!` `label { ... }` block operands across 8086/286/386.
#![no_std]
#![no_main]

use core::arch::{asm, global_asm, naked_asm};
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
    write_bytes(b"ASM_ADV FAIL ");
    unsafe {
        putch(48 + (code % 10));
    }
    write_bytes(b"\r\n");
    code
}

global_asm!(
    ".globl global_triple",
    "global_triple:",
    "push bp",
    "mov bp, sp",
    "mov ax, [bp + 6]",
    "mov dx, ax",
    "add ax, ax",
    "add ax, dx",
    "pop bp",
    "retf",
);

unsafe extern "C" {
    fn global_triple(x: u16) -> u16;
}

#[unsafe(naked)]
unsafe extern "C" fn naked_add5(x: u16) -> u16 {
    naked_asm!(
        "push bp",
        "mov bp, sp",
        "mov ax, [bp + 6]",
        "add ax, 5",
        "pop bp",
        "retf",
    )
}

#[inline(never)]
fn asm_label_branch(val: u16) -> u16 {
    let mut hit = 0u16;
    unsafe {
        asm!(
            "cmp {x}, 42",
            "je {target}",
            x = in(reg) val,
            target = label {
                hit = 99;
            },
        );
    }
    hit
}

#[unsafe(no_mangle)]
pub fn main16() -> u16 {
    let t = unsafe { global_triple(black_box(14)) };
    if t != 42 {
        return fail(1);
    }
    let n = unsafe { naked_add5(black_box(37)) };
    if n != 42 {
        return fail(2);
    }
    if asm_label_branch(black_box(42)) != 99 {
        return fail(3);
    }
    if asm_label_branch(black_box(41)) != 0 {
        return fail(4);
    }
    write_bytes(b"ASM ADV PASS\r\n");
    0
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    write_bytes(b"ASM ADV PANIC\r\n");
    loop {}
}
