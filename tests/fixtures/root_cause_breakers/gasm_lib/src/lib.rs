#![no_std]

use core::arch::global_asm;

#[unsafe(no_mangle)]
pub static mut GASM_LIB_COUNTER: u16 = 30;

global_asm!(
    ".globl gasm_lib_bump_and_add",
    "gasm_lib_bump_and_add:",
    "push bp",
    "mov bp, sp",
    "mov ax, [GASM_LIB_COUNTER]",
    "add ax, [bp + 6]",
    "mov [GASM_LIB_COUNTER], ax",
    "pop bp",
    "retf",
);

unsafe extern "C" {
    pub fn gasm_lib_bump_and_add(delta: u16) -> u16;
}
