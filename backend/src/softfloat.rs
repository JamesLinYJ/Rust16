//! Compact, exact IEEE-754 round-to-nearest-even (RNE) pure-8086 softfloat
//! helper routines emitted on demand, with an optional runtime 8087/287/387
//! hardware FPU fast path dispatched via `DGROUP:0x0022` (`HAS_X87`).
//!
//! Covers the hottest float operations (`f32`/`f64` add/sub/mul/div/sqrt and
//! NaN-aware comparisons), replacing tens of KiB of generic `compiler_builtins`
//! MIR with tight 8086 code and delegating normal finite math to real 8087/287/387
//! hardware when detected while staying 100% bit-for-bit identical on every
//! zero, subnormal, double-rounding boundary, `Inf`, and `NaN`.
use rust16::host_omf::{Reloc, RelocKind};
use rust16::machine::Segment;
use std::collections::BTreeSet;

/// Fixed `DGROUP` byte offset holding runtime x87 FPU presence (`0` = none, `1` = 8087/287/387).
pub const DGROUP_HAS_X87_OFFSET: u16 = 0x0022;
/// x87 Control Word for IEEE-754 `f32`: 24-bit PC, RNE, all 6 exceptions masked.
pub const X87_CW_F32_RNE: u16 = 0x007F;
/// x87 Control Word for IEEE-754 `f64`: 53-bit PC, RNE, all 6 exceptions masked.
pub const X87_CW_F64_RNE: u16 = 0x027F;
/// Default x87 Control Word initialized by `RT.OBJ`: 64-bit PC, RNE, all 6 exceptions masked.
pub const X87_CW_DEFAULT: u16 = 0x037F;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum SoftFloatHelper {
    F32Add,
    F32Sub,
    F32Mul,
    F32Div,
    F32Cmp,
    F32Sqrt,
    F64Add,
    F64Sub,
    F64Mul,
    F64Div,
    F64Cmp,
    F64Sqrt,
}

impl SoftFloatHelper {
    pub fn symbol(self) -> &'static str {
        match self {
            Self::F32Add => "__r16_f32_add",
            Self::F32Sub => "__r16_f32_sub",
            Self::F32Mul => "__r16_f32_mul",
            Self::F32Div => "__r16_f32_div",
            Self::F32Cmp => "__r16_f32_cmp",
            Self::F32Sqrt => "__r16_f32_sqrt",
            Self::F64Add => "__r16_f64_add",
            Self::F64Sub => "__r16_f64_sub",
            Self::F64Mul => "__r16_f64_mul",
            Self::F64Div => "__r16_f64_div",
            Self::F64Cmp => "__r16_f64_cmp",
            Self::F64Sqrt => "__r16_f64_sqrt",
        }
    }
}

/// Emits pure-8086 softfloat helpers (zero x87 opcodes, preserving byte-locked pure-8086 streams).
#[allow(dead_code)]
pub fn emit_all(used: &BTreeSet<SoftFloatHelper>, seg: &mut Segment) {
    emit_all_with_x87(used, seg, false, None, None);
}

/// Emits softfloat helpers with optional runtime `DGROUP:0x0022` (`HAS_X87`) 8087/287/387 fast paths.
pub fn emit_all_with_x87(
    used: &BTreeSet<SoftFloatHelper>,
    seg: &mut Segment,
    enable_x87: bool,
    sqrtf_fallback: Option<&str>,
    sqrt_fallback: Option<&str>,
) {
    let need_f32_add =
        used.contains(&SoftFloatHelper::F32Add) || used.contains(&SoftFloatHelper::F32Sub);
    if need_f32_add {
        emit_f32_add_sub_impl(seg, used.contains(&SoftFloatHelper::F32Sub), enable_x87);
    }
    if used.contains(&SoftFloatHelper::F32Mul) {
        emit_f32_mul_impl(seg, enable_x87);
    }
    if used.contains(&SoftFloatHelper::F32Div) {
        emit_f32_div_impl(seg, enable_x87);
    }
    if used.contains(&SoftFloatHelper::F32Cmp) {
        emit_f32_cmp(seg);
    }
    if enable_x87 && used.contains(&SoftFloatHelper::F32Sqrt) {
        emit_f32_sqrt_x87(seg, sqrtf_fallback.unwrap_or("sqrtf"));
    }
    let need_f64_add =
        used.contains(&SoftFloatHelper::F64Add) || used.contains(&SoftFloatHelper::F64Sub);
    if need_f64_add {
        emit_f64_add_sub_impl(seg, used.contains(&SoftFloatHelper::F64Sub), enable_x87);
    }
    if used.contains(&SoftFloatHelper::F64Mul) {
        emit_f64_mul_impl(seg, enable_x87);
    }
    if used.contains(&SoftFloatHelper::F64Div) {
        emit_f64_div_impl(seg, enable_x87);
    }
    if used.contains(&SoftFloatHelper::F64Cmp) {
        emit_f64_cmp(seg);
    }
    if enable_x87 && used.contains(&SoftFloatHelper::F64Sqrt) {
        emit_f64_sqrt_x87(seg, sqrt_fallback.unwrap_or("sqrt"));
    }
}

/// Emits a pure-8086 guarded 8087/287/387 `f32` fast path (`[bp+10]=a`, `[bp+6]=b`, returns `DX:AX`).
///
/// When `DGROUP:0x0022 == 0`, branches directly to `lbl_soft` without executing any x87 (`D8..DF`)
/// or `WAIT` (`9B`) opcode. On the x87 path, restores `X87_CW_DEFAULT` (`0x037F`) before returning
/// OR falling through to `lbl_soft` on zero, subnormal, `min_normal` boundary (`mul`/`div`),
/// overflow/`Inf`, or `NaN`, guaranteeing 100% bit-for-bit identity with softfloat.
fn emit_x87_f32_fast_path(s: &mut Segment, lbl_soft: &str, op_modrm: u8, guard_min_normal: bool) {
    s.emit(&[0x80, 0x3e]);
    s.word(DGROUP_HAS_X87_OFFSET);
    s.emit(&[0x00]); // cmp byte ptr [0x0022], 0
    s.branch(0x74, lbl_soft); // jz soft

    s.emit(&[0xc7, 0x46, 0xfe]); // mov word ptr [bp-2], X87_CW_F32_RNE
    s.word(X87_CW_F32_RNE);
    s.emit(&[
        0x9b, 0xd9, 0x6e, 0xfe, // wait; fldcw word ptr [bp-2]
        0x9b, 0xd9, 0x46, 0x0a, // wait; fld dword ptr [bp+10] (a)
        0x9b, 0xd8, op_modrm, 0x06, // wait; fadd/fmul/fdiv dword ptr [bp+6] (b)
        0x9b, 0xd9, 0x5e, 0xfa, // wait; fstp dword ptr [bp-6]
        0xc7, 0x46, 0xfe, // mov word ptr [bp-2], X87_CW_DEFAULT
    ]);
    s.word(X87_CW_DEFAULT);
    s.emit(&[
        0x9b, 0xd9, 0x6e, 0xfe, // wait; fldcw word ptr [bp-2] (syncs FSTP + restores 0x037F)
        0x8b, 0x46, 0xfa, // mov ax, [bp-6] (lo)
        0x8b, 0x56, 0xfc, // mov dx, [bp-4] (hi)
        0x89, 0xd3, // mov bx, dx
        0x81, 0xe3, 0xff, 0x7f, // and bx, 0x7fff
        0x81, 0xfb, 0x80, 0x00, // cmp bx, 0x0080
    ]);
    s.branch(if guard_min_normal { 0x76 } else { 0x72 }, lbl_soft); // jbe / jb soft
    s.emit(&[0x81, 0xfb, 0x80, 0x7f]); // cmp bx, 0x7f80
    s.branch(0x73, lbl_soft); // jae soft
    epilogue(s);
    s.label(lbl_soft);
}

/// Emits a pure-8086 guarded 8087/287/387 `f64` fast path (`[bp+6]=sret`, `[bp+8..16]=b`, `[bp+16..24]=a`).
fn emit_x87_f64_fast_path(s: &mut Segment, lbl_soft: &str, op_modrm: u8, guard_min_normal: bool) {
    s.emit(&[0x80, 0x3e]);
    s.word(DGROUP_HAS_X87_OFFSET);
    s.emit(&[0x00]); // cmp byte ptr [0x0022], 0
    s.branch(0x74, lbl_soft); // jz soft

    s.emit(&[0xc7, 0x46, 0xfe]); // mov word ptr [bp-2], X87_CW_F64_RNE
    s.word(X87_CW_F64_RNE);
    s.emit(&[
        0x9b, 0xd9, 0x6e, 0xfe, // wait; fldcw word ptr [bp-2]
        0x9b, 0xdd, 0x46, 0x10, // wait; fld qword ptr [bp+16] (a)
        0x9b, 0xdc, op_modrm, 0x08, // wait; fadd/fmul/fdiv qword ptr [bp+8] (b)
        0x8b, 0x5e, 0x06, // mov bx, [bp+6] (sret_ptr)
        0x9b, 0xdd, 0x1f, // wait; fstp qword ptr [bx]
        0xc7, 0x46, 0xfe, // mov word ptr [bp-2], X87_CW_DEFAULT
    ]);
    s.word(X87_CW_DEFAULT);
    s.emit(&[
        0x9b, 0xd9, 0x6e, 0xfe, // wait; fldcw word ptr [bp-2] (syncs FSTP + restores 0x037F)
        0x8b, 0x47, 0x06, // mov ax, [bx+6] (top word of f64)
        0x25, 0xff, 0x7f, // and ax, 0x7fff
        0x3d, 0x10, 0x00, // cmp ax, 0x0010
    ]);
    s.branch(if guard_min_normal { 0x76 } else { 0x72 }, lbl_soft); // jbe / jb soft
    s.emit(&[0x3d, 0xf0, 0x7f]); // cmp ax, 0x7ff0
    s.branch(0x73, lbl_soft); // jae soft
    epilogue(s);
    s.label(lbl_soft);
}

fn emit_far_tail_jmp(s: &mut Segment, sym: &str) {
    s.emit(&[0x89, 0xec, 0x5d, 0xea]); // mov sp, bp; pop bp; jmp far ptr16:16
    let off = s.bytes.len();
    s.relocs.push(Reloc {
        offset: off,
        kind: RelocKind::Far32,
        symbol: sym.into(),
        addend: 0,
    });
    s.emit(&[0; 4]);
}

/// Guarded 8087/287/387 `FSQRT` wrapper for `f32`, tail-calling `fallback_sym` (`sqrtf`)
/// when `HAS_X87 == 0` or input is `<= 0`, subnormal, `Inf`, or `NaN`.
/// Stack: `[bp+6]=a_lo, [bp+8]=a_hi`. Returns `DX:AX`.
pub fn emit_f32_sqrt_x87(s: &mut Segment, fallback_sym: &str) {
    let name = SoftFloatHelper::F32Sqrt.symbol();
    let lbl_soft = format!("{name}/soft");
    prologue(s, name, 6);

    s.emit(&[0x80, 0x3e]);
    s.word(DGROUP_HAS_X87_OFFSET);
    s.emit(&[0x00]); // cmp byte ptr [0x0022], 0
    s.branch(0x74, &lbl_soft); // jz soft

    // Unsigned check on a_hi: positive normal finite iff 0x0080 <= a_hi < 0x7F80.
    // (All negatives have bit 15 = 1 >= 0x8000, so they also branch to soft!)
    s.bp_operand(0x8b, 0, 8); // mov ax, [bp+8]
    s.emit(&[0x3d, 0x80, 0x00]); // cmp ax, 0x0080
    s.branch(0x72, &lbl_soft); // jb soft
    s.emit(&[0x3d, 0x80, 0x7f]); // cmp ax, 0x7f80
    s.branch(0x73, &lbl_soft); // jae soft

    s.emit(&[0xc7, 0x46, 0xfe]);
    s.word(X87_CW_F32_RNE);
    s.emit(&[
        0x9b, 0xd9, 0x6e, 0xfe, // wait; fldcw word ptr [bp-2]
        0x9b, 0xd9, 0x46, 0x06, // wait; fld dword ptr [bp+6]
        0x9b, 0xd9, 0xfa, // wait; fsqrt
        0x9b, 0xd9, 0x5e, 0xfa, // wait; fstp dword ptr [bp-6]
        0xc7, 0x46, 0xfe, // mov word ptr [bp-2], X87_CW_DEFAULT
    ]);
    s.word(X87_CW_DEFAULT);
    s.emit(&[
        0x9b, 0xd9, 0x6e, 0xfe, // wait; fldcw word ptr [bp-2]
        0x8b, 0x46, 0xfa, // mov ax, [bp-6]
        0x8b, 0x56, 0xfc, // mov dx, [bp-4]
    ]);
    epilogue(s);

    s.label(&lbl_soft);
    emit_far_tail_jmp(s, fallback_sym);
}

/// Guarded 8087/287/387 `FSQRT` wrapper for `f64`, tail-calling `fallback_sym` (`sqrt`)
/// when `HAS_X87 == 0` or input is `<= 0`, subnormal, `Inf`, or `NaN`.
/// Stack: `[bp+6]=sret_ptr, [bp+8..16]=a`.
pub fn emit_f64_sqrt_x87(s: &mut Segment, fallback_sym: &str) {
    let name = SoftFloatHelper::F64Sqrt.symbol();
    let lbl_soft = format!("{name}/soft");
    prologue(s, name, 2);

    s.emit(&[0x80, 0x3e]);
    s.word(DGROUP_HAS_X87_OFFSET);
    s.emit(&[0x00]); // cmp byte ptr [0x0022], 0
    s.branch(0x74, &lbl_soft); // jz soft

    // Unsigned check on a3: positive normal finite iff 0x0010 <= a3 < 0x7FF0.
    s.bp_operand(0x8b, 0, 14); // mov ax, [bp+14]
    s.emit(&[0x3d, 0x10, 0x00]); // cmp ax, 0x0010
    s.branch(0x72, &lbl_soft); // jb soft
    s.emit(&[0x3d, 0xf0, 0x7f]); // cmp ax, 0x7ff0
    s.branch(0x73, &lbl_soft); // jae soft

    s.emit(&[0xc7, 0x46, 0xfe]);
    s.word(X87_CW_F64_RNE);
    s.emit(&[
        0x9b, 0xd9, 0x6e, 0xfe, // wait; fldcw word ptr [bp-2]
        0x9b, 0xdd, 0x46, 0x08, // wait; fld qword ptr [bp+8]
        0x9b, 0xd9, 0xfa, // wait; fsqrt
        0x8b, 0x5e, 0x06, // mov bx, [bp+6]
        0x9b, 0xdd, 0x1f, // wait; fstp qword ptr [bx]
        0xc7, 0x46, 0xfe, // mov word ptr [bp-2], X87_CW_DEFAULT
    ]);
    s.word(X87_CW_DEFAULT);
    s.emit(&[0x9b, 0xd9, 0x6e, 0xfe]); // wait; fldcw word ptr [bp-2]
    epilogue(s);

    s.label(&lbl_soft);
    emit_far_tail_jmp(s, fallback_sym);
}

fn prologue(s: &mut Segment, name: &str, locals: u16) {
    s.public(name);
    s.emit(&[0x55, 0x89, 0xe5]); // push bp; mov bp, sp
    if locals != 0 {
        s.arithmetic_word(0xec, locals); // sub sp, locals
    }
}

fn epilogue(s: &mut Segment) {
    s.emit(&[0x89, 0xec, 0x5d, 0xcb]); // mov sp, bp; pop bp; retf
}

/// Pure-8086 IEEE-754 `f32` comparison.
/// Stack: `[bp+6]=b_lo, [bp+8]=b_hi, [bp+10]=a_lo, [bp+12]=a_hi`.
/// Returns `AX`: `-1` (`a < b`), `0` (`a == b`), `+1` (`a > b`), `2` (NaN/unordered).
pub fn emit_f32_cmp(s: &mut Segment) {
    let name = SoftFloatHelper::F32Cmp.symbol();
    let lbl = |t: &str| format!("{name}/{t}");
    prologue(s, name, 0);

    // Load a_hi -> DX, a_lo -> AX; test NaN: (a_abs > 0x7F80_0000)
    s.bp_operand(0x8b, 2, 12); // mov dx, [bp+12] (a_hi)
    s.bp_operand(0x8b, 0, 10); // mov ax, [bp+10] (a_lo)
    s.emit(&[0x81, 0xe2, 0xff, 0x7f]); // and dx, 0x7fff
    s.emit(&[0x81, 0xfa, 0x80, 0x7f]); // cmp dx, 0x7f80
    s.branch(0x77, &lbl("nan")); // ja nan
    s.branch(0x72, &lbl("a_ok")); // jb a_ok
    s.emit(&[0x85, 0xc0]); // test ax, ax
    s.branch(0x75, &lbl("nan")); // jnz nan
    s.label(&lbl("a_ok"));

    // Save a_abs_hi | a_lo into SI to detect both-zero later
    s.emit(&[0x89, 0xd6, 0x09, 0xc6]); // mov si, dx; or si, ax

    // Load b_hi -> CX, b_lo -> BX; test NaN
    s.bp_operand(0x8b, 1, 8); // mov cx, [bp+8] (b_hi)
    s.bp_operand(0x8b, 3, 6); // mov bx, [bp+6] (b_lo)
    s.emit(&[0x81, 0xe1, 0xff, 0x7f]); // and cx, 0x7fff
    s.emit(&[0x81, 0xf9, 0x80, 0x7f]); // cmp cx, 0x7f80
    s.branch(0x77, &lbl("nan")); // ja nan
    s.branch(0x72, &lbl("b_ok")); // jb b_ok
    s.emit(&[0x85, 0xdb]); // test bx, bx
    s.branch(0x75, &lbl("nan")); // jnz nan
    s.label(&lbl("b_ok"));

    // Both zero? (si | cx | bx) == 0 -> Equal (0)
    s.emit(&[0x09, 0xce, 0x09, 0xde]); // or si, cx; or si, bx
    s.branch(0x74, &lbl("eq")); // jz eq

    // Compare signs: (a_hi ^ b_hi) & 0x8000
    s.bp_operand(0x8b, 6, 12); // mov si, [bp+12] (a_hi)
    s.bp_operand(0x33, 6, 8); // xor si, [bp+8] (b_hi)
    s.emit(&[0xf7, 0xc6, 0x00, 0x80]); // test si, 0x8000
    s.branch(0x74, &lbl("same_sign")); // jz same_sign
    // Signs differ: if a_hi < 0 -> LT (-1), else GT (+1)
    s.bp_operand(0xf7, 0, 12); // test word [bp+12], 0x8000
    s.word(0x8000);
    s.branch(0x75, &lbl("lt")); // jnz lt
    s.relative(0xe9, &lbl("gt"));

    s.label(&lbl("same_sign"));
    // Unsigned compare of magnitudes DX:AX vs CX:BX
    s.emit(&[0x39, 0xca]); // cmp dx, cx
    s.branch(0x72, &lbl("mag_lt")); // jb mag_lt
    s.branch(0x77, &lbl("mag_gt")); // ja mag_gt
    s.emit(&[0x39, 0xd8]); // cmp ax, bx
    s.branch(0x72, &lbl("mag_lt")); // jb mag_lt
    s.branch(0x77, &lbl("mag_gt")); // ja mag_gt
    s.relative(0xe9, &lbl("eq"));

    s.label(&lbl("mag_lt"));
    // |a| < |b|: if negative -> GT (+1), else LT (-1)
    s.bp_operand(0xf7, 0, 12);
    s.word(0x8000);
    s.branch(0x75, &lbl("gt"));
    s.relative(0xe9, &lbl("lt"));

    s.label(&lbl("mag_gt"));
    // |a| > |b|: if negative -> LT (-1), else GT (+1)
    s.bp_operand(0xf7, 0, 12);
    s.word(0x8000);
    s.branch(0x75, &lbl("lt"));

    s.label(&lbl("gt"));
    s.emit(&[0xb8, 1, 0]);
    epilogue(s);

    s.label(&lbl("lt"));
    s.emit(&[0xb8, 0xff, 0xff]);
    epilogue(s);

    s.label(&lbl("eq"));
    s.emit(&[0x31, 0xc0]);
    epilogue(s);

    s.label(&lbl("nan"));
    s.emit(&[0xb8, 2, 0]);
    epilogue(s);
}

/// Pure-8086 IEEE-754 `f64` comparison.
/// Stack: `[bp+6..14]=b` (4 words), `[bp+14..22]=a` (4 words).
/// Returns `AX`: `-1` (`a < b`), `0` (`a == b`), `+1` (`a > b`), `2` (NaN/unordered).
pub fn emit_f64_cmp(s: &mut Segment) {
    let name = SoftFloatHelper::F64Cmp.symbol();
    let lbl = |t: &str| format!("{name}/{t}");
    prologue(s, name, 0);

    // Check NaN on a: a_abs > 0x7FF0_0000_0000_0000
    s.bp_operand(0x8b, 0, 20); // mov ax, [bp+20] (a3)
    s.emit(&[0x25, 0xff, 0x7f]); // and ax, 0x7fff
    s.emit(&[0x3d, 0xf0, 0x7f]); // cmp ax, 0x7ff0
    s.branch(0x77, &lbl("nan"));
    s.branch(0x72, &lbl("a_ok"));
    s.bp_operand(0x8b, 2, 18); // a2
    s.bp_operand(0x0b, 2, 16); // or a1
    s.bp_operand(0x0b, 2, 14); // or a0
    s.branch(0x75, &lbl("nan"));
    s.label(&lbl("a_ok"));

    // Accumulate all non-sign bits of a in SI
    s.emit(&[0x89, 0xc6]); // mov si, ax (a3 & 0x7fff)
    s.bp_operand(0x0b, 6, 18);
    s.bp_operand(0x0b, 6, 16);
    s.bp_operand(0x0b, 6, 14);

    // Check NaN on b: b_abs > 0x7FF0_0000_0000_0000
    s.bp_operand(0x8b, 0, 12); // mov ax, [bp+12] (b3)
    s.emit(&[0x25, 0xff, 0x7f]); // and ax, 0x7fff
    s.emit(&[0x3d, 0xf0, 0x7f]); // cmp ax, 0x7ff0
    s.branch(0x77, &lbl("nan"));
    s.branch(0x72, &lbl("b_ok"));
    s.bp_operand(0x8b, 2, 10);
    s.bp_operand(0x0b, 2, 8);
    s.bp_operand(0x0b, 2, 6);
    s.branch(0x75, &lbl("nan"));
    s.label(&lbl("b_ok"));

    // Both zero?
    s.emit(&[0x09, 0xc6]); // or si, (b3 & 0x7fff)
    s.bp_operand(0x0b, 6, 10);
    s.bp_operand(0x0b, 6, 8);
    s.bp_operand(0x0b, 6, 6);
    s.branch(0x74, &lbl("eq"));

    // Signs differ?
    s.bp_operand(0x8b, 0, 20);
    s.bp_operand(0x33, 0, 12);
    s.emit(&[0xa9, 0x00, 0x80]); // test ax, 0x8000
    s.branch(0x74, &lbl("same_sign"));
    s.bp_operand(0xf7, 0, 20);
    s.word(0x8000);
    s.branch(0x75, &lbl("lt"));
    s.relative(0xe9, &lbl("gt"));

    s.label(&lbl("same_sign"));
    // Unsigned compare of 4 words top-down (sign bits are identical!)
    for k in (0..4i16).rev() {
        s.bp_operand(0x8b, 0, 14 + k * 2);
        s.bp_operand(0x3b, 0, 6 + k * 2);
        s.branch(0x72, &lbl("mag_lt"));
        s.branch(0x77, &lbl("mag_gt"));
    }
    s.relative(0xe9, &lbl("eq"));

    s.label(&lbl("mag_lt"));
    s.bp_operand(0xf7, 0, 20);
    s.word(0x8000);
    s.branch(0x75, &lbl("gt"));
    s.relative(0xe9, &lbl("lt"));

    s.label(&lbl("mag_gt"));
    s.bp_operand(0xf7, 0, 20);
    s.word(0x8000);
    s.branch(0x75, &lbl("lt"));

    s.label(&lbl("gt"));
    s.emit(&[0xb8, 1, 0]);
    epilogue(s);

    s.label(&lbl("lt"));
    s.emit(&[0xb8, 0xff, 0xff]);
    epilogue(s);

    s.label(&lbl("eq"));
    s.emit(&[0x31, 0xc0]);
    epilogue(s);

    s.label(&lbl("nan"));
    s.emit(&[0xb8, 2, 0]);
    epilogue(s);
}

/// Shared IEEE-754 RNE round + pack tail for `f32`.
/// Inputs:
/// - `DL:AX` = 24-bit significand (`exp == 0` -> `DL` in `0..=0x7F`; `exp >= 1` -> `DL` in `0x80..=0xFF`)
/// - `BX` = 16-bit guard/round/sticky (`bit 15` = round, `bits 14..0 != 0` = sticky)
/// - `CX` (`i16`) = exponent (`0` for subnormal, `>= 1` for normal)
/// - `[bp + sign_slot]` = result sign word (`0x0000` or `0x8000`)
///
/// Output: `DX:AX` = exact IEEE-754 `f32`, then executes epilogue!
fn emit_f32_round_pack_ret(s: &mut Segment, prefix: &str, sign_slot: i16) {
    let lbl = |t: &str| format!("{prefix}/{t}");

    // Round up iff BX > 0x8000 || (BX == 0x8000 && (AX & 1) != 0)
    s.emit(&[0x81, 0xfb, 0x00, 0x80]); // cmp bx, 0x8000
    s.branch(0x72, &lbl("no_rnd")); // jb no_rnd
    s.branch(0x77, &lbl("do_rnd")); // ja do_rnd
    s.emit(&[0xa8, 0x01]); // test al, 1
    s.branch(0x74, &lbl("no_rnd")); // jz no_rnd

    s.label(&lbl("do_rnd"));
    s.emit(&[0x05, 0x01, 0x00, 0x80, 0xd2, 0x00]); // add ax, 1; adc dl, 0
    s.branch(0x73, &lbl("no_rnd")); // jnc no_rnd
    // Carried out of 8-bit DL (0x00FF_FFFF + 1 = 0x0100_0000 -> norm 0x0080_0000, exp += 1)
    s.emit(&[0xb2, 0x80, 0x41]); // mov dl, 0x80; inc cx

    s.label(&lbl("no_rnd"));
    // Check overflow: exp >= 255 -> ±Inf
    s.emit(&[0x81, 0xf9, 0xff, 0x00]); // cmp cx, 255
    s.branch(0x7d, &lbl("ret_inf")); // jge ret_inf

    // Pack: if exp == 0 -> dx = sign | dl (handles subnormal AND promoted min-normal 0x80!);
    // else -> dx = sign | (cx << 7) | (dl & 0x7f).
    s.emit(&[0x30, 0xf6]); // xor dh, dh (DX = 0x0000..0x00FF)
    s.emit(&[0x85, 0xc9]); // test cx, cx
    s.branch(0x74, &lbl("pack_sign")); // jz pack_sign
    s.emit(&[0x80, 0xe2, 0x7f]); // and dl, 0x7f
    // cx << 7 on pure 8086: mov cl, cl; shl cx, 1 (x7) -> faster trick: xchg cl, ch; shr cx, 1!
    // Wait: CX is in 1..=254 (`CH == 0`), so `(CX << 8) >> 1` == `CX << 7` in just 4 bytes!!
    s.emit(&[0x86, 0xcd, 0xd1, 0xe9, 0x09, 0xca]); // xchg cl, ch; shr cx, 1; or dx, cx

    s.label(&lbl("pack_sign"));
    s.bp_operand(0x0b, 2, sign_slot); // or dx, [bp+sign_slot]
    epilogue(s);

    s.label(&lbl("ret_inf"));
    s.emit(&[0x31, 0xc0, 0xba, 0x80, 0x7f]); // xor ax, ax; mov dx, 0x7f80
    s.bp_operand(0x0b, 2, sign_slot); // or dx, [bp+sign_slot]
    epilogue(s);
}

/// Pure-8086 exact IEEE-754 RNE `f32` multiply.
/// Stack: `[bp+6]=b_lo, [bp+8]=b_hi, [bp+10]=a_lo, [bp+12]=a_hi`.
/// Returns `DX:AX`.
#[allow(dead_code)]
pub fn emit_f32_mul(s: &mut Segment) {
    emit_f32_mul_impl(s, false);
}

fn emit_f32_mul_impl(s: &mut Segment, enable_x87: bool) {
    let name = SoftFloatHelper::F32Mul.symbol();
    let lbl = |t: &str| format!("{name}/{t}");
    // Locals:
    // [bp-2]:  sign (0x0000 / 0x8000)
    // [bp-4]:  exp (i16)
    // [bp-6]:  a_sig_hi (u16, 0x80..0xFF)
    // [bp-8]:  a_sig_lo (u16)
    // [bp-10]: b_sig_hi (u16, 0x80..0xFF)
    // [bp-12]: b_sig_lo (u16)
    // [bp-14]: p0 (u16)
    // [bp-16]: p1 (u16)
    // [bp-18]: p2 (u16)
    prologue(s, name, 18);
    if enable_x87 {
        emit_x87_f32_fast_path(s, &lbl("x87_soft"), 0x4e, true);
    }

    // sign = (a_hi ^ b_hi) & 0x8000
    s.bp_operand(0x8b, 0, 12);
    s.bp_operand(0x33, 0, 8);
    s.emit(&[0x25, 0x00, 0x80]);
    s.bp_operand(0x89, 0, -2);

    // Extract a_exp -> CX, a_frac_hi -> DH (0..0x7F), a_lo -> AX
    s.bp_operand(0x8b, 2, 12); // dx = a_hi
    s.bp_operand(0x8b, 0, 10); // ax = a_lo
    s.emit(&[0x81, 0xe2, 0xff, 0x7f]); // dx = a_hi & 0x7fff
    // a_exp = (dx << 1) >> 8 = dh after shl dx, 1!
    s.emit(&[0x89, 0xd1, 0xd1, 0xe1, 0x88, 0xe9, 0x30, 0xed]); // mov cx,dx; shl cx,1; mov cl,ch; xor ch,ch
    // Check a_exp == 255
    s.emit(&[0x81, 0xf9, 0xff, 0x00]); // cmp cx, 255
    s.branch(0x74, &lbl("a_inf_nan"));

    // Save a_lo and a_frac_hi, then extract b_exp -> SI, b_frac_hi -> [bp-10], b_lo -> [bp-12]
    s.bp_operand(0x89, 0, -8); // [bp-8] = a_lo
    s.emit(&[0x81, 0xe2, 0x7f, 0x00]); // and dx, 0x007f -> a_frac_hi
    s.bp_operand(0x89, 2, -6); // [bp-6] = a_frac_hi

    // Extract b_exp -> SI (using AX as temp), b_frac_hi -> [bp-10], b_lo -> [bp-12]
    s.bp_operand(0x8b, 0, 8); // ax = b_hi
    s.emit(&[0x25, 0xff, 0x7f]); // ax = b_abs_hi
    s.emit(&[0x89, 0xc2, 0xd1, 0xe0, 0x88, 0xe0, 0x30, 0xe4, 0x89, 0xc6]);
    // mov dx, ax; shl ax, 1; mov al, ah; xor ah, ah; mov si, ax (si = b_exp)
    s.emit(&[0x81, 0xe2, 0x7f, 0x00]); // dx = b_frac_hi
    s.bp_operand(0x89, 2, -10); // [bp-10] = b_frac_hi
    s.bp_operand(0x8b, 0, 6); // ax = b_lo
    s.bp_operand(0x89, 0, -12); // [bp-12] = b_lo

    // Check b_exp == 255
    s.emit(&[0x81, 0xfe, 0xff, 0x00]); // cmp si, 255
    s.branch(0x74, &lbl("b_inf_nan"));

    // Neither is Inf/NaN. Check if a == 0 or b == 0 -> return ±0.0
    s.bp_operand(0x8b, 0, -6);
    s.bp_operand(0x0b, 0, -8);
    s.emit(&[0x09, 0xc8]); // or ax, cx
    s.branch(0x74, &lbl("ret_zero"));
    s.bp_operand(0x8b, 0, -10);
    s.bp_operand(0x0b, 0, -12);
    s.emit(&[0x09, 0xf0]); // or ax, si
    s.branch(0x74, &lbl("ret_zero"));

    // Normalize a: if a_exp (CX) != 0, set bit 23; else a_exp = 1 and shift left until bit 23 = 1
    s.emit(&[0x85, 0xc9]); // test cx, cx
    s.branch(0x74, &lbl("a_sub"));
    s.bp_operand(0x81, 1, -6); // or word [bp-6], 0x80
    s.word(0x0080);
    s.relative(0xe9, &lbl("a_norm"));
    s.label(&lbl("a_sub"));
    s.emit(&[0xb9, 1, 0]); // mov cx, 1
    s.label(&lbl("a_sub_lp"));
    s.bp_operand(0xd1, 4, -8); // shl word [bp-8], 1
    s.bp_operand(0xd1, 2, -6); // rcl word [bp-6], 1
    s.emit(&[0x49]); // dec cx
    s.bp_operand(0xf7, 0, -6); // test word [bp-6], 0x80
    s.word(0x0080);
    s.branch(0x74, &lbl("a_sub_lp"));
    s.label(&lbl("a_norm"));

    // Normalize b: if b_exp (SI) != 0, set bit 23; else b_exp = 1 and shift left until bit 23 = 1
    s.emit(&[0x85, 0xf6]); // test si, si
    s.branch(0x74, &lbl("b_sub"));
    s.bp_operand(0x81, 1, -10); // or word [bp-10], 0x80
    s.word(0x0080);
    s.relative(0xe9, &lbl("b_norm"));
    s.label(&lbl("b_sub"));
    s.emit(&[0xbe, 1, 0]); // mov si, 1
    s.label(&lbl("b_sub_lp"));
    s.bp_operand(0xd1, 4, -12); // shl word [bp-12], 1
    s.bp_operand(0xd1, 2, -10); // rcl word [bp-10], 1
    s.emit(&[0x4e]); // dec si
    s.bp_operand(0xf7, 0, -10); // test word [bp-10], 0x80
    s.word(0x0080);
    s.branch(0x74, &lbl("b_sub_lp"));
    s.label(&lbl("b_norm"));

    // exp = cx + si - 127 -> [bp-4]
    s.emit(&[0x01, 0xf1, 0x83, 0xe9, 127]); // add cx, si; sub cx, 127
    s.bp_operand(0x89, 1, -4);

    // 24x24 -> 48-bit product P = p2:p1:p0 using 4 hardware 16x16 MUL instructions!
    // 1. p1:p0 = a_lo * b_lo
    s.bp_operand(0x8b, 0, -8); // mov ax, a_lo
    s.bp_operand(0xf7, 4, -12); // mul word b_lo -> DX:AX
    s.bp_operand(0x89, 0, -14); // p0 = ax
    s.bp_operand(0x89, 2, -16); // p1 = dx
    s.bp_operand(0xc7, 0, -18); // p2 = 0
    s.word(0);
    // 2. p2:p1 += a_lo * b_hi
    s.bp_operand(0x8b, 0, -8);
    s.bp_operand(0xf7, 4, -10);
    s.bp_operand(0x01, 0, -16); // add p1, ax
    s.bp_operand(0x11, 2, -18); // adc p2, dx
    // 3. p2:p1 += a_hi * b_lo
    s.bp_operand(0x8b, 0, -6);
    s.bp_operand(0xf7, 4, -12);
    s.bp_operand(0x01, 0, -16); // add p1, ax
    s.bp_operand(0x11, 2, -18); // adc p2, dx
    // 4. p2 += a_hi * b_hi (<= 255*255 = 65025, fits in 16 bits!)
    s.bp_operand(0x8b, 0, -6);
    s.bp_operand(0xf7, 4, -10);
    s.bp_operand(0x01, 0, -18); // add p2, ax

    // Normalize P so bit 47 (p2 bit 15) == 1:
    // If p2 bit 15 == 1: exp += 1; else shift p2:p1:p0 left by 1.
    s.bp_operand(0x8b, 1, -4); // mov cx, exp
    s.bp_operand(0xf7, 0, -18); // test word p2, 0x8000
    s.word(0x8000);
    s.branch(0x74, &lbl("p_shl1"));
    s.emit(&[0x41]); // inc cx
    s.relative(0xe9, &lbl("p_norm"));
    s.label(&lbl("p_shl1"));
    s.bp_operand(0xd1, 4, -14); // shl p0, 1
    s.bp_operand(0xd1, 2, -16); // rcl p1, 1
    s.bp_operand(0xd1, 2, -18); // rcl p2, 1
    s.label(&lbl("p_norm"));

    // Extract 24-bit sig into DL:AX and round+sticky into BX (zero shifts!):
    // DL = p2_hi (bp-17), AH = p2_lo (bp-18), AL = p1_hi (bp-15)
    // BH = p1_lo (bp-16), BL = (p0 != 0) as u8
    s.bp_operand(0x8a, 2, -17); // mov dl, [bp-17]
    s.bp_operand(0x8a, 4, -18); // mov ah, [bp-18]
    s.bp_operand(0x8a, 0, -15); // mov al, [bp-15]
    s.bp_operand(0x8a, 7, -16); // mov bh, [bp-16]
    s.emit(&[0x30, 0xdb]); // xor bl, bl
    s.bp_operand(0x83, 7, -14); // cmp word [bp-14], 0 (p0)
    s.emit(&[0]);
    s.branch(0x74, &lbl("p0_z"));
    s.emit(&[0xb3, 1]); // mov bl, 1
    s.label(&lbl("p0_z"));

    // Subnormal handling if exp (CX) <= 0: shift right by (1 - exp) with sticky in BL bit 0.
    s.emit(&[0x85, 0xc9]); // test cx, cx
    s.branch(0x7f, &lbl("do_pack")); // jg do_pack
    // shift = 1 - cx; shifts >= 25 always underflow to ±0.0 (round bit = 0)
    s.emit(&[0xf7, 0xd9, 0x41]); // neg cx; inc cx
    s.emit(&[0x83, 0xf9, 25]); // cmp cx, 25
    s.branch(0x7c, &lbl("sub_sh_lp")); // jl sub_sh_lp
    // Underflow completely to signed zero (round bit = 0, sticky = 1 -> rounds to 0)
    s.relative(0xe9, &lbl("ret_zero"));

    s.label(&lbl("sub_sh_lp"));
    s.emit(&[0xd0, 0xea, 0xd1, 0xd8, 0xd1, 0xdb]); // shr dl, 1; rcr ax, 1; rcr bx, 1
    s.emit(&[0x73, 3, 0x80, 0xcb, 1]); // jnc +3; or bl, 1
    s.emit(&[0x49]); // dec cx
    s.branch(0x75, &lbl("sub_sh_lp"));
    // CX is now 0 (subnormal exponent)!

    s.label(&lbl("do_pack"));
    emit_f32_round_pack_ret(s, name, -2);

    // --- Special-case handlers ---
    s.label(&lbl("a_inf_nan"));
    // a_exp == 255: if a_frac != 0 -> NaN
    s.emit(&[0x81, 0xe2, 0x7f, 0x00, 0x09, 0xc2]); // and dx, 0x7f; or dx, ax
    s.branch(0x75, &lbl("ret_nan"));
    // a is ±Inf: check if b is NaN or 0
    s.bp_operand(0x8b, 2, 8); // b_hi
    s.bp_operand(0x8b, 0, 6); // b_lo
    s.emit(&[0x81, 0xe2, 0xff, 0x7f]);
    s.emit(&[0x81, 0xfa, 0x80, 0x7f]); // cmp b_abs_hi, 0x7f80
    s.branch(0x77, &lbl("ret_nan")); // ja NaN
    s.branch(0x72, &lbl("a_inf_chk0"));
    s.emit(&[0x85, 0xc0]);
    s.branch(0x75, &lbl("ret_nan")); // b is NaN
    s.relative(0xe9, &lbl("ret_inf")); // Inf * Inf = ±Inf
    s.label(&lbl("a_inf_chk0"));
    s.emit(&[0x09, 0xc2]); // or dx, ax
    s.branch(0x74, &lbl("ret_nan")); // Inf * 0 = NaN
    s.relative(0xe9, &lbl("ret_inf"));

    s.label(&lbl("b_inf_nan"));
    // b_exp == 255, a_exp < 255: if b_frac != 0 -> NaN
    s.bp_operand(0x8b, 0, -10);
    s.bp_operand(0x0b, 0, -12);
    s.branch(0x75, &lbl("ret_nan"));
    // b is ±Inf: if a == 0 -> NaN, else ±Inf
    s.bp_operand(0x8b, 0, -6);
    s.bp_operand(0x0b, 0, -8);
    s.emit(&[0x09, 0xc8]); // or ax, a_exp (cx)
    s.branch(0x74, &lbl("ret_nan"));
    s.relative(0xe9, &lbl("ret_inf"));

    s.label(&lbl("ret_zero"));
    s.emit(&[0x31, 0xc0]); // xor ax, ax
    s.bp_operand(0x8b, 2, -2); // mov dx, sign
    epilogue(s);

    s.label(&lbl("ret_nan"));
    s.emit(&[0x31, 0xc0, 0xba, 0xc0, 0x7f]); // 0x7FC0_0000 (quiet NaN)
    epilogue(s);
}

/// Pure-8086 exact IEEE-754 RNE `f32` addition (and optional `f32` subtraction entry).
/// Stack: `[bp+6]=b_lo, [bp+8]=b_hi, [bp+10]=a_lo, [bp+12]=a_hi`.
/// Returns `DX:AX`.
#[allow(dead_code)]
pub fn emit_f32_add_sub(s: &mut Segment, emit_sub: bool) {
    emit_f32_add_sub_impl(s, emit_sub, false);
}

fn emit_f32_add_sub_impl(s: &mut Segment, emit_sub: bool, enable_x87: bool) {
    let name = SoftFloatHelper::F32Add.symbol();
    let lbl = |t: &str| format!("{name}/{t}");

    if emit_sub {
        prologue(s, SoftFloatHelper::F32Sub.symbol(), 12);
        s.bp_operand(0x81, 6, 8); // xor word [bp+8], 0x8000 (flip b sign)
        s.word(0x8000);
        s.relative(0xe9, &lbl("body"));
    }

    // Locals:
    // [bp-2]:  res_sign (0x0000 / 0x8000)
    // [bp-4]:  sub_op   (0x0000 = add, 0x8000 = sub)
    // [bp-6]:  a_exp    (u16)
    // [bp-8]:  b_sig_hi (u16, 0..0xFF)
    // [bp-10]: b_sig_lo (u16)
    // [bp-12]: scratch
    prologue(s, name, 12);
    s.label(&lbl("body"));
    if enable_x87 {
        emit_x87_f32_fast_path(s, &lbl("x87_soft"), 0x46, false);
    }

    // Compute sub_op = (a_hi ^ b_hi) & 0x8000 -> [bp-4]
    s.bp_operand(0x8b, 0, 12);
    s.bp_operand(0x33, 0, 8);
    s.emit(&[0x25, 0x00, 0x80]);
    s.bp_operand(0x89, 0, -4);

    // Swap a and b in-place on stack args if |a| < |b| so |a| >= |b| ALWAYS!
    s.bp_operand(0x8b, 2, 12); // dx = a_hi
    s.bp_operand(0x8b, 1, 8); // cx = b_hi
    s.emit(&[0x81, 0xe2, 0xff, 0x7f, 0x81, 0xe1, 0xff, 0x7f]); // mask sign bits
    s.emit(&[0x39, 0xca]); // cmp dx, cx
    s.branch(0x77, &lbl("no_swap")); // ja no_swap
    s.branch(0x72, &lbl("do_swap")); // jb do_swap
    s.bp_operand(0x8b, 0, 10); // ax = a_lo
    s.bp_operand(0x3b, 0, 6); // cmp ax, b_lo
    s.branch(0x73, &lbl("no_swap")); // jae no_swap
    s.label(&lbl("do_swap"));
    s.bp_operand(0x8b, 0, 12);
    s.bp_operand(0x87, 0, 8); // xchg ax, [bp+8]
    s.bp_operand(0x89, 0, 12);
    s.bp_operand(0x8b, 0, 10);
    s.bp_operand(0x87, 0, 6); // xchg ax, [bp+6]
    s.bp_operand(0x89, 0, 10);
    s.label(&lbl("no_swap"));

    // res_sign = a_hi & 0x8000 -> [bp-2]
    s.bp_operand(0x8b, 0, 12);
    s.emit(&[0x25, 0x00, 0x80]);
    s.bp_operand(0x89, 0, -2);

    // Extract a_exp -> CX ([bp-6]), a_frac_hi -> DL (0..0x7F), a_lo -> AX
    s.bp_operand(0x8b, 2, 12);
    s.emit(&[0x81, 0xe2, 0xff, 0x7f]); // dx = a_abs_hi
    s.emit(&[0x89, 0xd1, 0xd1, 0xe1, 0x88, 0xe9, 0x30, 0xed]); // cx = a_exp
    s.bp_operand(0x89, 1, -6); // [bp-6] = a_exp
    s.emit(&[0x81, 0xe2, 0x7f, 0x00]); // dl = a_frac_hi
    s.bp_operand(0x8b, 0, 10); // ax = a_lo

    // Special case: a_exp == 255 (Inf or NaN)
    s.emit(&[0x81, 0xf9, 0xff, 0x00]); // cmp cx, 255
    s.branch(0x74, &lbl("a_inf_nan"));

    // Special case: b_abs == 0
    s.bp_operand(0x8b, 3, 8); // bx = b_hi
    s.emit(&[0x81, 0xe3, 0xff, 0x7f]); // bx = b_abs_hi
    s.emit(&[0x89, 0xde]); // mov si, bx (save b_abs_hi)
    s.bp_operand(0x0b, 3, 6); // or bx, b_lo
    s.branch(0x74, &lbl("b_is_zero"));

    // Special case: a_exp == 0 (both a and b are subnormal! Exact with zero rounding!)
    s.emit(&[0x85, 0xc9]); // test cx, cx
    s.branch(0x74, &lbl("both_sub"));

    // Normal a (a_exp >= 1): set implicit bit 23 on DL
    s.emit(&[0x80, 0xca, 0x80]); // or dl, 0x80

    // Extract b_exp -> DI, b_sig -> [bp-8]:[bp-10] (SI currently holds b_abs_hi)
    s.emit(&[0x89, 0xf7, 0xd1, 0xe7]); // mov di, si; shl di, 1 -> high byte of DI = b_exp
    // Move high byte of DI to low byte via BX as temp
    s.emit(&[0x89, 0xfb, 0x88, 0xfb, 0x30, 0xff, 0x89, 0xdf]); // mov bx,di; mov bl,bh; xor bh,bh; mov di,bx
    s.emit(&[0x81, 0xe6, 0x7f, 0x00]); // si = b_frac_hi
    s.emit(&[0x85, 0xff]); // test di, di
    s.branch(0x74, &lbl("b_is_sub"));
    s.emit(&[0x81, 0xce, 0x80, 0x00]); // or si, 0x80 (implicit bit 23)
    s.relative(0xe9, &lbl("b_ready"));
    s.label(&lbl("b_is_sub"));
    s.emit(&[0xbf, 1, 0]); // mov di, 1 (subnormal effective exponent = 1)
    s.label(&lbl("b_ready"));
    s.bp_operand(0x89, 6, -8); // [bp-8] = b_sig_hi
    s.bp_operand(0x8b, 3, 6); // bx = b_lo
    s.bp_operand(0x89, 3, -10); // [bp-10] = b_sig_lo

    // Exponent difference: diff = a_exp (CX) - b_exp (DI) >= 0
    s.emit(&[0x29, 0xf9]); // sub cx, di
    s.emit(&[0x31, 0xdb]); // xor bx, bx (guard = 0)
    s.emit(&[0x85, 0xc9]); // test cx, cx
    s.branch(0x74, &lbl("aligned"));
    s.emit(&[0x83, 0xf9, 27]); // cmp cx, 27
    s.branch(0x7c, &lbl("align_lp"));
    // diff >= 27: b_sig = 0, sticky = 1 (since b != 0)
    s.bp_operand(0xc7, 0, -8);
    s.word(0);
    s.bp_operand(0xc7, 0, -10);
    s.word(0);
    s.emit(&[0xbb, 1, 0]); // mov bx, 1
    s.relative(0xe9, &lbl("aligned"));

    s.label(&lbl("align_lp"));
    s.bp_operand(0xd1, 5, -8); // shr word [bp-8], 1
    s.bp_operand(0xd1, 3, -10); // rcr word [bp-10], 1
    s.emit(&[0xd1, 0xdb, 0x73, 3, 0x80, 0xcb, 1, 0x49]); // rcr bx, 1; jnc +3; or bl, 1; dec cx
    s.branch(0x75, &lbl("align_lp"));

    s.label(&lbl("aligned"));
    // Now DL:AX = a_sig, [bp-8]:[bp-10] = b_sig, BX = b_guard, [bp-6] = a_exp!
    s.bp_operand(0x8b, 1, -6); // mov cx, a_exp
    s.bp_operand(0xf7, 0, -4); // test word [bp-4], 0x8000 (sub_op)
    s.word(0x8000);
    s.branch(0x75, &lbl("do_sub"));

    // --- Same-sign addition ---
    s.bp_operand(0x03, 0, -10); // add ax, b_sig_lo
    s.bp_operand(0x12, 2, -8); // adc dl, byte [bp-8] (b_sig_hi)
    s.branch(0x73, &lbl("do_pack")); // jnc do_pack
    // Carried out of bit 23 -> shift (1:DL:AX:BX) right by 1, exp += 1
    s.emit(&[
        0xf9, 0xd0, 0xda, 0xd1, 0xd8, 0xd1, 0xdb, 0x73, 3, 0x80, 0xcb, 1, 0x41,
    ]);
    // stc; rcr dl,1; rcr ax,1; rcr bx,1; jnc +3; or bl,1; inc cx
    s.relative(0xe9, &lbl("do_pack"));

    // --- Opposite-sign subtraction ---
    s.label(&lbl("do_sub"));
    // 40-bit subtraction: (DL:AX : 0) - (b_sig : BX)
    s.emit(&[0xf7, 0xdb]); // neg bx (sets CF = (bx != 0)!)
    s.bp_operand(0x1b, 0, -10); // sbb ax, b_sig_lo
    s.bp_operand(0x1a, 2, -8); // sbb dl, byte [bp-8]

    // Exact cancellation check: (dl | ax | bx) == 0 -> +0.0!
    s.emit(&[0x30, 0xf6, 0x89, 0xd6, 0x09, 0xc6, 0x09, 0xde]); // xor dh,dh; mov si,dx; or si,ax; or si,bx
    s.branch(0x74, &lbl("ret_pos_zero"));

    // Normalize left while (dl & 0x80) == 0 && cx > 1
    s.label(&lbl("norm_lp"));
    s.emit(&[0xf6, 0xc2, 0x80]); // test dl, 0x80
    s.branch(0x75, &lbl("do_pack")); // jnz do_pack
    s.emit(&[0x83, 0xf9, 1]); // cmp cx, 1
    s.branch(0x76, &lbl("norm_sub")); // jbe norm_sub
    s.emit(&[0xd1, 0xe3, 0xd1, 0xd0, 0xd0, 0xd2, 0x49]); // shl bx,1; rcl ax,1; rcl dl,1; dec cx
    s.relative(0xe9, &lbl("norm_lp"));

    s.label(&lbl("norm_sub"));
    // Dropped into subnormal range (cx == 1, bit 23 == 0): set exp = 0!
    s.emit(&[0x31, 0xc9]); // xor cx, cx

    s.label(&lbl("do_pack"));
    emit_f32_round_pack_ret(s, name, -2);

    // --- Special cases ---
    s.label(&lbl("a_inf_nan"));
    // a_exp == 255: if a_frac (DL:AX) != 0 -> qNaN
    s.emit(&[0x30, 0xf6, 0x89, 0xd6, 0x09, 0xc6]); // xor dh,dh; mov si,dx; or si,ax
    s.branch(0x75, &lbl("ret_nan"));
    // a is ±Inf: if b is also Inf with opposite sign -> NaN
    s.bp_operand(0x8b, 3, 8);
    s.emit(&[0x81, 0xe3, 0xff, 0x7f, 0x81, 0xfb, 0x80, 0x7f]); // cmp b_abs_hi, 0x7f80
    s.branch(0x75, &lbl("ret_inf")); // b is finite -> return a (±Inf)
    s.bp_operand(0xf7, 0, -4); // opposite signs?
    s.word(0x8000);
    s.branch(0x75, &lbl("ret_nan")); // (+Inf) + (-Inf) = NaN
    s.relative(0xe9, &lbl("ret_inf"));

    s.label(&lbl("b_is_zero"));
    // |a| >= |b| == 0: if a == 0 too, sign = a_hi & b_hi (only -0 if both -0!)
    s.emit(&[0x30, 0xf6, 0x89, 0xd6, 0x09, 0xc6, 0x09, 0xce]); // si = dl | ax | a_exp(cx)
    s.branch(0x75, &lbl("ret_a"));
    // Both zero:
    s.bp_operand(0x8b, 2, 12);
    s.bp_operand(0x23, 2, 8); // dx = a_hi & b_hi
    s.emit(&[0x81, 0xe2, 0x00, 0x80, 0x31, 0xc0]); // and dx, 0x8000; xor ax, ax
    epilogue(s);

    s.label(&lbl("ret_a"));
    s.bp_operand(0x8b, 0, 10);
    s.bp_operand(0x8b, 2, 12);
    epilogue(s);

    s.label(&lbl("both_sub"));
    // a_exp == 0 && b_exp == 0: DL:AX = a_frac, SI = b_abs_hi (= b_frac_hi), [bp+6] = b_lo
    s.emit(&[0x30, 0xf6]); // xor dh, dh (DX = a_frac_hi)
    s.bp_operand(0xf7, 0, -4); // sub_op?
    s.word(0x8000);
    s.branch(0x75, &lbl("sub_sub"));
    s.bp_operand(0x03, 0, 6); // add ax, b_lo
    s.emit(&[0x11, 0xf2]); // adc dx, si (note: carry into bit 7 = 0x80 promotes cleanly to min-normal!)
    s.bp_operand(0x0b, 2, -2); // or dx, res_sign
    epilogue(s);

    s.label(&lbl("sub_sub"));
    s.bp_operand(0x2b, 0, 6); // sub ax, b_lo
    s.emit(&[0x19, 0xf2]); // sbb dx, si
    s.emit(&[0x89, 0xd6, 0x09, 0xc6]); // or dx | ax == 0?
    s.branch(0x74, &lbl("ret_pos_zero"));
    s.bp_operand(0x0b, 2, -2); // or dx, res_sign
    epilogue(s);

    s.label(&lbl("ret_pos_zero"));
    s.emit(&[0x31, 0xc0, 0x31, 0xd2]);
    epilogue(s);

    s.label(&lbl("ret_nan"));
    s.emit(&[0x31, 0xc0, 0xba, 0xc0, 0x7f]); // 0x7FC0_0000
    epilogue(s);
}

/// Right-shifts 4-word significand `[bp+sig_base..+8]` plus 16-bit guard/sticky `BX`
/// by `CX > 0` bits, preserving exact sticky in `BL` bit 0. Leaves `CX == 0`.
fn emit_f64_shift_right_sticky(s: &mut Segment, prefix: &str, sig_base: i16) {
    let lbl = |t: &str| format!("{prefix}/{t}");

    s.label(&lbl("sh_wlp"));
    s.emit(&[0x83, 0xf9, 16]); // cmp cx, 16
    s.branch(0x7c, &lbl("sh_blp_chk")); // jl sh_blp_chk
    // Word-shift right by 16: new BX = sig0 | (old_BX != 0)
    s.bp_operand(0x8b, 0, sig_base); // mov ax, sig0
    s.emit(&[0x85, 0xdb, 0x74, 0x02, 0x0c, 0x01, 0x89, 0xc3]); // test bx,bx; jz +2; or al,1; mov bx,ax
    s.bp_operand(0x8b, 0, sig_base + 2);
    s.bp_operand(0x89, 0, sig_base);
    s.bp_operand(0x8b, 0, sig_base + 4);
    s.bp_operand(0x89, 0, sig_base + 2);
    s.bp_operand(0x8b, 0, sig_base + 6);
    s.bp_operand(0x89, 0, sig_base + 4);
    s.bp_operand(0xc7, 0, sig_base + 6);
    s.word(0);
    s.emit(&[0x83, 0xe9, 16]); // sub cx, 16
    s.relative(0xe9, &lbl("sh_wlp"));

    s.label(&lbl("sh_blp_chk"));
    s.emit(&[0x85, 0xc9]); // test cx, cx
    s.branch(0x74, &lbl("sh_done"));

    s.label(&lbl("sh_blp"));
    s.bp_operand(0xd1, 5, sig_base + 6); // shr sig3, 1
    s.bp_operand(0xd1, 3, sig_base + 4); // rcr sig2, 1
    s.bp_operand(0xd1, 3, sig_base + 2); // rcr sig1, 1
    s.bp_operand(0xd1, 3, sig_base); // rcr sig0, 1
    s.emit(&[0xd1, 0xdb, 0x73, 3, 0x80, 0xcb, 1, 0x49]); // rcr bx,1; jnc +3; or bl,1; dec cx
    s.branch(0x75, &lbl("sh_blp"));

    s.label(&lbl("sh_done"));
}

/// Shared IEEE-754 RNE round + pack + sret store + epilogue for `f64`.
/// Inputs:
/// - `[bp+sig_base..+8]` = 53-bit significand (`exp==0` -> `sig3<=0x000F`, `exp>=1` -> `0x0010..=0x001F`)
/// - `BX` = 16-bit guard/round/sticky (`bit 15` = round, `bits 14..0 != 0` = sticky)
/// - `CX` (`i16`) = exponent (`0` subnormal, `>= 1` normal)
/// - `[bp+sign_slot]` = `0x0000` or `0x8000`
/// - `[bp+6]` = `sret_ptr`
fn emit_f64_round_pack_ret(s: &mut Segment, prefix: &str, sig_base: i16, sign_slot: i16) {
    let lbl = |t: &str| format!("{prefix}/{t}");

    // Round up iff BX > 0x8000 || (BX == 0x8000 && (sig0 & 1) != 0)
    s.emit(&[0x81, 0xfb, 0x00, 0x80]); // cmp bx, 0x8000
    s.branch(0x72, &lbl("no_rnd")); // jb no_rnd
    s.branch(0x77, &lbl("do_rnd")); // ja do_rnd
    s.bp_operand(0xf7, 0, sig_base); // test word [bp+sig0], 1
    s.word(1);
    s.branch(0x74, &lbl("no_rnd")); // jz no_rnd

    s.label(&lbl("do_rnd"));
    s.bp_operand(0x83, 0, sig_base); // add sig0, 1
    s.emit(&[1]);
    s.bp_operand(0x83, 2, sig_base + 2); // adc sig1, 0
    s.emit(&[0]);
    s.bp_operand(0x83, 2, sig_base + 4); // adc sig2, 0
    s.emit(&[0]);
    s.bp_operand(0x83, 2, sig_base + 6); // adc sig3, 0
    s.emit(&[0]);
    // Check carry into bit 53 (`0x0020_0000_0000_0000`):
    s.bp_operand(0xf7, 0, sig_base + 6);
    s.word(0x0020);
    s.branch(0x74, &lbl("no_rnd"));
    s.bp_operand(0xc7, 0, sig_base + 6); // mov sig3, 0x0010
    s.word(0x0010);
    s.emit(&[0x41]); // inc cx

    s.label(&lbl("no_rnd"));
    // Check overflow: exp >= 2047 -> ±Inf
    s.emit(&[0x81, 0xf9, 0xff, 0x07]); // cmp cx, 2047
    s.branch(0x7d, &lbl("ret_inf")); // jge ret_inf

    // Pack: if exp == 0, sig3 is already subnormal (0..0xF) or promoted min-normal (0x10);
    // else sig3 = (cx << 4) | (sig3 & 0xF).
    s.emit(&[0x85, 0xc9]); // test cx, cx
    s.branch(0x74, &lbl("pack_sign"));
    s.bp_operand(0x83, 4, sig_base + 6); // and word sig3, 0x0f
    s.emit(&[0x0f]);
    s.emit(&[0xd1, 0xe1, 0xd1, 0xe1, 0xd1, 0xe1, 0xd1, 0xe1]); // shl cx, 1 (x4)
    s.bp_operand(0x09, 1, sig_base + 6); // or sig3, cx

    s.label(&lbl("pack_sign"));
    s.bp_operand(0x8b, 0, sign_slot);
    s.bp_operand(0x09, 0, sig_base + 6); // or sig3, sign
    s.bp_operand(0x8b, 3, 6); // mov bx, [bp+6] (sret_ptr)
    for k in 0..4i16 {
        s.bp_operand(0x8b, 0, sig_base + k * 2);
        if k == 0 {
            s.emit(&[0x89, 0x07]); // mov [bx], ax
        } else {
            s.emit(&[0x89, 0x47, (k * 2) as u8]); // mov [bx+2k], ax
        }
    }
    epilogue(s);

    s.label(&lbl("ret_inf"));
    s.bp_operand(0x8b, 3, 6); // mov bx, [bp+6]
    s.emit(&[0x31, 0xc0, 0x89, 0x07, 0x89, 0x47, 2, 0x89, 0x47, 4]);
    s.emit(&[0xb8, 0xf0, 0x7f]); // mov ax, 0x7ff0
    s.bp_operand(0x0b, 0, sign_slot);
    s.emit(&[0x89, 0x47, 6]);
    epilogue(s);
}

/// Pure-8086 exact IEEE-754 RNE `f64` addition (and optional `f64` subtraction entry).
/// Stack: `[bp+6]=sret_ptr, [bp+8..16]=b, [bp+16..24]=a`.
#[allow(dead_code)]
pub fn emit_f64_add_sub(s: &mut Segment, emit_sub: bool) {
    emit_f64_add_sub_impl(s, emit_sub, false);
}

fn emit_f64_add_sub_impl(s: &mut Segment, emit_sub: bool, enable_x87: bool) {
    let name = SoftFloatHelper::F64Add.symbol();
    let lbl = |t: &str| format!("{name}/{t}");

    if emit_sub {
        prologue(s, SoftFloatHelper::F64Sub.symbol(), 22);
        s.bp_operand(0x81, 6, 14); // xor word [bp+14] (b3), 0x8000
        s.word(0x8000);
        s.relative(0xe9, &lbl("body"));
    }

    // Locals:
    // [bp-2]:      res_sign (0x0000 / 0x8000)
    // [bp-4]:      sub_op   (0x0000 / 0x8000)
    // [bp-6]:      a_exp    (i16)
    // [bp-14..-6]: a_sig[0..4] (a_sig0=[bp-14]..a_sig3=[bp-8])
    // [bp-22..-14]: b_sig[0..4] (b_sig0=[bp-22]..b_sig3=[bp-16])
    prologue(s, name, 22);
    s.label(&lbl("body"));
    if enable_x87 {
        emit_x87_f64_fast_path(s, &lbl("x87_soft"), 0x46, false);
    }

    // sub_op = (a3 ^ b3) & 0x8000 -> [bp-4]
    s.bp_operand(0x8b, 0, 22);
    s.bp_operand(0x33, 0, 14);
    s.emit(&[0x25, 0x00, 0x80]);
    s.bp_operand(0x89, 0, -4);

    // Swap a and b in-place on stack if |a| < |b| so |a| >= |b| ALWAYS!
    s.bp_operand(0x8b, 0, 22); // a3
    s.bp_operand(0x8b, 2, 14); // b3
    s.emit(&[0x25, 0xff, 0x7f, 0x81, 0xe2, 0xff, 0x7f, 0x39, 0xd0]); // mask & cmp a3_abs, b3_abs
    s.branch(0x77, &lbl("no_swap"));
    s.branch(0x72, &lbl("do_swap"));
    for k in (0..3i16).rev() {
        s.bp_operand(0x8b, 0, 16 + k * 2);
        s.bp_operand(0x3b, 0, 8 + k * 2);
        s.branch(0x77, &lbl("no_swap"));
        s.branch(0x72, &lbl("do_swap"));
    }
    s.relative(0xe9, &lbl("no_swap"));

    s.label(&lbl("do_swap"));
    for k in 0..4i16 {
        s.bp_operand(0x8b, 0, 16 + k * 2);
        s.bp_operand(0x87, 0, 8 + k * 2);
        s.bp_operand(0x89, 0, 16 + k * 2);
    }
    s.label(&lbl("no_swap"));

    // res_sign = a3 & 0x8000 -> [bp-2]
    s.bp_operand(0x8b, 0, 22);
    s.emit(&[0x25, 0x00, 0x80]);
    s.bp_operand(0x89, 0, -2);

    // Extract a_exp -> CX ([bp-6]), copy a_frac -> a_sig[0..4] ([bp-14..-6])
    s.bp_operand(0x8b, 0, 22);
    s.emit(&[0x25, 0xff, 0x7f, 0x89, 0xc1]); // ax = a3_abs; cx = ax
    s.emit(&[0xd1, 0xe9, 0xd1, 0xe9, 0xd1, 0xe9, 0xd1, 0xe9]); // cx = a_exp (>> 4)
    s.bp_operand(0x89, 1, -6);
    s.emit(&[0x25, 0x0f, 0x00]); // ax = a3_frac
    s.bp_operand(0x89, 0, -8); // a_sig3
    for k in 0..3i16 {
        s.bp_operand(0x8b, 0, 16 + k * 2);
        s.bp_operand(0x89, 0, -14 + k * 2);
    }

    // Special case: a_exp == 2047 (Inf or NaN)
    s.emit(&[0x81, 0xf9, 0xff, 0x07]);
    s.branch(0x74, &lbl("a_inf_nan"));

    // Special case: b_abs == 0
    s.bp_operand(0x8b, 0, 14);
    s.emit(&[0x25, 0xff, 0x7f]);
    s.bp_operand(0x0b, 0, 12);
    s.bp_operand(0x0b, 0, 10);
    s.bp_operand(0x0b, 0, 8);
    s.branch(0x74, &lbl("b_is_zero"));

    // Special case: a_exp == 0 (both a and b subnormal!)
    s.emit(&[0x85, 0xc9]);
    s.branch(0x74, &lbl("both_sub"));

    // Normal a: set implicit bit 52 on a_sig3
    s.bp_operand(0x83, 1, -8); // or word a_sig3, 0x10
    s.emit(&[0x10]);

    // Extract b_exp -> DX, b_sig -> [bp-22..-14]
    s.bp_operand(0x8b, 0, 14);
    s.emit(&[0x25, 0xff, 0x7f, 0x89, 0xc2]); // dx = b3_abs
    s.emit(&[0xd1, 0xea, 0xd1, 0xea, 0xd1, 0xea, 0xd1, 0xea]); // dx = b_exp
    s.emit(&[0x25, 0x0f, 0x00]); // ax = b3_frac
    s.emit(&[0x85, 0xd2]); // test dx, dx
    s.branch(0x74, &lbl("b_sub"));
    s.emit(&[0x0d, 0x10, 0x00]); // or ax, 0x10
    s.relative(0xe9, &lbl("b_ready"));
    s.label(&lbl("b_sub"));
    s.emit(&[0xba, 1, 0]); // mov dx, 1 (subnormal effective exponent)
    s.label(&lbl("b_ready"));
    s.bp_operand(0x89, 0, -16); // b_sig3
    for k in 0..3i16 {
        s.bp_operand(0x8b, 0, 8 + k * 2);
        s.bp_operand(0x89, 0, -22 + k * 2);
    }

    // diff = a_exp (CX) - b_exp (DX) >= 0
    s.emit(&[0x29, 0xd1, 0x31, 0xdb]); // sub cx, dx; xor bx, bx (guard = 0)
    s.emit(&[0x85, 0xc9]);
    s.branch(0x74, &lbl("aligned"));
    s.emit(&[0x83, 0xf9, 56]); // cmp cx, 56
    s.branch(0x7c, &lbl("do_align"));
    // diff >= 56: b_sig = 0, sticky BX = 1
    for k in 0..4i16 {
        s.bp_operand(0xc7, 0, -22 + k * 2);
        s.word(0);
    }
    s.emit(&[0xbb, 1, 0]);
    s.relative(0xe9, &lbl("aligned"));

    s.label(&lbl("do_align"));
    emit_f64_shift_right_sticky(s, &lbl("al"), -22);

    s.label(&lbl("aligned"));
    s.bp_operand(0x8b, 1, -6); // mov cx, a_exp
    s.bp_operand(0xf7, 0, -4); // test sub_op, 0x8000
    s.word(0x8000);
    s.branch(0x75, &lbl("do_sub"));

    // --- Same-sign addition: a_sig += b_sig ---
    for k in 0..4i16 {
        s.bp_operand(0x8b, 0, -22 + k * 2);
        s.bp_operand(if k == 0 { 0x01 } else { 0x11 }, 0, -14 + k * 2);
    }
    // Carry into bit 53 (0x0020)?
    s.bp_operand(0xf7, 0, -8);
    s.word(0x0020);
    s.branch(0x74, &lbl("do_pack"));
    // Shift right by 1 with sticky into BX, exp += 1
    s.bp_operand(0xd1, 5, -8);
    s.bp_operand(0xd1, 3, -10);
    s.bp_operand(0xd1, 3, -12);
    s.bp_operand(0xd1, 3, -14);
    s.emit(&[0xd1, 0xdb, 0x73, 3, 0x80, 0xcb, 1, 0x41]); // rcr bx,1; jnc +3; or bl,1; inc cx
    s.relative(0xe9, &lbl("do_pack"));

    // --- Opposite-sign subtraction: (a_sig : 0) - (b_sig : BX) ---
    s.label(&lbl("do_sub"));
    s.emit(&[0xf7, 0xdb]); // neg bx (CF = bx != 0)
    for k in 0..4i16 {
        s.bp_operand(0x8b, 0, -22 + k * 2);
        s.bp_operand(0x19, 0, -14 + k * 2); // sbb a_sig[k], b_sig[k]
    }
    // Exact cancellation check: (a_sig0 | a_sig1 | a_sig2 | a_sig3 | bx) == 0 -> +0.0
    s.emit(&[0x89, 0xd8]); // mov ax, bx
    for k in 0..4i16 {
        s.bp_operand(0x0b, 0, -14 + k * 2);
    }
    s.branch(0x74, &lbl("ret_pos_zero"));

    // Normalize left while (a_sig3 & 0x10) == 0 && cx > 1
    s.label(&lbl("norm_lp"));
    s.bp_operand(0xf7, 0, -8);
    s.word(0x0010);
    s.branch(0x75, &lbl("do_pack"));
    s.emit(&[0x83, 0xf9, 1]);
    s.branch(0x76, &lbl("norm_sub"));
    s.emit(&[0xd1, 0xe3]); // shl bx, 1
    for k in 0..4i16 {
        s.bp_operand(0xd1, 2, -14 + k * 2); // rcl a_sig[k], 1
    }
    s.emit(&[0x49]); // dec cx
    s.relative(0xe9, &lbl("norm_lp"));

    s.label(&lbl("norm_sub"));
    s.emit(&[0x31, 0xc9]); // xor cx, cx (dropped into subnormal)

    s.label(&lbl("do_pack"));
    emit_f64_round_pack_ret(s, name, -14, -2);

    // --- Special cases ---
    s.label(&lbl("a_inf_nan"));
    s.bp_operand(0x8b, 0, -8);
    s.bp_operand(0x0b, 0, -10);
    s.bp_operand(0x0b, 0, -12);
    s.bp_operand(0x0b, 0, -14);
    s.branch(0x75, &lbl("ret_nan"));
    // a is ±Inf: if b is also ±Inf with opposite sign -> NaN
    s.bp_operand(0x8b, 0, 14);
    s.emit(&[0x25, 0xff, 0x7f, 0x3d, 0xf0, 0x7f]);
    s.branch(0x75, &lbl("ret_inf"));
    s.bp_operand(0xf7, 0, -4);
    s.word(0x8000);
    s.branch(0x75, &lbl("ret_nan"));
    s.relative(0xe9, &lbl("ret_inf"));

    s.label(&lbl("b_is_zero"));
    s.bp_operand(0x8b, 0, -8);
    s.bp_operand(0x0b, 0, -10);
    s.bp_operand(0x0b, 0, -12);
    s.bp_operand(0x0b, 0, -14);
    s.emit(&[0x09, 0xc8]); // or ax, a_exp(cx)
    s.branch(0x75, &lbl("ret_a"));
    // Both zero: sign = a3 & b3 & 0x8000
    s.bp_operand(0x8b, 3, 6);
    s.emit(&[0x31, 0xc0, 0x89, 0x07, 0x89, 0x47, 2, 0x89, 0x47, 4]);
    s.bp_operand(0x8b, 0, 22);
    s.bp_operand(0x23, 0, 14);
    s.emit(&[0x25, 0x00, 0x80, 0x89, 0x47, 6]);
    epilogue(s);

    s.label(&lbl("ret_a"));
    s.bp_operand(0x8b, 3, 6);
    for k in 0..4i16 {
        s.bp_operand(0x8b, 0, 16 + k * 2);
        if k == 0 {
            s.emit(&[0x89, 0x07]);
        } else {
            s.emit(&[0x89, 0x47, (k * 2) as u8]);
        }
    }
    epilogue(s);

    s.label(&lbl("both_sub"));
    // Both subnormal: a_sig = a_frac, b_frac = b0..b2 plus (b3 & 0x000F) pre-masked in DX
    // so no instruction inside the ADD/ADC or SUB/SBB chain clobbers CF!
    s.bp_operand(0x8b, 2, 14); // mov dx, b3
    s.emit(&[0x81, 0xe2, 0x0f, 0x00]); // and dx, 0x000f
    s.bp_operand(0xf7, 0, -4);
    s.word(0x8000);
    s.branch(0x75, &lbl("sub_sub"));
    for k in 0..3i16 {
        s.bp_operand(0x8b, 0, 8 + k * 2);
        s.bp_operand(if k == 0 { 0x01 } else { 0x11 }, 0, -14 + k * 2);
    }
    s.bp_operand(0x11, 2, -8); // adc a_sig3, dx
    s.relative(0xe9, &lbl("pack_sign"));

    s.label(&lbl("sub_sub"));
    for k in 0..3i16 {
        s.bp_operand(0x8b, 0, 8 + k * 2);
        s.bp_operand(if k == 0 { 0x29 } else { 0x19 }, 0, -14 + k * 2);
    }
    s.bp_operand(0x19, 2, -8); // sbb a_sig3, dx
    s.bp_operand(0x8b, 0, -14);
    s.bp_operand(0x0b, 0, -12);
    s.bp_operand(0x0b, 0, -10);
    s.bp_operand(0x0b, 0, -8);
    s.branch(0x74, &lbl("ret_pos_zero"));
    s.relative(0xe9, &lbl("pack_sign"));

    s.label(&lbl("ret_pos_zero"));
    s.bp_operand(0x8b, 3, 6);
    s.emit(&[
        0x31, 0xc0, 0x89, 0x07, 0x89, 0x47, 2, 0x89, 0x47, 4, 0x89, 0x47, 6,
    ]);
    epilogue(s);

    s.label(&lbl("ret_nan"));
    s.bp_operand(0x8b, 3, 6);
    s.emit(&[0x31, 0xc0, 0x89, 0x07, 0x89, 0x47, 2, 0x89, 0x47, 4]);
    s.emit(&[0xc7, 0x47, 6]);
    s.word(0x7ff8);
    epilogue(s);
}

/// Pure-8086 exact IEEE-754 RNE `f32` division (24+1 restoring binary long division).
/// Stack: `[bp+6]=b_lo, [bp+8]=b_hi, [bp+10]=a_lo, [bp+12]=a_hi`.
/// Returns `DX:AX`.
#[allow(dead_code)]
pub fn emit_f32_div(s: &mut Segment) {
    emit_f32_div_impl(s, false);
}

fn emit_f32_div_impl(s: &mut Segment, enable_x87: bool) {
    let name = SoftFloatHelper::F32Div.symbol();
    let lbl = |t: &str| format!("{name}/{t}");

    // Locals:
    // [bp-2]:  sign (0x0000 / 0x8000)
    // [bp-4]:  exp  (i16)
    // [bp-6]:  a_sig_hi / rem_hi (u16)
    // [bp-8]:  a_sig_lo / rem_lo (u16)
    // [bp-10]: b_sig_hi (u16)
    // [bp-12]: b_sig_lo (u16)
    // [bp-14]: q_hi (u16)
    // [bp-16]: q_lo (u16)
    prologue(s, name, 16);
    if enable_x87 {
        emit_x87_f32_fast_path(s, &lbl("x87_soft"), 0x76, true);
    }

    // sign = (a_hi ^ b_hi) & 0x8000
    s.bp_operand(0x8b, 0, 12);
    s.bp_operand(0x33, 0, 8);
    s.emit(&[0x25, 0x00, 0x80]);
    s.bp_operand(0x89, 0, -2);

    // Extract a_exp -> CX, a_frac -> [bp-6]:[bp-8]
    s.bp_operand(0x8b, 2, 12);
    s.emit(&[
        0x81, 0xe2, 0xff, 0x7f, 0x89, 0xd1, 0xd1, 0xe1, 0x88, 0xe9, 0x30, 0xed,
    ]);
    s.emit(&[0x81, 0xe2, 0x7f, 0x00]);
    s.bp_operand(0x89, 2, -6);
    s.bp_operand(0x8b, 0, 10);
    s.bp_operand(0x89, 0, -8);

    // Extract b_exp -> SI, b_frac -> [bp-10]:[bp-12]
    s.bp_operand(0x8b, 0, 8);
    s.emit(&[
        0x25, 0xff, 0x7f, 0x89, 0xc2, 0xd1, 0xe0, 0x88, 0xe0, 0x30, 0xe4, 0x89, 0xc6,
    ]);
    s.emit(&[0x81, 0xe2, 0x7f, 0x00]);
    s.bp_operand(0x89, 2, -10);
    s.bp_operand(0x8b, 0, 6);
    s.bp_operand(0x89, 0, -12);

    // Special cases: Inf / NaN
    s.emit(&[0x81, 0xf9, 0xff, 0x00]); // cmp a_exp, 255
    s.branch(0x74, &lbl("a_inf_nan"));
    s.emit(&[0x81, 0xfe, 0xff, 0x00]); // cmp b_exp, 255
    s.branch(0x74, &lbl("b_inf_nan"));

    // Check b == 0 (0/0 -> NaN, nonzero/0 -> ±Inf)
    s.bp_operand(0x8b, 0, -10);
    s.bp_operand(0x0b, 0, -12);
    s.emit(&[0x09, 0xf0]); // or ax, b_exp
    s.branch(0x74, &lbl("b_is_zero"));

    // Check a == 0 (0/nonzero -> ±0.0)
    s.bp_operand(0x8b, 0, -6);
    s.bp_operand(0x0b, 0, -8);
    s.emit(&[0x09, 0xc8]); // or ax, a_exp
    s.branch(0x74, &lbl("ret_zero"));

    // Normalize a
    s.emit(&[0x85, 0xc9]);
    s.branch(0x74, &lbl("a_sub"));
    s.bp_operand(0x81, 1, -6);
    s.word(0x0080);
    s.relative(0xe9, &lbl("a_norm"));
    s.label(&lbl("a_sub"));
    s.emit(&[0xb9, 1, 0]);
    s.label(&lbl("a_sub_lp"));
    s.bp_operand(0xd1, 4, -8);
    s.bp_operand(0xd1, 2, -6);
    s.emit(&[0x49]);
    s.bp_operand(0xf7, 0, -6);
    s.word(0x0080);
    s.branch(0x74, &lbl("a_sub_lp"));
    s.label(&lbl("a_norm"));

    // Normalize b
    s.emit(&[0x85, 0xf6]);
    s.branch(0x74, &lbl("b_sub"));
    s.bp_operand(0x81, 1, -10);
    s.word(0x0080);
    s.relative(0xe9, &lbl("b_norm"));
    s.label(&lbl("b_sub"));
    s.emit(&[0xbe, 1, 0]);
    s.label(&lbl("b_sub_lp"));
    s.bp_operand(0xd1, 4, -12);
    s.bp_operand(0xd1, 2, -10);
    s.emit(&[0x4e]);
    s.bp_operand(0xf7, 0, -10);
    s.word(0x0080);
    s.branch(0x74, &lbl("b_sub_lp"));
    s.label(&lbl("b_norm"));

    // exp = a_exp - b_exp + 127
    s.emit(&[0x29, 0xf1, 0x83, 0xc1, 127]); // sub cx, si; add cx, 127

    // Pre-align: if a_sig < b_sig, shift a_sig <<= 1 and exp -= 1 so 1 <= a_sig/b_sig < 2!
    s.bp_operand(0x8b, 2, -6); // dx = a_sig_hi
    s.bp_operand(0x8b, 0, -8); // ax = a_sig_lo
    s.bp_operand(0x3b, 2, -10); // cmp dx, b_sig_hi
    s.branch(0x77, &lbl("aligned"));
    s.branch(0x72, &lbl("pre_shl"));
    s.bp_operand(0x3b, 0, -12); // cmp ax, b_sig_lo
    s.branch(0x73, &lbl("aligned"));
    s.label(&lbl("pre_shl"));
    s.emit(&[0xd1, 0xe0, 0xd1, 0xd2, 0x49]); // shl ax, 1; rcl dx, 1; dec cx
    s.label(&lbl("aligned"));
    s.bp_operand(0x89, 1, -4); // [bp-4] = exp

    // 24 restoring binary division iterations in registers:
    // DX:AX = rem, SI:DI = q (zeroed), CX = 24
    s.emit(&[0x31, 0xf6, 0x31, 0xff, 0xb9, 24, 0]); // xor si,si; xor di,di; mov cx, 24
    s.label(&lbl("div_lp"));
    s.emit(&[0xd1, 0xe7, 0xd1, 0xd6]); // shl di, 1; rcl si, 1 (q <<= 1)
    s.bp_operand(0x3b, 2, -10); // cmp dx, b_hi
    s.branch(0x72, &lbl("div_skip"));
    s.branch(0x77, &lbl("div_sub"));
    s.bp_operand(0x3b, 0, -12); // cmp ax, b_lo
    s.branch(0x72, &lbl("div_skip"));
    s.label(&lbl("div_sub"));
    s.bp_operand(0x2b, 0, -12); // sub ax, b_lo
    s.bp_operand(0x1b, 2, -10); // sbb dx, b_hi
    s.emit(&[0x47]); // inc di (set q bit 0)
    s.label(&lbl("div_skip"));
    s.emit(&[0xd1, 0xe0, 0xd1, 0xd2, 0x49]); // shl ax, 1; rcl dx, 1; dec cx
    s.branch(0x75, &lbl("div_lp"));

    // Step 25 (round bit + exact sticky):
    s.emit(&[0x31, 0xdb]); // xor bx, bx
    s.bp_operand(0x3b, 2, -10); // cmp dx, b_hi
    s.branch(0x72, &lbl("r_skip"));
    s.branch(0x77, &lbl("r_sub"));
    s.bp_operand(0x3b, 0, -12); // cmp ax, b_lo
    s.branch(0x72, &lbl("r_skip"));
    s.label(&lbl("r_sub"));
    s.bp_operand(0x2b, 0, -12);
    s.bp_operand(0x1b, 2, -10);
    s.emit(&[0xbb, 0x00, 0x80]); // mov bx, 0x8000 (round bit = 1)
    s.label(&lbl("r_skip"));
    s.emit(&[0x09, 0xc2]); // or dx, ax (rem != 0?)
    s.branch(0x74, &lbl("rem_z"));
    s.emit(&[0x80, 0xcb, 1]); // or bl, 1 (sticky = 1)
    s.label(&lbl("rem_z"));

    // Move q (SI:DI) -> DL:AX and load exp -> CX
    s.emit(&[0x89, 0xf2, 0x89, 0xf8]); // mov dx, si; mov ax, di
    s.bp_operand(0x8b, 1, -4); // mov cx, exp

    // Subnormal handling if exp <= 0
    s.emit(&[0x85, 0xc9]);
    s.branch(0x7f, &lbl("do_pack"));
    s.emit(&[0xf7, 0xd9, 0x41, 0x83, 0xf9, 25]); // neg cx; inc cx; cmp cx, 25
    s.branch(0x7c, &lbl("sub_sh_lp"));
    s.relative(0xe9, &lbl("ret_zero"));
    s.label(&lbl("sub_sh_lp"));
    s.emit(&[
        0xd0, 0xea, 0xd1, 0xd8, 0xd1, 0xdb, 0x73, 3, 0x80, 0xcb, 1, 0x49,
    ]);
    s.branch(0x75, &lbl("sub_sh_lp"));

    s.label(&lbl("do_pack"));
    emit_f32_round_pack_ret(s, name, -2);

    // --- Special cases ---
    s.label(&lbl("a_inf_nan"));
    s.bp_operand(0x8b, 0, -6);
    s.bp_operand(0x0b, 0, -8);
    s.branch(0x75, &lbl("ret_nan"));
    // a is ±Inf: if b_exp == 255 (Inf or NaN) -> NaN, else ±Inf
    s.emit(&[0x81, 0xfe, 0xff, 0x00]);
    s.branch(0x74, &lbl("ret_nan"));
    s.relative(0xe9, &lbl("ret_inf"));

    s.label(&lbl("b_inf_nan"));
    // b_exp == 255, a_exp < 255: if b_frac != 0 -> NaN, else ±0.0
    s.bp_operand(0x8b, 0, -10);
    s.bp_operand(0x0b, 0, -12);
    s.branch(0x75, &lbl("ret_nan"));
    s.relative(0xe9, &lbl("ret_zero"));

    s.label(&lbl("b_is_zero"));
    s.bp_operand(0x8b, 0, -6);
    s.bp_operand(0x0b, 0, -8);
    s.emit(&[0x09, 0xc8]); // or ax, a_exp
    s.branch(0x74, &lbl("ret_nan")); // 0 / 0 = NaN
    s.relative(0xe9, &lbl("ret_inf")); // nonzero / 0 = ±Inf

    s.label(&lbl("ret_zero"));
    s.emit(&[0x31, 0xc0]);
    s.bp_operand(0x8b, 2, -2);
    epilogue(s);

    s.label(&lbl("ret_nan"));
    s.emit(&[0x31, 0xc0, 0xba, 0xc0, 0x7f]);
    epilogue(s);
}

/// Pure-8086 exact IEEE-754 RNE `f64` division (53+1 restoring binary long division).
/// Stack: `[bp+6]=sret_ptr, [bp+8..16]=b, [bp+16..24]=a`.
#[allow(dead_code)]
pub fn emit_f64_div(s: &mut Segment) {
    emit_f64_div_impl(s, false);
}

fn emit_f64_div_impl(s: &mut Segment, enable_x87: bool) {
    let name = SoftFloatHelper::F64Div.symbol();
    let lbl = |t: &str| format!("{name}/{t}");

    // Locals:
    // [bp-2]:       sign (0x0000 / 0x8000)
    // [bp-4]:       exp  (i16)
    // [bp-12..-4]:  rem[0..4] (a_sig -> rem0=[bp-12]..rem3=[bp-6])
    // [bp-20..-12]: b_sig[0..4] (b0=[bp-20]..b3=[bp-14])
    // [bp-28..-20]: q[0..4] (q0=[bp-28]..q3=[bp-22])
    prologue(s, name, 28);
    if enable_x87 {
        emit_x87_f64_fast_path(s, &lbl("x87_soft"), 0x76, true);
    }

    // sign = (a3 ^ b3) & 0x8000
    s.bp_operand(0x8b, 0, 22);
    s.bp_operand(0x33, 0, 14);
    s.emit(&[0x25, 0x00, 0x80]);
    s.bp_operand(0x89, 0, -2);

    // Extract a_exp -> CX, a_frac -> rem[0..4]
    s.bp_operand(0x8b, 0, 22);
    s.emit(&[0x25, 0xff, 0x7f, 0x89, 0xc1]);
    s.emit(&[0xd1, 0xe9, 0xd1, 0xe9, 0xd1, 0xe9, 0xd1, 0xe9]);
    s.emit(&[0x25, 0x0f, 0x00]);
    s.bp_operand(0x89, 0, -6);
    for k in 0..3i16 {
        s.bp_operand(0x8b, 0, 16 + k * 2);
        s.bp_operand(0x89, 0, -12 + k * 2);
    }

    // Extract b_exp -> SI, b_frac -> b_sig[0..4]
    s.bp_operand(0x8b, 0, 14);
    s.emit(&[0x25, 0xff, 0x7f, 0x89, 0xc6]);
    s.emit(&[0xd1, 0xee, 0xd1, 0xee, 0xd1, 0xee, 0xd1, 0xee]);
    s.emit(&[0x25, 0x0f, 0x00]);
    s.bp_operand(0x89, 0, -14);
    for k in 0..3i16 {
        s.bp_operand(0x8b, 0, 8 + k * 2);
        s.bp_operand(0x89, 0, -20 + k * 2);
    }

    // Special cases: Inf / NaN
    s.emit(&[0x81, 0xf9, 0xff, 0x07]);
    s.branch(0x74, &lbl("a_inf_nan"));
    s.emit(&[0x81, 0xfe, 0xff, 0x07]);
    s.branch(0x74, &lbl("b_inf_nan"));

    // Check b == 0
    s.emit(&[0x89, 0xf0]);
    for k in 0..4i16 {
        s.bp_operand(0x0b, 0, -20 + k * 2);
    }
    s.branch(0x74, &lbl("b_is_zero"));

    // Check a == 0
    s.emit(&[0x89, 0xc8]);
    for k in 0..4i16 {
        s.bp_operand(0x0b, 0, -12 + k * 2);
    }
    s.branch(0x74, &lbl("ret_zero"));

    // Normalize a
    s.emit(&[0x85, 0xc9]);
    s.branch(0x74, &lbl("a_sub"));
    s.bp_operand(0x83, 1, -6);
    s.emit(&[0x10]);
    s.relative(0xe9, &lbl("a_norm"));
    s.label(&lbl("a_sub"));
    s.emit(&[0xb9, 1, 0]);
    s.label(&lbl("a_sub_lp"));
    s.bp_operand(0xd1, 4, -12);
    s.bp_operand(0xd1, 2, -10);
    s.bp_operand(0xd1, 2, -8);
    s.bp_operand(0xd1, 2, -6);
    s.emit(&[0x49]);
    s.bp_operand(0xf7, 0, -6);
    s.word(0x0010);
    s.branch(0x74, &lbl("a_sub_lp"));
    s.label(&lbl("a_norm"));

    // Normalize b
    s.emit(&[0x85, 0xf6]);
    s.branch(0x74, &lbl("b_sub"));
    s.bp_operand(0x83, 1, -14);
    s.emit(&[0x10]);
    s.relative(0xe9, &lbl("b_norm"));
    s.label(&lbl("b_sub"));
    s.emit(&[0xbe, 1, 0]);
    s.label(&lbl("b_sub_lp"));
    s.bp_operand(0xd1, 4, -20);
    s.bp_operand(0xd1, 2, -18);
    s.bp_operand(0xd1, 2, -16);
    s.bp_operand(0xd1, 2, -14);
    s.emit(&[0x4e]);
    s.bp_operand(0xf7, 0, -14);
    s.word(0x0010);
    s.branch(0x74, &lbl("b_sub_lp"));
    s.label(&lbl("b_norm"));

    // exp = a_exp - b_exp + 1023
    s.emit(&[0x29, 0xf1, 0x81, 0xc1, 0xff, 0x03]); // sub cx, si; add cx, 1023

    // Pre-align: if rem < b_sig, shift rem <<= 1 and exp -= 1
    for k in (0..4i16).rev() {
        s.bp_operand(0x8b, 0, -12 + k * 2);
        s.bp_operand(0x3b, 0, -20 + k * 2);
        s.branch(0x77, &lbl("aligned"));
        s.branch(0x72, &lbl("pre_shl"));
    }
    s.relative(0xe9, &lbl("aligned"));
    s.label(&lbl("pre_shl"));
    s.bp_operand(0xd1, 4, -12);
    s.bp_operand(0xd1, 2, -10);
    s.bp_operand(0xd1, 2, -8);
    s.bp_operand(0xd1, 2, -6);
    s.emit(&[0x49]); // dec cx
    s.label(&lbl("aligned"));
    s.bp_operand(0x89, 1, -4); // [bp-4] = exp

    // Zero q[0..4] and run 53 restoring binary division iterations!
    for k in 0..4i16 {
        s.bp_operand(0xc7, 0, -28 + k * 2);
        s.word(0);
    }
    s.emit(&[0xb9, 53, 0]); // mov cx, 53
    s.label(&lbl("div_lp"));
    s.bp_operand(0xd1, 4, -28); // shl q0, 1
    s.bp_operand(0xd1, 2, -26); // rcl q1, 1
    s.bp_operand(0xd1, 2, -24); // rcl q2, 1
    s.bp_operand(0xd1, 2, -22); // rcl q3, 1
    for k in (0..4i16).rev() {
        s.bp_operand(0x8b, 0, -12 + k * 2);
        s.bp_operand(0x3b, 0, -20 + k * 2);
        s.branch(0x72, &lbl("div_skip"));
        if k > 0 {
            s.branch(0x77, &lbl("div_sub"));
        }
    }
    s.label(&lbl("div_sub"));
    for k in 0..4i16 {
        s.bp_operand(0x8b, 0, -20 + k * 2);
        s.bp_operand(if k == 0 { 0x29 } else { 0x19 }, 0, -12 + k * 2); // sub/sbb rem[k], b[k]
    }
    s.bp_operand(0x83, 1, -28); // or word q0, 1
    s.emit(&[1]);
    s.label(&lbl("div_skip"));
    s.bp_operand(0xd1, 4, -12); // shl rem0, 1
    s.bp_operand(0xd1, 2, -10);
    s.bp_operand(0xd1, 2, -8);
    s.bp_operand(0xd1, 2, -6);
    s.emit(&[0x49]); // dec cx
    s.branch(0x75, &lbl("div_lp"));

    // Step 54 (round bit in BX bit 15 + exact sticky in BL bit 0):
    s.emit(&[0x31, 0xdb]); // xor bx, bx
    for k in (0..4i16).rev() {
        s.bp_operand(0x8b, 0, -12 + k * 2);
        s.bp_operand(0x3b, 0, -20 + k * 2);
        s.branch(0x72, &lbl("r_skip"));
        if k > 0 {
            s.branch(0x77, &lbl("r_sub"));
        }
    }
    s.label(&lbl("r_sub"));
    for k in 0..4i16 {
        s.bp_operand(0x8b, 0, -20 + k * 2);
        s.bp_operand(if k == 0 { 0x29 } else { 0x19 }, 0, -12 + k * 2);
    }
    s.emit(&[0xbb, 0x00, 0x80]); // mov bx, 0x8000
    s.label(&lbl("r_skip"));
    s.bp_operand(0x8b, 0, -12);
    s.bp_operand(0x0b, 0, -10);
    s.bp_operand(0x0b, 0, -8);
    s.bp_operand(0x0b, 0, -6);
    s.branch(0x74, &lbl("rem_z"));
    s.emit(&[0x80, 0xcb, 1]); // or bl, 1
    s.label(&lbl("rem_z"));

    // Subnormal handling if exp <= 0
    s.bp_operand(0x8b, 1, -4); // mov cx, exp
    s.emit(&[0x85, 0xc9]);
    s.branch(0x7f, &lbl("do_pack"));
    s.emit(&[0xf7, 0xd9, 0x41, 0x83, 0xf9, 54]);
    s.branch(0x7c, &lbl("do_sub_sh"));
    s.relative(0xe9, &lbl("ret_zero"));
    s.label(&lbl("do_sub_sh"));
    emit_f64_shift_right_sticky(s, &lbl("sub"), -28);

    s.label(&lbl("do_pack"));
    emit_f64_round_pack_ret(s, name, -28, -2);

    // --- Special cases ---
    s.label(&lbl("a_inf_nan"));
    s.bp_operand(0x8b, 0, -6);
    s.bp_operand(0x0b, 0, -8);
    s.bp_operand(0x0b, 0, -10);
    s.bp_operand(0x0b, 0, -12);
    s.branch(0x75, &lbl("ret_nan"));
    s.emit(&[0x81, 0xfe, 0xff, 0x07]);
    s.branch(0x74, &lbl("ret_nan"));
    s.relative(0xe9, &lbl("ret_inf"));

    s.label(&lbl("b_inf_nan"));
    s.bp_operand(0x8b, 0, -14);
    s.bp_operand(0x0b, 0, -16);
    s.bp_operand(0x0b, 0, -18);
    s.bp_operand(0x0b, 0, -20);
    s.branch(0x75, &lbl("ret_nan"));
    s.relative(0xe9, &lbl("ret_zero"));

    s.label(&lbl("b_is_zero"));
    s.emit(&[0x89, 0xc8]);
    for k in 0..4i16 {
        s.bp_operand(0x0b, 0, -12 + k * 2);
    }
    s.branch(0x74, &lbl("ret_nan"));
    s.relative(0xe9, &lbl("ret_inf"));

    s.label(&lbl("ret_zero"));
    s.bp_operand(0x8b, 3, 6);
    s.emit(&[0x31, 0xc0, 0x89, 0x07, 0x89, 0x47, 2, 0x89, 0x47, 4]);
    s.bp_operand(0x8b, 0, -2);
    s.emit(&[0x89, 0x47, 6]);
    epilogue(s);

    s.label(&lbl("ret_nan"));
    s.bp_operand(0x8b, 3, 6);
    s.emit(&[0x31, 0xc0, 0x89, 0x07, 0x89, 0x47, 2, 0x89, 0x47, 4]);
    s.emit(&[0xc7, 0x47, 6]);
    s.word(0x7ff8);
    epilogue(s);
}

/// Pure-8086 exact IEEE-754 RNE `f64` multiply.
/// Stack: `[bp+6]=sret_ptr, [bp+8..16]=b, [bp+16..24]=a`.
#[allow(dead_code)]
pub fn emit_f64_mul(s: &mut Segment) {
    emit_f64_mul_impl(s, false);
}

fn emit_f64_mul_impl(s: &mut Segment, enable_x87: bool) {
    let name = SoftFloatHelper::F64Mul.symbol();
    let lbl = |t: &str| format!("{name}/{t}");

    // Locals:
    // [bp-2]:       sign (0x0000 / 0x8000)
    // [bp-4]:       exp (i16)
    // [bp-12..-4]:  a_sig[0..4] (a0=[bp-12], a1=[bp-10], a2=[bp-8], a3=[bp-6])
    // [bp-20..-12]: b_sig[0..4] (b0=[bp-20], b1=[bp-18], b2=[bp-16], b3=[bp-14])
    // [bp-34..-20]: p[0..7]     (p0=[bp-34]..p3=[bp-28]..p6=[bp-22])
    prologue(s, name, 34);
    if enable_x87 {
        emit_x87_f64_fast_path(s, &lbl("x87_soft"), 0x4e, true);
    }

    // sign = (a3 ^ b3) & 0x8000
    s.bp_operand(0x8b, 0, 22);
    s.bp_operand(0x33, 0, 14);
    s.emit(&[0x25, 0x00, 0x80]);
    s.bp_operand(0x89, 0, -2);

    // Extract a_exp -> CX, a_frac -> a_sig[0..4]
    s.bp_operand(0x8b, 0, 22);
    s.emit(&[0x25, 0xff, 0x7f, 0x89, 0xc1]);
    s.emit(&[0xd1, 0xe9, 0xd1, 0xe9, 0xd1, 0xe9, 0xd1, 0xe9]); // cx = a_exp
    s.emit(&[0x25, 0x0f, 0x00]);
    s.bp_operand(0x89, 0, -6); // a_sig3
    for k in 0..3i16 {
        s.bp_operand(0x8b, 0, 16 + k * 2);
        s.bp_operand(0x89, 0, -12 + k * 2);
    }

    // Extract b_exp -> SI, b_frac -> b_sig[0..4]
    s.bp_operand(0x8b, 0, 14);
    s.emit(&[0x25, 0xff, 0x7f, 0x89, 0xc6]);
    s.emit(&[0xd1, 0xee, 0xd1, 0xee, 0xd1, 0xee, 0xd1, 0xee]); // si = b_exp
    s.emit(&[0x25, 0x0f, 0x00]);
    s.bp_operand(0x89, 0, -14); // b_sig3
    for k in 0..3i16 {
        s.bp_operand(0x8b, 0, 8 + k * 2);
        s.bp_operand(0x89, 0, -20 + k * 2);
    }

    // Check Inf / NaN on a or b
    s.emit(&[0x81, 0xf9, 0xff, 0x07]); // cmp cx, 2047
    s.branch(0x74, &lbl("a_inf_nan"));
    s.emit(&[0x81, 0xfe, 0xff, 0x07]); // cmp si, 2047
    s.branch(0x74, &lbl("b_inf_nan"));

    // Neither Inf/NaN. Check if a == 0 or b == 0 -> ±0.0
    s.emit(&[0x89, 0xc8]); // mov ax, cx
    for k in 0..4i16 {
        s.bp_operand(0x0b, 0, -12 + k * 2);
    }
    s.branch(0x74, &lbl("ret_zero"));
    s.emit(&[0x89, 0xf0]); // mov ax, si
    for k in 0..4i16 {
        s.bp_operand(0x0b, 0, -20 + k * 2);
    }
    s.branch(0x74, &lbl("ret_zero"));

    // Normalize a: if a_exp != 0 set bit 52; else shift left until bit 52 == 1
    s.emit(&[0x85, 0xc9]);
    s.branch(0x74, &lbl("a_sub"));
    s.bp_operand(0x83, 1, -6); // or a_sig3, 0x10
    s.emit(&[0x10]);
    s.relative(0xe9, &lbl("a_norm"));
    s.label(&lbl("a_sub"));
    s.emit(&[0xb9, 1, 0]); // mov cx, 1
    s.label(&lbl("a_sub_lp"));
    s.bp_operand(0xd1, 4, -12); // shl a0, 1
    s.bp_operand(0xd1, 2, -10); // rcl a1, 1
    s.bp_operand(0xd1, 2, -8); // rcl a2, 1
    s.bp_operand(0xd1, 2, -6); // rcl a3, 1
    s.emit(&[0x49]); // dec cx
    s.bp_operand(0xf7, 0, -6);
    s.word(0x0010);
    s.branch(0x74, &lbl("a_sub_lp"));
    s.label(&lbl("a_norm"));

    // Normalize b: if b_exp != 0 set bit 52; else shift left until bit 52 == 1
    s.emit(&[0x85, 0xf6]);
    s.branch(0x74, &lbl("b_sub"));
    s.bp_operand(0x83, 1, -14); // or b_sig3, 0x10
    s.emit(&[0x10]);
    s.relative(0xe9, &lbl("b_norm"));
    s.label(&lbl("b_sub"));
    s.emit(&[0xbe, 1, 0]); // mov si, 1
    s.label(&lbl("b_sub_lp"));
    s.bp_operand(0xd1, 4, -20);
    s.bp_operand(0xd1, 2, -18);
    s.bp_operand(0xd1, 2, -16);
    s.bp_operand(0xd1, 2, -14);
    s.emit(&[0x4e]); // dec si
    s.bp_operand(0xf7, 0, -14);
    s.word(0x0010);
    s.branch(0x74, &lbl("b_sub_lp"));
    s.label(&lbl("b_norm"));

    // exp = cx + si - 1023 -> [bp-4]
    s.emit(&[0x01, 0xf1, 0x81, 0xe9, 0xff, 0x03]); // add cx, si; sub cx, 1023
    s.bp_operand(0x89, 1, -4);

    // 53x53 -> 106-bit product P[0..7] at [bp-34..-20] via schoolbook 4x4 16-bit MULs.
    for i in 0..4i16 {
        s.bp_operand(0x8b, 6, -12 + i * 2); // mov si, a_sig[i]
        for j in 0..4i16 {
            let p_off = -34 + (i + j) * 2;
            s.emit(&[0x89, 0xf0]); // mov ax, si
            s.bp_operand(0xf7, 4, -20 + j * 2); // mul word b_sig[j] -> DX:AX
            if j > 0 {
                s.emit(&[0x01, 0xc8, 0x83, 0xd2, 0]); // add ax, cx; adc dx, 0
            }
            if i == 0 {
                s.bp_operand(0x89, 0, p_off); // mov p[j], ax
            } else {
                s.bp_operand(0x01, 0, p_off); // add p[i+j], ax
                if i < 3 || j < 3 {
                    s.emit(&[0x83, 0xd2, 0]); // adc dx, 0
                }
            }
            if j < 3 {
                s.emit(&[0x89, 0xd1]); // mov cx, dx
            } else if i < 3 {
                s.bp_operand(0x89, 2, p_off + 2); // mov p[i+4], dx
            }
        }
    }

    // Normalize P so bit 105 (p6 bit 9 = 0x0200) == 1:
    // If set: exp += 1; else shift P[0..7] left by 1.
    s.bp_operand(0x8b, 1, -4); // mov cx, exp
    s.bp_operand(0xf7, 0, -22); // test word p6, 0x0200
    s.word(0x0200);
    s.branch(0x74, &lbl("p_shl1"));
    s.emit(&[0x41]); // inc cx
    s.relative(0xe9, &lbl("p_norm"));
    s.label(&lbl("p_shl1"));
    s.bp_operand(0xd1, 4, -34); // shl p0, 1
    for k in 1..7i16 {
        s.bp_operand(0xd1, 2, -34 + k * 2); // rcl p[k], 1
    }
    s.label(&lbl("p_norm"));

    // Collapse p1|p0 into sticky bit of BX = p2, then shift p6:p5:p4:p3:BX right by 5 bits
    // so bits 105..53 land in p6:p5:p4:p3 ([bp-28..-20]) with bit 52 at p6 bit 4 (0x0010)
    // and bit 52 (round) at BX bit 15, sticky at BX bits 14..0!
    s.bp_operand(0x8b, 3, -30); // mov bx, p2
    s.bp_operand(0x8b, 0, -32); // mov ax, p1
    s.bp_operand(0x0b, 0, -34); // or ax, p0
    s.branch(0x74, &lbl("p01_z"));
    s.emit(&[0x80, 0xcb, 1]); // or bl, 1
    s.label(&lbl("p01_z"));
    s.bp_operand(0x89, 1, -4); // save exp
    s.emit(&[0xb9, 5, 0]); // mov cx, 5
    s.label(&lbl("p_shr5"));
    s.bp_operand(0xd1, 5, -22); // shr p6, 1
    s.bp_operand(0xd1, 3, -24); // rcr p5, 1
    s.bp_operand(0xd1, 3, -26); // rcr p4, 1
    s.bp_operand(0xd1, 3, -28); // rcr p3, 1
    s.emit(&[0xd1, 0xdb, 0x73, 3, 0x80, 0xcb, 1, 0x49]); // rcr bx,1; jnc +3; or bl,1; dec cx
    s.branch(0x75, &lbl("p_shr5"));
    s.bp_operand(0x8b, 1, -4); // restore exp -> CX

    // Subnormal handling if exp (CX) <= 0: shift right by (1 - exp); >= 54 underflows to ±0.0
    s.emit(&[0x85, 0xc9]);
    s.branch(0x7f, &lbl("do_pack")); // jg do_pack
    s.emit(&[0xf7, 0xd9, 0x41]); // neg cx; inc cx
    s.emit(&[0x83, 0xf9, 54]); // cmp cx, 54
    s.branch(0x7c, &lbl("do_sub_sh"));
    s.relative(0xe9, &lbl("ret_zero"));
    s.label(&lbl("do_sub_sh"));
    emit_f64_shift_right_sticky(s, &lbl("sub"), -28); // leaves CX == 0!

    s.label(&lbl("do_pack"));
    emit_f64_round_pack_ret(s, name, -28, -2);

    // --- Special cases ---
    s.label(&lbl("a_inf_nan"));
    // a_exp == 2047: if a_frac != 0 -> NaN
    s.bp_operand(0x8b, 0, -6);
    s.bp_operand(0x0b, 0, -8);
    s.bp_operand(0x0b, 0, -10);
    s.bp_operand(0x0b, 0, -12);
    s.branch(0x75, &lbl("ret_nan"));
    // a is ±Inf: check if b is NaN or 0
    s.emit(&[0x81, 0xfe, 0xff, 0x07]); // cmp b_exp (si), 2047
    s.branch(0x75, &lbl("a_inf_chk0"));
    s.bp_operand(0x8b, 0, -14);
    s.bp_operand(0x0b, 0, -16);
    s.bp_operand(0x0b, 0, -18);
    s.bp_operand(0x0b, 0, -20);
    s.branch(0x75, &lbl("ret_nan")); // b is NaN
    s.relative(0xe9, &lbl("ret_inf")); // Inf * Inf = ±Inf
    s.label(&lbl("a_inf_chk0"));
    s.emit(&[0x89, 0xf0]); // mov ax, b_exp (si)
    for k in 0..4i16 {
        s.bp_operand(0x0b, 0, -20 + k * 2);
    }
    s.branch(0x74, &lbl("ret_nan")); // Inf * 0 = NaN
    s.relative(0xe9, &lbl("ret_inf"));

    s.label(&lbl("b_inf_nan"));
    // b_exp == 2047, a_exp < 2047: if b_frac != 0 -> NaN
    s.bp_operand(0x8b, 0, -14);
    s.bp_operand(0x0b, 0, -16);
    s.bp_operand(0x0b, 0, -18);
    s.bp_operand(0x0b, 0, -20);
    s.branch(0x75, &lbl("ret_nan"));
    // b is ±Inf: if a == 0 -> NaN, else ±Inf
    s.emit(&[0x89, 0xc8]); // mov ax, a_exp (cx)
    for k in 0..4i16 {
        s.bp_operand(0x0b, 0, -12 + k * 2);
    }
    s.branch(0x74, &lbl("ret_nan"));
    s.relative(0xe9, &lbl("ret_inf"));

    s.label(&lbl("ret_zero"));
    s.bp_operand(0x8b, 3, 6);
    s.emit(&[0x31, 0xc0, 0x89, 0x07, 0x89, 0x47, 2, 0x89, 0x47, 4]);
    s.bp_operand(0x8b, 0, -2); // sign
    s.emit(&[0x89, 0x47, 6]);
    epilogue(s);

    s.label(&lbl("ret_nan"));
    s.bp_operand(0x8b, 3, 6);
    s.emit(&[0x31, 0xc0, 0x89, 0x07, 0x89, 0x47, 2, 0x89, 0x47, 4]);
    s.emit(&[0xc7, 0x47, 6]);
    s.word(0x7ff8);
    epilogue(s);
}
