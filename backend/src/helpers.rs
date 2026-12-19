//! On-demand pure-8086 helper routines for wide arithmetic (32-bit div/rem,
//! 32-bit overflowing mul, 64-bit and 128-bit mul/div/rem/shifts/overflowing mul).
//!
//! Emitted once per crate only for helpers actually referenced, using only
//! 8086 instructions and `branch`/`relative(0xe9)` so `Segment::relax_branches`
//! optimizes them cleanly across 8086, 186, 286, and 386 targets.
use rust16::machine::Segment;
use std::collections::BTreeSet;

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Helper {
    Udiv32,
    Urem32,
    Sdiv32,
    Srem32,
    UmulOvf32,
    SmulOvf32,
    Mul64,
    UmulOvf64,
    SmulOvf64,
    Udiv64,
    Urem64,
    Sdiv64,
    Srem64,
    Shl64,
    Shr64,
    Sar64,
    Mul128,
    UmulOvf128,
    SmulOvf128,
    Udiv128,
    Urem128,
    Sdiv128,
    Srem128,
    Shl128,
    Shr128,
    Sar128,
}

impl Helper {
    pub fn symbol(self) -> &'static str {
        match self {
            Self::Udiv32 => "__r16_udiv32",
            Self::Urem32 => "__r16_urem32",
            Self::Sdiv32 => "__r16_sdiv32",
            Self::Srem32 => "__r16_srem32",
            Self::UmulOvf32 => "__r16_umul_ovf32",
            Self::SmulOvf32 => "__r16_smul_ovf32",
            Self::Mul64 => "__r16_mul64",
            Self::UmulOvf64 => "__r16_umul_ovf64",
            Self::SmulOvf64 => "__r16_smul_ovf64",
            Self::Udiv64 => "__r16_udiv64",
            Self::Urem64 => "__r16_urem64",
            Self::Sdiv64 => "__r16_sdiv64",
            Self::Srem64 => "__r16_srem64",
            Self::Shl64 => "__r16_shl64",
            Self::Shr64 => "__r16_shr64",
            Self::Sar64 => "__r16_sar64",
            Self::Mul128 => "__r16_mul128",
            Self::UmulOvf128 => "__r16_umul_ovf128",
            Self::SmulOvf128 => "__r16_smul_ovf128",
            Self::Udiv128 => "__r16_udiv128",
            Self::Urem128 => "__r16_urem128",
            Self::Sdiv128 => "__r16_sdiv128",
            Self::Srem128 => "__r16_srem128",
            Self::Shl128 => "__r16_shl128",
            Self::Shr128 => "__r16_shr128",
            Self::Sar128 => "__r16_sar128",
        }
    }
}

pub fn emit_all(used: &BTreeSet<Helper>, seg: &mut Segment) {
    for &h in used {
        match h {
            Helper::Udiv32 => emit_divmod32(seg, h.symbol(), false, false),
            Helper::Urem32 => emit_divmod32(seg, h.symbol(), false, true),
            Helper::Sdiv32 => emit_divmod32(seg, h.symbol(), true, false),
            Helper::Srem32 => emit_divmod32(seg, h.symbol(), true, true),
            Helper::UmulOvf32 => emit_mul_ovf32(seg, h.symbol(), false),
            Helper::SmulOvf32 => emit_mul_ovf32(seg, h.symbol(), true),
            Helper::Mul64 => emit_mul_wide(seg, h.symbol(), 4, None),
            Helper::UmulOvf64 => emit_mul_wide(seg, h.symbol(), 4, Some(false)),
            Helper::SmulOvf64 => emit_mul_wide(seg, h.symbol(), 4, Some(true)),
            Helper::Udiv64
            | Helper::Urem64
            | Helper::Sdiv64
            | Helper::Srem64
            | Helper::Udiv128
            | Helper::Urem128
            | Helper::Sdiv128
            | Helper::Srem128 => {
                emit_division_group(seg, used, h);
            }
            Helper::Shl64 => emit_shift_wide(seg, h.symbol(), 4, ShiftKind::Shl),
            Helper::Shr64 => emit_shift_wide(seg, h.symbol(), 4, ShiftKind::Shr),
            Helper::Sar64 => emit_shift_wide(seg, h.symbol(), 4, ShiftKind::Sar),
            Helper::Mul128 => emit_mul_wide(seg, h.symbol(), 8, None),
            Helper::UmulOvf128 => emit_mul_wide(seg, h.symbol(), 8, Some(false)),
            Helper::SmulOvf128 => emit_mul_wide(seg, h.symbol(), 8, Some(true)),
            Helper::Shl128 => emit_shift_wide(seg, h.symbol(), 8, ShiftKind::Shl),
            Helper::Shr128 => emit_shift_wide(seg, h.symbol(), 8, ShiftKind::Shr),
            Helper::Sar128 => emit_shift_wide(seg, h.symbol(), 8, ShiftKind::Sar),
        }
    }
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

/// Negate a 32-bit two's-complement integer stored at [bp+base .. bp+base+4].
fn neg32_bp(s: &mut Segment, base: i16) {
    s.bp_operand(0xf7, 3, base); // neg word [bp+base]
    s.bp_operand(0x83, 2, base + 2); // adc word [bp+base+2], 0
    s.emit(&[0]);
    s.bp_operand(0xf7, 3, base + 2); // neg word [bp+base+2]
}

/// ABI: fn(a: u32/i32, b: u32/i32) -> u32/i32 in DX:AX.
/// Stack: [bp+6]=b_lo, [bp+8]=b_hi, [bp+10]=a_lo, [bp+12]=a_hi.
fn emit_divmod32(s: &mut Segment, name: &str, signed: bool, rem: bool) {
    let locals = if signed { 2 } else { 0 };
    prologue(s, name, locals);
    let lbl = |tag: &str| format!("{name}/{tag}");

    // Check b == 0 -> abort
    s.bp_operand(0x8b, 0, 6); // mov ax, [bp+6]
    s.bp_operand(0x0b, 0, 8); // or ax, [bp+8]
    s.branch(0x75, &lbl("nz"));
    s.far_call("rust16_abort");
    s.label(&lbl("nz"));

    if signed {
        // [bp-2] sign bit (bit 15): sign(a) for rem, sign(a)^sign(b) for div
        s.bp_operand(0x8b, 0, 12); // mov ax, [bp+12]
        if !rem {
            s.bp_operand(0x33, 0, 8); // xor ax, [bp+8]
        }
        s.bp_operand(0x89, 0, -2); // mov [bp-2], ax

        // If a < 0, negate a
        s.bp_operand(0xf7, 0, 12); // test word [bp+12], 0x8000
        s.word(0x8000);
        s.branch(0x74, &lbl("a_pos"));
        neg32_bp(s, 10);
        s.label(&lbl("a_pos"));

        // If b < 0, negate b
        s.bp_operand(0xf7, 0, 8); // test word [bp+8], 0x8000
        s.word(0x8000);
        s.branch(0x74, &lbl("b_pos"));
        neg32_bp(s, 6);
        s.label(&lbl("b_pos"));
    }

    // DX:AX = |a|. Dispatch before shift/subtract. A nonzero high
    // divisor word implies that the quotient fits in a single word.
    s.bp_operand(0x8b, 0, 10); // mov ax, [bp+10]
    s.bp_operand(0x8b, 2, 12); // mov dx, [bp+12]
    s.bp_operand(0x8b, 3, 6); // mov bx, [bp+6]
    s.bp_operand(0x83, 7, 8); // cmp word [bp+8], 0
    s.emit(&[0]);
    s.branch(0x74, &lbl("narrow"));
    s.bp_operand(0x3b, 2, 8); // cmp dx, [bp+8]
    s.branch(0x73, &lbl("wide"));
    // The numerator is smaller than the divisor. R = |a|, Q = 0.
    if !rem {
        s.emit(&[0x31, 0xc0, 0x31, 0xd2]);
    }
    s.relative(0xe9, &lbl("sign"));

    // The high 16 bits of |a| form a prefix strictly below |b|.
    // Seed R with that prefix, leaving 16 bits in AX to bring down.
    s.label(&lbl("wide"));
    s.emit(&[0x89, 0xd6, 0x31, 0xff, 0xb9, 16, 0]); // mov si,dx; xor di,di; mov cx,16
    s.label(&lbl("loop"));
    s.emit(&[0xd1, 0xe0, 0xd1, 0xd6, 0xd1, 0xd7]); // shl ax,1; rcl si,1; rcl di,1
    // Compare R (DI:SI) >= b ([bp+8]:BX)
    s.bp_operand(0x3b, 7, 8); // cmp di, [bp+8]
    s.branch(0x72, &lbl("skip")); // jb skip
    s.branch(0x77, &lbl("sub")); // ja sub
    s.emit(&[0x39, 0xde]); // cmp si, bx
    s.branch(0x72, &lbl("skip")); // jb skip
    s.label(&lbl("sub"));
    s.emit(&[0x29, 0xde]); // sub si, bx
    s.bp_operand(0x1b, 7, 8); // sbb di, [bp+8]
    s.emit(&[0x40]); // inc ax
    s.label(&lbl("skip"));
    s.emit(&[0x49]); // dec cx
    s.branch(0x75, &lbl("loop"));

    s.label(&lbl("after_loop"));
    if rem {
        s.emit(&[0x89, 0xf0, 0x89, 0xfa]); // mov ax, si; mov dx, di
    } else {
        s.emit(&[0x31, 0xd2]); // xor dx, dx
    }
    s.relative(0xe9, &lbl("sign"));

    // The DIV quotient fits iff the high half is below the divisor.
    // Otherwise divide the high word first, then divide R_hi:lo.
    // CX holds the quotient's high word on both paths.
    s.label(&lbl("narrow"));
    s.emit(&[0x31, 0xc9, 0x39, 0xda]); // xor cx,cx; cmp dx,bx
    s.branch(0x72, &lbl("low"));
    s.emit(&[0x91, 0x92, 0xf7, 0xf3, 0x91]); // xchg ax,cx; xchg ax,dx; div bx; xchg ax,cx
    s.label(&lbl("low"));
    s.emit(&[0xf7, 0xf3]); // div bx
    if rem {
        s.emit(&[0x92, 0x31, 0xd2]); // xchg ax,dx; xor dx,dx
    } else {
        s.emit(&[0x89, 0xca]); // mov dx,cx
    }
    s.label(&lbl("sign"));
    if signed {
        s.bp_operand(0xf7, 0, -2); // test word [bp-2], 0x8000
        s.word(0x8000);
        s.branch(0x74, &lbl("done"));
        // Negate DX:AX
        s.emit(&[0xf7, 0xd8, 0x83, 0xd2, 0, 0xf7, 0xda]); // neg ax; adc dx, 0; neg dx
        s.label(&lbl("done"));
    }
    epilogue(s);
}

/// ABI: fn(a: u32/i32, b: u32/i32) -> (u32/i32, bool) via sret?
/// Here we use a compact internal ABI:
///   Stack: [bp+6]=dst_result_ptr (*mut u32), [bp+8]=b_lo, [bp+10]=b_hi,
///          [bp+12]=a_lo, [bp+14]=a_hi.
///   Writes 32-bit wrapped product to *dst_result_ptr, returns overflow bool (0/1) in AX!
fn emit_mul_ovf32(s: &mut Segment, name: &str, signed: bool) {
    // Locals: [bp-8..-2] = 64-bit product r0..r3, [bp-10] = sign (signed only)
    let locals = if signed { 10 } else { 8 };
    prologue(s, name, locals);
    let lbl = |tag: &str| format!("{name}/{tag}");

    if signed {
        s.bp_operand(0x8b, 0, 14); // a_hi
        s.bp_operand(0x33, 0, 10); // xor b_hi
        s.bp_operand(0x89, 0, -10); // [bp-10] = sign(a)^sign(b)

        s.bp_operand(0xf7, 0, 14);
        s.word(0x8000);
        s.branch(0x74, &lbl("a_pos"));
        neg32_bp(s, 12);
        s.label(&lbl("a_pos"));

        s.bp_operand(0xf7, 0, 10);
        s.word(0x8000);
        s.branch(0x74, &lbl("b_pos"));
        neg32_bp(s, 8);
        s.label(&lbl("b_pos"));
    }

    // Zero r0..r3 at [bp-8..bp-2]
    for k in 0..4 {
        s.bp_operand(0xc7, 0, -8 + k * 2);
        s.word(0);
    }

    // Unsigned 32x32 -> 64 product in r0..r3
    for i in 0..2i16 {
        for j in 0..2i16 {
            let k = i + j;
            s.bp_operand(0x8b, 0, 12 + i * 2); // mov ax, a[i]
            s.bp_operand(0xf7, 4, 8 + j * 2); // mul word b[j]
            s.bp_operand(0x01, 0, -8 + k * 2); // add r[k], ax
            s.bp_operand(0x11, 2, -8 + (k + 1) * 2); // adc r[k+1], dx
            for m in (k + 2)..4 {
                s.bp_operand(0x83, 2, -8 + m * 2); // adc r[m], 0
                s.emit(&[0]);
            }
        }
    }

    if signed {
        // Negate 64-bit product r0..r3 if sign < 0
        s.bp_operand(0xf7, 0, -10);
        s.word(0x8000);
        s.branch(0x74, &lbl("res_pos"));
        neg_wide_bp(s, -8, 4);
        s.label(&lbl("res_pos"));
    }

    // Write low 32 bits (r0, r1) to *dst
    s.bp_operand(0x8b, 3, 6); // mov bx, [bp+6]
    s.bp_operand(0x8b, 0, -8); // r0
    s.emit(&[0x89, 0x07]); // mov [bx], ax
    s.bp_operand(0x8b, 0, -6); // r1
    s.emit(&[0x89, 0x47, 2]); // mov [bx+2], ax

    if signed {
        // Signed 32-bit overflow iff r2:r3 != sign_extend(r1 bit 15)
        // cwd on AX (= r1) gives expected high word in DX (0x0000 or 0xFFFF)
        s.emit(&[0x99]); // cwd
        s.bp_operand(0x3b, 2, -4); // cmp dx, r2
        s.branch(0x75, &lbl("ovf"));
        s.bp_operand(0x3b, 2, -2); // cmp dx, r3
        s.branch(0x75, &lbl("ovf"));
    } else {
        // Unsigned 32-bit overflow iff (r2 | r3) != 0
        s.bp_operand(0x8b, 0, -4); // r2
        s.bp_operand(0x0b, 0, -2); // or r3
        s.branch(0x75, &lbl("ovf"));
    }
    s.emit(&[0x31, 0xc0]); // xor ax, ax (false)
    s.relative(0xe9, &lbl("ret"));
    s.label(&lbl("ovf"));
    s.emit(&[0xb8, 1, 0]); // mov ax, 1 (true)
    s.label(&lbl("ret"));
    epilogue(s);
}

/// Negate an `nw`-word integer stored at `[bp+base .. bp+base+nw*2]`.
fn neg_wide_bp(s: &mut Segment, base: i16, nw: i16) {
    for k in 0..nw {
        s.bp_operand(0xf7, 2, base + k * 2); // not word [bp+base+2k]
    }
    s.bp_operand(0x83, 0, base); // add word [bp+base], 1
    s.emit(&[1]);
    for k in 1..nw {
        s.bp_operand(0x83, 2, base + k * 2); // adc word [bp+base+2k], 0
        s.emit(&[0]);
    }
}

/// Wide multiplication for `nw` = 4 (64-bit) or 8 (128-bit):
/// `overflow == None` => wrapping; `Some(false)` => unsigned ovf; `Some(true)` => signed ovf.
///
/// Stack: [bp+6]=dst, [bp+8 .. 8+2*nw]=b, [bp+8+2*nw .. 8+4*nw]=a.
/// Writes low `nw` words to `*dst`. When `overflow.is_some()`, returns overflow bool in `AX`.
fn emit_mul_wide(s: &mut Segment, name: &str, nw: i16, overflow: Option<bool>) {
    let wide = overflow.is_some();
    let signed = overflow == Some(true);
    let b_base: i16 = 8;
    let a_base: i16 = 8 + nw * 2;
    let res_words: i16 = if wide { nw * 2 } else { nw };
    let res_base: i16 = -res_words * 2;
    let sign_slot: i16 = res_base - 2;
    let locals: u16 = (if signed {
        res_words * 2 + 2
    } else {
        res_words * 2
    }) as u16;
    prologue(s, name, locals);
    let lbl = |tag: &str| format!("{name}/{tag}");

    if signed {
        let top = (nw - 1) * 2;
        s.bp_operand(0x8b, 0, a_base + top);
        s.bp_operand(0x33, 0, b_base + top);
        s.bp_operand(0x89, 0, sign_slot);

        s.bp_operand(0xf7, 0, a_base + top);
        s.word(0x8000);
        s.branch(0x74, &lbl("a_pos"));
        neg_wide_bp(s, a_base, nw);
        s.label(&lbl("a_pos"));

        s.bp_operand(0xf7, 0, b_base + top);
        s.word(0x8000);
        s.branch(0x74, &lbl("b_pos"));
        neg_wide_bp(s, b_base, nw);
        s.label(&lbl("b_pos"));
    }

    for k in 0..res_words {
        s.bp_operand(0xc7, 0, res_base + k * 2);
        s.word(0);
    }

    if nw == 4 {
        for i in 0..4i16 {
            let j_lim = if wide { 4 } else { 4 - i };
            for j in 0..j_lim {
                let k = i + j;
                s.bp_operand(0x8b, 0, a_base + i * 2); // mov ax, a[i]
                s.bp_operand(0xf7, 4, b_base + j * 2); // mul word b[j]
                s.bp_operand(0x01, 0, res_base + k * 2); // add r[k], ax
                if k + 1 < res_words {
                    s.bp_operand(0x11, 2, res_base + (k + 1) * 2); // adc r[k+1], dx
                    for m in (k + 2)..res_words {
                        s.bp_operand(0x83, 2, res_base + m * 2); // adc r[m], 0
                        s.emit(&[0]);
                    }
                }
            }
        }
    } else {
        // Compact nested-loop schoolbook multiply for 128-bit (nw == 8):
        // SI = i*2 (0..16 step 2), DI = j*2 (0..16 step 2), BX = (i+j)*2
        s.emit(&[0x31, 0xf6]); // xor si, si
        s.label(&lbl("outer"));
        s.emit(&[0x31, 0xff]); // xor di, di
        s.label(&lbl("inner"));
        s.emit(&[0x89, 0xf3, 0x01, 0xfb]); // mov bx, si; add bx, di  (bx = (i+j)*2)
        if !wide {
            s.emit(&[0x83, 0xfb, (res_words * 2) as u8]); // cmp bx, 16
            s.branch(0x73, &lbl("next_j")); // jae next_j
        }
        // mov ax, [bp+si+a_base]; mul word [bp+di+b_base] -> DX:AX = a[i] * b[j]
        s.emit(&[0x8b, 0x42, a_base as u8]);
        s.emit(&[0xf7, 0x63, b_base as u8]);
        // cx = (res_words * 2 - bx) >> 1 (words remaining from k to end, >= 1)
        s.emit(&[0xb9]);
        s.word((res_words * 2) as u16);
        s.emit(&[0x29, 0xd9, 0xd1, 0xe9]); // sub cx, bx; shr cx, 1
        s.emit(&[0x56]); // push si
        s.bp_operand(0x8d, 6, res_base); // lea si, [bp+res_base]
        s.emit(&[0x01, 0xde]); // add si, bx
        // Add AX to [si], then propagate DX and carry without clobbering CF (DEC & LEA preserve CF!)
        s.emit(&[0x01, 0x04, 0x49]); // add [si], ax; dec cx
        s.branch(0x74, &lbl("carry_done")); // jz carry_done
        s.emit(&[0x8d, 0x74, 2, 0x11, 0x14]); // lea si, [si+2]; adc [si], dx
        s.branch(0x73, &lbl("carry_done")); // jnc carry_done
        s.label(&lbl("carry_loop"));
        s.emit(&[0x49]); // dec cx (preserves CF)
        s.branch(0x74, &lbl("carry_done")); // jz carry_done
        s.emit(&[0x8d, 0x74, 2, 0x83, 0x14, 0]); // lea si, [si+2]; adc word [si], 0
        s.branch(0x72, &lbl("carry_loop")); // jc carry_loop
        s.label(&lbl("carry_done"));
        s.emit(&[0x5e]); // pop si
        s.label(&lbl("next_j"));
        s.emit(&[0x83, 0xc7, 2, 0x83, 0xff, (nw * 2) as u8]); // add di, 2; cmp di, 16
        s.branch(0x72, &lbl("inner"));
        s.emit(&[0x83, 0xc6, 2, 0x83, 0xfe, (nw * 2) as u8]); // add si, 2; cmp si, 16
        s.branch(0x72, &lbl("outer"));
    }

    if signed {
        s.bp_operand(0xf7, 0, sign_slot);
        s.word(0x8000);
        s.branch(0x74, &lbl("res_pos"));
        neg_wide_bp(s, res_base, res_words);
        s.label(&lbl("res_pos"));
    }

    s.bp_operand(0x8b, 3, 6); // mov bx, [bp+6]
    for k in 0..nw {
        s.bp_operand(0x8b, 0, res_base + k * 2);
        if k == 0 {
            s.emit(&[0x89, 0x07]);
        } else {
            s.emit(&[0x89, 0x47, (k * 2) as u8]);
        }
    }

    if let Some(is_signed) = overflow {
        if is_signed {
            // AX currently holds r[nw-1]; cwd yields expected sign fill in DX
            s.emit(&[0x99]);
            for k in nw..res_words {
                s.bp_operand(0x3b, 2, res_base + k * 2);
                s.branch(0x75, &lbl("ovf"));
            }
        } else {
            s.bp_operand(0x8b, 0, res_base + nw * 2);
            for k in (nw + 1)..res_words {
                s.bp_operand(0x0b, 0, res_base + k * 2);
            }
            s.branch(0x75, &lbl("ovf"));
        }
        s.emit(&[0x31, 0xc0]);
        s.relative(0xe9, &lbl("ret"));
        s.label(&lbl("ovf"));
        s.emit(&[0xb8, 1, 0]);
        s.label(&lbl("ret"));
    }
    epilogue(s);
}

#[derive(Clone, Copy, PartialEq)]
enum WideResult {
    Quotient,
    Remainder,
    Both,
}

/// Output selection is private to the paired entries. Each has a normal
/// far-return frame. A far jump consumes no stack and keeps OMF function
/// splitting, GC and relocation valid even across different code segments.
fn emit_division_group(seg: &mut Segment, used: &BTreeSet<Helper>, h: Helper) {
    use Helper::*;
    let (q, r, core, words, signed) = match h {
        Udiv64 | Urem64 => (Udiv64, Urem64, "__r16_udivrem64", 4, false),
        Sdiv64 | Srem64 => (Sdiv64, Srem64, "__r16_sdivrem64", 4, true),
        Udiv128 | Urem128 => (Udiv128, Urem128, "__r16_udivrem128", 8, false),
        Sdiv128 | Srem128 => (Sdiv128, Srem128, "__r16_sdivrem128", 8, true),
        _ => unreachable!(),
    };
    if used.contains(&q) && used.contains(&r) {
        if h == q {
            for (entry, src) in [(q, 8 + 2 * words), (r, remainder_slot(words))] {
                seg.public(entry.symbol());
                seg.emit(&[0xb9]); // CX = signed BP displacement of the result
                seg.word(src as u16);
                seg.emit(&[0xea]);
                seg.relocs.push(rust16::machine::Reloc {
                    offset: seg.bytes.len(),
                    kind: rust16::machine::RelocKind::Far32,
                    symbol: core.into(),
                    addend: 0,
                });
                seg.emit(&[0; 4]);
            }
            emit_divmod_wide(seg, core, words, signed, WideResult::Both);
        }
    } else {
        let out = if h == q {
            WideResult::Quotient
        } else {
            WideResult::Remainder
        };
        emit_divmod_wide(seg, h.symbol(), words, signed, out);
    }
}

/// Emit LOOP to the start of a short, fixed straight-line sequence.
/// No relaxation site lies between these two instruction boundaries.
fn counted_words(s: &mut Segment, body: &[u8]) {
    let back = i8::try_from(-2 - body.len() as isize).expect("short helper loop");
    s.emit(body);
    s.emit(&[0xe2, back as u8]);
}

/// Test the sign and, when negative, replace the stack value by its unsigned
/// magnitude. TEST clears CF. MOV, LEA and LOOP preserve the borrow between
/// iterations of the little-endian SBB chain, including through zero words.
fn magnitude(s: &mut Segment, base: i16, words: i16, label: &str) {
    let done = format!("{label}/done");
    s.bp_operand(0xf7, 0, base + (words - 1) * 2);
    s.word(0x8000);
    s.branch(0x74, &done);
    s.emit(&[0xbe, base as u8, 0, 0xb9, words as u8, 0]);
    // DX is still zero. Copy it without disturbing the incoming CF.
    counted_words(
        s,
        &[
            0x89, 0xd0, 0x1b, 0x02, 0x89, 0x02, // mov ax,dx; sbb ax,[bp+si]; store
            0x8d, 0x74, 2, // lea si,[si+2]
        ],
    );
    s.label(&done);
}

// The four-word remainder fits entirely in registers. At loop exit the
// by-value divisor is dead and can be reused as its output buffer.
fn remainder_slot(words: i16) -> i16 {
    if words == 4 { 8 } else { -2 * words }
}

/// Wide division and remainder for `nw` = 4 (64-bit) or 8 (128-bit).
/// Stack: [bp+6]=dst, [bp+8..8+2*nw]=b, [bp+8+2*nw..8+4*nw]=a.
fn emit_divmod_wide(s: &mut Segment, name: &str, nw: i16, signed: bool, out: WideResult) {
    let b_base: i16 = 8;
    let a_base: i16 = 8 + nw * 2;
    let r_base = remainder_slot(nw);
    let sign_slot = r_base.min(0) - 2;
    let top = ((nw - 1) * 2) as u8;
    prologue(s, name, 0);
    let lbl = |tag: &str| format!("{name}/{tag}");

    // Allocate and zero R together. DX stays zero up to the first DIV.
    s.emit(&[0x31, 0xd2]);
    for _ in 0..(-r_base.min(0) / 2) {
        s.emit(&[0x52]);
    }
    if signed {
        let top = (nw - 1) * 2;
        s.bp_operand(0x8b, 0, a_base + top);
        if out == WideResult::Both {
            s.emit(&[0x83, 0xf9, a_base as u8]); // cmp cx,quotient displacement
            s.branch(0x75, &lbl("save_sign"));
        }
        if out != WideResult::Remainder {
            s.bp_operand(0x33, 0, b_base + top);
        }
        s.label(&lbl("save_sign"));
        s.emit(&[0x50]);
    }
    s.emit(&[0x56]); // preserve SI across both exit paths
    if out == WideResult::Both {
        s.emit(&[0x51]); // preserve output displacement
    }
    if signed {
        magnitude(s, a_base, nw, &lbl("abs_a"));
        magnitude(s, b_base, nw, &lbl("abs_b"));
    }
    s.emit(&[0xbe, top, 0]);
    s.label(&lbl("scan"));
    s.emit(&[0x83, 0x7a, b_base as u8, 0]); // cmp word [bp+si+b],0
    s.branch(0x75, &lbl("found"));
    s.emit(&[0x4e, 0x4e]); // dec si twice (test sign after the second decrement)
    s.branch(0x79, &lbl("scan"));
    s.far_call("rust16_abort");

    // The first nonzero word of |b| is k=SI/2. Test after taking the
    // magnitude, so negative word divisors can use the same path.
    s.label(&lbl("found"));
    s.emit(&[0x85, 0xf6]); // test si,si
    s.branch(0x75, &lbl("prefix"));
    s.label(&lbl("word"));
    s.bp_operand(0x8b, 3, b_base);
    s.emit(&[0xbe, top, 0]);
    s.label(&lbl("digit"));
    s.emit(&[0x8b, 0x42, a_base as u8, 0xf7, 0xf3]); // mov ax,[bp+si+a] / div bx
    if out != WideResult::Remainder {
        s.emit(&[0x89, 0x42, a_base as u8]);
    }
    s.emit(&[0x4e, 0x4e]);
    s.branch(0x79, &lbl("digit"));
    if out != WideResult::Quotient {
        s.bp_operand(0x89, 2, r_base);
    }
    s.relative(0xe9, &lbl("sign"));

    // |b| >= 2^(16*k). The top k dividend words form a proper remainder,
    // so the first 16*k quotient bits must all be zero. The top four
    // remainder limbs live in DX, BX, DI, SI for the entire bit loop.
    let registers = [2, 3, 7, 6];
    let reg_base = nw - 4;
    let r_reg = |k: i16| (k >= reg_base).then(|| registers[(k - reg_base) as usize]);
    s.label(&lbl("prefix"));
    s.emit(&[0x57, 0xb9, (nw * 16) as u8, 0]); // push di; mov cx,bits
    if nw == 4 {
        // Shift A one word at a time for k=1..3. SI counts down to zero,
        // exactly the value needed for R[3]. No separate local for R.
        s.emit(&[0x31, 0xdb, 0x31, 0xff]); // xor bx,bx; xor di,di
        s.label(&lbl("high"));
        s.emit(&[0x89, 0xdf, 0x89, 0xd3, 0x31, 0xd2]); // di=bx; bx=dx; dx=0
        for k in 0..nw {
            s.bp_operand(0x87, 2, a_base + k * 2); // xchg dx,a[k]
        }
        s.emit(&[0x83, 0xe9, 16, 0x4e, 0x4e]);
        s.branch(0x75, &lbl("high"));
    } else {
        // For eight words use two cursors and move each source word once.
        s.emit(&[0xbf, top, 0]);
        s.label(&lbl("high"));
        s.emit(&[0x83, 0xee, 2]);
        s.emit(&[0x8b, 0x43, a_base as u8, 0x89, 0x42, r_base as u8]);
        s.emit(&[0x83, 0xef, 2, 0x83, 0xe9, 16, 0x85, 0xf6]);
        s.branch(0x75, &lbl("high"));
        s.emit(&[0xbe, top, 0]);
        s.label(&lbl("low"));
        s.emit(&[0x8b, 0x43, a_base as u8, 0x89, 0x42, a_base as u8]);
        s.emit(&[0x83, 0xee, 2, 0x83, 0xef, 2]);
        s.branch(0x79, &lbl("low"));
        s.label(&lbl("clear"));
        s.emit(&[0x89, 0x52, a_base as u8, 0x83, 0xee, 2]);
        s.branch(0x79, &lbl("clear"));
        for k in reg_base..nw {
            s.bp_operand(0x8b, r_reg(k).unwrap(), r_base + k * 2);
        }
    }

    s.label(&lbl("loop"));
    s.bp_operand(0xd1, 4, a_base); // shl word a[0], 1
    for k in 1..nw {
        s.bp_operand(0xd1, 2, a_base + k * 2); // rcl a[k], 1
    }
    for k in 0..nw {
        if let Some(reg) = r_reg(k) {
            s.emit(&[0xd1, 0xd0 + reg]); // rcl reg,1
        } else {
            s.bp_operand(0xd1, 2, r_base + k * 2);
        }
    }
    s.label(&lbl("compare"));
    // A standalone 64-bit remainder needs neither a quotient increment
    // nor a jump around it. The entire correction fits in four registers.
    let trial = nw == 4 && out == WideResult::Remainder;
    if trial {
        // A smaller high limb proves the comparison immediately. Otherwise
        // try the subtraction once and use the final borrow as the decision.
        s.bp_operand(0x3b, 6, b_base + 6);
        s.branch(0x72, &lbl("skip"));
    } else {
        for k in (0..nw).rev() {
            let reg = r_reg(k).unwrap_or_else(|| {
                s.bp_operand(0x8b, 0, r_base + k * 2);
                0
            });
            s.bp_operand(0x3b, reg, b_base + k * 2);
            s.branch(0x72, &lbl("skip"));
            if k > 0 {
                s.branch(0x77, &lbl("sub"));
            }
        }
    }
    s.label(&lbl("sub"));
    for k in 0..nw {
        if let Some(reg) = r_reg(k) {
            s.bp_operand(if k == 0 { 0x2b } else { 0x1b }, reg, b_base + k * 2);
        } else {
            s.bp_operand(0x8b, 0, b_base + k * 2);
            s.bp_operand(if k == 0 { 0x29 } else { 0x19 }, 0, r_base + k * 2);
        }
    }
    if trial {
        s.branch(0x73, &lbl("skip"));
        for k in 0..nw {
            s.bp_operand(
                if k == 0 { 0x03 } else { 0x13 },
                r_reg(k).unwrap(),
                b_base + k * 2,
            );
        }
    }
    if out != WideResult::Remainder {
        s.bp_operand(0xff, 0, a_base); // inc word a[0] (set Q bit 0)
    }
    s.label(&lbl("skip"));
    s.emit(&[0x49]); // dec cx
    s.branch(0x75, &lbl("loop"));

    s.label(&lbl("finish"));
    if out != WideResult::Quotient {
        for k in reg_base..nw {
            s.bp_operand(0x89, r_reg(k).unwrap(), r_base + k * 2);
        }
    }
    s.emit(&[0x5f]); // restore DI

    s.label(&lbl("sign"));
    match out {
        WideResult::Both => s.emit(&[0x5e]),
        WideResult::Quotient | WideResult::Remainder => {
            let src = if out == WideResult::Remainder {
                r_base
            } else {
                a_base
            };
            s.emit(&[0xbe]);
            s.word(src as u16);
        }
    }
    s.bp_operand(0x8b, 3, 6);
    s.emit(&[0xb9, nw as u8, 0]);
    if signed {
        s.bp_operand(0xf7, 0, sign_slot); // TEST initializes the borrow to zero
        s.word(0x8000);
        s.branch(0x74, &lbl("copy"));
        counted_words(
            s,
            &[
                0xb8, 0, 0, 0x1b, 0x02, 0x89, 0x07, 0x8d, 0x74, 2, 0x8d, 0x5f,
                2, // LEA SI/BX (preserve borrow)
            ],
        );
        s.relative(0xe9, &lbl("done"));
    }
    s.label(&lbl("copy"));
    counted_words(
        s,
        &[
            0x8b, 0x02, 0x89, 0x07, // DS:BX <- SS:[BP+SI]
            0x46, 0x46, 0x43, 0x43, // advance SI and BX by a word
        ],
    );
    s.label(&lbl("done"));
    s.emit(&[0x5e]);
    if nw == 4 && !signed {
        s.emit(&[0x5d, 0xcb]); // no local storage to discard
    } else {
        epilogue(s);
    }
}

enum ShiftKind {
    Shl,
    Shr,
    Sar,
}

/// A 64-bit value fits in AX, DX, BX and SI. Number those registers
/// from the fill end. A whole-word step is the same permutation in
/// either direction. The final XCHG discards the far end of the value.
fn shift_registers(s: &mut Segment, name: &str, kind: ShiftKind) {
    let lbl = |tag: &str| format!("{name}/{tag}");
    let left = matches!(kind, ShiftKind::Shl);
    let regs = [0u8, 2, 3, 6];
    let off = |i: usize| (if left { i } else { 3 - i }) as i16 * 2;
    s.bp_operand(0x8b, 1, 8);
    s.emit(&[0x83, 0xe1, 63]); // and cx,63
    s.label(&lbl("masked"));
    s.emit(&[0x56, 0x57]); // save si, di
    s.bp_operand(0x8b, 7, 6);
    for (i, reg) in regs.into_iter().enumerate() {
        s.bp_operand(0x8b, reg, 10 + off(i));
    }
    s.emit(&[0x83, 0xf9, 16]); // cmp cx,16
    s.branch(0x72, &lbl("bits"));
    s.label(&lbl("word"));
    s.emit(&[0x92, 0x93, 0x96]); // xchg ax,dx; xchg ax,bx; xchg ax,si
    if matches!(kind, ShiftKind::Sar) {
        s.emit(&[0x92, 0x99, 0x92]); // sign of DX into AX
    } else {
        s.emit(&[0x31, 0xc0]); // xor ax,ax
    }
    s.emit(&[0x83, 0xe9, 16, 0x83, 0xf9, 16]); // sub cx,16; cmp cx,16
    s.branch(0x73, &lbl("word"));
    s.label(&lbl("bits"));
    // JCXZ skips the four 2-byte shifts and the 2-byte LOOP.
    s.emit(&[0xe3, 10]);
    let first = match kind {
        ShiftKind::Shl => 0xe0,
        ShiftKind::Shr => 0xe8,
        ShiftKind::Sar => 0xf8,
    };
    s.emit(&[0xd1, first]);
    for reg in &regs[1..] {
        s.emit(&[0xd1, (if left { 0xd0 } else { 0xd8 }) | reg]);
    }
    s.emit(&[0xe2, 0xf6]); // loop -10
    for i in 0..4 {
        let d = 2 * i;
        let reg = regs[if left { i } else { 3 - i }];
        let m = (reg << 3) | 5; // [di + d]
        if d == 0 {
            s.emit(&[0x89, m]);
        } else {
            s.emit(&[0x89, m | 0x40, d as u8]);
        }
    }
    s.emit(&[0x5f, 0x5e]);
}

/// Wide shift for `nw` = 4 (64-bit) or 8 (128-bit).
/// Stack: [bp+6]=dst, [bp+8]=shift_amount (u16), [bp+10..10+2*nw]=a.
fn emit_shift_wide(s: &mut Segment, name: &str, nw: i16, kind: ShiftKind) {
    prologue(s, name, 0);
    let lbl = |tag: &str| format!("{name}/{tag}");
    if nw == 4 {
        shift_registers(s, name, kind);
        epilogue(s);
        return;
    }
    debug_assert_eq!(nw, 8);
    let mask = (nw * 16 - 1) as u8;

    // n = 16*q + r. Keep n in AX, shift the argument by r in place,
    // then fuse the whole-word displacement into the return copy.
    s.bp_operand(0x8b, 0, 8); // mov ax, [bp+8]
    s.emit(&[0x25, mask, 0]); // ax &= W-1
    s.label(&lbl("masked"));
    s.emit(&[0x89, 0xc1, 0x83, 0xe1, 15]); // cx = ax & 15
    s.branch(0x74, &lbl("copy")); // jz copy

    s.label(&lbl("loop"));
    match kind {
        ShiftKind::Shl => {
            s.bp_operand(0xd1, 4, 10); // shl [bp+10], 1
            for k in 1..nw {
                s.bp_operand(0xd1, 2, 10 + k * 2); // rcl [bp+10+2k], 1
            }
        }
        ShiftKind::Shr | ShiftKind::Sar => {
            let first_reg = if matches!(kind, ShiftKind::Sar) { 7 } else { 5 };
            s.bp_operand(0xd1, first_reg, 10 + (nw - 1) * 2); // shr/sar top word, 1
            for k in (0..(nw - 1)).rev() {
                s.bp_operand(0xd1, 3, 10 + k * 2); // rcr [bp+10+2k], 1
            }
        }
    }
    s.emit(&[0x49]); // dec cx
    s.branch(0x75, &lbl("loop"));

    s.label(&lbl("copy"));
    // Read the private argument copy from SS and write to the caller's DS.
    // Avoid a second prefix on REP MOVSW even when the segments differ.
    s.emit(&[0x56, 0x57, 0x1e, 0x06]); // save si, di, ds, es
    s.emit(&[0x1e, 0x07, 0x16, 0x1f, 0xfc]); // es = ds; ds = ss; cld
    s.bp_operand(0x8b, 7, 6); // mov di, [bp+6]
    s.bp_operand(0x8d, 6, 10); // lea si, [bp+10]
    // CX is zero on both exits from the residual loop. A zero quotient
    // needs a single copy, avoiding setup for a zero-length fill.
    s.emit(&[0xb1, 4, 0xd3, 0xe8, 0xb1, nw as u8]); // ax = q; cl = nw
    s.branch(0x74, &lbl("move")); // ZF from SHR, count is always 4
    s.emit(&[0x29, 0xc1]); // cx = nw - q
    if matches!(kind, ShiftKind::Shl) {
        s.emit(&[0x91, 0x92, 0x31, 0xc0, 0xf3, 0xab]); // dx = nw - q; fill q zeros
        s.emit(&[0x89, 0xd1]); // copy the low nw - q words
    } else {
        s.emit(&[0x89, 0xc2, 0xd1, 0xe0, 0x01, 0xc6]); // dx = q; si += 2*q
        s.emit(&[0xf3, 0xa5, 0x89, 0xd1]); // copy the high nw - q words; cx = q
        if matches!(kind, ShiftKind::Sar) {
            s.bp_operand(0x8b, 0, 10 + (nw - 1) * 2);
            s.emit(&[0x99, 0x92]); // cwd; xchg ax, dx
        } else {
            s.emit(&[0x31, 0xc0]);
        }
        s.emit(&[0xf3, 0xab]); // fill q sign or zero words
        s.relative(0xe9, &lbl("restore"));
    }
    s.label(&lbl("move"));
    s.emit(&[0xf3, 0xa5]); // rep movsw
    s.label(&lbl("restore"));
    s.emit(&[0x07, 0x1f, 0x5f, 0x5e]); // restore es, ds, di, si
    epilogue(s);
}
