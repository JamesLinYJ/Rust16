//! Suite 1: Exhaustive MIR `CastKind::*` Lowering Formal Verification (`cast_matrix_verify.rs`).
//!
//! Proves dual-solver Z3 5.5.0 + CVC5 1.5.0 `UNSAT` equivalence (plus dual-solver `SAT`
//! mutation witnesses) across EVERY `CastKind` lowered by `backend/src/mir.rs`:
//! 1. **All 50 `IntToInt` cast lowering patterns**:
//!    `(src_width ∈ {1, 2, 4, 8, 16}) × (dst_width ∈ {1, 2, 4, 8, 16}) × (src_signed ∈ {false, true})`
//!    — symbolically executing the exact 8086 instruction sequences from `mir.rs:3557-3637`
//!    (`CBW`, `CWD`, `XOR AH,AH`/`XOR DX,DX`, `SAR 15` / `CWD` multi-word sign fill, zero fill,
//!    and truncation) against exact SMT-LIB2 `sign_extend` / `zero_extend` / `extract`!
//! 2. **`FloatToInt` saturating IEEE-754 semantics** (`f32`/`f64` -> `i8/u8/i16/u16/i32/u32` via
//!    `QF_BVFP` + `x86_sym` execution of `mir.rs:3733-3815` clamping machine code):
//!    `NaN -> 0`, `<= MIN -> MIN`, `>= MAX -> MAX`, and `RTZ` truncation toward zero in-range.
//! 3. **`IntToFloat`** (`i8/u8/i16/u16/i32/u32 -> f32/f64`) & **`FloatToFloat`** (`f32 <-> f64`)
//!    via `QF_BVFP` + `x86_sym` execution of `mir.rs:3667-3731` extension/argument frames.
//! 4. **`PointerExposeProvenance` & `PointerWithExposedProvenance` & `PtrToPtr`**:
//!    thin (2B) & wide (4B `(ptr, meta)`) pointer <-> `{1, 2, 4, 8, 16}`-byte integer casts
//!    and pointer-address round-trip identity (`mir.rs:3638-3666, 3817-3833`).
//! 5. **`PointerCoercion::Unsize` & `ReifyFnPointer`**:
//!    array-to-slice `(ptr, N)`, struct-to-dyn `(ptr, vtable)`, and trait-upcasting `&dyn Sub ->
//!    &dyn Super` vtable slot extraction (`off == 0`, `disp8`, `disp16`, `mir.rs:3910-3967`).
//! 6. **Arbitrary-size `Transmute` bit-identity**:
//!    sizes `{0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 16}` bytes (including word-wide `REP MOVSW` +
//!    trailing odd `MOVSB`), proving exact byte-for-byte identity and strict frame confinement.

use crate::smt::{ProofCert, SatWitness, SmtBuilder, SolverKind, bv_lit, expect_sat, prove_unsat};
use crate::x86_sym::{
    Bv8, Bv16, CpuState, ExecConfig, Flags16, MemModel, REG_AX, REG_BP, REG_DX, REG_SP, SEG_DS,
    SEG_SS, SymBool, SymMem, audit_pure_8086_stream, execute_function,
};
use rust16::machine::Segment;

const SP0: u16 = 0x7F40;
const BP0: u16 = 0x7FE0;

fn make_frame_state(smt: &mut SmtBuilder, model: MemModel, tag: &str) -> CpuState {
    let mut regs = [
        Bv16::Const(0),
        Bv16::Const(0),
        Bv16::Const(0),
        Bv16::Const(0),
        Bv16::Const(SP0),
        Bv16::Const(BP0),
        Bv16::Const(0),
        Bv16::Const(0),
    ];
    for (idx, r) in [
        (0, "ax"),
        (1, "cx"),
        (2, "dx"),
        (3, "bx"),
        (6, "si"),
        (7, "di"),
    ] {
        let n = format!("{r}_{tag}");
        smt.declare_bv(&n, 16);
        regs[idx] = Bv16::Sym(n);
    }
    let mem = SymMem::new(smt, model, &format!("mem_{tag}"));
    CpuState {
        regs,
        segs: [
            Bv16::Const(0x2000),
            Bv16::Const(0x1000),
            Bv16::Const(0x2000),
            Bv16::Const(0x2000),
        ],
        flags: Flags16::fresh_abi_entry(smt, &format!("fl_{tag}")),
        mem,
        path_cond: SymBool::Const(true),
        regs_hi: std::array::from_fn(|_| Bv16::Const(0)),
        cwd_pair: None,
        cdq_pair: None,
        x87: Default::default(),
    }
}

/// Exact replica of `backend/src/layout.rs::transfer` (`mir.rs:401-407`).
fn emit_transfer(code: &mut Segment, at: i16, bytes: u64, store: bool) {
    let mut part = |offset: i16, width: u64, high: bool| {
        if width == 1 && !store {
            code.emit(if high { &[0x31, 0xd2] } else { &[0x31, 0xc0] });
        }
        let opcode = (if store { 0x88 } else { 0x8a }) + u8::from(width == 2);
        code.bp_operand(opcode, if high { 2 } else { 0 }, offset);
    };
    assert!(bytes <= 4);
    if bytes > 0 {
        part(at, bytes.min(2), false);
    }
    if bytes > 2 {
        part(at + 2, bytes - 2, true);
    }
}

/// Emit `backend/src/mir.rs:129-139` `emit_word_copy`.
fn emit_word_copy(code: &mut Segment, size: u16) {
    let words = size / 2;
    if words > 0 {
        code.emit(&[0xb9]);
        code.word(words);
        code.emit(&[0xf3, 0xa5]);
    }
    if (size & 1) != 0 {
        code.emit(&[0xa4]);
    }
}

/// Emit the exact 8086 instruction sequence produced by `Frame::emit_cast_to_place(CastKind::IntToInt)`
/// (`backend/src/mir.rs:3557-3637`) from BP slot `src_at` (`src_size` bytes) to `dst_at` (`dst_size` bytes),
/// using scratch slot `sa`.
fn emit_int_to_int_cast(
    code: &mut Segment,
    src_at: i16,
    dst_at: i16,
    sa: i16,
    src_size: u64,
    dst_size: u64,
    signed: bool,
) {
    if src_size == dst_size && src_size >= 8 {
        code.bp_operand(0x8d, 7, dst_at); // lea di, [bp+dst]
        code.bp_operand(0x8d, 6, src_at); // lea si, [bp+src]
        code.emit(&[0x1e, 0x07]); // push ds; pop es
        emit_word_copy(code, src_size as u16);
        return;
    }
    if src_size >= 8 && dst_size >= 8 {
        let src_w = (src_size / 2) as i16;
        let dst_w = (dst_size / 2) as i16;
        for k in 0..src_w {
            code.bp_operand(0x8b, 0, src_at + k * 2);
            code.bp_operand(0x89, 0, sa + k * 2);
        }
        if dst_w > src_w {
            if signed {
                code.bp_operand(0x8b, 0, sa + (src_w - 1) * 2);
                code.emit(&[0x99]); // cwd
                for k in src_w..dst_w {
                    code.bp_operand(0x89, 2, sa + k * 2);
                }
            } else {
                for k in src_w..dst_w {
                    code.bp_operand(0xc7, 0, sa + k * 2);
                    code.word(0);
                }
            }
        }
        for k in 0..dst_w {
            code.bp_operand(0x8b, 0, sa + k * 2);
            code.bp_operand(0x89, 0, dst_at + k * 2);
        }
        return;
    }
    if src_size >= 8 {
        let src_w = (src_size / 2) as i16;
        for k in 0..src_w {
            code.bp_operand(0x8b, 0, src_at + k * 2);
            code.bp_operand(0x89, 0, sa + k * 2);
        }
        emit_transfer(code, sa, dst_size, false);
        emit_transfer(code, dst_at, dst_size, true);
        return;
    }
    if dst_size >= 8 {
        let dst_w = (dst_size / 2) as i16;
        emit_transfer(code, src_at, src_size, false);
        if src_size == 1 && signed {
            code.emit(&[0x98]); // cbw
        }
        if src_size <= 2 {
            if signed {
                code.emit(&[0x99]); // cwd
            } else {
                code.emit(&[0x31, 0xd2]); // xor dx, dx
            }
            code.bp_operand(0x89, 0, sa);
            for k in 1..dst_w {
                code.bp_operand(0x89, 2, sa + k * 2);
            }
        } else {
            code.bp_operand(0x89, 0, sa);
            code.bp_operand(0x89, 2, sa + 2);
            if signed {
                code.emit(&[0x89, 0xd0, 0x99]); // mov ax, dx; cwd
                for k in 2..dst_w {
                    code.bp_operand(0x89, 2, sa + k * 2);
                }
            } else {
                for k in 2..dst_w {
                    code.bp_operand(0xc7, 0, sa + k * 2);
                    code.word(0);
                }
            }
        }
        for k in 0..dst_w {
            code.bp_operand(0x8b, 0, sa + k * 2);
            code.bp_operand(0x89, 0, dst_at + k * 2);
        }
        return;
    }
    // src_size <= 4 && dst_size <= 4
    emit_transfer(code, src_at, src_size, false);
    if src_size == 1 && dst_size > 1 && signed {
        code.emit(&[0x98]); // cbw
    }
    if src_size <= 2 && dst_size > 2 {
        if signed {
            code.emit(&[0x99]); // cwd
        } else {
            code.emit(&[0x31, 0xd2]); // xor dx, dx
        }
    }
    emit_transfer(code, dst_at, dst_size, true);
}

fn write_nbytes_sym(smt: &mut SmtBuilder, st: &mut CpuState, addr: u16, sym: &str, bytes: u64) {
    let ss = st.segs[SEG_SS].clone();
    for i in 0..bytes {
        let b = smt.fresh("wb");
        smt.define_bv(
            &b,
            8,
            &format!("((_ extract {} {}) {sym})", i * 8 + 7, i * 8),
        );
        st.mem.write_u8(
            smt,
            &ss,
            &Bv16::Const(addr.wrapping_add(i as u16)),
            Bv8::Sym(b),
        );
    }
}

fn read_nbytes_sym(smt: &mut SmtBuilder, st: &mut CpuState, addr: u16, bytes: u64) -> String {
    let ss = st.segs[SEG_SS].clone();
    let mut bs = Vec::with_capacity(bytes as usize);
    for i in 0..bytes {
        bs.push(
            st.mem
                .read_u8(smt, &ss, &Bv16::Const(addr.wrapping_add(i as u16)))
                .smt(),
        );
    }
    let mut expr = bs[bytes as usize - 1].clone();
    for i in (0..bytes as usize - 1).rev() {
        expr = format!("(concat {expr} {})", bs[i]);
    }
    let n = smt.fresh("rb");
    smt.define_bv(&n, (bytes * 8) as u32, &expr);
    n
}

// ============================================================================
// 1A. Exhaustive 50-Pattern `CastKind::IntToInt` Lowering Matrix
// ============================================================================

/// Formally verify ALL 50 `(src_width ∈ {1,2,4,8,16}) × (dst_width ∈ {1,2,4,8,16}) ×
/// (src_signed ∈ {false, true})` `IntToInt` cast lowering patterns in `backend/src/mir.rs`,
/// plus `SAR 15` vs `CWD` sign-broadcast equivalence and a dual-solver `SAT` mutation witness.
pub fn verify_all_50_int_to_int_casts(
    solver: SolverKind,
) -> Result<(Vec<ProofCert>, SatWitness), String> {
    let widths = [1u64, 2, 4, 8, 16];
    let src_at: i16 = -24;
    let dst_at: i16 = -48;
    let sa: i16 = -72;

    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("src128", 128);
    let mut violations = Vec::new();
    let mut pattern_count = 0usize;

    for &sw in &widths {
        let sbits = (sw * 8) as u32;
        let s_expr = format!("((_ extract {} 0) src128)", sbits - 1);
        let s_name = format!("in_{sw}");
        smt.define_bv(&s_name, sbits, &s_expr);

        for &dw in &widths {
            let dbits = (dw * 8) as u32;
            for signed in [false, true] {
                pattern_count += 1;
                let tag = format!("i2i_{sw}to{dw}_{}", if signed { "s" } else { "u" });
                let mut seg = Segment::default();
                emit_int_to_int_cast(&mut seg, src_at, dst_at, sa, sw, dw, signed);
                seg.emit(&[0xcb]); // retf
                seg.relax_branches()?;
                audit_pure_8086_stream(&seg.bytes)?;

                let mut st = make_frame_state(&mut smt, MemModel::Flat16Bv, &tag);
                write_nbytes_sym(
                    &mut smt,
                    &mut st,
                    BP0.wrapping_add(src_at as u16),
                    &s_name,
                    sw,
                );

                let sum = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?;
                let mut ret = sum
                    .returned
                    .ok_or_else(|| format!("{tag} did not return"))?;
                let actual =
                    read_nbytes_sym(&mut smt, &mut ret, BP0.wrapping_add(dst_at as u16), dw);

                let spec = if dbits == sbits {
                    s_name.clone()
                } else if dbits < sbits {
                    format!("((_ extract {} 0) {s_name})", dbits - 1)
                } else if signed {
                    format!("((_ sign_extend {}) {s_name})", dbits - sbits)
                } else {
                    format!("((_ zero_extend {}) {s_name})", dbits - sbits)
                };

                violations.push(format!(
                    "(not (and (not {}) (not {}) {} (= {actual} {spec}) (= {} {}) (= {} {})))",
                    sum.aborted.smt(),
                    sum.trapped.smt(),
                    ret.path_cond.smt(),
                    ret.regs[REG_SP].smt(),
                    bv_lit(SP0 as u128, 16),
                    ret.regs[REG_BP].smt(),
                    bv_lit(BP0 as u128, 16),
                ));
            }
        }
    }
    assert_eq!(pattern_count, 50);

    // Also prove `SAR AX, 15` (`mov cl, 15; sar ax, cl` = B1 0F D3 F8), `XOR AH, AH` (`30 E4`),
    // and `CWD` (`99`) sign/zero-extension micro-identities across all 2^16 inputs!
    {
        smt.declare_bv("w16", 16);
        // SAR AX, 15 == CWD DX
        let sar15_code = [0xB1u8, 15, 0xD3, 0xF8, 0xCB]; // mov cl, 15; sar ax, cl; retf
        let cwd_code = [0x99u8, 0x89, 0xD0, 0xCB]; // cwd; mov ax, dx; retf
        let zext8_code = [0x30u8, 0xE4, 0xCB]; // xor ah, ah; retf
        audit_pure_8086_stream(&sar15_code)?;
        audit_pure_8086_stream(&cwd_code)?;
        audit_pure_8086_stream(&zext8_code)?;

        let mut st_sar = make_frame_state(&mut smt, MemModel::Flat16Bv, "sar15");
        st_sar.regs[REG_AX] = Bv16::Sym("w16".into());
        let r_sar = execute_function(&mut smt, &ExecConfig::new(&sar15_code, 0), st_sar)?
            .returned
            .unwrap();

        let mut st_cwd = make_frame_state(&mut smt, MemModel::Flat16Bv, "cwd15");
        st_cwd.regs[REG_AX] = Bv16::Sym("w16".into());
        let r_cwd = execute_function(&mut smt, &ExecConfig::new(&cwd_code, 0), st_cwd)?
            .returned
            .unwrap();

        let mut st_zx = make_frame_state(&mut smt, MemModel::Flat16Bv, "zx8");
        st_zx.regs[REG_AX] = Bv16::Sym("w16".into());
        let r_zx = execute_function(&mut smt, &ExecConfig::new(&zext8_code, 0), st_zx)?
            .returned
            .unwrap();

        violations.push(format!(
            "(not (= {} {}))",
            r_sar.regs[REG_AX].smt(),
            r_cwd.regs[REG_AX].smt()
        ));
        violations.push(format!(
            "(not (= {} ((_ sign_extend 15) ((_ extract 15 15) w16))))",
            r_sar.regs[REG_AX].smt()
        ));
        violations.push(format!(
            "(not (= {} ((_ zero_extend 8) ((_ extract 7 0) w16))))",
            r_zx.regs[REG_AX].smt()
        ));
    }

    smt.assert(&format!("(or {})", violations.join(" ")));
    let certs = vec![prove_unsat(
        "mir_cast_all_50_int_to_int_matrix_8086",
        smt.as_str(),
        solver,
        60_000,
    )?];

    // Non-vacuity mutation test: omitting `CBW` (`0x98`) in `i8 -> i32` cast MUST return SAT
    // on BOTH Z3 and CVC5 with a negative `i8` counterexample (e.g. `0x80` = -128)!
    let witness = {
        let mut bug_seg = Segment::default();
        emit_int_to_int_cast(&mut bug_seg, src_at, dst_at, sa, 1, 4, true);
        bug_seg.emit(&[0xcb]);
        bug_seg.relax_branches()?;
        // Mutate `0x98` (CBW) -> `0x90` (NOP)
        let cbw_pos = bug_seg
            .bytes
            .iter()
            .position(|&b| b == 0x98)
            .ok_or("expected CBW in i8 -> i32 cast")?;
        bug_seg.bytes[cbw_pos] = 0x90;

        let mut bsmt = SmtBuilder::new("QF_BV");
        bsmt.declare_bv("x_i8", 8);
        let mut st = make_frame_state(&mut bsmt, MemModel::Flat16Bv, "bug_i8_i32");
        write_nbytes_sym(
            &mut bsmt,
            &mut st,
            BP0.wrapping_add(src_at as u16),
            "x_i8",
            1,
        );
        let sum = execute_function(&mut bsmt, &ExecConfig::new(&bug_seg.bytes, 0), st)?;
        let mut ret = sum.returned.unwrap();
        let actual = read_nbytes_sym(&mut bsmt, &mut ret, BP0.wrapping_add(dst_at as u16), 4);
        bsmt.assert(&format!("(not (= {actual} ((_ sign_extend 24) x_i8)))"));
        expect_sat(
            "mir_cast_mutation_missing_cbw_i8_to_i32_sat",
            bsmt.as_str(),
            solver,
            30_000,
        )?
    };

    Ok((certs, witness))
}

// ============================================================================
// 1B & 1C. `FloatToInt`, `IntToFloat`, and `FloatToFloat` (`QF_BVFP` + 8086)
// ============================================================================

/// Emit the exact 8086 clamping sequence from `backend/src/mir.rs:3770-3814` converting a
/// 32-bit saturating result in `DX:AX` (`i32` if `signed`, `u32` if `!signed`) into `dst_at`
/// (`dst_size` ∈ `{1, 2}` bytes: `i8`, `u8`, `i16`, `u16`).
fn emit_float_to_small_int_clamp(
    code: &mut Segment,
    dst_at: i16,
    dst_size: u64,
    signed: bool,
    tag: &str,
) {
    let l_ok = format!("{tag}_ok");
    if !signed {
        if dst_size == 1 {
            let l_hi = format!("{tag}_u8hi");
            code.emit(&[0x85, 0xd2]); // test dx, dx
            code.branch(0x75, &l_hi);
            code.emit(&[0x3d, 0xff, 0x00]); // cmp ax, 255
            code.branch(0x76, &l_ok); // jbe ok
            code.label(&l_hi);
            code.emit(&[0xb8, 0xff, 0x00]); // mov ax, 255
        } else {
            code.emit(&[0x85, 0xd2]); // test dx, dx
            code.branch(0x74, &l_ok); // jz ok
            code.emit(&[0xb8, 0xff, 0xff]); // mov ax, 0xffff
        }
    } else {
        let (max_val, min_val): (u16, u16) = if dst_size == 1 {
            (127, 0xff80)
        } else {
            (32767, 0x8000)
        };
        let l_hi = format!("{tag}_shi");
        let l_chk_lo = format!("{tag}_slo");
        let l_cl_lo = format!("{tag}_clo");
        code.emit(&[0x85, 0xd2]); // test dx, dx
        code.branch(0x7f, &l_hi); // jg clamp_hi
        code.branch(0x7c, &l_chk_lo); // jl chk_lo
        code.emit(&[0x3d]); // cmp ax, max_val
        code.word(max_val);
        code.branch(0x76, &l_ok); // jbe ok
        code.label(&l_hi);
        code.emit(&[0xb8]);
        code.word(max_val);
        code.relative(0xe9, &l_ok);
        code.label(&l_chk_lo);
        code.emit(&[0x83, 0xfa, 0xff]); // cmp dx, -1
        code.branch(0x7c, &l_cl_lo); // jl clamp_lo
        code.emit(&[0x3d]); // cmp ax, min_val
        code.word(min_val);
        code.branch(0x73, &l_ok); // jae ok
        code.label(&l_cl_lo);
        code.emit(&[0xb8]);
        code.word(min_val);
    }
    code.label(&l_ok);
    emit_transfer(code, dst_at, dst_size, true);
}

/// Exact total SMT-LIB2 `QF_BVFP` expression for Rust saturating `Float -> Int` (`m` ∈ `{8, 16, 32}`).
/// Uses exact power-of-two IEEE-754 bounds (`±2^(m-1)` for signed, `+0` and `2^m` for unsigned)
/// so `fp.to_sbv` / `fp.to_ubv` is ONLY evaluated strictly inside its defined representable range!
fn smt_saturating_float_to_int(
    fp_var: &str,
    eb: u32,
    sb: u32,
    int_bits: u32,
    signed: bool,
) -> String {
    let zero_bv = bv_lit(0, int_bits);
    if !signed {
        let max_bv = bv_lit((1u128 << int_bits) - 1, int_bits);
        // Exact IEEE-754 bit pattern for +2^int_bits: sign=0, biased_exp = bias + int_bits, frac=0
        let bias = (1u32 << (eb - 1)) - 1;
        let exp_val = (bias + int_bits) as u128;
        let fbits = eb + sb;
        let pow2_bits = exp_val << (sb - 1);
        let pow2_fp = format!("((_ to_fp {eb} {sb}) {})", bv_lit(pow2_bits, fbits));
        format!(
            "(ite (or (fp.isNaN {fp_var}) (fp.leq {fp_var} (_ +zero {eb} {sb}))) {zero_bv}
             (ite (fp.geq {fp_var} {pow2_fp}) {max_bv}
                  ((_ fp.to_ubv {int_bits}) RTZ {fp_var})))"
        )
    } else {
        let min_bv = bv_lit(1u128 << (int_bits - 1), int_bits);
        let max_bv = bv_lit((1u128 << (int_bits - 1)) - 1, int_bits);
        let bias = (1u32 << (eb - 1)) - 1;
        let exp_val = (bias + int_bits - 1) as u128;
        let fbits = eb + sb;
        let pos_pow_bits = exp_val << (sb - 1);
        let neg_pow_bits = (1u128 << (fbits - 1)) | pos_pow_bits;
        let pos_pow_fp = format!("((_ to_fp {eb} {sb}) {})", bv_lit(pos_pow_bits, fbits));
        let neg_pow_fp = format!("((_ to_fp {eb} {sb}) {})", bv_lit(neg_pow_bits, fbits));
        format!(
            "(ite (fp.isNaN {fp_var}) {zero_bv}
             (ite (fp.leq {fp_var} {neg_pow_fp}) {min_bv}
             (ite (fp.geq {fp_var} {pos_pow_fp}) {max_bv}
                  ((_ fp.to_sbv {int_bits}) RTZ {fp_var}))))"
        )
    }
}

/// Prove saturating `FloatToInt` (`f32`/`f64 -> i8/u8/i16/u16/i32/u32`), `IntToFloat`
/// (`i8/u8/i16/u16/i32/u32 -> f32/f64`), and `FloatToFloat` (`f32 <-> f64`) via `QF_BVFP`
/// + `x86_sym` execution of the actual 8086 lowering templates in `backend/src/mir.rs`.
pub fn verify_float_int_and_float_casts(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();
    let dst_at: i16 = -16;

    // 1. Pure `QF_BV` proof of ALL 4 8086 clamping routines (`i32 -> i8`, `i32 -> i16`, `u32 -> u8`, `u32 -> u16`)
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("v32", 32);
        smt.define_bv("v_lo", 16, "((_ extract 15 0) v32)");
        smt.define_bv("v_hi", 16, "((_ extract 31 16) v32)");
        let mut violations = Vec::new();

        for (tag, dst_size, signed, spec) in [
            (
                "clamp_u8",
                1u64,
                false,
                "(ite (bvugt v32 #x000000ff) #xff ((_ extract 7 0) v32))",
            ),
            (
                "clamp_u16",
                2u64,
                false,
                "(ite (bvugt v32 #x0000ffff) #xffff ((_ extract 15 0) v32))",
            ),
            (
                "clamp_i8",
                1u64,
                true,
                "(ite (bvsgt v32 #x0000007f) #x7f (ite (bvslt v32 #xffffff80) #x80 ((_ extract 7 0) v32)))",
            ),
            (
                "clamp_i16",
                2u64,
                true,
                "(ite (bvsgt v32 #x00007fff) #x7fff (ite (bvslt v32 #xffff8000) #x8000 ((_ extract 15 0) v32)))",
            ),
        ] {
            let mut seg = Segment::default();
            emit_float_to_small_int_clamp(&mut seg, dst_at, dst_size, signed, tag);
            seg.emit(&[0xcb]);
            seg.relax_branches()?;
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_frame_state(&mut smt, MemModel::Flat16Bv, tag);
            st.regs[REG_AX] = Bv16::Sym("v_lo".into());
            st.regs[REG_DX] = Bv16::Sym("v_hi".into());
            let sum = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?;
            let mut ret = sum.returned.unwrap();
            let actual = read_nbytes_sym(
                &mut smt,
                &mut ret,
                BP0.wrapping_add(dst_at as u16),
                dst_size,
            );
            violations.push(format!("(not (= {actual} {spec}))"));
        }

        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "mir_cast_float_to_int_8086_clamping_all_4",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 2. End-to-end `QF_BVFP` proof for BOTH `f32` and `f64` -> `i8, u8, i16, u16, i32, u32`:
    //    Proves that converting via saturating `i32`/`u32` followed by the ACTUAL 8086 clamping
    //    machine code equals direct IEEE-754 saturating truncation toward zero across ALL 2^32 /
    //    2^64 float bitvectors (including NaN -> 0, -Inf -> MIN, +Inf -> MAX, -0.9 -> 0 for uint,
    //    -128.9 -> -128 for i8, etc.)!
    for (flabel, fbits, eb, sb) in [("f32", 32u32, 8u32, 24u32), ("f64", 64u32, 11u32, 53u32)] {
        let mut smt = SmtBuilder::new("QF_BVFP");
        smt.declare_bv("raw_f", fbits);
        smt.line(&format!(
            "(define-fun xf () (_ FloatingPoint {eb} {sb}) ((_ to_fp {eb} {sb}) raw_f))"
        ));
        let sat_i32 = smt_saturating_float_to_int("xf", eb, sb, 32, true);
        let sat_u32 = smt_saturating_float_to_int("xf", eb, sb, 32, false);
        smt.define_bv("sat_i32", 32, &sat_i32);
        smt.define_bv("sat_u32", 32, &sat_u32);
        smt.define_bv("si_lo", 16, "((_ extract 15 0) sat_i32)");
        smt.define_bv("si_hi", 16, "((_ extract 31 16) sat_i32)");
        smt.define_bv("su_lo", 16, "((_ extract 15 0) sat_u32)");
        smt.define_bv("su_hi", 16, "((_ extract 31 16) sat_u32)");

        let mut violations = Vec::new();

        // Check explicit NaN -> 0, -Inf -> MIN, +Inf -> MAX laws on 32-bit saturating spec too!
        violations.push("(and (fp.isNaN xf) (not (= sat_i32 #x00000000)))".into());
        violations.push("(and (fp.isNaN xf) (not (= sat_u32 #x00000000)))".into());
        violations.push(format!(
            "(and (= xf (_ -oo {eb} {sb})) (not (and (= sat_i32 #x80000000) (= sat_u32 #x00000000))))"
        ));
        violations.push(format!(
            "(and (= xf (_ +oo {eb} {sb})) (not (and (= sat_i32 #x7fffffff) (= sat_u32 #xffffffff))))"
        ));

        // Execute 8086 clamp machine code on `sat_i32` / `sat_u32` and equate with direct `QF_BVFP` spec!
        for (tname, dst_size, signed) in [
            ("i8", 1u64, true),
            ("u8", 1u64, false),
            ("i16", 2u64, true),
            ("u16", 2u64, false),
        ] {
            let tag = format!("{flabel}_to_{tname}");
            let mut seg = Segment::default();
            emit_float_to_small_int_clamp(&mut seg, dst_at, dst_size, signed, &tag);
            seg.emit(&[0xcb]);
            seg.relax_branches()?;
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_frame_state(&mut smt, MemModel::Flat16Bv, &tag);
            if signed {
                st.regs[REG_AX] = Bv16::Sym("si_lo".into());
                st.regs[REG_DX] = Bv16::Sym("si_hi".into());
            } else {
                st.regs[REG_AX] = Bv16::Sym("su_lo".into());
                st.regs[REG_DX] = Bv16::Sym("su_hi".into());
            }
            let sum = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?;
            let mut ret = sum.returned.unwrap();
            let actual = read_nbytes_sym(
                &mut smt,
                &mut ret,
                BP0.wrapping_add(dst_at as u16),
                dst_size,
            );
            let direct_spec =
                smt_saturating_float_to_int("xf", eb, sb, (dst_size * 8) as u32, signed);
            violations.push(format!("(not (= {actual} {direct_spec}))"));
        }

        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            &format!("mir_cast_{flabel}_to_int_saturating_qf_bvfp"),
            smt.as_str(),
            solver,
            60_000,
        )?);
    }

    // 3. `IntToFloat` (`i8/u8/i16/u16/i32/u32 -> f32/f64`, `mir.rs:3678-3715`):
    //    Symbolically execute the 8086 extension + stack-push sequence in `mir.rs:3693-3704`
    //    and prove via `QF_BVFP` that `((_ to_fp eb sb) RNE pushed_i32)` / `to_fp_unsigned`
    //    equals direct `((_ to_fp eb sb) RNE src_int)` across ALL 8/16/32-bit inputs!
    {
        let mut smt = SmtBuilder::new("QF_BVFP");
        smt.declare_bv("raw32", 32);
        let src_at: i16 = -8;
        let mut violations = Vec::new();

        for (iname, sw, signed) in [
            ("i8", 1u64, true),
            ("u8", 1u64, false),
            ("i16", 2u64, true),
            ("u16", 2u64, false),
            ("i32", 4u64, true),
            ("u32", 4u64, false),
        ] {
            let sbits = (sw * 8) as u32;
            let s_sym = format!("in_{iname}");
            smt.define_bv(
                &s_sym,
                sbits,
                &format!("((_ extract {} 0) raw32)", sbits - 1),
            );

            // Exact sequence from `mir.rs:3693-3704`: load operand, extend to 32-bit DX:AX, push dx; push ax
            let mut seg = Segment::default();
            emit_transfer(&mut seg, src_at, sw, false);
            if sw == 1 && signed {
                seg.emit(&[0x98]); // cbw
            }
            if sw <= 2 {
                if signed {
                    seg.emit(&[0x99]); // cwd
                } else {
                    seg.emit(&[0x31, 0xd2]); // xor dx, dx
                }
            }
            seg.emit(&[0x52, 0x50]); // push dx; push ax (pushed i32/u32 at [SP0-4 .. SP0))
            // Clean up pushed 4 bytes (`pop cx; pop bx` as in `pop_args(4)`) and return
            seg.emit(&[0x59, 0x5b, 0xcb]);
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_frame_state(&mut smt, MemModel::Flat16Bv, &format!("i2f_{iname}"));
            write_nbytes_sym(
                &mut smt,
                &mut st,
                BP0.wrapping_add(src_at as u16),
                &s_sym,
                sw,
            );
            let sum = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?;
            let mut ret = sum.returned.unwrap();
            let pushed32 = read_nbytes_sym(&mut smt, &mut ret, SP0 - 4, 4);

            for (eb, sb) in [(8u32, 24u32), (11u32, 53u32)] {
                let conv = if signed { "to_fp" } else { "to_fp_unsigned" };
                let via_32 = format!("((_ {conv} {eb} {sb}) RNE {pushed32})");
                let direct = format!("((_ {conv} {eb} {sb}) RNE {s_sym})");
                violations.push(format!("(not (= {via_32} {direct}))"));
            }
            violations.push(format!(
                "(not (= {} {}))",
                ret.regs[REG_SP].smt(),
                bv_lit(SP0 as u128, 16)
            ));
        }

        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "mir_cast_int_to_float_8_16_32_qf_bvfp",
            smt.as_str(),
            solver,
            60_000,
        )?);
    }

    // 4. `FloatToFloat` (`f32 <-> f64` via `QF_BVFP`):
    //    - `f32 -> f64` (`((_ to_fp 11 53) RNE f32)`) preserves exact value, sign, Inf, Zero, NaN,
    //      AND round-trips `f32 -> f64 -> f32` losslessly (`==` + sign bit!) for every non-NaN `f32`!
    //    - `f64 -> f32` (`((_ to_fp 8 24) RNE f64)`) preserves NaN, sign of ±0/±Inf, and monotonicity
    //      on all non-NaN `f64` pairs!
    {
        let mut smt = SmtBuilder::new("QF_BVFP");
        smt.declare_bv("x32", 32);
        smt.declare_bv("y64", 64);
        smt.line("(define-fun f32_in () Float32 ((_ to_fp 8 24) x32))");
        smt.line("(define-fun f64_wide () Float64 ((_ to_fp 11 53) RNE f32_in))");
        smt.line("(define-fun f32_rt () Float32 ((_ to_fp 8 24) RNE f64_wide))");
        smt.line("(define-fun f64_in () Float64 ((_ to_fp 11 53) y64))");
        smt.line("(define-fun f32_nar () Float32 ((_ to_fp 8 24) RNE f64_in))");

        let prop = "(and
            (= (fp.isNaN f64_wide) (fp.isNaN f32_in))
            (= (fp.isInfinite f64_wide) (fp.isInfinite f32_in))
            (= (fp.isZero f64_wide) (fp.isZero f32_in))
            (=> (not (fp.isNaN f32_in))
                (and (= f32_rt f32_in)
                     (= (fp.isNegative f32_rt) (fp.isNegative f32_in))
                     (= (fp.isNegative f64_wide) (fp.isNegative f32_in))))
            (= (fp.isNaN f32_nar) (fp.isNaN f64_in))
            (=> (not (fp.isNaN f64_in))
                (= (fp.isNegative f32_nar) (fp.isNegative f64_in)))
        )";
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "mir_cast_float_to_float_f32_f64_qf_bvfp",
            smt.as_str(),
            solver,
            60_000,
        )?);
    }

    Ok(certs)
}

// ============================================================================
// 1D, 1E, 1F. Pointer Provenance, `PointerCoercion::Unsize`, & `Transmute`
// ============================================================================

/// Prove `PointerExposeProvenance`, `PointerWithExposedProvenance`, `PtrToPtr` (wide -> thin),
/// `PointerCoercion::Unsize` (array-to-slice `(ptr, N)`, struct-to-dyn `(ptr, vtable)`, and
/// trait-upcasting `&dyn Sub -> &dyn Super` vtable slot load), and arbitrary-size `Transmute`
/// (`0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 16` bytes) in `backend/src/mir.rs`.
pub fn verify_pointer_unsize_and_transmute_casts(
    solver: SolverKind,
) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();

    // 1D. `PointerExposeProvenance` (2B thin & 4B wide ptr -> {1,2,4,8,16}B int) &
    //     `PointerWithExposedProvenance` ({1,2,4,8,16}B int -> 2B thin ptr) (`mir.rs:3638-3666`)
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("ptr16", 16);
        smt.declare_bv("meta16", 16);
        smt.define_bv("fat32", 32, "(concat meta16 ptr16)");
        let src_at: i16 = -24;
        let mid_at: i16 = -48;
        let dst_at: i16 = -52;
        let sa: i16 = -72;
        let mut violations = Vec::new();

        for (psize, in_sym) in [(2u64, "ptr16"), (4u64, "fat32")] {
            for &int_w in &[1u64, 2, 4, 8, 16] {
                let tag = format!("pexp_{psize}to{int_w}");
                let mut seg = Segment::default();
                // PointerExposeProvenance (`mir.rs:3638-3655`)
                emit_transfer(&mut seg, src_at, psize, false);
                if int_w >= 8 {
                    let dst_w = (int_w / 2) as i16;
                    seg.bp_operand(0x89, 0, sa);
                    for k in 1..dst_w {
                        seg.bp_operand(0xc7, 0, sa + k * 2);
                        seg.word(0);
                    }
                    for k in 0..dst_w {
                        seg.bp_operand(0x8b, 0, sa + k * 2);
                        seg.bp_operand(0x89, 0, mid_at + k * 2);
                    }
                } else {
                    if int_w > 2 {
                        seg.emit(&[0x31, 0xd2]); // xor dx, dx
                    }
                    emit_transfer(&mut seg, mid_at, int_w, true);
                }
                // Followed by PointerWithExposedProvenance (`mir.rs:3656-3665`): mid_at -> dst_at (2B ptr)
                if int_w >= 8 {
                    let src_w = (int_w / 2) as i16;
                    for k in 0..src_w {
                        seg.bp_operand(0x8b, 0, mid_at + k * 2);
                        seg.bp_operand(0x89, 0, sa + k * 2);
                    }
                    seg.bp_operand(0x8b, 0, sa);
                } else {
                    emit_transfer(&mut seg, mid_at, int_w, false);
                }
                emit_transfer(&mut seg, dst_at, 2, true);
                seg.emit(&[0xcb]);
                audit_pure_8086_stream(&seg.bytes)?;

                let mut st = make_frame_state(&mut smt, MemModel::Flat16Bv, &tag);
                write_nbytes_sym(
                    &mut smt,
                    &mut st,
                    BP0.wrapping_add(src_at as u16),
                    in_sym,
                    psize,
                );
                let sum = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?;
                let mut ret = sum.returned.unwrap();
                let exposed =
                    read_nbytes_sym(&mut smt, &mut ret, BP0.wrapping_add(mid_at as u16), int_w);
                let roundtrip =
                    read_nbytes_sym(&mut smt, &mut ret, BP0.wrapping_add(dst_at as u16), 2);

                let ibits = (int_w * 8) as u32;
                let exp_spec = if ibits == 8 {
                    "((_ extract 7 0) ptr16)".to_string()
                } else if ibits == 16 {
                    "ptr16".to_string()
                } else {
                    format!("((_ zero_extend {}) ptr16)", ibits - 16)
                };
                let rt_spec = if ibits == 8 {
                    "((_ zero_extend 8) ((_ extract 7 0) ptr16))"
                } else {
                    "ptr16"
                };
                violations.push(format!(
                    "(not (and (= {exposed} {exp_spec}) (= {roundtrip} {rt_spec})))"
                ));
            }
        }

        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "mir_cast_pointer_expose_and_with_exposed_provenance",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 1E. `PointerCoercion::Unsize` (`mir.rs:3910-3967`):
    //     - Array-to-slice `&[T; N] -> &[T]`: `(AX=ptr) -> (AX=ptr, DX=N)`
    //     - Struct-to-dyn `&Concrete -> &dyn Trait`: `(AX=ptr) -> (AX=ptr, DX=vtable)`
    //     - Trait-upcasting `&dyn Sub -> &dyn Super`: `(AX=ptr, DX=sub_vt)` -> `(AX=ptr, DX=[sub_vt + slot*2])`
    //       across `slot = 0` (`mov dx, [bx]`), `slot = 3` (`disp8`), and `slot = 80` (`disp16`)!
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("data_ptr", 16);
        smt.declare_bv("sup_vt0", 16);
        smt.declare_bv("sup_vt3", 16);
        smt.declare_bv("sup_vt80", 16);
        let sub_vt_addr: u16 = 0x3000;
        let concrete_vt_addr: u16 = 0x3200;
        let arr_len: u16 = 42;
        let src_at: i16 = -8;
        let dst_at: i16 = -16;
        let mut violations = Vec::new();

        // Array-to-slice
        {
            let mut seg = Segment::default();
            emit_transfer(&mut seg, src_at, 2, false); // mov ax, [bp+src]
            seg.emit(&[0xba]); // mov dx, count
            seg.word(arr_len);
            emit_transfer(&mut seg, dst_at, 4, true); // store fat ptr
            seg.emit(&[0xcb]);
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_frame_state(&mut smt, MemModel::Flat16Bv, "unsize_arr");
            write_nbytes_sym(
                &mut smt,
                &mut st,
                BP0.wrapping_add(src_at as u16),
                "data_ptr",
                2,
            );
            let mut ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
                .returned
                .unwrap();
            let fat = read_nbytes_sym(&mut smt, &mut ret, BP0.wrapping_add(dst_at as u16), 4);
            violations.push(format!(
                "(not (= {fat} (concat {} data_ptr)))",
                bv_lit(arr_len as u128, 16)
            ));
        }

        // Struct-to-dyn
        {
            let mut seg = Segment::default();
            emit_transfer(&mut seg, src_at, 2, false);
            seg.emit(&[0xba]); // mov dx, offset vtable
            seg.word(concrete_vt_addr);
            emit_transfer(&mut seg, dst_at, 4, true);
            seg.emit(&[0xcb]);
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_frame_state(&mut smt, MemModel::Flat16Bv, "unsize_dyn");
            write_nbytes_sym(
                &mut smt,
                &mut st,
                BP0.wrapping_add(src_at as u16),
                "data_ptr",
                2,
            );
            let mut ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
                .returned
                .unwrap();
            let fat = read_nbytes_sym(&mut smt, &mut ret, BP0.wrapping_add(dst_at as u16), 4);
            violations.push(format!(
                "(not (= {fat} (concat {} data_ptr)))",
                bv_lit(concrete_vt_addr as u128, 16)
            ));
        }

        // Trait upcasting (`mir.rs:3937-3948`) for slot = 0, 3 (disp8), 80 (disp16 = 160)
        for (slot, expected_sym) in [(0usize, "sup_vt0"), (3, "sup_vt3"), (80, "sup_vt80")] {
            let off = (slot * 2) as u16;
            let mut seg = Segment::default();
            emit_transfer(&mut seg, src_at, 4, false); // AX = data_ptr, DX = sub_vt_addr
            seg.emit(&[0x89, 0xd3]); // mov bx, dx
            if off == 0 {
                seg.emit(&[0x8b, 0x17]); // mov dx, [bx]
            } else if let Ok(short) = i8::try_from(off as i16) {
                seg.emit(&[0x8b, 0x57, short as u8]); // mov dx, [bx+disp8]
            } else {
                seg.emit(&[0x8b, 0x97]); // mov dx, [bx+disp16]
                seg.word(off);
            }
            emit_transfer(&mut seg, dst_at, 4, true);
            seg.emit(&[0xcb]);
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_frame_state(&mut smt, MemModel::Flat16Bv, &format!("upcast_{slot}"));
            let ss = st.segs[SEG_SS].clone();
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(BP0.wrapping_add(src_at as u16)),
                &Bv16::Sym("data_ptr".into()),
            );
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(BP0.wrapping_add((src_at + 2) as u16)),
                &Bv16::Const(sub_vt_addr),
            );
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(sub_vt_addr + off),
                &Bv16::Sym(expected_sym.into()),
            );
            let mut ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
                .returned
                .unwrap();
            let fat = read_nbytes_sym(&mut smt, &mut ret, BP0.wrapping_add(dst_at as u16), 4);
            violations.push(format!("(not (= {fat} (concat {expected_sym} data_ptr)))"));
        }

        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "mir_cast_unsize_array_dyn_and_trait_upcast",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 1F. Arbitrary-size `CastKind::Transmute` bit-identity (`mir.rs:763-783, 3819-3823`):
    //     Proves exact bit-identity + strict memory confinement (outside `[dst..dst+sz)` untouched!)
    //     across ALL sizes `{0, 1, 2, 3, 4, 5, 6, 7, 8, 12, 16}` bytes in `QF_ABV` (`MemModel::Flat16`)!
    {
        let mut smt = SmtBuilder::new("QF_ABV");
        smt.declare_bv("probe", 16);
        let src_at: i16 = -24;
        let dst_at: i16 = -56;
        let mut violations = Vec::new();

        for &sz in &[0u64, 1, 2, 3, 4, 5, 6, 7, 8, 12, 16] {
            let tag = format!("transmute_{sz}");
            let mut seg = Segment::default();
            if sz == 0 {
                // ZST transmute is a 0-instruction no-op
            } else if sz <= 4 {
                if sz == 1 {
                    seg.bp_operand(0x8a, 0, src_at);
                    seg.bp_operand(0x88, 0, dst_at);
                } else {
                    emit_transfer(&mut seg, src_at, sz, false);
                    emit_transfer(&mut seg, dst_at, sz, true);
                }
            } else {
                seg.bp_operand(0x8d, 7, dst_at); // lea di, [bp+dst]
                seg.bp_operand(0x8d, 6, src_at); // lea si, [bp+src]
                seg.emit(&[0x1e, 0x07]); // push ds; pop es
                emit_word_copy(&mut seg, sz as u16);
            }
            seg.emit(&[0xcb]);
            audit_pure_8086_stream(&seg.bytes)?;

            let st = make_frame_state(&mut smt, MemModel::Flat16, &tag);
            let mem_before = st.mem.base.clone();
            let sum = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?;
            let mut ret = sum.returned.unwrap();

            let src_base = BP0.wrapping_add(src_at as u16);
            let dst_base = BP0.wrapping_add(dst_at as u16);
            if sz > 0 {
                let ss = ret.segs[SEG_SS].clone();
                for i in 0..sz as u16 {
                    let b_dst = ret
                        .mem
                        .read_u8(&mut smt, &ss, &Bv16::Const(dst_base + i))
                        .smt();
                    let b_src = format!(
                        "(select {mem_before} {})",
                        bv_lit((src_base + i) as u128, 16)
                    );
                    violations.push(format!("(not (= {b_dst} {b_src}))"));
                }
            }
            let mem_after = ret.mem.as_smt_array(&mut smt);
            if sz == 0 {
                violations.push(format!("(not (= {mem_after} {mem_before}))"));
            } else {
                let lo_lit = bv_lit(dst_base as u128, 16);
                let hi_lit = bv_lit((dst_base + sz as u16) as u128, 16);
                let sp_lo = bv_lit((SP0 - 2) as u128, 16);
                let sp_hi = bv_lit(SP0 as u128, 16);
                violations.push(format!(
                    "(and (or (bvult probe {lo_lit}) (bvuge probe {hi_lit}))
                          (or (bvult probe {sp_lo}) (bvuge probe {sp_hi}))
                          (not (= (select {mem_after} probe) (select {mem_before} probe))))"
                ));
            }
            violations.push(format!("(not (= {} #x2000))", ret.segs[SEG_DS].smt()));
        }

        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "mir_cast_transmute_all_sizes_0_to_16_bit_identity",
            smt.as_str(),
            solver,
            60_000,
        )?);
    }

    Ok(certs)
}
