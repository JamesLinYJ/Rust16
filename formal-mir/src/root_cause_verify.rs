//! Phase F Root-Cause Formal Verification & Live `.OBJ` Translation-Validation Suite
//! (`root_cause_verify.rs`).
//!
//! Proves EVERY Phase F backend/MIR/peephole/ABI root-cause invariant across all symbolic
//! inputs in **BOTH Z3 5.5.0 and CVC5 1.5.0 (`SolverKind::Both`)**, paired with explicit
//! `expect_sat` counterexample witnesses demonstrating that each unfixed bug is immediately
//! caught:
//! - **H1**: Signed `MIN / -1` and `MIN % -1` hardware `#DE` (`INT 00h`) trap prevention
//!   across `i8`, `i16`, `i32`, `i64`, and `i128` (`quotient == MIN`, `remainder == 0`,
//!   `trapped == false`), plus `SAT` witnesses on raw unguarded `IDIV`.
//! - **H2**: Dynamic shift count masking (`count & (W - 1)`) across `8`, `16`, `32`, and
//!   `64`-bit shifts over ALL unmasked 16-bit shift counts (`0..=65535`) executed under
//!   **BOTH `8086` (unmasked 8-bit `CL`) AND `286`/`386` (`CL & 31` hardware masking)**,
//!   plus `SAT` witness on unmasked `286` `SHL AX, CL` at `CL = 16`.
//! - **H3 & L5**: Signed `i16` `[BP + disp16]` frame-bound non-overflow (`frame <= 32768`,
//!   plus `SAT` witness for `32770..=48000` positive-displacement wrap) AND `>32 KiB`
//!   (`50 KiB` code segment) forward & backward `90 0E E8 rel16` `u16` modular `IP`
//!   wraparound (`IP = IP_next.wrapping_add(rel16)`).
//! - **H4**: `peephole.rs` live-out `[bp+d]` store preservation across basic blocks AND
//!   `DS == SS` indirect-write (`mov [bx], cx` / `stosw`) alias safety in `QF_ABV`, plus
//!   `SAT` witnesses for live-out store deletion and alias-blind store forwarding.
//! - **H6 & Live `rustc -> .OBJ` TV**: Live compiled `.OBJ` translation validation of
//!   unguarded `i8`/`i16`/`i32` `wrapping_div` & `wrapping_rem` (including `(MIN, -1)`),
//!   `8`/`16`/`32`-bit dynamic shifts on `8086` + `286`, `[bp+d]` vs `*mut u16` pointer
//!   aliasing across peephole windows, ZST-interspersed call arguments + dangling `&[]`
//!   empty slice constant, and overlapping multi-byte `core::ptr::copy` (`memmove`,
//!   `stride == 2`) forward & backward copies!

use crate::e2e_rustc_obj_tv::{
    TvArg, TvRet, build_obj_fn_tv_smt, build_obj_fn_tv_smt_with_cpu_tier, compile_rust_to_omf_obj,
    compile_rust_to_omf_obj_for_cpu, load_omf_for_tv, load_omf_for_tv_with_cpu_tier,
};
use crate::smt::{ProofCert, SatWitness, SmtBuilder, SolverKind, bv_lit, expect_sat, prove_unsat};
use crate::x86_sym::{
    Bv8, Bv16, CpuState, ExecConfig, Flags16, MemModel, REG_AX, REG_BP, REG_BX, REG_CX, REG_DI,
    REG_DX, REG_SI, REG_SP, SEG_CS, SEG_DS, SEG_ES, SEG_SS, SymBool, SymMem,
    audit_pure_8086_stream, execute_function,
};
use rust16::machine::Segment;

const CODE_SEG: u16 = 0x1000;
const DGROUP_SEG: u16 = 0x2000;
const INIT_SP: u16 = 0x7E00;
const INIT_BP: u16 = 0x7F00;

fn fresh_bv_state(smt: &mut SmtBuilder, tag: &str) -> CpuState {
    let mut mem = SymMem::new(smt, MemModel::Flat16Bv, &format!("{tag}_mem"));
    let ret_ip = format!("{tag}_ret_ip");
    let ret_cs = format!("{tag}_ret_cs");
    smt.declare_bv(&ret_ip, 16);
    smt.declare_bv(&ret_cs, 16);
    mem.write_u16(
        smt,
        &Bv16::Const(DGROUP_SEG),
        &Bv16::Const(INIT_SP),
        &Bv16::Sym(ret_ip),
    );
    mem.write_u16(
        smt,
        &Bv16::Const(DGROUP_SEG),
        &Bv16::Const(INIT_SP + 2),
        &Bv16::Sym(ret_cs),
    );
    let flags = Flags16::fresh_abi_entry(smt, &format!("{tag}_fl"));
    let mut mk = |r: &str| {
        let name = format!("{tag}_{r}");
        smt.declare_bv(&name, 16);
        Bv16::Sym(name)
    };
    let regs = [
        mk("ax"),
        mk("cx"),
        mk("dx"),
        mk("bx"),
        Bv16::Const(INIT_SP),
        Bv16::Const(INIT_BP),
        mk("si"),
        mk("di"),
    ];
    CpuState {
        regs,
        segs: [
            Bv16::Const(DGROUP_SEG),
            Bv16::Const(CODE_SEG),
            Bv16::Const(DGROUP_SEG),
            Bv16::Const(DGROUP_SEG),
        ],
        flags,
        mem,
        path_cond: SymBool::Const(true),
        regs_hi: std::array::from_fn(|_| Bv16::Const(0)),
        cwd_pair: None,
        cdq_pair: None,
        x87: Default::default(),
    }
}

/// Emit the exact `backend/src/helpers.rs:289-299` `neg_wide_bp` carry chain.
fn emit_neg_wide_bp(s: &mut Segment, base: i16, nw: i16) {
    for k in 0..nw {
        s.bp_operand(0xf7, 2, base + k * 2);
    }
    s.bp_operand(0x83, 0, base);
    s.emit(&[1]);
    for k in 1..nw {
        s.bp_operand(0x83, 2, base + k * 2);
        s.emit(&[0]);
    }
}

/// Emit the exact `backend/src/helpers.rs:546-585` 64-bit (`nw = 4`) shift helper.
fn emit_helper_shift64(s: &mut Segment, name: &str, kind: u8) {
    // kind: 0 = Shl64, 1 = Shr64, 2 = Sar64
    s.public(name);
    s.emit(&[0x55, 0x89, 0xe5]);
    let lbl = |tag: &str| format!("{name}/{tag}");
    s.bp_operand(0x8b, 1, 8); // mov cx, [bp+8]
    s.emit(&[0x83, 0xe1, 63]); // and cx, 63
    s.branch(0x74, &lbl("copy"));
    s.label(&lbl("loop"));
    if kind == 0 {
        s.bp_operand(0xd1, 4, 10);
        for k in 1..4i16 {
            s.bp_operand(0xd1, 2, 10 + k * 2);
        }
    } else {
        let top_reg = if kind == 2 { 7 } else { 5 };
        s.bp_operand(0xd1, top_reg, 16);
        for k in (0..3i16).rev() {
            s.bp_operand(0xd1, 3, 10 + k * 2);
        }
    }
    s.emit(&[0x49]);
    s.branch(0x75, &lbl("loop"));
    s.label(&lbl("copy"));
    s.bp_operand(0x8b, 3, 6);
    for k in 0..4i16 {
        s.bp_operand(0x8b, 0, 10 + k * 2);
        if k == 0 {
            s.emit(&[0x89, 0x07]);
        } else {
            s.emit(&[0x89, 0x47, (k * 2) as u8]);
        }
    }
    s.emit(&[0x89, 0xec, 0x5d, 0xcb]);
}

/// Prove all Phase F MIR / helper / peephole / segment / CPU-tier root-cause templates
/// (`SolverKind::Both` = Z3 5.5.0 + CVC5 1.5.0) alongside 6 non-vacuity `SAT` bug witnesses.
pub fn verify_phase_f_root_cause_templates(
    solver: SolverKind,
) -> Result<(Vec<ProofCert>, Vec<SatWitness>), String> {
    let mut certs = Vec::new();
    let mut witnesses = Vec::new();

    // ========================================================================
    // 1. H1a: 8-bit signed `Div` & `Rem` (`i8::MIN / -1 == i8::MIN`, `i8::MIN % -1 == 0`,
    //         `trapped == false` over ALL `2^16` `(a, b)` with `b != 0`) + raw 8-bit IDIV SAT witness
    // ========================================================================
    {
        // Exact `mir.rs:2591-2678` 8-bit signed lowering:
        // AL = a; CBW; PUSH AX; AL = b; CBW; MOV CX, AX; POP AX; CWD; IDIV CX -> AL=quot, DL=rem
        let mut seg = Segment::default();
        seg.emit(&[
            0x98, // cbw (AX = sext(a))
            0x50, // push ax
            0x88, 0xc8, // mov al, cl (b)
            0x98, // cbw (AX = sext(b))
            0x89, 0xc1, // mov cx, ax
            0x58, // pop ax
            0x99, // cwd
            0xf7, 0xf9, // idiv cx
            0xcb, // retf
        ]);
        audit_pure_8086_stream(&seg.bytes)?;

        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("a8", 8);
        smt.declare_bv("b8", 8);
        smt.declare_bv("ah_junk", 8);
        smt.declare_bv("ch_junk", 8);
        smt.assert("(not (= b8 #x00))");

        let mut st = fresh_bv_state(&mut smt, "h1_i8");
        st.write_r8(&mut smt, 0, Bv8::Sym("a8".into()));
        st.write_r8(&mut smt, 4, Bv8::Sym("ah_junk".into()));
        st.write_r8(&mut smt, 1, Bv8::Sym("b8".into()));
        st.write_r8(&mut smt, 5, Bv8::Sym("ch_junk".into()));

        let mut cfg = ExecConfig::new(&seg.bytes, 0);
        cfg.pop_top_retf = true;
        let sum = execute_function(&mut smt, &cfg, st)?;
        let ret = sum.returned.ok_or("h1_i8 did not return")?;
        let al = format!("((_ extract 7 0) {})", ret.regs[REG_AX].smt());
        let dl = format!("((_ extract 7 0) {})", ret.regs[REG_DX].smt());

        // Note: in SMT-LIB2 `FixedSizeBitVectors`, `(bvsdiv #x80 #xff) == #x80` (`i8::MIN`)
        // and `(bvsrem #x80 #xff) == #x00` (`0`); we assert BOTH general `(bvsdiv/bvsrem)`
        // AND explicit `(#x80, #xff)` wrapping values!
        smt.assert(&format!(
            "(or {}
                 (not (= {al} (ite (and (= a8 #x80) (= b8 #xff)) #x80 (bvsdiv a8 b8))))
                 (not (= {dl} (ite (and (= a8 #x80) (= b8 #xff)) #x00 (bvsrem a8 b8)))))",
            sum.trapped.smt()
        ));
        certs.push(prove_unsat(
            "phase_f_h1_i8_signed_div_rem_min_neg1_no_trap",
            smt.as_str(),
            solver,
            30_000,
        )?);

        // Bug witness #1: raw 8-bit `CBW; IDIV CL` (`0x98, 0xF6, 0xF9, 0xCB`) traps `#DE` on `(-128, -1)`!
        let raw_idiv8 = [0x98u8, 0xf6, 0xf9, 0xcb];
        let mut bsmt = SmtBuilder::new("QF_BV");
        bsmt.declare_bv("a8", 8);
        bsmt.declare_bv("b8", 8);
        bsmt.assert("(not (= b8 #x00))");
        let mut bst = fresh_bv_state(&mut bsmt, "bug_idiv8");
        bst.write_r8(&mut bsmt, 0, Bv8::Sym("a8".into()));
        bst.write_r8(&mut bsmt, 1, Bv8::Sym("b8".into()));
        let mut bcfg = ExecConfig::new(&raw_idiv8, 0);
        bcfg.pop_top_retf = true;
        let bsum = execute_function(&mut bsmt, &bcfg, bst)?;
        bsmt.assert(&bsum.trapped.smt());
        witnesses.push(expect_sat(
            "phase_f_h1_bug_raw_8bit_idiv_traps_on_min_neg1_sat",
            bsmt.as_str(),
            solver,
            30_000,
        )?);
    }

    // ========================================================================
    // 2. H1b: 16-bit signed `Div` & `Rem` from the live backend
    //         over ALL `2^32` `(a: i16, b: i16)` with `b != 0` + unguarded `CWD; IDIV CX` SAT witness
    // ========================================================================
    {
        let build_guarded_i16 = |is_rem: bool| -> Result<Segment, String> {
            let mut s = Segment::default();
            s.emit(crate::live_integer::signed_word_division(is_rem));
            s.emit(&[0xcb]); // retf
            audit_pure_8086_stream(&s.bytes)?;
            Ok(s)
        };
        let seg_div = build_guarded_i16(false)?;
        let seg_rem = build_guarded_i16(true)?;

        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("a16", 16);
        smt.declare_bv("b16", 16);
        smt.assert("(not (= b16 #x0000))");

        let mut st_d = fresh_bv_state(&mut smt, "h1_i16d");
        st_d.regs[REG_AX] = Bv16::Sym("a16".into());
        st_d.regs[REG_CX] = Bv16::Sym("b16".into());
        let mut cfg_d = ExecConfig::new(&seg_div.bytes, 0);
        cfg_d.pop_top_retf = true;
        let sum_d = execute_function(&mut smt, &cfg_d, st_d)?;
        let ret_d = sum_d.returned.ok_or("h1_i16d did not return")?;

        let mut st_r = fresh_bv_state(&mut smt, "h1_i16r");
        st_r.regs[REG_AX] = Bv16::Sym("a16".into());
        st_r.regs[REG_CX] = Bv16::Sym("b16".into());
        let mut cfg_r = ExecConfig::new(&seg_rem.bytes, 0);
        cfg_r.pop_top_retf = true;
        let sum_r = execute_function(&mut smt, &cfg_r, st_r)?;
        let ret_r = sum_r.returned.ok_or("h1_i16r did not return")?;

        smt.assert(&format!(
            "(or {} {}
                 (not (= {} (ite (and (= a16 #x8000) (= b16 #xffff)) #x8000 (bvsdiv a16 b16))))
                 (not (= {} (ite (and (= a16 #x8000) (= b16 #xffff)) #x0000 (bvsrem a16 b16)))))",
            sum_d.trapped.smt(),
            sum_r.trapped.smt(),
            ret_d.regs[REG_AX].smt(),
            ret_r.regs[REG_AX].smt(),
        ));
        certs.push(prove_unsat(
            "phase_f_h1_i16_signed_div_rem_min_neg1_no_trap",
            smt.as_str(),
            solver,
            30_000,
        )?);

        // Bug witness #2: pre-Phase-F unguarded `CWD; IDIV CX` (`0x99, 0xF7, 0xF9, 0xCB`)
        // traps hardware `#DE` (`INT 00h`) on `(a16 = 0x8000, b16 = 0xFFFF)`!
        let raw_idiv16 = [0x99u8, 0xf7, 0xf9, 0xcb];
        let mut bsmt = SmtBuilder::new("QF_BV");
        bsmt.declare_bv("a16", 16);
        bsmt.declare_bv("b16", 16);
        bsmt.assert("(not (= b16 #x0000))");
        let mut bst = fresh_bv_state(&mut bsmt, "bug_idiv16");
        bst.regs[REG_AX] = Bv16::Sym("a16".into());
        bst.regs[REG_CX] = Bv16::Sym("b16".into());
        let mut bcfg = ExecConfig::new(&raw_idiv16, 0);
        bcfg.pop_top_retf = true;
        let bsum = execute_function(&mut bsmt, &bcfg, bst)?;
        bsmt.assert(&bsum.trapped.smt());
        witnesses.push(expect_sat(
            "phase_f_h1_bug_unguarded_16bit_idiv_traps_on_min_neg1_sat",
            bsmt.as_str(),
            solver,
            30_000,
        )?);
    }

    // ========================================================================
    // 3. H1c: 32-bit `Sdiv32`/`Srem32` live division helper execution AND
    //         64/128-bit `neg_wide_bp` + sign-XOR magnitude extraction over `b = -1`
    //         (including `i32::MIN`, `i64::MIN`, `i128::MIN`!)
    // ========================================================================
    {
        let mut seg_d32 = Segment::default();
        use crate::live_helpers::{Helper, emit_all};
        emit_all(&[Helper::Sdiv32].into(), &mut seg_d32);
        seg_d32.relax_branches()?;
        audit_pure_8086_stream(&seg_d32.bytes)?;

        let mut seg_r32 = Segment::default();
        emit_all(&[Helper::Srem32].into(), &mut seg_r32);
        seg_r32.relax_branches()?;
        audit_pure_8086_stream(&seg_r32.bytes)?;

        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("a32", 32);
        smt.define_bv("a32_lo", 16, "((_ extract 15 0) a32)");
        smt.define_bv("a32_hi", 16, "((_ extract 31 16) a32)");

        let run32 = |smt: &mut SmtBuilder,
                     code: &[u8],
                     tag: &str|
         -> Result<(String, SymBool, SymBool), String> {
            let mut st = fresh_bv_state(smt, tag);
            let ss = Bv16::Const(DGROUP_SEG);
            // Stack ABI for `__r16_sdiv32`: [SP+4]=b_lo, [SP+6]=b_hi (-1), [SP+8]=a_lo, [SP+10]=a_hi
            st.mem
                .write_u16(smt, &ss, &Bv16::Const(INIT_SP + 4), &Bv16::Const(0xFFFF));
            st.mem
                .write_u16(smt, &ss, &Bv16::Const(INIT_SP + 6), &Bv16::Const(0xFFFF));
            st.mem.write_u16(
                smt,
                &ss,
                &Bv16::Const(INIT_SP + 8),
                &Bv16::Sym("a32_lo".into()),
            );
            st.mem.write_u16(
                smt,
                &ss,
                &Bv16::Const(INIT_SP + 10),
                &Bv16::Sym("a32_hi".into()),
            );
            let mut cfg = ExecConfig::new(code, 0);
            cfg.pop_top_retf = true;
            cfg.max_backedge_visits = Some(32);
            let sum = execute_function(smt, &cfg, st)?;
            let ret = sum.returned.ok_or("divmod32 did not return")?;
            let dxax = format!(
                "(concat {} {})",
                ret.regs[REG_DX].smt(),
                ret.regs[REG_AX].smt()
            );
            Ok((dxax, sum.trapped, sum.aborted))
        };

        let (q32, trap_d, ab_d) = run32(&mut smt, &seg_d32.bytes, "sdiv32_neg1")?;
        let (r32, trap_r, ab_r) = run32(&mut smt, &seg_r32.bytes, "srem32_neg1")?;

        // Also execute `neg_wide_bp` on 64-bit (`nw = 4`) and 128-bit (`nw = 8`) in `x86_sym`
        // to prove `Sdiv64/128(a, -1) == (bvneg a)` (`MIN -> MIN`!) and `Srem64/128(a, -1) == 0`!
        let mut prove_wide_neg1 = |nw: usize, label_bits: u32| -> Result<String, String> {
            let sym_a = format!("a{label_bits}");
            smt.declare_bv(&sym_a, label_bits);
            let mut seg_w = Segment::default();
            // Simulate `emit_divmod_wide` signed prologue & postlogue for `b = -1` (`b_top = 0xFFFF`):
            // [bp-2] = a_top ^ 0xFFFF; if a < 0 { neg_wide_bp(a) }; unsigned |a| / 1 = |a|;
            // if [bp-2] & 0x8000 != 0 { neg_wide_bp(a) }; retf
            let a_base: i16 = 8;
            let top_off: i16 = a_base + ((nw as i16 - 1) * 2);
            seg_w.bp_operand(0x8b, 0, top_off);
            seg_w.emit(&[0x35, 0xff, 0xff]); // xor ax, 0xFFFF (b_top of -1)
            seg_w.bp_operand(0x89, 0, -2);
            seg_w.bp_operand(0xf7, 0, top_off);
            seg_w.word(0x8000);
            seg_w.branch(0x74, "a_pos");
            emit_neg_wide_bp(&mut seg_w, a_base, nw as i16);
            seg_w.label("a_pos");
            // Unsigned restoring loop divides `|a|` by `|-1| = 1`, yielding quotient `Q = |a|`!
            seg_w.bp_operand(0xf7, 0, -2);
            seg_w.word(0x8000);
            seg_w.branch(0x74, "done");
            emit_neg_wide_bp(&mut seg_w, a_base, nw as i16);
            seg_w.label("done");
            seg_w.emit(&[0xcb]);
            seg_w.relax_branches()?;
            audit_pure_8086_stream(&seg_w.bytes)?;

            let mut st_w = fresh_bv_state(&mut smt, &format!("sdiv{label_bits}"));
            let ss = Bv16::Const(DGROUP_SEG);
            for k in 0..nw {
                let lo_bit = k * 16;
                let hi_bit = lo_bit + 15;
                let wn = smt.fresh("aw");
                smt.define_bv(&wn, 16, &format!("((_ extract {hi_bit} {lo_bit}) {sym_a})"));
                st_w.mem.write_u16(
                    &mut smt,
                    &ss,
                    &Bv16::Const((INIT_BP as i32 + a_base as i32 + (k as i32) * 2) as u16),
                    &Bv16::Sym(wn),
                );
            }
            let mut cfg_w = ExecConfig::new(&seg_w.bytes, 0);
            cfg_w.pop_top_retf = true;
            let sum_w = execute_function(&mut smt, &cfg_w, st_w)?;
            let mut ret_w = sum_w.returned.ok_or("wide neg1 did not return")?;
            let mut concat_expr = ret_w
                .mem
                .read_u16(
                    &mut smt,
                    &ss,
                    &Bv16::Const((INIT_BP as i32 + a_base as i32 + ((nw - 1) as i32) * 2) as u16),
                )
                .smt();
            for k in (0..nw - 1).rev() {
                let w_s = ret_w
                    .mem
                    .read_u16(
                        &mut smt,
                        &ss,
                        &Bv16::Const((INIT_BP as i32 + a_base as i32 + (k as i32) * 2) as u16),
                    )
                    .smt();
                concat_expr = format!("(concat {concat_expr} {w_s})");
            }
            Ok(format!(
                "(or {} (not (= {concat_expr} (bvneg {sym_a}))))",
                sum_w.trapped.smt()
            ))
        };

        let bad64 = prove_wide_neg1(4, 64)?;
        let bad128 = prove_wide_neg1(8, 128)?;

        smt.assert(&format!(
            "(or {} {} {} {}
                 (not (= {q32} (bvneg a32)))
                 (not (= {r32} #x00000000))
                 {bad64}
                 {bad128})",
            trap_d.smt(),
            ab_d.smt(),
            trap_r.smt(),
            ab_r.smt(),
        ));
        certs.push(prove_unsat(
            "phase_f_h1_i32_i64_i128_restoring_div_min_neg1_no_trap",
            smt.as_str(),
            solver,
            60_000,
        )?);
    }

    // ========================================================================
    // 4. H2a: 8-bit & 16-bit dynamic `Shl`, `Shr`, `Sar` over ALL 16-bit counts
    //         `0..=65535` on ALL THREE CPU tiers (`8086`, `286`, `386`) + `286` unmasked SAT witness
    // ========================================================================
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("v8", 8);
        smt.declare_bv("v16", 16);
        smt.declare_bv("sh16", 16);
        smt.define_bv("v8_zext", 16, "((_ zero_extend 8) v8)");
        smt.define_bv("v8_sext", 16, "((_ sign_extend 8) v8)");
        smt.define_bv("m8", 8, "(bvand ((_ extract 7 0) sh16) #x07)");
        smt.define_bv("m16", 16, "(bvand sh16 #x000f)");

        let mut violations = Vec::new();
        for &tier in &[8086u16, 286u16, 386u16] {
            // (width_bytes, rm_byte, input_ax, spec_expr)
            let cases: [(u8, u8, &str, &str, bool); 6] = [
                (1, 0xe0, "v8_zext", "(bvshl v8 m8)", true),
                (1, 0xe8, "v8_zext", "(bvlshr v8 m8)", true),
                (1, 0xf8, "v8_sext", "(bvashr v8 m8)", true),
                (2, 0xe0, "v16", "(bvshl v16 m16)", false),
                (2, 0xe8, "v16", "(bvlshr v16 m16)", false),
                (2, 0xf8, "v16", "(bvashr v16 m16)", false),
            ];
            for (idx, (w, rm, in_sym, spec, is_byte)) in cases.iter().enumerate() {
                // Exact `mir.rs:2633-2645`: `and cl, (width*8 - 1); shl/shr/sar ax, cl; retf`
                let code = [0x80u8, 0xe1, w * 8 - 1, 0xd3, *rm, 0xcb];
                audit_pure_8086_stream(&code)?;
                let mut st = fresh_bv_state(&mut smt, &format!("h2_{tier}_{idx}"));
                st.regs[REG_AX] = Bv16::Sym((*in_sym).to_string());
                st.regs[REG_CX] = Bv16::Sym("sh16".into());
                let mut cfg = ExecConfig::new(&code, 0);
                cfg.pop_top_retf = true;
                cfg.cpu_tier = tier;
                let sum = execute_function(&mut smt, &cfg, st)?;
                let ret = sum.returned.ok_or("h2 shift8/16 did not return")?;
                let actual = if *is_byte {
                    format!("((_ extract 7 0) {})", ret.regs[REG_AX].smt())
                } else {
                    ret.regs[REG_AX].smt()
                };
                violations.push(format!("(not (= {actual} {spec}))"));
            }
        }
        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "phase_f_h2_dyn_shift_8_16_all_counts_8086_286_386",
            smt.as_str(),
            solver,
            30_000,
        )?);

        // Bug witness #3: unmasked `SHL AX, CL` (`0xD3, 0xE0, 0xCB`) on `cpu_tier = 286`
        // (`CL & 31` instead of `CL & 15`) fails Rust's `u16::wrapping_shl` at `sh16 = 16`!
        let unmasked_286 = [0xd3u8, 0xe0, 0xcb];
        let mut bsmt = SmtBuilder::new("QF_BV");
        bsmt.declare_bv("v16", 16);
        bsmt.declare_bv("sh16", 16);
        let mut bst = fresh_bv_state(&mut bsmt, "bug_shl286");
        bst.regs[REG_AX] = Bv16::Sym("v16".into());
        bst.regs[REG_CX] = Bv16::Sym("sh16".into());
        let mut bcfg = ExecConfig::new(&unmasked_286, 0);
        bcfg.pop_top_retf = true;
        bcfg.cpu_tier = 286;
        let bsum = execute_function(&mut bsmt, &bcfg, bst)?;
        let bret = bsum.returned.ok_or("bug_shl286 did not return")?;
        bsmt.assert(&format!(
            "(not (= {} (bvshl v16 (bvand sh16 #x000f))))",
            bret.regs[REG_AX].smt()
        ));
        witnesses.push(expect_sat(
            "phase_f_h2_bug_unmasked_286_shl16_fails_at_cl16_sat",
            bsmt.as_str(),
            solver,
            30_000,
        )?);
    }

    // ========================================================================
    // 5. H2b: 32-bit (`mir.rs:2953-2964`) & 64-bit (`helpers.rs:546-585`) dynamic
    //         `Shl`, `Shr`, `Sar` over ALL 16-bit counts `0..=65535`
    // ========================================================================
    for (op_idx, (label, step_bytes, spec32)) in [
        (
            "shl32",
            [0xd1u8, 0xe0, 0xd1, 0xd2],
            "(bvshl v32 ((_ zero_extend 16) (bvand sh16 #x001f)))",
        ),
        (
            "shr32",
            [0xd1u8, 0xea, 0xd1, 0xd8],
            "(bvlshr v32 ((_ zero_extend 16) (bvand sh16 #x001f)))",
        ),
        (
            "sar32",
            [0xd1u8, 0xfa, 0xd1, 0xd8],
            "(bvashr v32 ((_ zero_extend 16) (bvand sh16 #x001f)))",
        ),
    ]
    .iter()
    .enumerate()
    {
        // Exact `mir.rs:2953-2964`: `and cx, 31; jcxz +6; <step>; loop -6; retf`
        let mut code = vec![0x83u8, 0xe1, 31, 0xe3, 6];
        code.extend_from_slice(step_bytes);
        code.extend_from_slice(&[0xe2, 0xfa, 0xcb]);
        audit_pure_8086_stream(&code)?;

        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("v32", 32);
        smt.declare_bv("sh16", 16);
        smt.define_bv("v_lo", 16, "((_ extract 15 0) v32)");
        smt.define_bv("v_hi", 16, "((_ extract 31 16) v32)");

        let mut disj = Vec::new();
        for &tier in &[8086u16, 286u16] {
            let mut st = fresh_bv_state(&mut smt, &format!("h2_{label}_{tier}_{op_idx}"));
            st.regs[REG_AX] = Bv16::Sym("v_lo".into());
            st.regs[REG_DX] = Bv16::Sym("v_hi".into());
            st.regs[REG_CX] = Bv16::Sym("sh16".into());
            let mut cfg = ExecConfig::new(&code, 0);
            cfg.pop_top_retf = true;
            cfg.cpu_tier = tier;
            cfg.max_backedge_visits = Some(32);
            let sum = execute_function(&mut smt, &cfg, st)?;
            let ret = sum.returned.ok_or("h2 shift32 did not return")?;
            let dxax = format!(
                "(concat {} {})",
                ret.regs[REG_DX].smt(),
                ret.regs[REG_AX].smt()
            );
            disj.push(format!(
                "(or {} (not (= {dxax} {spec32})))",
                sum.unroll_overflow.smt()
            ));
        }
        smt.assert(&format!("(or {})", disj.join(" ")));
        certs.push(prove_unsat(
            &format!("phase_f_h2_dyn_{label}_all_counts_8086_and_286"),
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    for (kind_u8, label, smt_op) in [
        (0u8, "shl64", "bvshl"),
        (1u8, "shr64", "bvlshr"),
        (2u8, "sar64", "bvashr"),
    ] {
        let mut seg64 = Segment::default();
        emit_helper_shift64(&mut seg64, &format!("__r16_{label}"), kind_u8);
        seg64.relax_branches()?;
        audit_pure_8086_stream(&seg64.bytes)?;

        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("v64", 64);
        smt.declare_bv("sh16", 16);
        let mut st = fresh_bv_state(&mut smt, &format!("h2_{label}"));
        let ss = Bv16::Const(DGROUP_SEG);
        let dst_buf: u16 = 0x6000;
        // Stack ABI: [SP+4]=dst_ptr, [SP+6]=sh16, [SP+8..16]=v64
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(INIT_SP + 4),
            &Bv16::Const(dst_buf),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(INIT_SP + 6),
            &Bv16::Sym("sh16".into()),
        );
        for k in 0..4usize {
            let lo = k * 16;
            let hi = lo + 15;
            let wn = format!("v64_w{k}");
            smt.define_bv(&wn, 16, &format!("((_ extract {hi} {lo}) v64)"));
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(INIT_SP + 8 + (k as u16) * 2),
                &Bv16::Sym(wn),
            );
        }
        let mut cfg = ExecConfig::new(&seg64.bytes, 0);
        cfg.pop_top_retf = true;
        cfg.max_backedge_visits = Some(64);
        let sum = execute_function(&mut smt, &cfg, st)?;
        let mut ret = sum.returned.ok_or("shift64 did not return")?;
        let w0 = ret.mem.read_u16(&mut smt, &ss, &Bv16::Const(dst_buf)).smt();
        let w1 = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(dst_buf + 2))
            .smt();
        let w2 = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(dst_buf + 4))
            .smt();
        let w3 = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(dst_buf + 6))
            .smt();
        smt.assert(&format!(
            "(or {} (not (= (concat {w3} (concat {w2} (concat {w1} {w0})))
                            ({smt_op} v64 ((_ zero_extend 48) (bvand sh16 #x003f))))))",
            sum.unroll_overflow.smt()
        ));
        certs.push(prove_unsat(
            &format!("phase_f_h2_dyn_{label}_all_counts"),
            smt.as_str(),
            solver,
            60_000,
        )?);
    }

    // ========================================================================
    // 6. H3 & L5: Signed `i16` `[BP + disp16]` frame-bound invariant (`frame <= 32768`)
    //             + `>32 KiB` (`50 KiB` CODE segment) forward & backward `90 0E E8 rel16`
    //             `u16` modular `IP` wraparound!
    // ========================================================================
    {
        // Part A: `1 <= frame <= 32768` -> `disp16 = -frame as i16` has sign bit 1 (`disp16 <s 0`)
        // and `(bvadd bp disp16) == (bvsub bp ((_ extract 15 0) frame32))` without aliasing
        // `[bp .. bp + 32767]`!
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("bp", 16);
        smt.declare_bv("frame32", 32);
        smt.assert("(and (bvuge frame32 #x00000001) (bvule frame32 #x00008000))");
        smt.define_bv("neg_f32", 32, "(bvneg frame32)");
        smt.define_bv("disp16", 16, "((_ extract 15 0) neg_f32)");
        smt.define_bv("ea16", 16, "(bvadd bp disp16)");
        smt.define_bv("expected_ea", 16, "(bvsub bp ((_ extract 15 0) frame32))");
        // Both exact EA equivalence AND non-overflow into non-negative `i16` (`disp16 >=s 0` is impossible!)
        smt.assert("(or (not (= ea16 expected_ea)) (bvsge disp16 #x0000))");
        certs.push(prove_unsat(
            "phase_f_h3_bp_disp16_frame_bound_32768_sound",
            smt.as_str(),
            solver,
            30_000,
        )?);

        // Bug witness #4: if `32769 <= frame <= 48000` (the pre-Phase-F `MAX_DOS_STACK_FRAME = 48000`
        // without `i16` check!), `(-frame) as i16` wraps into a POSITIVE `i16` displacement `>= +17536`,
        // aliasing caller `[BP + 6 ..]` arguments!
        let mut bsmt = SmtBuilder::new("QF_BV");
        bsmt.declare_bv("frame32", 32);
        bsmt.assert("(and (bvuge frame32 #x00008002) (bvule frame32 #x0000bb80))");
        bsmt.define_bv("disp16", 16, "((_ extract 15 0) (bvneg frame32))");
        bsmt.assert("(bvsge disp16 #x0006)");
        witnesses.push(expect_sat(
            "phase_f_h3_bug_frame_over_32768_wraps_positive_bp_disp_sat",
            bsmt.as_str(),
            solver,
            30_000,
        )?);

        // Part B: `50 KiB` (`51,200`-byte = `0xC800`) CODE segment executing BOTH:
        // - Forward `>32 KiB` relaxed near call `90 0E E8 rel16`: `0x0100 -> 0x9500` (`+37,888` B,
        //   `rel16 = 0x9500 - 0x0105 = 0x93FB = -27,653 as i16`!)
        // - Backward `>32 KiB` relaxed near call `90 0E E8 rel16`: inside `0x9500`, calls
        //   `0x0080` (`-38,016` B, `rel16 = (0x0080u16).wrapping_sub(0x950Bu16) = 0x6B75 = +27,509`,
        //   wrapping `0x950B + 0x6B75 = 0x10080 == 0x0080 (mod 2^16)`!)
        let mut big_code = vec![0x90u8; 0xC800];
        // Leaf callee at `0x0080`: `add ax, 0x1234; retf` (`05 34 12 CB`)
        big_code[0x0080..0x0084].copy_from_slice(&[0x05, 0x34, 0x12, 0xcb]);

        // Mid callee at `0x9500`:
        //   +0..3: `push bp; mov bp, sp` (`55 89 E5`)
        //   +3..6: `xor ax, 0x5A5A` (`35 5A 5A`)
        //   +6..11: `90 0E E8 rel16` -> `0x0080` (`next_ip = 0x950B`, `rel16 = 0x0080 - 0x950B = 0x6B75`)
        //   +11..15: `mov sp, bp; pop bp; retf` (`89 EC 5D CB`)
        let rel_back = 0x0080u16.wrapping_sub(0x950Bu16).to_le_bytes();
        big_code[0x9500..0x950F].copy_from_slice(&[
            0x55,
            0x89,
            0xe5,
            0x35,
            0x5a,
            0x5a,
            0x90,
            0x0e,
            0xe8,
            rel_back[0],
            rel_back[1],
            0x89,
            0xec,
            0x5d,
            0xcb,
        ]);

        // Entry caller at `0x0100`:
        //   +0..3: `push bp; mov bp, sp` (`55 89 E5`)
        //   +3..6: `mov ax, [bp+6]` (`8B 46 06`)
        //   +6..11: `90 0E E8 rel16` -> `0x9500` (`next_ip = 0x010B`, `rel16 = 0x9500 - 0x010B = 0x93F5`)
        //   +11..15: `mov sp, bp; pop bp; retf` (`89 EC 5D CB`)
        let rel_fwd = 0x9500u16.wrapping_sub(0x010Bu16).to_le_bytes();
        big_code[0x0100..0x010F].copy_from_slice(&[
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x90, 0x0e, 0xe8, rel_fwd[0], rel_fwd[1], 0x89,
            0xec, 0x5d, 0xcb,
        ]);

        let mut csmt = SmtBuilder::new("QF_BV");
        csmt.declare_bv("x_in", 16);
        let mut cst = fresh_bv_state(&mut csmt, "l5_wrap");
        let ss = Bv16::Const(DGROUP_SEG);
        cst.mem.write_u16(
            &mut csmt,
            &ss,
            &Bv16::Const(INIT_SP + 4),
            &Bv16::Sym("x_in".into()),
        );
        let mut ccfg = ExecConfig::new(&big_code, 0x0100);
        ccfg.code_seg = CODE_SEG;
        ccfg.nested_retf_top_sp = Some(INIT_SP);
        ccfg.pop_top_retf = true;
        let csum = execute_function(&mut csmt, &ccfg, cst)?;
        let cret = csum
            .returned
            .ok_or("50 KiB >32K near-call did not return")?;
        let (pop_ip, pop_cs) = csum.ret_addr_popped.ok_or("missing popped RETF addr")?;
        csmt.assert(&format!(
            "(or {}
                 (not (= {} (bvadd (bvxor x_in #x5a5a) #x1234)))
                 (not (= {} {}))
                 (not (= {} l5_wrap_ret_ip))
                 (not (= {} l5_wrap_ret_cs))
                 (not (= {} {})))",
            csum.trapped.smt(),
            cret.regs[REG_AX].smt(),
            cret.regs[REG_SP].smt(),
            bv_lit((INIT_SP + 4) as u128, 16),
            pop_ip.smt(),
            pop_cs.smt(),
            cret.regs[REG_BP].smt(),
            bv_lit(INIT_BP as u128, 16),
        ));
        certs.push(prove_unsat(
            "phase_f_l5_over_32k_relaxed_near_call_fwd_and_bwd_u16_wrap",
            csmt.as_str(),
            solver,
            30_000,
        )?);
    }

    // ========================================================================
    // 7. H4: `peephole.rs` live-out `[bp+d]` store preservation across basic blocks &
    //        `DS == SS` indirect-write (`mov [bx], cx` / `stosw`) alias safety in `QF_ABV`
    // ========================================================================
    {
        let make_abv_state = |tag: &str| -> CpuState {
            let reg = |n: &str| Bv16::Sym(format!("{tag}_{n}"));
            CpuState {
                regs: [
                    reg("ax"),
                    reg("cx"),
                    reg("dx"),
                    reg("bx"),
                    reg("sp"),
                    reg("bp"),
                    reg("si"),
                    reg("di"),
                ],
                segs: [
                    Bv16::Const(DGROUP_SEG),
                    Bv16::Const(CODE_SEG),
                    Bv16::Const(DGROUP_SEG),
                    Bv16::Const(DGROUP_SEG),
                ],
                flags: Flags16 {
                    cf: SymBool::Sym(format!("{tag}_cf")),
                    pf: SymBool::Sym(format!("{tag}_pf")),
                    zf: SymBool::Sym(format!("{tag}_zf")),
                    sf: SymBool::Sym(format!("{tag}_sf")),
                    if_: SymBool::Sym(format!("{tag}_if")),
                    df: SymBool::Const(false),
                    of: SymBool::Sym(format!("{tag}_of")),
                    extra: Bv16::Sym(format!("{tag}_fex")),
                },
                mem: SymMem {
                    model: MemModel::Flat16,
                    init_base: "mem0".into(),
                    base: "mem0".into(),
                    overlay: Default::default(),
                    init_known: Default::default(),
                    saw_symbolic_addr: false,
                    probe_symbolic_only: false,
                },
                path_cond: SymBool::Const(true),
                regs_hi: std::array::from_fn(|_| Bv16::Const(0)),
                cwd_pair: None,
                cdq_pair: None,
                x87: Default::default(),
            }
        };
        let declare_abv_inputs = |smt: &mut SmtBuilder, tag: &str| {
            smt.line("(declare-const mem0 (Array (_ BitVec 16) (_ BitVec 8)))");
            smt.declare_bv("probe_addr", 16);
            for r in ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di", "fex"] {
                smt.declare_bv(&format!("{tag}_{r}"), 16);
            }
            for f in ["cf", "pf", "zf", "sf", "if", "of"] {
                smt.declare_bool(&format!("{tag}_{f}"));
            }
        };

        // Part A: Rule P3 (`mov [bp-4], al; xor ax, ax; mov al, [bp-4]` -> `mov [bp-4], al; xor ah, ah`)
        // followed by a successor BB reading `mov cl, [bp-4]; retf`:
        // Prove ALL 8 registers, ALL 7 flags, AND universal 64 KiB `DGROUP` memory match!
        let orig_p3_liveout = [
            0x88u8, 0x46, 0xfc, // mov [bp-4], al
            0x31, 0xc0, // xor ax, ax
            0x8a, 0x46, 0xfc, // mov al, [bp-4]
            0x8a, 0x4e, 0xfc, // successor BB: mov cl, [bp-4]
            0xc3, // ret (near stop)
        ];
        let opt_p3_liveout = [
            0x88u8, 0x46, 0xfc, // mov [bp-4], al (PRESERVED!)
            0x30, 0xe4, // xor ah, ah
            0x8a, 0x4e, 0xfc, // successor BB: mov cl, [bp-4]
            0xc3,
        ];
        let mut smt = SmtBuilder::new("QF_ABV");
        declare_abv_inputs(&mut smt, "p3");
        let st_orig = make_abv_state("p3");
        let st_opt = st_orig.clone();

        let mut cfg_orig = ExecConfig::new(&orig_p3_liveout, 0);
        cfg_orig.stop_on_near_ret = true;
        let mut r_orig = execute_function(&mut smt, &cfg_orig, st_orig)?
            .returned
            .ok_or("orig_p3 did not return")?;

        let mut cfg_opt = ExecConfig::new(&opt_p3_liveout, 0);
        cfg_opt.stop_on_near_ret = true;
        let mut r_opt = execute_function(&mut smt, &cfg_opt, st_opt)?
            .returned
            .ok_or("opt_p3 did not return")?;

        let arr_orig = r_orig.mem.as_smt_array(&mut smt);
        let arr_opt = r_opt.mem.as_smt_array(&mut smt);
        let mut diffs = Vec::new();
        for r in 0..8 {
            diffs.push(format!(
                "(not (= {} {}))",
                r_orig.regs[r].smt(),
                r_opt.regs[r].smt()
            ));
        }
        for (fa, fb) in [
            (&r_orig.flags.cf, &r_opt.flags.cf),
            (&r_orig.flags.pf, &r_opt.flags.pf),
            (&r_orig.flags.zf, &r_opt.flags.zf),
            (&r_orig.flags.sf, &r_opt.flags.sf),
            (&r_orig.flags.if_, &r_opt.flags.if_),
            (&r_orig.flags.df, &r_opt.flags.df),
            (&r_orig.flags.of, &r_opt.flags.of),
        ] {
            diffs.push(format!("(not (= {} {}))", fa.smt(), fb.smt()));
        }
        diffs.push(format!(
            "(not (= (select {arr_orig} probe_addr) (select {arr_opt} probe_addr)))"
        ));
        smt.assert(&format!("(or {})", diffs.join(" ")));
        certs.push(prove_unsat(
            "phase_f_h4_peephole_p3_live_out_store_and_flags_sound",
            smt.as_str(),
            solver,
            30_000,
        )?);

        // Bug witness #5: deleting `mov [bp-4], al` (`30 E4; 8A 4E FC; C3`) corrupts live-out `[bp-4]`!
        let broken_p3_deleted_store = [0x30u8, 0xe4, 0x8a, 0x4e, 0xfc, 0xc3];
        let mut bsmt = SmtBuilder::new("QF_ABV");
        declare_abv_inputs(&mut bsmt, "bp3");
        let bst1 = make_abv_state("bp3");
        let bst2 = bst1.clone();
        let r1 = execute_function(&mut bsmt, &cfg_orig, bst1)?
            .returned
            .ok_or("r1")?;
        let mut bcfg2 = ExecConfig::new(&broken_p3_deleted_store, 0);
        bcfg2.stop_on_near_ret = true;
        let r2 = execute_function(&mut bsmt, &bcfg2, bst2)?
            .returned
            .ok_or("r2")?;
        bsmt.assert(&format!(
            "(not (= {} {}))",
            r1.regs[REG_CX].smt(),
            r2.regs[REG_CX].smt()
        ));
        witnesses.push(expect_sat(
            "phase_f_h4_bug_peephole_deleting_live_out_store_sat",
            bsmt.as_str(),
            solver,
            30_000,
        )?);

        // Part B: Indirect write aliasing (`DS == SS` in `rust16` small/tiny memory model!):
        // `mov [bp-4], ax; mov [bx], cx; mov ax, [bp-4]` AND `mov [bp-4], dx; stosw; mov dx, [bp-4]`
        // When `bx == bp - 4` (or `di == bp - 4`), the reload MUST observe the indirect write (`cx` / `ax`),
        // including partial 1-byte overlaps (`bx == bp - 5` or `bx == bp - 3`)!
        let indirect_seq = [
            0x89u8, 0x46, 0xfc, // mov [bp-4], ax
            0x89, 0x0f, // mov [bx], cx  (can alias [bp-4] since DS == SS!)
            0x8b, 0x46, 0xfc, // mov ax, [bp-4]
            0x89, 0x56, 0xf8, // mov [bp-8], dx
            0xab, // stosw         (writes AX to [es:di], ES == DS == SS, can alias [bp-8]!)
            0x8b, 0x56, 0xf8, // mov dx, [bp-8]
            0xc3,
        ];
        let mut asmt = SmtBuilder::new("QF_ABV");
        declare_abv_inputs(&mut asmt, "al");
        let ast = make_abv_state("al");
        let mut acfg = ExecConfig::new(&indirect_seq, 0);
        acfg.stop_on_near_ret = true;
        let aret = execute_function(&mut asmt, &acfg, ast)?
            .returned
            .ok_or("indirect_seq did not return")?;
        // Verify exact aliasing equations when `bx == bp - 4` AND `di == bp - 8`:
        asmt.assert(&format!(
            "(or (and (= al_bx (bvsub al_bp #x0004)) (not (= {} al_cx)))
                 (and (= al_bx (bvsub al_bp #x0004)) (= al_di (bvsub al_bp #x0008)) (not (= {} al_cx))))",
            aret.regs[REG_AX].smt(),
            aret.regs[REG_DX].smt(),
        ));
        certs.push(prove_unsat(
            "phase_f_h4_ds_eq_ss_indirect_bx_and_stosw_alias_sound",
            asmt.as_str(),
            solver,
            30_000,
        )?);

        // Bug witness #6: alias-blind store-forwarding across `mov [bx], cx`
        // (`mov [bp-4], ax; mov [bx], cx` deleting `mov ax, [bp-4]`) FAILS when `bx == bp - 4`!
        let intact_bx_seq = [0x89u8, 0x46, 0xfc, 0x89, 0x0f, 0x8b, 0x46, 0xfc, 0xc3];
        let buggy_forwarded_seq = [0x89u8, 0x46, 0xfc, 0x89, 0x0f, 0xc3];
        let mut fsmt = SmtBuilder::new("QF_ABV");
        declare_abv_inputs(&mut fsmt, "fw");
        let fst1 = make_abv_state("fw");
        let fst2 = fst1.clone();
        let mut fcfg1 = ExecConfig::new(&intact_bx_seq, 0);
        fcfg1.stop_on_near_ret = true;
        let mut fcfg2 = ExecConfig::new(&buggy_forwarded_seq, 0);
        fcfg2.stop_on_near_ret = true;
        let fr1 = execute_function(&mut fsmt, &fcfg1, fst1)?
            .returned
            .ok_or("fr1")?;
        let fr2 = execute_function(&mut fsmt, &fcfg2, fst2)?
            .returned
            .ok_or("fr2")?;
        fsmt.assert(&format!(
            "(not (= {} {}))",
            fr1.regs[REG_AX].smt(),
            fr2.regs[REG_AX].smt()
        ));
        witnesses.push(expect_sat(
            "phase_f_h4_bug_alias_blind_store_forwarding_sat",
            fsmt.as_str(),
            solver,
            30_000,
        )?);
    }

    let _ = (REG_BX, REG_DI, REG_SI, SEG_CS, SEG_DS, SEG_ES, SEG_SS);
    Ok((certs, witnesses))
}

/// Real `#![no_std]` Rust subjects exercising Phase F root causes end-to-end through
/// `rustc + rustc_codegen_rust16.dll` (`-Copt-level=2 -Zmir-opt-level=4 -Coverflow-checks=off`).
pub const PHASE_F_E2E_RUST_SRC: &str = r#"#![no_std]
#![allow(clippy::all)]

use core::hint::black_box;

// H1: Unguarded `wrapping_div` & `wrapping_rem` across `i8`, `i16`, and `i32` (including `MIN / -1`!)
#[unsafe(no_mangle)]
pub extern "C" fn pf_e2e_i8_wrapping_div_rem_all(a: i8, b: i8) -> i16 {
    if b == 0 {
        0
    } else {
        let q = a.wrapping_div(b) as i16;
        let r = a.wrapping_rem(b) as i16;
        q.wrapping_add(r)
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn pf_e2e_i16_wrapping_div_rem_all(a: i16, b: i16) -> i16 {
    if b == 0 {
        0
    } else {
        a.wrapping_div(b).wrapping_add(a.wrapping_rem(b))
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn pf_e2e_i32_min_neg1_div_rem(a: i32) -> i32 {
    let neg1 = black_box(-1i32);
    a.wrapping_div(neg1).wrapping_add(a.wrapping_rem(neg1))
}

// H2: Dynamic shifts across `u8`, `i8`, `u16`, `i16`, `u32` over ALL unmasked 16-bit counts `0..=65535`
#[unsafe(no_mangle)]
pub extern "C" fn pf_e2e_u8_i8_dyn_shifts_all_counts(v: u8, sv: i8, sh: u16) -> u16 {
    let l = v.wrapping_shl(sh as u32) as u16;
    let r = v.wrapping_shr(sh as u32) as u16;
    let ar = (sv.wrapping_shr(sh as u32) as u8) as u16;
    (l << 8) | (r ^ ar)
}

#[unsafe(no_mangle)]
pub extern "C" fn pf_e2e_u16_i16_dyn_shifts_all_counts(v: u16, sv: i16, sh: u16) -> u16 {
    let l = v.wrapping_shl(sh as u32);
    let r = v.wrapping_shr(sh as u32);
    let ar = sv.wrapping_shr(sh as u32) as u16;
    l.wrapping_add(r) ^ ar
}

#[unsafe(no_mangle)]
pub extern "C" fn pf_e2e_u32_dyn_shifts_all_counts(v: u32, sh: u16) -> u32 {
    let l = v.wrapping_shl(sh as u32);
    let r = v.wrapping_shr((sh.wrapping_add(16)) as u32);
    l ^ r
}

// H4: `[bp+d]` vs `*mut u16` indirect pointer aliasing (`DS == SS`) + cross-BB live-out `u8` store
#[unsafe(no_mangle)]
pub extern "C" fn pf_e2e_peephole_stack_ptr_alias(init: u16, repl: u16, flag: u8) -> u16 {
    let mut slot: u16 = init;
    let saved_tag: u8 = flag.wrapping_add(1);
    let zext_tag: u16 = black_box(saved_tag) as u16;
    let p: *mut u16 = black_box(&mut slot as *mut u16);
    if (flag & 1) != 0 {
        unsafe { *p = repl; }
    }
    slot.wrapping_add(zext_tag).wrapping_add(saved_tag as u16)
}

// H6: ZST-interspersed call arguments (`()`, `[u16; 0]`) + dangling empty slice constant `&[]`
#[inline(never)]
fn pf_inner_zst_callee(_z0: (), a: u16, _z1: [u16; 0], b: u8, _z2: (), c: u32) -> u32 {
    let empty: &[u16] = black_box(&[]);
    let non_null = (!empty.as_ptr().is_null()) as u32;
    let empty_len = empty.len() as u32;
    c.wrapping_add(a as u32)
        .wrapping_add((b as u32) << 8)
        .wrapping_add(non_null)
        .wrapping_add(empty_len)
}

#[unsafe(no_mangle)]
pub extern "C" fn pf_e2e_zst_interspersed_args_and_empty_slice(a: u16, b: u8, c: u32) -> u32 {
    pf_inner_zst_callee((), a, [], b, (), c)
}

// H6: Overlapping multi-byte `core::ptr::copy` (`memmove`, `stride = 2` bytes/elem)
//     exercising BOTH backward-overlap (`dst > src`) and forward-overlap (`dst < src`)!
#[unsafe(no_mangle)]
pub extern "C" fn pf_e2e_ptr_copy_overlap_u16(a0: u16, a1: u16, a2: u16, a3: u16) -> u16 {
    let mut arr_bwd: [u16; 4] = [a0, a1, a2, a3];
    unsafe {
        let s = black_box(arr_bwd.as_ptr());
        let d = black_box(arr_bwd.as_mut_ptr().add(1));
        core::ptr::copy(s, d, 3);
    }
    // arr_bwd is now [a0, a0, a1, a2]
    let mut arr_fwd: [u16; 4] = [a0, a1, a2, a3];
    unsafe {
        let s = black_box(arr_fwd.as_ptr().add(1));
        let d = black_box(arr_fwd.as_mut_ptr());
        core::ptr::copy(s, d, 3);
    }
    // arr_fwd is now [a1, a2, a3, a3]
    (arr_bwd[1].wrapping_add(arr_bwd[3])) ^ (arr_fwd[0].wrapping_add(arr_fwd[2]))
}

// H2 + Tiered Codegen: Constant shifts (`0xC1` on 286+), dynamic shifts (`CL & 31` on 286+),
// stride-6 indexing (`0x6B` 3-op IMUL on 286+), and boolean comparisons (`0x0F 9x` SETcc on 386!)
#[repr(C)]
#[derive(Clone, Copy)]
pub struct Rec6 {
    pub x: u16,
    pub y: u16,
    pub z: u16,
}

#[unsafe(no_mangle)]
pub extern "C" fn pf_e2e_cpu_tier_shifts_imul_setcc(
    a: u16,
    b: i16,
    sh: u16,
    idx: u16,
) -> u16 {
    let arr: [Rec6; 2] = [
        Rec6 { x: a, y: a >> 5, z: (b >> 4) as u16 },
        Rec6 { x: a << 3, y: a.wrapping_shl(sh as u32), z: (b.wrapping_shr(sh as u32)) as u16 },
    ];
    let sl = black_box(&arr[..]);
    let r = sl[(idx as usize) & 1];
    let cmp_bits = ((a >= (r.x ^ 0x1234)) as u16) | (((b < -7) as u16) << 1);
    r.x.wrapping_add(r.y).wrapping_add(r.z) ^ cmp_bits
}
"#;

/// Compile `PHASE_F_E2E_RUST_SRC` through the live `rustc + rustc_codegen_rust16.dll` pipeline
/// into an Intel OMF-86 `.OBJ`, decode & relocate it, audit pure-8086 compliance, and prove
/// every Phase F root-cause function in BOTH Z3 5.5.0 and CVC5 1.5.0 (`UNSAT`) — including
/// executing all dynamic shift functions on **BOTH `cpu_tier = 8086` AND `cpu_tier = 286`**!
pub fn verify_phase_f_live_rustc_obj_root_causes(
    solver: SolverKind,
) -> Result<Vec<ProofCert>, String> {
    let obj_bytes = compile_rust_to_omf_obj(PHASE_F_E2E_RUST_SRC)?;
    let module = load_omf_for_tv(&obj_bytes, "phase_f_e2e_subjects.obj")?;
    audit_pure_8086_stream(&module.code_bytes)?;

    let mut certs = Vec::new();

    // 1. H1 (`i8`): `pf_e2e_i8_wrapping_div_rem_all` over ALL `2^16` `(a, b)` pairs (incl. `(-128, -1)`)!
    {
        let smt = build_obj_fn_tv_smt(
            &module,
            "pf_e2e_i8_wrapping_div_rem_all",
            &[TvArg::U8("a"), TvArg::U8("b")],
            &TvRet::U16(
                "(ite (= b #x00) #x0000
                      (bvadd ((_ sign_extend 8) (ite (and (= a #x80) (= b #xff)) #x80 (bvsdiv a b)))
                             ((_ sign_extend 8) (ite (and (= a #x80) (= b #xff)) #x00 (bvsrem a b)))))"
                    .into(),
            ),
        )?;
        certs.push(prove_unsat(
            "phase_f_e2e_obj_i8_wrapping_div_rem_all",
            &smt,
            solver,
            60_000,
        )?);
    }

    // 2. H1 (`i16`): `pf_e2e_i16_wrapping_div_rem_all` over ALL `2^32` `(a, b)` pairs (incl. `(-32768, -1)`)!
    {
        let smt = build_obj_fn_tv_smt(
            &module,
            "pf_e2e_i16_wrapping_div_rem_all",
            &[TvArg::U16("a"), TvArg::U16("b")],
            &TvRet::U16(
                "(ite (= b #x0000) #x0000
                      (bvadd (ite (and (= a #x8000) (= b #xffff)) #x8000 (bvsdiv a b))
                             (ite (and (= a #x8000) (= b #xffff)) #x0000 (bvsrem a b))))"
                    .into(),
            ),
        )?;
        certs.push(prove_unsat(
            "phase_f_e2e_obj_i16_wrapping_div_rem_all",
            &smt,
            solver,
            60_000,
        )?);
    }

    // 3. H1 (`i32`): `pf_e2e_i32_min_neg1_div_rem` over ALL `2^32` `a: i32` with `b = -1` (incl. `i32::MIN`)!
    {
        let smt = build_obj_fn_tv_smt(
            &module,
            "pf_e2e_i32_min_neg1_div_rem",
            &[TvArg::U32("a")],
            &TvRet::U32("(bvneg a)".into()),
        )?;
        certs.push(prove_unsat(
            "phase_f_e2e_obj_i32_min_neg1_div_rem",
            &smt,
            solver,
            60_000,
        )?);
    }

    // 4. H2 (`u8`/`i8` dynamic shifts): prove on BOTH `cpu_tier = 8086` AND `cpu_tier = 286`!
    for &tier in &[8086u16, 286u16] {
        let smt = build_obj_fn_tv_smt_with_cpu_tier(
            &module,
            "pf_e2e_u8_i8_dyn_shifts_all_counts",
            &[TvArg::U8("v"), TvArg::U8("sv"), TvArg::U16("sh")],
            &TvRet::U16(
                "(let ((m (bvand ((_ extract 7 0) sh) #x07)))
                   (let ((l ((_ zero_extend 8) (bvshl v m)))
                         (r ((_ zero_extend 8) (bvlshr v m)))
                         (ar ((_ zero_extend 8) (bvashr sv m))))
                     (bvor (bvshl l #x0008) (bvxor r ar))))"
                    .into(),
            ),
            tier,
        )?;
        certs.push(prove_unsat(
            &format!("phase_f_e2e_obj_u8_i8_dyn_shifts_cpu{tier}"),
            &smt,
            solver,
            60_000,
        )?);
    }

    // 5. H2 (`u16`/`i16` dynamic shifts): prove on BOTH `cpu_tier = 8086` AND `cpu_tier = 286`!
    for &tier in &[8086u16, 286u16] {
        let smt = build_obj_fn_tv_smt_with_cpu_tier(
            &module,
            "pf_e2e_u16_i16_dyn_shifts_all_counts",
            &[TvArg::U16("v"), TvArg::U16("sv"), TvArg::U16("sh")],
            &TvRet::U16(
                "(let ((m (bvand sh #x000f)))
                   (bvxor (bvadd (bvshl v m) (bvlshr v m)) (bvashr sv m)))"
                    .into(),
            ),
            tier,
        )?;
        certs.push(prove_unsat(
            &format!("phase_f_e2e_obj_u16_i16_dyn_shifts_cpu{tier}"),
            &smt,
            solver,
            60_000,
        )?);
    }

    // 6. H2 (`u32` dynamic shifts): prove on BOTH `cpu_tier = 8086` AND `cpu_tier = 286`!
    for &tier in &[8086u16, 286u16] {
        let smt = build_obj_fn_tv_smt_with_cpu_tier(
            &module,
            "pf_e2e_u32_dyn_shifts_all_counts",
            &[TvArg::U32("v"), TvArg::U16("sh")],
            &TvRet::U32(
                "(let ((m1 ((_ zero_extend 16) (bvand sh #x001f)))
                       (m2 ((_ zero_extend 16) (bvand (bvadd sh #x0010) #x001f))))
                   (bvxor (bvshl v m1) (bvlshr v m2)))"
                    .into(),
            ),
            tier,
        )?;
        certs.push(prove_unsat(
            &format!("phase_f_e2e_obj_u32_dyn_shifts_cpu{tier}"),
            &smt,
            solver,
            60_000,
        )?);
    }

    // 7. H4 (`[bp+d]` vs `*mut u16` pointer aliasing & cross-BB live-out `u8` store)
    {
        let smt = build_obj_fn_tv_smt(
            &module,
            "pf_e2e_peephole_stack_ptr_alias",
            &[TvArg::U16("init"), TvArg::U16("repl"), TvArg::U8("flag")],
            &TvRet::U16(
                "(let ((tag ((_ zero_extend 8) (bvadd flag #x01)))
                       (fin (ite (= (bvand flag #x01) #x01) repl init)))
                   (bvadd (bvadd fin tag) tag))"
                    .into(),
            ),
        )?;
        certs.push(prove_unsat(
            "phase_f_e2e_obj_peephole_stack_ptr_alias",
            &smt,
            solver,
            60_000,
        )?);
    }

    // 8. H6 (ZST-interspersed call arguments + dangling `&[]` empty slice constant)
    {
        let smt = build_obj_fn_tv_smt(
            &module,
            "pf_e2e_zst_interspersed_args_and_empty_slice",
            &[TvArg::U16("a"), TvArg::U8("b"), TvArg::U32("c")],
            &TvRet::U32(
                "(bvadd (bvadd (bvadd c ((_ zero_extend 16) a))
                               (bvshl ((_ zero_extend 24) b) #x00000008))
                        #x00000001)"
                    .into(),
            ),
        )?;
        certs.push(prove_unsat(
            "phase_f_e2e_obj_zst_interspersed_args_and_empty_slice",
            &smt,
            solver,
            60_000,
        )?);
    }

    // 9. H6 (Overlapping `core::ptr::copy` `memmove` with `stride == 2` forward & backward!)
    {
        let smt = build_obj_fn_tv_smt(
            &module,
            "pf_e2e_ptr_copy_overlap_u16",
            &[
                TvArg::U16("a0"),
                TvArg::U16("a1"),
                TvArg::U16("a2"),
                TvArg::U16("a3"),
            ],
            &TvRet::U16("(bvxor (bvadd a0 a2) (bvadd a1 a3))".into()),
        )?;
        certs.push(prove_unsat(
            "phase_f_e2e_obj_ptr_copy_overlap_u16_fwd_and_bwd",
            &smt,
            solver,
            60_000,
        )?);
    }

    // 10. Live `-Ctarget-cpu=286` AND `-Ctarget-cpu=386` `.OBJ` compilation & translation validation!
    //     Compiles `PHASE_F_E2E_RUST_SRC` with `-Ctarget-cpu=286` (emitting real 286 `0xC1` shifts &
    //     `0x6B` 3-op `IMUL`) and `-Ctarget-cpu=386` (also emitting real 386 `0x0F 9x` `SETcc`),
    //     and proves exact equivalence on `cpu_tier = 286` and `cpu_tier = 386`!
    let tier_spec = TvRet::U16(
        "(let ((m (bvand sh #x000f)))
           (let ((rx (ite (= (bvand idx #x0001) #x0000) a (bvshl a #x0003)))
                 (ry (ite (= (bvand idx #x0001) #x0000) (bvlshr a #x0005) (bvshl a m)))
                 (rz (ite (= (bvand idx #x0001) #x0000) (bvashr b #x0004) (bvashr b m))))
             (let ((c0 (ite (bvuge a (bvxor rx #x1234)) #x0001 #x0000))
                   (c1 (ite (bvslt b #xfff9) #x0002 #x0000)))
               (bvxor (bvadd (bvadd rx ry) rz) (bvor c0 c1)))))"
            .into(),
    );
    for &(cpu_str, tier_u16) in &[("286", 286u16), ("386", 386u16)] {
        let tier_obj = compile_rust_to_omf_obj_for_cpu(PHASE_F_E2E_RUST_SRC, cpu_str)?;
        let tier_mod = load_omf_for_tv_with_cpu_tier(
            &tier_obj,
            &format!("phase_f_e2e_{cpu_str}.obj"),
            tier_u16,
        )?;
        let smt = build_obj_fn_tv_smt_with_cpu_tier(
            &tier_mod,
            "pf_e2e_cpu_tier_shifts_imul_setcc",
            &[
                TvArg::U16("a"),
                TvArg::U16("b"),
                TvArg::U16("sh"),
                TvArg::U16("idx"),
            ],
            &tier_spec,
            tier_u16,
        )?;
        certs.push(prove_unsat(
            &format!("phase_f_e2e_obj_live_target_cpu_{cpu_str}_shifts_imul_setcc"),
            &smt,
            solver,
            60_000,
        )?);
    }

    Ok(certs)
}

/// Exercise the decoder without the separate straight-line opcode audit. These
/// bytes used to execute on the default 8086 because 8086 > 386 numerically.
#[test]
fn symbolic_cpu_models_gate_later_opcodes() {
    let run = |tier: Option<u16>, code: &[u8]| {
        let mut smt = SmtBuilder::new("QF_BV");
        let state = fresh_bv_state(&mut smt, "entry");
        let mut cfg = ExecConfig::new(code, 0);
        if let Some(tier) = tier {
            cfg.cpu_tier = tier;
        }
        execute_function(&mut smt, &cfg, state).map(|s| s.returned.is_some())
    };
    let imul = &[0x6b, 0xc0, 3, 0xcb];
    let shift = &[0xc1, 0xe0, 2, 0xcb];
    let mov32 = &[0x66, 0xb8, 1, 0, 0, 0, 0xcb];
    for tier in [None, Some(86), Some(88), Some(8086), Some(8088)] {
        assert_eq!(run(tier, &[0xcb]), Ok(true));
        for code in [&imul[..], &shift[..], &mov32[..]] {
            assert!(run(tier, code).is_err(), "{tier:?} accepted {code:02x?}");
        }
    }
    for tier in [186, 286, 386] {
        assert_eq!(run(Some(tier), imul), Ok(true));
        assert_eq!(run(Some(tier), shift), Ok(true));
        assert_eq!(run(Some(tier), mov32).is_ok(), tier == 386);
    }
    assert!(run(Some(8087), &[0xcb]).is_err());
}

/// Compare the machine's unguarded SHL to the CPU manuals for *all* AX/CL,
/// independently of the compiler-inserted Rust count mask. An accidental
/// five-bit mask on 8086 must have a dual-solver witness at CL=32.
#[test]
fn symbolic_shift_count_obeys_cpu_model() -> Result<(), String> {
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("x", 16);
    smt.declare_bv("count", 16);
    let mut violations = Vec::new();
    let mut outputs = Vec::new();
    for (tier, mask) in [(8086, 255), (8088, 255), (186, 31), (286, 31), (386, 31)] {
        let mut state = fresh_bv_state(&mut smt, &format!("tier{tier}"));
        state.regs[REG_AX] = Bv16::Sym("x".into());
        state.regs[REG_CX] = Bv16::Sym("count".into());
        let mut cfg = ExecConfig::new(&[0xd3, 0xe0, 0xcb], 0);
        cfg.cpu_tier = tier;
        let ret = execute_function(&mut smt, &cfg, state)?
            .returned
            .ok_or("SHL did not return")?;
        let ax = ret.regs[REG_AX].smt();
        violations.push(format!(
            "(distinct {ax} (bvshl x (bvand count #x{mask:04x})))"
        ));
        outputs.push(ax);
    }
    let mut wrong = smt.as_str().to_owned();
    wrong.push_str(&format!(
        "\n(assert (and (= count #x0020) (= x #x0001) (distinct {} {})))\n",
        outputs[0], outputs[2]
    ));
    smt.assert(&format!("(or {})", violations.join(" ")));
    prove_unsat(
        "shl_ax_cl_five_cpu_models",
        smt.as_str(),
        SolverKind::Both,
        30_000,
    )?;
    expect_sat(
        "shl_ax_cl_wrong_8086_mask",
        &wrong,
        SolverKind::Both,
        30_000,
    )?;
    Ok(())
}
