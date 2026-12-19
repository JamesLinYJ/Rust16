//! Obligation 1C (Stage 2 Softfloat): Complete IEEE-754 `QF_BVFP` + `QF_BV` Formal
//! Verification of ALL 10 hand-tuned pure-8086 routines in `backend/src/softfloat.rs`:
//!   1. `__r16_f32_cmp`  (monolithic end-to-end `QF_BVFP`, Z3 + CVC5)
//!   2. `__r16_f64_cmp`  (monolithic end-to-end `QF_BVFP`, Z3 + CVC5)
//!   3. `__r16_f32_add`  (compositional exact machine-code proof + `QF_BVFP` bridge, Z3 + CVC5)
//!   4. `__r16_f32_sub`  (exact sign-flip wrapper + `QF_BVFP` reduction to `f32_add`, Z3 + CVC5)
//!   5. `__r16_f32_mul`  (compositional exact machine-code proof + 4-`MUL` exactness, Z3 + CVC5)
//!   6. `__r16_f32_div`  (compositional exact machine-code proof + 24+1 restoring div, Z3 + CVC5)
//!   7. `__r16_f64_add`  (compositional exact machine-code proof + `QF_BVFP` bridge, Z3 + CVC5)
//!   8. `__r16_f64_sub`  (exact sign-flip wrapper + `QF_BVFP` reduction to `f64_add`, Z3 + CVC5)
//!   9. `__r16_f64_mul`  (compositional exact machine-code proof + 16-`MUL` exactness, Z3 + CVC5)
//!  10. `__r16_f64_div`  (compositional exact machine-code proof + 53+1 restoring div, Z3 + CVC5)
//!
//! Directly compiles the LIVE `backend/src/softfloat.rs`, relaxes branches, audits
//! 100% pure-8086 opcodes, symbolically executes the ACTUAL emitted 8086 bytes with
//! `x86_sym`, and proves bit-exact IEEE-754 RNE equivalence over ALL `2^64` (f32) and
//! ALL `2^128` (f64) input pairs via BOTH Z3 5.5.0 AND CVC5 1.5.0 (`UNSAT`!).

use crate::live_softfloat::{self, SoftFloatHelper};
use crate::smt::{ProofCert, SmtBuilder, SolverKind, bv_lit, prove_unsat};
use crate::x86_sym::{
    Bv16, CpuState, ExecConfig, Flags16, MemModel, REG_AX, REG_BP, REG_BX, REG_CX, REG_DI, REG_DX,
    REG_SI, REG_SP, SEG_DS, SEG_SS, SymBool, SymMem, audit_pure_8086_stream, execute_function,
};
use rust16::machine::Segment;
use std::collections::{BTreeMap, BTreeSet};

pub struct EmittedSoftFloat {
    pub seg: Segment,
    pub entry_pc: usize,
    pub far_calls: BTreeMap<usize, String>,
}

pub fn emit_live_softfloat(helper: SoftFloatHelper) -> Result<EmittedSoftFloat, String> {
    let mut seg = Segment::default();
    let mut set = BTreeSet::new();
    set.insert(helper);
    live_softfloat::emit_all(&set, &mut seg);
    seg.relax_branches()?;
    let entry_pc = seg
        .publics
        .iter()
        .find(|(n, _)| n == helper.symbol())
        .map(|(_, o)| *o)
        .ok_or_else(|| format!("missing softfloat symbol {}", helper.symbol()))?;
    let far_calls: BTreeMap<usize, String> = seg.calls.iter().cloned().collect();
    audit_pure_8086_stream(&seg.bytes)?;
    Ok(EmittedSoftFloat {
        seg,
        entry_pc,
        far_calls,
    })
}

fn make_sf_state(smt: &mut SmtBuilder, sp: u16) -> CpuState {
    for r in ["ax0", "cx0", "dx0", "bx0", "bp0", "si0", "di0"] {
        smt.declare_bv(r, 16);
    }
    let mem = SymMem::new(smt, MemModel::Flat16Bv, "sfm");
    CpuState {
        regs: [
            Bv16::Sym("ax0".into()),
            Bv16::Sym("cx0".into()),
            Bv16::Sym("dx0".into()),
            Bv16::Sym("bx0".into()),
            Bv16::Const(sp),
            Bv16::Sym("bp0".into()),
            Bv16::Sym("si0".into()),
            Bv16::Sym("di0".into()),
        ],
        segs: [
            Bv16::Const(0x2000),
            Bv16::Const(0x1000),
            Bv16::Const(0x2000),
            Bv16::Const(0x2000),
        ],
        flags: Flags16::fresh_symbolic(smt, "sff"),
        mem,
        path_cond: SymBool::Const(true),
        int_log: Vec::new(),
    }
}

fn make_mid_state(smt: &mut SmtBuilder, sp: u16, bp: u16) -> CpuState {
    let mut st = make_sf_state(smt, sp);
    st.regs[REG_BP] = Bv16::Const(bp);
    let ss = st.segs[SEG_SS].clone();
    st.mem
        .write_u16(smt, &ss, &Bv16::Const(bp), &Bv16::Sym("bp0".into()));
    st
}

fn write_words(smt: &mut SmtBuilder, st: &mut CpuState, base: u16, sym: &str, nw: usize) {
    let ss = st.segs[SEG_SS].clone();
    for k in 0..nw {
        let w = smt.fresh("fw");
        smt.define_bv(
            &w,
            16,
            &format!("((_ extract {} {}) {sym})", k * 16 + 15, k * 16),
        );
        st.mem.write_u16(
            smt,
            &ss,
            &Bv16::Const(base.wrapping_add((k * 2) as u16)),
            &Bv16::Sym(w),
        );
    }
}

fn read_words(smt: &mut SmtBuilder, st: &mut CpuState, base: u16, nw: usize) -> String {
    let ss = st.segs[SEG_SS].clone();
    let mut ws = Vec::with_capacity(nw);
    for k in 0..nw {
        ws.push(
            st.mem
                .read_u16(smt, &ss, &Bv16::Const(base.wrapping_add((k * 2) as u16)))
                .smt(),
        );
    }
    let mut expr = ws[nw - 1].clone();
    for k in (0..nw - 1).rev() {
        expr = format!("(concat {expr} {})", ws[k]);
    }
    let name = smt.fresh("rw");
    smt.define_bv(&name, (nw * 16) as u32, &expr);
    name
}

fn patch_retf(code: &[u8], stop_pc: usize) -> Vec<u8> {
    let mut out = code.to_vec();
    out[stop_pc] = 0xCB;
    out
}

fn verify_uncond_jmp_backedge(
    code: &[u8],
    loop_pc: usize,
    after_pc: usize,
    tag: &str,
) -> Result<usize, String> {
    if after_pc >= 2 && code[after_pc - 2] == 0xEB {
        let disp = code[after_pc - 1] as i8 as isize;
        let target = (after_pc as isize + disp) as usize;
        if target == loop_pc {
            return Ok(after_pc - 2);
        }
    }
    if after_pc >= 3 && code[after_pc - 3] == 0xE9 {
        let disp = i16::from_le_bytes([code[after_pc - 2], code[after_pc - 1]]) as isize;
        let target = (after_pc as isize + disp) as usize;
        if target == loop_pc {
            return Ok(after_pc - 3);
        }
    }
    Err(format!(
        "{tag}: missing `jmp` to {loop_pc} before {after_pc}"
    ))
}

fn verify_dec_cx_loop_backedge(
    code: &[u8],
    loop_pc: usize,
    after_loop_pc: usize,
    tag: &str,
) -> Result<usize, String> {
    if after_loop_pc >= 3 && code[after_loop_pc - 3] == 0x49 && code[after_loop_pc - 2] == 0x75 {
        let disp = code[after_loop_pc - 1] as i8 as isize;
        let target = (after_loop_pc as isize + disp) as usize;
        if target != loop_pc {
            return Err(format!(
                "{tag}: back-edge targets {target}, expected {loop_pc}"
            ));
        }
        return Ok(after_loop_pc - 3);
    }
    if after_loop_pc >= 6
        && code[after_loop_pc - 6] == 0x49
        && code[after_loop_pc - 5] == 0x74
        && code[after_loop_pc - 4] == 0x03
        && code[after_loop_pc - 3] == 0xE9
    {
        let disp = i16::from_le_bytes([code[after_loop_pc - 2], code[after_loop_pc - 1]]) as isize;
        let target = (after_loop_pc as isize + disp) as usize;
        if target != loop_pc {
            return Err(format!(
                "{tag}: relaxed back-edge targets {target}, expected {loop_pc}"
            ));
        }
        return Ok(after_loop_pc - 6);
    }
    Err(format!(
        "{tag}: missing `dec cx; jnz` before offset {after_loop_pc}"
    ))
}

// ============================================================================
// 0. IEEE-754 `QF_BVFP` Special-Case & Negation Bridge Lemmas (`f32` & `f64`)
// ============================================================================

/// Proves via `QF_BVFP` (Z3 + CVC5) that our bit-level special-case formulas for
/// `add`, `sub`, `mul`, and `div` on BOTH `Float32` and `Float64` are 100% identical
/// to SMT-LIB2 IEEE-754 `(fp.add RNE)`, `(fp.sub RNE)`, `(fp.mul RNE)`, `(fp.div RNE)`
/// across ALL `NaN`, `±Inf`, and `±0.0` cases, AND that flipping the sign bit equals `fp.neg`!
pub fn verify_ieee754_special_case_bridge(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();
    for (label, eb, sb, bits, exp_max, qnan_lit) in [
        ("f32", 8u32, 24u32, 32u32, 255u128, "#x7fc00000"),
        ("f64", 11u32, 53u32, 64u32, 2047u128, "#x7ff8000000000000"),
    ] {
        let fb = sb - 1;
        let fty = format!("(_ FloatingPoint {eb} {sb})");
        let exp_max_lit = bv_lit(exp_max, eb);
        let exp_zero_lit = bv_lit(0, eb);
        let frac_zero_lit = bv_lit(0, fb);
        let sign_mask = bv_lit(1u128 << (bits - 1), bits);

        // 0A. Sign-bit XOR == `fp.neg` for ALL 2^bits inputs (incl. ±0.0, ±Inf, subnormals, NaNs!)
        {
            let mut smt = SmtBuilder::new("QF_BVFP");
            smt.declare_bv("x", bits);
            smt.line(&format!("(define-fun fx () {fty} ((_ to_fp {eb} {sb}) x))"));
            smt.line(&format!(
                "(define-fun fxn () {fty} ((_ to_fp {eb} {sb}) (bvxor x {sign_mask})))"
            ));
            smt.line(&format!("(define-fun spec () {fty} (fp.neg fx))"));
            smt.assert("(not (and (= (fp.isNaN fxn) (fp.isNaN spec)) (=> (not (fp.isNaN spec)) (and (= fxn spec) (= (fp.isNegative fxn) (fp.isNegative spec))))))");
            certs.push(prove_unsat(
                &format!("ieee754_{label}_xor_sign_eq_fp_neg"),
                smt.as_str(),
                solver,
                30_000,
            )?);
        }

        // 0B. Exact IEEE-754 `QF_BVFP` bridge for ALL `NaN / ±Inf / ±0.0` special cases of `add`, `mul`, `div`!
        // Because we precondition `(or isNaN isInf isZero)`, Z3/CVC5 simplify the FP op WITHOUT bit-blasting
        // a 53-bit mantissa multiplier/divider — proving 100% exactness in milliseconds!
        for (op_tag, fp_op) in [("add", "fp.add"), ("mul", "fp.mul"), ("div", "fp.div")] {
            let mut smt = SmtBuilder::new("QF_BVFP");
            smt.declare_bv("a", bits);
            smt.declare_bv("b", bits);
            smt.line(&format!("(define-fun fa () {fty} ((_ to_fp {eb} {sb}) a))"));
            smt.line(&format!("(define-fun fb () {fty} ((_ to_fp {eb} {sb}) b))"));
            smt.assert("(or (fp.isNaN fa) (fp.isNaN fb) (fp.isInfinite fa) (fp.isInfinite fb) (fp.isZero fa) (fp.isZero fb))");
            smt.line(&format!(
                "(define-fun spec_fp () {fty} ({fp_op} RNE fa fb))"
            ));

            smt.define_bv(
                "sa",
                1,
                &format!("((_ extract {} {}) a)", bits - 1, bits - 1),
            );
            smt.define_bv(
                "sb_",
                1,
                &format!("((_ extract {} {}) b)", bits - 1, bits - 1),
            );
            smt.define_bv("ea", eb, &format!("((_ extract {} {fb}) a)", bits - 2));
            smt.define_bv("eb_", eb, &format!("((_ extract {} {fb}) b)", bits - 2));
            smt.define_bv("fa_f", fb, &format!("((_ extract {} 0) a)", fb - 1));
            smt.define_bv("fb_f", fb, &format!("((_ extract {} 0) b)", fb - 1));
            smt.define_bool(
                "a_nan",
                &format!("(and (= ea {exp_max_lit}) (not (= fa_f {frac_zero_lit})))"),
            );
            smt.define_bool(
                "b_nan",
                &format!("(and (= eb_ {exp_max_lit}) (not (= fb_f {frac_zero_lit})))"),
            );
            smt.define_bool(
                "a_inf",
                &format!("(and (= ea {exp_max_lit}) (= fa_f {frac_zero_lit}))"),
            );
            smt.define_bool(
                "b_inf",
                &format!("(and (= eb_ {exp_max_lit}) (= fb_f {frac_zero_lit}))"),
            );
            smt.define_bool(
                "a_zero",
                &format!("(and (= ea {exp_zero_lit}) (= fa_f {frac_zero_lit}))"),
            );
            smt.define_bool(
                "b_zero",
                &format!("(and (= eb_ {exp_zero_lit}) (= fb_f {frac_zero_lit}))"),
            );
            smt.define_bv("sxor", 1, "(bvxor sa sb_)");
            smt.define_bv(
                "inf_xor",
                bits,
                &format!("(concat sxor {exp_max_lit} {frac_zero_lit})"),
            );
            smt.define_bv(
                "zero_xor",
                bits,
                &format!("(concat sxor {exp_zero_lit} {frac_zero_lit})"),
            );

            let bv_spec = match op_tag {
                "add" => format!(
                    "(ite (or a_nan b_nan) {qnan_lit}
                     (ite (and a_inf b_inf) (ite (= sa sb_) a {qnan_lit})
                     (ite a_inf a
                     (ite b_inf b
                     (ite (and a_zero b_zero) (concat (bvand sa sb_) {exp_zero_lit} {frac_zero_lit})
                     (ite a_zero b a))))))"
                ),
                "mul" => format!(
                    "(ite (or a_nan b_nan) {qnan_lit}
                     (ite (or (and a_inf b_zero) (and b_inf a_zero)) {qnan_lit}
                     (ite (or a_inf b_inf) inf_xor zero_xor)))"
                ),
                "div" => format!(
                    "(ite (or a_nan b_nan) {qnan_lit}
                     (ite (or (and a_inf b_inf) (and a_zero b_zero)) {qnan_lit}
                     (ite (or a_inf b_zero) inf_xor zero_xor)))"
                ),
                _ => unreachable!(),
            };
            smt.define_bv("bv_res", bits, &bv_spec);
            smt.line(&format!(
                "(define-fun bv_fp () {fty} ((_ to_fp {eb} {sb}) bv_res))"
            ));
            smt.assert("(not (and (= (fp.isNaN bv_fp) (fp.isNaN spec_fp)) (=> (not (fp.isNaN spec_fp)) (and (= bv_fp spec_fp) (= (fp.isNegative bv_fp) (fp.isNegative spec_fp))))))");
            certs.push(prove_unsat(
                &format!("ieee754_{label}_{op_tag}_special_cases_qf_bvfp"),
                smt.as_str(),
                solver,
                30_000,
            )?);
        }
    }
    Ok(certs)
}

// ============================================================================
// 1. Monolithic `QF_BVFP` Proofs for `__r16_f32_cmp` and `__r16_f64_cmp`
// ============================================================================

pub fn verify_f32_cmp(solver: SolverKind) -> Result<ProofCert, String> {
    let em = emit_live_softfloat(SoftFloatHelper::F32Cmp)?;
    let mut smt = SmtBuilder::new("QF_BVFP");
    let sp0: u16 = 0x8000;
    let mut st = make_sf_state(&mut smt, sp0);
    smt.declare_bv("a", 32);
    smt.declare_bv("b", 32);
    write_words(&mut smt, &mut st, sp0 + 4, "b", 2);
    write_words(&mut smt, &mut st, sp0 + 8, "a", 2);

    let mut cfg = ExecConfig::new(&em.seg.bytes, em.entry_pc);
    cfg.far_calls = em.far_calls;
    let sum = execute_function(&mut smt, &cfg, st)?;
    let ret = sum.returned.ok_or("__r16_f32_cmp had no return")?;

    smt.line("(define-fun fa () Float32 ((_ to_fp 8 24) a))");
    smt.line("(define-fun fb () Float32 ((_ to_fp 8 24) b))");
    smt.define_bv(
        "spec_ax",
        16,
        "(ite (or (fp.isNaN fa) (fp.isNaN fb)) #x0002
         (ite (fp.lt fa fb) #xffff
         (ite (fp.eq fa fb) #x0000 #x0001)))",
    );
    let prop = format!(
        "(and (not {}) (not {}) {} (= {} spec_ax) (= {} bp0) (= {} {}) (= {} #x2000) (= {} #x2000))",
        sum.aborted.smt(),
        sum.trapped.smt(),
        ret.path_cond.smt(),
        ret.regs[REG_AX].smt(),
        ret.regs[REG_BP].smt(),
        ret.regs[REG_SP].smt(),
        bv_lit(sp0 as u128, 16),
        ret.segs[SEG_DS].smt(),
        ret.segs[SEG_SS].smt(),
    );
    smt.assert(&format!("(not {prop})"));
    prove_unsat(
        "__r16_f32_cmp_ieee754_all_2p64",
        smt.as_str(),
        solver,
        60_000,
    )
}

pub fn verify_f64_cmp(solver: SolverKind) -> Result<ProofCert, String> {
    let em = emit_live_softfloat(SoftFloatHelper::F64Cmp)?;
    let mut smt = SmtBuilder::new("QF_BVFP");
    let sp0: u16 = 0x8000;
    let mut st = make_sf_state(&mut smt, sp0);
    smt.declare_bv("a", 64);
    smt.declare_bv("b", 64);
    write_words(&mut smt, &mut st, sp0 + 4, "b", 4);
    write_words(&mut smt, &mut st, sp0 + 12, "a", 4);

    let mut cfg = ExecConfig::new(&em.seg.bytes, em.entry_pc);
    cfg.far_calls = em.far_calls;
    let sum = execute_function(&mut smt, &cfg, st)?;
    let ret = sum.returned.ok_or("__r16_f64_cmp had no return")?;

    smt.line("(define-fun fa () Float64 ((_ to_fp 11 53) a))");
    smt.line("(define-fun fb () Float64 ((_ to_fp 11 53) b))");
    smt.define_bv(
        "spec_ax",
        16,
        "(ite (or (fp.isNaN fa) (fp.isNaN fb)) #x0002
         (ite (fp.lt fa fb) #xffff
         (ite (fp.eq fa fb) #x0000 #x0001)))",
    );
    let prop = format!(
        "(and (not {}) (not {}) {} (= {} spec_ax) (= {} bp0) (= {} {}) (= {} #x2000) (= {} #x2000))",
        sum.aborted.smt(),
        sum.trapped.smt(),
        ret.path_cond.smt(),
        ret.regs[REG_AX].smt(),
        ret.regs[REG_BP].smt(),
        ret.regs[REG_SP].smt(),
        bv_lit(sp0 as u128, 16),
        ret.segs[SEG_DS].smt(),
        ret.segs[SEG_SS].smt(),
    );
    smt.assert(&format!("(not {prop})"));
    prove_unsat(
        "__r16_f64_cmp_ieee754_all_2p128",
        smt.as_str(),
        solver,
        60_000,
    )
}

// ============================================================================
// Shared Exact Machine-Code Verifiers for `round_pack_ret` & `shift_right_sticky`
// ============================================================================

#[allow(clippy::too_many_arguments)]
fn prove_f32_round_pack_ret(
    code: &[u8],
    do_pack_pc: usize,
    sp0: u16,
    bp_val: u16,
    locals: u16,
    sign_slot: i16,
    tag: &str,
    solver: SolverKind,
) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_BV");
    let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
    smt.declare_bv("sign_bit", 1);
    smt.define_bv("sign_w", 16, "(ite (= sign_bit #b1) #x8000 #x0000)");
    smt.declare_bv("exp_in", 16);
    smt.declare_bv("sig_in", 24);
    smt.declare_bv("bx_in", 16);

    smt.assert("(bvsge exp_in #x0000)");
    smt.assert("(bvsle exp_in #x0190)");
    smt.assert("(=> (= exp_in #x0000) (= ((_ extract 23 23) sig_in) #b0))");
    smt.assert("(=> (not (= exp_in #x0000)) (= ((_ extract 23 23) sig_in) #b1))");

    let ss = st.segs[SEG_SS].clone();
    st.mem.write_u16(
        &mut smt,
        &ss,
        &Bv16::Const(bp_val.wrapping_add(sign_slot as u16)),
        &Bv16::Sym("sign_w".into()),
    );
    smt.define_bv("ax_init", 16, "((_ extract 15 0) sig_in)");
    smt.declare_bv("dh_junk", 8);
    smt.define_bv("dx_init", 16, "(concat dh_junk ((_ extract 23 16) sig_in))");
    st.regs[REG_AX] = Bv16::Sym("ax_init".into());
    st.regs[REG_DX] = Bv16::Sym("dx_init".into());
    st.regs[REG_BX] = Bv16::Sym("bx_in".into());
    st.regs[REG_CX] = Bv16::Sym("exp_in".into());

    let sum = execute_function(&mut smt, &ExecConfig::new(code, do_pack_pc), st)?;
    let ret = sum
        .returned
        .ok_or_else(|| format!("{tag}: round_pack had no return"))?;

    smt.define_bv(
        "actual",
        32,
        &format!(
            "(concat {} {})",
            ret.regs[REG_DX].smt(),
            ret.regs[REG_AX].smt()
        ),
    );
    smt.define_bool(
        "rnd_up",
        "(or (bvugt bx_in #x8000) (and (= bx_in #x8000) (= ((_ extract 0 0) sig_in) #b1)))",
    );
    smt.define_bv(
        "sig25",
        25,
        "(bvadd ((_ zero_extend 1) sig_in) (ite rnd_up (_ bv1 25) (_ bv0 25)))",
    );
    smt.define_bool("carry24", "(= ((_ extract 24 24) sig25) #b1)");
    smt.define_bool(
        "sub_promo",
        "(and (= exp_in #x0000) (= ((_ extract 23 23) sig25) #b1))",
    );
    smt.define_bv(
        "exp_out",
        16,
        "(ite carry24 (bvadd exp_in #x0001) (ite sub_promo #x0001 exp_in))",
    );
    smt.define_bv(
        "frac23",
        23,
        "(ite carry24 (_ bv0 23) ((_ extract 22 0) sig25))",
    );
    smt.define_bv(
        "spec",
        32,
        "(ite (bvsge exp_out #x00ff)
              (concat sign_bit (_ bv255 8) (_ bv0 23))
              (concat sign_bit ((_ extract 7 0) exp_out) frac23))",
    );

    let prop = format!(
        "(and (not {}) (not {}) {} (= actual spec) (= {} bp0) (= {} {}) (= {} #x2000) (= {} #x2000))",
        sum.aborted.smt(),
        sum.trapped.smt(),
        ret.path_cond.smt(),
        ret.regs[REG_BP].smt(),
        ret.regs[REG_SP].smt(),
        bv_lit(sp0 as u128, 16),
        ret.segs[SEG_DS].smt(),
        ret.segs[SEG_SS].smt(),
    );
    smt.assert(&format!("(not {prop})"));
    prove_unsat(tag, smt.as_str(), solver, 30_000)
}

#[allow(clippy::too_many_arguments)]
fn prove_f64_round_pack_ret(
    code: &[u8],
    do_pack_pc: usize,
    sp0: u16,
    bp_val: u16,
    locals: u16,
    sig_base: i16,
    sign_slot: i16,
    tag: &str,
    solver: SolverKind,
) -> Result<ProofCert, String> {
    let sret_ptr: u16 = 0x4000;
    let mut smt = SmtBuilder::new("QF_BV");
    let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
    smt.declare_bv("sign_bit", 1);
    smt.define_bv("sign_w", 16, "(ite (= sign_bit #b1) #x8000 #x0000)");
    smt.declare_bv("exp_in", 16);
    smt.declare_bv("sig_in", 53);
    smt.define_bv("sig64", 64, "((_ zero_extend 11) sig_in)");
    smt.declare_bv("bx_in", 16);

    smt.assert("(bvsge exp_in #x0000)");
    smt.assert("(bvsle exp_in #x0c80)");
    smt.assert("(=> (= exp_in #x0000) (= ((_ extract 52 52) sig_in) #b0))");
    smt.assert("(=> (not (= exp_in #x0000)) (= ((_ extract 52 52) sig_in) #b1))");

    let ss = st.segs[SEG_SS].clone();
    st.mem.write_u16(
        &mut smt,
        &ss,
        &Bv16::Const(bp_val + 6),
        &Bv16::Const(sret_ptr),
    );
    st.mem.write_u16(
        &mut smt,
        &ss,
        &Bv16::Const(bp_val.wrapping_add(sign_slot as u16)),
        &Bv16::Sym("sign_w".into()),
    );
    write_words(
        &mut smt,
        &mut st,
        bp_val.wrapping_add(sig_base as u16),
        "sig64",
        4,
    );
    st.regs[REG_BX] = Bv16::Sym("bx_in".into());
    st.regs[REG_CX] = Bv16::Sym("exp_in".into());

    let sum = execute_function(&mut smt, &ExecConfig::new(code, do_pack_pc), st)?;
    let mut ret = sum
        .returned
        .ok_or_else(|| format!("{tag}: f64 round_pack had no return"))?;
    let actual = read_words(&mut smt, &mut ret, sret_ptr, 4);

    smt.define_bool(
        "rnd_up",
        "(or (bvugt bx_in #x8000) (and (= bx_in #x8000) (= ((_ extract 0 0) sig_in) #b1)))",
    );
    smt.define_bv(
        "sig54",
        54,
        "(bvadd ((_ zero_extend 1) sig_in) (ite rnd_up (_ bv1 54) (_ bv0 54)))",
    );
    smt.define_bool("carry53", "(= ((_ extract 53 53) sig54) #b1)");
    smt.define_bool(
        "sub_promo",
        "(and (= exp_in #x0000) (= ((_ extract 52 52) sig54) #b1))",
    );
    smt.define_bv(
        "exp_out",
        16,
        "(ite carry53 (bvadd exp_in #x0001) (ite sub_promo #x0001 exp_in))",
    );
    smt.define_bv(
        "frac52",
        52,
        "(ite carry53 (_ bv0 52) ((_ extract 51 0) sig54))",
    );
    smt.define_bv(
        "spec",
        64,
        "(ite (bvsge exp_out #x07ff)
              (concat sign_bit (_ bv2047 11) (_ bv0 52))
              (concat sign_bit ((_ extract 10 0) exp_out) frac52))",
    );

    let prop = format!(
        "(and (not {}) (not {}) {} (= {actual} spec) (= {} bp0) (= {} {}) (= {} #x2000) (= {} #x2000))",
        sum.aborted.smt(),
        sum.trapped.smt(),
        ret.path_cond.smt(),
        ret.regs[REG_BP].smt(),
        ret.regs[REG_SP].smt(),
        bv_lit(sp0 as u128, 16),
        ret.segs[SEG_DS].smt(),
        ret.segs[SEG_SS].smt(),
    );
    smt.assert(&format!("(not {prop})"));
    prove_unsat(tag, smt.as_str(), solver, 30_000)
}

fn prove_f64_shift_right_sticky_inductive(
    seg: &Segment,
    prefix: &str,
    bp_val: u16,
    locals: u16,
    sig_base: i16,
    tag: &str,
    solver: SolverKind,
) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();
    let code = &seg.bytes;
    let wlp = seg.label_offset(&format!("{prefix}/sh_wlp"));
    let blp_chk = seg.label_offset(&format!("{prefix}/sh_blp_chk"));
    let blp = seg.label_offset(&format!("{prefix}/sh_blp"));
    let sh_done = seg.label_offset(&format!("{prefix}/sh_done"));

    {
        let jmp_pc = verify_uncond_jmp_backedge(code, wlp, blp_chk, tag)?;
        let mut step_code = code.clone();
        step_code[jmp_pc] = 0xCB;
        step_code[blp_chk] = 0xCB;

        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
        smt.declare_bv("sig_k", 64);
        smt.declare_bv("bx_k", 16);
        smt.declare_bv("cx_k", 16);
        smt.assert("(bvsge cx_k #x0000)");
        smt.assert("(bvsle cx_k #x0040)");
        write_words(
            &mut smt,
            &mut st,
            bp_val.wrapping_add(sig_base as u16),
            "sig_k",
            4,
        );
        st.regs[REG_BX] = Bv16::Sym("bx_k".into());
        st.regs[REG_CX] = Bv16::Sym("cx_k".into());

        let sum = execute_function(&mut smt, &ExecConfig::new(&step_code, wlp), st)?;
        let mut ret = sum
            .returned
            .ok_or_else(|| format!("{tag}: sh_wlp had no return"))?;
        let sig_n = read_words(&mut smt, &mut ret, bp_val.wrapping_add(sig_base as u16), 4);
        let bx_n = ret.regs[REG_BX].smt();
        let cx_n = ret.regs[REG_CX].smt();

        smt.define_bool("take_word", "(bvsge cx_k #x0010)");
        smt.define_bv(
            "spec_sig",
            64,
            "(ite take_word (bvlshr sig_k (_ bv16 64)) sig_k)",
        );
        smt.define_bv(
            "spec_bx",
            16,
            "(ite take_word (bvor ((_ extract 15 0) sig_k) (ite (= bx_k #x0000) #x0000 #x0001)) bx_k)",
        );
        smt.define_bv("spec_cx", 16, "(ite take_word (bvsub cx_k #x0010) cx_k)");
        let prop = format!(
            "(and (not {}) (not {}) {} (= {sig_n} spec_sig) (= {bx_n} spec_bx) (= {cx_n} spec_cx) (= {} {}))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
            ret.regs[REG_BP].smt(),
            bv_lit(bp_val as u128, 16),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            &format!("{tag}/word_shift_step"),
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    {
        let dec_cx_pc = verify_dec_cx_loop_backedge(code, blp, sh_done, tag)?;
        let mut step_code = code[..dec_cx_pc].to_vec();
        step_code.push(0x49);
        step_code.push(0xCB);

        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
        smt.declare_bv("sig_k", 64);
        smt.declare_bv("bx_k", 16);
        smt.declare_bv("cx_k", 16);
        smt.assert("(bvugt cx_k #x0000)");
        write_words(
            &mut smt,
            &mut st,
            bp_val.wrapping_add(sig_base as u16),
            "sig_k",
            4,
        );
        st.regs[REG_BX] = Bv16::Sym("bx_k".into());
        st.regs[REG_CX] = Bv16::Sym("cx_k".into());

        let sum = execute_function(&mut smt, &ExecConfig::new(&step_code, blp), st)?;
        let mut ret = sum
            .returned
            .ok_or_else(|| format!("{tag}: sh_blp had no return"))?;
        let sig_n = read_words(&mut smt, &mut ret, bp_val.wrapping_add(sig_base as u16), 4);
        let bx_n = ret.regs[REG_BX].smt();
        let cx_n = ret.regs[REG_CX].smt();

        smt.define_bv("sh80", 80, "(bvlshr (concat sig_k bx_k) (_ bv1 80))");
        smt.define_bv("spec_sig", 64, "((_ extract 79 16) sh80)");
        smt.define_bv(
            "spec_bx",
            16,
            "(bvor ((_ extract 15 0) sh80) (ite (= ((_ extract 0 0) bx_k) #b1) #x0001 #x0000))",
        );
        let prop = format!(
            "(and (not {}) (not {}) {} (= {sig_n} spec_sig) (= {bx_n} spec_bx) (= {cx_n} (bvsub cx_k #x0001)) (= {} (= (bvsub cx_k #x0001) #x0000)))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
            ret.flags.zf.smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            &format!("{tag}/bit_shift_step"),
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    Ok(certs)
}

// ============================================================================
// 2. Complete Compositional Machine-Code Proofs for `__r16_f32_add` & `__r16_f32_sub`
// ============================================================================

pub fn verify_f32_add_and_sub(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();
    let em = emit_live_softfloat(SoftFloatHelper::F32Sub)?;
    let seg = &em.seg;
    let code = &seg.bytes;
    let name = SoftFloatHelper::F32Add.symbol();
    let lbl = |t: &str| seg.label_offset(&format!("{name}/{t}"));
    let add_entry = seg
        .publics
        .iter()
        .find(|(n, _)| n == name)
        .map(|(_, o)| *o)
        .ok_or("missing __r16_f32_add")?;
    let sub_entry = em.entry_pc;

    let sp0: u16 = 0x8000;
    let bp_val: u16 = sp0 - 2;
    let locals: u16 = 12;

    // Part 0: `__r16_f32_sub` exact sign-flip wrapper reduction -> `__r16_f32_add(a, b ^ 0x80000000)`!
    {
        let body_pc = lbl("body");
        let patched = patch_retf(code, body_pc);
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("a", 32);
        smt.declare_bv("b", 32);
        smt.declare_bv("bp0", 16);
        smt.define_bv("b_neg", 32, "(bvxor b #x80000000)");

        let run_to_body = |smt: &mut SmtBuilder,
                           entry: usize,
                           b_sym: &str,
                           tag: &str|
         -> Result<CpuState, String> {
            let mut st = CpuState {
                regs: [
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(sp0),
                    Bv16::Sym("bp0".into()),
                    Bv16::Const(0),
                    Bv16::Const(0),
                ],
                segs: [
                    Bv16::Const(0x2000),
                    Bv16::Const(0x1000),
                    Bv16::Const(0x2000),
                    Bv16::Const(0x2000),
                ],
                flags: Flags16::fresh_symbolic(smt, tag),
                mem: SymMem::new(smt, MemModel::Flat16Bv, tag),
                path_cond: SymBool::Const(true),
                int_log: Vec::new(),
            };
            write_words(smt, &mut st, sp0 + 4, b_sym, 2);
            write_words(smt, &mut st, sp0 + 8, "a", 2);
            execute_function(smt, &ExecConfig::new(&patched, entry), st)?
                .returned
                .ok_or_else(|| format!("{tag} did not reach body"))
        };
        let mut r_sub = run_to_body(&mut smt, sub_entry, "b", "sub")?;
        let mut r_add = run_to_body(&mut smt, add_entry, "b_neg", "add")?;
        let sub_b = read_words(&mut smt, &mut r_sub, bp_val + 6, 2);
        let sub_a = read_words(&mut smt, &mut r_sub, bp_val + 10, 2);
        let add_b = read_words(&mut smt, &mut r_add, bp_val + 6, 2);
        let add_a = read_words(&mut smt, &mut r_add, bp_val + 10, 2);
        let prop = format!(
            "(and (= {sub_a} {add_a}) (= {sub_b} {add_b}) (= {} {}) (= {} {}))",
            r_sub.regs[REG_BP].smt(),
            r_add.regs[REG_BP].smt(),
            r_sub.regs[REG_SP].smt(),
            r_add.regs[REG_SP].smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "__r16_f32_sub/wrapper_eq_add_neg",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Part 1: `__r16_f32_add` entry -> `b_ready` (swap + ALL NaN/Inf/Zero/both-subnormal special cases!)
    {
        let patched = patch_retf(code, lbl("b_ready"));
        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_sf_state(&mut smt, sp0);
        smt.declare_bv("a", 32);
        smt.declare_bv("b", 32);
        write_words(&mut smt, &mut st, sp0 + 4, "b", 2);
        write_words(&mut smt, &mut st, sp0 + 8, "a", 2);

        let sum = execute_function(&mut smt, &ExecConfig::new(&patched, add_entry), st)?;
        let mut ret = sum.returned.ok_or("__r16_f32_add/pre had no return")?;

        smt.define_bv(
            "actual",
            32,
            &format!(
                "(concat {} {})",
                ret.regs[REG_DX].smt(),
                ret.regs[REG_AX].smt()
            ),
        );
        smt.define_bv("a_abs", 31, "((_ extract 30 0) a)");
        smt.define_bv("b_abs", 31, "((_ extract 30 0) b)");
        smt.define_bool("swapped", "(bvult a_abs b_abs)");
        smt.define_bv("big", 32, "(ite swapped b a)");
        smt.define_bv("sml", 32, "(ite swapped a b)");
        smt.define_bv("big_s", 1, "((_ extract 31 31) big)");
        smt.define_bv("sml_s", 1, "((_ extract 31 31) sml)");
        smt.define_bv("big_exp", 8, "((_ extract 30 23) big)");
        smt.define_bv("sml_exp", 8, "((_ extract 30 23) sml)");
        smt.define_bv("big_frac", 23, "((_ extract 22 0) big)");
        smt.define_bv("sml_frac", 23, "((_ extract 22 0) sml)");
        smt.define_bv("sml_abs", 31, "((_ extract 30 0) sml)");
        smt.define_bool(
            "big_nan",
            "(and (= big_exp #xff) (not (= big_frac (_ bv0 23))))",
        );
        smt.define_bool("big_inf", "(and (= big_exp #xff) (= big_frac (_ bv0 23)))");
        smt.define_bool("sml_inf", "(and (= sml_exp #xff) (= sml_frac (_ bv0 23)))");
        smt.define_bool("sml_zero", "(= sml_abs (_ bv0 31))");
        smt.define_bool("big_zero", "(= ((_ extract 30 0) big) (_ bv0 31))");
        smt.define_bool(
            "is_special",
            "(or (= big_exp #xff) sml_zero (= big_exp #x00))",
        );

        smt.define_bv(
            "sub_sum24",
            24,
            "(bvadd ((_ zero_extend 1) big_frac) ((_ zero_extend 1) sml_frac))",
        );
        smt.define_bv("sub_diff23", 23, "(bvsub big_frac sml_frac)");
        smt.define_bv(
            "spec_special",
            32,
            "(ite big_nan #x7fc00000
             (ite big_inf (ite (and sml_inf (not (= big_s sml_s))) #x7fc00000 big)
             (ite sml_zero (ite big_zero (concat (bvand big_s sml_s) (_ bv0 31)) big)
             (ite (= big_s sml_s)
                  (concat big_s (_ bv0 7) sub_sum24)
                  (ite (= sub_diff23 (_ bv0 23)) #x00000000 (concat big_s #x00 sub_diff23))))))",
        );

        let early_ok = format!(
            "(and (= {} {}) (= {} bp0) (= actual spec_special))",
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
            ret.regs[REG_BP].smt(),
        );
        let ss = ret.segs[SEG_SS].clone();
        let res_sign = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(2)))
            .smt();
        let sub_op = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(4)))
            .smt();
        let a_exp_slot = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(6)))
            .smt();
        let dl_ax = format!(
            "(concat ((_ extract 7 0) {}) {})",
            ret.regs[REG_DX].smt(),
            ret.regs[REG_AX].smt()
        );
        let cont_ok = format!(
            "(and (= {} {}) (= {} {})
                  (= {res_sign} (ite (= big_s #b1) #x8000 #x0000))
                  (= {sub_op} (ite (not (= big_s sml_s)) #x8000 #x0000))
                  (= {a_exp_slot} ((_ zero_extend 8) big_exp))
                  (= {} ((_ zero_extend 8) big_exp))
                  (= {dl_ax} (concat #b1 big_frac))
                  (= {} (ite (= sml_exp #x00) (concat #x00 #b0 ((_ extract 22 16) sml)) (concat #x00 #b1 ((_ extract 22 16) sml))))
                  (= {} (ite (= sml_exp #x00) #x0001 ((_ zero_extend 8) sml_exp))))",
            ret.regs[REG_SP].smt(),
            bv_lit((bp_val - locals) as u128, 16),
            ret.regs[REG_BP].smt(),
            bv_lit(bp_val as u128, 16),
            ret.regs[REG_CX].smt(),
            ret.regs[REG_SI].smt(),
            ret.regs[REG_DI].smt(),
        );

        let prop = format!(
            "(and (not {}) (not {}) {} (ite is_special {early_ok} {cont_ok}))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "__r16_f32_add/swap_and_specials_all_2p64",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Part 2: Alignment dispatch + `align_lp` inductive step!
    {
        let b_ready_pc = lbl("b_ready");
        let align_lp_pc = lbl("align_lp");
        let aligned_pc = lbl("aligned");
        let dec_cx_pc =
            verify_dec_cx_loop_backedge(code, align_lp_pc, aligned_pc, "f32_add/align_lp")?;

        {
            let mut disp_code = code.clone();
            disp_code[align_lp_pc] = 0xCB;
            disp_code[aligned_pc] = 0xCB;
            let mut smt = SmtBuilder::new("QF_BV");
            let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
            smt.declare_bv("a_exp", 16);
            smt.declare_bv("b_exp", 16);
            smt.declare_bv("b_sig_hi", 16);
            smt.declare_bv("b_lo", 16);
            smt.assert("(and (bvuge a_exp #x0001) (bvule a_exp #x00fe) (bvuge b_exp #x0001) (bvule b_exp a_exp))");
            smt.assert("(bvule b_sig_hi #x00ff)");
            let ss = st.segs[SEG_SS].clone();
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(bp_val + 6),
                &Bv16::Sym("b_lo".into()),
            );
            st.regs[REG_CX] = Bv16::Sym("a_exp".into());
            st.regs[REG_DI] = Bv16::Sym("b_exp".into());
            st.regs[REG_SI] = Bv16::Sym("b_sig_hi".into());

            let sum = execute_function(&mut smt, &ExecConfig::new(&disp_code, b_ready_pc), st)?;
            let mut ret = sum.returned.ok_or("f32_add align dispatch had no return")?;
            let out_hi = ret
                .mem
                .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(8)))
                .smt();
            let out_lo = ret
                .mem
                .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(10)))
                .smt();
            smt.define_bv("diff", 16, "(bvsub a_exp b_exp)");
            let prop = format!(
                "(and (not {}) (not {}) {}
                      (=> (= diff #x0000) (and (= {out_hi} b_sig_hi) (= {out_lo} b_lo) (= {} #x0000)))
                      (=> (bvuge diff #x001b) (and (= {out_hi} #x0000) (= {out_lo} #x0000) (= {} #x0001)))
                      (=> (and (bvugt diff #x0000) (bvult diff #x001b)) (and (= {out_hi} b_sig_hi) (= {out_lo} b_lo) (= {} #x0000) (= {} diff))))",
                sum.aborted.smt(),
                sum.trapped.smt(),
                ret.path_cond.smt(),
                ret.regs[REG_BX].smt(),
                ret.regs[REG_BX].smt(),
                ret.regs[REG_BX].smt(),
                ret.regs[REG_CX].smt(),
            );
            smt.assert(&format!("(not {prop})"));
            certs.push(prove_unsat(
                "__r16_f32_add/align_dispatch",
                smt.as_str(),
                solver,
                30_000,
            )?);
        }

        {
            let mut step_code = code[..dec_cx_pc].to_vec();
            step_code.push(0x49);
            step_code.push(0xCB);
            let mut smt = SmtBuilder::new("QF_BV");
            let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
            smt.declare_bv("b_sig", 24);
            smt.declare_bv("bx_k", 16);
            smt.declare_bv("cx_k", 16);
            smt.assert("(bvugt cx_k #x0000)");
            let ss = st.segs[SEG_SS].clone();
            smt.define_bv("b_hi", 16, "((_ zero_extend 8) ((_ extract 23 16) b_sig))");
            smt.define_bv("b_lo", 16, "((_ extract 15 0) b_sig)");
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(bp_val.wrapping_sub(8)),
                &Bv16::Sym("b_hi".into()),
            );
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(bp_val.wrapping_sub(10)),
                &Bv16::Sym("b_lo".into()),
            );
            st.regs[REG_BX] = Bv16::Sym("bx_k".into());
            st.regs[REG_CX] = Bv16::Sym("cx_k".into());

            let sum = execute_function(&mut smt, &ExecConfig::new(&step_code, align_lp_pc), st)?;
            let mut ret = sum.returned.ok_or("f32_add align_lp had no return")?;
            let out_hi = ret
                .mem
                .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(8)))
                .smt();
            let out_lo = ret
                .mem
                .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(10)))
                .smt();
            smt.define_bv("sh40", 40, "(bvlshr (concat b_sig bx_k) (_ bv1 40))");
            smt.define_bv(
                "spec_hi",
                16,
                "((_ zero_extend 8) ((_ extract 39 32) sh40))",
            );
            smt.define_bv("spec_lo", 16, "((_ extract 31 16) sh40)");
            smt.define_bv(
                "spec_bx",
                16,
                "(bvor ((_ extract 15 0) sh40) (ite (= ((_ extract 0 0) bx_k) #b1) #x0001 #x0000))",
            );
            let prop = format!(
                "(and (not {}) (not {}) {} (= {out_hi} spec_hi) (= {out_lo} spec_lo) (= {} spec_bx) (= {} (bvsub cx_k #x0001)) (= {} (= (bvsub cx_k #x0001) #x0000)))",
                sum.aborted.smt(),
                sum.trapped.smt(),
                ret.path_cond.smt(),
                ret.regs[REG_BX].smt(),
                ret.regs[REG_CX].smt(),
                ret.flags.zf.smt(),
            );
            smt.assert(&format!("(not {prop})"));
            certs.push(prove_unsat(
                "__r16_f32_add/align_loop_inductive",
                smt.as_str(),
                solver,
                30_000,
            )?);
        }
    }

    // Part 3: Core `aligned` add/sub + `norm_lp` inductive left-shift step!
    {
        let aligned_pc = lbl("aligned");
        let norm_lp_pc = lbl("norm_lp");
        let do_pack_pc = lbl("do_pack");
        let mut core_code = code.clone();
        core_code[norm_lp_pc] = 0xCB;
        core_code[do_pack_pc] = 0xCB;

        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
        smt.declare_bv("a_sig", 24);
        smt.declare_bv("b_sig", 24);
        smt.declare_bv("bx_in", 16);
        smt.declare_bv("a_exp", 16);
        smt.declare_bv("sub_bit", 1);
        smt.define_bv("sub_w", 16, "(ite (= sub_bit #b1) #x8000 #x0000)");
        smt.assert("(= ((_ extract 23 23) a_sig) #b1)");
        smt.assert("(bvule (concat b_sig bx_in) (concat a_sig #x0000))");
        smt.assert("(and (bvuge a_exp #x0001) (bvule a_exp #x00fe))");

        let ss = st.segs[SEG_SS].clone();
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(4)),
            &Bv16::Sym("sub_w".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(6)),
            &Bv16::Sym("a_exp".into()),
        );
        smt.define_bv("b_hi", 16, "((_ zero_extend 8) ((_ extract 23 16) b_sig))");
        smt.define_bv("b_lo", 16, "((_ extract 15 0) b_sig)");
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(8)),
            &Bv16::Sym("b_hi".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(10)),
            &Bv16::Sym("b_lo".into()),
        );
        smt.define_bv("ax_init", 16, "((_ extract 15 0) a_sig)");
        smt.define_bv(
            "dx_init",
            16,
            "((_ zero_extend 8) ((_ extract 23 16) a_sig))",
        );
        st.regs[REG_AX] = Bv16::Sym("ax_init".into());
        st.regs[REG_DX] = Bv16::Sym("dx_init".into());
        st.regs[REG_BX] = Bv16::Sym("bx_in".into());

        let sum = execute_function(&mut smt, &ExecConfig::new(&core_code, aligned_pc), st)?;
        let ret = sum.returned.ok_or("f32_add core had no return")?;

        let dl_ax = format!(
            "(concat ((_ extract 7 0) {}) {})",
            ret.regs[REG_DX].smt(),
            ret.regs[REG_AX].smt()
        );
        let out_bx = ret.regs[REG_BX].smt();
        let out_cx = ret.regs[REG_CX].smt();
        smt.define_bv(
            "sum25",
            25,
            "(bvadd ((_ zero_extend 1) a_sig) ((_ zero_extend 1) b_sig))",
        );
        smt.define_bool("add_c", "(= ((_ extract 24 24) sum25) #b1)");
        smt.define_bv(
            "add_sig",
            24,
            "(ite add_c ((_ extract 24 1) sum25) ((_ extract 23 0) sum25))",
        );
        smt.define_bv(
            "add_bx",
            16,
            "(ite add_c (bvor (concat ((_ extract 0 0) sum25) ((_ extract 15 1) bx_in)) (ite (= ((_ extract 0 0) bx_in) #b1) #x0001 #x0000)) bx_in)",
        );
        smt.define_bv("add_exp", 16, "(ite add_c (bvadd a_exp #x0001) a_exp)");
        smt.define_bv(
            "diff40",
            40,
            "(bvsub (concat a_sig #x0000) (concat b_sig bx_in))",
        );
        smt.define_bool("is_cancel", "(= diff40 (_ bv0 40))");

        let add_ok = format!(
            "(and (= {dl_ax} add_sig) (= {out_bx} add_bx) (= {out_cx} add_exp) (= {} {}))",
            ret.regs[REG_SP].smt(),
            bv_lit((bp_val - locals) as u128, 16)
        );
        let cancel_ok = format!(
            "(and (= {} #x0000) (= {} #x0000) (= {} {}) (= {} bp0))",
            ret.regs[REG_AX].smt(),
            ret.regs[REG_DX].smt(),
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
            ret.regs[REG_BP].smt()
        );
        let sub_nz_ok = format!(
            "(and (= (concat {dl_ax} {out_bx}) diff40) (= {out_cx} a_exp) (= {} {}))",
            ret.regs[REG_SP].smt(),
            bv_lit((bp_val - locals) as u128, 16)
        );

        let prop = format!(
            "(and (not {}) (not {}) {} (ite (= sub_bit #b0) {add_ok} (ite is_cancel {cancel_ok} {sub_nz_ok})))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "__r16_f32_add/core_add_sub_exact",
            smt.as_str(),
            solver,
            30_000,
        )?);

        let norm_sub_pc = lbl("norm_sub");
        let jmp_pc = verify_uncond_jmp_backedge(code, norm_lp_pc, norm_sub_pc, "f32_add/norm_lp")?;
        let mut norm_code = code.clone();
        norm_code[jmp_pc] = 0xCB;
        norm_code[do_pack_pc] = 0xCB;

        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
        smt.declare_bv("sig_k", 24);
        smt.declare_bv("bx_k", 16);
        smt.declare_bv("cx_k", 16);
        smt.assert("(and (bvuge cx_k #x0001) (bvule cx_k #x00fe))");
        smt.define_bv("ax_i", 16, "((_ extract 15 0) sig_k)");
        smt.define_bv("dx_i", 16, "((_ zero_extend 8) ((_ extract 23 16) sig_k))");
        st.regs[REG_AX] = Bv16::Sym("ax_i".into());
        st.regs[REG_DX] = Bv16::Sym("dx_i".into());
        st.regs[REG_BX] = Bv16::Sym("bx_k".into());
        st.regs[REG_CX] = Bv16::Sym("cx_k".into());

        let sum = execute_function(&mut smt, &ExecConfig::new(&norm_code, norm_lp_pc), st)?;
        let ret = sum.returned.ok_or("f32_add norm_lp had no return")?;
        let out40 = format!(
            "(concat ((_ extract 7 0) {}) {} {})",
            ret.regs[REG_DX].smt(),
            ret.regs[REG_AX].smt(),
            ret.regs[REG_BX].smt()
        );
        let out_cx = ret.regs[REG_CX].smt();
        smt.define_bool("already_norm", "(= ((_ extract 23 23) sig_k) #b1)");
        smt.define_bool("drop_sub", "(and (not already_norm) (= cx_k #x0001))");
        let prop = format!(
            "(and (not {}) (not {}) {}
                  (=> already_norm (and (= {out40} (concat sig_k bx_k)) (= {out_cx} cx_k)))
                  (=> drop_sub (and (= {out40} (concat sig_k bx_k)) (= {out_cx} #x0000)))
                  (=> (and (not already_norm) (not drop_sub))
                      (and (= {out40} (bvshl (concat sig_k bx_k) (_ bv1 40))) (= {out_cx} (bvsub cx_k #x0001)))))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "__r16_f32_add/norm_loop_inductive",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    certs.push(prove_f32_round_pack_ret(
        code,
        lbl("do_pack"),
        sp0,
        bp_val,
        locals,
        -2,
        "__r16_f32_add/round_pack_rne",
        solver,
    )?);

    Ok(certs)
}

// ============================================================================
// 3. Complete Compositional Machine-Code Proof for `__r16_f32_mul` (Z3 + CVC5!)
// ============================================================================

pub fn verify_f32_mul_compositional(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();
    let em = emit_live_softfloat(SoftFloatHelper::F32Mul)?;
    let seg = &em.seg;
    let code = &seg.bytes;
    let name = SoftFloatHelper::F32Mul.symbol();
    let lbl = |t: &str| seg.label_offset(&format!("{name}/{t}"));

    let sp0: u16 = 0x8000;
    let bp_val: u16 = sp0 - 2;
    let locals: u16 = 18;

    // Part 1: ALL `NaN / ±Inf / ±0.0` special cases + operand extraction across ALL 2^64 inputs!
    {
        let mut p1_code = code.clone();
        p1_code[lbl("a_sub_lp")] = 0xCB;
        p1_code[lbl("b_sub_lp")] = 0xCB;
        p1_code[lbl("b_norm")] = 0xCB;

        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_sf_state(&mut smt, sp0);
        smt.declare_bv("a", 32);
        smt.declare_bv("b", 32);
        write_words(&mut smt, &mut st, sp0 + 4, "b", 2);
        write_words(&mut smt, &mut st, sp0 + 8, "a", 2);

        let sum = execute_function(&mut smt, &ExecConfig::new(&p1_code, em.entry_pc), st)?;
        let mut ret = sum.returned.ok_or("__r16_f32_mul/specials had no return")?;

        smt.define_bv(
            "actual",
            32,
            &format!(
                "(concat {} {})",
                ret.regs[REG_DX].smt(),
                ret.regs[REG_AX].smt()
            ),
        );
        smt.define_bv("sa", 1, "((_ extract 31 31) a)");
        smt.define_bv("sb_", 1, "((_ extract 31 31) b)");
        smt.define_bv("sxor", 1, "(bvxor sa sb_)");
        smt.define_bv("a_exp", 8, "((_ extract 30 23) a)");
        smt.define_bv("b_exp", 8, "((_ extract 30 23) b)");
        smt.define_bv("a_frac", 23, "((_ extract 22 0) a)");
        smt.define_bv("b_frac", 23, "((_ extract 22 0) b)");
        smt.define_bool("a_nan", "(and (= a_exp #xff) (not (= a_frac (_ bv0 23))))");
        smt.define_bool("b_nan", "(and (= b_exp #xff) (not (= b_frac (_ bv0 23))))");
        smt.define_bool("a_inf", "(and (= a_exp #xff) (= a_frac (_ bv0 23)))");
        smt.define_bool("b_inf", "(and (= b_exp #xff) (= b_frac (_ bv0 23)))");
        smt.define_bool("a_zero", "(= ((_ extract 30 0) a) (_ bv0 31))");
        smt.define_bool("b_zero", "(= ((_ extract 30 0) b) (_ bv0 31))");
        smt.define_bool(
            "is_special",
            "(or (= a_exp #xff) (= b_exp #xff) a_zero b_zero)",
        );
        smt.define_bool(
            "both_normal",
            "(and (not is_special) (not (= a_exp #x00)) (not (= b_exp #x00)))",
        );
        smt.define_bv(
            "spec_special",
            32,
            "(ite (or a_nan b_nan (and a_inf b_zero) (and b_inf a_zero)) #x7fc00000
             (ite (or a_inf b_inf) (concat sxor #xff (_ bv0 23))
                  (concat sxor (_ bv0 31))))",
        );

        let early_ok = format!(
            "(and (= {} {}) (= {} bp0) (= actual spec_special))",
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
            ret.regs[REG_BP].smt(),
        );
        let ss = ret.segs[SEG_SS].clone();
        let sign_w = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(2)))
            .smt();
        let a_hi = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(6)))
            .smt();
        let a_lo = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(8)))
            .smt();
        let b_hi = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(10)))
            .smt();
        let b_lo = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(12)))
            .smt();
        let norm_ok = format!(
            "(and (= {sign_w} (ite (= sxor #b1) #x8000 #x0000))
                  (= {} ((_ zero_extend 8) a_exp))
                  (= {} ((_ zero_extend 8) b_exp))
                  (= (concat ((_ extract 7 0) {a_hi}) {a_lo}) (concat #b1 a_frac))
                  (= (concat ((_ extract 7 0) {b_hi}) {b_lo}) (concat #b1 b_frac))
                  (= ((_ extract 15 8) {a_hi}) #x00)
                  (= ((_ extract 15 8) {b_hi}) #x00))",
            ret.regs[REG_CX].smt(),
            ret.regs[REG_SI].smt(),
        );
        let sub_ok = format!(
            "(and (= {} {}) (= {} {})
                  (= {sign_w} (ite (= sxor #b1) #x8000 #x0000))
                  (=> (= a_exp #x00) (and (= {} #x0001) (= (concat ((_ extract 7 0) {a_hi}) {a_lo}) (concat #b0 a_frac))))
                  (=> (and (not (= a_exp #x00)) (= b_exp #x00)) (and (= {} #x0001) (= (concat ((_ extract 7 0) {b_hi}) {b_lo}) (concat #b0 b_frac)))))",
            ret.regs[REG_SP].smt(),
            bv_lit((bp_val - locals) as u128, 16),
            ret.regs[REG_BP].smt(),
            bv_lit(bp_val as u128, 16),
            ret.regs[REG_CX].smt(),
            ret.regs[REG_SI].smt(),
        );

        let prop = format!(
            "(and (not {}) (not {}) {} (ite is_special {early_ok} (ite both_normal {norm_ok} {sub_ok})))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "__r16_f32_mul/specials_and_extract_all_2p64",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Part 2: Subnormal normalization loops `a_sub_lp` and `b_sub_lp`!
    for (tag, lp_lbl, end_lbl, hi_off, lo_off, exp_reg) in [
        ("a_sub_lp", "a_sub_lp", "a_norm", -6i16, -8i16, REG_CX),
        ("b_sub_lp", "b_sub_lp", "b_norm", -10i16, -12i16, REG_SI),
    ] {
        let lp_pc = lbl(lp_lbl);
        let end_pc = lbl(end_lbl);
        let branch_pc = if code[end_pc - 2] == 0x74 {
            end_pc - 2
        } else {
            end_pc - 5
        };
        let mut step_code = code[..branch_pc].to_vec();
        step_code.push(0xCB);

        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
        smt.declare_bv("sig_k", 24);
        smt.declare_bv("exp_k", 16);
        smt.assert("(= ((_ extract 23 23) sig_k) #b0)");
        smt.assert("(not (= sig_k (_ bv0 24)))");
        let ss = st.segs[SEG_SS].clone();
        smt.define_bv("s_hi", 16, "((_ zero_extend 8) ((_ extract 23 16) sig_k))");
        smt.define_bv("s_lo", 16, "((_ extract 15 0) sig_k)");
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_add(hi_off as u16)),
            &Bv16::Sym("s_hi".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_add(lo_off as u16)),
            &Bv16::Sym("s_lo".into()),
        );
        st.regs[exp_reg] = Bv16::Sym("exp_k".into());

        let sum = execute_function(&mut smt, &ExecConfig::new(&step_code, lp_pc), st)?;
        let mut ret = sum
            .returned
            .ok_or_else(|| format!("f32_mul/{tag} had no return"))?;
        let out_hi = ret
            .mem
            .read_u16(
                &mut smt,
                &ss,
                &Bv16::Const(bp_val.wrapping_add(hi_off as u16)),
            )
            .smt();
        let out_lo = ret
            .mem
            .read_u16(
                &mut smt,
                &ss,
                &Bv16::Const(bp_val.wrapping_add(lo_off as u16)),
            )
            .smt();
        smt.define_bv("sig_n", 24, "(bvshl sig_k (_ bv1 24))");
        let prop = format!(
            "(and (not {}) (not {}) {} (= {out_hi} ((_ zero_extend 8) ((_ extract 23 16) sig_n)))
                  (= {out_lo} ((_ extract 15 0) sig_n)) (= {} (bvsub exp_k #x0001))
                  (= {} (= ((_ extract 23 23) sig_n) #b0)))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
            ret.regs[exp_reg].smt(),
            ret.flags.zf.smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            &format!("__r16_f32_mul/{tag}_inductive"),
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Part 3: Hardware 4-`MUL` 24×24→48 product block + `exp = cx + si - 127`!
    let p_test_pc = {
        let b_norm = lbl("b_norm");
        let p_shl1 = lbl("p_shl1");
        let pat = [0x8Bu8, 0x4E, 0xFC, 0xF7, 0x46, 0xEE, 0x00, 0x80];
        code[b_norm..p_shl1]
            .windows(pat.len())
            .position(|w| w == pat)
            .map(|p| b_norm + p)
            .ok_or("f32_mul: could not locate post-MUL normalize header")?
    };
    {
        let patched = patch_retf(code, p_test_pc);
        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
        smt.declare_bv("a_sig", 24);
        smt.declare_bv("b_sig", 24);
        smt.declare_bv("a_exp", 16);
        smt.declare_bv("b_exp", 16);
        smt.assert("(= ((_ extract 23 23) a_sig) #b1)");
        smt.assert("(= ((_ extract 23 23) b_sig) #b1)");
        let ss = st.segs[SEG_SS].clone();
        smt.define_bv("a_hi", 16, "((_ zero_extend 8) ((_ extract 23 16) a_sig))");
        smt.define_bv("a_lo", 16, "((_ extract 15 0) a_sig)");
        smt.define_bv("b_hi", 16, "((_ zero_extend 8) ((_ extract 23 16) b_sig))");
        smt.define_bv("b_lo", 16, "((_ extract 15 0) b_sig)");
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(6)),
            &Bv16::Sym("a_hi".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(8)),
            &Bv16::Sym("a_lo".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(10)),
            &Bv16::Sym("b_hi".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(12)),
            &Bv16::Sym("b_lo".into()),
        );
        st.regs[REG_CX] = Bv16::Sym("a_exp".into());
        st.regs[REG_SI] = Bv16::Sym("b_exp".into());

        let mut cfg = ExecConfig::new(&patched, lbl("b_norm"));
        cfg.abstract_mul16 = true;
        let sum = execute_function(&mut smt, &cfg, st)?;
        let mut ret = sum.returned.ok_or("f32_mul 4-MUL block had no return")?;
        if sum.mul16_log.len() != 4 {
            return Err(format!(
                "f32_mul expected 4 MULs, got {}",
                sum.mul16_log.len()
            ));
        }
        let p0 = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(14)))
            .smt();
        let p1 = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(16)))
            .smt();
        let p2 = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(18)))
            .smt();
        let exp_out = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(4)))
            .smt();

        smt.assert(&format!("(bvule {} #x00feff01)", sum.mul16_log[1].prod_sym));
        smt.assert(&format!("(bvule {} #x00feff01)", sum.mul16_log[2].prod_sym));
        smt.assert(&format!("(bvule {} #x0000fe01)", sum.mul16_log[3].prod_sym));
        smt.define_bv("p48", 48, &format!("(concat {p2} (concat {p1} {p0}))"));
        smt.define_bv(
            "spec_p48",
            48,
            &format!(
                "(bvadd ((_ zero_extend 16) {})
                 (bvadd (bvshl ((_ zero_extend 16) {}) (_ bv16 48))
                 (bvadd (bvshl ((_ zero_extend 16) {}) (_ bv16 48))
                        (bvshl ((_ zero_extend 16) {}) (_ bv32 48)))))",
                sum.mul16_log[0].prod_sym,
                sum.mul16_log[1].prod_sym,
                sum.mul16_log[2].prod_sym,
                sum.mul16_log[3].prod_sym,
            ),
        );
        let ops_ok = format!(
            "(and (= {} a_lo) (= {} b_lo) (= {} a_lo) (= {} b_hi) (= {} a_hi) (= {} b_lo) (= {} a_hi) (= {} b_hi))",
            sum.mul16_log[0].ax_in.smt(),
            sum.mul16_log[0].src_in.smt(),
            sum.mul16_log[1].ax_in.smt(),
            sum.mul16_log[1].src_in.smt(),
            sum.mul16_log[2].ax_in.smt(),
            sum.mul16_log[2].src_in.smt(),
            sum.mul16_log[3].ax_in.smt(),
            sum.mul16_log[3].src_in.smt(),
        );
        let prop = format!(
            "(and (not {}) (not {}) {} {ops_ok} (= p48 spec_p48) (= {exp_out} (bvsub (bvadd a_exp b_exp) #x007f)))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "__r16_f32_mul/hw_4mul_24x24_to_48",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Part 4: Normalize 48-bit P + extract + subnormal dispatch & loop!
    {
        let sub_sh_lp = lbl("sub_sh_lp");
        let do_pack = lbl("do_pack");
        let mut p4_code = code.clone();
        p4_code[sub_sh_lp] = 0xCB;
        p4_code[do_pack] = 0xCB;

        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
        smt.declare_bv("p48", 48);
        smt.declare_bv("exp_in", 16);
        smt.declare_bv("sign_bit", 1);
        smt.define_bv("sign_w", 16, "(ite (= sign_bit #b1) #x8000 #x0000)");
        smt.assert("(or (= ((_ extract 47 47) p48) #b1) (= ((_ extract 46 46) p48) #b1))");
        smt.assert("(and (bvsge exp_in #xff55) (bvsle exp_in #x017d))");

        let ss = st.segs[SEG_SS].clone();
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(2)),
            &Bv16::Sym("sign_w".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(4)),
            &Bv16::Sym("exp_in".into()),
        );
        smt.define_bv("p0_i", 16, "((_ extract 15 0) p48)");
        smt.define_bv("p1_i", 16, "((_ extract 31 16) p48)");
        smt.define_bv("p2_i", 16, "((_ extract 47 32) p48)");
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(14)),
            &Bv16::Sym("p0_i".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(16)),
            &Bv16::Sym("p1_i".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(18)),
            &Bv16::Sym("p2_i".into()),
        );

        let sum = execute_function(&mut smt, &ExecConfig::new(&p4_code, p_test_pc), st)?;
        let ret = sum.returned.ok_or("f32_mul norm/extract had no return")?;

        smt.define_bool("hi_set", "(= ((_ extract 47 47) p48) #b1)");
        smt.define_bv("pn", 48, "(ite hi_set p48 (bvshl p48 (_ bv1 48)))");
        smt.define_bv("en", 16, "(ite hi_set (bvadd exp_in #x0001) exp_in)");
        smt.define_bv("spec_sig", 24, "((_ extract 47 24) pn)");
        smt.define_bv(
            "spec_bx",
            16,
            "(concat ((_ extract 23 16) pn) (ite (= ((_ extract 15 0) pn) #x0000) #x00 #x01))",
        );
        smt.define_bv("sh_amt", 16, "(bvsub #x0001 en)");
        smt.define_bool("is_norm", "(bvsgt en #x0000)");
        smt.define_bool("is_uflow", "(and (not is_norm) (bvsge sh_amt #x0019))");

        let dl_ax = format!(
            "(concat ((_ extract 7 0) {}) {})",
            ret.regs[REG_DX].smt(),
            ret.regs[REG_AX].smt()
        );
        let prop = format!(
            "(and (not {}) (not {}) {}
                  (=> is_norm (and (= {dl_ax} spec_sig) (= {} spec_bx) (= {} en) (= {} {})))
                  (=> is_uflow (and (= {} #x0000) (= {} sign_w) (= {} {}) (= {} bp0)))
                  (=> (and (not is_norm) (not is_uflow))
                      (and (= {dl_ax} spec_sig) (= {} spec_bx) (= {} sh_amt) (= {} {}))))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
            ret.regs[REG_BX].smt(),
            ret.regs[REG_CX].smt(),
            ret.regs[REG_SP].smt(),
            bv_lit((bp_val - locals) as u128, 16),
            ret.regs[REG_AX].smt(),
            ret.regs[REG_DX].smt(),
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
            ret.regs[REG_BP].smt(),
            ret.regs[REG_BX].smt(),
            ret.regs[REG_CX].smt(),
            ret.regs[REG_SP].smt(),
            bv_lit((bp_val - locals) as u128, 16),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "__r16_f32_mul/norm_extract_and_sub_dispatch",
            smt.as_str(),
            solver,
            30_000,
        )?);

        let dec_cx_pc = verify_dec_cx_loop_backedge(code, sub_sh_lp, do_pack, "f32_mul/sub_sh_lp")?;
        let mut step_code = code[..dec_cx_pc].to_vec();
        step_code.push(0x49);
        step_code.push(0xCB);
        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
        smt.declare_bv("sig_k", 24);
        smt.declare_bv("bx_k", 16);
        smt.declare_bv("cx_k", 16);
        smt.assert("(bvugt cx_k #x0000)");
        smt.define_bv("ax_i", 16, "((_ extract 15 0) sig_k)");
        smt.define_bv("dx_i", 16, "((_ zero_extend 8) ((_ extract 23 16) sig_k))");
        st.regs[REG_AX] = Bv16::Sym("ax_i".into());
        st.regs[REG_DX] = Bv16::Sym("dx_i".into());
        st.regs[REG_BX] = Bv16::Sym("bx_k".into());
        st.regs[REG_CX] = Bv16::Sym("cx_k".into());

        let sum = execute_function(&mut smt, &ExecConfig::new(&step_code, sub_sh_lp), st)?;
        let ret = sum.returned.ok_or("f32_mul sub_sh_lp had no return")?;
        let out_sig = format!(
            "(concat ((_ extract 7 0) {}) {})",
            ret.regs[REG_DX].smt(),
            ret.regs[REG_AX].smt()
        );
        smt.define_bv("sh40", 40, "(bvlshr (concat sig_k bx_k) (_ bv1 40))");
        smt.define_bv(
            "spec_bx",
            16,
            "(bvor ((_ extract 15 0) sh40) (ite (= ((_ extract 0 0) bx_k) #b1) #x0001 #x0000))",
        );
        let prop = format!(
            "(and (not {}) (not {}) {} (= {out_sig} ((_ extract 39 16) sh40)) (= {} spec_bx) (= {} (bvsub cx_k #x0001)) (= {} (= (bvsub cx_k #x0001) #x0000)))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
            ret.regs[REG_BX].smt(),
            ret.regs[REG_CX].smt(),
            ret.flags.zf.smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "__r16_f32_mul/subnormal_shift_inductive",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    certs.push(prove_f32_round_pack_ret(
        code,
        lbl("do_pack"),
        sp0,
        bp_val,
        locals,
        -2,
        "__r16_f32_mul/round_pack_rne",
        solver,
    )?);

    Ok(certs)
}

// ============================================================================
// 4. Complete Compositional Machine-Code Proof for `__r16_f32_div` (Z3 + CVC5!)
// ============================================================================

pub fn verify_f32_div_compositional(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();
    let em = emit_live_softfloat(SoftFloatHelper::F32Div)?;
    let seg = &em.seg;
    let code = &seg.bytes;
    let name = SoftFloatHelper::F32Div.symbol();
    let lbl = |t: &str| seg.label_offset(&format!("{name}/{t}"));

    let sp0: u16 = 0x8000;
    let bp_val: u16 = sp0 - 2;
    let locals: u16 = 16;

    // Part 1: Special cases (`NaN`, `±Inf`, `±0.0`, `0/0`, `Inf/Inf`, `x/0`, `x/Inf`) across ALL 2^64 inputs!
    {
        let mut p1_code = code.clone();
        p1_code[lbl("a_sub_lp")] = 0xCB;
        p1_code[lbl("b_sub_lp")] = 0xCB;
        p1_code[lbl("b_norm")] = 0xCB;

        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_sf_state(&mut smt, sp0);
        smt.declare_bv("a", 32);
        smt.declare_bv("b", 32);
        write_words(&mut smt, &mut st, sp0 + 4, "b", 2);
        write_words(&mut smt, &mut st, sp0 + 8, "a", 2);

        let sum = execute_function(&mut smt, &ExecConfig::new(&p1_code, em.entry_pc), st)?;
        let mut ret = sum.returned.ok_or("__r16_f32_div/specials had no return")?;

        smt.define_bv(
            "actual",
            32,
            &format!(
                "(concat {} {})",
                ret.regs[REG_DX].smt(),
                ret.regs[REG_AX].smt()
            ),
        );
        smt.define_bv(
            "sxor",
            1,
            "(bvxor ((_ extract 31 31) a) ((_ extract 31 31) b))",
        );
        smt.define_bv("a_exp", 8, "((_ extract 30 23) a)");
        smt.define_bv("b_exp", 8, "((_ extract 30 23) b)");
        smt.define_bv("a_frac", 23, "((_ extract 22 0) a)");
        smt.define_bv("b_frac", 23, "((_ extract 22 0) b)");
        smt.define_bool("a_nan", "(and (= a_exp #xff) (not (= a_frac (_ bv0 23))))");
        smt.define_bool("b_nan", "(and (= b_exp #xff) (not (= b_frac (_ bv0 23))))");
        smt.define_bool("a_inf", "(and (= a_exp #xff) (= a_frac (_ bv0 23)))");
        smt.define_bool("b_inf", "(and (= b_exp #xff) (= b_frac (_ bv0 23)))");
        smt.define_bool("a_zero", "(= ((_ extract 30 0) a) (_ bv0 31))");
        smt.define_bool("b_zero", "(= ((_ extract 30 0) b) (_ bv0 31))");
        smt.define_bool(
            "is_special",
            "(or (= a_exp #xff) (= b_exp #xff) a_zero b_zero)",
        );
        smt.define_bool(
            "both_normal",
            "(and (not is_special) (not (= a_exp #x00)) (not (= b_exp #x00)))",
        );
        smt.define_bv(
            "spec_special",
            32,
            "(ite (or a_nan b_nan (and a_inf b_inf) (and a_zero b_zero)) #x7fc00000
             (ite (or a_inf b_zero) (concat sxor #xff (_ bv0 23))
                  (concat sxor (_ bv0 31))))",
        );

        let early_ok = format!(
            "(and (= {} {}) (= {} bp0) (= actual spec_special))",
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
            ret.regs[REG_BP].smt(),
        );
        let ss = ret.segs[SEG_SS].clone();
        let sign_w = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(2)))
            .smt();
        let a_hi = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(6)))
            .smt();
        let a_lo = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(8)))
            .smt();
        let b_hi = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(10)))
            .smt();
        let b_lo = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(12)))
            .smt();
        let norm_ok = format!(
            "(and (= {sign_w} (ite (= sxor #b1) #x8000 #x0000))
                  (= {} ((_ zero_extend 8) a_exp))
                  (= {} ((_ zero_extend 8) b_exp))
                  (= (concat ((_ extract 7 0) {a_hi}) {a_lo}) (concat #b1 a_frac))
                  (= (concat ((_ extract 7 0) {b_hi}) {b_lo}) (concat #b1 b_frac)))",
            ret.regs[REG_CX].smt(),
            ret.regs[REG_SI].smt(),
        );
        let sub_ok = format!(
            "(and (= {} {}) (= {} {}) (= {sign_w} (ite (= sxor #b1) #x8000 #x0000))
                  (=> (= a_exp #x00) (= {} #x0001))
                  (=> (and (not (= a_exp #x00)) (= b_exp #x00)) (= {} #x0001)))",
            ret.regs[REG_SP].smt(),
            bv_lit((bp_val - locals) as u128, 16),
            ret.regs[REG_BP].smt(),
            bv_lit(bp_val as u128, 16),
            ret.regs[REG_CX].smt(),
            ret.regs[REG_SI].smt(),
        );
        let prop = format!(
            "(and (not {}) (not {}) {} (ite is_special {early_ok} (ite both_normal {norm_ok} {sub_ok})))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "__r16_f32_div/specials_and_extract_all_2p64",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Part 2: Pre-alignment (`b_norm .. div_lp`) proving `b_sig <= rem < 2 * b_sig`, `q = 0`, `CX = 24`!
    {
        let div_lp = lbl("div_lp");
        let patched = patch_retf(code, div_lp);
        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
        smt.declare_bv("a_sig", 24);
        smt.declare_bv("b_sig", 24);
        smt.declare_bv("a_exp", 16);
        smt.declare_bv("b_exp", 16);
        smt.assert("(= ((_ extract 23 23) a_sig) #b1)");
        smt.assert("(= ((_ extract 23 23) b_sig) #b1)");
        let ss = st.segs[SEG_SS].clone();
        smt.define_bv("a_hi", 16, "((_ zero_extend 8) ((_ extract 23 16) a_sig))");
        smt.define_bv("a_lo", 16, "((_ extract 15 0) a_sig)");
        smt.define_bv("b_hi", 16, "((_ zero_extend 8) ((_ extract 23 16) b_sig))");
        smt.define_bv("b_lo", 16, "((_ extract 15 0) b_sig)");
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(6)),
            &Bv16::Sym("a_hi".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(8)),
            &Bv16::Sym("a_lo".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(10)),
            &Bv16::Sym("b_hi".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(12)),
            &Bv16::Sym("b_lo".into()),
        );
        st.regs[REG_CX] = Bv16::Sym("a_exp".into());
        st.regs[REG_SI] = Bv16::Sym("b_exp".into());

        let sum = execute_function(&mut smt, &ExecConfig::new(&patched, lbl("b_norm")), st)?;
        let mut ret = sum.returned.ok_or("f32_div pre-align had no return")?;
        let rem32 = format!(
            "(concat {} {})",
            ret.regs[REG_DX].smt(),
            ret.regs[REG_AX].smt()
        );
        let exp_out = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(4)))
            .smt();
        smt.define_bv("a32", 32, "((_ zero_extend 8) a_sig)");
        smt.define_bv("b32", 32, "((_ zero_extend 8) b_sig)");
        smt.define_bool("lt", "(bvult a_sig b_sig)");
        smt.define_bv("spec_rem", 32, "(ite lt (bvshl a32 (_ bv1 32)) a32)");
        smt.define_bv("base_exp", 16, "(bvadd (bvsub a_exp b_exp) #x007f)");
        smt.define_bv("spec_exp", 16, "(ite lt (bvsub base_exp #x0001) base_exp)");
        let prop = format!(
            "(and (not {}) (not {}) {} (= {rem32} spec_rem) (= {exp_out} spec_exp)
                  (bvuge {rem32} b32) (bvult {rem32} (bvshl b32 (_ bv1 32)))
                  (= {} #x0000) (= {} #x0000) (= {} #x0018))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
            ret.regs[REG_SI].smt(),
            ret.regs[REG_DI].smt(),
            ret.regs[REG_CX].smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "__r16_f32_div/pre_align_invariant",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Part 3: 24-iteration restoring binary long division loop inductive invariant!
    let after_div_lp = {
        let div_lp = lbl("div_lp");
        let r_skip = lbl("r_skip");
        // Find `xor bx, bx` (`31 DB`) right after `div_lp` loop back-edge!
        let pos = code[div_lp..r_skip]
            .windows(2)
            .position(|w| w == [0x31, 0xDB])
            .map(|p| div_lp + p)
            .ok_or("f32_div: could not locate `xor bx, bx` after div_lp")?;
        let dec_cx_pc = verify_dec_cx_loop_backedge(code, div_lp, pos, "f32_div/div_lp")?;
        let mut step_code = code[..dec_cx_pc].to_vec();
        step_code.push(0x49);
        step_code.push(0xCB);

        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
        smt.declare_bv("b_sig", 24);
        smt.declare_bv("rem_k", 32);
        smt.declare_bv("q_k", 32);
        smt.declare_bv("cx_k", 16);
        smt.assert("(= ((_ extract 23 23) b_sig) #b1)");
        smt.define_bv("b32", 32, "((_ zero_extend 8) b_sig)");
        smt.assert("(bvult rem_k (bvshl b32 (_ bv1 32)))"); // 0 <= rem_k < 2 * b_sig
        smt.assert("(bvult q_k #x00800000)"); // q_k < 2^23
        smt.assert("(bvugt cx_k #x0000)");

        let ss = st.segs[SEG_SS].clone();
        smt.define_bv("b_hi", 16, "((_ zero_extend 8) ((_ extract 23 16) b_sig))");
        smt.define_bv("b_lo", 16, "((_ extract 15 0) b_sig)");
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(10)),
            &Bv16::Sym("b_hi".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(12)),
            &Bv16::Sym("b_lo".into()),
        );
        smt.define_bv("dx_i", 16, "((_ extract 31 16) rem_k)");
        smt.define_bv("ax_i", 16, "((_ extract 15 0) rem_k)");
        smt.define_bv("si_i", 16, "((_ extract 31 16) q_k)");
        smt.define_bv("di_i", 16, "((_ extract 15 0) q_k)");
        st.regs[REG_DX] = Bv16::Sym("dx_i".into());
        st.regs[REG_AX] = Bv16::Sym("ax_i".into());
        st.regs[REG_SI] = Bv16::Sym("si_i".into());
        st.regs[REG_DI] = Bv16::Sym("di_i".into());
        st.regs[REG_CX] = Bv16::Sym("cx_k".into());

        let sum = execute_function(&mut smt, &ExecConfig::new(&step_code, div_lp), st)?;
        let ret = sum.returned.ok_or("f32_div div_lp had no return")?;
        let rem_n = format!(
            "(concat {} {})",
            ret.regs[REG_DX].smt(),
            ret.regs[REG_AX].smt()
        );
        let q_n = format!(
            "(concat {} {})",
            ret.regs[REG_SI].smt(),
            ret.regs[REG_DI].smt()
        );

        smt.define_bool("ge", "(bvuge rem_k b32)");
        smt.define_bv(
            "spec_q",
            32,
            "(bvor (bvshl q_k (_ bv1 32)) (ite ge #x00000001 #x00000000))",
        );
        smt.define_bv(
            "spec_rem",
            32,
            "(bvshl (ite ge (bvsub rem_k b32) rem_k) (_ bv1 32))",
        );
        let prop = format!(
            "(and (not {}) (not {}) {} (= {q_n} spec_q) (= {rem_n} spec_rem)
                  (bvult {rem_n} (bvshl b32 (_ bv1 32)))
                  (= {} (bvsub cx_k #x0001)) (= {} (= (bvsub cx_k #x0001) #x0000)))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
            ret.regs[REG_CX].smt(),
            ret.flags.zf.smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "__r16_f32_div/div_loop_inductive",
            smt.as_str(),
            solver,
            30_000,
        )?);
        pos
    };

    // Part 4: Step 25 round+sticky + subnormal dispatch + `sub_sh_lp` + `round_pack_rne`!
    {
        let sub_sh_lp = lbl("sub_sh_lp");
        let do_pack = lbl("do_pack");
        let mut p4_code = code.clone();
        p4_code[sub_sh_lp] = 0xCB;
        p4_code[do_pack] = 0xCB;

        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
        smt.declare_bv("b_sig", 24);
        smt.declare_bv("rem24", 32);
        smt.declare_bv("q24", 24);
        smt.declare_bv("exp_in", 16);
        smt.declare_bv("sign_bit", 1);
        smt.define_bv("sign_w", 16, "(ite (= sign_bit #b1) #x8000 #x0000)");
        smt.assert("(= ((_ extract 23 23) b_sig) #b1)");
        smt.assert("(= ((_ extract 23 23) q24) #b1)");
        smt.define_bv("b32", 32, "((_ zero_extend 8) b_sig)");
        smt.assert("(bvult rem24 (bvshl b32 (_ bv1 32)))");
        smt.assert("(and (bvsge exp_in #xfe80) (bvsle exp_in #x01a0))");

        let ss = st.segs[SEG_SS].clone();
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(2)),
            &Bv16::Sym("sign_w".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(4)),
            &Bv16::Sym("exp_in".into()),
        );
        smt.define_bv("b_hi", 16, "((_ zero_extend 8) ((_ extract 23 16) b_sig))");
        smt.define_bv("b_lo", 16, "((_ extract 15 0) b_sig)");
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(10)),
            &Bv16::Sym("b_hi".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(12)),
            &Bv16::Sym("b_lo".into()),
        );
        smt.define_bv("dx_i", 16, "((_ extract 31 16) rem24)");
        smt.define_bv("ax_i", 16, "((_ extract 15 0) rem24)");
        smt.define_bv("si_i", 16, "((_ zero_extend 8) ((_ extract 23 16) q24))");
        smt.define_bv("di_i", 16, "((_ extract 15 0) q24)");
        st.regs[REG_DX] = Bv16::Sym("dx_i".into());
        st.regs[REG_AX] = Bv16::Sym("ax_i".into());
        st.regs[REG_SI] = Bv16::Sym("si_i".into());
        st.regs[REG_DI] = Bv16::Sym("di_i".into());

        let sum = execute_function(&mut smt, &ExecConfig::new(&p4_code, after_div_lp), st)?;
        let ret = sum.returned.ok_or("f32_div step25 had no return")?;

        smt.define_bool("ge", "(bvuge rem24 b32)");
        smt.define_bv("rem_f", 32, "(ite ge (bvsub rem24 b32) rem24)");
        smt.define_bv(
            "spec_bx",
            16,
            "(bvor (ite ge #x8000 #x0000) (ite (= rem_f #x00000000) #x0000 #x0001))",
        );
        smt.define_bv("sh_amt", 16, "(bvsub #x0001 exp_in)");
        smt.define_bool("is_norm", "(bvsgt exp_in #x0000)");
        smt.define_bool("is_uflow", "(and (not is_norm) (bvsge sh_amt #x0019))");
        let dl_ax = format!(
            "(concat ((_ extract 7 0) {}) {})",
            ret.regs[REG_DX].smt(),
            ret.regs[REG_AX].smt()
        );
        let prop = format!(
            "(and (not {}) (not {}) {}
                  (=> is_norm (and (= {dl_ax} q24) (= {} spec_bx) (= {} exp_in)))
                  (=> is_uflow (and (= {} #x0000) (= {} sign_w) (= {} {}) (= {} bp0)))
                  (=> (and (not is_norm) (not is_uflow)) (and (= {dl_ax} q24) (= {} spec_bx) (= {} sh_amt))))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
            ret.regs[REG_BX].smt(),
            ret.regs[REG_CX].smt(),
            ret.regs[REG_AX].smt(),
            ret.regs[REG_DX].smt(),
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
            ret.regs[REG_BP].smt(),
            ret.regs[REG_BX].smt(),
            ret.regs[REG_CX].smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "__r16_f32_div/step25_round_sticky_and_sub_dispatch",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    certs.push(prove_f32_round_pack_ret(
        code,
        lbl("do_pack"),
        sp0,
        bp_val,
        locals,
        -2,
        "__r16_f32_div/round_pack_rne",
        solver,
    )?);

    Ok(certs)
}

// ============================================================================
// 5. Complete Compositional Machine-Code Proofs for `__r16_f64_add` & `__r16_f64_sub`
// ============================================================================

pub fn verify_f64_add_and_sub(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();
    let em = emit_live_softfloat(SoftFloatHelper::F64Sub)?;
    let seg = &em.seg;
    let code = &seg.bytes;
    let name = SoftFloatHelper::F64Add.symbol();
    let lbl = |t: &str| seg.label_offset(&format!("{name}/{t}"));
    let add_entry = seg
        .publics
        .iter()
        .find(|(n, _)| n == name)
        .map(|(_, o)| *o)
        .ok_or("missing __r16_f64_add")?;
    let sub_entry = em.entry_pc;

    let sp0: u16 = 0x8000;
    let bp_val: u16 = sp0 - 2;
    let locals: u16 = 22;
    let sret_ptr: u16 = 0x4000;

    // Part 0: `__r16_f64_sub` exact sign-flip wrapper reduction -> `__r16_f64_add(a, b ^ 0x8000...)`!
    {
        let body_pc = lbl("body");
        let patched = patch_retf(code, body_pc);
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("a", 64);
        smt.declare_bv("b", 64);
        smt.declare_bv("bp0", 16);
        smt.define_bv("b_neg", 64, "(bvxor b #x8000000000000000)");

        let run_to_body = |smt: &mut SmtBuilder,
                           entry: usize,
                           b_sym: &str,
                           tag: &str|
         -> Result<CpuState, String> {
            let mut st = CpuState {
                regs: [
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(sp0),
                    Bv16::Sym("bp0".into()),
                    Bv16::Const(0),
                    Bv16::Const(0),
                ],
                segs: [
                    Bv16::Const(0x2000),
                    Bv16::Const(0x1000),
                    Bv16::Const(0x2000),
                    Bv16::Const(0x2000),
                ],
                flags: Flags16::fresh_symbolic(smt, tag),
                mem: SymMem::new(smt, MemModel::Flat16Bv, tag),
                path_cond: SymBool::Const(true),
                int_log: Vec::new(),
            };
            let ss = st.segs[SEG_SS].clone();
            st.mem
                .write_u16(smt, &ss, &Bv16::Const(sp0 + 4), &Bv16::Const(sret_ptr));
            write_words(smt, &mut st, sp0 + 6, b_sym, 4);
            write_words(smt, &mut st, sp0 + 14, "a", 4);
            execute_function(smt, &ExecConfig::new(&patched, entry), st)?
                .returned
                .ok_or_else(|| format!("{tag} did not reach f64 body"))
        };
        let mut r_sub = run_to_body(&mut smt, sub_entry, "b", "f64sub")?;
        let mut r_add = run_to_body(&mut smt, add_entry, "b_neg", "f64add")?;
        let sub_b = read_words(&mut smt, &mut r_sub, bp_val + 8, 4);
        let sub_a = read_words(&mut smt, &mut r_sub, bp_val + 16, 4);
        let add_b = read_words(&mut smt, &mut r_add, bp_val + 8, 4);
        let add_a = read_words(&mut smt, &mut r_add, bp_val + 16, 4);
        let prop = format!(
            "(and (= {sub_a} {add_a}) (= {sub_b} {add_b}) (= {} {}) (= {} {}))",
            r_sub.regs[REG_BP].smt(),
            r_add.regs[REG_BP].smt(),
            r_sub.regs[REG_SP].smt(),
            r_add.regs[REG_SP].smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "__r16_f64_sub/wrapper_eq_add_neg",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Part 1: `__r16_f64_add` entry -> `do_align` / `aligned` (swap + ALL special cases across 2^128 inputs!)
    {
        let mut p1_code = code.clone();
        p1_code[lbl("do_align")] = 0xCB;
        p1_code[lbl("aligned")] = 0xCB;

        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_sf_state(&mut smt, sp0);
        smt.declare_bv("a", 64);
        smt.declare_bv("b", 64);
        let ss = st.segs[SEG_SS].clone();
        st.mem
            .write_u16(&mut smt, &ss, &Bv16::Const(sp0 + 4), &Bv16::Const(sret_ptr));
        write_words(&mut smt, &mut st, sp0 + 6, "b", 4);
        write_words(&mut smt, &mut st, sp0 + 14, "a", 4);

        let sum = execute_function(&mut smt, &ExecConfig::new(&p1_code, add_entry), st)?;
        let mut ret = sum.returned.ok_or("__r16_f64_add/specials had no return")?;
        let sret_val = read_words(&mut smt, &mut ret, sret_ptr, 4);

        smt.define_bv("a_abs", 63, "((_ extract 62 0) a)");
        smt.define_bv("b_abs", 63, "((_ extract 62 0) b)");
        smt.define_bool("swapped", "(bvult a_abs b_abs)");
        smt.define_bv("big", 64, "(ite swapped b a)");
        smt.define_bv("sml", 64, "(ite swapped a b)");
        smt.define_bv("big_s", 1, "((_ extract 63 63) big)");
        smt.define_bv("sml_s", 1, "((_ extract 63 63) sml)");
        smt.define_bv("big_exp", 11, "((_ extract 62 52) big)");
        smt.define_bv("sml_exp", 11, "((_ extract 62 52) sml)");
        smt.define_bv("big_frac", 52, "((_ extract 51 0) big)");
        smt.define_bv("sml_frac", 52, "((_ extract 51 0) sml)");
        smt.define_bv("sml_abs", 63, "((_ extract 62 0) sml)");
        smt.define_bool(
            "big_nan",
            "(and (= big_exp (_ bv2047 11)) (not (= big_frac (_ bv0 52))))",
        );
        smt.define_bool(
            "big_inf",
            "(and (= big_exp (_ bv2047 11)) (= big_frac (_ bv0 52)))",
        );
        smt.define_bool(
            "sml_inf",
            "(and (= sml_exp (_ bv2047 11)) (= sml_frac (_ bv0 52)))",
        );
        smt.define_bool("sml_zero", "(= sml_abs (_ bv0 63))");
        smt.define_bool("big_zero", "(= ((_ extract 62 0) big) (_ bv0 63))");
        smt.define_bool(
            "is_special",
            "(or (= big_exp (_ bv2047 11)) sml_zero (= big_exp (_ bv0 11)))",
        );

        smt.define_bv(
            "sub_sum53",
            53,
            "(bvadd ((_ zero_extend 1) big_frac) ((_ zero_extend 1) sml_frac))",
        );
        smt.define_bv("sub_diff52", 52, "(bvsub big_frac sml_frac)");
        smt.define_bv(
            "spec_special",
            64,
            "(ite big_nan #x7ff8000000000000
             (ite big_inf (ite (and sml_inf (not (= big_s sml_s))) #x7ff8000000000000 big)
             (ite sml_zero (ite big_zero (concat (bvand big_s sml_s) (_ bv0 63)) big)
             (ite (= big_s sml_s)
                  (concat big_s (_ bv0 10) sub_sum53)
                  (ite (= sub_diff52 (_ bv0 52)) (_ bv0 64) (concat big_s (_ bv0 11) sub_diff52))))))",
        );

        let early_ok = format!(
            "(and (= {} {}) (= {} bp0) (= {sret_val} spec_special))",
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
            ret.regs[REG_BP].smt(),
        );
        let a_sig_out = read_words(&mut smt, &mut ret, bp_val.wrapping_sub(14), 4);
        let b_sig_out = read_words(&mut smt, &mut ret, bp_val.wrapping_sub(22), 4);
        let res_sign = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(2)))
            .smt();
        let sub_op = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(4)))
            .smt();
        let a_exp_slot = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(6)))
            .smt();
        smt.define_bv("big_sig64", 64, "(concat (_ bv0 11) #b1 big_frac)");
        smt.define_bv("sml_sig64", 64, "(ite (= sml_exp (_ bv0 11)) (concat (_ bv0 12) sml_frac) (concat (_ bv0 11) #b1 sml_frac))");
        smt.define_bv("diff16", 16, "(bvsub ((_ zero_extend 5) big_exp) (ite (= sml_exp (_ bv0 11)) #x0001 ((_ zero_extend 5) sml_exp)))");
        let cont_ok = format!(
            "(and (= {} {}) (= {} {})
                  (= {res_sign} (ite (= big_s #b1) #x8000 #x0000))
                  (= {sub_op} (ite (not (= big_s sml_s)) #x8000 #x0000))
                  (= {a_exp_slot} ((_ zero_extend 5) big_exp))
                  (= {a_sig_out} big_sig64)
                  (=> (bvuge diff16 #x0038) (and (= {b_sig_out} (_ bv0 64)) (= {} #x0001)))
                  (=> (bvult diff16 #x0038) (and (= {b_sig_out} sml_sig64) (= {} #x0000) (= {} diff16))))",
            ret.regs[REG_SP].smt(),
            bv_lit((bp_val - locals) as u128, 16),
            ret.regs[REG_BP].smt(),
            bv_lit(bp_val as u128, 16),
            ret.regs[REG_BX].smt(),
            ret.regs[REG_BX].smt(),
            ret.regs[REG_CX].smt(),
        );
        let prop = format!(
            "(and (not {}) (not {}) {} (ite is_special {early_ok} {cont_ok}))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "__r16_f64_add/swap_and_specials_all_2p128",
            smt.as_str(),
            solver,
            90_000,
        )?);
    }

    certs.extend(prove_f64_shift_right_sticky_inductive(
        seg,
        &format!("{name}/al"),
        bp_val,
        locals,
        -22,
        "__r16_f64_add/align_shift",
        solver,
    )?);

    // Part 3: Core `aligned` add/sub + `norm_lp` inductive step!
    {
        let aligned_pc = lbl("aligned");
        let norm_lp_pc = lbl("norm_lp");
        let do_pack_pc = lbl("do_pack");
        let mut core_code = code.clone();
        core_code[norm_lp_pc] = 0xCB;
        core_code[do_pack_pc] = 0xCB;

        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
        smt.declare_bv("a_sig", 53);
        smt.declare_bv("b_sig", 53);
        smt.declare_bv("bx_in", 16);
        smt.declare_bv("a_exp", 16);
        smt.declare_bv("sub_bit", 1);
        smt.define_bv("sub_w", 16, "(ite (= sub_bit #b1) #x8000 #x0000)");
        smt.assert("(= ((_ extract 52 52) a_sig) #b1)");
        smt.assert("(bvule (concat b_sig bx_in) (concat a_sig #x0000))");
        smt.assert("(and (bvuge a_exp #x0001) (bvule a_exp #x07fe))");

        let ss = st.segs[SEG_SS].clone();
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val + 6),
            &Bv16::Const(sret_ptr),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(4)),
            &Bv16::Sym("sub_w".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(6)),
            &Bv16::Sym("a_exp".into()),
        );
        smt.define_bv("a64", 64, "((_ zero_extend 11) a_sig)");
        smt.define_bv("b64", 64, "((_ zero_extend 11) b_sig)");
        write_words(&mut smt, &mut st, bp_val.wrapping_sub(14), "a64", 4);
        write_words(&mut smt, &mut st, bp_val.wrapping_sub(22), "b64", 4);
        st.regs[REG_BX] = Bv16::Sym("bx_in".into());

        let sum = execute_function(&mut smt, &ExecConfig::new(&core_code, aligned_pc), st)?;
        let mut ret = sum.returned.ok_or("f64_add core had no return")?;
        let sig_out = read_words(&mut smt, &mut ret, bp_val.wrapping_sub(14), 4);
        let sret_out = read_words(&mut smt, &mut ret, sret_ptr, 4);
        let out_bx = ret.regs[REG_BX].smt();
        let out_cx = ret.regs[REG_CX].smt();

        smt.define_bv(
            "sum54",
            54,
            "(bvadd ((_ zero_extend 1) a_sig) ((_ zero_extend 1) b_sig))",
        );
        smt.define_bool("add_c", "(= ((_ extract 53 53) sum54) #b1)");
        smt.define_bv("add_sig", 64, "(ite add_c ((_ zero_extend 11) ((_ extract 53 1) sum54)) ((_ zero_extend 11) ((_ extract 52 0) sum54)))");
        smt.define_bv(
            "add_bx",
            16,
            "(ite add_c (bvor (concat ((_ extract 0 0) sum54) ((_ extract 15 1) bx_in)) (ite (= ((_ extract 0 0) bx_in) #b1) #x0001 #x0000)) bx_in)",
        );
        smt.define_bv("add_exp", 16, "(ite add_c (bvadd a_exp #x0001) a_exp)");
        smt.define_bv(
            "diff69",
            69,
            "(bvsub (concat a_sig #x0000) (concat b_sig bx_in))",
        );
        smt.define_bool("is_cancel", "(= diff69 (_ bv0 69))");

        let add_ok = format!(
            "(and (= {sig_out} add_sig) (= {out_bx} add_bx) (= {out_cx} add_exp) (= {} {}))",
            ret.regs[REG_SP].smt(),
            bv_lit((bp_val - locals) as u128, 16)
        );
        let cancel_ok = format!(
            "(and (= {sret_out} (_ bv0 64)) (= {} {}) (= {} bp0))",
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
            ret.regs[REG_BP].smt()
        );
        let sub_nz_ok = format!(
            "(and (= {sig_out} ((_ zero_extend 11) ((_ extract 68 16) diff69))) (= {out_bx} ((_ extract 15 0) diff69)) (= {out_cx} a_exp) (= {} {}))",
            ret.regs[REG_SP].smt(),
            bv_lit((bp_val - locals) as u128, 16)
        );

        let prop = format!(
            "(and (not {}) (not {}) {} (ite (= sub_bit #b0) {add_ok} (ite is_cancel {cancel_ok} {sub_nz_ok})))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "__r16_f64_add/core_add_sub_exact",
            smt.as_str(),
            solver,
            90_000,
        )?);

        let norm_sub_pc = lbl("norm_sub");
        let jmp_pc = verify_uncond_jmp_backedge(code, norm_lp_pc, norm_sub_pc, "f64_add/norm_lp")?;
        let mut norm_code = code.clone();
        norm_code[jmp_pc] = 0xCB;
        norm_code[do_pack_pc] = 0xCB;

        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
        smt.declare_bv("sig_k", 53);
        smt.declare_bv("bx_k", 16);
        smt.declare_bv("cx_k", 16);
        smt.assert("(and (bvuge cx_k #x0001) (bvule cx_k #x07fe))");
        smt.define_bv("s64", 64, "((_ zero_extend 11) sig_k)");
        write_words(&mut smt, &mut st, bp_val.wrapping_sub(14), "s64", 4);
        st.regs[REG_BX] = Bv16::Sym("bx_k".into());
        st.regs[REG_CX] = Bv16::Sym("cx_k".into());

        let sum = execute_function(&mut smt, &ExecConfig::new(&norm_code, norm_lp_pc), st)?;
        let mut ret = sum.returned.ok_or("f64_add norm_lp had no return")?;
        let out_sig = read_words(&mut smt, &mut ret, bp_val.wrapping_sub(14), 4);
        let out_bx = ret.regs[REG_BX].smt();
        let out_cx = ret.regs[REG_CX].smt();
        smt.define_bool("already_norm", "(= ((_ extract 52 52) sig_k) #b1)");
        smt.define_bool("drop_sub", "(and (not already_norm) (= cx_k #x0001))");
        smt.define_bv("sh69", 69, "(bvshl (concat sig_k bx_k) (_ bv1 69))");
        let prop = format!(
            "(and (not {}) (not {}) {}
                  (=> already_norm (and (= {out_sig} s64) (= {out_bx} bx_k) (= {out_cx} cx_k)))
                  (=> drop_sub (and (= {out_sig} s64) (= {out_bx} bx_k) (= {out_cx} #x0000)))
                  (=> (and (not already_norm) (not drop_sub))
                      (and (= {out_sig} ((_ zero_extend 11) ((_ extract 68 16) sh69)))
                           (= {out_bx} ((_ extract 15 0) sh69))
                           (= {out_cx} (bvsub cx_k #x0001)))))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "__r16_f64_add/norm_loop_inductive",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    certs.push(prove_f64_round_pack_ret(
        code,
        lbl("do_pack"),
        sp0,
        bp_val,
        locals,
        -14,
        -2,
        "__r16_f64_add/round_pack_rne",
        solver,
    )?);

    Ok(certs)
}

// ============================================================================
// 6. Complete Compositional Machine-Code Proof for `__r16_f64_mul` (Z3 + CVC5!)
// ============================================================================

pub fn verify_f64_mul_compositional(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();
    let em = emit_live_softfloat(SoftFloatHelper::F64Mul)?;
    let seg = &em.seg;
    let code = &seg.bytes;
    let name = SoftFloatHelper::F64Mul.symbol();
    let lbl = |t: &str| seg.label_offset(&format!("{name}/{t}"));

    let sp0: u16 = 0x8000;
    let bp_val: u16 = sp0 - 2;
    let locals: u16 = 34;
    let sret_ptr: u16 = 0x4000;

    // Part 1: ALL `NaN / ±Inf / ±0.0` special cases + operand extraction across ALL 2^128 inputs!
    {
        let mut p1_code = code.clone();
        p1_code[lbl("a_sub_lp")] = 0xCB;
        p1_code[lbl("b_sub_lp")] = 0xCB;
        p1_code[lbl("b_norm")] = 0xCB;

        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_sf_state(&mut smt, sp0);
        smt.declare_bv("a", 64);
        smt.declare_bv("b", 64);
        let ss = st.segs[SEG_SS].clone();
        st.mem
            .write_u16(&mut smt, &ss, &Bv16::Const(sp0 + 4), &Bv16::Const(sret_ptr));
        write_words(&mut smt, &mut st, sp0 + 6, "b", 4);
        write_words(&mut smt, &mut st, sp0 + 14, "a", 4);

        let sum = execute_function(&mut smt, &ExecConfig::new(&p1_code, em.entry_pc), st)?;
        let mut ret = sum.returned.ok_or("__r16_f64_mul/specials had no return")?;
        let sret_val = read_words(&mut smt, &mut ret, sret_ptr, 4);

        smt.define_bv(
            "sxor",
            1,
            "(bvxor ((_ extract 63 63) a) ((_ extract 63 63) b))",
        );
        smt.define_bv("a_exp", 11, "((_ extract 62 52) a)");
        smt.define_bv("b_exp", 11, "((_ extract 62 52) b)");
        smt.define_bv("a_frac", 52, "((_ extract 51 0) a)");
        smt.define_bv("b_frac", 52, "((_ extract 51 0) b)");
        smt.define_bool(
            "a_nan",
            "(and (= a_exp (_ bv2047 11)) (not (= a_frac (_ bv0 52))))",
        );
        smt.define_bool(
            "b_nan",
            "(and (= b_exp (_ bv2047 11)) (not (= b_frac (_ bv0 52))))",
        );
        smt.define_bool(
            "a_inf",
            "(and (= a_exp (_ bv2047 11)) (= a_frac (_ bv0 52)))",
        );
        smt.define_bool(
            "b_inf",
            "(and (= b_exp (_ bv2047 11)) (= b_frac (_ bv0 52)))",
        );
        smt.define_bool("a_zero", "(= ((_ extract 62 0) a) (_ bv0 63))");
        smt.define_bool("b_zero", "(= ((_ extract 62 0) b) (_ bv0 63))");
        smt.define_bool(
            "is_special",
            "(or (= a_exp (_ bv2047 11)) (= b_exp (_ bv2047 11)) a_zero b_zero)",
        );
        smt.define_bool(
            "both_normal",
            "(and (not is_special) (not (= a_exp (_ bv0 11))) (not (= b_exp (_ bv0 11))))",
        );
        smt.define_bv(
            "spec_special",
            64,
            "(ite (or a_nan b_nan (and a_inf b_zero) (and b_inf a_zero)) #x7ff8000000000000
             (ite (or a_inf b_inf) (concat sxor (_ bv2047 11) (_ bv0 52))
                  (concat sxor (_ bv0 63))))",
        );

        let early_ok = format!(
            "(and (= {} {}) (= {} bp0) (= {sret_val} spec_special))",
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
            ret.regs[REG_BP].smt(),
        );
        let sign_w = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(2)))
            .smt();
        let a_sig = read_words(&mut smt, &mut ret, bp_val.wrapping_sub(12), 4);
        let b_sig = read_words(&mut smt, &mut ret, bp_val.wrapping_sub(20), 4);
        let norm_ok = format!(
            "(and (= {sign_w} (ite (= sxor #b1) #x8000 #x0000))
                  (= {} ((_ zero_extend 5) a_exp))
                  (= {} ((_ zero_extend 5) b_exp))
                  (= {a_sig} (concat (_ bv0 11) #b1 a_frac))
                  (= {b_sig} (concat (_ bv0 11) #b1 b_frac)))",
            ret.regs[REG_CX].smt(),
            ret.regs[REG_SI].smt(),
        );
        let sub_ok = format!(
            "(and (= {} {}) (= {} {}) (= {sign_w} (ite (= sxor #b1) #x8000 #x0000))
                  (=> (= a_exp (_ bv0 11)) (and (= {} #x0001) (= {a_sig} (concat (_ bv0 12) a_frac))))
                  (=> (and (not (= a_exp (_ bv0 11))) (= b_exp (_ bv0 11))) (and (= {} #x0001) (= {b_sig} (concat (_ bv0 12) b_frac)))))",
            ret.regs[REG_SP].smt(),
            bv_lit((bp_val - locals) as u128, 16),
            ret.regs[REG_BP].smt(),
            bv_lit(bp_val as u128, 16),
            ret.regs[REG_CX].smt(),
            ret.regs[REG_SI].smt(),
        );
        let prop = format!(
            "(and (not {}) (not {}) {} (ite is_special {early_ok} (ite both_normal {norm_ok} {sub_ok})))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "__r16_f64_mul/specials_and_extract_all_2p128",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Part 2: Subnormal normalization loops `a_sub_lp` and `b_sub_lp`!
    for (tag, lp_lbl, end_lbl, base_off, exp_reg) in [
        ("a_sub_lp", "a_sub_lp", "a_norm", -12i16, REG_CX),
        ("b_sub_lp", "b_sub_lp", "b_norm", -20i16, REG_SI),
    ] {
        let lp_pc = lbl(lp_lbl);
        let end_pc = lbl(end_lbl);
        let branch_pc = if code[end_pc - 2] == 0x74 {
            end_pc - 2
        } else {
            end_pc - 5
        };
        let mut step_code = code[..branch_pc].to_vec();
        step_code.push(0xCB);

        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
        smt.declare_bv("sig_k", 53);
        smt.declare_bv("exp_k", 16);
        smt.assert("(= ((_ extract 52 52) sig_k) #b0)");
        smt.assert("(not (= sig_k (_ bv0 53)))");
        smt.define_bv("s64", 64, "((_ zero_extend 11) sig_k)");
        write_words(
            &mut smt,
            &mut st,
            bp_val.wrapping_add(base_off as u16),
            "s64",
            4,
        );
        st.regs[exp_reg] = Bv16::Sym("exp_k".into());

        let sum = execute_function(&mut smt, &ExecConfig::new(&step_code, lp_pc), st)?;
        let mut ret = sum
            .returned
            .ok_or_else(|| format!("f64_mul/{tag} had no return"))?;
        let out_sig = read_words(&mut smt, &mut ret, bp_val.wrapping_add(base_off as u16), 4);
        smt.define_bv("sig_n", 53, "(bvshl sig_k (_ bv1 53))");
        let prop = format!(
            "(and (not {}) (not {}) {} (= {out_sig} ((_ zero_extend 11) sig_n))
                  (= {} (bvsub exp_k #x0001)) (= {} (= ((_ extract 52 52) sig_n) #b0)))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
            ret.regs[exp_reg].smt(),
            ret.flags.zf.smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            &format!("__r16_f64_mul/{tag}_inductive"),
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Part 3: Hardware 4×4 (16-`MUL`) 53×53→106 schoolbook product block + `exp = cx + si - 1023`!
    //         Decomposed into its exact 4 outer rows (`i = 0..4`, each starting at `mov si, [bp-12+2i]`)
    //         so each 4-MUL row proves exact accumulation in ~150ms on BOTH Z3 + CVC5!
    let p_test_pc = {
        let b_norm = lbl("b_norm");
        let p_shl1 = lbl("p_shl1");
        let pat = [0x8Bu8, 0x4E, 0xFC, 0xF7, 0x46, 0xEA, 0x00, 0x02];
        code[b_norm..p_shl1]
            .windows(pat.len())
            .position(|w| w == pat)
            .map(|p| b_norm + p)
            .ok_or("f64_mul: could not locate post-MUL normalize header")?
    };
    {
        let b_norm = lbl("b_norm");
        let mut row_starts = Vec::with_capacity(4);
        let mut scan = b_norm;
        for i in 0..4usize {
            let pat = [0x8Bu8, 0x76, ((-12i16 + (i as i16) * 2) as i8) as u8]; // mov si, [bp-12+2i]
            let found = code[scan..p_test_pc]
                .windows(3)
                .position(|w| w == pat)
                .map(|p| scan + p)
                .ok_or_else(|| format!("f64_mul: missing outer row {i} header"))?;
            row_starts.push(found);
            scan = found + 3;
        }

        // 3a: Exponent computation `[b_norm .. row_starts[0])` (`exp = a_exp + b_exp - 1023`)
        {
            let patched = patch_retf(code, row_starts[0]);
            let mut smt = SmtBuilder::new("QF_BV");
            let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
            smt.declare_bv("a_exp", 16);
            smt.declare_bv("b_exp", 16);
            st.regs[REG_CX] = Bv16::Sym("a_exp".into());
            st.regs[REG_SI] = Bv16::Sym("b_exp".into());
            let sum = execute_function(&mut smt, &ExecConfig::new(&patched, b_norm), st)?;
            let mut ret = sum.returned.ok_or("f64_mul exp header had no return")?;
            let ss = ret.segs[SEG_SS].clone();
            let exp_out = ret
                .mem
                .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(4)))
                .smt();
            smt.assert(&format!(
                "(not (= {exp_out} (bvsub (bvadd a_exp b_exp) #x03ff)))"
            ));
            certs.push(prove_unsat(
                "__r16_f64_mul/exp_compute",
                smt.as_str(),
                solver,
                30_000,
            )?);
        }

        // 3b: Each outer row `i in 0..4` (4 hardware 16×16 MULs + exact 112-bit accumulation!)
        for i in 0..4usize {
            let row_start = row_starts[i];
            let row_end = if i + 1 < 4 {
                row_starts[i + 1]
            } else {
                p_test_pc
            };
            let patched = patch_retf(code, row_end);
            let mut smt = SmtBuilder::new("QF_BV");
            let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
            smt.declare_bv("a_sig", 53);
            smt.declare_bv("b_sig", 53);
            smt.declare_bv("p_in", 112);
            smt.assert("(= ((_ extract 52 52) a_sig) #b1)");
            smt.assert("(= ((_ extract 52 52) b_sig) #b1)");
            // Exact inductive invariant entering row `i`:
            // - i == 0: P is uninitialized (written from scratch by row 0)
            // - i == 1: P < 2^69 (so p[5]=p[6]=0, P[0..5] = a0*b)
            // - i == 2: P < 2^85 (so p[6]=0, P[0..6] = (a0 + 2^16*a1)*b)
            // - i == 3: P < 2^101 (so P + 2^48*a3*b < 2^106 < 2^112!)
            match i {
                0 => {}
                1 => smt.assert("(bvult p_in (_ bv590295810358705651712 112))"), // 2^69
                2 => smt.assert("(bvult p_in (_ bv38685626227668133590597632 112))"), // 2^85
                3 => smt.assert("(bvult p_in (_ bv2535301200456458802993406410752 112))"), // 2^101
                _ => unreachable!(),
            }
            smt.define_bv("a64", 64, "((_ zero_extend 11) a_sig)");
            smt.define_bv("b64", 64, "((_ zero_extend 11) b_sig)");
            write_words(&mut smt, &mut st, bp_val.wrapping_sub(12), "a64", 4);
            write_words(&mut smt, &mut st, bp_val.wrapping_sub(20), "b64", 4);
            write_words(&mut smt, &mut st, bp_val.wrapping_sub(34), "p_in", 7);

            let mut cfg = ExecConfig::new(&patched, row_start);
            cfg.abstract_mul16 = true;
            let sum = execute_function(&mut smt, &cfg, st)?;
            let mut ret = sum
                .returned
                .ok_or_else(|| format!("f64_mul row {i} had no return"))?;
            if sum.mul16_log.len() != 4 {
                return Err(format!(
                    "f64_mul row {i} expected 4 MULs, got {}",
                    sum.mul16_log.len()
                ));
            }
            let nwords_out = (5 + i).min(7);
            let p_out_live = read_words(&mut smt, &mut ret, bp_val.wrapping_sub(34), nwords_out);

            let mut ops_checks = Vec::new();
            let mut row_sum = bv_lit(0, 112);
            let ai = format!("((_ extract {} {}) a64)", i * 16 + 15, i * 16);
            for (j, ev) in sum.mul16_log.iter().enumerate().take(4) {
                let bj = format!("((_ extract {} {}) b64)", j * 16 + 15, j * 16);
                ops_checks.push(format!(
                    "(= {} {ai}) (= {} {bj})",
                    ev.ax_in.smt(),
                    ev.src_in.smt()
                ));
                let max_p: u64 = match (i == 3, j == 3) {
                    (false, false) => 0xFFFFu64 * 0xFFFFu64,
                    (true, false) | (false, true) => 0x001Fu64 * 0xFFFFu64,
                    (true, true) => 0x001Fu64 * 0x001Fu64,
                };
                smt.assert(&format!(
                    "(bvule {} {})",
                    ev.prod_sym,
                    bv_lit(max_p as u128, 32)
                ));
                let shift = ((i + j) * 16) as u128;
                let term = format!(
                    "(bvshl ((_ zero_extend 80) {}) {})",
                    ev.prod_sym,
                    bv_lit(shift, 112)
                );
                row_sum = format!("(bvadd {row_sum} {term})");
            }
            let spec_full = if i == 0 {
                row_sum
            } else {
                format!("(bvadd p_in {row_sum})")
            };
            smt.define_bv("spec_p112", 112, &spec_full);
            let out_bits = (nwords_out * 16) as u32;
            let p_out_112 = if out_bits < 112 {
                format!("((_ zero_extend {}) {p_out_live})", 112 - out_bits)
            } else {
                p_out_live
            };
            let prop = format!(
                "(and (not {}) (not {}) {} (and {}) (= {p_out_112} spec_p112))",
                sum.aborted.smt(),
                sum.trapped.smt(),
                ret.path_cond.smt(),
                ops_checks.join(" "),
            );
            smt.assert(&format!("(not {prop})"));
            certs.push(prove_unsat(
                &format!("__r16_f64_mul/hw_4mul_row_{i}"),
                smt.as_str(),
                solver,
                30_000,
            )?);
        }
    }

    // Part 4: Normalize 106-bit P + collapse `p1|p0` sticky + `p_shr5` inductive step + subnormal dispatch!
    {
        let p_shr5 = lbl("p_shr5");
        let do_sub_sh = lbl("do_sub_sh");
        let do_pack = lbl("do_pack");

        // 4a: `[p_test_pc .. p_shr5)` — normalize P so bit 105 == 1, collapse `p1|p0` sticky into `BX`, `CX = 5`, `[bp-4] = en`!
        {
            let patched = patch_retf(code, p_shr5);
            let mut smt = SmtBuilder::new("QF_BV");
            let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
            smt.declare_bv("p106", 106);
            smt.declare_bv("exp_in", 16);
            smt.assert(
                "(or (= ((_ extract 105 105) p106) #b1) (= ((_ extract 104 104) p106) #b1))",
            );
            smt.assert("(and (bvsge exp_in #xfb9b) (bvsle exp_in #x0bfd))");

            let ss = st.segs[SEG_SS].clone();
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(bp_val.wrapping_sub(4)),
                &Bv16::Sym("exp_in".into()),
            );
            smt.define_bv("p112_i", 112, "((_ zero_extend 6) p106)");
            write_words(&mut smt, &mut st, bp_val.wrapping_sub(34), "p112_i", 7);

            let sum = execute_function(&mut smt, &ExecConfig::new(&patched, p_test_pc), st)?;
            let mut ret = sum.returned.ok_or("f64_mul norm+p01 had no return")?;
            let top64 = read_words(&mut smt, &mut ret, bp_val.wrapping_sub(28), 4);
            let exp_saved = ret
                .mem
                .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(4)))
                .smt();

            smt.define_bool("hi_set", "(= ((_ extract 105 105) p106) #b1)");
            smt.define_bv("pn", 106, "(ite hi_set p106 (bvshl p106 (_ bv1 106)))");
            smt.define_bv("en", 16, "(ite hi_set (bvadd exp_in #x0001) exp_in)");
            smt.define_bv(
                "spec_top64",
                64,
                "((_ zero_extend 6) ((_ extract 105 48) pn))",
            );
            smt.define_bv(
                "spec_bx",
                16,
                "(bvor ((_ extract 47 32) pn) (ite (= ((_ extract 31 0) pn) (_ bv0 32)) #x0000 #x0001))",
            );
            let prop = format!(
                "(and (not {}) (not {}) {} (= {top64} spec_top64) (= {} spec_bx) (= {exp_saved} en) (= {} #x0005))",
                sum.aborted.smt(),
                sum.trapped.smt(),
                ret.path_cond.smt(),
                ret.regs[REG_BX].smt(),
                ret.regs[REG_CX].smt(),
            );
            smt.assert(&format!("(not {prop})"));
            certs.push(prove_unsat(
                "__r16_f64_mul/norm_p_and_p01_sticky",
                smt.as_str(),
                solver,
                30_000,
            )?);
        }

        // Locate `mov cx, [bp-4]` (`8B 4E FC`) right after `p_shr5` loop back-edge!
        let after_shr5 = code[p_shr5..do_sub_sh]
            .windows(3)
            .position(|w| w == [0x8B, 0x4E, 0xFC])
            .map(|p| p_shr5 + p)
            .ok_or("f64_mul: missing `mov cx, [bp-4]` after p_shr5")?;

        // 4b: `p_shr5` 1-bit sticky shift inductive step (`[p_shr5 .. dec cx]`)!
        {
            let dec_cx_pc =
                verify_dec_cx_loop_backedge(code, p_shr5, after_shr5, "f64_mul/p_shr5")?;
            let mut step_code = code[..dec_cx_pc].to_vec();
            step_code.push(0x49);
            step_code.push(0xCB);
            let mut smt = SmtBuilder::new("QF_BV");
            let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
            smt.declare_bv("sig_k", 64);
            smt.declare_bv("bx_k", 16);
            smt.declare_bv("cx_k", 16);
            smt.assert("(bvugt cx_k #x0000)");
            write_words(&mut smt, &mut st, bp_val.wrapping_sub(28), "sig_k", 4);
            st.regs[REG_BX] = Bv16::Sym("bx_k".into());
            st.regs[REG_CX] = Bv16::Sym("cx_k".into());

            let sum = execute_function(&mut smt, &ExecConfig::new(&step_code, p_shr5), st)?;
            let mut ret = sum.returned.ok_or("f64_mul p_shr5 had no return")?;
            let sig_n = read_words(&mut smt, &mut ret, bp_val.wrapping_sub(28), 4);
            smt.define_bv("sh80", 80, "(bvlshr (concat sig_k bx_k) (_ bv1 80))");
            smt.define_bv(
                "spec_bx",
                16,
                "(bvor ((_ extract 15 0) sh80) (ite (= ((_ extract 0 0) bx_k) #b1) #x0001 #x0000))",
            );
            let prop = format!(
                "(and (not {}) (not {}) {} (= {sig_n} ((_ extract 79 16) sh80)) (= {} spec_bx) (= {} (bvsub cx_k #x0001)) (= {} (= (bvsub cx_k #x0001) #x0000)))",
                sum.aborted.smt(),
                sum.trapped.smt(),
                ret.path_cond.smt(),
                ret.regs[REG_BX].smt(),
                ret.regs[REG_CX].smt(),
                ret.flags.zf.smt(),
            );
            smt.assert(&format!("(not {prop})"));
            certs.push(prove_unsat(
                "__r16_f64_mul/p_shr5_inductive",
                smt.as_str(),
                solver,
                30_000,
            )?);
        }

        // 4c: Subnormal dispatch `[after_shr5 .. do_sub_sh / do_pack]` (`exp > 0`, `1-exp >= 54 -> ±0`, else `do_sub_sh`)!
        {
            let mut d_code = code.clone();
            d_code[do_sub_sh] = 0xCB;
            d_code[do_pack] = 0xCB;
            let mut smt = SmtBuilder::new("QF_BV");
            let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
            smt.declare_bv("exp_in", 16);
            smt.declare_bv("sign_bit", 1);
            smt.define_bv("sign_w", 16, "(ite (= sign_bit #b1) #x8000 #x0000)");
            smt.assert("(and (bvsge exp_in #xfb9b) (bvsle exp_in #x0bfe))");
            let ss = st.segs[SEG_SS].clone();
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(bp_val + 6),
                &Bv16::Const(sret_ptr),
            );
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(bp_val.wrapping_sub(2)),
                &Bv16::Sym("sign_w".into()),
            );
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(bp_val.wrapping_sub(4)),
                &Bv16::Sym("exp_in".into()),
            );

            let sum = execute_function(&mut smt, &ExecConfig::new(&d_code, after_shr5), st)?;
            let mut ret = sum.returned.ok_or("f64_mul sub dispatch had no return")?;
            let sret_out = read_words(&mut smt, &mut ret, sret_ptr, 4);
            smt.define_bv("sh_amt", 16, "(bvsub #x0001 exp_in)");
            smt.define_bool("is_norm", "(bvsgt exp_in #x0000)");
            smt.define_bool("is_uflow", "(and (not is_norm) (bvsge sh_amt #x0036))");
            let prop = format!(
                "(and (not {}) (not {}) {}
                      (=> is_norm (and (= {} exp_in) (= {} {})))
                      (=> is_uflow (and (= {sret_out} (concat sign_w (_ bv0 48))) (= {} {}) (= {} bp0)))
                      (=> (and (not is_norm) (not is_uflow)) (and (= {} sh_amt) (= {} {}))))",
                sum.aborted.smt(),
                sum.trapped.smt(),
                ret.path_cond.smt(),
                ret.regs[REG_CX].smt(),
                ret.regs[REG_SP].smt(),
                bv_lit((bp_val - locals) as u128, 16),
                ret.regs[REG_SP].smt(),
                bv_lit(sp0 as u128, 16),
                ret.regs[REG_BP].smt(),
                ret.regs[REG_CX].smt(),
                ret.regs[REG_SP].smt(),
                bv_lit((bp_val - locals) as u128, 16),
            );
            smt.assert(&format!("(not {prop})"));
            certs.push(prove_unsat(
                "__r16_f64_mul/subnormal_dispatch",
                smt.as_str(),
                solver,
                30_000,
            )?);
        }
    }

    certs.extend(prove_f64_shift_right_sticky_inductive(
        seg,
        &format!("{name}/sub"),
        bp_val,
        locals,
        -28,
        "__r16_f64_mul/subnormal_shift",
        solver,
    )?);

    certs.push(prove_f64_round_pack_ret(
        code,
        lbl("do_pack"),
        sp0,
        bp_val,
        locals,
        -28,
        -2,
        "__r16_f64_mul/round_pack_rne",
        solver,
    )?);

    Ok(certs)
}

// ============================================================================
// 7. Complete Compositional Machine-Code Proof for `__r16_f64_div` (Z3 + CVC5!)
// ============================================================================

pub fn verify_f64_div_compositional(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();
    let em = emit_live_softfloat(SoftFloatHelper::F64Div)?;
    let seg = &em.seg;
    let code = &seg.bytes;
    let name = SoftFloatHelper::F64Div.symbol();
    let lbl = |t: &str| seg.label_offset(&format!("{name}/{t}"));

    let sp0: u16 = 0x8000;
    let bp_val: u16 = sp0 - 2;
    let locals: u16 = 28;
    let sret_ptr: u16 = 0x4000;

    // Part 1: ALL `NaN / ±Inf / ±0.0 / 0/0 / Inf/Inf / x/0 / x/Inf` special cases across 2^128 inputs!
    {
        let mut p1_code = code.clone();
        p1_code[lbl("a_sub_lp")] = 0xCB;
        p1_code[lbl("b_sub_lp")] = 0xCB;
        p1_code[lbl("b_norm")] = 0xCB;

        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_sf_state(&mut smt, sp0);
        smt.declare_bv("a", 64);
        smt.declare_bv("b", 64);
        let ss = st.segs[SEG_SS].clone();
        st.mem
            .write_u16(&mut smt, &ss, &Bv16::Const(sp0 + 4), &Bv16::Const(sret_ptr));
        write_words(&mut smt, &mut st, sp0 + 6, "b", 4);
        write_words(&mut smt, &mut st, sp0 + 14, "a", 4);

        let sum = execute_function(&mut smt, &ExecConfig::new(&p1_code, em.entry_pc), st)?;
        let mut ret = sum.returned.ok_or("__r16_f64_div/specials had no return")?;
        let sret_val = read_words(&mut smt, &mut ret, sret_ptr, 4);

        smt.define_bv(
            "sxor",
            1,
            "(bvxor ((_ extract 63 63) a) ((_ extract 63 63) b))",
        );
        smt.define_bv("a_exp", 11, "((_ extract 62 52) a)");
        smt.define_bv("b_exp", 11, "((_ extract 62 52) b)");
        smt.define_bv("a_frac", 52, "((_ extract 51 0) a)");
        smt.define_bv("b_frac", 52, "((_ extract 51 0) b)");
        smt.define_bool(
            "a_nan",
            "(and (= a_exp (_ bv2047 11)) (not (= a_frac (_ bv0 52))))",
        );
        smt.define_bool(
            "b_nan",
            "(and (= b_exp (_ bv2047 11)) (not (= b_frac (_ bv0 52))))",
        );
        smt.define_bool(
            "a_inf",
            "(and (= a_exp (_ bv2047 11)) (= a_frac (_ bv0 52)))",
        );
        smt.define_bool(
            "b_inf",
            "(and (= b_exp (_ bv2047 11)) (= b_frac (_ bv0 52)))",
        );
        smt.define_bool("a_zero", "(= ((_ extract 62 0) a) (_ bv0 63))");
        smt.define_bool("b_zero", "(= ((_ extract 62 0) b) (_ bv0 63))");
        smt.define_bool(
            "is_special",
            "(or (= a_exp (_ bv2047 11)) (= b_exp (_ bv2047 11)) a_zero b_zero)",
        );
        smt.define_bool(
            "both_normal",
            "(and (not is_special) (not (= a_exp (_ bv0 11))) (not (= b_exp (_ bv0 11))))",
        );
        smt.define_bv(
            "spec_special",
            64,
            "(ite (or a_nan b_nan (and a_inf b_inf) (and a_zero b_zero)) #x7ff8000000000000
             (ite (or a_inf b_zero) (concat sxor (_ bv2047 11) (_ bv0 52))
                  (concat sxor (_ bv0 63))))",
        );

        let early_ok = format!(
            "(and (= {} {}) (= {} bp0) (= {sret_val} spec_special))",
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
            ret.regs[REG_BP].smt(),
        );
        let sign_w = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(2)))
            .smt();
        let a_sig = read_words(&mut smt, &mut ret, bp_val.wrapping_sub(12), 4);
        let b_sig = read_words(&mut smt, &mut ret, bp_val.wrapping_sub(20), 4);
        let norm_ok = format!(
            "(and (= {sign_w} (ite (= sxor #b1) #x8000 #x0000))
                  (= {} ((_ zero_extend 5) a_exp))
                  (= {} ((_ zero_extend 5) b_exp))
                  (= {a_sig} (concat (_ bv0 11) #b1 a_frac))
                  (= {b_sig} (concat (_ bv0 11) #b1 b_frac)))",
            ret.regs[REG_CX].smt(),
            ret.regs[REG_SI].smt(),
        );
        let sub_ok = format!(
            "(and (= {} {}) (= {} {}) (= {sign_w} (ite (= sxor #b1) #x8000 #x0000))
                  (=> (= a_exp (_ bv0 11)) (= {} #x0001))
                  (=> (and (not (= a_exp (_ bv0 11))) (= b_exp (_ bv0 11))) (= {} #x0001)))",
            ret.regs[REG_SP].smt(),
            bv_lit((bp_val - locals) as u128, 16),
            ret.regs[REG_BP].smt(),
            bv_lit(bp_val as u128, 16),
            ret.regs[REG_CX].smt(),
            ret.regs[REG_SI].smt(),
        );
        let prop = format!(
            "(and (not {}) (not {}) {} (ite is_special {early_ok} (ite both_normal {norm_ok} {sub_ok})))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "__r16_f64_div/specials_and_extract_all_2p128",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Part 2: Pre-alignment (`b_norm .. div_lp`) proving `b_sig <= rem < 2 * b_sig`, `q = 0`, `CX = 53`!
    {
        let div_lp = lbl("div_lp");
        let patched = patch_retf(code, div_lp);
        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
        smt.declare_bv("a_sig", 53);
        smt.declare_bv("b_sig", 53);
        smt.declare_bv("a_exp", 16);
        smt.declare_bv("b_exp", 16);
        smt.assert("(= ((_ extract 52 52) a_sig) #b1)");
        smt.assert("(= ((_ extract 52 52) b_sig) #b1)");
        smt.define_bv("a64", 64, "((_ zero_extend 11) a_sig)");
        smt.define_bv("b64", 64, "((_ zero_extend 11) b_sig)");
        write_words(&mut smt, &mut st, bp_val.wrapping_sub(12), "a64", 4);
        write_words(&mut smt, &mut st, bp_val.wrapping_sub(20), "b64", 4);
        st.regs[REG_CX] = Bv16::Sym("a_exp".into());
        st.regs[REG_SI] = Bv16::Sym("b_exp".into());

        let sum = execute_function(&mut smt, &ExecConfig::new(&patched, lbl("b_norm")), st)?;
        let mut ret = sum.returned.ok_or("f64_div pre-align had no return")?;
        let rem_out = read_words(&mut smt, &mut ret, bp_val.wrapping_sub(12), 4);
        let q_out = read_words(&mut smt, &mut ret, bp_val.wrapping_sub(28), 4);
        let ss = ret.segs[SEG_SS].clone();
        let exp_out = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val.wrapping_sub(4)))
            .smt();

        smt.define_bool("lt", "(bvult a_sig b_sig)");
        smt.define_bv("spec_rem", 64, "(ite lt (bvshl a64 (_ bv1 64)) a64)");
        smt.define_bv("base_exp", 16, "(bvadd (bvsub a_exp b_exp) #x03ff)");
        smt.define_bv("spec_exp", 16, "(ite lt (bvsub base_exp #x0001) base_exp)");
        let prop = format!(
            "(and (not {}) (not {}) {} (= {rem_out} spec_rem) (= {exp_out} spec_exp)
                  (bvuge {rem_out} b64) (bvult {rem_out} (bvshl b64 (_ bv1 64)))
                  (= {q_out} (_ bv0 64)) (= {} #x0035))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
            ret.regs[REG_CX].smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "__r16_f64_div/pre_align_invariant",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Part 3: 53-iteration restoring binary long division loop inductive invariant!
    let after_div_lp = {
        let div_lp = lbl("div_lp");
        let r_skip = lbl("r_skip");
        let pos = code[div_lp..r_skip]
            .windows(2)
            .position(|w| w == [0x31, 0xDB])
            .map(|p| div_lp + p)
            .ok_or("f64_div: could not locate `xor bx, bx` after div_lp")?;
        let dec_cx_pc = verify_dec_cx_loop_backedge(code, div_lp, pos, "f64_div/div_lp")?;
        let mut step_code = code[..dec_cx_pc].to_vec();
        step_code.push(0x49);
        step_code.push(0xCB);

        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
        smt.declare_bv("b_sig", 53);
        smt.declare_bv("rem_k", 64);
        smt.declare_bv("q_k", 64);
        smt.declare_bv("cx_k", 16);
        smt.assert("(= ((_ extract 52 52) b_sig) #b1)");
        smt.define_bv("b64", 64, "((_ zero_extend 11) b_sig)");
        smt.assert("(bvult rem_k (bvshl b64 (_ bv1 64)))");
        smt.assert("(bvult q_k #x0010000000000000)"); // q_k < 2^52
        smt.assert("(bvugt cx_k #x0000)");
        write_words(&mut smt, &mut st, bp_val.wrapping_sub(12), "rem_k", 4);
        write_words(&mut smt, &mut st, bp_val.wrapping_sub(20), "b64", 4);
        write_words(&mut smt, &mut st, bp_val.wrapping_sub(28), "q_k", 4);
        st.regs[REG_CX] = Bv16::Sym("cx_k".into());

        let sum = execute_function(&mut smt, &ExecConfig::new(&step_code, div_lp), st)?;
        let mut ret = sum.returned.ok_or("f64_div div_lp had no return")?;
        let rem_n = read_words(&mut smt, &mut ret, bp_val.wrapping_sub(12), 4);
        let q_n = read_words(&mut smt, &mut ret, bp_val.wrapping_sub(28), 4);

        smt.define_bool("ge", "(bvuge rem_k b64)");
        smt.define_bv(
            "spec_q",
            64,
            "(bvor (bvshl q_k (_ bv1 64)) (ite ge (_ bv1 64) (_ bv0 64)))",
        );
        smt.define_bv(
            "spec_rem",
            64,
            "(bvshl (ite ge (bvsub rem_k b64) rem_k) (_ bv1 64))",
        );
        let prop = format!(
            "(and (not {}) (not {}) {} (= {q_n} spec_q) (= {rem_n} spec_rem)
                  (bvult {rem_n} (bvshl b64 (_ bv1 64)))
                  (= {} (bvsub cx_k #x0001)) (= {} (= (bvsub cx_k #x0001) #x0000)))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
            ret.regs[REG_CX].smt(),
            ret.flags.zf.smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "__r16_f64_div/div_loop_inductive",
            smt.as_str(),
            solver,
            30_000,
        )?);
        pos
    };

    // Part 4: Step 54 round+sticky + subnormal dispatch + `subnormal_shift` + `round_pack_rne`!
    {
        let mut p4_code = code.clone();
        p4_code[lbl("do_sub_sh")] = 0xCB;
        p4_code[lbl("do_pack")] = 0xCB;

        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_mid_state(&mut smt, bp_val - locals, bp_val);
        smt.declare_bv("b_sig", 53);
        smt.declare_bv("rem53", 64);
        smt.declare_bv("q53", 53);
        smt.declare_bv("exp_in", 16);
        smt.declare_bv("sign_bit", 1);
        smt.define_bv("sign_w", 16, "(ite (= sign_bit #b1) #x8000 #x0000)");
        smt.assert("(= ((_ extract 52 52) b_sig) #b1)");
        smt.assert("(= ((_ extract 52 52) q53) #b1)");
        smt.define_bv("b64", 64, "((_ zero_extend 11) b_sig)");
        smt.define_bv("q64", 64, "((_ zero_extend 11) q53)");
        smt.assert("(bvult rem53 (bvshl b64 (_ bv1 64)))");
        smt.assert("(and (bvsge exp_in #xfb80) (bvsle exp_in #x0c50))");

        let ss = st.segs[SEG_SS].clone();
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val + 6),
            &Bv16::Const(sret_ptr),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(2)),
            &Bv16::Sym("sign_w".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val.wrapping_sub(4)),
            &Bv16::Sym("exp_in".into()),
        );
        write_words(&mut smt, &mut st, bp_val.wrapping_sub(12), "rem53", 4);
        write_words(&mut smt, &mut st, bp_val.wrapping_sub(20), "b64", 4);
        write_words(&mut smt, &mut st, bp_val.wrapping_sub(28), "q64", 4);

        let sum = execute_function(&mut smt, &ExecConfig::new(&p4_code, after_div_lp), st)?;
        let mut ret = sum.returned.ok_or("f64_div step54 had no return")?;
        let q_out = read_words(&mut smt, &mut ret, bp_val.wrapping_sub(28), 4);
        let sret_out = read_words(&mut smt, &mut ret, sret_ptr, 4);

        smt.define_bool("ge", "(bvuge rem53 b64)");
        smt.define_bv("rem_f", 64, "(ite ge (bvsub rem53 b64) rem53)");
        smt.define_bv(
            "spec_bx",
            16,
            "(bvor (ite ge #x8000 #x0000) (ite (= rem_f (_ bv0 64)) #x0000 #x0001))",
        );
        smt.define_bv("sh_amt", 16, "(bvsub #x0001 exp_in)");
        smt.define_bool("is_norm", "(bvsgt exp_in #x0000)");
        smt.define_bool("is_uflow", "(and (not is_norm) (bvsge sh_amt #x0036))");
        let prop = format!(
            "(and (not {}) (not {}) {}
                  (=> is_norm (and (= {q_out} q64) (= {} spec_bx) (= {} exp_in)))
                  (=> is_uflow (and (= {sret_out} (concat sign_w (_ bv0 48))) (= {} {}) (= {} bp0)))
                  (=> (and (not is_norm) (not is_uflow)) (and (= {q_out} q64) (= {} spec_bx) (= {} sh_amt))))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
            ret.regs[REG_BX].smt(),
            ret.regs[REG_CX].smt(),
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
            ret.regs[REG_BP].smt(),
            ret.regs[REG_BX].smt(),
            ret.regs[REG_CX].smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "__r16_f64_div/step54_round_sticky_and_sub_dispatch",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    certs.extend(prove_f64_shift_right_sticky_inductive(
        seg,
        &format!("{name}/sub"),
        bp_val,
        locals,
        -28,
        "__r16_f64_div/subnormal_shift",
        solver,
    )?);

    certs.push(prove_f64_round_pack_ret(
        code,
        lbl("do_pack"),
        sp0,
        bp_val,
        locals,
        -28,
        -2,
        "__r16_f64_div/round_pack_rne",
        solver,
    )?);

    Ok(certs)
}

/// Phase H: Formally verify LIVE `backend/src/softfloat.rs::emit_all_with_x87(..., true, ...)`!
///
/// 1. **Zero-x87 Safety on Bare 8086 (`HAS_X87 == 0`)**:
///    Emits ALL 10 x87-dispatched helpers (`F32Add/Sub/Mul/Div/Sqrt`, `F64Add/Sub/Mul/Div/Sqrt`)
///    via LIVE `emit_all_with_x87` and symbolically executes EVERY entry prologue with
///    `DGROUP:[0x0022] == 0` under `x87_present: None` (strictly rejecting ANY executed `9B` or
///    `D8..DF` byte!). Proves 10/10 helpers execute **0** x87/WAIT opcodes and jump straight to
///    their exact pure-8086 `.soft` / `sqrtf` / `sqrt` target with stack args & ABI intact!
/// 2. **Exception-Masked Control Words & Exact Double-Rounding Elimination (`QF_BVFP` + `QF_BV`)**:
///    Proves on BOTH Z3 5.5.0 and CVC5 1.5.0 (`UNSAT`) that:
///    - `X87_CW_F32_RNE (0x007F)`, `X87_CW_F64_RNE (0x027F)`, and `X87_CW_DEFAULT (0x037F)` all
///      select RNE (`RC = 00`) and mask ALL 6 hardware exceptions (`IM..PM = 0x3F`, zero IRQ13/NMI!),
///    - The post-`FSTP` range guards (`0x0080 < |r_hi| < 0x7F80` for `f32` mul/div, `0x0080 <= |r_hi| < 0x7F80`
///      for `f32` add/sub, `0x0010 < |r_hi| < 0x7FF0` for `f64` mul/div, `0x0010 <= |r_hi| < 0x7FF0`
///      for `f64` add/sub) exclude 100% of zero, subnormal, `min_normal` double-rounding boundary,
///      overflow/`Inf`, and `NaN` results, routing them to the proved pure-8086 softfloat path!
///    - The pre-`FSQRT` unsigned range guards (`0x0080 <= a_hi < 0x7F80` / `0x0010 <= a3 < 0x7FF0`)
///      accept **if and only if** `a` is strictly positive, normal, and finite (`+min_normal <= a <= +MAX`),
///      for which `sqrt(a)` is strictly normal finite (never subnormal, overflow, NaN, or `-0.0`)!
pub fn verify_x87_fast_path_dispatch_and_double_rounding_safety(
    solver: SolverKind,
) -> Result<ProofCert, String> {
    assert_eq!(live_softfloat::DGROUP_HAS_X87_OFFSET, 0x0022);
    assert_eq!(live_softfloat::X87_CW_F32_RNE, 0x007F);
    assert_eq!(live_softfloat::X87_CW_F64_RNE, 0x027F);
    assert_eq!(live_softfloat::X87_CW_DEFAULT, 0x037F);

    // 1. Live `x86_sym` zero-x87 dispatch check (`HAS_X87 == 0`) across ALL 10 x87-enabled helpers!
    let x87_helpers = [
        (SoftFloatHelper::F32Add, "__r16_f32_add/x87_soft"),
        (SoftFloatHelper::F32Sub, "__r16_f32_add/x87_soft"),
        (SoftFloatHelper::F32Mul, "__r16_f32_mul/x87_soft"),
        (SoftFloatHelper::F32Div, "__r16_f32_div/x87_soft"),
        (SoftFloatHelper::F32Sqrt, "__r16_f32_sqrt/soft"),
        (SoftFloatHelper::F64Add, "__r16_f64_add/x87_soft"),
        (SoftFloatHelper::F64Sub, "__r16_f64_add/x87_soft"),
        (SoftFloatHelper::F64Mul, "__r16_f64_mul/x87_soft"),
        (SoftFloatHelper::F64Div, "__r16_f64_div/x87_soft"),
        (SoftFloatHelper::F64Sqrt, "__r16_f64_sqrt/soft"),
    ];
    for &(helper, soft_lbl) in &x87_helpers {
        let mut seg = Segment::default();
        let mut set = BTreeSet::new();
        set.insert(helper);
        live_softfloat::emit_all_with_x87(&set, &mut seg, true, Some("sqrtf"), Some("sqrt"));
        seg.relax_branches()?;
        let entry_pc = seg
            .publics
            .iter()
            .find(|(n, _)| n == helper.symbol())
            .map(|(_, o)| *o)
            .ok_or_else(|| format!("x87 helper {} missing public", helper.symbol()))?;
        let soft_pc = seg.label_offset(soft_lbl);
        // Patch a `RETF` sentinel right at `soft_pc` and execute from `entry_pc` with `HAS_X87 = 0`
        // and `x87_present: None` (so ANY executed `9B` or `D8..DF` byte immediately fails!).
        let mut code = seg.bytes.clone();
        code[soft_pc] = 0xCB;
        let mut smt = SmtBuilder::new("QF_BV");
        let sp0: u16 = 0x8000;
        let mut st = make_sf_state(&mut smt, sp0);
        let ss = st.segs[SEG_SS].clone();
        // Set `DGROUP:[0x0022] = 0` (`HAS_X87 == 0`!)
        st.mem.write_u8(
            &mut smt,
            &ss,
            &Bv16::Const(0x0022),
            crate::x86_sym::Bv8::Const(0),
        );
        // Seed stack arguments symbolically so `F32Sub`/`F64Sub` sign-flip prologue works on `Flat16Bv`
        for k in 0..12u16 {
            let sname = format!("arg_{k}");
            smt.declare_bv(&sname, 16);
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(sp0 + 4 + k * 2),
                &Bv16::Sym(sname),
            );
        }
        let cfg = ExecConfig::new(&code, entry_pc);
        let sum = execute_function(&mut smt, &cfg, st)?;
        let ret = sum.returned.ok_or_else(|| {
            format!(
                "{} with HAS_X87=0 did not reach {soft_lbl}",
                helper.symbol()
            )
        })?;
        if ret.path_cond != SymBool::Const(true) {
            return Err(format!(
                "{} with HAS_X87=0 had non-trivial path cond {:?}",
                helper.symbol(),
                ret.path_cond
            ));
        }
    }

    // 2. Dual-solver `QF_BVFP` proof of x87 CW bits, `mul`/`div`/`add`/`sub` double-rounding guard,
    //    and `FSQRT` positive-normal-finite characterization across ALL `2^32` (`f32`) & `2^64` (`f64`)!
    let mut smt = SmtBuilder::new("QF_BVFP");
    smt.declare_bv("f32_bits", 32);
    smt.declare_bv("f64_bits", 64);
    smt.define_bv("f32_hi", 16, "((_ extract 31 16) f32_bits)");
    smt.define_bv("f32_abs_hi", 16, "(bvand f32_hi #x7fff)");
    smt.define_bv("f32_exp", 8, "((_ extract 30 23) f32_bits)");
    smt.define_bv("f32_sign", 1, "((_ extract 31 31) f32_bits)");

    smt.define_bv("f64_hi", 16, "((_ extract 63 48) f64_bits)");
    smt.define_bv("f64_abs_hi", 16, "(bvand f64_hi #x7fff)");
    smt.define_bv("f64_exp", 11, "((_ extract 62 52) f64_bits)");
    smt.define_bv("f64_sign", 1, "((_ extract 63 63) f64_bits)");

    smt.line("(define-fun f32_val () Float32 ((_ to_fp 8 24) f32_bits))");
    smt.line("(define-fun f64_val () Float64 ((_ to_fp 11 53) f64_bits))");

    // Control-word masks (`0x007F`, `0x027F`, `0x037F`): RC=00 (bits 10..11), all 6 masks=1 (bits 0..5 = 0x3F)
    let cw_ok = "(and
      (= (bvand #x007f #x0c3f) #x003f) (= (bvand #x007f #x0300) #x0000)
      (= (bvand #x027f #x0c3f) #x003f) (= (bvand #x027f #x0300) #x0200)
      (= (bvand #x037f #x0c3f) #x003f) (= (bvand #x037f #x0300) #x0300)
    )";
    // `add`/`sub` guard (`0x0080 <= abs_hi < 0x7F80`) <=> normal finite (`1 <= exp <= 254`)
    // `mul`/`div` guard (`0x0080 < abs_hi < 0x7F80`) => strictly normal finite AND strictly above `min_normal`!
    // `sqrt` guard (`0x0080 <= hi < 0x7F80`) <=> positive normal finite (`sign == 0 && 1 <= exp <= 254`),
    // AND `fp.sqrt RNE f32_val` is strictly normal finite!
    let f32_add_ok =
        "(= (and (bvuge f32_abs_hi #x0080) (bvult f32_abs_hi #x7f80)) (fp.isNormal f32_val))";
    let f32_mul_ok = "(=> (and (bvugt f32_abs_hi #x0080) (bvult f32_abs_hi #x7f80))
                          (and (fp.isNormal f32_val) (not (= (bvand f32_bits #x7fffffff) #x00800000))))";
    let f32_sqrt_ok = "(and
      (= (and (bvuge f32_hi #x0080) (bvult f32_hi #x7f80)) (and (fp.isNormal f32_val) (fp.isPositive f32_val)))
      (=> (and (bvuge f32_hi #x0080) (bvult f32_hi #x7f80))
          (and (fp.isNormal (fp.sqrt RNE f32_val)) (fp.isPositive (fp.sqrt RNE f32_val)))))";

    let f64_add_ok =
        "(= (and (bvuge f64_abs_hi #x0010) (bvult f64_abs_hi #x7ff0)) (fp.isNormal f64_val))";
    let f64_mul_ok = "(=> (and (bvugt f64_abs_hi #x0010) (bvult f64_abs_hi #x7ff0))
                          (and (fp.isNormal f64_val) (not (= (bvand f64_bits #x7fffffffffffffff) #x0010000000000000))))";
    let f64_sqrt_ok = "(and
      (= (and (bvuge f64_hi #x0010) (bvult f64_hi #x7ff0)) (and (fp.isNormal f64_val) (fp.isPositive f64_val)))
      (=> (and (bvuge f64_hi #x0010) (bvult f64_hi #x7ff0))
          (and (fp.isNormal (fp.sqrt RNE f64_val)) (fp.isPositive (fp.sqrt RNE f64_val)))))";

    smt.assert(&format!("(not (and {cw_ok} {f32_add_ok} {f32_mul_ok} {f32_sqrt_ok} {f64_add_ok} {f64_mul_ok} {f64_sqrt_ok}))"));
    prove_unsat(
        "softfloat_phase_h_x87_cw_dispatch_and_double_rounding_safety",
        smt.as_str(),
        solver,
        60_000,
    )
}
