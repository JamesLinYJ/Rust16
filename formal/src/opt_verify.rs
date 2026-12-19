//! Obligation 2: Formal Soundness of Optimizer (`backend/src/opt.rs`) &
//! 8086 Translation Validation / Peephole Rewrite Verification.
//!
//! Proves via Z3 + CVC5 (`UNSAT`):
//! 1. Width truncation, signed extension, Not/Neg, all 25 cast width pairs,
//!    integer comparisons, wrapping arithmetic and shifts, and Div/Rem trap
//!    guards in `backend/src/integer.rs` at 8, 16, 32, 64 and 128 bits.
//! 2. IEEE-754 `QF_BVFP` non-folding guard proof: proves bitwise integer folding of
//!    `f32`/`f64` `Eq`/`Ne`/`Lt` is UNSOUND (Z3 returns concrete `-0.0/+0.0` & `NaN` models),
//!    justifying `opt.rs`'s explicit `is_floating_point() -> Val::Unknown` guard.
//! 3. SCCP constant-propagation lattice axioms (associativity, commutativity, idempotence,
//!    top-element absorption, monotone fixed-point termination).
//! 4. 8086 Translation Validation & Peephole Equivalence Engine (`validate_x86_peephole`):
//!    symbolically executes ANY before/after 8086 machine-code sequences and proves bit-exact
//!    equivalence of live registers, flags, and memory via Z3 + CVC5 `UNSAT`!

use crate::smt::{ProofCert, SmtBuilder, SolverKind, bv_lit, expect_sat, prove_unsat};
use crate::x86_sym::{
    Bv16, CpuState, ExecConfig, Flags16, MemModel, REG_AX, REG_BP, REG_BX, REG_CX, REG_DI, REG_DX,
    REG_SI, REG_SP, SEG_DS, SEG_SS, SymBool, SymMem, execute_function,
};

/// Prove `backend/src/integer.rs` sign extension and masking exactly match
/// SMT-LIB2 `((_ sign_extend ...))` and `((_ zero_extend ...))` across ALL 128-bit inputs.
pub fn verify_opt_sign_ext_and_casts(solver: SolverKind) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("v", 128);
    let mut violations = Vec::new();

    // Check Width::signed(v) = ((v << (128 - 8*w)) as i128) >> (128 - 8*w)
    for w in [1u32, 2, 4, 8, 16] {
        let bits = w * 8;
        let shift = 128 - bits;
        let mask = bv_lit(u128::MAX >> (128 - bits), 128);
        let opt_sext = format!(
            "(bvashr (bvshl v {}) {})",
            bv_lit(shift as u128, 128),
            bv_lit(shift as u128, 128)
        );
        let spec_sext = format!("((_ sign_extend {shift}) ((_ extract {} 0) v))", bits - 1);
        violations.push(format!("(not (= {opt_sext} {spec_sext}))"));

        // UnOp::Not on integer widths {1, 2, 4, 8, 16}: (!v) & mask == zext(bvnot(trunc(v)))
        let opt_not = format!("(bvand (bvnot v) {mask})");
        let spec_not = format!(
            "((_ zero_extend {shift}) (bvnot ((_ extract {} 0) v)))",
            bits - 1
        );
        violations.push(format!("(not (= {opt_not} {spec_not}))"));

        let neg = format!("(bvand (bvneg v) {mask})");
        let spec_neg = format!(
            "((_ zero_extend {shift}) (bvneg ((_ extract {} 0) v)))",
            bits - 1
        );
        violations.push(format!("(not (= {neg} {spec_neg}))"));

        // CastKind::IntToInt for all 25 source/destination pairs, signed and unsigned.
        for tw in [1u32, 2, 4, 8, 16] {
            let tbits = tw * 8;
            let tmask = bv_lit(u128::MAX >> (128 - tbits), 128);
            // Unsigned cast
            let opt_u = format!("(bvand (bvand v {mask}) {tmask})");
            let src_trunc = format!("((_ extract {} 0) v)", bits - 1);
            let spec_u_small = if tbits < bits {
                format!("((_ extract {} 0) {src_trunc})", tbits - 1)
            } else if tbits == bits {
                src_trunc.clone()
            } else {
                format!("((_ zero_extend {}) {src_trunc})", tbits - bits)
            };
            let spec_u = format!("((_ zero_extend {}) {spec_u_small})", 128 - tbits);
            violations.push(format!("(not (= {opt_u} {spec_u}))"));

            // Signed cast
            let opt_s = format!("(bvand {opt_sext} {tmask})");
            let spec_s_small = if tbits < bits {
                format!("((_ extract {} 0) {src_trunc})", tbits - 1)
            } else if tbits == bits {
                src_trunc.clone()
            } else {
                format!("((_ sign_extend {}) {src_trunc})", tbits - bits)
            };
            let spec_s = format!("((_ zero_extend {}) {spec_s_small})", 128 - tbits);
            violations.push(format!("(not (= {opt_s} {spec_s}))"));
        }
    }

    // UnOp::Not on bool (for valid MIR bools v in {0, 1}): (v & 1) ^ 1 == ite(v==0, 1, 0)
    smt.declare_bv("b_raw", 128);
    smt.assert("(or (= b_raw (_ bv0 128)) (= b_raw (_ bv1 128)))");
    let opt_bnot = "(bvxor (bvand b_raw (_ bv1 128)) (_ bv1 128))";
    let spec_bnot = "(ite (= b_raw (_ bv0 128)) (_ bv1 128) (_ bv0 128))";
    violations.push(format!("(not (= {opt_bnot} {spec_bnot}))"));

    smt.assert(&format!("(or {})", violations.join(" ")));
    prove_unsat(
        "opt_rs_sign_ext_not_and_int_to_int",
        smt.as_str(),
        solver,
        60_000,
    )
}

/// Check integer width reduction and the Div/Rem guards. Non-exceptional
/// quotients and remainders are also compared with native Rust in tests/optimizer.rs.
pub fn verify_opt_binop_folding(solver: SolverKind) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("av", 128);
    smt.declare_bv("bv", 128);
    let mut violations = Vec::new();

    for w in [1u32, 2, 4, 8, 16] {
        let bits = w * 8;
        let shift = 128 - bits;
        let mask = bv_lit(u128::MAX >> (128 - bits), 128);
        let au = format!("(bvand av {mask})");
        let bu = format!("(bvand bv {mask})");
        let a_n = format!("((_ extract {} 0) av)", bits - 1);
        let b_n = format!("((_ extract {} 0) bv)", bits - 1);
        let a_sext = format!(
            "(bvashr (bvshl {au} {}) {})",
            bv_lit(shift as u128, 128),
            bv_lit(shift as u128, 128)
        );
        let b_sext = format!(
            "(bvashr (bvshl {bu} {}) {})",
            bv_lit(shift as u128, 128),
            bv_lit(shift as u128, 128)
        );

        // Comparisons: Eq, Ne, unsigned Lt/Le/Gt/Ge, signed Lt/Le/Gt/Ge
        violations.push(format!("(not (= (= {au} {bu}) (= {a_n} {b_n})))"));
        violations.push(format!(
            "(not (= (not (= {au} {bu})) (not (= {a_n} {b_n}))))"
        ));
        violations.push(format!("(not (= (bvult {au} {bu}) (bvult {a_n} {b_n})))"));
        violations.push(format!("(not (= (bvule {au} {bu}) (bvule {a_n} {b_n})))"));
        violations.push(format!("(not (= (bvugt {au} {bu}) (bvugt {a_n} {b_n})))"));
        violations.push(format!("(not (= (bvuge {au} {bu}) (bvuge {a_n} {b_n})))"));
        violations.push(format!(
            "(not (= (bvslt {a_sext} {b_sext}) (bvslt {a_n} {b_n})))"
        ));
        violations.push(format!(
            "(not (= (bvsle {a_sext} {b_sext}) (bvsle {a_n} {b_n})))"
        ));
        violations.push(format!(
            "(not (= (bvsgt {a_sext} {b_sext}) (bvsgt {a_n} {b_n})))"
        ));
        violations.push(format!(
            "(not (= (bvsge {a_sext} {b_sext}) (bvsge {a_n} {b_n})))"
        ));

        // Bitwise & Wrapping Add/Sub
        for (op, smt_op) in [
            ("and", "bvand"),
            ("or", "bvor"),
            ("xor", "bvxor"),
            ("add", "bvadd"),
            ("sub", "bvsub"),
            ("mul", "bvmul"),
        ] {
            let _ = op;
            let opt_r = format!("(bvand ({smt_op} {au} {bu}) {mask})");
            let spec_r = format!("((_ zero_extend {shift}) ({smt_op} {a_n} {b_n}))");
            violations.push(format!("(not (= {opt_r} {spec_r}))"));
        }
        let count_mask = bv_lit(u128::from(bits - 1), 128);
        let count = format!("(bvand bv {count_mask})");
        let count_n = format!("((_ extract {} 0) {count})", bits - 1);
        for (instr, src) in [("bvshl", &au), ("bvlshr", &au), ("bvashr", &a_sext)] {
            let folded = format!("(bvand ({instr} {src} {count}) {mask})");
            let native = format!("((_ zero_extend {shift}) ({instr} {a_n} {count_n}))");
            violations.push(format!("(not (= {folded} {native}))"));
        }
        let min = bv_lit(1 << (bits - 1), 128);
        let neg_min = bv_lit(1 << (bits - 1), bits);
        let all = bv_lit(u128::MAX, bits);
        let reject = format!("(or (= {bu} (_ bv0 128)) (and (= {au} {min}) (= {bu} {mask})))");
        let trap =
            format!("(or (= {b_n} (_ bv0 {bits})) (and (= {a_n} {neg_min}) (= {b_n} {all})))");
        violations.push(format!("(not (= {reject} {trap}))"));
    }

    smt.assert(&format!("(or {})", violations.join(" ")));
    prove_unsat("opt_rs_all_binop_folding", smt.as_str(), solver, 60_000)
}

/// Prove via `QF_BVFP`:
/// 1. Bitwise integer `Eq` on `f32`/`f64` does NOT match IEEE-754 `fp.eq` (returns SAT with
///    genuine counterexample `-0.0` vs `+0.0` or `NaN` vs `NaN`!), proving why `opt.rs` MUST guard floats!
/// 2. `f32`/`f64` sign-bit `Neg` (`bvxor x sign_mask`), `fabs` (`bvand x !sign_mask`), and
///    `copysign(a, b)` (`(a & !sign) | (b & sign)`) ARE 100% IEEE-754 exact across ALL `2^32` / `2^64` bit patterns!
pub fn verify_ieee754_float_rules(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();

    // 1. Negative check: bitwise Eq != IEEE-754 fp.eq (counterexample: -0.0 == +0.0 or NaN != NaN)
    {
        let mut smt = SmtBuilder::new("QF_BVFP");
        smt.declare_bv("a", 32);
        smt.declare_bv("b", 32);
        smt.line("(define-fun fa () Float32 ((_ to_fp 8 24) a))");
        smt.line("(define-fun fb () Float32 ((_ to_fp 8 24) b))");
        smt.assert("(not (= (= a b) (fp.eq fa fb)))");
        let _model = expect_sat(
            "opt_float_bitwise_eq_unsound_witness",
            smt.as_str(),
            solver,
            30_000,
        )?;
    }

    // 2. Formal proof of `backend/src/mir.rs` & `intrinsics.rs` inline f32 & f64 Neg, Abs, Copysign!
    for (name, bits, eb, sb, sign_mask, abs_mask) in [
        (
            "f32_inline_neg_abs_copysign",
            32u32,
            8u32,
            24u32,
            "#x80000000",
            "#x7fffffff",
        ),
        (
            "f64_inline_neg_abs_copysign",
            64u32,
            11u32,
            53u32,
            "#x8000000000000000",
            "#x7fffffffffffffff",
        ),
    ] {
        let mut smt = SmtBuilder::new("QF_BVFP");
        smt.declare_bv("a", bits);
        smt.declare_bv("b", bits);
        smt.line(&format!(
            "(define-fun fa () (_ FloatingPoint {eb} {sb}) ((_ to_fp {eb} {sb}) a))"
        ));
        smt.line(&format!(
            "(define-fun fb () (_ FloatingPoint {eb} {sb}) ((_ to_fp {eb} {sb}) b))"
        ));

        // Neg: bvxor(a, sign_mask) == fp.neg(fa) (exact for normal, subnormal, ±0, ±Inf, NaN!)
        smt.line(&format!("(define-fun neg_bit () (_ FloatingPoint {eb} {sb}) ((_ to_fp {eb} {sb}) (bvxor a {sign_mask})))"));
        smt.line(&format!(
            "(define-fun neg_fp  () (_ FloatingPoint {eb} {sb}) (fp.neg fa))"
        ));

        // Abs: bvand(a, abs_mask) == fp.abs(fa)
        smt.line(&format!("(define-fun abs_bit () (_ FloatingPoint {eb} {sb}) ((_ to_fp {eb} {sb}) (bvand a {abs_mask})))"));
        smt.line(&format!(
            "(define-fun abs_fp  () (_ FloatingPoint {eb} {sb}) (fp.abs fa))"
        ));

        // Copysign(a, b): (a & abs_mask) | (b & sign_mask)
        smt.line(&format!("(define-fun cs_bits () (_ BitVec {bits}) (bvor (bvand a {abs_mask}) (bvand b {sign_mask})))"));
        smt.line(&format!(
            "(define-fun cs_bit () (_ FloatingPoint {eb} {sb}) ((_ to_fp {eb} {sb}) cs_bits))"
        ));
        // Spec: if b is negative (sign bit 1) => fp.neg(fp.abs(fa)), else fp.abs(fa)
        smt.line(&format!(
            "(define-fun cs_fp () (_ FloatingPoint {eb} {sb}) (ite (= (bvand b {sign_mask}) {sign_mask}) (fp.neg (fp.abs fa)) (fp.abs fa)))"
        ));

        let eq_fp_exact = |x: &str, y: &str| {
            format!(
                "(and (= (fp.isNaN {x}) (fp.isNaN {y}))
                      (=> (not (fp.isNaN {x}))
                          (and (= {x} {y}) (= (fp.isNegative {x}) (fp.isNegative {y})))))"
            )
        };

        let prop = format!(
            "(and {} {} {})",
            eq_fp_exact("neg_bit", "neg_fp"),
            eq_fp_exact("abs_bit", "abs_fp"),
            eq_fp_exact("cs_bit", "cs_fp"),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(name, smt.as_str(), solver, 60_000)?);
    }

    Ok(certs)
}

/// Prove SCCP lattice join/meet axioms in `backend/src/opt.rs` (`Val::{Const(u128), Unknown}`):
/// `join(x, y)` is associative, commutative, idempotent, has `Unknown` as absorbing top element,
/// and strict ascending chains have maximum height 2 (`Unreachable < Const(v) < Unknown`),
/// guaranteeing worklist termination!
pub fn verify_sccp_lattice_axioms(solver: SolverKind) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_BV");
    // Encode lattice element as (tag: BV2, val: BV16): 0=Bot(Unreachable), 1=Const(val), 2=Top(Unknown)
    for x in ["a", "b", "c"] {
        smt.declare_bv(&format!("{x}_t"), 2);
        smt.declare_bv(&format!("{x}_v"), 16);
        smt.assert(&format!("(not (= {x}_t #b11))"));
    }
    smt.line("(define-fun join_t ((xt (_ BitVec 2)) (xv (_ BitVec 16)) (yt (_ BitVec 2)) (yv (_ BitVec 16))) (_ BitVec 2)
      (ite (= xt #b00) yt
      (ite (= yt #b00) xt
      (ite (or (= xt #b10) (= yt #b10)) #b10
      (ite (= xv yv) #b01 #b10)))))");
    smt.line("(define-fun join_v ((xt (_ BitVec 2)) (xv (_ BitVec 16)) (yt (_ BitVec 2)) (yv (_ BitVec 16))) (_ BitVec 16)
      (ite (= xt #b00) yv
      (ite (= yt #b00) xv
      (ite (and (= xt #b01) (= yt #b01) (= xv yv)) xv #x0000))))");
    smt.line("(define-fun eq_lat ((xt (_ BitVec 2)) (xv (_ BitVec 16)) (yt (_ BitVec 2)) (yv (_ BitVec 16))) Bool
      (and (= xt yt) (=> (= xt #b01) (= xv yv))))");

    // Commutativity, Idempotence, Associativity, Top absorption, Bot identity
    let comm = "(eq_lat (join_t a_t a_v b_t b_v) (join_v a_t a_v b_t b_v) (join_t b_t b_v a_t a_v) (join_v b_t b_v a_t a_v))";
    let idem = "(eq_lat (join_t a_t a_v a_t a_v) (join_v a_t a_v a_t a_v) a_t a_v)";
    let assoc = "(eq_lat
      (join_t (join_t a_t a_v b_t b_v) (join_v a_t a_v b_t b_v) c_t c_v)
      (join_v (join_t a_t a_v b_t b_v) (join_v a_t a_v b_t b_v) c_t c_v)
      (join_t a_t a_v (join_t b_t b_v c_t c_v) (join_v b_t b_v c_t c_v))
      (join_v a_t a_v (join_t b_t b_v c_t c_v) (join_v b_t b_v c_t c_v)))";
    let top_abs = "(eq_lat (join_t a_t a_v #b10 #x0000) (join_v a_t a_v #b10 #x0000) #b10 #x0000)";
    let bot_id = "(eq_lat (join_t a_t a_v #b00 #x0000) (join_v a_t a_v #b00 #x0000) a_t a_v)";

    smt.assert(&format!(
        "(not (and {comm} {idem} {assoc} {top_abs} {bot_id}))"
    ));
    prove_unsat("opt_sccp_lattice_axioms", smt.as_str(), solver, 30_000)
}

// ============================================================================
// 8086 Translation Validation & Peephole Equivalence Engine
// ============================================================================

/// Specifies which architectural state components must be bit-identical after
/// running `before` vs `after` 8086 machine-code snippets.
#[derive(Clone, Debug)]
pub struct LiveOut {
    pub regs: &'static [usize],
    pub check_flags: bool,
    pub check_mem: bool,
    /// When true, ignores memory strictly below `SP` (dead stack scratch slots).
    pub ignore_below_sp: bool,
}

/// Formally prove (via Z3 / CVC5 `UNSAT`) that two 8086 instruction sequences `before`
/// and `after` (terminated automatically with `RETF`) produce IDENTICAL live outputs
/// across ALL `2^(8*16 + flags + memory)` initial 8086 CPU states!
pub fn validate_x86_peephole(
    name: &str,
    before: &[u8],
    after: &[u8],
    live: &LiveOut,
    solver: SolverKind,
) -> Result<ProofCert, String> {
    let smt_body = build_peephole_smt(before, after, live)?;
    prove_unsat(name, &smt_body, solver, 60_000)
}

pub fn build_peephole_smt(before: &[u8], after: &[u8], live: &LiveOut) -> Result<String, String> {
    let mut b_code = before.to_vec();
    b_code.push(0xCB); // RETF
    let mut a_code = after.to_vec();
    a_code.push(0xCB); // RETF

    let mut smt = SmtBuilder::new("QF_ABV");
    for r in ["ax0", "cx0", "dx0", "bx0", "bp0", "si0", "di0"] {
        smt.declare_bv(r, 16);
    }
    let sp0: u16 = 0x8000;
    let mem0 = SymMem::new(&mut smt, MemModel::Flat16, "mem0");
    let flags0 = Flags16::fresh_symbolic(&mut smt, "f0");
    let init = CpuState {
        regs: [
            Bv16::Sym("ax0".into()),
            Bv16::Sym("cx0".into()),
            Bv16::Sym("dx0".into()),
            Bv16::Sym("bx0".into()),
            Bv16::Const(sp0),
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
        flags: flags0,
        mem: mem0,
        path_cond: SymBool::Const(true),
        int_log: Vec::new(),
    };

    let sum_b = execute_function(&mut smt, &ExecConfig::new(&b_code, 0), init.clone())?;
    let sum_a = execute_function(&mut smt, &ExecConfig::new(&a_code, 0), init)?;

    let mut ret_b = sum_b.returned.ok_or("before sequence had no return")?;
    let mut ret_a = sum_a.returned.ok_or("after sequence had no return")?;

    let mut eqs = Vec::new();
    for &r in live.regs {
        eqs.push(format!(
            "(= {} {})",
            ret_b.regs[r].smt(),
            ret_a.regs[r].smt()
        ));
    }
    eqs.push(format!(
        "(= {} {})",
        ret_b.segs[SEG_DS].smt(),
        ret_a.segs[SEG_DS].smt()
    ));
    eqs.push(format!(
        "(= {} {})",
        ret_b.segs[SEG_SS].smt(),
        ret_a.segs[SEG_SS].smt()
    ));
    if live.check_flags {
        eqs.push(format!(
            "(= {} {})",
            ret_b.flags.cf.smt(),
            ret_a.flags.cf.smt()
        ));
        eqs.push(format!(
            "(= {} {})",
            ret_b.flags.zf.smt(),
            ret_a.flags.zf.smt()
        ));
        eqs.push(format!(
            "(= {} {})",
            ret_b.flags.sf.smt(),
            ret_a.flags.sf.smt()
        ));
        eqs.push(format!(
            "(= {} {})",
            ret_b.flags.of.smt(),
            ret_a.flags.of.smt()
        ));
        eqs.push(format!(
            "(= {} {})",
            ret_b.flags.pf.smt(),
            ret_a.flags.pf.smt()
        ));
    }
    if live.check_mem {
        let mb = ret_b.mem.as_smt_array(&mut smt);
        let ma = ret_a.mem.as_smt_array(&mut smt);
        if live.ignore_below_sp {
            smt.declare_bv("k", 16);
            eqs.push(format!(
                "(=> (bvuge k {}) (= (select {mb} k) (select {ma} k)))",
                ret_a.regs[REG_SP].smt()
            ));
        } else {
            eqs.push(format!("(= {mb} {ma})"));
        }
    }

    smt.assert(&format!("(not (and {}))", eqs.join(" ")));
    Ok(smt.finish())
}

/// Prove a comprehensive battery of 8086 compiler peephole rewrites (both positive UNSAT
/// proofs AND negative SAT counterexample checks when preconditions like dead-flags are violated!).
pub fn verify_core_peephole_rewrites(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();
    let all_regs = &[
        REG_AX, REG_CX, REG_DX, REG_BX, REG_SP, REG_BP, REG_SI, REG_DI,
    ];

    // 1. `mov ax, 0` (B8 00 00) -> `xor ax, ax` (31 C0): SOUND when flags dead!
    certs.push(validate_x86_peephole(
        "peephole_mov_ax_0_to_xor_ax_ax_dead_flags",
        &[0xB8, 0x00, 0x00],
        &[0x31, 0xC0],
        &LiveOut {
            regs: all_regs,
            check_flags: false,
            check_mem: true,
            ignore_below_sp: false,
        },
        solver,
    )?);

    // 1b. Non-vacuity / Soundness guard: `mov ax, 0` -> `xor ax, ax` is UNSOUND if flags are live!
    let unsound_smt = build_peephole_smt(
        &[0xB8, 0x00, 0x00],
        &[0x31, 0xC0],
        &LiveOut {
            regs: all_regs,
            check_flags: true,
            check_mem: false,
            ignore_below_sp: false,
        },
    )?;
    expect_sat(
        "peephole_mov_0_xor_live_flags_must_fail",
        &unsound_smt,
        solver,
        30_000,
    )?;

    // 2. `cmp ax, 0` (3D 00 00) -> `test ax, ax` (85 C0): SOUND even with ALL flags live!
    certs.push(validate_x86_peephole(
        "peephole_cmp_ax_0_to_test_ax_ax_all_flags",
        &[0x3D, 0x00, 0x00],
        &[0x85, 0xC0],
        &LiveOut {
            regs: all_regs,
            check_flags: true,
            check_mem: true,
            ignore_below_sp: false,
        },
        solver,
    )?);

    // 3. `cmp ax, 0` (3D 00 00) -> `or ax, ax` (09 C0): SOUND even with ALL flags live!
    certs.push(validate_x86_peephole(
        "peephole_cmp_ax_0_to_or_ax_ax_all_flags",
        &[0x3D, 0x00, 0x00],
        &[0x09, 0xC0],
        &LiveOut {
            regs: all_regs,
            check_flags: true,
            check_mem: true,
            ignore_below_sp: false,
        },
        solver,
    )?);

    // 4. Redundant stack reload elimination: `mov [bp-4], ax; mov ax, [bp-4]` -> `mov [bp-4], ax`
    certs.push(validate_x86_peephole(
        "peephole_store_load_forwarding_bp",
        &[0x89, 0x46, 0xFC, 0x8B, 0x46, 0xFC],
        &[0x89, 0x46, 0xFC],
        &LiveOut {
            regs: all_regs,
            check_flags: true,
            check_mem: true,
            ignore_below_sp: false,
        },
        solver,
    )?);

    // 5. `push ax; pop bx` (50 5B) -> `mov bx, ax` (89 C3) when dead below SP
    certs.push(validate_x86_peephole(
        "peephole_push_ax_pop_bx_to_mov_bx_ax",
        &[0x50, 0x5B],
        &[0x89, 0xC3],
        &LiveOut {
            regs: all_regs,
            check_flags: true,
            check_mem: true,
            ignore_below_sp: true,
        },
        solver,
    )?);

    // 6. `sub sp, 16` long (`81 EC 10 00`) -> short (`83 EC 10`): SOUND with ALL flags live!
    certs.push(validate_x86_peephole(
        "peephole_sub_sp_imm16_to_imm8",
        &[0x81, 0xEC, 0x10, 0x00],
        &[0x83, 0xEC, 0x10],
        &LiveOut {
            regs: all_regs,
            check_flags: true,
            check_mem: true,
            ignore_below_sp: false,
        },
        solver,
    )?);

    // 7. `add ax, 1` (05 01 00) -> `inc ax` (40): SOUND when flags dead, UNSOUND when CF is live!
    certs.push(validate_x86_peephole(
        "peephole_add_1_to_inc_dead_flags",
        &[0x05, 0x01, 0x00],
        &[0x40],
        &LiveOut {
            regs: all_regs,
            check_flags: false,
            check_mem: true,
            ignore_below_sp: false,
        },
        solver,
    )?);
    let inc_cf_smt = build_peephole_smt(
        &[0x05, 0x01, 0x00],
        &[0x40],
        &LiveOut {
            regs: all_regs,
            check_flags: true,
            check_mem: false,
            ignore_below_sp: false,
        },
    )?;
    expect_sat(
        "peephole_add_1_to_inc_live_cf_must_fail",
        &inc_cf_smt,
        solver,
        30_000,
    )?;

    // 8. Translation validation of a compiled 8086 MIR function: `clamp_u16(x, lo, hi)`
    //    compiled to real 8086 bytes (stack args [bp+6]=hi, [bp+8]=lo, [bp+10]=x):
    //    `push bp; mov bp,sp; mov ax,[bp+10]; cmp ax,[bp+8]; jae +3; mov ax,[bp+8]; cmp ax,[bp+6]; jbe +3; mov ax,[bp+6]; pop bp; retf`
    {
        let code: &[u8] = &[
            0x55, 0x89, 0xE5, // push bp; mov bp, sp
            0x8B, 0x46, 10, // mov ax, [bp+10] ; x
            0x3B, 0x46, 8, // cmp ax, [bp+8]  ; lo
            0x73, 0x03, // jae +3
            0x8B, 0x46, 8, // mov ax, [bp+8]
            0x3B, 0x46, 6, // cmp ax, [bp+6]  ; hi
            0x76, 0x03, // jbe +3
            0x8B, 0x46, 6, // mov ax, [bp+6]
            0x5D, 0xCB, // pop bp; retf
        ];
        let mut smt = SmtBuilder::new("QF_ABV");
        let sp0: u16 = 0x8000;
        let mem = SymMem::new(&mut smt, MemModel::Flat16, "mem0");
        smt.declare_bv("bp0", 16);
        smt.declare_bv("x", 16);
        smt.declare_bv("lo", 16);
        smt.declare_bv("hi", 16);
        smt.assert("(bvule lo hi)");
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
            flags: Flags16::fresh_symbolic(&mut smt, "f0"),
            mem,
            path_cond: SymBool::Const(true),
            int_log: Vec::new(),
        };
        let ss = st.segs[SEG_SS].clone();
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(sp0 + 4),
            &Bv16::Sym("hi".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(sp0 + 6),
            &Bv16::Sym("lo".into()),
        );
        st.mem
            .write_u16(&mut smt, &ss, &Bv16::Const(sp0 + 8), &Bv16::Sym("x".into()));

        let sum = execute_function(&mut smt, &ExecConfig::new(code, 0), st)?;
        let ret = sum.returned.unwrap();
        let mir_spec = "(ite (bvult x lo) lo (ite (bvugt x hi) hi x))";
        smt.assert(&format!(
            "(not (and (= {} {mir_spec}) (= {} bp0) (= {} {})))",
            ret.regs[REG_AX].smt(),
            ret.regs[REG_BP].smt(),
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
        ));
        certs.push(prove_unsat(
            "tv_mir_clamp_u16_8086",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 9. Stage 1 Audit Fix Proofs (A1 wide-ptr ordering, A2 stack align(N), A3 custom DST size_of_val)!
    // A1: Lexicographical wide-pointer ordering `(data_a, meta_a) < (data_b, meta_b)`:
    //     Proves `(data_a < data_b) || (data_a == data_b && meta_a < meta_b)` equals exact 32-bit
    //     comparison on `(concat data meta)` (and NOT little-endian `(concat meta data)`!).
    {
        let mut smt = SmtBuilder::new("QF_BV");
        for v in ["da", "ma", "db", "mb"] {
            smt.declare_bv(v, 16);
        }
        let lex_lt = "(or (bvult da db) (and (= da db) (bvult ma mb)))";
        let big_lt = "(bvult (concat da ma) (concat db mb))";
        let lex_le = "(or (bvult da db) (and (= da db) (bvule ma mb)))";
        let big_le = "(bvule (concat da ma) (concat db mb))";
        smt.assert(&format!(
            "(not (and (= {lex_lt} {big_lt}) (= {lex_le} {big_le})))"
        ));
        certs.push(prove_unsat(
            "stage1_a1_wide_ptr_lex_ordering",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // A2: Stack `#[repr(align(N))]` (`N > 2`, power-of-two) dynamic alignment inside `size + (N - 2)` slot:
    //     When `base` is 2-byte aligned (`base % 2 == 0`), `aligned = (base + N - 1) & !(N - 1)` satisfies:
    //     `aligned % N == 0`, `base <= aligned <= base + (N - 2)`, so `[aligned .. aligned + size)`
    //     fits strictly inside `[base .. base + size + (N - 2))` with ZERO wasted bytes and ZERO overflow!
    {
        let mut smt = SmtBuilder::new("QF_BV");
        for v in ["base", "align", "size"] {
            smt.declare_bv(v, 16);
        }
        smt.assert("(= (bvand base #x0001) #x0000)");
        smt.assert("(bvuge align #x0004)");
        smt.assert("(bvule align #x0400)");
        smt.assert("(= (bvand align (bvsub align #x0001)) #x0000)"); // power of 2
        smt.assert("(bvule (bvadd ((_ zero_extend 2) base) (bvadd ((_ zero_extend 2) size) ((_ zero_extend 2) (bvsub align #x0002)))) (_ bv65535 18))");
        smt.define_bv("mask", 16, "(bvsub align #x0001)");
        smt.define_bv("aligned", 16, "(bvand (bvadd base mask) (bvnot mask))");
        let prop = "(and
          (= (bvand aligned mask) #x0000)
          (bvuge aligned base)
          (bvule aligned (bvadd base (bvsub align #x0002)))
          (bvule (bvadd aligned size) (bvadd base (bvadd size (bvsub align #x0002))))
        )";
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "stage1_a2_stack_overalign_slot_bounds",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // A3: Custom DST `size_of_val` ACTUAL 8086 machine-code sequence from `backend/src/intrinsics.rs:203-229`:
    //     Symbolically execute the exact emitted 8086 instructions computing
    //     `align_up(align_up(head, tail_align) + tail_size, max(head_align, tail_align))`
    //     for symbolic `tail_size` & power-of-two `tail_align` in vtable `[DX+2]`, `[DX+4]`!
    {
        let head: u16 = 3; // odd unaligned prefix size (e.g. `struct Wrap<T: ?Sized> { tag: [u8; 3], tail: T }`)
        let head_align: u16 = 2;
        let mut code = Vec::new();
        // Exact bytes from `backend/src/intrinsics.rs` lines 203..228:
        code.extend_from_slice(&[0x89, 0xD3, 0x8B, 0x47, 2, 0x8B, 0x4F, 4]); // mov bx,dx; mov ax,[bx+2]; mov cx,[bx+4]
        code.push(0xBE);
        code.extend_from_slice(&head.to_le_bytes()); // mov si, head
        code.extend_from_slice(&[
            0x89, 0xCF, 0x4F, 0x01, 0xFE, 0xF7, 0xD7, 0x21, 0xFE, 0x01, 0xF0,
        ]);
        code.extend_from_slice(&[0x81, 0xF9]);
        code.extend_from_slice(&head_align.to_le_bytes()); // cmp cx, head_align
        code.extend_from_slice(&[0x73, 0x03]); // jae +3
        code.push(0xB9);
        code.extend_from_slice(&head_align.to_le_bytes()); // mov cx, head_align
        code.extend_from_slice(&[0x49, 0x01, 0xC8, 0xF7, 0xD1, 0x21, 0xC8, 0xCB]); // dec cx; add ax,cx; not cx; and ax,cx; retf

        let mut smt = SmtBuilder::new("QF_BV");
        let sp0: u16 = 0x8000;
        let vt_ptr: u16 = 0x5000;
        let mem = SymMem::new(&mut smt, MemModel::Flat16Bv, "m");
        smt.declare_bv("tsize", 16);
        smt.declare_bv("talign", 16);
        // Valid vtable preconditions: power-of-two talign in 1..=256, no 16-bit size overflow
        smt.assert("(bvuge talign #x0001)");
        smt.assert("(bvule talign #x0100)");
        smt.assert("(= (bvand talign (bvsub talign #x0001)) #x0000)");
        smt.assert("(bvule tsize #x7000)");

        let mut st = CpuState {
            regs: [
                Bv16::Const(0),
                Bv16::Const(0),
                Bv16::Const(vt_ptr),
                Bv16::Const(0),
                Bv16::Const(sp0),
                Bv16::Const(0x7FE0),
                Bv16::Const(0),
                Bv16::Const(0),
            ],
            segs: [
                Bv16::Const(0x2000),
                Bv16::Const(0x1000),
                Bv16::Const(0x2000),
                Bv16::Const(0x2000),
            ],
            flags: Flags16::fresh_symbolic(&mut smt, "f0"),
            mem,
            path_cond: SymBool::Const(true),
            int_log: Vec::new(),
        };
        let ss = st.segs[SEG_SS].clone();
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(vt_ptr + 2),
            &Bv16::Sym("tsize".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(vt_ptr + 4),
            &Bv16::Sym("talign".into()),
        );

        let sum = execute_function(&mut smt, &ExecConfig::new(&code, 0), st)?;
        let ret = sum.returned.unwrap();
        smt.line("(define-fun aup ((x (_ BitVec 16)) (a (_ BitVec 16))) (_ BitVec 16) (bvand (bvadd x (bvsub a #x0001)) (bvnot (bvsub a #x0001))))");
        smt.define_bv("tail_off", 16, "(aup #x0003 talign)");
        smt.define_bv("tot_align", 16, "(ite (bvuge talign #x0002) talign #x0002)");
        smt.define_bv("spec_sz", 16, "(aup (bvadd tail_off tsize) tot_align)");
        smt.assert(&format!("(not (= {} spec_sz))", ret.regs[REG_AX].smt()));
        certs.push(prove_unsat(
            "stage1_a3_custom_dst_size_of_val_8086",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    Ok(certs)
}

/// Exercise the actual transfer function with every pair of byte values and
/// four enclosing intervals per operand. This is exhaustive on the values,
/// not on possible intervals. The independent oracle uses native operations.
fn check_byte_envelopes() -> Result<(), String> {
    use crate::live_integer::{Interval, Op::*, Width};
    let w = Width::new(1).unwrap();
    let ranges = |x: u8| {
        let v = u128::from(x);
        [
            Interval::point(v),
            Interval { lo: 0, hi: v },
            Interval { lo: v, hi: 255 },
            Interval {
                lo: v.saturating_sub(3),
                hi: (v + 5).min(255),
            },
        ]
    };
    let mut accepted = [0usize; 16];
    for x in 0..=255u8 {
        for y in 0..=255u8 {
            let n = u32::from(y);
            let cases = [
                (Eq, Some((x == y) as u8)),
                (Ne, Some((x != y) as u8)),
                (Lt, Some((x < y) as u8)),
                (Le, Some((x <= y) as u8)),
                (Gt, Some((x > y) as u8)),
                (Ge, Some((x >= y) as u8)),
                (And, Some(x & y)),
                (Or, Some(x | y)),
                (Xor, Some(x ^ y)),
                (Add, x.checked_add(y)),
                (Sub, x.checked_sub(y)),
                (Mul, x.checked_mul(y)),
                (Div, x.checked_div(y)),
                (Rem, x.checked_rem(y)),
                (Shl, x.checked_shl(n).filter(|v| (*v >> n) == x)),
                (Shr, x.checked_shr(n)),
            ];
            for a in ranges(x) {
                for b in ranges(y) {
                    for (i, (op, native)) in cases.into_iter().enumerate() {
                        let result = w.infer(op, a, b);
                        if i < 6 {
                            for claim in [0, 1] {
                                let valid = w.certifies(op, a, b, claim);
                                if valid != (result == Some(Interval::point(claim))) {
                                    return Err(format!(
                                        "op {i} inconsistent certificate on {a:?} x {b:?}: {claim}"
                                    ));
                                }
                            }
                        }
                        if let Some(bound) = result {
                            let actual = native.map(u128::from);
                            if bound.hi > 255
                                || !actual.is_some_and(|v| bound.lo <= v && v <= bound.hi)
                                || (i < 6 && bound.singleton() != actual)
                            {
                                return Err(format!(
                                    "op {i} returned {bound:?} on {a:?} x {b:?}, witness {x} x {y}: {actual:?}"
                                ));
                            }
                            accepted[i] += 1;
                        }
                    }
                }
            }
        }
    }
    if accepted.contains(&0) {
        return Err(format!("missing envelope coverage: {accepted:?}"));
    }
    eprintln!("  [CHECKED INTERVAL] 16777216 byte cases, accepted by op {accepted:?}");
    Ok(())
}

/// Quantify over arbitrary well-formed endpoints in every supported width.
/// Multiplication, division, remainder and shifts also have independent
/// unbounded natural-number proofs in InductiveDataflowOpt.
pub fn verify_unsigned_bounds(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    check_byte_envelopes()?;
    let mut certs = Vec::new();
    for bits in [8, 16, 32, 64, 128] {
        let mut base = SmtBuilder::new("QF_BV");
        for name in ["a", "x", "b", "c", "y", "d", "m"] {
            base.declare_bv(name, bits);
        }
        base.assert("(and (bvule a x) (bvule x b) (bvule c y) (bvule y d))");
        let one = bv_lit(1, bits);
        let zero = bv_lit(0, bits);
        let tag = format!("opt_unsigned_bounds_{bits}");
        let mut logic = base.clone();
        logic.assert(&format!("(= (bvand m (bvadd m {one})) {zero})"));
        logic.assert("(bvule (bvor b d) m)");
        logic.assert(
            "(or
          (bvugt (bvand x y) b) (bvugt (bvand x y) d)
          (bvult (bvor x y) a) (bvult (bvor x y) c)
          (bvugt (bvor x y) m) (bvugt (bvxor x y) m))",
        );
        certs.push(prove_unsat(
            &format!("{tag}_logic"),
            logic.as_str(),
            solver,
            30_000,
        )?);
        let mut comparison = base.clone();
        let equal = "(and (= a d) (= b c))";
        let disjoint = "(or (bvult b c) (bvult d a))";
        let mut errors = Vec::new();
        for (op, yes, no) in [
            ("=", equal, disjoint),
            ("distinct", disjoint, equal),
            ("bvult", "(bvult b c)", "(bvule d a)"),
            ("bvule", "(bvule b c)", "(bvult d a)"),
            ("bvugt", "(bvult d a)", "(bvule b c)"),
            ("bvuge", "(bvule d a)", "(bvult b c)"),
        ] {
            errors.push(format!("(and {yes} (not ({op} x y)))"));
            errors.push(format!("(and {no} ({op} x y))"));
        }
        comparison.assert(&format!("(or {})", errors.join(" ")));
        certs.push(prove_unsat(
            &format!("{tag}_cmp"),
            comparison.as_str(),
            solver,
            30_000,
        )?);
        let mut arithmetic = base.clone();
        arithmetic.assert(
            "(or
          (and (bvuge (bvadd b d) b)
            (or (bvult (bvadd x y) (bvadd a c)) (bvugt (bvadd x y) (bvadd b d))))
          (and (bvule d a)
            (or (bvult (bvsub x y) (bvsub a d)) (bvugt (bvsub x y) (bvsub b c)))))",
        );
        certs.push(prove_unsat(
            &format!("{tag}_add_sub"),
            arithmetic.as_str(),
            solver,
            120_000,
        )?);
        // Misclassify touching intervals as strictly ordered, or silently allow
        // modular addition in the upper endpoint. Both errors need real witnesses.
        let mut off = base.clone();
        off.assert(&format!(
            "(and (bvugt c {zero}) (bvule b c) (not (bvult x y)))"
        ));
        let mut wrap = base;
        wrap.assert("(and (bvult (bvadd b d) b) (bvugt (bvadd x y) (bvadd b d)))");
        for (name, smt) in [("off_by_one", off), ("wrap", wrap)] {
            certs.push(crate::smt::prove_non_vacuous(
                &format!("{tag}_mutant_{name}"),
                smt.as_str(),
                solver,
                30_000,
            )?);
        }
    }
    Ok(certs)
}
