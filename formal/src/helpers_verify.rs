//! Obligation 1A: Real SMT Formal Verification of ACTUAL emitted 8086 machine code
//! from `backend/src/helpers.rs` (ALL 26 helpers: 32-bit, 64-bit, and 128-bit
//! mul, overflowing mul, div, rem, and shifts!).
//!
//! Zero mocks or hand-transcribed copies: we compile the LIVE `backend/src/helpers.rs`
//! via `crate::live_helpers`, call `emit_all` + `Segment::relax_branches`, audit every
//! byte for pure-8086 legality, symbolically execute the ACTUAL emitted bytes with
//! `x86_sym`, and prove mathematical equivalence against exact SMT-LIB2 bitvector
//! specifications (`unsat` across ALL 2^64 / 2^128 / 2^256 inputs on BOTH Z3 and CVC5!).

use crate::live_helpers::{self, Helper};
use crate::smt::{ProofCert, SmtBuilder, SolverKind, bv_lit, expect_sat, prove_unsat};
use crate::x86_sym::{
    Bv16, CpuState, ExecConfig, Flags16, MemModel, REG_AX, REG_BP, REG_BX, REG_CX, REG_DI, REG_DX,
    REG_SI, REG_SP, SEG_DS, SEG_ES, SEG_SS, SymBool, SymMem, audit_pure_8086_stream,
    execute_function, execute_prefix,
};
use rust16::machine::Segment;
use std::collections::{BTreeMap, BTreeSet};

/// Emitted helper artifact: `(machine_code_bytes, entry_pc, far_call_targets)`.
pub type EmittedHelper = (Vec<u8>, usize, BTreeMap<usize, String>);

/// Emit a single helper from the LIVE `backend/src/helpers.rs` and relax branches
/// exactly as `rustc_codegen_rust16` does before OMF emission.
pub fn emit_live_helper(helper: Helper) -> Result<EmittedHelper, String> {
    helper_artifact(helper, relaxed_helper(helper)?)
}

fn relaxed_helper(helper: Helper) -> Result<Segment, String> {
    let mut seg = Segment::default();
    let mut set = BTreeSet::new();
    set.insert(helper);
    live_helpers::emit_all(&set, &mut seg);
    seg.relax_branches()?;
    Ok(seg)
}

fn helper_artifact(helper: Helper, seg: Segment) -> Result<EmittedHelper, String> {
    let entry_pc = seg
        .publics
        .iter()
        .find(|(n, _)| n == helper.symbol())
        .map(|(_, o)| *o)
        .ok_or_else(|| format!("missing public symbol {}", helper.symbol()))?;
    let far_calls: BTreeMap<usize, String> = seg.calls.iter().cloned().collect();
    // Enforce pure-8086 opcode legality on every emitted helper!
    audit_pure_8086_stream(&seg.bytes)?;
    Ok((seg.bytes, entry_pc, far_calls))
}

/// Pure `QF_BV` initial state (`MemModel::Flat16Bv`, zero SMT `Array` theory overhead).
pub(crate) fn make_initial_state_bv(smt: &mut SmtBuilder, sp: u16) -> CpuState {
    for r in ["ax0", "cx0", "dx0", "bx0", "bp0", "si0", "di0"] {
        smt.declare_bv(r, 16);
    }
    let mem = SymMem::new(smt, MemModel::Flat16Bv, "m");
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
        flags: Flags16::fresh_symbolic(smt, "f0"),
        mem,
        path_cond: SymBool::Const(true),
        int_log: Vec::new(),
    }
}

/// Write a multi-word little-endian symbolic bitvector `sym` (`nw * 16` bits) into stack memory at `base_off`.
fn write_wide_sym(smt: &mut SmtBuilder, state: &mut CpuState, base_off: u16, sym: &str, nw: usize) {
    let ss = state.segs[SEG_SS].clone();
    for k in 0..nw {
        let lo_bit = k * 16;
        let hi_bit = lo_bit + 15;
        let wname = smt.fresh("argw");
        smt.define_bv(
            &wname,
            16,
            &format!("((_ extract {hi_bit} {lo_bit}) {sym})"),
        );
        state.mem.write_u16(
            smt,
            &ss,
            &Bv16::Const(base_off.wrapping_add((k * 2) as u16)),
            &Bv16::Sym(wname),
        );
    }
}

/// Read `nw` little-endian 16-bit words from `seg:base_off` and concatenate into a single `nw * 16`-bit SMT term.
fn read_wide_sym(smt: &mut SmtBuilder, state: &mut CpuState, base_off: u16, nw: usize) -> String {
    let ss = state.segs[SEG_SS].clone();
    let mut words = Vec::with_capacity(nw);
    for k in 0..nw {
        let w = state.mem.read_u16(
            smt,
            &ss,
            &Bv16::Const(base_off.wrapping_add((k * 2) as u16)),
        );
        words.push(w.smt());
    }
    let mut acc = words[nw - 1].clone();
    for w in words[..nw - 1].iter().rev() {
        acc = format!("(concat {acc} {w})");
    }
    let res = smt.fresh("wide");
    smt.define_bv(&res, (nw * 16) as u32, &acc);
    res
}

// ============================================================================
// 1. Exact 3-Part Inductive Machine-Code Proof for 32-bit Div/Rem Helpers
// ============================================================================

/// Independent n+1 bit reference for saturation and signed/unsigned
/// ordering. Use arbitrary high bytes on 8-bit inputs and require AX
/// to be zero-extended on return.
pub fn verify_scalar_limits(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    use crate::live_integer::{CheckedOp, CheckedRhs, checked, minmax, saturate};
    let mut certs = Vec::new();
    for width in [1, 2, 4] {
        let bits = width as u32 * 8;
        let top = bits - 1;
        let x = format!("((_ extract {top} 0) (concat dx0 ax0))");
        let y = if width == 4 {
            "(concat cx0 bx0)".into()
        } else {
            format!("((_ extract {top} 0) cx0)")
        };
        let rhs = if width == 4 {
            CheckedRhs::Pair
        } else {
            CheckedRhs::Register(1)
        };
        for signed in [false, true] {
            for action in ["min", "max", "add", "sub"] {
                let mut code = Segment::default();
                let mut smt = SmtBuilder::new("QF_BV");
                let st = make_initial_state_bv(&mut smt, 0x8000);
                let spec = if matches!(action, "min" | "max") {
                    let min = action == "min";
                    minmax(&mut code, width, signed, min);
                    let lt = if signed { "bvslt" } else { "bvult" };
                    let (a, b) = if min { (&x, &y) } else { (&y, &x) };
                    format!("(ite ({lt} {x} {y}) {a} {b})")
                } else {
                    let add = action == "add";
                    let op = if add { CheckedOp::Add } else { CheckedOp::Sub };
                    checked(&mut code, width, signed, op, rhs);
                    saturate(&mut code, width, signed, add);
                    let extend = if signed { "sign_extend" } else { "zero_extend" };
                    let math = if add { "bvadd" } else { "bvsub" };
                    smt.define_bv(
                        "exact",
                        bits + 1,
                        &format!("({math} ((_ {extend} 1) {x}) ((_ {extend} 1) {y}))"),
                    );
                    let wrapped = format!("((_ extract {top} 0) exact)");
                    if signed {
                        let min = bv_lit(1 << top, bits);
                        let max = bv_lit((1 << top) - 1, bits);
                        format!(
                            "(ite (bvslt exact ((_ sign_extend 1) {min})) {min}
                                 (ite (bvsgt exact ((_ sign_extend 1) {max})) {max} {wrapped}))"
                        )
                    } else if add {
                        let max = bv_lit(u128::MAX, bits);
                        format!("(ite (bvugt exact ((_ zero_extend 1) {max})) {max} {wrapped})")
                    } else {
                        format!("(ite (bvult {x} {y}) (_ bv0 {bits}) {wrapped})")
                    }
                };
                code.emit(&[0xcb]);
                audit_pure_8086_stream(&code.bytes)?;
                let sum = execute_function(&mut smt, &ExecConfig::new(&code.bytes, 0), st)?;
                let r = sum.returned.ok_or("scalar limit template did not return")?;
                let result = if width == 4 {
                    format!("(concat {} {})", r.regs[REG_DX].smt(), r.regs[REG_AX].smt())
                } else {
                    r.regs[REG_AX].smt()
                };
                let spec = if width == 1 {
                    format!("((_ zero_extend 8) {spec})")
                } else {
                    spec
                };
                smt.assert(&format!(
                    "(not (and {} (not {}) (not {}) (= {result} {spec})
                     (= {} si0) (= {} di0) (= {} bp0) (= {} #x8000)))",
                    r.path_cond.smt(),
                    sum.trapped.smt(),
                    sum.aborted.smt(),
                    r.regs[REG_SI].smt(),
                    r.regs[REG_DI].smt(),
                    r.regs[REG_BP].smt(),
                    r.regs[REG_SP].smt(),
                ));
                let name = format!("limit_{action}_{bits}_signed{signed}");
                certs.push(prove_unsat(&name, smt.as_str(), solver, 30_000)?);
            }
        }
    }
    Ok(certs)
}

/// Live 8086 arithmetic with frame, sign-extended immediate, aliased
/// and disjoint destinations. Compare the stored value, the two overflow
/// flags for add/sub, untouched inputs, and the helper argument layout.
pub fn verify_wide_alu(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    use crate::live_wide::{Op, Value, Wide};
    let mut certs = Vec::new();
    let (bp, sp) = (0x4000u16, 0x8000u16);
    let addr = |off| bp.wrapping_add_signed(off);
    let a = Value::Frame(-32);
    let b = Value::Frame(192);
    let c = Value::Imm(0x0080_ff80_ff7f_007f_ffff_0000_33ff_fffe);
    for nw in [4, 8] {
        let w = Wide::new(nw, 86);
        let bits = nw as u32 * 16;
        let value = |v| match v {
            Value::Frame(-32) => "x".to_string(),
            Value::Frame(192) => "y".to_string(),
            Value::Imm(imm) => bv_lit(imm, bits),
            _ => unreachable!(),
        };
        for (op, spec) in [
            (Op::Add, "bvadd"),
            (Op::Sub, "bvsub"),
            (Op::And, "bvand"),
            (Op::Or, "bvor"),
            (Op::Xor, "bvxor"),
        ] {
            for (case, (dst, lhs, rhs)) in [
                (-176, a, b),
                (-32, a, b),
                (192, a, b),
                (-32, a, a),
                (-32, a, c),
                (-176, a, c),
                (-32, c, a),
                (192, c, Value::Imm(0)),
                (-32, a, Value::Imm(0)),
                (-32, a, Value::Imm(!0)),
            ]
            .into_iter()
            .enumerate()
            {
                let mut code = Segment::default();
                w.binary(&mut code, op, dst, lhs, rhs);
                code.emit(&[0xcb]);
                audit_pure_8086_stream(&code.bytes)?;
                let mut smt = SmtBuilder::new("QF_BV");
                let mut st = make_initial_state_bv(&mut smt, sp);
                st.regs[REG_BP] = Bv16::Const(bp);
                for (sym, off) in [("x", -32), ("y", 192)] {
                    smt.declare_bv(sym, bits);
                    write_wide_sym(&mut smt, &mut st, addr(off), sym, nw as usize);
                }
                let sum = execute_function(&mut smt, &ExecConfig::new(&code.bytes, 0), st)?;
                let mut ret = sum.returned.ok_or("wide arithmetic did not return")?;
                let result = read_wide_sym(&mut smt, &mut ret, addr(dst), nw as usize);
                let (x, y) = (value(lhs), value(rhs));
                let mut terms = vec![
                    ret.path_cond.smt(),
                    format!("(not {})", sum.trapped.smt()),
                    format!("(not {})", sum.aborted.smt()),
                    format!("(= {result} ({spec} {x} {y}))"),
                    format!("(= {} si0)", ret.regs[REG_SI].smt()),
                    format!("(= {} di0)", ret.regs[REG_DI].smt()),
                    format!("(= {} #x4000)", ret.regs[REG_BP].smt()),
                    format!("(= {} #x8000)", ret.regs[REG_SP].smt()),
                ];
                if matches!(op, Op::Add | Op::Sub) {
                    for (flag, ext) in [
                        (&ret.flags.cf, "zero_extend"),
                        (&ret.flags.of, "sign_extend"),
                    ] {
                        terms.push(format!(
                            "(= {} (distinct ((_ {ext} 1) {result})
                             ({spec} ((_ {ext} 1) {x}) ((_ {ext} 1) {y}))))",
                            flag.smt()
                        ));
                    }
                }
                for (sym, off) in [("x", -32), ("y", 192)] {
                    if off != dst {
                        let remaining = read_wide_sym(&mut smt, &mut ret, addr(off), nw as usize);
                        terms.push(format!("(= {remaining} {sym})"));
                    }
                }
                smt.assert(&format!("(not (and {}))", terms.join(" ")));
                let name = format!("wide_{spec}_{bits}_{case}");
                certs.push(prove_unsat(&name, smt.as_str(), solver, 30_000)?);
            }
        }
        let mut code = Segment::default();
        w.push(&mut code, -32);
        code.emit(&[0xcb]);
        audit_pure_8086_stream(&code.bytes)?;
        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_initial_state_bv(&mut smt, sp);
        st.regs[REG_BP] = Bv16::Const(bp);
        smt.declare_bv("x", bits);
        write_wide_sym(&mut smt, &mut st, addr(-32), "x", nw as usize);
        let sum = execute_function(&mut smt, &ExecConfig::new(&code.bytes, 0), st)?;
        let mut ret = sum.returned.ok_or("wide push did not return")?;
        let new_sp = sp - 2 * nw as u16;
        let pushed = read_wide_sym(&mut smt, &mut ret, new_sp, nw as usize);
        smt.assert(&format!(
            "(not (and {} (not {}) (not {}) (= {} (_ bv{new_sp} 16)) (= {pushed} x)))",
            ret.path_cond.smt(),
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.regs[REG_SP].smt(),
        ));
        certs.push(prove_unsat(
            &format!("push_wide_{bits}"),
            smt.as_str(),
            solver,
            30_000,
        )?);
    }
    Ok(certs)
}

/// Symbolically execute the scalar arithmetic templates, including the
/// SI/DI preservation relied on by the pre-386 register allocator.
pub fn verify_scalar_arithmetic(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    use crate::live_integer::{MUL32, MUL32_WORD, div32_word, signed_bias};
    let mut certs = Vec::new();
    let verify = |name: &str, bytes: &[u8], spec: &str, nonzero: bool, short: bool| {
        let mut code = bytes.to_vec();
        code.push(0xcb);
        audit_pure_8086_stream(&code)?;
        let mut smt = SmtBuilder::new("QF_BV");
        let st = make_initial_state_bv(&mut smt, 0x8000);
        let sum = execute_function(&mut smt, &ExecConfig::new(&code, 0), st)?;
        let ret = sum.returned.ok_or("scalar arithmetic did not return")?;
        if nonzero {
            smt.assert("(not (= bx0 #x0000))");
        }
        let ax = ret.regs[REG_AX].smt();
        let dx = ret.regs[REG_DX].smt();
        let result = if short {
            ax
        } else {
            format!("(concat {dx} {ax})")
        };
        let prop = format!(
            "(and {} (not {}) (not {}) (= {result} {spec})
                (= {} si0) (= {} di0) (= {} bp0) (= {} #x8000))",
            ret.path_cond.smt(),
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.regs[REG_SI].smt(),
            ret.regs[REG_DI].smt(),
            ret.regs[REG_BP].smt(),
            ret.regs[REG_SP].smt(),
        );
        smt.assert(&format!("(not {prop})"));
        prove_unsat(name, smt.as_str(), solver, 30_000)
    };
    // Express each limb in the same width as the hardware MUL. This
    // avoids bit-blasting equivalent 16- and 32-bit multipliers.
    let product = |x, y| format!("(bvmul ((_ zero_extend 16) {x}) ((_ zero_extend 16) {y}))");
    let low = product("ax0", "bx0");
    let high_cross = format!("((_ extract 15 0) {})", product("dx0", "bx0"));
    let low_cross = format!("((_ extract 15 0) {})", product("ax0", "cx0"));
    let both = format!("(bvadd {low_cross} {high_cross})");
    for (tag, code, cross) in [
        ("mul32", MUL32, both),
        ("mul32_word", MUL32_WORD, high_cross),
    ] {
        let spec = format!(
            "(concat (bvadd ((_ extract 31 16) {low}) {cross})
                                     ((_ extract 15 0) {low}))"
        );
        certs.push(verify(tag, code, &spec, false, false)?);
    }
    // The low 32 bits of the full product equal the two low-word
    // cross terms and the complete low-limb product.
    certs.push(prove_unsat(
        "mul32_radix_identity",
        r#"
(set-logic QF_NIA)
(declare-const a Int) (declare-const b Int)
(declare-const c Int) (declare-const d Int)
(assert (distinct (* (+ (* a 65536) b) (+ (* c 65536) d))
  (+ (* a c 4294967296) (* (+ (* a d) (* b c)) 65536) (* b d))))
"#,
        solver,
        30_000,
    )?);
    for rem in [false, true] {
        let mut code = Segment::default();
        div32_word(&mut code, rem);
        let upper = "(concat #x0000 dx0)";
        let den = "(concat #x0000 bx0)";
        let tail = format!("(concat ((_ extract 15 0) (bvurem {upper} {den})) ax0)");
        let spec = if rem {
            format!("(concat #x0000 ((_ extract 15 0) (bvurem {tail} {den})))")
        } else {
            format!(
                "(concat ((_ extract 15 0) (bvudiv {upper} {den}))
                             ((_ extract 15 0) (bvudiv {tail} {den})))"
            )
        };
        certs.push(verify(
            if rem { "rem32_word" } else { "div32_word" },
            &code.bytes,
            &spec,
            true,
            false,
        )?);
    }
    for k in 1..=15 {
        for (wide, rem) in [(false, false), (false, true), (true, true)] {
            let mut code = Segment::default();
            signed_bias(&mut code, (1 << k) - 1, wide, rem);
            let (bits, input) = if wide {
                (32, "(concat dx0 ax0)")
            } else {
                (16, "ax0")
            };
            let mask = bv_lit((1 << k) - 1, bits);
            let zero = bv_lit(0, bits);
            let spec = if rem {
                // Remainder takes the dividend sign. Compute magnitude
                // first, independently of the bias-based implementation.
                format!(
                    "(ite (bvslt {input} {zero})
                  (bvneg (bvand (bvneg {input}) {mask})) (bvand {input} {mask}))"
                )
            } else {
                format!("(ite (bvslt {input} {zero}) (bvadd {input} {mask}) {input})")
            };
            let tag = if rem { "rem" } else { "bias" };
            certs.push(verify(
                &format!("signed_{tag}{bits}_shift{k}"),
                &code.bytes,
                &spec,
                false,
                !wide,
            )?);
        }
    }
    Ok(certs)
}

/// Labels come from the same relaxation pass as the opcodes. Check the
/// counter and back edge before cutting the loop for symbolic execution.
/// Symbolically execute the code used by MIR for checked scalar arithmetic.
/// The independent specification extends both inputs to twice the width
/// and tests whether truncating and re-extending preserves that exact value.
/// Cover both observable uses: a branch on the CPU flag, or a boolean in CL.
pub fn verify_checked_scalar(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    use crate::live_integer::{CheckedOp, CheckedRhs, checked, overflow_to_cl};
    let mut certs = Vec::new();
    for width in [1, 2, 4] {
        let bits = width as u32 * 8;
        let last = bits - 1;
        let wide = bits * 2;
        let narrow = |s: &str| format!("((_ extract {last} 0) {s})");
        let reg = if width == 4 {
            CheckedRhs::Pair
        } else {
            CheckedRhs::Register(1)
        };
        for (op, func) in [
            (CheckedOp::Add, "bvadd"),
            (CheckedOp::Sub, "bvsub"),
            (CheckedOp::Mul, "bvmul"),
        ] {
            if width == 4 && op == CheckedOp::Mul {
                continue;
            }
            for signed in [false, true] {
                let ext = if signed { "sign_extend" } else { "zero_extend" };
                let extend = |s: &str| format!("((_ {ext} {bits}) {s})");
                for (tag, rhs) in [
                    ("reg", reg),
                    ("short", CheckedRhs::Frame(-10)),
                    ("long", CheckedRhs::Frame(256)),
                    ("zero", CheckedRhs::Imm(0)),
                    ("neg", CheckedRhs::Imm(0xffff_ff81)),
                    ("high", CheckedRhs::Imm(0x8000_807f)),
                ] {
                    let mut code = Segment::default();
                    let cc = checked(&mut code, width, signed, op, rhs);
                    // The assertion consumes this flag before any boolean conversion.
                    // Save it to a separate byte using a local short conditional skip.
                    code.emit(&[0xb7, 0, 0x70 | (cc ^ 1), 2, 0xb7, 1]); // mov bh,0; j!cc +2; mov bh,1
                    code.emit(overflow_to_cl(cc, false));
                    code.emit(&[0xcb]);
                    audit_pure_8086_stream(&code.bytes)?;
                    let mut smt = SmtBuilder::new("QF_BV");
                    let mut st = make_initial_state_bv(&mut smt, 0x8000);
                    st.regs[REG_BP] = Bv16::Const(0x4000);
                    let y = match rhs {
                        CheckedRhs::Register(_) => narrow("cx0"),
                        CheckedRhs::Pair => "(concat cx0 bx0)".into(),
                        CheckedRhs::Imm(v) => bv_lit(u128::from(v), bits),
                        CheckedRhs::Frame(off) => {
                            smt.declare_bv("mem_rhs", 32);
                            let base = 0x4000u16.wrapping_add(off as u16);
                            write_wide_sym(&mut smt, &mut st, base, "mem_rhs", 2);
                            narrow("mem_rhs")
                        }
                    };
                    let x = narrow("(concat dx0 ax0)");
                    smt.define_bv(
                        "full",
                        wide,
                        &format!("({func} {} {})", extend(&x), extend(&y)),
                    );
                    smt.define_bv("low", bits, &narrow("full"));
                    smt.define_bv(
                        "overflow",
                        8,
                        &format!("(ite (= full {}) #x00 #x01)", extend("low")),
                    );
                    let sum = execute_function(&mut smt, &ExecConfig::new(&code.bytes, 0), st)?;
                    let ret = sum.returned.ok_or("checked arithmetic did not return")?;
                    let value = narrow(&format!(
                        "(concat {} {})",
                        ret.regs[REG_DX].smt(),
                        ret.regs[REG_AX].smt()
                    ));
                    let prop = format!(
                        "(and {} (not {}) (not {}) (= {value} low)
                         (= {} overflow) (= {} overflow)
                         (= {} si0) (= {} di0) (= {} #x4000) (= {} #x8000))",
                        ret.path_cond.smt(),
                        sum.aborted.smt(),
                        sum.trapped.smt(),
                        ret.read_r8(&mut smt, 7).smt(),
                        ret.read_r8(&mut smt, 1).smt(),
                        ret.regs[REG_SI].smt(),
                        ret.regs[REG_DI].smt(),
                        ret.regs[REG_BP].smt(),
                        ret.regs[REG_SP].smt(),
                    );
                    smt.assert(&format!("(not {prop})"));
                    let name = format!("checked_{func}_{bits}_{ext}_{tag}");
                    certs.push(prove_unsat(&name, smt.as_str(), solver, 30_000)?);
                }
            }
        }
    }
    Ok(certs)
}

/// Both low words are arbitrary. Prove the unoptimized and rewritten
/// instructions give the Rust double-word product for either extension,
/// and separately prove the range bound required by checked multiplication.
pub fn verify_word_product(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();
    for signed in [false, true] {
        let ext = if signed { "sign_extend" } else { "zero_extend" };
        let (min, max, low, high) = if signed {
            ("(- 32768)", "32767", "(- 2147483648)", "2147483647")
        } else {
            ("0", "65535", "0", "4294967295")
        };
        let bounds = format!(
            "(set-logic QF_NIA)
            (declare-const x Int) (declare-const y Int)
            (assert (and (<= {min} x) (<= x {max}) (<= {min} y) (<= y {max})))
            (assert (or (< (* x y) {low}) (> (* x y) {high})))"
        );
        certs.push(prove_unsat(
            &format!("word_product_bounds_{ext}"),
            &bounds,
            solver,
            30_000,
        )?);
        for rewrite in [false, true] {
            let mut code = Segment::default();
            code.emit(&[0x99]); // a superseded CWD
            crate::live_integer::word_product(&mut code, -8, 512, signed);
            if rewrite {
                crate::live_peephole::optimize_tail(&mut code, 0);
                if code.bytes.first() == Some(&0x99) {
                    return Err("word multiply no longer eliminates dead CWD".into());
                }
            }
            code.emit(&[0xcb]);
            audit_pure_8086_stream(&code.bytes)?;
            let mut smt = SmtBuilder::new("QF_BV");
            let mut st = make_initial_state_bv(&mut smt, 0x8000);
            st.regs[REG_BP] = Bv16::Const(0x4000);
            for (name, addr) in [("word_x", 0x3ff8), ("word_y", 0x4200)] {
                smt.declare_bv(name, 16);
                write_wide_sym(&mut smt, &mut st, addr, name, 1);
            }
            let sum = execute_function(&mut smt, &ExecConfig::new(&code.bytes, 0), st)?;
            let ret = sum.returned.ok_or("word product did not return")?;
            let prod = format!("(bvmul ((_ {ext} 16) word_x) ((_ {ext} 16) word_y))");
            let prop = format!(
                "(and {} (not {}) (not {}) (= (concat {} {}) {prod})
                 (= {} si0) (= {} di0) (= {} #x4000) (= {} #x8000))",
                ret.path_cond.smt(),
                sum.aborted.smt(),
                sum.trapped.smt(),
                ret.regs[REG_DX].smt(),
                ret.regs[REG_AX].smt(),
                ret.regs[REG_SI].smt(),
                ret.regs[REG_DI].smt(),
                ret.regs[REG_BP].smt(),
                ret.regs[REG_SP].smt(),
            );
            smt.assert(&format!("(not {prop})"));
            let name = format!("word_product_{ext}_rewrite_{rewrite}");
            certs.push(prove_unsat(&name, smt.as_str(), solver, 30_000)?);
        }
    }
    Ok(certs)
}

/// Exercise all distinct constant templates on the strict 8086 and both
/// runtime strategies for every masked count. DX:AX starts symbolic and
/// CX has unrelated upper bits to check that only the low five are used.
pub fn verify_scalar_shifts(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    use crate::live_integer::Shift32;
    let mut certs = Vec::new();
    for (kind, spec) in [
        (Shift32::Left, "bvshl"),
        (Shift32::Logical, "bvlshr"),
        (Shift32::Arithmetic, "bvashr"),
    ] {
        for count in 0..32 {
            let mut variants = Vec::new();
            for speed in [false, true] {
                let mut code = Segment::default();
                kind.variable(&mut code, speed);
                variants.push((if speed { "fast" } else { "compact" }, code));
            }
            let mut encodings = BTreeSet::new();
            for (unroll, small) in [(2, false), (4, false), (7, false), (2, true)] {
                let looped = kind.loop_needed(count, unroll, small);
                let mut code = Segment::default();
                kind.fixed(&mut code, count, false, looped);
                if encodings.insert(code.bytes.clone()) {
                    variants.push((if looped { "loop" } else { "fixed" }, code));
                }
            }
            for (name, mut code) in variants {
                code.emit(&[0xcb]);
                audit_pure_8086_stream(&code.bytes)?;
                let mut smt = SmtBuilder::new("QF_BV");
                let mut st = make_initial_state_bv(&mut smt, 0x8000);
                st.regs[REG_CX] = Bv16::Const(0xade0 | u16::from(count));
                let mut cfg = ExecConfig::new(&code.bytes, 0);
                cfg.max_backedge_visits = Some(32);
                let sum = execute_function(&mut smt, &cfg, st)?;
                let ret = sum.returned.ok_or("scalar shift did not return")?;
                let prop = format!(
                    "(and {} (not {}) (not {}) (not {})
                     (= (concat {} {}) ({spec} (concat dx0 ax0) (_ bv{count} 32)))
                     (= {} si0) (= {} di0) (= {} bp0) (= {} #x8000))",
                    ret.path_cond.smt(),
                    sum.aborted.smt(),
                    sum.trapped.smt(),
                    sum.unroll_overflow.smt(),
                    ret.regs[REG_DX].smt(),
                    ret.regs[REG_AX].smt(),
                    ret.regs[REG_SI].smt(),
                    ret.regs[REG_DI].smt(),
                    ret.regs[REG_BP].smt(),
                    ret.regs[REG_SP].smt(),
                );
                smt.assert(&format!("(not {prop})"));
                let label = format!("shift_{spec}_{name}_{count}");
                certs.push(prove_unsat(&label, smt.as_str(), solver, 30_000)?);
            }
        }
    }
    Ok(certs)
}

/// Verify the actual 8086 byte streams over all input bits and arbitrary
/// initial data registers. For rotations, enumerate the entire period
/// with the high (ignored) bits of the count set. Also check returned
/// count extension, SI/DI, BP, stack balance, traps and termination.
pub fn verify_scalar_bits(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    use crate::live_integer::{BitOp, rotate};
    fn word(bits: u32, hi: &str, lo: &str) -> String {
        match bits {
            8 => format!("((_ extract 7 0) {lo})"),
            16 => lo.into(),
            32 => format!("(concat {hi} {lo})"),
            _ => unreachable!(),
        }
    }
    let mut certs = Vec::new();
    let verify = |label: String, mut code: Segment, count: Option<u16>, size: u32, spec: String| {
        code.emit(&[0xcb]);
        audit_pure_8086_stream(&code.bytes)?;
        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_initial_state_bv(&mut smt, 0x8000);
        if let Some(cx) = count {
            st.regs[REG_CX] = Bv16::Const(cx);
        }
        let mut cfg = ExecConfig::new(&code.bytes, 0);
        cfg.max_backedge_visits = Some(32);
        let sum = execute_function(&mut smt, &cfg, st).map_err(|e| format!("{label}: {e}"))?;
        let ret = sum.returned.ok_or_else(|| format!("{label}: no return"))?;
        let actual = word(size, &ret.regs[REG_DX].smt(), &ret.regs[REG_AX].smt());
        let prop = format!(
            "(and {} (not {}) (not {}) (not {}) (= {actual} {spec})
             (= {} si0) (= {} di0) (= {} bp0) (= {} #x8000))",
            ret.path_cond.smt(),
            sum.aborted.smt(),
            sum.trapped.smt(),
            sum.unroll_overflow.smt(),
            ret.regs[REG_SI].smt(),
            ret.regs[REG_DI].smt(),
            ret.regs[REG_BP].smt(),
            ret.regs[REG_SP].smt(),
        );
        smt.assert(&format!("(not {prop})"));
        prove_unsat(&label, smt.as_str(), solver, 30_000)
    };
    for bits in [8u32, 16, 32] {
        let width = u64::from(bits / 8);
        let x = word(bits, "dx0", "ax0");
        let bit = |i| format!("((_ extract {i} {i}) {x})");
        for (op, name) in [
            (BitOp::Leading, "ctlz"),
            (BitOp::Trailing, "cttz"),
            (BitOp::Population, "ctpop"),
            (BitOp::Reverse, "bitreverse"),
        ] {
            let mut code = Segment::default();
            op.emit(&mut code, width);
            let result = if op == BitOp::Reverse { bits } else { 32 };
            let spec = match op {
                BitOp::Leading | BitOp::Trailing => {
                    let mut s = bv_lit(u128::from(bits), 32);
                    for n in (0..bits).rev() {
                        let i = if op == BitOp::Leading {
                            bits - 1 - n
                        } else {
                            n
                        };
                        s = format!("(ite (= {} #b1) (_ bv{n} 32) {s})", bit(i));
                    }
                    s
                }
                BitOp::Population => (0..bits).fold("#x00000000".to_string(), |sum, i| {
                    format!("(bvadd {sum} ((_ zero_extend 31) {}))", bit(i))
                }),
                BitOp::Reverse => (1..bits).fold(bit(0), |s, i| format!("(concat {s} {})", bit(i))),
            };
            certs.push(verify(format!("{name}_{bits}"), code, None, result, spec)?);
        }
        for (left, dir) in [(true, "rotate_left"), (false, "rotate_right")] {
            for n in 0..bits as u8 {
                for fast in [false, true] {
                    for fixed in [false, true] {
                        let mut code = Segment::default();
                        rotate(&mut code, width, left, fixed.then_some(n | 0xe0), 86, fast);
                        let spec = format!("((_ {dir} {n}) {x})");
                        let label = format!("{dir}_{bits}_{n}_fast{fast}_fixed{fixed}");
                        // The executor requires a concrete CL even after MOV CL,imm
                        // if the initial CH is symbolic. Choose an unrelated initial
                        // count for immediate encodings so a missing MOV is visible.
                        let cx = if fixed {
                            0xad41 ^ u16::from(n)
                        } else {
                            0xffe0 | u16::from(n)
                        };
                        certs.push(verify(label, code, Some(cx), bits, spec)?);
                    }
                }
            }
        }
    }
    Ok(certs)
}

fn divmod32_parts(helper: Helper) -> Result<(EmittedHelper, [usize; 4]), String> {
    let seg = relaxed_helper(helper)?;
    let cuts = ["loop", "after_loop", "narrow", "sign"]
        .map(|tag| seg.label_offset(&format!("{}/{tag}", helper.symbol())));
    let [start, end, narrow, sign] = cuts;
    let code = &seg.bytes;
    let back = (end as isize + i8::from_le_bytes([code[end - 1]]) as isize) as usize;
    if !(start < end && end < narrow && narrow < sign)
        || code[start - 3..start] != [0xb9, 16, 0]
        || code[end - 3..end - 1] != [0x49, 0x75]
        || back != start
    {
        return Err("invalid 16-step division counter or control flow".into());
    }
    Ok((helper_artifact(helper, seg)?, cuts))
}

/// Verify the one- and two-DIV word paths on the emitted bytes. The
/// corresponding integer identity and quotient bounds are proved by
/// MultiLimbAndFloat.div32_word_cascade, including the first DIV bypass.
fn verify_divmod32_word(
    code: &[u8],
    narrow: usize,
    sign: usize,
    rem: bool,
    name: &str,
    solver: SolverKind,
) -> Result<(), String> {
    let mut bytes = code[..sign].to_vec();
    bytes.push(0xcb);
    let mut smt = SmtBuilder::new("QF_BV");
    let st = make_initial_state_bv(&mut smt, 0x8000);
    let sum = execute_function(&mut smt, &ExecConfig::new(&bytes, narrow), st)?;
    let ret = sum.returned.ok_or("word division had no return")?;
    smt.assert("(not (= bx0 #x0000))");
    smt.define_bv("den", 32, "(concat #x0000 bx0)");
    smt.define_bv("upper", 32, "(concat #x0000 dx0)");
    smt.define_bv(
        "qh",
        16,
        "(ite (bvult dx0 bx0) #x0000 ((_ extract 15 0) (bvudiv upper den)))",
    );
    smt.define_bv(
        "rh",
        16,
        "(ite (bvult dx0 bx0) dx0 ((_ extract 15 0) (bvurem upper den)))",
    );
    smt.define_bv("tail", 32, "(concat rh ax0)");
    // DIV returns word results. In the integer proof tail % d < d and
    // d is a nonzero word, so the remainder's high word is always zero.
    let want = if rem {
        "(concat #x0000 ((_ extract 15 0) (bvurem tail den)))"
    } else {
        "(concat qh ((_ extract 15 0) (bvudiv tail den)))"
    };
    let prop = format!(
        "(and {} (not {}) (not {}) (= (concat {} {}) {want})
          (= {} bp0) (= {} #x8000) (= {} #x2000) (= {} #x2000))",
        ret.path_cond.smt(),
        sum.aborted.smt(),
        sum.trapped.smt(),
        ret.regs[REG_DX].smt(),
        ret.regs[REG_AX].smt(),
        ret.regs[REG_BP].smt(),
        ret.regs[REG_SP].smt(),
        ret.segs[SEG_DS].smt(),
        ret.segs[SEG_SS].smt(),
    );
    smt.assert(&format!("(not {prop})"));
    prove_unsat(
        &format!("{name}/word_division"),
        smt.as_str(),
        solver,
        30_000,
    )?;
    Ok(())
}

/// Decompose the live helper at the word path, wide loop and sign restore.
/// The prelude handles zero, normalizes signs and either returns a trivial
/// magnitude, dispatches to hardware DIV, or seeds the 16-step wide loop.
/// The loop step and both exits are checked independently.
pub fn verify_divmod32(helper: Helper, solver: SolverKind) -> Result<ProofCert, String> {
    let (signed, rem) = match helper {
        Helper::Udiv32 => (false, false),
        Helper::Urem32 => (false, true),
        Helper::Sdiv32 => (true, false),
        Helper::Srem32 => (true, true),
        _ => return Err("verify_divmod32 expects a 32-bit div/rem helper".into()),
    };

    let ((code, entry_pc, far_calls), [loop_pc, after_loop_pc, narrow, sign]) =
        divmod32_parts(helper)?;
    let sp0: u16 = 0x8000;
    let bp_val: u16 = sp0 - 2;

    // Phase 1: Pre-loop ACTUAL bytes
    {
        // Cut at all three destinations without moving a single branch.
        // CX=16 is the live loop counter. The stubs return distinct tags.
        let mut pre_code = code.clone();
        pre_code[loop_pc] = 0xcb;
        pre_code[narrow..narrow + 4].copy_from_slice(&[0xb9, 17, 0, 0xcb]);
        pre_code[sign..sign + 4].copy_from_slice(&[0xb9, 18, 0, 0xcb]);
        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_initial_state_bv(&mut smt, sp0);
        smt.declare_bv("a", 32);
        smt.declare_bv("b", 32);
        write_wide_sym(&mut smt, &mut st, sp0 + 4, "b", 2);
        write_wide_sym(&mut smt, &mut st, sp0 + 8, "a", 2);

        let mut cfg = ExecConfig::new(&pre_code, entry_pc);
        cfg.far_calls = far_calls;
        let sum = execute_function(&mut smt, &cfg, st)?;
        let mut ret = sum.returned.ok_or("divmod32 pre-loop had no return")?;

        let ss = ret.segs[SEG_SS].clone();
        let b_hi = ret.mem.read_u16(&mut smt, &ss, &Bv16::Const(bp_val + 8));
        let q_init = format!(
            "(concat {} {})",
            ret.regs[REG_DX].smt(),
            ret.regs[REG_AX].smt()
        );
        let r_init = format!(
            "(concat {} {})",
            ret.regs[REG_DI].smt(),
            ret.regs[REG_SI].smt()
        );
        let b_init = format!("(concat {} {})", b_hi.smt(), ret.regs[REG_BX].smt());

        let abs_a = if signed {
            "(ite (= (bvand a #x80000000) #x00000000) a (bvneg a))"
        } else {
            "a"
        };
        let abs_b = if signed {
            "(ite (= (bvand b #x80000000) #x00000000) b (bvneg b))"
        } else {
            "b"
        };
        let sign_ok = if signed {
            let sslot = ret.mem.read_u16(&mut smt, &ss, &Bv16::Const(bp_val - 2));
            let a_neg = "(not (= (bvand a #x80000000) #x00000000))";
            let b_neg = "(not (= (bvand b #x80000000) #x00000000))";
            let exp = if rem {
                a_neg.to_string()
            } else {
                format!("(xor {a_neg} {b_neg})")
            };
            format!("(= (= ((_ extract 15 15) {}) #b1) {exp})", sslot.smt())
        } else {
            "true".to_string()
        };

        smt.define_bv("a_mag", 32, abs_a);
        smt.define_bv("b_mag", 32, abs_b);
        let tag = ret.regs[REG_CX].smt();
        let small = if rem { "a_mag" } else { "#x00000000" };
        let prop = format!(
            "(and
              (=> (= b #x00000000) (and {} (not {})))
              (=> (not (= b #x00000000)) (and
                (not {}) {} (not {})
                (= {b_init} b_mag)
                (ite (bvult b_mag #x00010000)
                  (and (= {tag} #x0011) (= {q_init} a_mag))
                  (ite (bvult ((_ extract 31 16) a_mag) ((_ extract 31 16) b_mag))
                    (and (= {tag} #x0012) (= {q_init} {small}) (bvult a_mag b_mag))
                    (and (= {tag} #x0010)
                      (= ((_ extract 15 0) {q_init}) ((_ extract 15 0) a_mag))
                      (= {r_init} (bvlshr a_mag #x00000010))
                      (bvult {r_init} b_mag))))
                (= {} {}) (= {} {}) {sign_ok}
              ))
            )",
            sum.aborted.smt(),
            ret.path_cond.smt(),
            sum.aborted.smt(),
            ret.path_cond.smt(),
            sum.trapped.smt(),
            ret.regs[REG_BP].smt(),
            bv_lit(bp_val as u128, 16),
            ret.regs[REG_SP].smt(),
            bv_lit((bp_val - if signed { 2 } else { 0 }) as u128, 16),
        );
        smt.assert(&format!("(not {prop})"));
        prove_unsat(
            &format!("{}/pre_loop", helper.symbol()),
            smt.as_str(),
            solver,
            30_000,
        )?;
    }

    verify_divmod32_word(&code, narrow, sign, rem, helper.symbol(), solver)?;

    // Phase 2: Single-iteration inductive step on ACTUAL bytes [loop_pc .. dec cx]
    verify_divmod32_loop_body(&code, loop_pc, after_loop_pc, helper.symbol(), solver)?;

    // The early exit and word path already have the desired magnitude.
    // The wide path selects DI:SI (remainder) or zero-extended AX.
    let verify_exit = |start, raw_src: &str, part: &str| -> Result<ProofCert, String> {
        let mut smt = SmtBuilder::new("QF_BV");
        let locals: u16 = if signed { 2 } else { 0 };
        let mut st = make_initial_state_bv(&mut smt, bp_val - locals);
        st.regs[REG_BP] = Bv16::Const(bp_val);
        let ss = st.segs[SEG_SS].clone();
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val),
            &Bv16::Sym("bp0".into()),
        );
        smt.declare_bv("q_u", 32);
        smt.declare_bv("r_u", 32);
        smt.define_bv("q_lo", 16, "((_ extract 15 0) q_u)");
        smt.define_bv("q_hi", 16, "((_ extract 31 16) q_u)");
        smt.define_bv("r_lo", 16, "((_ extract 15 0) r_u)");
        smt.define_bv("r_hi", 16, "((_ extract 31 16) r_u)");
        st.regs[REG_AX] = Bv16::Sym("q_lo".into());
        st.regs[REG_DX] = Bv16::Sym("q_hi".into());
        st.regs[REG_SI] = Bv16::Sym("r_lo".into());
        st.regs[REG_DI] = Bv16::Sym("r_hi".into());
        if signed {
            smt.declare_bv("sign_w", 16);
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(bp_val - 2),
                &Bv16::Sym("sign_w".into()),
            );
        }

        let sum = execute_function(&mut smt, &ExecConfig::new(&code, start), st)?;
        let ret = sum.returned.ok_or("divmod32 post-loop had no return")?;
        let actual = format!(
            "(concat {} {})",
            ret.regs[REG_DX].smt(),
            ret.regs[REG_AX].smt()
        );
        let spec = if signed {
            format!("(ite (= ((_ extract 15 15) sign_w) #b1) (bvneg {raw_src}) {raw_src})")
        } else {
            raw_src.to_string()
        };
        let prop = format!(
            "(and {} (= {actual} {spec}) (= {} bp0) (= {} {}) (= {} #x2000) (= {} #x2000))",
            ret.path_cond.smt(),
            ret.regs[REG_BP].smt(),
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
            ret.segs[SEG_DS].smt(),
            ret.segs[SEG_SS].smt(),
        );
        smt.assert(&format!("(not {prop})"));
        prove_unsat(
            &format!("{}/{part}", helper.symbol()),
            smt.as_str(),
            solver,
            30_000,
        )
    };
    verify_exit(sign, "q_u", "sign")?;
    let selected = if rem {
        "r_u"
    } else {
        "((_ zero_extend 16) q_lo)"
    };
    verify_exit(after_loop_pc, selected, "post_loop")
}

fn build_divmod32_loop_body_smt(
    code: &[u8],
    loop_pc: usize,
    after_loop_pc: usize,
) -> Result<String, String> {
    let dec_cx_pc = after_loop_pc - 3;
    let mut body_code = code[..dec_cx_pc].to_vec();
    body_code.push(0x49); // dec cx
    body_code.push(0xCB); // RETF after 1 iteration

    let mut smt = SmtBuilder::new("QF_BV");
    let sp0: u16 = 0x8000;
    let bp_val: u16 = sp0 - 2;
    let mut st = make_initial_state_bv(&mut smt, bp_val - 2);
    st.regs[REG_BP] = Bv16::Const(bp_val);
    smt.declare_bv("cx_k", 16);
    st.regs[REG_CX] = Bv16::Sym("cx_k".into());
    smt.declare_bv("q_k", 16);
    smt.declare_bv("r_k", 32);
    smt.declare_bv("b_mag", 32);

    smt.define_bv("r_lo", 16, "((_ extract 15 0) r_k)");
    smt.define_bv("r_hi", 16, "((_ extract 31 16) r_k)");
    smt.define_bv("b_lo", 16, "((_ extract 15 0) b_mag)");
    smt.define_bv("b_hi", 16, "((_ extract 31 16) b_mag)");
    st.regs[REG_AX] = Bv16::Sym("q_k".into());
    st.regs[REG_SI] = Bv16::Sym("r_lo".into());
    st.regs[REG_DI] = Bv16::Sym("r_hi".into());
    st.regs[REG_BX] = Bv16::Sym("b_lo".into());
    let ss = st.segs[SEG_SS].clone();
    st.mem.write_u16(
        &mut smt,
        &ss,
        &Bv16::Const(bp_val + 8),
        &Bv16::Sym("b_hi".into()),
    );

    let sum = execute_function(&mut smt, &ExecConfig::new(&body_code, loop_pc), st)?;
    let ret = sum.returned.ok_or("divmod32 loop body had no return")?;

    let q_next = ret.regs[REG_AX].smt();
    let r_next = format!(
        "(concat {} {})",
        ret.regs[REG_DI].smt(),
        ret.regs[REG_SI].smt()
    );
    let top_bit = "((_ zero_extend 31) ((_ extract 15 15) q_k))";
    let r_sh = format!("(bvor (bvshl r_k #x00000001) {top_bit})");
    let q_sh = "(bvshl q_k #x0001)";
    let can_sub = format!("(bvuge {r_sh} b_mag)");
    let spec_r = format!("(ite {can_sub} (bvsub {r_sh} b_mag) {r_sh})");
    let spec_q = format!("(ite {can_sub} (bvor {q_sh} #x0001) {q_sh})");

    let pre = "(and (bvuge b_mag #x00010000) (bvult r_k b_mag) (bvult r_k #x80000000))";
    let post = format!(
        "(and {} (= {r_next} {spec_r}) (= {q_next} {spec_q}) (bvult {r_next} b_mag)
          (= {} b_lo) (= {} #x7ffe) (= {} #x7ffc) (= {} (bvsub cx_k #x0001)))",
        ret.path_cond.smt(),
        ret.regs[REG_BX].smt(),
        ret.regs[REG_BP].smt(),
        ret.regs[REG_SP].smt(),
        ret.regs[REG_CX].smt(),
    );
    smt.assert(&format!("(and {pre} (not {post}))"));
    Ok(smt.finish())
}

fn verify_divmod32_loop_body(
    code: &[u8],
    loop_pc: usize,
    after_loop_pc: usize,
    name: &str,
    solver: SolverKind,
) -> Result<ProofCert, String> {
    let smt = build_divmod32_loop_body_smt(code, loop_pc, after_loop_pc)?;
    prove_unsat(&format!("{name}/loop_inductive_step"), &smt, solver, 30_000)
}

// ============================================================================
// 2. Exact Whole-Function SMT Equivalence for 32-bit Overflowing Multiply
// ============================================================================

/// Formally verify ACTUAL emitted machine code of `UmulOvf32` and `SmulOvf32` in pure `QF_BV`
/// via exact `mul16_log` operand-match + carry-chain proof on BOTH Z3 and CVC5 (`UNSAT`)!
///
/// Proves TWO conjuncts simultaneously:
/// 1. Every executed 8086 `MUL` instruction receives the exact `(a_i, b_j)` limb pair of `(|a|, |b|)`.
/// 2. For ALL 32-bit values of the logged hardware products `p_0..p_3`, the emitted carry chain,
///    signed abs/negation, low-32 write, `cwd` overflow check, and ABI preservation equal the exact
///    64-bit schoolbook sum `Σ p_t · 2^{16(i+j)}` (which equals `a * b` by ring distributivity!).
pub fn verify_mul_ovf32(helper: Helper, solver: SolverKind) -> Result<ProofCert, String> {
    let signed = match helper {
        Helper::UmulOvf32 => false,
        Helper::SmulOvf32 => true,
        _ => return Err("verify_mul_ovf32 expects UmulOvf32 or SmulOvf32".into()),
    };

    let (code, entry_pc, far_calls) = emit_live_helper(helper)?;
    let mut smt = SmtBuilder::new("QF_BV");
    let sp0: u16 = 0x8000;
    let dst_ptr: u16 = 0x4000;
    let mut st = make_initial_state_bv(&mut smt, sp0);
    smt.declare_bv("a", 32);
    smt.declare_bv("b", 32);

    let ss = st.segs[SEG_SS].clone();
    st.mem
        .write_u16(&mut smt, &ss, &Bv16::Const(sp0 + 4), &Bv16::Const(dst_ptr));
    write_wide_sym(&mut smt, &mut st, sp0 + 6, "b", 2);
    write_wide_sym(&mut smt, &mut st, sp0 + 10, "a", 2);

    let mut cfg = ExecConfig::new(&code, entry_pc);
    cfg.far_calls = far_calls;
    cfg.abstract_mul16 = true;
    let summary = execute_function(&mut smt, &cfg, st)?;
    let mut ret = summary
        .returned
        .ok_or_else(|| format!("{} had no returning path!", helper.symbol()))?;

    if summary.mul16_log.len() != 4 {
        return Err(format!(
            "{} expected 4 MUL ops, got {}",
            helper.symbol(),
            summary.mul16_log.len()
        ));
    }

    let actual_prod = read_wide_sym(&mut smt, &mut ret, dst_ptr, 2);
    let actual_ovf = ret.regs[REG_AX].smt();

    if signed {
        smt.define_bv(
            "am",
            32,
            "(ite (= (bvand a #x80000000) #x00000000) a (bvneg a))",
        );
        smt.define_bv(
            "bm",
            32,
            "(ite (= (bvand b #x80000000) #x00000000) b (bvneg b))",
        );
    } else {
        smt.define_bv("am", 32, "a");
        smt.define_bv("bm", 32, "b");
    }

    let mut operand_checks = Vec::new();
    let mut sum_expr = bv_lit(0, 64);
    let mut idx = 0usize;
    for i in 0..2usize {
        for j in 0..2usize {
            let ev = &summary.mul16_log[idx];
            idx += 1;
            let ai = format!("((_ extract {} {}) am)", i * 16 + 15, i * 16);
            let bj = format!("((_ extract {} {}) bm)", j * 16 + 15, j * 16);
            operand_checks.push(format!(
                "(and (= {} {ai}) (= {} {bj}))",
                ev.ax_in.smt(),
                ev.src_in.smt()
            ));
            let shift_bits = ((i + j) * 16) as u128;
            let sh = smt.fresh("sh64");
            smt.define_bv(
                &sh,
                64,
                &format!(
                    "(bvshl ((_ zero_extend 32) {}) {})",
                    ev.prod_sym,
                    bv_lit(shift_bits, 64)
                ),
            );
            let next_sum = smt.fresh("acc64");
            smt.define_bv(&next_sum, 64, &format!("(bvadd {sum_expr} {sh})"));
            sum_expr = next_sum;
        }
    }

    if signed {
        smt.define_bv(
            "full64",
            64,
            &format!("(ite (xor (not (= (bvand a #x80000000) #x00000000)) (not (= (bvand b #x80000000) #x00000000))) (bvneg {sum_expr}) {sum_expr})"),
        );
    } else {
        smt.define_bv("full64", 64, &sum_expr);
    }
    smt.define_bv("low32", 32, "((_ extract 31 0) full64)");
    let ovf_cond = if signed {
        "(not (= full64 ((_ sign_extend 32) low32)))"
    } else {
        "(not (= ((_ extract 63 32) full64) #x00000000))"
    };
    smt.define_bv("spec_ovf", 16, &format!("(ite {ovf_cond} #x0001 #x0000)"));

    let abi_ok = format!(
        "(and (= {} bp0) (= {} {}) (= {} #x2000) (= {} #x2000))",
        ret.regs[REG_BP].smt(),
        ret.regs[REG_SP].smt(),
        bv_lit(sp0 as u128, 16),
        ret.segs[SEG_DS].smt(),
        ret.segs[SEG_SS].smt(),
    );

    let prop = format!(
        "(and (not {}) (not {}) {} (and {}) (= {actual_prod} low32) (= {actual_ovf} spec_ovf) {abi_ok})",
        summary.aborted.smt(),
        summary.trapped.smt(),
        ret.path_cond.smt(),
        operand_checks.join(" "),
    );
    smt.assert(&format!("(not {prop})"));

    prove_unsat(helper.symbol(), smt.as_str(), solver, 60_000)
}

// ============================================================================
// 3. Exact Whole-Function SMT Equivalence for ALL 64-bit & 128-bit Shift Helpers
// ============================================================================

/// Symbolic value, all u16 counts, a fixed stack and a separate data
/// segment. Check the actual path up to RETF for every masked count,
/// including the equality needed for the loop-count substitution.
pub fn verify_shift_wide(helper: Helper, solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let (nw, smt_op) = match helper {
        Helper::Shl64 => (4usize, "bvshl"),
        Helper::Shr64 => (4usize, "bvlshr"),
        Helper::Sar64 => (4usize, "bvashr"),
        Helper::Shl128 => (8usize, "bvshl"),
        Helper::Shr128 => (8usize, "bvlshr"),
        Helper::Sar128 => (8usize, "bvashr"),
        _ => return Err("verify_shift_wide expects a 64/128-bit shift helper".into()),
    };
    let bits = (nw * 16) as u32;
    let mask = (bits - 1) as u16;
    let seg = relaxed_helper(helper)?;
    let masked_pc = seg.label_offset(&format!("{}/masked", helper.symbol()));
    let (code, entry_pc, far_calls) = helper_artifact(helper, seg)?;
    let sp0: u16 = 0x8000;
    let mask_reg = if nw == 4 { REG_CX } else { REG_AX };
    let mut certs = Vec::new();
    for q in 0..nw {
        let mut smt = SmtBuilder::new("QF_ABV");
        smt.declare_bv("a", bits);
        smt.declare_bv("upper", 16);
        smt.declare_bv("dst", 16);
        let dst = Bv16::Sym("dst".into());
        let mut violations = Vec::new();
        for r in 0..16 {
            // Disjoint, exhaustive partition of the u16 argument. The
            // upper bits are free even if a later instruction rereads it.
            let k = 16 * q + r;
            let arg = format!("arg{k}");
            smt.define_bv(
                &arg,
                16,
                &format!(
                    "(bvor (bvand upper {}) (_ bv{k} 16))",
                    bv_lit((!mask) as u128, 16)
                ),
            );
            let mut st = make_segmented_state(&mut smt, sp0, k);
            let ss = st.segs[SEG_SS].clone();
            let ds = st.segs[SEG_DS].clone();
            let df = st.flags.df.smt();
            st.mem.write_u16(&mut smt, &ss, &Bv16::Const(sp0 + 4), &dst);
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(sp0 + 6),
                &Bv16::Sym(arg.clone()),
            );
            write_wide_sym(&mut smt, &mut st, sp0 + 8, "a", nw);
            st.mem.writes = Some(Vec::new());
            let mut cfg = ExecConfig::new(&code, entry_pc);
            cfg.far_calls = far_calls.clone();
            cfg.max_backedge_visits = Some(16);
            let mut mid = execute_prefix(&mut smt, &cfg, st, masked_pc)?;
            // Prove this substitution as a conjunct, never as an
            // assumption. A missing or incorrect mask makes it SAT.
            let actual_count = mid.regs[mask_reg].smt();
            mid.regs[mask_reg] = Bv16::Const(k as u16);
            cfg.entry_pc = masked_pc;
            let sum = execute_function(&mut smt, &cfg, mid)?;
            let mut ret = sum.returned.ok_or("shift e2e had no return")?;
            let spec = format!(
                "({smt_op} a ((_ zero_extend {}) (bvand {arg} {})))",
                bits - 16,
                bv_lit(mask as u128, 16),
            );
            let mut terms = vec![
                format!("(= {actual_count} (_ bv{k} 16))"),
                ret.path_cond.smt(),
                format!("(not {})", sum.aborted.smt()),
                format!("(not {})", sum.trapped.smt()),
                format!("(not {})", sum.unroll_overflow.smt()),
                format!("(= {} bp{k})", ret.regs[REG_BP].smt()),
                format!("(= {} #x8000)", ret.regs[REG_SP].smt()),
                format!("(= {} si{k})", ret.regs[REG_SI].smt()),
                format!("(= {} di{k})", ret.regs[REG_DI].smt()),
                format!("(= {} #x2000)", ret.segs[SEG_SS].smt()),
                format!("(= {} #x3000)", ret.segs[SEG_DS].smt()),
                format!("(= {} #x4000)", ret.segs[SEG_ES].smt()),
                format!("(=> (not {df}) (not {}))", ret.flags.df.smt()),
            ];
            // An ordered trace is stronger than sampling two guards:
            // every data write is at dst+i and has exactly the specified
            // byte. The only other writes allowed are the private input
            // copy, saved registers and a temporary segment push.
            let writes = ret
                .mem
                .writes
                .take()
                .ok_or("shift trace lost at a path merge")?;
            let mut out = 0u32;
            for (seg, off, byte) in writes {
                if seg == ss {
                    let Bv16::Const(addr) = off else {
                        return Err("symbolic stack write in wide shift".into());
                    };
                    let saved = sp0 - (if nw == 4 { 6 } else { 12 })..sp0;
                    let arg = sp0 + 8..sp0 + 8 + 2 * nw as u16;
                    if !(saved.contains(&addr) || (nw == 8 && arg.contains(&addr))) {
                        return Err(format!("unexpected stack write {addr:04x}"));
                    }
                } else if seg == ds && out < bits / 8 {
                    let lo = out * 8;
                    terms.push(format!("(= {} (bvadd dst (_ bv{out} 16)))", off.smt()));
                    terms.push(format!(
                        "(= {} ((_ extract {} {lo}) {spec}))",
                        byte.smt(),
                        lo + 7
                    ));
                    out += 1;
                } else {
                    return Err(format!("extra or unclassified store {seg:?}:{off:?}"));
                }
            }
            if out != bits / 8 {
                return Err(format!("wrote {out} bytes for shift width {bits}"));
            }
            violations.push(format!("(not (and {}))", terms.join(" ")));
        }
        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            &format!("{}/e2e_words_{q}_residual_0_to_15", helper.symbol()),
            smt.as_str(),
            solver,
            60_000,
        )?);
    }
    Ok(certs)
}

pub(crate) fn make_segmented_state(smt: &mut SmtBuilder, sp: u16, k: usize) -> CpuState {
    let regs = ["ax", "cx", "dx", "bx", "sp", "bp", "si", "di"].map(|name| {
        if name == "sp" {
            return Bv16::Const(sp);
        }
        let reg = format!("{name}{k}");
        smt.declare_bv(&reg, 16);
        Bv16::Sym(reg)
    });
    CpuState {
        regs,
        segs: [0x4000, 0x1000, 0x2000, 0x3000].map(Bv16::Const),
        flags: Flags16::fresh_symbolic(smt, &format!("fb{k}")),
        mem: SymMem::new(smt, MemModel::Segmented32, &format!("mb{k}")),
        path_cond: SymBool::Const(true),
        int_log: Vec::new(),
    }
}

/// Execute every applicable 8086 fixed-shift template twice, on an
/// alias and on a separate slot with 16-bit displacement. Check that
/// declining a lowering emits nothing and both output guards survive.
pub fn verify_fixed_shifts(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    use crate::live_wide::{ScaleOp, Shift, Wide};
    let mut certs = Vec::new();
    for nw in [4i16, 8] {
        let bits = nw as u32 * 16;
        let wide = Wide::new(nw, 86);
        for (op, spec) in [
            (Shift::Left, "bvshl"),
            (Shift::Logical, "bvlshr"),
            (Shift::Arithmetic, "bvashr"),
        ] {
            for dst in [-32i16, 193] {
                let mut smt = SmtBuilder::new("QF_ABV");
                smt.declare_bv("x", bits);
                let mut checks = Vec::new();
                for n in 0..bits as u8 {
                    let mut code = Segment::default();
                    let ok = wide.fixed_shift(&mut code, dst, -32, op, n);
                    if ok != (n == 1 || n % 16 == 0 || n >= bits as u8 - 16) {
                        return Err(format!("unexpected shift selection at {bits}/{op:?}/{n}"));
                    }
                    if !ok {
                        if !code.bytes.is_empty() {
                            return Err("declined shift emitted partial code".into());
                        }
                        continue;
                    }
                    // Verify that the power-of-two selector really dispatches
                    // to the bytes proved below. Both unit operations use Left(0).
                    for (kind, direction) in
                        [(ScaleOp::Mul, Shift::Left), (ScaleOp::Div, Shift::Logical)]
                    {
                        if op != (if n == 0 { Shift::Left } else { direction }) {
                            continue;
                        }
                        for speed in [false, true] {
                            let selected = wide
                                .scale(kind, false, 1u128 << n, speed)
                                .ok_or("declined power of two")?;
                            if !selected.can_store(dst, -32) || selected.looped() {
                                return Err("bad power of two selection".into());
                            }
                            let mut actual = Segment::default();
                            selected.emit(&mut actual, dst, -32);
                            if actual.bytes != code.bytes {
                                return Err(format!(
                                    "power selector differs at {bits}/{kind:?}/{n}"
                                ));
                            }
                        }
                    }
                    code.emit(&[0xcb]);
                    audit_pure_8086_stream(&code.bytes)?;
                    let mut st = make_segmented_state(&mut smt, 0x8000, n as usize);
                    st.regs[REG_BP] = Bv16::Const(0x4000);
                    let base = 0x4000u16.wrapping_add_signed(dst);
                    write_wide_sym(&mut smt, &mut st, 0x3fe0, "x", nw as usize);
                    let ss = st.segs[SEG_SS].clone();
                    let guards = [base - 2, base + 2 * nw as u16].map(|off| {
                        let value = st.mem.read_u16(&mut smt, &ss, &Bv16::Const(off));
                        (off, value)
                    });
                    let sum = execute_function(&mut smt, &ExecConfig::new(&code.bytes, 0), st)?;
                    let mut ret = sum.returned.ok_or("fixed shift did not return")?;
                    let result = read_wide_sym(&mut smt, &mut ret, base, nw as usize);
                    let amount = bv_lit(n as u128, bits);
                    checks.push(format!(
                        "(and {} (not {}) (not {}) (not {}) (= {result} ({spec} x {amount}))
                         (= {} si{n}) (= {} di{n}) (= {} #x4000) (= {} #x8000))",
                        ret.path_cond.smt(),
                        sum.aborted.smt(),
                        sum.trapped.smt(),
                        sum.unroll_overflow.smt(),
                        ret.regs[REG_SI].smt(),
                        ret.regs[REG_DI].smt(),
                        ret.regs[REG_BP].smt(),
                        ret.regs[REG_SP].smt(),
                    ));
                    if dst != -32 {
                        let src = read_wide_sym(&mut smt, &mut ret, 0x3fe0, nw as usize);
                        checks.push(format!("(= {src} x)"));
                    }
                    for (off, before) in guards {
                        let after = ret.mem.read_u16(&mut smt, &ss, &Bv16::Const(off));
                        checks.push(format!("(= {} {})", before.smt(), after.smt()));
                    }
                }
                smt.assert(&format!("(not (and {}))", checks.join(" ")));
                certs.push(prove_unsat(
                    &format!("fixed_{spec}_{bits}_dst_{dst}"),
                    smt.as_str(),
                    solver,
                    30_000,
                )?);
            }
        }
    }
    Ok(certs)
}

mod division;
mod scale;

/// Check the emitted word recurrences and all supported digit positions.
pub fn verify_constant_digits(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    scale::verify(solver)
}

/// Check all 64/128-bit div/rem entries against the word and restoring
/// recurrences, including both modes of the shared entry and the ABI.
pub fn verify_divmod_wide_inductive(
    helper: Helper,
    solver: SolverKind,
) -> Result<ProofCert, String> {
    division::verify(helper, solver)
}

/// Satisfiable counterexamples to corrupted instructions and a misrouted entry.
pub fn verify_wide_division_mutations(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    division::mutations(solver)
}

// ============================================================================
// 5. Exact Whole-Function QF_UFBV Proofs for ALL 64-bit & 128-bit Mul Helpers
// ============================================================================

/// Formally verify ACTUAL emitted machine code of `Mul64`, `UmulOvf64`, `SmulOvf64`,
/// `Mul128`, `UmulOvf128`, `SmulOvf128` via **Exact 3-Part Transitive Machine-Code Proof**
/// in pure `QF_BV` on BOTH Z3 and CVC5 (`UNSAT`)!
///
/// 1. **Pre-mul ACTUAL bytes**: proves `a_buf == |a|`, `b_buf == |b|`, `R == 0`, `sign_slot` exact.
/// 2. **Per-partial-product ACTUAL bytes** (EVERY `(i, j)` in `0..nw × 0..nw`!):
///    For each `(i, j)` executed by the emitted machine code (unrolled for 64-bit, `inner..next_j`
///    loop body incl. `carry_loop` for 128-bit), proves on arbitrary symbolic `R_before` (64/128/256 bits)
///    and arbitrary `p_ij: BV32`:
///    - If `wide || i + j < nw`: executes exact `MUL` on `(|a|_i, |b|_j)` and updates
///      `R_after == (R_before + (p_ij << 16*(i+j))) mod 2^res_bits`!
///    - If `!wide && i + j >= nw`: executes 0 `MUL`s and preserves `R_after == R_before`!
///
///    By finite induction over `(i, j)`, at loop exit `R == (|a| * |b|) mod 2^res_bits`!
/// 3. **Post-mul ACTUAL bytes**: given arbitrary symbolic `R_final` and `sign_slot`, proves exact
///    signed negation, low-`W` write to `*dst`, exact signed/unsigned overflow flag in `AX`, and ABI restoration!
pub fn verify_mul_wide_exact(helper: Helper, solver: SolverKind) -> Result<ProofCert, String> {
    let (nw, overflow) = match helper {
        Helper::Mul64 => (4usize, None),
        Helper::UmulOvf64 => (4usize, Some(false)),
        Helper::SmulOvf64 => (4usize, Some(true)),
        Helper::Mul128 => (8usize, None),
        Helper::UmulOvf128 => (8usize, Some(false)),
        Helper::SmulOvf128 => (8usize, Some(true)),
        _ => return Err("verify_mul_wide_exact expects a 64/128-bit mul helper".into()),
    };
    let wide = overflow.is_some();
    let signed = overflow == Some(true);
    let bits = (nw * 16) as u32;
    let res_words = if wide { nw * 2 } else { nw };
    let res_bits = (res_words * 16) as u32;

    let (code, entry_pc, far_calls) = emit_live_helper(helper)?;
    let sp0: u16 = 0x8000;
    let bp_val: u16 = sp0 - 2;
    let dst_ptr: u16 = 0x4000;
    let b_base: u16 = bp_val.wrapping_add(8);
    let a_base: u16 = bp_val.wrapping_add(8 + (nw as u16) * 2);
    let res_base: u16 = bp_val.wrapping_sub((res_words as u16) * 2);
    let sign_slot: u16 = res_base.wrapping_sub(2);
    let locals: u16 = (if signed {
        res_words * 2 + 2
    } else {
        res_words * 2
    }) as u16;

    // Locate `mul_start_pc` right after zeroing the last accumulator slot `mov word [bp-2], 0` (`C7 46 FE 00 00`).
    let zero_last_pat = [0xC7u8, 0x46, 0xFE, 0x00, 0x00];
    let zero_last_pos = code
        .windows(5)
        .position(|w| w == zero_last_pat)
        .ok_or_else(|| format!("{}: missing `mov word [bp-2], 0`", helper.symbol()))?;
    let mul_start_pc = zero_last_pos + 5;

    // Locate `post_mul_pc`:
    //   signed: `test word [bp+sign_slot], 0x8000` (`F7 46 <sign_slot_i8> 00 80`) after `mul_start_pc`
    //   unsigned: `mov bx, [bp+6]` (`8B 5E 06`) after `mul_start_pc`
    let post_mul_pc = if signed {
        let sdisp = (-(res_words as i16 * 2 + 2)) as i8 as u8;
        let pat = [0xF7u8, 0x46, sdisp, 0x00, 0x80];
        code[mul_start_pc..]
            .windows(5)
            .position(|w| w == pat)
            .map(|p| mul_start_pc + p)
            .ok_or_else(|| format!("{}: missing signed post-mul test", helper.symbol()))?
    } else {
        let pat = [0x8Bu8, 0x5E, 0x06];
        code[mul_start_pc..]
            .windows(3)
            .position(|w| w == pat)
            .map(|p| mul_start_pc + p)
            .ok_or_else(|| format!("{}: missing `mov bx, [bp+6]`", helper.symbol()))?
    };

    // --- Phase 1: Pre-mul ACTUAL bytes [entry_pc .. mul_start_pc) ---
    {
        let mut pre_code = code[..mul_start_pc].to_vec();
        pre_code.push(0xCB);
        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_initial_state_bv(&mut smt, sp0);
        smt.declare_bv("a", bits);
        smt.declare_bv("b", bits);
        let ss = st.segs[SEG_SS].clone();
        st.mem
            .write_u16(&mut smt, &ss, &Bv16::Const(sp0 + 4), &Bv16::Const(dst_ptr));
        write_wide_sym(&mut smt, &mut st, sp0 + 6, "b", nw);
        write_wide_sym(&mut smt, &mut st, sp0 + 6 + (nw as u16) * 2, "a", nw);

        let mut cfg = ExecConfig::new(&pre_code, entry_pc);
        cfg.far_calls = far_calls;
        let sum = execute_function(&mut smt, &cfg, st)?;
        let mut ret = sum.returned.ok_or("mul pre-phase had no return")?;

        let a_out = read_wide_sym(&mut smt, &mut ret, a_base, nw);
        let b_out = read_wide_sym(&mut smt, &mut ret, b_base, nw);
        let r_out = read_wide_sym(&mut smt, &mut ret, res_base, res_words);
        let zero_w = bv_lit(0, bits);
        let zero_r = bv_lit(0, res_bits);
        let smask = bv_lit(1u128 << (bits - 1), bits);
        let abs_a = if signed {
            format!("(ite (= (bvand a {smask}) {zero_w}) a (bvneg a))")
        } else {
            "a".into()
        };
        let abs_b = if signed {
            format!("(ite (= (bvand b {smask}) {zero_w}) b (bvneg b))")
        } else {
            "b".into()
        };
        let sign_ok = if signed {
            let sslot = ret.mem.read_u16(&mut smt, &ss, &Bv16::Const(sign_slot));
            let a_neg = format!("(not (= (bvand a {smask}) {zero_w}))");
            let b_neg = format!("(not (= (bvand b {smask}) {zero_w}))");
            format!(
                "(= (= ((_ extract 15 15) {}) #b1) (xor {a_neg} {b_neg}))",
                sslot.smt()
            )
        } else {
            "true".to_string()
        };
        let prop = format!(
            "(and {} (= {a_out} {abs_a}) (= {b_out} {abs_b}) (= {r_out} {zero_r}) (= {} {}) {sign_ok})",
            ret.path_cond.smt(),
            ret.regs[REG_BP].smt(),
            bv_lit(bp_val as u128, 16),
        );
        smt.assert(&format!("(not {prop})"));
        prove_unsat(
            &format!("{}/pre_mul", helper.symbol()),
            smt.as_str(),
            solver,
            30_000,
        )?;
    }

    // --- Phase 2: Per-partial-product ACTUAL bytes [mul_start_pc .. post_mul_pc) ---
    if nw == 4 {
        // Unrolled 64-bit schoolbook: locate every `(i, j)` block starting with
        // `mov ax, [bp+a_base+2i]; mul word [bp+b_base+2j]` (`8B 46 <a_off> F7 66 <b_off>`).
        let mut pairs = Vec::new();
        for i in 0..4usize {
            let j_lim = if wide { 4 } else { 4 - i };
            for j in 0..j_lim {
                pairs.push((i, j));
            }
        }
        let mut starts = Vec::with_capacity(pairs.len());
        let mut scan = mul_start_pc;
        for &(i, j) in &pairs {
            let a_off = (8 + nw * 2 + i * 2) as u8;
            let b_off = (8 + j * 2) as u8;
            let pat = [0x8Bu8, 0x46, a_off, 0xF7, 0x66, b_off];
            let found = code[scan..post_mul_pc]
                .windows(6)
                .position(|w| w == pat)
                .map(|p| scan + p)
                .ok_or_else(|| format!("{}: missing (i={i}, j={j}) block", helper.symbol()))?;
            starts.push(found);
            scan = found + 6;
        }

        // Verify ALL partial-product blocks in ONE compact QF_BV query (each block gets its own
        // independent symbolic R_in, a_i, b_j, p_ij -> O(1) linear 64/128-bit add per block!)
        let mut smt = SmtBuilder::new("QF_BV");
        let mut violations = Vec::new();
        for (idx, &(i, j)) in pairs.iter().enumerate() {
            let blk_start = starts[idx];
            let blk_end = if idx + 1 < starts.len() {
                starts[idx + 1]
            } else {
                post_mul_pc
            };
            let mut blk_code = code[..blk_end].to_vec();
            blk_code.push(0xCB);

            let tag = format!("s{idx}");
            let r_in = format!("r_{tag}");
            let a_in = format!("a_{tag}");
            let b_in = format!("b_{tag}");
            smt.declare_bv(&r_in, res_bits);
            smt.declare_bv(&a_in, bits);
            smt.declare_bv(&b_in, bits);

            let mut st = CpuState {
                regs: [
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(bp_val - locals),
                    Bv16::Const(bp_val),
                    Bv16::Const(0),
                    Bv16::Const(0),
                ],
                segs: [
                    Bv16::Const(0x2000),
                    Bv16::Const(0x1000),
                    Bv16::Const(0x2000),
                    Bv16::Const(0x2000),
                ],
                flags: Flags16::fresh_symbolic(&mut smt, &format!("fl_{tag}")),
                mem: SymMem::new(&mut smt, MemModel::Flat16Bv, &format!("m_{tag}")),
                path_cond: SymBool::Const(true),
                int_log: Vec::new(),
            };
            write_wide_sym(&mut smt, &mut st, res_base, &r_in, res_words);
            write_wide_sym(&mut smt, &mut st, a_base, &a_in, nw);
            write_wide_sym(&mut smt, &mut st, b_base, &b_in, nw);

            let mut cfg = ExecConfig::new(&blk_code, blk_start);
            cfg.abstract_mul16 = true;
            let sum = execute_function(&mut smt, &cfg, st)?;
            let mut ret = sum.returned.ok_or("mul64 step had no return")?;
            if sum.mul16_log.len() != 1 {
                return Err(format!(
                    "mul64 step ({i},{j}) expected 1 MUL, got {}",
                    sum.mul16_log.len()
                ));
            }
            let ev = &sum.mul16_log[0];
            let r_out = read_wide_sym(&mut smt, &mut ret, res_base, res_words);
            let ai = format!("((_ extract {} {}) {a_in})", i * 16 + 15, i * 16);
            let bj = format!("((_ extract {} {}) {b_in})", j * 16 + 15, j * 16);
            let shift_bits = ((i + j) * 16) as u128;
            let spec_r = format!(
                "(bvadd {r_in} (bvshl ((_ zero_extend {}) {}) {}))",
                res_bits - 32,
                ev.prod_sym,
                bv_lit(shift_bits, res_bits),
            );
            let ok = format!(
                "(and (= {} {ai}) (= {} {bj}) (= {r_out} {spec_r}) (= {} {}))",
                ev.ax_in.smt(),
                ev.src_in.smt(),
                ret.regs[REG_BP].smt(),
                bv_lit(bp_val as u128, 16),
            );
            violations.push(format!("(not {ok})"));
        }
        smt.assert(&format!("(or {})", violations.join(" ")));
        prove_unsat(
            &format!("{}/all_partial_products", helper.symbol()),
            smt.as_str(),
            solver,
            60_000,
        )?;
    } else {
        // 128-bit nested loop (`nw == 8`):
        // Verify loop header `xor si,si; xor di,di` (`31 F6 31 FF`) -> `inner_pc`, and inner step
        // ends with `add di, 2; cmp di, 16; jb inner` (`83 C7 02 83 FF 10 72 ..`), followed by
        // `add si, 2; cmp si, 16; jb outer` (`83 C6 02 83 FE 10 72 ..`) right before `post_mul_pc`!
        if code[mul_start_pc..mul_start_pc + 4] != [0x31, 0xF6, 0x31, 0xFF] {
            return Err(format!(
                "{}: unexpected 128-bit loop prologue",
                helper.symbol()
            ));
        }
        let inner_pc = mul_start_pc + 4;
        let inner_end_pat = [0x83u8, 0xC7, 0x02, 0x83, 0xFF, 0x10];
        let inner_end_pos = code[inner_pc..post_mul_pc]
            .windows(6)
            .position(|w| w == inner_end_pat)
            .map(|p| inner_pc + p)
            .ok_or_else(|| format!("{}: missing `add di, 2; cmp di, 16`", helper.symbol()))?;
        let outer_end_pat = [0x83u8, 0xC6, 0x02, 0x83, 0xFE, 0x10];
        if !code[inner_end_pos..post_mul_pc]
            .windows(6)
            .any(|w| w == outer_end_pat)
        {
            return Err(format!(
                "{}: missing `add si, 2; cmp si, 16`",
                helper.symbol()
            ));
        }

        if res_bits == 128 {
            // 128-bit non-overflowing (`Mul128`): unrolled carry_loop per row runs fast on BOTH Z3 + CVC5!
            let mut step_code = code[..inner_end_pos + 3].to_vec();
            step_code.push(0xCB);
            for i in 0..8usize {
                let mut smt = SmtBuilder::new("QF_BV");
                let mut violations = Vec::new();
                for j in 0..8usize {
                    let tag = format!("i{i}_j{j}");
                    let r_in = format!("r_{tag}");
                    let a_in = format!("a_{tag}");
                    let b_in = format!("b_{tag}");
                    smt.declare_bv(&r_in, res_bits);
                    smt.declare_bv(&a_in, bits);
                    smt.declare_bv(&b_in, bits);

                    let mut st = CpuState {
                        regs: [
                            Bv16::Const(0),
                            Bv16::Const(0),
                            Bv16::Const(0),
                            Bv16::Const(0),
                            Bv16::Const(bp_val - locals),
                            Bv16::Const(bp_val),
                            Bv16::Const((i * 2) as u16),
                            Bv16::Const((j * 2) as u16),
                        ],
                        segs: [
                            Bv16::Const(0x2000),
                            Bv16::Const(0x1000),
                            Bv16::Const(0x2000),
                            Bv16::Const(0x2000),
                        ],
                        flags: Flags16::fresh_symbolic(&mut smt, &format!("fl_{tag}")),
                        mem: SymMem::new(&mut smt, MemModel::Flat16Bv, &format!("m_{tag}")),
                        path_cond: SymBool::Const(true),
                        int_log: Vec::new(),
                    };
                    write_wide_sym(&mut smt, &mut st, res_base, &r_in, res_words);
                    write_wide_sym(&mut smt, &mut st, a_base, &a_in, nw);
                    write_wide_sym(&mut smt, &mut st, b_base, &b_in, nw);

                    let mut cfg = ExecConfig::new(&step_code, inner_pc);
                    cfg.abstract_mul16 = true;
                    let sum = execute_function(&mut smt, &cfg, st)?;
                    let mut ret = sum.returned.ok_or("mul128 inner step had no return")?;
                    let r_out = read_wide_sym(&mut smt, &mut ret, res_base, res_words);
                    let step_active = i + j < 8;
                    let ok = if step_active {
                        if sum.mul16_log.len() != 1 {
                            return Err(format!(
                                "mul128 ({i},{j}) expected 1 MUL, got {}",
                                sum.mul16_log.len()
                            ));
                        }
                        let ev = &sum.mul16_log[0];
                        let ai = format!("((_ extract {} {}) {a_in})", i * 16 + 15, i * 16);
                        let bj = format!("((_ extract {} {}) {b_in})", j * 16 + 15, j * 16);
                        let shift_bits = ((i + j) * 16) as u128;
                        let spec_r = format!(
                            "(bvadd {r_in} (bvshl ((_ zero_extend {}) {}) {}))",
                            res_bits - 32,
                            ev.prod_sym,
                            bv_lit(shift_bits, res_bits),
                        );
                        format!(
                            "(and {} (= {} {ai}) (= {} {bj}) (= {r_out} {spec_r}) (= {} {}) (= {} {}) (= {} {}))",
                            ret.path_cond.smt(),
                            ev.ax_in.smt(),
                            ev.src_in.smt(),
                            ret.regs[REG_SI].smt(),
                            bv_lit((i * 2) as u128, 16),
                            ret.regs[REG_DI].smt(),
                            bv_lit(((j + 1) * 2) as u128, 16),
                            ret.regs[REG_BP].smt(),
                            bv_lit(bp_val as u128, 16),
                        )
                    } else {
                        if !sum.mul16_log.is_empty() {
                            return Err(format!("mul128 ({i},{j}) skipped cell executed MUL!"));
                        }
                        format!(
                            "(and {} (= {r_out} {r_in}) (= {} {}) (= {} {}) (= {} {}))",
                            ret.path_cond.smt(),
                            ret.regs[REG_SI].smt(),
                            bv_lit((i * 2) as u128, 16),
                            ret.regs[REG_DI].smt(),
                            bv_lit(((j + 1) * 2) as u128, 16),
                            ret.regs[REG_BP].smt(),
                            bv_lit(bp_val as u128, 16),
                        )
                    };
                    violations.push(format!("(not {ok})"));
                }
                smt.assert(&format!("(or {})", violations.join(" ")));
                prove_unsat(
                    &format!("{}/inner_row_{i}", helper.symbol()),
                    smt.as_str(),
                    solver,
                    60_000,
                )?;
            }
        } else {
            // 256-bit overflowing 128-bit mul (`UmulOvf128`, `SmulOvf128`):
            // Compositional dual-solver (Z3 + CVC5) proof separating the 2-word partial-product
            // addition from the 1-step inductive `carry_loop` (`lea si,[si+2]; adc [si],0; jc carry_loop`)!
            let lea_adc_pat = [0x8Du8, 0x74, 0x02, 0x83, 0x14, 0x00];
            let lea_adc_pos = code[inner_pc..inner_end_pos]
                .windows(6)
                .position(|w| w == lea_adc_pat)
                .map(|p| inner_pc + p)
                .ok_or_else(|| {
                    format!(
                        "{}: missing carry_loop `lea si,[si+2]; adc [si],0`",
                        helper.symbol()
                    )
                })?;
            let carry_loop_pc = if code[lea_adc_pos - 3] == 0x49 && code[lea_adc_pos - 2] == 0x74 {
                lea_adc_pos - 3
            } else if code[lea_adc_pos - 6] == 0x49 && code[lea_adc_pos - 5] == 0x75 {
                lea_adc_pos - 6
            } else {
                return Err(format!(
                    "{}: unexpected carry_loop header before lea_adc",
                    helper.symbol()
                ));
            };
            let jc_pos = lea_adc_pos + 6;
            if code[jc_pos] != 0x72 {
                return Err(format!(
                    "{}: expected short `jc carry_loop` (0x72) at {jc_pos}",
                    helper.symbol()
                ));
            }
            let jc_target = (jc_pos as isize + 2 + (code[jc_pos + 1] as i8) as isize) as usize;
            if jc_target != carry_loop_pc {
                return Err(format!(
                    "{}: `jc` target {jc_target} != carry_loop_pc {carry_loop_pc}",
                    helper.symbol()
                ));
            }
            let carry_done_pc = jc_pos + 2;
            if code[carry_done_pc..inner_end_pos + 3] != [0x5E, 0x83, 0xC7, 0x02] {
                return Err(format!(
                    "{}: expected `pop si; add di, 2` at carry_done_pc",
                    helper.symbol()
                ));
            }

            // Stage 2A: Inductive 1-step proof of ACTUAL `carry_loop` bytes for ALL `m in 2..=16`!
            {
                let mut loop_step_code = code[..jc_pos].to_vec();
                // Replace backward `jc carry_loop` with `jnc +4; mov dx, 1; retf` -> `carry_done: mov dx, 0; retf`
                loop_step_code.extend_from_slice(&[0x73, 0x04, 0xBA, 0x01, 0x00, 0xCB]);
                let done_stub_pc = loop_step_code.len();
                loop_step_code.extend_from_slice(&[0xBA, 0x00, 0x00, 0xCB]);
                // Retarget `jz carry_done` inside `carry_loop` to `done_stub_pc`
                if code[carry_loop_pc + 1] == 0x74 {
                    let new_rel =
                        (done_stub_pc as isize - (carry_loop_pc as isize + 3)) as i8 as u8;
                    loop_step_code[carry_loop_pc + 2] = new_rel;
                } else {
                    return Err(format!(
                        "{}: expected short `jz carry_done` at carry_loop",
                        helper.symbol()
                    ));
                }

                let mut smt = SmtBuilder::new("QF_BV");
                let mut violations = Vec::new();
                for m in 2..=16usize {
                    let tag = format!("cl_m{m}");
                    let r_in = format!("r_{tag}");
                    smt.declare_bv(&r_in, res_bits);
                    let mut st = CpuState {
                        regs: [
                            Bv16::Const(0),
                            Bv16::Const((17 - m) as u16),
                            Bv16::Const(0),
                            Bv16::Const(0),
                            Bv16::Const(bp_val - locals - 2),
                            Bv16::Const(bp_val),
                            Bv16::Const(res_base.wrapping_add(((m - 1) * 2) as u16)),
                            Bv16::Const(0),
                        ],
                        segs: [
                            Bv16::Const(0x2000),
                            Bv16::Const(0x1000),
                            Bv16::Const(0x2000),
                            Bv16::Const(0x2000),
                        ],
                        flags: Flags16 {
                            cf: SymBool::Const(true),
                            ..Flags16::fresh_symbolic(&mut smt, &format!("fl_{tag}"))
                        },
                        mem: SymMem::new(&mut smt, MemModel::Flat16Bv, &format!("m_{tag}")),
                        path_cond: SymBool::Const(true),
                        int_log: Vec::new(),
                    };
                    write_wide_sym(&mut smt, &mut st, res_base, &r_in, res_words);

                    let sum = execute_function(
                        &mut smt,
                        &ExecConfig::new(&loop_step_code, carry_loop_pc),
                        st,
                    )?;
                    let mut ret = sum.returned.ok_or("mul128 carry_loop had no return")?;
                    let r_out = read_wide_sym(&mut smt, &mut ret, res_base, res_words);
                    let ok = if m == 16 {
                        format!(
                            "(and {} (= {} #x0000) (= {r_out} {r_in}))",
                            ret.path_cond.smt(),
                            ret.regs[REG_DX].smt(),
                        )
                    } else {
                        let bit_m = format!(
                            "(bvshl {} {})",
                            bv_lit(1, res_bits),
                            bv_lit((m * 16) as u128, res_bits)
                        );
                        let bit_m1 = if m + 1 < 16 {
                            format!(
                                "(bvshl {} {})",
                                bv_lit(1, res_bits),
                                bv_lit(((m + 1) * 16) as u128, res_bits)
                            )
                        } else {
                            bv_lit(0, res_bits)
                        };
                        let r_plus_m = format!("(bvadd {r_in} {bit_m})");
                        let r_cont_eq = format!("(= (bvadd {r_out} {bit_m1}) {r_plus_m})");
                        format!(
                            "(and {} (or
                                (and (= {} #x0000) (= {r_out} {r_plus_m}))
                                (and (= {} #x0001) {} (= {} {}) (= {} {}) {r_cont_eq})
                            ))",
                            ret.path_cond.smt(),
                            ret.regs[REG_DX].smt(),
                            ret.regs[REG_DX].smt(),
                            ret.flags.cf.smt(),
                            ret.regs[REG_SI].smt(),
                            bv_lit(res_base.wrapping_add((m * 2) as u16) as u128, 16),
                            ret.regs[REG_CX].smt(),
                            bv_lit((17 - (m + 1)) as u128, 16),
                        )
                    };
                    violations.push(format!("(not {ok})"));
                }
                smt.assert(&format!("(or {})", violations.join(" ")));
                prove_unsat(
                    &format!("{}/carry_loop_inductive", helper.symbol()),
                    smt.as_str(),
                    solver,
                    60_000,
                )?;
            }

            // Stage 2B: Per-row `(i, j)` main body `[inner_pc .. carry_loop_pc)` — ZERO loop unrolling,
            // proves exact partial-product accumulation + handoff to `carry_loop` or `carry_done` on BOTH Z3 + CVC5!
            let mut body_code = code[..carry_done_pc].to_vec();
            // Patch `carry_loop_pc` -> `mov dx, 1; retf` (4 bytes; `carry_loop_pc..carry_done_pc` is 11 bytes)
            // Patch `carry_done_pc` -> `mov dx, 0; retf`
            body_code[carry_loop_pc..carry_loop_pc + 4].copy_from_slice(&[0xBA, 0x01, 0x00, 0xCB]);
            body_code.extend_from_slice(&[0xBA, 0x00, 0x00, 0xCB]);

            for i in 0..8usize {
                let mut smt = SmtBuilder::new("QF_BV");
                let mut violations = Vec::new();
                for j in 0..8usize {
                    let k = i + j;
                    let tag = format!("i{i}_j{j}");
                    let r_in = format!("r_{tag}");
                    let a_in = format!("a_{tag}");
                    let b_in = format!("b_{tag}");
                    smt.declare_bv(&r_in, res_bits);
                    smt.declare_bv(&a_in, bits);
                    smt.declare_bv(&b_in, bits);

                    let mut st = CpuState {
                        regs: [
                            Bv16::Const(0),
                            Bv16::Const(0),
                            Bv16::Const(0),
                            Bv16::Const(0),
                            Bv16::Const(bp_val - locals),
                            Bv16::Const(bp_val),
                            Bv16::Const((i * 2) as u16),
                            Bv16::Const((j * 2) as u16),
                        ],
                        segs: [
                            Bv16::Const(0x2000),
                            Bv16::Const(0x1000),
                            Bv16::Const(0x2000),
                            Bv16::Const(0x2000),
                        ],
                        flags: Flags16::fresh_symbolic(&mut smt, &format!("fl_{tag}")),
                        mem: SymMem::new(&mut smt, MemModel::Flat16Bv, &format!("m_{tag}")),
                        path_cond: SymBool::Const(true),
                        int_log: Vec::new(),
                    };
                    write_wide_sym(&mut smt, &mut st, res_base, &r_in, res_words);
                    write_wide_sym(&mut smt, &mut st, a_base, &a_in, nw);
                    write_wide_sym(&mut smt, &mut st, b_base, &b_in, nw);

                    let mut cfg = ExecConfig::new(&body_code, inner_pc);
                    cfg.abstract_mul16 = true;
                    let sum = execute_function(&mut smt, &cfg, st)?;
                    let mut ret = sum.returned.ok_or("mul128 inner body had no return")?;
                    if sum.mul16_log.len() != 1 {
                        return Err(format!(
                            "mul128 ({i},{j}) expected 1 MUL, got {}",
                            sum.mul16_log.len()
                        ));
                    }
                    let ev = &sum.mul16_log[0];
                    let r_out = read_wide_sym(&mut smt, &mut ret, res_base, res_words);
                    let ss = ret.segs[SEG_SS].clone();
                    let saved_si =
                        ret.mem
                            .read_u16(&mut smt, &ss, &Bv16::Const(bp_val - locals - 2));
                    let ai = format!("((_ extract {} {}) {a_in})", i * 16 + 15, i * 16);
                    let bj = format!("((_ extract {} {}) {b_in})", j * 16 + 15, j * 16);
                    let shift_bits = (k * 16) as u128;
                    let spec_r = format!(
                        "(bvadd {r_in} (bvshl ((_ zero_extend {}) {}) {}))",
                        res_bits - 32,
                        ev.prod_sym,
                        bv_lit(shift_bits, res_bits),
                    );
                    let carry_add = if k + 2 < 16 {
                        format!(
                            "(bvshl {} {})",
                            bv_lit(1, res_bits),
                            bv_lit(((k + 2) * 16) as u128, res_bits)
                        )
                    } else {
                        bv_lit(0, res_bits)
                    };
                    let ok = format!(
                        "(and {} (= {} {ai}) (= {} {bj}) (= {} {}) (= {} {}) (= {} {}) (= {} {})
                              (or
                                (and (= {} #x0000) (= {r_out} {spec_r}))
                                (and (= {} #x0001) {} (= {} {}) (= {} {}) (= (bvadd {r_out} {carry_add}) {spec_r}))
                              ))",
                        ret.path_cond.smt(),
                        ev.ax_in.smt(),
                        ev.src_in.smt(),
                        saved_si.smt(),
                        bv_lit((i * 2) as u128, 16),
                        ret.regs[REG_SP].smt(),
                        bv_lit((bp_val - locals - 2) as u128, 16),
                        ret.regs[REG_DI].smt(),
                        bv_lit((j * 2) as u128, 16),
                        ret.regs[REG_BP].smt(),
                        bv_lit(bp_val as u128, 16),
                        ret.regs[REG_DX].smt(),
                        ret.regs[REG_DX].smt(),
                        ret.flags.cf.smt(),
                        ret.regs[REG_SI].smt(),
                        bv_lit(res_base.wrapping_add(((k + 1) * 2) as u16) as u128, 16),
                        ret.regs[REG_CX].smt(),
                        bv_lit((15 - k) as u128, 16),
                    );
                    violations.push(format!("(not {ok})"));
                }
                smt.assert(&format!("(or {})", violations.join(" ")));
                prove_unsat(
                    &format!("{}/inner_row_{i}", helper.symbol()),
                    smt.as_str(),
                    solver,
                    60_000,
                )?;
            }
        }
    }

    // --- Phase 3: Post-mul ACTUAL bytes [post_mul_pc .. end] ---
    {
        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = make_initial_state_bv(&mut smt, bp_val - locals);
        st.regs[REG_BP] = Bv16::Const(bp_val);
        let ss = st.segs[SEG_SS].clone();
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val),
            &Bv16::Sym("bp0".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(bp_val + 6),
            &Bv16::Const(dst_ptr),
        );
        smt.declare_bv("r_mag", res_bits);
        write_wide_sym(&mut smt, &mut st, res_base, "r_mag", res_words);
        if signed {
            smt.declare_bv("sign_w", 16);
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(sign_slot),
                &Bv16::Sym("sign_w".into()),
            );
        }

        let sum = execute_function(&mut smt, &ExecConfig::new(&code, post_mul_pc), st)?;
        let mut ret = sum.returned.ok_or("mul post-phase had no return")?;
        let actual_lo = read_wide_sym(&mut smt, &mut ret, dst_ptr, nw);
        let actual_ovf = ret.regs[REG_AX].smt();

        if signed {
            smt.define_bv(
                "spec_full",
                res_bits,
                "(ite (= ((_ extract 15 15) sign_w) #b1) (bvneg r_mag) r_mag)",
            );
        } else {
            smt.define_bv("spec_full", res_bits, "r_mag");
        }
        smt.define_bv(
            "spec_lo",
            bits,
            &format!("((_ extract {} 0) spec_full)", bits - 1),
        );
        let ovf_check = match overflow {
            None => "true".to_string(),
            Some(false) => {
                let hi_zero = bv_lit(0, bits);
                format!(
                    "(= {actual_ovf} (ite (not (= ((_ extract {} {}) spec_full) {hi_zero})) #x0001 #x0000))",
                    res_bits - 1,
                    bits
                )
            }
            Some(true) => format!(
                "(= {actual_ovf} (ite (not (= spec_full ((_ sign_extend {bits}) spec_lo))) #x0001 #x0000))"
            ),
        };
        let prop = format!(
            "(and {} (= {actual_lo} spec_lo) {ovf_check} (= {} bp0) (= {} {}) (= {} #x2000) (= {} #x2000))",
            ret.path_cond.smt(),
            ret.regs[REG_BP].smt(),
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
            ret.segs[SEG_DS].smt(),
            ret.segs[SEG_SS].smt(),
        );
        smt.assert(&format!("(not {prop})"));
        prove_unsat(
            &format!("{}/post_mul", helper.symbol()),
            smt.as_str(),
            solver,
            30_000,
        )
    }
}

/// Companion non-vacuity sanity check: deliberately inject a 1-byte bug into `Udiv32`'s
/// emitted bytes (replace `0x40` `inc ax` with `0x90` `nop`!) and confirm Z3 immediately
/// finds a genuine SAT counterexample model!
pub fn verify_non_vacuity_bug_detection() -> Result<String, String> {
    let ((mut code, _, _), [loop_pc, after_loop_pc, _, _]) = divmod32_parts(Helper::Udiv32)?;
    let pos = code[loop_pc..after_loop_pc]
        .iter()
        .position(|&b| b == 0x40)
        .map(|i| loop_pc + i)
        .ok_or("could not locate `inc ax` (0x40) in Udiv32 loop")?;
    code[pos] = 0x90;

    let smt = build_divmod32_loop_body_smt(&code, loop_pc, after_loop_pc)?;
    expect_sat("non_vacuity_mutated_udiv32", &smt, SolverKind::Both, 30_000)
}
