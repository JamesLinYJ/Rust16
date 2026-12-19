//! Live byte checks for multiplication by an integer constant. Verify
//! every bounded chain, including plans that a given tier would reject.
//! Lean's mul_plan_factor turns the independent accumulator expression
//! into a product over the corresponding fixed-width ring.
use crate::helpers_verify::make_initial_state_bv;
use crate::live_product::{self, Form, LIMIT, Step};
use crate::smt::{ProofCert, SmtBuilder, SolverKind, bv_lit, prove_non_vacuous, prove_unsat};
use crate::x86_sym::{
    CpuState, ExecConfig, REG_AX, REG_BP, REG_BX, REG_CX, REG_DI, REG_DX, REG_SI, REG_SP,
    audit_pure_8086_stream, execute_function,
};
use rust16::machine::Segment;
use std::collections::BTreeSet;

fn result(smt: &mut SmtBuilder, state: &CpuState, form: Form) -> String {
    match form {
        Form::Byte => state.read_r8(smt, 0).smt(),
        Form::Word => state.regs[REG_AX].smt(),
        Form::Index => state.regs[REG_SI].smt(),
        Form::Pair => format!(
            "(concat {} {})",
            state.regs[REG_DX].smt(),
            state.regs[REG_AX].smt()
        ),
    }
}

fn check(
    smt: &mut SmtBuilder,
    st: &CpuState,
    mut code: Segment,
    form: Form,
    expected: &str,
) -> Result<String, String> {
    code.emit(&[0xcb]);
    audit_pure_8086_stream(&code.bytes)?;
    let summary = execute_function(smt, &ExecConfig::new(&code.bytes, 0), st.clone())?;
    let ret = summary.returned.ok_or("product did not return")?;
    let actual = result(smt, &ret, form);
    let mut terms = vec![
        ret.path_cond.smt(),
        format!("(not {})", summary.aborted.smt()),
        format!("(not {})", summary.trapped.smt()),
        format!("(not {})", summary.unroll_overflow.smt()),
        format!("(= {actual} {expected})"),
        format!("(= {} #x8000)", ret.regs[REG_SP].smt()),
        format!("(= {} bp0)", ret.regs[REG_BP].smt()),
        format!("(= {} di0)", ret.regs[REG_DI].smt()),
    ];
    terms.push(format!("(= {} si0)", ret.regs[REG_SI].smt()));
    Ok(format!("(and {})", terms.join(" ")))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Part {
    Save,
    Apply(Step),
    Restore,
}

fn saved(smt: &mut SmtBuilder, st: &CpuState, form: Form) -> String {
    match form {
        Form::Byte => st.read_r8(smt, 4).smt(),
        Form::Pair => format!(
            "(concat {} {})",
            st.regs[REG_CX].smt(),
            st.regs[REG_BX].smt()
        ),
        _ => st.regs[REG_DX].smt(),
    }
}

/// Each transition quantifies over an arbitrary accumulator, original
/// factor, and incoming flags. Intermediate carry flags stay inside a
/// single transition. Any other register or stack effect is rejected.
fn transition(
    form: Form,
    part: Part,
    bytes: &[u8],
    solver: SolverKind,
) -> Result<ProofCert, String> {
    use crate::x86_sym::{Bv16, SEG_SS, execute_prefix};
    let mut smt = SmtBuilder::new("QF_BV");
    let pushed = form == Form::Index && part != Part::Save;
    let mut st = make_initial_state_bv(&mut smt, if pushed { 0x7ffe } else { 0x8000 });
    let ss = st.segs[SEG_SS].clone();
    if pushed {
        smt.declare_bv("saved_dx", 16);
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(0x7ffe),
            &Bv16::Sym("saved_dx".into()),
        );
    }
    st.mem.writes = Some(Vec::new());
    let a = result(&mut smt, &st, form);
    let x = saved(&mut smt, &st, form);
    let input_segments = st.segs.clone();
    let spec = match part {
        Part::Save | Part::Restore => a.clone(),
        Part::Apply(Step::Twice) => format!("(bvadd {a} {a})"),
        Part::Apply(Step::Plus) => format!("(bvadd {a} {x})"),
        Part::Apply(Step::Minus) => format!("(bvsub {a} {x})"),
    };
    let keep = match part {
        Part::Save => a,
        Part::Apply(_) => x,
        Part::Restore => "saved_dx".into(),
    };
    audit_pure_8086_stream(bytes)?;
    let mut ret = execute_prefix(&mut smt, &ExecConfig::new(bytes, 0), st, bytes.len())?;
    let writes = ret
        .mem
        .writes
        .take()
        .ok_or("lost product write footprint")?;
    let mut terms = vec![
        ret.path_cond.smt(),
        format!("(= {} {spec})", result(&mut smt, &ret, form)),
        format!("(= {} {keep})", saved(&mut smt, &ret, form)),
        format!("(= {} bp0)", ret.regs[REG_BP].smt()),
        format!("(= {} di0)", ret.regs[REG_DI].smt()),
    ];
    if ret.segs != input_segments || !ret.int_log.is_empty() {
        return Err("unexpected segment or interrupt effect".into());
    }
    if form == Form::Index {
        terms.push(format!("(= {} ax0)", ret.regs[REG_AX].smt()));
    } else {
        terms.push(format!("(= {} si0)", ret.regs[REG_SI].smt()));
    }
    if form != Form::Pair {
        terms.push(format!("(= {} cx0)", ret.regs[REG_CX].smt()));
        terms.push(format!("(= {} bx0)", ret.regs[REG_BX].smt()));
    }
    if form == Form::Byte {
        terms.push(format!("(= {} dx0)", ret.regs[REG_DX].smt()));
    }
    if form == Form::Index && part != Part::Restore {
        let word = ret.mem.read_u16(&mut smt, &ss, &Bv16::Const(0x7ffe));
        let expected = if part == Part::Save {
            "dx0"
        } else {
            "saved_dx"
        };
        terms.push(format!("(= {} {expected})", word.smt()));
        terms.push(format!("(= {} #x7ffe)", ret.regs[REG_SP].smt()));
    } else {
        terms.push(format!("(= {} #x8000)", ret.regs[REG_SP].smt()));
    }
    if form == Form::Index && part == Part::Save {
        if writes.len() != 2
            || writes
                .iter()
                .enumerate()
                .any(|(i, (seg, off, _))| *seg != ss || *off != Bv16::Const(0x7ffe + i as u16))
        {
            return Err("incorrect DX save footprint".into());
        }
    } else if !writes.is_empty() {
        return Err("unexpected product write".into());
    }
    smt.assert(&format!("(not (and {}))", terms.join(" ")));
    prove_unsat(
        &format!("product_{form:?}_{part:?}"),
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Discharge the finite instruction basis once and verify the composition
/// of every emitted plan against those exact, individually proved bytes.
/// The coefficient is recomputed from the witness at full width.
pub fn verify_product_plans(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    use crate::live_peephole::decode_insn_len;
    let mut certs = Vec::new();
    for (form, mask, total) in [
        (Form::Byte, 0xff, 210),
        (Form::Word, 0xffff, 239),
        (Form::Pair, u32::MAX, 239),
        (Form::Index, 0xffff, 239),
    ] {
        let mut empty = Segment::default();
        form.emit(&mut empty, form.shortest(1).ok_or("missing empty path")?);
        let split = empty.bytes.len() - usize::from(form == Form::Index);
        let (save, restore) = empty.bytes.split_at(split);
        certs.push(transition(form, Part::Save, save, solver)?);
        if form == Form::Index {
            certs.push(transition(form, Part::Restore, restore, solver)?);
        }
        let mut basis = Vec::new();
        for op in [Step::Twice, Step::Plus, Step::Minus] {
            let mut code = Segment::default();
            form.emit_step(&mut code, op);
            certs.push(transition(form, Part::Apply(op), &code.bytes, solver)?);
            basis.push((op, code.bytes));
        }

        let mut all = BTreeSet::new();
        let mut frontier = vec![1u32];
        for depth in 0..=LIMIT {
            let mut next = Vec::new();
            for c in frontier {
                all.insert(c & mask);
                if depth < LIMIT {
                    next.extend([c.wrapping_mul(2), c.wrapping_add(1), c.wrapping_sub(1)]);
                }
            }
            frontier = next;
        }
        if all.len() != total {
            return Err(format!("incomplete enumeration for {form:?}"));
        }
        for value in all {
            let plan = form
                .shortest(value)
                .ok_or_else(|| format!("missing {form:?} factor {value}"))?;
            let mut code = Segment::default();
            form.emit(&mut code, plan);
            let mut witness = save.to_vec();
            let mut c = 1u32;
            for i in 0..plan.len() {
                let op = plan.step(i);
                let (_, bytes) = basis
                    .iter()
                    .find(|(key, _)| *key == op)
                    .ok_or("unknown product op")?;
                witness.extend_from_slice(bytes);
                c = match op {
                    Step::Twice => c.wrapping_mul(2),
                    Step::Plus => c.wrapping_add(1),
                    Step::Minus => c.wrapping_sub(1),
                };
            }
            witness.extend_from_slice(restore);
            if c & mask != value || code.bytes != witness || form.size(plan) != witness.len() {
                return Err(format!("bad product certificate {form:?} {value}"));
            }
            let mut pc = 0;
            let mut count = 0;
            while pc < code.bytes.len() {
                let len = decode_insn_len(&code.bytes, pc).ok_or("unknown product instruction")?;
                if !(matches!(code.bytes[pc], 0x52 | 0x5a) && len == 1
                    || matches!(
                        code.bytes[pc],
                        0x00 | 0x01 | 0x11 | 0x19 | 0x28 | 0x29 | 0x88 | 0x89 | 0xd0 | 0xd1
                    ) && len == 2
                        && code.bytes[pc + 1] >= 0xc0)
                {
                    return Err("non-register operation or control flow in product".into());
                }
                pc += len;
                count += 1;
            }
            if count != form.size(plan) / 2 + usize::from(form == Form::Index) {
                return Err("unexpected product instruction count".into());
            }
        }
        eprintln!("  [CHECKED] {form:?}: {total} chains composed from the proved transitions");
    }
    Ok(certs)
}

/// Whole straight-line alternatives that bypass a chain. For the byte
/// form check all possible immediate values at both budget settings.
pub fn verify_product_selection(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();
    for speed in [false, true] {
        let mut smt = SmtBuilder::new("QF_BV");
        let st = make_initial_state_bv(&mut smt, 0x8000);
        let mut claims = Vec::new();
        for k in 0..=255 {
            let mut code = Segment::default();
            live_product::narrow(&mut code, k, true, false, speed);
            let spec = format!("(bvmul ((_ extract 7 0) ax0) (_ bv{k} 8))");
            claims.push(check(&mut smt, &st, code, Form::Byte, &spec)?);
        }
        for k in [
            0, 1, 2, 3, 7, 127, 128, 257, 0x7fff, 0x8000, 0xfffd, 0xfffe, 0xffff,
        ] {
            let mut code = Segment::default();
            live_product::narrow(&mut code, k, false, false, speed);
            let spec = format!("(bvmul ax0 (_ bv{k} 16))");
            claims.push(check(&mut smt, &st, code, Form::Word, &spec)?);
        }
        smt.assert(&format!("(not (and {}))", claims.join(" ")));
        certs.push(prove_unsat(
            &format!("product_narrow_speed_{speed}"),
            smt.as_str(),
            solver,
            30_000,
        )?);

        let mut smt = SmtBuilder::new("QF_BV");
        let st = make_initial_state_bv(&mut smt, 0x8000);
        let mut claims = Vec::new();
        let x = "(concat dx0 ax0)";
        for (v, spec) in [
            (
                0xffff,
                format!("(bvneg (bvsub {x} (bvshl {x} #x00000010)))"),
            ),
            (u32::MAX, format!("(bvneg {x})")),
            (0x0003_0000, "(concat (bvmul ax0 #x0003) #x0000)".into()),
            (0x7fff_0000, "(concat (bvmul ax0 #x7fff) #x0000)".into()),
            (0xffff_0000, "(concat (bvneg ax0) #x0000)".into()),
            (0x0001_0001, "(concat (bvadd dx0 ax0) ax0)".into()),
            (0xffff_0001, "(concat (bvsub dx0 ax0) ax0)".into()),
        ] {
            let mut code = Segment::default();
            live_product::pair(&mut code, v, false, speed);
            claims.push(check(&mut smt, &st, code, Form::Pair, &spec)?);
        }
        smt.assert(&format!("(not (and {}))", claims.join(" ")));
        certs.push(prove_unsat(
            &format!("product_pair_special_speed_{speed}"),
            smt.as_str(),
            solver,
            30_000,
        )?);
    }
    Ok(certs)
}

pub fn verify_product_cross_terms(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();
    for negative in [false, true] {
        let mut smt = SmtBuilder::new("QF_BV");
        let st = make_initial_state_bv(&mut smt, 0x8000);
        let mut code = Segment::default();
        live_product::unit_cross(&mut code, negative);
        let op = if negative { "bvsub" } else { "bvadd" };
        let low = "(bvmul ((_ zero_extend 16) ax0) ((_ zero_extend 16) bx0))";
        let cross = "((_ extract 15 0) (bvmul ((_ zero_extend 16) dx0) ((_ zero_extend 16) bx0)))";
        let spec = format!(
            "(concat (bvadd ((_ extract 31 16) {low}) ({op} {cross} ax0))
                                   ((_ extract 15 0) {low}))"
        );
        let prop = check(&mut smt, &st, code, Form::Pair, &spec)?;
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            &format!("unit_cross_{negative}"),
            smt.as_str(),
            solver,
            30_000,
        )?);
    }
    let mut smt = SmtBuilder::new("QF_BV");
    let st = make_initial_state_bv(&mut smt, 0x8000);
    let mut claims = Vec::new();
    let mut constants = BTreeSet::from([0u16, 3, 0x80, 0x7777, 0x8001, 0xfffe, 0xfffd]);
    for i in 0..16 {
        constants.extend([1 << i, (1u16 << i).wrapping_neg()]);
    }
    for h in constants {
        let mut code = Segment::default();
        live_product::high_correction(&mut code, h, false);
        let k = bv_lit(h as u128, 16);
        let spec = format!("(concat (bvadd dx0 (bvmul ax0 {k})) ax0)");
        claims.push(check(&mut smt, &st, code, Form::Pair, &spec)?);
    }
    smt.assert(&format!("(not (and {}))", claims.join(" ")));
    certs.push(prove_unsat(
        "product_high_corrections",
        smt.as_str(),
        solver,
        30_000,
    )?);

    // A 32-bit subtract that drops the low borrow must be detected.
    let mut smt = SmtBuilder::new("QF_BV");
    let st = make_initial_state_bv(&mut smt, 0x8000);
    let plan = Form::Pair
        .shortest(7)
        .ok_or("missing plan for borrow test")?;
    let mut code = Segment::default();
    Form::Pair.emit(&mut code, plan);
    let pos = code
        .bytes
        .windows(2)
        .position(|w| w == [0x19, 0xca])
        .ok_or("no SBB in witness")?;
    code.bytes[pos] = 0x29;
    let prop = check(
        &mut smt,
        &st,
        code,
        Form::Pair,
        "(bvmul (concat dx0 ax0) #x00000007)",
    )?;
    smt.assert(&format!("(not {prop})"));
    certs.push(prove_non_vacuous(
        "product_lost_borrow",
        smt.as_str(),
        solver,
        30_000,
    )?);
    Ok(certs)
}
