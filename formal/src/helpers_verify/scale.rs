//! Arithmetic by a single, word-aligned digit. Exhaust the immediate
//! field separately from the (potentially much larger) data domain.
use super::*;
use crate::live_wide::{ScaleOp, Wide};
use crate::smt::prove_non_vacuous;

const BP: u16 = 0x4000;
const SP: u16 = 0x8000;

#[derive(Clone, Copy)]
struct Case {
    words: i16,
    op: ScaleOp,
    k: i16,
    speed: bool,
    dst: i16,
    src: i16,
}

impl Case {
    fn name(self) -> String {
        format!(
            "scale_{:?}_w{}_k{}_fast{}_{}_{}",
            self.op, self.words, self.k, self.speed, self.src, self.dst
        )
    }

    // Verify that the rest of the actual instruction stream does not
    // depend on the chosen immediate. Powers of two may be routed to the
    // existing shift templates or to the separately checked mask paths.
    fn family(self, cpu: u16) -> Result<(Vec<u8>, usize), String> {
        let wide = Wide::new(self.words, cpu);
        let mut seg = Segment::default();
        let emit =
            |digit: u16, signed: bool, speed: bool, code: &mut Segment| -> Result<bool, String> {
                let val = u128::from(digit) << (16 * self.k);
                let p = wide
                    .scale(self.op, signed, val, speed)
                    .ok_or("declined nonzero digit")?;
                if !p.can_store(self.dst, self.src) {
                    return Err("unsafe scale destination".into());
                }
                code.bytes.clear();
                p.emit(code, self.dst, self.src);
                Ok(p.looped())
            };
        let looped = emit(3, false, self.speed, &mut seg)?;
        let bytes = seg.bytes.clone();
        if bytes.get(..3) != Some(&[0xbb, 3, 0]) {
            return Err("missing MOV BX,imm16".into());
        }
        let mut checked = 0;
        for digit in 1..=u16::MAX {
            let power = digit.is_power_of_two();
            let n = self.k * 16 + digit.trailing_zeros() as i16;
            if power
                && (self.op == ScaleOp::Rem
                    || cpu == 386
                    || n == 1
                    || n % 16 == 0
                    || n >= self.words * 16 - 16)
            {
                continue;
            }
            let [lo, hi] = digit.to_le_bytes();
            let shape = emit(digit, false, self.speed, &mut seg)?;
            if shape != looped
                || seg.bytes.get(..3) != Some(&[0xbb, lo, hi])
                || seg.bytes[3..] != bytes[3..]
            {
                return Err(format!("{}: unexpected encoding for {digit}", self.name()));
            }
            if self.op == ScaleOp::Mul {
                let shape = emit(digit, true, self.speed, &mut seg)?;
                if shape != looped
                    || seg.bytes.get(..3) != Some(&[0xbb, lo, hi])
                    || seg.bytes[3..] != bytes[3..]
                {
                    return Err(format!(
                        "{}: signed product differs for {digit}",
                        self.name()
                    ));
                }
            }
            if self.words - self.k <= 2 {
                // These short tails share their proof with the speed policy.
                let shape = emit(digit, false, true, &mut seg)?;
                if shape != looped
                    || seg.bytes.get(..3) != Some(&[0xbb, lo, hi])
                    || seg.bytes[3..] != bytes[3..]
                {
                    return Err(format!("{}: short tail differs at {digit}", self.name()));
                }
                checked += 1;
            }
            checked += 1;
        }
        Ok((bytes, checked))
    }

    fn run(
        self,
        bytes: &[u8],
        mutation: Option<&str>,
        solver: SolverKind,
    ) -> Result<ProofCert, String> {
        let mut smt = SmtBuilder::new("QF_ABV");
        let w = self.words as usize;
        let bits = 16 * w as u32;
        let k = self.k as usize;
        let from = BP.wrapping_add_signed(self.src);
        let to = BP.wrapping_add_signed(self.dst);
        smt.declare_bv("a", bits);
        smt.declare_bv("d", 16);
        smt.assert("(distinct d #x0000)");
        let mut st = make_segmented_state(&mut smt, SP, 0);
        st.regs[REG_BP] = Bv16::Const(BP);
        // family() has independently checked MOV BX,d and every possible
        // immediate for these bytes. Start just after this instruction.
        st.regs[REG_BX] = Bv16::Sym("d".into());
        write_wide_sym(&mut smt, &mut st, from, "a", w);
        st.mem.writes = Some(Vec::new());
        let mut code = bytes.to_vec();
        code.push(0xcb);
        audit_pure_8086_stream(&code)?;
        let mut cfg = ExecConfig::new(&code, 3);
        cfg.max_backedge_visits = Some(w);
        // Prove the carry chain even for independent, arbitrary full
        // products. Check every MUL input so the substitution is valid.
        cfg.abstract_mul16 = true;
        let result = execute_function(&mut smt, &cfg, st)?;
        let mut ret = result.returned.ok_or("digit path did not return")?;
        let mut checks = frame(
            &ret,
            &result.aborted,
            &result.unroll_overflow,
            to..to + 2 * self.words as u16,
            !self.speed && self.words - self.k > 2,
            0,
        )?;
        let (expected, fault) = if self.op == ScaleOp::Mul {
            if result.mul16_log.len() != w - k {
                return Err("incorrect MUL count".into());
            }
            let mut carry = "#x0000".to_string();
            let mut low = bv_lit(0, (16 * k).max(1) as u32);
            for (i, p) in result.mul16_log.iter().enumerate() {
                checks.push(format!(
                    "(= {} ((_ extract {} {}) a)) (= {} d)",
                    p.ax_in.smt(),
                    16 * i + 15,
                    16 * i,
                    p.src_in.smt()
                ));
                let z = format!("spec_prod{i}");
                smt.define_bv(
                    &z,
                    32,
                    &format!("(bvadd {} ((_ zero_extend 16) {carry}))", p.prod_sym),
                );
                let digit = format!("((_ extract 15 0) {z})");
                low = if i + k == 0 {
                    digit
                } else {
                    format!("(concat {digit} {low})")
                };
                carry = format!("((_ extract 31 16) {z})");
            }
            (low, "false".into())
        } else {
            if !result.mul16_log.is_empty() {
                return Err("unexpected MUL in division".into());
            }
            let (q, r, fault) = super::division::digit_reference(&mut smt, w, k);
            let v = if self.op == ScaleOp::Div {
                format!("((_ zero_extend {}) {q})", 16 * k)
            } else {
                let limbs = if k == 0 {
                    r
                } else {
                    format!("(concat {r} ((_ extract {} 0) a))", 16 * k - 1)
                };
                format!("((_ zero_extend {}) {limbs})", 16 * (w - 1 - k))
            };
            (v, fault)
        };
        let actual = read_wide_sym(&mut smt, &mut ret, to, w);
        checks.push(format!(
            "(= {actual} {expected}) (= {} {fault})",
            result.trapped.smt()
        ));
        if from != to {
            let after = read_wide_sym(&mut smt, &mut ret, from, w);
            checks.push(format!("(= {after} a)"));
        }
        smt.assert(&format!("(not (and {}))", checks.join(" ")));
        if let Some(tag) = mutation {
            // Require an actual wrong answer, not just an exceptional input.
            // Only the negative controls use a concrete witness. In particular
            // constrain every abstract product to the exact hardware product.
            smt.assert(&format!("(not {})", result.trapped.smt()));
            if self.op == ScaleOp::Mul {
                smt.assert("(and (= d #xffff) (= a #x800000000001ffff))");
                for p in &result.mul16_log {
                    smt.assert(&format!(
                        "(= {} (bvmul ((_ zero_extend 16) {}) ((_ zero_extend 16) {})))",
                        p.prod_sym,
                        p.ax_in.smt(),
                        p.src_in.smt()
                    ));
                }
            } else {
                smt.assert("(and (= d #x0011) (= cx0 #x0007) (= a #x8000000000000000))");
            }
            smt.assert(&format!("(distinct {actual} {expected})"));
            prove_non_vacuous(
                &format!("{}/mutated_{tag}", self.name()),
                smt.as_str(),
                solver,
                30_000,
            )
        } else {
            prove_unsat(&self.name(), smt.as_str(), solver, 30_000)
        }
    }
}

fn frame(
    ret: &CpuState,
    aborted: &SymBool,
    overflow: &SymBool,
    out: std::ops::Range<u16>,
    saved_si: bool,
    i: usize,
) -> Result<Vec<String>, String> {
    for (seg, off, _) in ret.mem.writes.as_ref().ok_or("lost scale write trace")? {
        let Bv16::Const(off) = off else {
            return Err("unresolved address".into());
        };
        if seg != &ret.segs[SEG_SS]
            || !(out.contains(off) || (saved_si && (SP - 2..SP).contains(off)))
        {
            return Err(format!("stray store to {seg:?}:{off:04x}"));
        }
    }
    Ok(vec![format!(
        "{} (not {}) (not {}) (= {} si{i}) (= {} di{i}) (= {} #x4000) (= {} #x8000) (= {} #x2000) (= {} #x3000) (= {} #x4000) (= {} fb{i}_df)",
        ret.path_cond.smt(),
        aborted.smt(),
        overflow.smt(),
        ret.regs[REG_SI].smt(),
        ret.regs[REG_DI].smt(),
        ret.regs[REG_BP].smt(),
        ret.regs[REG_SP].smt(),
        ret.segs[SEG_SS].smt(),
        ret.segs[SEG_DS].smt(),
        ret.segs[SEG_ES].smt(),
        ret.flags.df.smt()
    )])
}

fn masks_and_units(words: i16, dst: i16, solver: SolverKind) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_ABV");
    let bits = words as u32 * 16;
    let zero = bv_lit(0, bits);
    smt.declare_bv("a", bits);
    let from = BP - 32;
    let to = BP.wrapping_add_signed(dst);
    let mut cases = vec![
        (ScaleOp::Mul, false, 0, zero.clone()),
        (
            ScaleOp::Mul,
            false,
            u128::MAX >> (128 - bits),
            "(bvneg a)".into(),
        ),
        (
            ScaleOp::Div,
            true,
            u128::MAX >> (128 - bits),
            "(bvneg a)".into(),
        ),
        (ScaleOp::Rem, true, u128::MAX >> (128 - bits), zero.clone()),
    ];
    for n in 0..bits {
        let mask = bv_lit((1u128 << n) - 1, bits);
        cases.push((ScaleOp::Rem, false, 1u128 << n, format!("(bvand a {mask})")));
    }
    let mut checks = Vec::new();
    for (i, (op, signed, d, expect)) in cases.into_iter().enumerate() {
        let mut st = make_segmented_state(&mut smt, SP, i);
        st.regs[REG_BP] = Bv16::Const(BP);
        write_wide_sym(&mut smt, &mut st, from, "a", words as usize);
        st.mem.writes = Some(Vec::new());
        let mut seg = Segment::default();
        let p = Wide::new(words, 86)
            .scale(op, signed, d, false)
            .ok_or("missing constant case")?;
        if !p.can_store(dst, -32) {
            return Err("unit overlapping frame".into());
        }
        p.emit(&mut seg, dst, -32);
        seg.emit(&[0xcb]);
        audit_pure_8086_stream(&seg.bytes)?;
        let sum = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?;
        let mut ret = sum.returned.ok_or("mask/unit did not return")?;
        checks.extend(frame(
            &ret,
            &sum.aborted,
            &sum.unroll_overflow,
            to..to + 2 * words as u16,
            false,
            i,
        )?);
        let actual = read_wide_sym(&mut smt, &mut ret, to, words as usize);
        checks.push(format!("(= {actual} {expect}) (not {})", sum.trapped.smt()));
        if from != to {
            let a = read_wide_sym(&mut smt, &mut ret, from, words as usize);
            checks.push(format!("(= {a} a)"));
        }
    }
    smt.assert(&format!("(not (and {}))", checks.join(" ")));
    prove_unsat(
        &format!("word_masks_and_units_{bits}_{dst}"),
        smt.as_str(),
        solver,
        30_000,
    )
}

fn div_flags(words: i16, flag: i16, solver: SolverKind) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_ABV");
    let bits = words as u32 * 16;
    let min = bv_lit(1u128 << (bits - 1), bits);
    let max = u128::MAX >> (128 - bits);
    let from = BP - 32;
    let to = BP.wrapping_add_signed(flag);
    smt.declare_bv("a", bits);
    let mut checks = Vec::new();
    let mut i = 0;
    for op in [ScaleOp::Div, ScaleOp::Rem] {
        for (signed, d) in [
            (true, max),
            (true, 1),
            (false, 1),
            (false, 65535),
            (false, 3 << 16),
        ] {
            let mut st = make_segmented_state(&mut smt, SP, i);
            st.regs[REG_BP] = Bv16::Const(BP);
            write_wide_sym(&mut smt, &mut st, from, "a", words as usize);
            st.mem.writes = Some(Vec::new());
            let mut code = None;
            for cpu in [86, 386] {
                for speed in [false, true] {
                    let mut seg = Segment::default();
                    Wide::new(words, cpu)
                        .scale(op, signed, d, speed)
                        .ok_or("unavailable div flag")?
                        .emit_div_flag(&mut seg, flag, -32);
                    seg.emit(&[0xcb]);
                    if code.as_ref().is_some_and(|b| *b != seg.bytes) {
                        return Err("div flag differs across targets".into());
                    }
                    code = Some(seg.bytes);
                }
            }
            let code = code.unwrap();
            audit_pure_8086_stream(&code)?;
            let result = execute_function(&mut smt, &ExecConfig::new(&code, 0), st)?;
            let mut ret = result.returned.ok_or("flag did not return")?;
            checks.extend(frame(
                &ret,
                &result.aborted,
                &result.unroll_overflow,
                to..to + 1,
                false,
                i,
            )?);
            let ss = ret.segs[SEG_SS].clone();
            let actual = ret.mem.read_u8(&mut smt, &ss, &Bv16::Const(to)).smt();
            let expected = if signed && d == max {
                format!("(ite (= a {min}) #x01 #x00)")
            } else {
                "#x00".to_owned()
            };
            checks.push(format!(
                "(not {}) (= {actual} {expected})",
                result.trapped.smt()
            ));
            i += 1;
        }
    }
    smt.assert(&format!("(not (and {}))", checks.join(" ")));
    prove_unsat(
        &format!("scaled_div_flag_{bits}_{flag}"),
        smt.as_str(),
        solver,
        30_000,
    )
}

pub(super) fn verify(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    use ScaleOp::*;
    let mut certs = Vec::new();
    let mut checked = 0;
    let mut mutations = 0;
    for words in [4, 8] {
        for dst in [-32, 193] {
            certs.push(masks_and_units(words, dst, solver)?);
            certs.push(div_flags(words, dst, solver)?);
        }
        for k in 0..words {
            for op in [Mul, Div, Rem] {
                for speed in [false, true] {
                    if speed && words - k <= 2 {
                        continue;
                    } // identical straight-line template
                    for (src, dst) in [(-32, 193), (129, -132), (-20, -20)] {
                        if src == dst && op != Rem && k != 0 {
                            continue;
                        }
                        let c = Case {
                            words,
                            op,
                            k,
                            speed,
                            dst,
                            src,
                        };
                        let (bytes, n) = c.family(86)?;
                        let (other, m) = c.family(386)?;
                        if bytes != other {
                            return Err("inconsistent 16-bit digit bodies".into());
                        }
                        checked += n + m;
                        certs.push(c.run(&bytes, None, solver)?);
                        if words == 4 && k == 0 && src == dst {
                            let mut bad = bytes;
                            let (before, after, tag) = if op == Mul {
                                ([0x83, 0xd2], [0x83, 0xc2], "missing_adc")
                            } else {
                                ([0xf7, 0xf3], [0xf7, 0xf1], "bad_divisor")
                            };
                            let mut site = None;
                            crate::x86_sym::walk_pure_8086(&bad, |a, b| {
                                if site.is_none() && bad[a..b].starts_with(&before) {
                                    site = Some(a);
                                }
                            })?;
                            let at = site.ok_or("missing mutation site")?;
                            bad[at..at + 2].copy_from_slice(&after);
                            certs.push(c.run(&bad, Some(tag), solver)?);
                            mutations += 1;
                        }
                    }
                }
            }
        }
    }
    if mutations != 6 {
        return Err("digit mutations incomplete".into());
    }
    eprintln!(
        "CONSTANT_DIGITS {checked} immediate encodings, {} proofs, {mutations} counterexamples",
        certs.len() - mutations
    );
    Ok(certs)
}
