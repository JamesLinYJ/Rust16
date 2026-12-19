//! Execute the live variable-digit templates. Quantify over the low input
//! digits, the complete divisor and any admissible initial remainder. Lean's
//! narrow_div_correct/narrow_div_each_step prove the reference recurrence
//! and absence of a hardware divide fault. Check both the result and the
//! per-step fault predicate here, including the 386 operand-size overrides.
use crate::integer::{Interval, Op};
use crate::narrow::{Reduction, Template};
use crate::smt::{SmtBuilder, SolverKind, bv_lit, expect_sat, prove_unsat};
use crate::x86_sym::{
    Bv16, CpuState, ExecConfig, Flags16, MemModel, REG_AX, REG_BP, REG_DI, REG_DX, REG_SI, REG_SP,
    SymBool, SymMem, audit_pure_8086_stream, execute_function,
};
use std::collections::BTreeSet;
const BP: u16 = 0x4000;
const SP: u16 = 0x8000;

#[derive(Clone, Copy, Debug)]
struct Case {
    cpu: u16,
    op: Op,
    bits: u32,
    k: u32,
    high: bool,
    src: i16,
    digit: i16,
    dst: Option<i16>,
}

fn concat(hi: String, lo: String) -> String {
    if hi.is_empty() {
        lo
    } else if lo.is_empty() {
        hi
    } else {
        format!("(concat {hi} {lo})")
    }
}
fn part(name: &str, i: u32, w: u32) -> String {
    format!("((_ extract {} {}) {name})", (i + 1) * w - 1, i * w)
}
fn ext(s: &str, w: u32) -> String {
    if w == 0 {
        s.to_string()
    } else {
        format!("((_ zero_extend {w}) {s})")
    }
}
fn mask(n: u32) -> u128 {
    u128::MAX >> (128 - n)
}

impl Case {
    fn width(self) -> u32 {
        if self.cpu == 386 { 32 } else { 16 }
    }
    fn template(self, speed: bool) -> Result<Template, String> {
        let w = self.width();
        let a = Interval {
            lo: 0,
            hi: mask(self.k * w + u32::from(self.high)),
        };
        let d = Interval {
            lo: if self.high {
                2
            } else {
                u128::from(self.op != Op::Mul)
            },
            hi: mask(w),
        };
        let Some(Reduction::Digits(plan)) =
            Reduction::select(u64::from(self.bits / 8), self.cpu, self.op, a, d)
        else {
            return Err(format!("declined {self:?}"));
        };
        if plan.count() != self.k as i16 || plan.swap() {
            return Err(format!("incorrect digit count {self:?}"));
        }
        plan.template(self.src, self.digit, self.dst, speed)
            .ok_or_else(|| format!("refused placement {self:?}"))
    }

    fn reference(self, smt: &mut SmtBuilder) -> (String, String) {
        let w = self.width();
        let mut out = String::new();
        let mut faults = Vec::new();
        let mut top = if self.high {
            part("a", self.k, w)
        } else {
            bv_lit(0, w)
        };
        if self.op == Op::Mul {
            for i in 0..self.k {
                let z = format!("z{i}");
                smt.define_bv(
                    &z,
                    2 * w,
                    &format!(
                        "(bvadd (bvmul {} {}) {})",
                        ext(&part("a", i, w), w),
                        ext("d", w),
                        ext(&top, w)
                    ),
                );
                out = concat(part(&z, 0, w), out);
                top = part(&z, 1, w);
            }
            let mut used = self.k * w;
            if used < self.bits {
                out = concat(top, out);
                used += w;
            }
            return (ext(&out, self.bits - used), "false".into());
        }
        smt.assert(&format!("(distinct d {})", bv_lit(0, w)));
        if self.high {
            smt.assert(&format!("(bvult {top} d)"));
        }
        for i in (0..self.k).rev() {
            // A first digit with zero high half fits outright. Model this
            // special case in exactly w bits; every following step uses 2w.
            if i + 1 == self.k && !self.high {
                let first = part("a", i, w);
                out = format!("(bvudiv {first} d)");
                top = format!("(bvurem {first} d)");
                faults.push("false".into());
                continue;
            }
            let num = concat(top, part("a", i, w));
            let den = ext("d", w);
            let q = format!("q{i}");
            let r = format!("r{i}");
            smt.define_bv(&q, 2 * w, &format!("(bvudiv {num} {den})"));
            smt.define_bv(&r, w, &part(&format!("(bvurem {num} {den})"), 0, w));
            faults.push(format!("(bvugt {q} {})", bv_lit(mask(w), 2 * w)));
            out = concat(out, part(&q, 0, w));
            top = r;
        }
        let value = if self.op == Op::Rem {
            ext(&top, self.bits - w)
        } else {
            ext(&out, self.bits - self.k * w)
        };
        (value, format!("(or {})", faults.join(" ")))
    }

    fn script(self, bytes: &[u8], looped: bool, mutated: bool) -> Result<String, String> {
        let mut smt = SmtBuilder::new("QF_BV");
        let w = self.width();
        smt.declare_bv("a", self.bits);
        smt.declare_bv("d", w);
        let used = (self.k + u32::from(self.high)) * w;
        if used < self.bits {
            smt.assert(&format!("(bvule a {})", bv_lit(mask(used), self.bits)));
        }
        let (expected, fault) = self.reference(&mut smt);
        let seg = Bv16::Const(0x2000);
        let mut mem = SymMem::new(&mut smt, MemModel::Flat16Bv, "m");
        for (off, name, bits) in [(self.src, "a", self.bits), (self.digit, "d", w)] {
            let base = BP.wrapping_add_signed(off);
            for i in 0..bits / 16 {
                let addr = Bv16::Const(base + 2 * i as u16);
                let word = Bv16::Sym(part(name, i, 16));
                mem.write_u16(&mut smt, &seg, &addr, &word);
            }
        }
        mem.init_known = std::mem::take(&mut mem.overlay);
        let mut reg = |pfx: &str| {
            std::array::from_fn(|i| {
                let name = format!("{pfx}{i}");
                smt.declare_bv(&name, 16);
                Bv16::Sym(name)
            })
        };
        let mut regs = reg("reg");
        regs[REG_SP] = Bv16::Const(SP);
        regs[REG_BP] = Bv16::Const(BP);
        let hi = reg("upper");
        let st = CpuState {
            regs,
            regs_hi: hi,
            segs: [seg.clone(), Bv16::Const(0x1000), seg.clone(), seg.clone()],
            flags: Flags16::fresh_symbolic(&mut smt, "init"),
            mem,
            path_cond: SymBool::Const(true),
            cwd_pair: None,
            cdq_pair: None,
            x87: Default::default(),
        };
        let mut code = bytes.to_vec();
        code.push(0xcb);
        if self.cpu == 8086 {
            audit_pure_8086_stream(&code)?;
        }
        let mut cfg = ExecConfig::new(&code, 0);
        cfg.cpu_tier = self.cpu;
        cfg.max_backedge_visits = Some(self.k as usize);
        let result = execute_function(&mut smt, &cfg, st.clone())?;
        let mut ret = result.returned.ok_or("no return from digit arithmetic")?;
        if result.saw_symbolic_addr
            || ret.mem.saw_symbolic_addr
            || ret.mem.base != ret.mem.init_base
            || result.x87_insns_executed != 0
        {
            return Err(format!("nonlocal effect {self:?}"));
        }
        let addr = self.dst.map(|d| BP.wrapping_add_signed(d));
        for &key in ret.mem.overlay.keys() {
            let in_out =
                addr.is_some_and(|d| (u32::from(d)..u32::from(d) + self.bits / 8).contains(&key));
            if !in_out && !(looped && (u32::from(SP) - 2..u32::from(SP)).contains(&key)) {
                return Err(format!("stray store {key:x} on {self:?}"));
            }
        }
        let mut checks = vec![
            ret.path_cond.smt(),
            format!("(not {})", result.aborted.smt()),
            format!("(not {})", result.unroll_overflow.smt()),
            format!("(= {} {fault})", result.trapped.smt()),
            format!("(= {} {})", st.flags.df.smt(), ret.flags.df.smt()),
        ];
        for i in [REG_SP, REG_BP, REG_SI, REG_DI] {
            checks.push(format!(
                "(= {} {}) (= {} {})",
                st.regs[i].smt(),
                ret.regs[i].smt(),
                st.regs_hi[i].smt(),
                ret.regs_hi[i].smt()
            ));
        }
        for (a, b) in st.segs.iter().zip(&ret.segs) {
            checks.push(format!("(= {} {})", a.smt(), b.smt()));
        }
        let value = if let Some(to) = addr {
            let mut value = String::new();
            for i in 0..self.bits / 16 {
                let digit = ret
                    .mem
                    .read_u16(&mut smt, &seg, &Bv16::Const(to + 2 * i as u16));
                value = concat(digit.smt(), value);
            }
            value
        } else {
            concat(ret.regs[REG_DX].smt(), ret.regs[REG_AX].smt())
        };
        if mutated {
            smt.assert(&format!(
                "(and (= a {}) (= d {}))",
                bv_lit(1, self.bits),
                bv_lit(3, w)
            ));
            smt.assert(&format!(
                "(and (not {}) (distinct {value} {expected}))",
                result.trapped.smt()
            ));
        } else {
            checks.push(format!("(= {value} {expected})"));
            smt.assert(&format!("(not (and {}))", checks.join(" ")));
        }
        Ok(smt.finish())
    }
}

/// Every attainable active-digit count with zero or nonzero high remainder.
/// Exercise short and long displacements, source and coefficient aliases,
/// and each distinct stream selected by speed and size policies.
pub fn verify_narrow(solver: SolverKind) -> Result<(usize, usize), String> {
    let mut proved = 0;
    let mut mutations = 0;
    for (cpu, bits) in [
        (8086u16, 32u32),
        (8086, 64),
        (8086, 128),
        (386, 64),
        (386, 128),
    ] {
        let w = if cpu == 386 { 32 } else { 16 };
        for k in 1..=bits / w {
            for (op, high) in [
                (Op::Mul, false),
                (Op::Div, false),
                (Op::Rem, false),
                (Op::Div, true),
                (Op::Rem, true),
            ] {
                if high && k * w == bits {
                    continue;
                }
                for (j, (src, digit, out)) in [(-64, 16, -96), (-200, 148, -200), (118, -140, -140)]
                    .into_iter()
                    .enumerate()
                {
                    let dst = (bits != 32).then_some(out);
                    let c = Case {
                        cpu,
                        bits,
                        k,
                        op,
                        high,
                        src,
                        digit,
                        dst,
                    };
                    let mut seen = BTreeSet::new();
                    for speed in [true, false] {
                        let t = c.template(speed)?;
                        if !seen.insert(t.bytes.clone()) {
                            continue;
                        }
                        let key = format!(
                            "bounded_{cpu}_{bits}_{k}_{op:?}_h{}_p{j}_l{}",
                            u8::from(high),
                            u8::from(t.looped)
                        );
                        let script = c
                            .script(&t.bytes, t.looped, false)
                            .map_err(|e| format!("{key}: {e}"))?;
                        prove_unsat(&key, &script, solver, 30_000)?;
                        proved += 1;
                        if j == 0 && bits == 128 && k == 2 && !high && speed {
                            let mut bad = t.bytes;
                            let (pos, flip) = match op {
                                Op::Mul => (
                                    bad.windows(3)
                                        .position(|v| v == [0x83, 0xd2, 0])
                                        .ok_or("no ADC in product")?
                                        + 2,
                                    1,
                                ),
                                Op::Div => (
                                    bad.windows(2)
                                        .position(|v| v == [0x8b, 0x46])
                                        .ok_or("no numerator load")?
                                        + 2,
                                    w as u8 / 8,
                                ),
                                Op::Rem => (
                                    bad.windows(2)
                                        .position(|v| v == [0x89, 0x56])
                                        .ok_or("no remainder store")?
                                        + 1,
                                    16,
                                ),
                                _ => unreachable!(),
                            };
                            bad[pos] ^= flip;
                            let witness = expect_sat(
                                &format!("{key}_mutated"),
                                &c.script(&bad, t.looped, true)?,
                                solver,
                                30_000,
                            )?;
                            if witness.z3_model.is_none() && witness.cvc5_model.is_none() {
                                return Err("missing counterexample".into());
                            }
                            mutations += 1;
                        }
                    }
                }
            }
        }
    }
    Ok((proved, mutations))
}
