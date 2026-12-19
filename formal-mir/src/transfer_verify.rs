//! Symbolically run the production emitter, including odd-byte aliases,
//! sign/carry behavior, register inputs with unconstrained unused bits, and
//! both sides of the disp8 boundary. Compare to a single SMT bit-vector op.
use crate::smt::{SmtBuilder, SolverKind, bv_lit, expect_sat, prove_unsat};
use crate::transfer::{Op, Transfer};
use crate::x86_sym::{
    Bv16, CpuState, ExecConfig, Flags16, MemModel, REG_AX, REG_BP, REG_DX, REG_SP, SymBool, SymMem,
    audit_pure_8086_stream, execute_function,
};
use rust16::machine::Segment;

const BP: u16 = 0x8000;

#[derive(Clone, Copy, Debug)]
struct Case {
    cpu: u16,
    from: u64,
    to: u64,
    op: Op,
    src: i16,
    dst: i16,
}

fn pair(hi: &Bv16, lo: &Bv16) -> String {
    format!("(concat {} {})", hi.smt(), lo.smt())
}

impl Case {
    fn code(self, mutate: bool) -> Result<Vec<u8>, String> {
        let mut src = self.src;
        let op = if mutate {
            match self.op {
                Op::Cast { signed } if self.from < self.to => Op::Cast { signed: !signed },
                Op::Cast { .. } => {
                    src += 2;
                    self.op
                }
                Op::Invert => Op::Negate,
                _ => Op::Invert,
            }
        } else {
            self.op
        };
        let t = Transfer::select(op, self.from, self.to).ok_or("invalid transfer")?;
        if t.input_bytes() != self.from || t.output_bytes() != self.to {
            return Err("changed transfer shape".into());
        }
        let mut code = Segment::default();
        t.emit(
            &mut code,
            self.cpu,
            (self.from > 4).then_some(src),
            (self.to > 4).then_some(self.dst),
        );
        code.emit(&[0xcb]);
        if self.cpu == 8086 {
            audit_pure_8086_stream(&code.bytes)?;
        }
        Ok(code.bytes)
    }

    fn script(self, mutate: bool) -> Result<String, String> {
        let code = self.code(mutate)?;
        let mut smt = SmtBuilder::new("QF_BV");
        let mut reg = |pfx: &str| {
            std::array::from_fn(|i| {
                let name = format!("{pfx}{i}");
                smt.declare_bv(&name, 16);
                Bv16::Sym(name)
            })
        };
        let mut regs = reg("reg");
        regs[REG_SP] = Bv16::Const(0x1000);
        regs[REG_BP] = Bv16::Const(BP);
        let upper = reg("hi");
        let seg = Bv16::Const(0x2000);
        let mut mem = SymMem::new(&mut smt, MemModel::Flat16Bv, "m");
        let w = (self.from * 8) as u32;
        let v = (self.to * 8) as u32;
        if self.from > 4 {
            smt.declare_bv("x", w);
            for i in 0..w / 16 {
                let word = Bv16::Sym(format!("((_ extract {} {}) x)", i * 16 + 15, i * 16));
                let at = Bv16::Const(BP.wrapping_add_signed(self.src) + 2 * i as u16);
                mem.write_u16(&mut smt, &seg, &at, &word);
            }
            mem.init_known = std::mem::take(&mut mem.overlay);
        } else {
            let high = if self.cpu == 386 {
                &upper[REG_AX]
            } else {
                &regs[REG_DX]
            };
            let input = pair(high, &regs[REG_AX]);
            smt.declare_bv("x", w);
            smt.assert(&format!("(= x ((_ extract {} 0) {input}))", w - 1));
        }
        let expected = match self.op {
            Op::Cast { .. } if w > v => format!("((_ extract {} 0) x)", v - 1),
            Op::Cast { signed } => format!(
                "((_ {}_extend {}) x)",
                if signed { "sign" } else { "zero" },
                v - w
            ),
            Op::Invert => "(bvnot x)".to_owned(),
            Op::Negate => "(bvneg x)".to_owned(),
            Op::FlipSign => format!("(bvxor x {})", bv_lit(1u128 << 63, 64)),
        };
        let st = CpuState {
            regs,
            regs_hi: upper,
            segs: [seg.clone(), Bv16::Const(0x1000), seg.clone(), seg.clone()],
            flags: Flags16::fresh_symbolic(&mut smt, "init"),
            mem,
            path_cond: SymBool::Const(true),
            cwd_pair: None,
            cdq_pair: None,
            x87: Default::default(),
        };
        let mut cfg = ExecConfig::new(&code, 0);
        cfg.cpu_tier = self.cpu;
        let result = execute_function(&mut smt, &cfg, st.clone())?;
        let mut ret = result.returned.ok_or("no return from wide transfer")?;
        if result.saw_symbolic_addr
            || ret.mem.saw_symbolic_addr
            || ret.mem.base != ret.mem.init_base
            || result.x87_insns_executed != 0
        {
            return Err(format!("nonlocal effect {self:?}"));
        }
        let out = BP.wrapping_add_signed(self.dst);
        for &key in ret.mem.overlay.keys() {
            if self.to <= 4 || !(u32::from(out)..u32::from(out) + self.to as u32).contains(&key) {
                return Err(format!("stray store {key:x} on {self:?}"));
            }
        }
        let mut checks = vec![
            ret.path_cond.smt(),
            format!("(not {})", result.aborted.smt()),
            format!("(not {})", result.unroll_overflow.smt()),
            format!("(not {})", result.trapped.smt()),
            format!("(= {} {})", st.flags.df.smt(), ret.flags.df.smt()),
        ];
        for i in 0..st.regs.len() {
            if i != REG_AX && i != REG_DX {
                checks.push(format!(
                    "(= {} {})",
                    pair(&st.regs_hi[i], &st.regs[i]),
                    pair(&ret.regs_hi[i], &ret.regs[i])
                ));
            }
        }
        for (a, b) in st.segs.iter().zip(&ret.segs) {
            checks.push(format!("(= {} {})", a.smt(), b.smt()));
        }
        let value = if self.to > 4 {
            let mut expr = String::new();
            for i in 0..self.to / 2 {
                let word = ret
                    .mem
                    .read_u16(&mut smt, &seg, &Bv16::Const(out + 2 * i as u16))
                    .smt();
                expr = if i == 0 {
                    word
                } else {
                    format!("(concat {word} {expr})")
                };
            }
            expr
        } else if self.to == 4 {
            pair(&ret.regs[REG_DX], &ret.regs[REG_AX])
        } else {
            if self.to == 1 {
                checks.push(format!(
                    "(= ((_ extract 15 8) {}) #x00)",
                    ret.regs[REG_AX].smt()
                ));
            }
            format!("((_ extract {} 0) {})", v - 1, ret.regs[REG_AX].smt())
        };
        if mutate {
            smt.assert(&format!(
                "(and {} (distinct {value} {expected}))",
                checks.join(" ")
            ));
        } else {
            checks.push(format!("(= {value} {expected})"));
            smt.assert(&format!("(not (and {}))", checks.join(" ")));
        }
        Ok(smt.finish())
    }
}

/// For each wide/wide shape enumerate every overlapping displacement,
/// including exact alias, and three disjoint placements in both orders.
/// A mutation of each operation, input/output width and tier must be SAT.
pub fn verify_transfers(solver: SolverKind) -> Result<(usize, usize), String> {
    let mut shapes = vec![];
    for from in [1, 2, 4, 8, 16] {
        for to in [1, 2, 4, 8, 16] {
            if from != to && from.max(to) > 4 {
                for signed in [false, true] {
                    shapes.push((from, to, Op::Cast { signed }));
                }
            }
        }
    }
    for bytes in [8, 16] {
        shapes.extend([(bytes, bytes, Op::Invert), (bytes, bytes, Op::Negate)]);
    }
    shapes.push((8, 8, Op::FlipSign));
    let (mut proofs, mut mutations) = (0, 0);
    for cpu in [8086, 386] {
        for &(from, to, op) in &shapes {
            let mut placements = vec![(8, -32), (-256, 127), (125, -133)];
            if from.min(to) > 4 {
                // Include overlaps with discarded input and extension tail.
                for delta in 1 - (to as i16)..(from as i16) {
                    placements.push((-132, -132 + delta));
                }
            }
            for (i, (src, dst)) in placements.into_iter().enumerate() {
                let c = Case {
                    cpu,
                    from,
                    to,
                    op,
                    src,
                    dst,
                };
                let name = format!("transfer_{cpu}_{proofs}");
                let script = c.script(false).map_err(|e| format!("{c:?}: {e}"))?;
                prove_unsat(&name, &script, solver, 30_000).map_err(|e| format!("{c:?}: {e}"))?;
                proofs += 1;
                if i == 0 {
                    let m =
                        expect_sat(&format!("{name}_mutant"), &c.script(true)?, solver, 30_000)?;
                    if m.z3_model.is_none() && m.cvc5_model.is_none() {
                        return Err("mutation has no witness".into());
                    }
                    mutations += 1;
                }
            }
        }
    }
    Ok((proofs, mutations))
}
