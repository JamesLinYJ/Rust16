//! Verify the live hidden-return templates inside an encoded and reparsed
//! OMF function. Check the returned value, return link, frame, DF, no
//! exceptions and memory outside the ABI's scratch/argument/output areas.
use crate::e2e_rustc_obj_tv::{
    TvArg, TvRet, build_obj_fn_tv_smt_with_cpu_tier, load_omf_for_tv_with_cpu_tier,
};
use crate::result::{ResultOp, ResultPlan};
use crate::smt::{SolverKind, expect_sat, prove_unsat};
use crate::transfer::Op;
use crate::wide::Op as Alu;
use rust16::host_omf::{Object, encode};

#[derive(Clone, Copy, Debug)]
enum Mutation {
    None,
    Value,
    PastEnd,
    Swapped,
}

#[derive(Clone, Copy, Debug)]
struct Case {
    cpu: u16,
    speed: bool,
    op: ResultOp,
    from: u64,
    to: u64,
}

fn join(ws: &[&str]) -> String {
    ws.iter()
        .skip(1)
        .fold(ws[0].to_owned(), |lo, hi| format!("(concat {hi} {lo})"))
}

impl Case {
    fn script(self, mutation: Mutation) -> Result<String, String> {
        let name = "terminal";
        let mut obj = Object::new(name);
        let code = &mut obj.code;
        code.publics.push((name.to_owned(), 0));
        code.emit(&[0x55, 0x89, 0xe5]);
        let a = ["a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7"];
        let b = ["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"];
        let words = self.from.div_ceil(2) as usize;
        let mut args = vec![TvArg::Words(&a[..words])];
        let mut x = join(&a[..words]);
        if self.from <= 4 {
            // Include arbitrary byte padding when the value is a byte.
            code.emit(&[0x8b, 0x46, 8]);
            if self.from == 1 {
                x = "((_ extract 7 0) a0)".into();
            }
            if self.from == 4 {
                code.emit(&[0x8b, 0x56, 10]);
            }
        }
        let mut lhs = (self.from > 4).then_some(8);
        let mut rhs = None;
        let expr = match self.op {
            ResultOp::Copy => x,
            ResultOp::Unary(Op::FlipSign) => format!("(bvxor {x} #x8000000000000000)"),
            ResultOp::Unary(Op::Invert) => format!("(bvnot {x})"),
            ResultOp::Unary(Op::Negate) => format!("(bvneg {x})"),
            ResultOp::Unary(Op::Cast { .. }) if self.from > self.to => {
                format!("((_ extract {} 0) {x})", self.to * 8 - 1)
            }
            ResultOp::Unary(Op::Cast { signed }) => format!(
                "((_ {}_extend {}) {x})",
                if signed { "sign" } else { "zero" },
                (self.to - self.from) * 8
            ),
            ResultOp::Binary(bin) => {
                args.push(TvArg::Words(&b[..words]));
                // The ABI pushes arguments left-to-right, so the final
                // operand is closest to the hidden pointer at BP+6.
                lhs = Some(8 + self.from as i16);
                rhs = Some(8);
                if matches!(mutation, Mutation::Swapped) {
                    std::mem::swap(&mut lhs, &mut rhs);
                }
                let f = match bin {
                    Alu::Add => "bvadd",
                    Alu::Sub => "bvsub",
                    Alu::Xor => "bvxor",
                    Alu::Or => "bvor",
                    Alu::And => "bvand",
                };
                format!("({f} {x} {})", join(&b[..words]))
            }
        };
        let spec = TvRet::SretWords(
            (0..self.to / 2)
                .map(|i| format!("((_ extract {} {}) {expr})", i * 16 + 15, i * 16))
                .collect(),
        );
        let plan = ResultPlan::select(self.op, self.from, self.to).ok_or("shape not admitted")?;
        plan.emit(code, self.cpu, self.speed, lhs, rhs);
        if matches!(mutation, Mutation::Value | Mutation::PastEnd) {
            let i = match mutation {
                Mutation::Value => self.to - 1,
                Mutation::PastEnd => self.to,
                _ => unreachable!(),
            };
            // Flip exactly one bit, in the result or just beyond its end.
            // In the latter case the returned value still satisfies its spec.
            code.emit(&[0x8b, 0x5e, 6, 0x80, 0x77, i as u8, 1]);
        }
        code.emit(&[0x5d, 0xcb]);
        let m = load_omf_for_tv_with_cpu_tier(&encode(&obj)?, name, self.cpu)?;
        build_obj_fn_tv_smt_with_cpu_tier(&m, name, &args, &spec, self.cpu)
    }
}

pub fn verify_results(solver: SolverKind) -> Result<(usize, usize), String> {
    use ResultOp::{Binary, Copy, Unary};
    let mut shapes = vec![(Unary(Op::FlipSign), 8, 8)];
    for to in [8, 16] {
        for op in [Copy, Unary(Op::Invert), Unary(Op::Negate)] {
            shapes.push((op, to, to));
        }
        for bin in [Alu::Add, Alu::Sub, Alu::And, Alu::Or, Alu::Xor] {
            shapes.push((Binary(bin), to, to));
        }
        for from in [1, 2, 4, 8, 16] {
            if from != to {
                for signed in [true, false] {
                    shapes.push((Unary(Op::Cast { signed }), from, to));
                }
            }
        }
    }
    let (mut proofs, mut mutations) = (0, 0);
    for cpu in [8086, 386] {
        for speed in [false, true] {
            for &(op, from, to) in &shapes {
                let c = Case {
                    cpu,
                    speed,
                    op,
                    from,
                    to,
                };
                let key = format!("hidden_{cpu}_{speed}_{proofs}");
                let script = c
                    .script(Mutation::None)
                    .map_err(|e| format!("{c:?}: {e}"))?;
                prove_unsat(&key, &script, solver, 30_000).map_err(|e| format!("{c:?}: {e}"))?;
                proofs += 1;
                if matches!(
                    op,
                    Binary(Alu::Sub) | Unary(Op::Negate) | Unary(Op::FlipSign)
                ) {
                    let mut changes = vec![Mutation::Value, Mutation::PastEnd];
                    if matches!(op, Binary(Alu::Sub)) {
                        changes.push(Mutation::Swapped);
                    }
                    for change in changes {
                        let witness = expect_sat(
                            &format!("{key}_{change:?}"),
                            &c.script(change)?,
                            solver,
                            30_000,
                        )?;
                        if witness.z3_model.is_none() && witness.cvc5_model.is_none() {
                            return Err("missing hidden-output mutation witness".into());
                        }
                        mutations += 1;
                    }
                }
            }
        }
    }
    Ok((proofs, mutations))
}
