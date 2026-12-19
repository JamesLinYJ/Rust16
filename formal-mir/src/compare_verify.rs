//! Check the production comparisons after local branch relaxation and OMF
//! roundtrip. The independent spec uses full-width SMT relations and checks
//! the complete AX value, not just bit 0 or AL.
use crate::compare::{self, Relation};
use crate::e2e_rustc_obj_tv::{
    TvArg, TvRet, build_obj_fn_tv_smt_with_cpu_tier, load_omf_for_tv_with_cpu_tier,
};
use crate::smt::{SolverKind, bv_lit, expect_sat, prove_unsat};
use crate::wide::Value;
use Relation::*;
use rust16::host_omf::{Object, encode};

#[derive(Clone, Copy, Debug)]
enum Input {
    Pair,
    Right(u128),
    Left(u128),
    Same,
    Both(u128, u128),
}

#[derive(Clone, Copy, Debug)]
struct Case {
    cpu: u16,
    op: Relation,
    signed: bool,
    bytes: i16,
    size: bool,
    input: Input,
}

fn spec(op: Relation, signed: bool, x: &str, y: &str) -> TvRet {
    let order = if signed { "bvs" } else { "bvu" };
    let test = match op {
        Eq => format!("(= {x} {y})"),
        Ne => format!("(distinct {x} {y})"),
        Lt | Le | Gt | Ge => format!(
            "({order}{} {x} {y})",
            match op {
                Lt => "lt",
                Le => "le",
                Gt => "gt",
                _ => "ge",
            }
        ),
        Cmp => {
            return TvRet::U16(format!(
                "(ite (= {x} {y}) #x0000 (ite ({order}lt {x} {y}) #x00ff #x0001))"
            ));
        }
    };
    TvRet::U16(format!("(ite {test} #x0001 #x0000)"))
}

fn join(words: &[&str]) -> String {
    words.iter().skip(1).fold(words[0].to_owned(), |low, high| {
        format!("(concat {high} {low})")
    })
}

impl Case {
    fn script(self, branch: bool, mutate: bool) -> Result<String, String> {
        let name = "wide_compare";
        let mut obj = Object::new(name);
        let code = &mut obj.code;
        code.publics.push((name.to_owned(), 0));
        code.emit(&[0x55, 0x89, 0xe5]);
        let n = self.bytes as usize / 2;
        let a = &["a0", "a1", "a2", "a3", "a4", "a5", "a6", "a7"][..n];
        let b = &["b0", "b1", "b2", "b3", "b4", "b5", "b6", "b7"][..n];
        let mut args = vec![TvArg::Words(a)];
        let f = Value::Frame(6);
        let lit = |v| bv_lit(v, self.bytes as u32 * 8);
        let (lhs, rhs, x, y) = match self.input {
            Input::Pair => {
                args.push(TvArg::Words(b));
                (Value::Frame(6 + self.bytes), f, join(a), join(b))
            }
            Input::Same => (f, f, join(a), join(a)),
            Input::Left(c) => (Value::Imm(c), f, lit(c), join(a)),
            Input::Right(c) => (f, Value::Imm(c), join(a), lit(c)),
            Input::Both(c, d) => (Value::Imm(c), Value::Imm(d), lit(c), lit(d)),
        };
        let signed = self.signed ^ mutate;
        if branch {
            match compare::branch(self.op, signed, self.bytes, self.cpu, self.size, lhs, rhs)? {
                compare::Branch::Fixed(v) => code.emit(&[0xb8, u8::from(v), 0]),
                compare::Branch::Flags { bytes, opcode } => {
                    if !(0x70..=0x7f).contains(&opcode) {
                        return Err(format!("bad conditional branch {opcode:02x}"));
                    }
                    code.emit(&bytes);
                    // MOV preserves flags. Jcc skips DEC on the true edge.
                    code.emit(&[0xb8, 1, 0, opcode, 1, 0x48]);
                }
            }
        } else {
            code.emit(&compare::emit(
                self.op, signed, self.bytes, self.cpu, self.size, lhs, rhs,
            )?);
        }
        code.emit(&[0x5d, 0xcb]);
        let module = load_omf_for_tv_with_cpu_tier(&encode(&obj)?, name, self.cpu)?;
        build_obj_fn_tv_smt_with_cpu_tier(
            &module,
            name,
            &args,
            &spec(self.op, self.signed, &x, &y),
            self.cpu,
        )
    }
}

pub fn verify_comparisons(solver: SolverKind) -> Result<(usize, usize), String> {
    let (mut proofs, mut mutations) = (0, 0);
    for cpu in [8086, 386] {
        for bytes in [8, 16] {
            let mask = u128::MAX >> (128 - bytes * 8);
            let sign = 1u128 << (bytes * 8 - 1);
            for signed in [false, true] {
                for op in [Eq, Ne, Lt, Le, Gt, Ge, Cmp] {
                    let mut cases = vec![
                        (false, Input::Pair),
                        (true, Input::Pair),
                        (false, Input::Same),
                    ];
                    for c in [
                        0,
                        sign,
                        sign - 1,
                        mask,
                        0x007f_ff80_8001_ffff,
                        0xfedc_0001_0000_0000,
                    ] {
                        cases.push((false, Input::Right(c)));
                    }
                    cases.push((false, Input::Left(0x1234_0000_0000_0000)));
                    cases.push((false, Input::Both(mask, sign)));
                    if matches!(op, Lt | Le) {
                        // Include every first nonzero rank lane, both exact
                        // powers and non-unit leading words.
                        for i in 0..bytes / 2 {
                            let t = if op == Lt { 1u128 } else { 3 };
                            let c = (t << (16 * i)) - u128::from(op == Le);
                            cases.push((false, Input::Right(c)));
                        }
                    }
                    for (size, input) in cases {
                        let c = Case {
                            cpu,
                            op,
                            signed,
                            bytes,
                            size,
                            input,
                        };
                        for branch in [false, true] {
                            if branch && op == Cmp {
                                continue;
                            }
                            let key = format!("wide_cmp_{cpu}_{bytes}_{proofs}");
                            let body = c
                                .script(branch, false)
                                .map_err(|e| format!("{c:?} branch={branch}: {e}"))?;
                            prove_unsat(&key, &body, solver, 30_000)
                                .map_err(|e| format!("{c:?} branch={branch}: {e}"))?;
                            proofs += 1;
                            if matches!(input, Input::Pair) && matches!(op, Lt | Cmp) {
                                let wit = expect_sat(
                                    &format!("{key}_wrong_sign"),
                                    &c.script(branch, true)?,
                                    solver,
                                    30_000,
                                )?;
                                if wit.z3_model.is_none() && wit.cvc5_model.is_none() {
                                    return Err("missing sign witness".into());
                                }
                                mutations += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    Ok((proofs, mutations))
}
