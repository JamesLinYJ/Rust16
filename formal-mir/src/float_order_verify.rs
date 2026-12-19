//! Symbolically execute the actual relaxed comparison fragments, after
//! OMF round-trip, against the SMT floating-point theory. In particular,
//! fp.eq has IEEE equality semantics for NaNs and the two signed zeros.
use crate::compare::Relation::{self, *};
use crate::e2e_rustc_obj_tv::{
    TvArg, TvRet, build_obj_fn_tv_smt_with_cpu_tier, load_omf_for_tv_with_cpu_tier,
};
use crate::float_order::{self, Other};
use crate::smt::{SolverKind, bv_lit, expect_sat, prove_unsat};
use rust16::host_omf::{Object, encode};

fn ieee(op: Relation, bytes: i16, x: &str, y: &str) -> String {
    let fmt = if bytes == 4 { "8 24" } else { "11 53" };
    let rel = match op {
        Eq | Ne => "eq",
        Lt => "lt",
        Le => "leq",
        Gt => "gt",
        Ge => "geq",
        Cmp => unreachable!(),
    };
    let expr = format!("(fp.{rel} ((_ to_fp {fmt}) {x}) ((_ to_fp {fmt}) {y}))");
    if op == Ne {
        format!("(not {expr})")
    } else {
        expr
    }
}

#[derive(Debug, Clone, Copy)]
struct Case {
    cpu: u16,
    bytes: i16,
    op: Relation,
    rhs: Other,
}

impl Case {
    fn script(self, mutate: bool) -> Result<String, String> {
        let Self {
            cpu,
            bytes,
            op,
            rhs,
        } = self;
        let name = "compare_float";
        let mut obj = Object::new(name);
        let code = &mut obj.code;
        code.publics.push((name.to_owned(), 0));
        code.emit(&[0x55, 0x89, 0xe5]);
        let words = &["a0", "a1", "a2", "a3"][..bytes as usize / 2];
        let x = words[1..]
            .iter()
            .fold("a0".to_string(), |t, high| format!("(concat {high} {t})"));
        let y = match rhs {
            Other::Same => x.clone(),
            Other::Bits(bits) => bv_lit(bits.into(), 8 * bytes as u32),
        };
        let mut test = float_order::classify(op, bytes, rhs);
        if mutate {
            use float_order::Test;
            test = match test {
                Test::Zero(eq) => Test::Equal(0, eq),
                Test::Ordered(ok) => Test::Fixed(ok),
                Test::Range(lo, end) => Test::Range(lo + 1, end),
                Test::Split(pos, neg) => Test::Split(pos, neg - 1),
                _ => return Err("not a floating mutation target".into()),
            };
        }
        let (fragment, cc) = float_order::emit(6, bytes, cpu, test)?;
        code.emit(&fragment);
        // MOV AX,1 does not disturb the condition flags.
        code.emit(&[0xb8, 1, 0, 0x70 + cc, 1, 0x48, 0x5d, 0xcb]);
        let m = load_omf_for_tv_with_cpu_tier(&encode(&obj)?, name, cpu)?;
        let spec = TvRet::IeeeU16(format!("(ite {} #x0001 #x0000)", ieee(op, bytes, &x, &y)));
        build_obj_fn_tv_smt_with_cpu_tier(&m, name, &[TvArg::Words(words)], &spec, cpu)
    }
}

pub fn verify_float_predicates(solver: SolverKind) -> Result<(usize, usize), String> {
    let (mut proofs, mut mutations) = (0, 0);
    for cpu in [8086, 386] {
        for (bytes, inf) in [(4i16, 0x7f80_0000u64), (8, 0x7ff0_0000_0000_0000)] {
            let sign = 1u64 << (8 * bytes - 1);
            let normal = sign - inf;
            let one = (sign >> 1) - normal;
            let mut operands = vec![Other::Same];
            for mag in [
                0,
                1,
                2,
                normal - 1,
                normal,
                one - 1,
                one,
                one + 1,
                one + 0x10000,
                one + 0x5123,
                inf - 1,
                inf,
                inf + 1,
                sign - 1,
            ] {
                operands.push(Other::Bits(mag));
                operands.push(Other::Bits(mag | sign));
            }
            if bytes == 8 {
                for mag in [one + 0x0000_0011_2222_3333, one + 0x0000_0001_0000_0000] {
                    operands.push(Other::Bits(mag));
                    operands.push(Other::Bits(mag | sign));
                }
            }
            for rhs in operands {
                for op in [Eq, Ne, Lt, Le, Gt, Ge] {
                    let case = Case {
                        cpu,
                        bytes,
                        op,
                        rhs,
                    };
                    let key = format!("ieee_order_{cpu}_{bytes}_{op:?}_{proofs}");
                    let query = case.script(false).map_err(|e| format!("{case:?}: {e}"))?;
                    prove_unsat(&key, &query, solver, 30_000)
                        .map_err(|e| format!("{case:?}: {e}"))?;
                    proofs += 1;
                    if matches!((rhs, op), (Other::Bits(0), Eq) | (Other::Same, Ne))
                        || (rhs == Other::Bits(one) && matches!(op, Ge | Le))
                    {
                        let witness =
                            expect_sat(&format!("{key}_mut"), &case.script(true)?, solver, 30_000)?;
                        if witness.z3_model.is_none() && witness.cvc5_model.is_none() {
                            return Err("missing floating comparison witness".into());
                        }
                        mutations += 1;
                    }
                }
            }
        }
    }
    Ok((proofs, mutations))
}
