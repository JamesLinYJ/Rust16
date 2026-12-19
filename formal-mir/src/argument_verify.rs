//! Observe every word of the outgoing area through a checked sret buffer.
//! The production bytes run between a frame setup and a POP-only observer.
//! In particular, no MOV SP,BP can mask an extra or missing push.
use crate::argument;
use crate::e2e_rustc_obj_tv::{
    TvArg, TvRet, build_obj_fn_tv_smt_with_cpu_tier, load_omf_for_tv_with_cpu_tier,
};
use crate::smt::{SolverKind, expect_sat, prove_unsat};
use rust16::host_omf::{Object, encode};

#[derive(Debug, Clone, Copy)]
enum Input {
    Frame(i16),
    Literal(u128),
}

#[derive(Debug, Clone, Copy)]
struct Case {
    cpu: u16,
    n: usize,
    speed: bool,
    input: Input,
}

impl Case {
    fn script(self, mutation: u8) -> Result<Option<String>, String> {
        let Self {
            cpu,
            n,
            speed,
            input,
        } = self;
        let name = "outgoing";
        let mut obj = Object::new(name);
        let code = &mut obj.code;
        code.publics.push((name.to_string(), 0));
        code.emit(&[0x55, 0x89, 0xe5]);
        let names = (0..n).map(|i| format!("a{i}")).collect::<Vec<_>>();
        let symbols = names.iter().map(String::as_str).collect::<Vec<_>>();
        let mut args = Vec::new();
        let bytes = 2 * n as u64;
        let expected = match input {
            Input::Frame(base) => {
                args.push(TvArg::Words(&symbols));
                if base < 0 {
                    code.arithmetic_word(0xec, 160);
                    for i in 0..n as i16 {
                        code.bp_operand(0x8b, 0, 8 + 2 * i);
                        code.bp_operand(0x89, 0, base + 2 * i);
                    }
                }
                if !argument::frame(code, cpu, speed, base, bytes) {
                    return Ok(None);
                }
                names.clone()
            }
            Input::Literal(value) => {
                if !argument::literal(code, cpu, speed, value, bytes) {
                    return Ok(None);
                }
                (0..n)
                    .map(|i| format!("#x{:04x}", (value >> (16 * i)) as u16))
                    .collect()
            }
        };
        code.bp_operand(0x8b, 3, 6);
        for i in 0..n {
            code.emit(&[0x58]);
            if mutation == 1 && i + 1 == n {
                code.emit(&[0x35, 1, 0]);
            }
            code.emit(&[0x89, 0x47, (2 * i) as u8]);
        }
        if mutation == 2 {
            code.emit(&[0x80, 0x77, bytes as u8, 1]);
        }
        if matches!(input, Input::Frame(base) if base < 0) {
            code.arithmetic_word(0xc4, 160);
        }
        code.emit(&[0x5d, 0xcb]);
        let module = load_omf_for_tv_with_cpu_tier(&encode(&obj)?, name, cpu)?;
        build_obj_fn_tv_smt_with_cpu_tier(&module, name, &args, &TvRet::SretWords(expected), cpu)
            .map(Some)
    }
}

pub fn verify_arguments(solver: SolverKind) -> Result<(usize, usize), String> {
    let (mut proofs, mut mutations) = (0, 0);
    for cpu in [8086, 186, 286, 386] {
        for speed in [false, true] {
            let frames = (3..=if cpu == 386 { 16 } else { 8 })
                .flat_map(|n| [8, -32, -132, -160].map(|base| (n, Input::Frame(base))));
            let constants = [4, 8].into_iter().flat_map(|n| {
                [
                    0,
                    1,
                    u128::MAX,
                    0x0001_0001_0000_0001_ffff_0000_ffff_0001,
                    0x0000_0001_0000_0002_0000_0003_0000_0004,
                    0x80ff_3210_80ff_3210_80ff_3210_80ff_3210,
                    0x7843_7842_7841_7840_7840_1240_1241_1242,
                    0xff7f_ff80_007f_0080_ffff_ff80_0000_007f,
                    0xa5a5_1111_a5a5_1111_a5a5_1112_a5a5_1111,
                    0x0000_8000_0000_8001_0000_8000_0000_8001,
                    0x1122_43ff_4710_0f00_ff01_3412_5588_04ab,
                ]
                .map(|x| (n, Input::Literal(x)))
            });
            for (n, input) in frames.chain(constants) {
                let case = Case {
                    cpu,
                    n,
                    speed,
                    input,
                };
                let Some(smt) = case.script(0).map_err(|e| format!("{case:?}: {e}"))? else {
                    continue;
                };
                let key = format!("outgoing_{cpu}_{speed}_{proofs}");
                prove_unsat(&key, &smt, solver, 30_000).map_err(|e| format!("{case:?}: {e}"))?;
                proofs += 1;
                if matches!((input, n), (Input::Frame(-132), 4) | (Input::Literal(1), 8)) {
                    for m in [1, 2] {
                        let witness = expect_sat(
                            &format!("{key}_{m}"),
                            &case.script(m)?.ok_or("missing mutation")?,
                            solver,
                            30_000,
                        )?;
                        if witness.z3_model.is_none() && witness.cvc5_model.is_none() {
                            return Err("missing outgoing argument witness".into());
                        }
                        mutations += 1;
                    }
                }
            }
        }
    }
    Ok((proofs, mutations))
}
