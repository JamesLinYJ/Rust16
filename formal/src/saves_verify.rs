//! Decode production PUSH/POP bytes, including operand size overrides,
//! on a 16-bit stack. The callee may replace both registers and all bytes
//! outside the caller's saved interval.

use crate::smt::{ProofCert, SmtBuilder, SolverKind, prove_non_vacuous, prove_unsat};
use rust16::machine::Segment;
#[path = "../../backend/src/saves.rs"]
mod saves;
use saves::Saves;

fn decode(mut bytes: &[u8], op: u8) -> Result<Vec<(usize, usize)>, String> {
    let mut result = Vec::new();
    while !bytes.is_empty() {
        let count = if let [0x66, rest @ ..] = bytes {
            bytes = rest;
            4
        } else {
            2
        };
        let (&code, rest) = bytes.split_first().ok_or("dangling operand prefix")?;
        bytes = rest;
        if ![op | 6, op | 7].contains(&code) {
            return Err(format!("unexpected caller save opcode {code:02x}"));
        }
        result.push((usize::from(code & 1), count));
    }
    Ok(result)
}

fn check(
    save: Saves,
    widths: [usize; 2],
    scratch: bool,
    mutation: bool,
    solver: SolverKind,
) -> Result<ProofCert, String> {
    let mut push = Segment::default();
    let mut pop = Segment::default();
    save.push(&mut push);
    save.pop(&mut pop);
    if mutation {
        // Remove both prefixes: still balanced, but no longer restores ESI.
        push.bytes.retain(|&b| b != 0x66);
        pop.bytes.retain(|&b| b != 0x66);
    }
    let writes = decode(&push.bytes, 0x50)?;
    let reads = decode(&pop.bytes, 0x58)?;
    if !mutation {
        let expected: Vec<_> = [1, 0]
            .into_iter()
            .filter(|&i| widths[i] != 0)
            .map(|i| (i, if scratch { 2 } else { widths[i] }))
            .collect();
        if writes != expected || !reads.iter().eq(expected.iter().rev()) {
            return Err(format!(
                "bad register widths {widths:?}: {writes:?} {reads:?}"
            ));
        }
    }
    let mut smt = SmtBuilder::new("QF_ABV");
    smt.declare_bv("sp0", 16);
    smt.declare_bv("probe", 16);
    smt.declare_mem16("before");
    smt.declare_mem16("returned");
    for r in 0..2 {
        smt.declare_bv(&format!("src{r}"), 32);
        smt.declare_bv(&format!("out{r}"), 32);
    }
    if scratch {
        smt.assert("(= ((_ extract 31 16) src0) ((_ extract 31 16) out0))");
    }
    let mut mem = "before".to_owned();
    let mut sp = "sp0".to_owned();
    let mut count = 0;
    for (reg, n) in writes {
        sp = format!("(bvsub {sp} (_ bv{n} 16))");
        for j in 0..n {
            let lo = 8 * j;
            let byte = format!("((_ extract {} {lo}) src{reg})", lo + 7);
            mem = format!("(store {mem} (bvadd {sp} (_ bv{j} 16)) {byte})");
        }
        count += n;
    }
    smt.define_mem16("saved", &mem);
    for i in 0..count {
        let addr = format!("(bvadd {sp} (_ bv{i} 16))");
        smt.assert(&format!(
            "(= (select returned {addr}) (select saved {addr}))"
        ));
    }
    let mut terms = vec![format!(
        "(=> (bvuge (bvsub probe {sp}) (_ bv{count} 16)) (=
        (select saved probe) (select before probe)))"
    )];
    let mut restored = ["out0".to_owned(), "out1".to_owned()];
    for (reg, n) in reads {
        let mut v = format!("(select returned {sp})");
        for j in 1..n {
            v = format!("(concat (select returned (bvadd {sp} (_ bv{j} 16))) {v})");
        }
        restored[reg] = if n == 4 {
            v
        } else {
            format!("(concat ((_ extract 31 16) {}) {v})", restored[reg])
        };
        sp = format!("(bvadd {sp} (_ bv{n} 16))");
    }
    terms.push(format!("(= {sp} sp0)"));
    for (reg, n) in widths.into_iter().enumerate() {
        if n > 0 {
            let slice = format!("(_ extract {} 0)", 8 * n - 1);
            terms.push(format!(
                "(= ({slice} src{reg}) ({slice} {}))",
                restored[reg]
            ));
        }
    }
    smt.assert(&format!("(not (and {}))", terms.join(" ")));
    if mutation {
        return prove_non_vacuous("saves/balanced_but_narrow", smt.as_str(), solver, 10000);
    }
    let label = if scratch {
        "saves/word_only_scratch".into()
    } else {
        format!("saves/si{}_di{}", widths[0], widths[1])
    };
    prove_unsat(&label, smt.as_str(), solver, 10000)
}

pub fn verify_caller_saves(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();
    for si in [0, 2, 4] {
        for di in [0, 2, 4] {
            let mut save = Saves::default();
            for (reg, width) in [(6, si), (7, di)] {
                if width != 0 {
                    save.require(reg, width == 4);
                    save.require(reg, false);
                }
            }
            certs.push(check(save, [si, di], false, false, solver)?);
            if si == 4 && di == 2 {
                certs.push(check(save, [si, di], false, true, solver)?);
            }
        }
    }
    certs.push(check(Saves::index(true), [4, 0], true, false, solver)?);
    Ok(certs)
}
