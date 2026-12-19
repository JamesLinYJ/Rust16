//! Independent, fail-closed symbolic interpreter for straight-line
//! 386 dword shifts in a 16-bit code segment. Decode the bytes produced
//! by the live backend. Model only EAX/EDX and the declared frame slots.
//! Other opcodes, registers, addresses and partial accesses are errors.
//! No arithmetic flags are live out of these templates.

use crate::live_wide::{Shift, Wide};
use crate::smt::{ProofCert, SmtBuilder, SolverKind, bv_lit, prove_non_vacuous, prove_unsat};
use rust16::machine::Segment;
use std::collections::BTreeMap;

fn take(input: &mut &[u8]) -> Result<u8, String> {
    let (x, rest) = input.split_first().ok_or("truncated 386 instruction")?;
    *input = rest;
    Ok(*x)
}

fn lane(input: &mut &[u8]) -> Result<(i16, usize), String> {
    let m = take(input)?;
    let off = match m & 0xc7 {
        0x46 => i16::from(take(input)? as i8),
        0x86 => i16::from_le_bytes([take(input)?, take(input)?]),
        _ => return Err(format!("non-frame operand {m:02x}")),
    };
    let reg = match (m >> 3) & 7 {
        0 => 0, // EAX
        2 => 1, // EDX
        _ => return Err(format!("unmodeled register {m:02x}")),
    };
    Ok((off, reg))
}

fn count(input: &mut &[u8]) -> Result<u8, String> {
    let n = take(input)?;
    if !(1..32).contains(&n) {
        return Err(format!("noncanonical immediate count {n}"));
    }
    Ok(n)
}

fn execute(
    smt: &mut SmtBuilder,
    mut input: &[u8],
    src: i16,
    dst: i16,
    bits: u32,
) -> Result<String, String> {
    let mut mem = BTreeMap::new();
    let offsets = (0..bits as i16 / 8).step_by(4);
    for i in offsets.clone() {
        let lo = 8 * i;
        mem.insert(src + i, format!("((_ extract {} {lo}) x)", lo + 31));
    }
    let mut regs = ["a0".to_owned(), "d0".to_owned()];
    let mut borrow: Option<String> = None;
    while !input.is_empty() {
        if take(&mut input)? != 0x66 {
            return Err("missing operand-size override".into());
        }
        let opcode = take(&mut input)?;
        if !matches!(opcode, 0xb8 | 0x89 | 0x8b | 0x92 | 0x99 | 0x1b) {
            borrow = None;
        }
        let (out, expr) = match opcode {
            0xb8 => {
                let mut literal = [0; 4];
                for byte in &mut literal {
                    *byte = take(&mut input)?;
                }
                (0, bv_lit(u32::from_le_bytes(literal) as u128, 32))
            }
            0x2b | 0x1b => {
                let (off, r) = lane(&mut input)?;
                let rhs = mem.get(&off).ok_or("invalid SUB/SBB frame read")?;
                let lhs = format!("((_ zero_extend 1) {})", regs[r]);
                let mut sub = format!("((_ zero_extend 1) {rhs})");
                if opcode == 0x1b {
                    let cf = borrow.as_ref().ok_or("SBB without modeled carry")?;
                    sub = format!("(bvadd {sub} (ite {cf} (_ bv1 33) (_ bv0 33)))");
                }
                let name = smt.fresh("borrow");
                smt.define_bool(&name, &format!("(bvult {lhs} {sub})"));
                borrow = Some(name);
                (r, format!("((_ extract 31 0) (bvsub {lhs} {sub}))"))
            }
            0x8b => {
                let (off, r) = lane(&mut input)?;
                regs[r] = mem
                    .get(&off)
                    .ok_or_else(|| format!("invalid frame read {off}"))?
                    .clone();
                continue;
            }
            0x89 => {
                let (off, r) = lane(&mut input)?;
                if !offsets.clone().any(|i| off == dst + i) {
                    return Err(format!("invalid output write {off}"));
                }
                mem.insert(off, regs[r].clone());
                continue;
            }
            0x92 => {
                regs.swap(0, 1);
                continue;
            }
            0x99 => (
                1,
                format!("((_ sign_extend 31) ((_ extract 31 31) {}))", regs[0]),
            ),
            0x31 if take(&mut input)? == 0xd2 => (1, format!("(bvxor {0} {0})", regs[1])),
            0xc1 => {
                let op = match take(&mut input)? {
                    0xe0 => "bvshl",
                    0xe8 => "bvlshr",
                    0xf8 => "bvashr",
                    m => return Err(format!("unexpected single shift {m:02x}")),
                };
                let n = count(&mut input)?;
                (0, format!("({op} {} (_ bv{n} 32))", regs[0]))
            }
            0x0f => {
                let sub = take(&mut input)?;
                if take(&mut input)? != 0xd0 {
                    return Err("expected a double shift of EAX by EDX".into());
                }
                let n = count(&mut input)?;
                let [lo, hi] = &regs;
                let expr = match sub {
                    0xa4 => format!("((_ extract 63 32) (bvshl (concat {lo} {hi}) (_ bv{n} 64)))"),
                    0xac => format!("((_ extract 31 0) (bvlshr (concat {hi} {lo}) (_ bv{n} 64)))"),
                    _ => return Err(format!("unknown 0F {sub:02x}")),
                };
                (0, expr)
            }
            _ => return Err(format!("unmodeled 386 opcode {opcode:02x}")),
        };
        let name = smt.fresh("dword");
        smt.define_bv(&name, 32, &expr);
        regs[out] = name;
    }
    let mut lanes = Vec::new();
    for i in offsets.rev() {
        lanes.push(mem.get(&(dst + i)).ok_or("uninitialized output")?.clone());
    }
    lanes
        .into_iter()
        .reduce(|a, b| format!("(concat {a} {b})"))
        .ok_or_else(|| "empty output".into())
}

fn inputs(bits: u32) -> SmtBuilder {
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("x", bits);
    smt.declare_bv("a0", 32);
    smt.declare_bv("d0", 32);
    smt
}

/// Both widths, three directions, every count, independent and
/// aliased outputs. Offsets deliberately cross the disp8/16 boundary.
pub fn verify_fixed_shifts_386(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();
    let src = -131;
    for bits in [64, 128] {
        let wide = Wide::new((bits / 16) as i16, 386);
        for (op, spec) in [
            (Shift::Left, "bvshl"),
            (Shift::Logical, "bvlshr"),
            (Shift::Arithmetic, "bvashr"),
        ] {
            for dst in [src, 125] {
                let mut smt = inputs(bits);
                let mut checks = Vec::new();
                for n in 0..bits as u8 {
                    let mut code = Segment::default();
                    if !wide.fixed_shift(&mut code, dst, src, op, n) {
                        return Err(format!("missing 386 template {op:?}({bits}, {n})"));
                    }
                    let result = execute(&mut smt, &code.bytes, src, dst, bits)?;
                    let amount = bv_lit(n as u128, bits);
                    checks.push(format!("(= {result} ({spec} x {amount}))"));
                }
                smt.assert(&format!("(not (and {}))", checks.join(" ")));
                certs.push(prove_unsat(
                    &format!("386_{spec}_{bits}_dst_{dst}"),
                    smt.as_str(),
                    solver,
                    30_000,
                )?);
            }
        }
    }
    Ok(certs)
}

/// Flip SHLD to SHRD in a real template. Both solvers must find a
/// witness. Reject a missing prefix and a store outside the result.
pub fn verify_shift_mutation_386(solver: SolverKind) -> Result<ProofCert, String> {
    let mut code = Segment::default();
    if !Wide::new(4, 386).fixed_shift(&mut code, 32, -32, Shift::Left, 13) {
        return Err("missing mutation target".into());
    }
    let original = code.bytes;
    let mut changed = original.clone();
    let i = original
        .windows(3)
        .position(|w| w == [0x66, 0x0f, 0xa4])
        .ok_or("no SHLD")?;
    changed[i + 2] = 0xac;
    let mut smt = inputs(64);
    let result = execute(&mut smt, &changed, -32, 32, 64)?;
    smt.assert(&format!("(distinct {result} (bvshl x (_ bv13 64)))"));
    let mut stray = original.clone();
    let j = original
        .windows(3)
        .position(|w| w == [0x66, 0x89, 0x46])
        .ok_or("no store")?;
    stray[j + 3] = 40;
    for bytes in [&original[1..], &stray] {
        if execute(&mut inputs(64), bytes, -32, 32, 64).is_ok() {
            return Err("accepted a malformed 386 template".into());
        }
    }
    prove_non_vacuous("386_wrong_funnel_direction", smt.as_str(), solver, 30_000)
}

/// Check the 386 constant selector itself, including the dword SBB chain
/// for multiplication or signed division by -1.
pub fn verify_scaled_dwords(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    use crate::live_wide::ScaleOp::{Div, Mul};
    let mut certs = Vec::new();
    for bits in [64, 128] {
        let wide = Wide::new((bits / 16) as i16, 386);
        let src = -131;
        for dst in [src, 125] {
            let mut smt = inputs(bits);
            let mut checks = Vec::new();
            for (op, spec) in [(Mul, "bvshl"), (Div, "bvlshr")] {
                for n in 0..=bits {
                    let minus = n == bits;
                    let d = if minus {
                        u128::MAX >> (128 - bits)
                    } else {
                        1u128 << n
                    };
                    let p = wide
                        .scale(op, minus, d, false)
                        .ok_or("missing 386 power/unit")?;
                    if !p.can_store(dst, src) || p.looped() {
                        return Err("wrong 386 destination".into());
                    }
                    let mut code = Segment::default();
                    p.emit(&mut code, dst, src);
                    let actual = execute(&mut smt, &code.bytes, src, dst, bits)?;
                    let expect = if minus {
                        "(bvneg x)".to_string()
                    } else {
                        format!("({spec} x {})", bv_lit(n as u128, bits))
                    };
                    checks.push(format!("(= {actual} {expect})"));
                }
            }
            smt.assert(&format!("(not (and {}))", checks.join(" ")));
            certs.push(prove_unsat(
                &format!("scaled_dword_{bits}_dst_{dst}"),
                smt.as_str(),
                solver,
                30_000,
            )?);
        }
    }
    Ok(certs)
}
