//! Equality of actual peephole output, including flags and both register halves.
//! The only unobserved registers can be explicitly dead SI/DI colors.

use super::{
    ProofCert, SatWitness, Segment, SmtBuilder, SolverKind, expect_sat, live_backend_peephole,
    make_shared_pair_386, prove_unsat, run_fn_with_hooks,
};

fn differs(
    smt: &mut SmtBuilder,
    tag: &str,
    before: &[u8],
    after: &[u8],
    cpu: u16,
    dead: u8,
) -> Result<String, String> {
    let (sa, sb, _) = make_shared_pair_386(smt, tag, cpu == 386);
    let exec = |smt: &mut SmtBuilder, code: &[u8], state| {
        let mut bytes = code.to_vec();
        bytes.push(0xcb);
        run_fn_with_hooks(smt, &bytes, cpu, state, &[])
    };
    let (mut a, ar, ax) = exec(smt, before, sa)?;
    let (mut b, br, bx) = exec(smt, after, sb)?;
    let mut terms = vec![
        a.path_cond.smt(),
        b.path_cond.smt(),
        format!(
            "(not (or {} {} {} {} {} {}))",
            ax.aborted.smt(),
            bx.aborted.smt(),
            ax.trapped.smt(),
            bx.trapped.smt(),
            ax.unroll_overflow.smt(),
            bx.unroll_overflow.smt()
        ),
    ];
    let mut eq = |l: String, r: String| terms.push(format!("(= {l} {r})"));
    eq(ar.0.smt(), br.0.smt());
    eq(ar.1.smt(), br.1.smt());
    for r in 0..8 {
        if dead & 0xc0 & (1 << r) == 0 {
            eq(a.regs[r].smt(), b.regs[r].smt());
            eq(a.regs_hi[r].smt(), b.regs_hi[r].smt());
        }
    }
    for (l, r) in a.segs.iter().zip(&b.segs) {
        eq(l.smt(), r.smt());
    }
    let (l, r) = (&a.flags, &b.flags);
    for (x, y) in [
        (&l.cf, &r.cf),
        (&l.of, &r.of),
        (&l.pf, &r.pf),
        (&l.zf, &r.zf),
        (&l.sf, &r.sf),
        (&l.df, &r.df),
        (&l.if_, &r.if_),
    ] {
        eq(x.smt(), y.smt());
    }
    eq(l.extra.smt(), r.extra.smt());
    eq(a.mem.as_smt_array(smt), b.mem.as_smt_array(smt));
    Ok(format!("(not (and {}))", terms.join(" ")))
}

fn emit(width32: bool, kind: u8, form: u8) -> (Vec<u8>, u8) {
    let mut code = Vec::new();
    let mut insn = |bytes: &[u8]| {
        if width32 {
            code.push(0x66);
        }
        code.extend_from_slice(bytes);
    };
    let dst = if form & 1 == 0 { 0 } else { 2 };
    let tmp = if form & 2 == 0 { 6 } else { 7 };
    insn(&[0x89, 0xc0 | (dst << 3) | tmp]);
    match form {
        0 | 1 => insn(&[0x8b, 0x46 | (dst << 3), 0xf8]),
        2 | 3 => insn(&[0x8b, 0x86 | (dst << 3), 0x2c, 1]),
        4 => insn(&[0x89, 0xc8 | dst]),
        5 => insn(&[0x8b, 0xc1 | (dst << 3)]),
        _ => {
            let imm: u32 = match form {
                6 | 7 => 0xffff_ff80,
                8 | 9 => 0x7f,
                10 | 11 => 0x80,
                _ => 0x8001_ff7f,
            };
            let mut bytes = vec![0xb8 | dst];
            bytes.extend_from_slice(&imm.to_le_bytes()[..if width32 { 4 } else { 2 }]);
            insn(&bytes);
        }
    }
    if form & 1 == 0 {
        insn(&[kind | 1, 0xc0 | (tmp << 3) | dst]);
    } else {
        insn(&[kind | 3, 0xc0 | (dst << 3) | tmp]);
    }
    (code, 1 << tmp)
}

/// 280 machine-code comparisons, in ten solver batches. The operands in the
/// register and frame forms are unconstrained. Immediate cases additionally
/// straddle both boundaries of the signed-byte encoding.
pub fn verify_commutative_edges(
    solver: SolverKind,
) -> Result<(Vec<ProofCert>, Vec<SatWitness>), String> {
    let mut certs = Vec::new();
    for (wide, cpu) in [(false, 8086), (true, 386)] {
        for kind in [0, 8, 16, 32, 48] {
            let mut smt = SmtBuilder::new("QF_ABV");
            let mut violations = Vec::new();
            for form in 0..14 {
                let (bytes, mask) = emit(wide, kind, form);
                for dead in [0, mask] {
                    let mut seg = Segment::default();
                    seg.emit(&bytes);
                    live_backend_peephole::optimize_block(&mut seg, 0, 0, dead, 4, &mut []);
                    if seg.bytes.len() >= bytes.len()
                        || (dead != 0 && seg.bytes.len() > if wide { 7 } else { 4 })
                    {
                        return Err(format!(
                            "missed fold {dead:02x}: {bytes:02x?} -> {:02x?}",
                            seg.bytes
                        ));
                    }
                    violations.push(differs(
                        &mut smt,
                        &format!("p{form}_{dead}"),
                        &bytes,
                        &seg.bytes,
                        cpu,
                        dead,
                    )?);
                }
            }
            smt.assert(&format!("(or {})", violations.join(" ")));
            certs.push(prove_unsat(
                &format!("edge_fold_{cpu}_{kind}"),
                smt.as_str(),
                solver,
                30_000,
            )?);
        }
    }
    let mut witnesses = Vec::new();
    let cases: [(&str, &[u8], &[u8]); 4] = [
        ("live_si", &[0x89, 0xc6], &[]),
        ("lost_carry", &[0x11, 0xd0], &[0x01, 0xd0]),
        (
            "reversed_sub",
            &[0x89, 0xc6, 0x89, 0xd0, 0x29, 0xf0],
            &[0x89, 0xc6, 0x29, 0xd0],
        ),
        // A 16-bit MOV does not copy the high half of EAX to ESI.
        (
            "low_half_only",
            &[0x89, 0xc6, 0x66, 0x89, 0xd0, 0x66, 0x01, 0xf0],
            &[0x89, 0xc6, 0x66, 0x01, 0xd0],
        ),
    ];
    for (tag, orig, bad) in cases {
        let mut smt = SmtBuilder::new("QF_ABV");
        let diff = differs(&mut smt, tag, orig, bad, 386, 0)?;
        smt.assert(&diff);
        witnesses.push(expect_sat(
            &format!("edge_mutant_{tag}"),
            smt.as_str(),
            solver,
            30_000,
        )?);
    }
    Ok((certs, witnesses))
}
