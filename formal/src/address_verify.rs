//! Execute the same effective-address encoder as the code generator.
//! Read, store and materialize a word address with separate DS/SS/ES.
//! The specifications use a direct base + displacement + stride * index.

use crate::helpers_verify::make_segmented_state;
use crate::live_product as product;
use crate::smt::{ProofCert, SmtBuilder, SolverKind, prove_non_vacuous, prove_unsat};
use crate::x86_sym::{
    CpuState, ExecConfig, REG_AX, REG_BP, REG_CX, REG_DI, REG_DX, REG_SI, REG_SP, SEG_DS, SEG_SS,
    audit_pure_8086_stream, execute_prefix,
};
use rust16::machine::Segment;

#[path = "../../backend/src/address.rs"]
mod address;
#[path = "address_verify/affine.rs"]
mod affine;
use address::MemBase;

fn base(kind: usize, offset: i16) -> (MemBase, &'static str) {
    match kind {
        0 => (MemBase::Bp(offset), "bp0"),
        1 => (MemBase::Reg(3, offset), "bx0"),
        2 => (MemBase::Reg(6, offset), "si0"),
        3 => (MemBase::Reg(7, offset), "di0"),
        4 => (MemBase::Indexed(6, offset), "(bvadd bx0 si0)"),
        5 => (MemBase::Indexed(7, offset), "(bvadd bx0 di0)"),
        _ => unreachable!(),
    }
}

fn access(
    smt: &mut SmtBuilder,
    start: &CpuState,
    mut code: Segment,
    addr: MemBase,
    reference: String,
    segment: usize,
    wrong_segment: bool,
) -> Result<String, String> {
    // The first access is a read. A segment override on this instruction
    // must be observable even with an otherwise identical offset.
    if wrong_segment {
        code.emit(&[0x36]); // SS:
    }
    addr.emit(&mut code, 0x8b, 0, 0);
    if let Some(field) = addr.offset_by(2) {
        field.emit(&mut code, 0x89, 2, 0);
    } else {
        addr.emit(&mut code, 0x89, 2, 2);
    }
    addr.materialize(&mut code, 1);
    audit_pure_8086_stream(&code.bytes)?;
    let ret = execute_prefix(
        smt,
        &ExecConfig::new(&code.bytes, 0),
        start.clone(),
        code.bytes.len(),
    )?;
    let writes = ret.mem.writes.as_ref().ok_or("missing memory trace")?;
    let [lo, hi] = &writes[..] else {
        return Err("wrong indexed-store width".into());
    };
    let seg = &start.segs[segment];
    // Factor the proof at CX. LEA must equal the independent expression
    // and the load must equal the initial word there. Keeping that equality
    // separate avoids bit-blasting pointer multiplication inside SELECT.
    let word = start.mem.clone().read_u16(smt, seg, &ret.regs[REG_CX]);
    let effective = ret.regs[REG_CX].smt();
    let mut terms = vec![
        format!("(= {} {})", ret.regs[REG_AX].smt(), word.smt()),
        format!("(= {} {reference})", ret.regs[REG_CX].smt()),
        format!("(= {} {})", lo.0.smt(), seg.smt()),
        format!("(= {} {})", hi.0.smt(), seg.smt()),
        format!("(= {} (bvadd {effective} #x0002))", lo.1.smt()),
        format!("(= {} (bvadd {effective} #x0003))", hi.1.smt()),
        format!("(= (concat {} {}) dx0)", hi.2.smt(), lo.2.smt()),
    ];
    for r in [REG_BP, REG_SP, REG_DI, REG_SI, REG_DX] {
        terms.push(format!("(= {} {})", ret.regs[r].smt(), start.regs[r].smt()));
    }
    if start.segs != ret.segs {
        return Err("address sequence altered segment registers".into());
    }
    Ok(format!("(and {})", terms.join(" ")))
}

pub fn verify_addresses(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();
    let mut checked = 0;
    for kind in 0..6 {
        for ir in [6, 7] {
            let mut smt = SmtBuilder::new("QF_ABV");
            let mut start = make_segmented_state(&mut smt, 0x8000, 0);
            start.mem.writes = Some(Vec::new());
            let mut terms = Vec::new();
            for off in [i16::MIN, -129, -128, -1, 0, 1, 126, 127, 128, i16::MAX] {
                let (origin, expr) = base(kind, off);
                let root = format!("(bvadd {expr} #x{:04x})", off as u16);
                // Unscaled BP accesses must still read SS. Only a numeric
                // LEA followed by indirect access changes the base to BX.
                if ir == 6 {
                    terms.push(access(
                        &mut smt,
                        &start,
                        Segment::default(),
                        origin,
                        root.clone(),
                        if kind == 0 { SEG_SS } else { SEG_DS },
                        false,
                    )?);
                    checked += 1;
                }
                for stride in 1..=4 {
                    let mut code = Segment::default();
                    let addr = origin
                        .indexed(&mut code, ir, stride)
                        .ok_or("missed index lowering")?;
                    let idx = if ir == 6 { "si0" } else { "di0" };
                    let spec = format!("(bvadd {root} (bvmul {idx} (_ bv{stride} 16)))");
                    terms.push(access(&mut smt, &start, code, addr, spec, SEG_DS, false)?);
                    checked += 1;
                }
            }
            smt.assert(&format!("(not (and {}))", terms.join(" ")));
            certs.push(prove_unsat(
                &format!("address/base{kind}_index{ir}"),
                smt.as_str(),
                solver,
                15000,
            )?);
        }
    }
    if checked != 540 {
        return Err(format!("only {checked} address streams"));
    }
    let mut smt = SmtBuilder::new("QF_ABV");
    let mut start = make_segmented_state(&mut smt, 0x8000, 0);
    start.mem.writes = Some(Vec::new());
    let mutated = access(
        &mut smt,
        &start,
        Segment::default(),
        MemBase::Indexed(6, 0),
        "(bvadd bx0 si0)".into(),
        SEG_DS,
        true,
    )?;
    smt.assert(&format!("(not {mutated})"));
    certs.push(prove_non_vacuous(
        "address/different_segment_witness",
        smt.as_str(),
        solver,
        10000,
    )?);

    let mut smt = SmtBuilder::new("QF_BV");
    let start = crate::helpers_verify::make_initial_state_bv(&mut smt, 0x8000);
    let mut terms = Vec::new();
    for ir in [1, 6, 7] {
        for stride in 1..=4 {
            let mut out = Segment::default();
            if !address::add_to_pointer(&mut out, ir, stride, 86) {
                return Err("missing small stride".into());
            }
            audit_pure_8086_stream(&out.bytes)?;
            let ret = execute_prefix(
                &mut smt,
                &ExecConfig::new(&out.bytes, 0),
                start.clone(),
                out.bytes.len(),
            )?;
            let v = start.regs[ir as usize].smt();
            terms.push(format!(
                "(= {} (bvadd ax0 (bvmul {v} (_ bv{stride} 16))))",
                ret.regs[REG_AX].smt()
            ));
            if start.regs[1..] != ret.regs[1..] {
                return Err("small stride clobbered input".into());
            }
        }
    }
    smt.assert(&format!("(not (and {}))", terms.join(" ")));
    certs.push(prove_unsat(
        "address/thin_pointer_offsets",
        smt.as_str(),
        solver,
        10000,
    )?);
    eprintln!("ADDRESS {checked} segmented streams, 12 pointer additions");
    Ok(certs)
}

/// A second proof over actual 8086 code and segmented symbolic memory.
/// Includes both wrap boundaries for BP and the DP-selected odd factors.
pub fn verify_scaled_indices(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    use crate::x86_sym::bv16_add_const;
    use address::Index;

    affine::verify()?;
    let mut certs = Vec::new();
    let mut checked = 0;
    let offsets = [i16::MIN, -129, -128, -1, 0, 1, 126, 127, 128, i16::MAX];
    for stride in [1u16, 2, 3, 4, 8, 16] {
        let mut smt = SmtBuilder::new("QF_ABV");
        let mut start = make_segmented_state(&mut smt, 0x8000, 0);
        start.mem.writes = Some(Vec::new());
        let mut terms = Vec::new();
        for off in offsets {
            let at = bv16_add_const(&mut smt, &start.regs[REG_BP], off as u16);
            let idx = start
                .mem
                .clone()
                .read_u16(&mut smt, &start.segs[SEG_SS], &at);
            let expected = format!("(bvadd bx0 (bvmul {} (_ bv{stride} 16)))", idx.smt());
            let mut load = Segment::default();
            if !address::before_load(&mut load, Index::Stack(off), stride, 86) {
                return Err("missing frame index read".into());
            }
            terms.push(access(
                &mut smt,
                &start,
                load,
                MemBase::Reg(3, 0),
                expected.clone(),
                SEG_DS,
                false,
            )?);
            checked += 1;
            if stride == 2 {
                let mut store = Segment::default();
                address::add_private_word_index(&mut store, off);
                terms.push(access(
                    &mut smt,
                    &start,
                    store,
                    MemBase::Reg(3, 0),
                    expected,
                    SEG_DS,
                    false,
                )?);
                checked += 1;
            }
            if stride <= 4 {
                let suffix = u64::from(off as u16);
                let mut code = Segment::default();
                let addr = address::from_end(&mut code, suffix, u64::from(stride), 86)
                    .ok_or("missing suffix fold")?;
                let expected =
                    format!("(bvadd bx0 (bvmul (bvsub dx0 (_ bv{suffix} 16)) (_ bv{stride} 16)))");
                terms.push(access(
                    &mut smt, &start, code, addr, expected, SEG_DS, false,
                )?);
                checked += 1;
            }
        }
        smt.assert(&format!("(not (and {}))", terms.join(" ")));
        certs.push(prove_unsat(
            &format!("address/frame_and_suffix_x{stride}"),
            smt.as_str(),
            solver,
            30000,
        )?);
    }
    let total = checked;
    for (k, src) in [
        Index::Cx,
        Index::resident(6).ok_or("SI missing")?,
        Index::resident(7).ok_or("DI missing")?,
        Index::Stack(-129),
    ]
    .into_iter()
    .enumerate()
    {
        let mut smt = SmtBuilder::new("QF_ABV");
        let mut start = make_segmented_state(&mut smt, 0x8000, 0);
        start.mem.writes = Some(Vec::new());
        let input = match src {
            Index::Cx => "cx0".to_owned(),
            Index::Si => "si0".to_owned(),
            Index::Di => "di0".to_owned(),
            Index::Stack(off) => {
                let at = bv16_add_const(&mut smt, &start.regs[REG_BP], off as u16);
                start
                    .mem
                    .clone()
                    .read_u16(&mut smt, &start.segs[SEG_SS], &at)
                    .smt()
            }
        };
        let mut terms = Vec::new();
        for (n, speed) in [
            (0, false),
            (1, false),
            (2, false),
            (3, false),
            (4, false),
            (5, true),
            (7, true),
            (16, true),
            (32, false),
            (257, false),
            (0x8000, false),
            (0xffff, true),
        ] {
            let mut code = Segment::default();
            address::pointer_offset(&mut code, src, n, 86, speed);
            let ret = if code.bytes.is_empty() {
                start.clone()
            } else {
                audit_pure_8086_stream(&code.bytes)?;
                execute_prefix(
                    &mut smt,
                    &ExecConfig::new(&code.bytes, 0),
                    start.clone(),
                    code.bytes.len(),
                )?
            };
            if ret.regs[3..] != start.regs[3..]
                || ret.segs != start.segs
                || ret.mem.writes.as_ref().is_none_or(|w| !w.is_empty())
            {
                return Err(format!("non-scratch side effect {src:?} x {n}"));
            }
            terms.push(format!(
                "(= {} (bvadd ax0 (bvmul {input} (_ bv{n} 16))))",
                ret.regs[REG_AX].smt()
            ));
            checked += 1;
        }
        smt.assert(&format!("(not (and {}))", terms.join(" ")));
        certs.push(prove_unsat(
            &format!("address/affine_pointer_{k}"),
            smt.as_str(),
            solver,
            30000,
        )?);
    }
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("x", 16);
    smt.declare_bv("n", 16);
    smt.declare_bv("old", 32);
    smt.define_bv("prod", 16, "(bvmul x n)");
    smt.define_bv(
        "signed",
        32,
        "(bvmul ((_ sign_extend 16) x) ((_ sign_extend 16) n))",
    );
    smt.define_bv(
        "unsigned",
        32,
        "(bvmul ((_ zero_extend 16) x) ((_ zero_extend 16) n))",
    );
    smt.define_bv(
        "stored",
        32,
        "(concat ((_ extract 31 16) old) (bvadd ((_ extract 15 0) old) prod))",
    );
    smt.assert(
        "(or (distinct ((_ extract 15 0) signed) prod)
        (distinct ((_ extract 15 0) unsigned) prod)
        (distinct ((_ extract 31 16) old) ((_ extract 31 16) stored)))",
    );
    certs.push(prove_unsat(
        "address/imul_low_and_preserved_high",
        smt.as_str(),
        solver,
        30000,
    )?);
    if total != 110 || checked != 158 {
        return Err("index streams truncated".into());
    }
    eprintln!(
        "INDEX {total} memory accesses and {} actual pointer additions",
        checked - total
    );
    Ok(certs)
}
