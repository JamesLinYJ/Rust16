//! Independent bounded optimality and control-flow checks for the shared
//! branch emitter. This oracle enumerates full assignments, with no greedy
//! relaxation, displacement slack or prefix reduction from the optimizer.

use crate::helpers_verify::make_initial_state_bv;
use crate::smt::{ProofCert, SmtBuilder, SolverKind, prove_non_vacuous, prove_unsat};
use rust16::machine::{
    Reloc, RelocKind, Segment,
    relax::{BranchEntry, shorten_branches_and_invert},
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Kind {
    Jump,
    Cond,
    Call,
}
use Kind::*;

impl Kind {
    fn wide(self, cpu: u16) -> usize {
        match self {
            Jump | Call => 3,
            Cond if cpu == 386 => 4,
            Cond => 5,
        }
    }
}

fn digits(mut n: usize, radix: usize) -> [usize; 3] {
    std::array::from_fn(|_| {
        let i = n % radix;
        n /= radix;
        i
    })
}

fn optimum(kinds: [Kind; 3], targets: [usize; 3], gap: [usize; 3], cpu: u16) -> [usize; 4] {
    let mut best = [usize::MAX; 4];
    for form in 0..27 {
        let mut size = digits(form, 3);
        let mut pos = [0; 4];
        let mut valid = true;
        for i in 0..3 {
            if kinds[i] == Call && size[i] != 2 {
                valid = false;
                break;
            }
            size[i] = match size[i] {
                0 => 0,
                1 => 2,
                _ => kinds[i].wide(cpu),
            };
            pos[i + 1] = pos[i] + size[i] + gap[i];
        }
        if !valid {
            continue;
        }
        // An omission must be a forward fallthrough. Deleting a
        // self-loop would also produce zero displacement but is illegal.
        if (0..3).all(|i| {
            let d = pos[targets[i]] as isize - (pos[i] + size[i]) as isize;
            match size[i] {
                0 => targets[i] > i && d == 0,
                2 => (-128..=127).contains(&d),
                _ => true,
            }
        }) {
            for (b, p) in best.iter_mut().zip(pos) {
                *b = (*b).min(p);
            }
        }
    }
    best
}

fn decoded_target(buf: &[u8], kind: Kind, at: usize, cpu: u16) -> Option<usize> {
    let d = match (kind, buf) {
        (Jump | Cond, []) => return Some(at),
        (Jump, [0xeb, d]) | (Cond, [0x74, d]) => i16::from(*d as i8),
        (Call, [0xe8, l, h]) | (Jump, [0xe9, l, h]) => i16::from_le_bytes([*l, *h]),
        (Cond, [0x75, 3, 0xe9, l, h]) if cpu < 386 => i16::from_le_bytes([*l, *h]),
        (Cond, [0x0f, 0x84, l, h]) if cpu == 386 => i16::from_le_bytes([*l, *h]),
        _ => return None,
    };
    (at + buf.len()).checked_add_signed(d as isize)
}

fn enumerate() -> Result<(), String> {
    let gaps = [0, 1, 62, 124, 125, 126, 127, 128];
    let mut code = Vec::with_capacity(500);
    let mut cases = 0;
    for cpu in [86, 386] {
        for k in 0..27 {
            let kinds = digits(k, 3).map(|i| [Jump, Cond, Call][i]);
            for g in 0..gaps.len().pow(3) {
                let gap = digits(g, gaps.len()).map(|i| gaps[i]);
                for spec in 0..64 {
                    let targets = digits(spec, 4);
                    let mut labels = [0; 4];
                    code.clear();
                    let branches: [BranchEntry; 3] = std::array::from_fn(|i| {
                        let start = code.len();
                        let kind = kinds[i];
                        let end = start + kind.wide(86);
                        code.resize(end, 0);
                        if kind == Call {
                            code[start] = 0xe8;
                        }
                        code.resize(end + gap[i], 0x90);
                        labels[i + 1] = code.len();
                        BranchEntry {
                            start,
                            end,
                            target_label: targets[i],
                            condition: (kind == Cond).then_some(0x74),
                            relaxable: kind != Call,
                        }
                    });
                    // Protect every boundary so no inversion hides a label.
                    // Calls and relocations following the last branch must
                    // still point to their original operand bytes.
                    let mut calls = [(code.len() + 1, String::new())];
                    let mut relocs = [Reloc {
                        offset: code.len() + 1,
                        kind: RelocKind::Far32,
                        symbol: String::new(),
                        addend: 0,
                    }];
                    code.extend_from_slice(&[0x9a, 1, 2, 3, 4, 0xcb]);
                    shorten_branches_and_invert(
                        &mut code,
                        &mut labels,
                        &branches,
                        &mut [],
                        &mut calls,
                        &mut relocs,
                        cpu,
                    )?;
                    let expected = optimum(kinds, targets, gap, cpu);
                    let last = expected[3];
                    if labels != expected
                        || relocs[0].offset != last + 1
                        || calls[0].0 != last + 1
                        || code.get(last..) != Some(&[0x9a, 1, 2, 3, 4, 0xcb][..])
                    {
                        return Err(format!(
                            "nonminimal layout {kinds:?} {gap:?} {targets:?} cpu={cpu} {labels:?} expected {expected:?}"
                        ));
                    }
                    for i in 0..3 {
                        let end = labels[i + 1] - gap[i];
                        let buf = &code[labels[i]..end];
                        if decoded_target(buf, kinds[i], labels[i], cpu) != Some(labels[targets[i]])
                            || (buf.is_empty() && targets[i] <= i)
                            || !code[end..labels[i + 1]].iter().all(|&b| b == 0x90)
                        {
                            return Err(format!(
                                "invalid edge {i} {buf:x?} {kinds:?} {gap:?} {targets:?} cpu={cpu}"
                            ));
                        }
                    }
                    cases += 1;
                }
            }
        }
    }
    if cases != 1_769_472 {
        return Err("branch matrix truncated".into());
    }
    eprintln!("BRANCH {cases} layouts, 27 assignments each, every prefix and destination checked");
    Ok(())
}

/// Use the opcodes and displacements emitted on each tier. Symbolic flags
/// and a symbolic IP base quantify over both outcomes and all placements.
fn inversions(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut smt = SmtBuilder::new("QF_BV");
    let state = make_initial_state_bv(&mut smt, 0x8000);
    smt.declare_bv("ip", 16);
    let mut fail = Vec::new();
    let mut mutation = None;
    for cc in 0x70..=0x7f {
        let taken = state.eval_cc(&mut smt, cc).smt();
        for cpu in [86, 186, 286, 386] {
            for gap in [1, 127, 128, 32767, 32768, 65500] {
                let mut s = Segment::default();
                s.branch(cc, "fall");
                s.relative(0xe9, "dest");
                s.label("fall");
                s.bytes.resize(s.bytes.len() + gap, 0x90);
                s.label("dest");
                s.relax_branches_for(cpu)?;
                let fall = s.label_offset("fall");
                let dest = s.label_offset("dest");
                if dest != fall + gap || dest != s.bytes.len() {
                    return Err("wrong label rebase".into());
                }
                let (actual, delta, reversed) = match s.bytes[..fall] {
                    [short, d] if (0x70..=0x7f).contains(&short) && gap <= 127 => {
                        (short, i16::from(d as i8) as u16, false)
                    }
                    [0x0f, near, l, h]
                        if cpu == 386 && (0x80..=0x8f).contains(&near) && gap > 127 =>
                    {
                        (near, u16::from_le_bytes([l, h]), false)
                    }
                    [skip, 3, 0xe9, l, h]
                        if cpu < 386 && (0x70..=0x7f).contains(&skip) && gap > 127 =>
                    {
                        (skip, u16::from_le_bytes([l, h]), true)
                    }
                    _ => return Err(format!("incorrect branch form on {cpu} {cc:x} gap {gap}")),
                };
                let mut test = state.eval_cc(&mut smt, actual).smt();
                if reversed {
                    test = format!("(not {test})");
                }
                let next = format!("(bvadd ip (_ bv{fall} 16))");
                let edge = format!("(bvadd {next} (_ bv{delta} 16))");
                let expect = format!("(ite {taken} {next} (bvadd ip (_ bv{dest} 16)))");
                fail.push(format!("(distinct (ite {test} {edge} {next}) {expect})"));
                mutation.get_or_insert_with(|| {
                    format!("(distinct (ite {test} {next} {edge}) {expect})")
                });
            }
        }
    }
    let mut bad = smt.clone();
    bad.assert(&mutation.unwrap());
    smt.assert(&format!("(or {})", fail.join(" ")));
    Ok(vec![
        prove_non_vacuous("branch/missing_inversion", &bad.finish(), solver, 10000)?,
        prove_unsat(
            "branch/384_live_encodings_all_flags",
            &smt.finish(),
            solver,
            10000,
        )?,
    ])
}

/// Pure Jcc and JMP leave all flags and data alone. Collapse these edges
/// until the next observable instruction, exit, or pure control loop. Keep
/// LOOP and JCXZ as observations with *both* successors. This validation
/// is scoped to the built-in 8086 helpers, with conventional external calls
/// (no callee examines its caller's saved IP or code bytes).
#[derive(PartialEq, Eq)]
struct Behavior {
    plain: Vec<Vec<u8>>,
    successors: Vec<[usize; 32]>,
    entries: Vec<String>,
    calls: Vec<(usize, String)>,
    relocs: Vec<(usize, Reloc)>,
}

#[derive(Clone, Copy)]
enum Boundary {
    Effect(usize),
    Transfer { op: u8, dest: usize, next: usize },
}

fn taken(op: u8, flags: usize) -> bool {
    let c = flags & 1 != 0;
    let p = flags & 2 != 0;
    let z = flags & 4 != 0;
    let s = flags & 8 != 0;
    let o = flags & 16 != 0;
    match op {
        0x70 => o,
        0x71 => !o,
        0x72 => c,
        0x73 => !c,
        0x74 => z,
        0x75 => !z,
        0x76 => c || z,
        0x77 => !c && !z,
        0x78 => s,
        0x79 => !s,
        0x7a => p,
        0x7b => !p,
        0x7c => s != o,
        0x7d => s == o,
        0x7e => z || s != o,
        0x7f => !z && s == o,
        0xeb | 0xe9 => true,
        _ => unreachable!(),
    }
}

fn observations(
    bytes: &[u8],
    publics: Vec<(String, usize)>,
    calls: Vec<(usize, String)>,
    relocs: Vec<Reloc>,
) -> Result<Behavior, String> {
    let mut at = vec![None; bytes.len() + 1];
    let mut body = Vec::new();
    let mut edges = vec![0];
    let mut spans = Vec::new();
    crate::x86_sym::walk_pure_8086(bytes, |start, end| spans.push((start, end)))?;
    for (start, end) in spans {
        let raw = &bytes[start..end];
        let op = raw[0];
        let relative = |d: i16| {
            end.checked_add_signed(d as isize)
                .filter(|&t| t <= bytes.len())
                .ok_or_else(|| format!("out of range transfer at {start}"))
        };
        match raw {
            [0x70..=0x7f | 0xeb, d] => {
                at[start] = Some(Boundary::Transfer {
                    op,
                    dest: relative(*d as i8 as i16)?,
                    next: end,
                })
            }
            [0xe9, l, h] => {
                at[start] = Some(Boundary::Transfer {
                    op,
                    dest: relative(i16::from_le_bytes([*l, *h]))?,
                    next: end,
                })
            }
            [0xea, _, _, _, _] => {
                // A far tail transfer is an effect with a relocated target,
                // and has no fallthrough edge into the following symbol.
                at[start] = Some(Boundary::Effect(body.len()));
                body.push(raw.to_vec());
            }
            _ => {
                let bare = raw
                    .iter()
                    .find(|&&b| !matches!(b, 0x26 | 0x2e | 0x36 | 0x3e | 0xf0 | 0xf2 | 0xf3))
                    .copied();
                if matches!(bare, Some(0x70..=0x7f | 0xe8..=0xeb))
                    || (bare != Some(op) && matches!(bare, Some(0xe0..=0xe3)))
                {
                    return Err(format!("unsupported helper transfer {raw:x?}"));
                }
                at[start] = Some(Boundary::Effect(body.len()));
                body.push(raw.to_vec());
                edges.push(end);
                if let [0xe0..=0xe3, d] = raw {
                    edges.push(relative(*d as i8 as i16)?);
                }
            }
        }
    }
    at[bytes.len()] = Some(Boundary::Effect(body.len()));
    let mut entries = Vec::new();
    for (name, pc) in publics {
        edges.push(pc);
        entries.push(name);
    }
    let mut successors = Vec::new();
    for pc in edges {
        let mut row = [usize::MAX; 32]; // distinction between divergence and ordinary exit
        for (flags, value) in row.iter_mut().enumerate() {
            let mut dest = pc;
            // Fixed flags make these edges deterministic. If control
            // has not left the chain after |code| steps, a PC repeats.
            for _ in 0..=bytes.len() {
                match at
                    .get(dest)
                    .copied()
                    .flatten()
                    .ok_or_else(|| format!("edge into operand at {dest}"))?
                {
                    Boundary::Effect(i) => {
                        *value = i;
                        break;
                    }
                    Boundary::Transfer {
                        op,
                        dest: target,
                        next,
                    } => dest = if taken(op, flags) { target } else { next },
                }
            }
        }
        successors.push(row);
    }
    let mut mapped = Vec::new();
    for (pos, name) in calls {
        let Some(Boundary::Effect(idx)) = pos
            .checked_sub(1)
            .and_then(|p| at.get(p))
            .copied()
            .flatten()
        else {
            return Err("call fixup outside effect".into());
        };
        if body.get(idx).and_then(|b| b.first()) != Some(&0x9a) {
            return Err("call opcode not found".into());
        }
        mapped.push((idx, name));
    }
    let mut sites = Vec::new();
    for mut r in relocs {
        let (pos, idx) = (0..=r.offset)
            .rev()
            .find_map(|pos| match at.get(pos) {
                Some(Some(Boundary::Effect(idx))) => Some((pos, *idx)),
                _ => None,
            })
            .ok_or("relocation outside effect")?;
        r.offset -= pos;
        if body
            .get(idx)
            .is_none_or(|b| r.offset + r.kind.width() > b.len())
        {
            return Err("relocation overflow".into());
        }
        sites.push((idx, r));
    }
    Ok(Behavior {
        plain: body,
        successors,
        entries,
        calls: mapped,
        relocs: sites,
    })
}

fn helpers() -> Result<(), String> {
    use crate::live_helpers::Helper::*;
    use crate::live_softfloat::SoftFloatHelper::*;
    let mut n = 0;
    let mut checked = 0;
    let mut compare = |name: &str, mut s: Segment, mut optimized: Segment| -> Result<(), String> {
        let entries = std::mem::take(&mut s.publics);
        let calls = std::mem::take(&mut s.calls);
        let relocs = std::mem::take(&mut s.relocs);
        let old = observations(&s.resolve()?, entries, calls, relocs)?;
        optimized.relax_branches()?;
        let new = observations(
            &optimized.bytes,
            optimized.publics,
            optimized.calls,
            optimized.relocs,
        )?;
        if old != new {
            return Err(format!("helper transition mismatch {name}"));
        }
        n += 1;
        checked += old.successors.len() * 32;
        Ok(())
    };
    for h in [
        Udiv32, Urem32, Sdiv32, Srem32, UmulOvf32, SmulOvf32, Mul64, UmulOvf64, SmulOvf64, Udiv64,
        Urem64, Sdiv64, Srem64, Shl64, Shr64, Sar64, Mul128, UmulOvf128, SmulOvf128, Udiv128,
        Urem128, Sdiv128, Srem128, Shl128, Shr128, Sar128,
    ] {
        let emit = || {
            let mut s = Segment::default();
            crate::live_helpers::emit_all(&[h].into_iter().collect(), &mut s);
            s
        };
        compare(h.symbol(), emit(), emit())?;
    }
    for h in [
        F32Add, F32Sub, F32Mul, F32Div, F32Cmp, F32Sqrt, F64Add, F64Sub, F64Mul, F64Div, F64Cmp,
        F64Sqrt,
    ] {
        let emit = || {
            let mut s = Segment::default();
            crate::live_softfloat::emit_all(&[h].into_iter().collect(), &mut s);
            s
        };
        compare(h.symbol(), emit(), emit())?;
    }
    for pair in [
        [Udiv64, Urem64],
        [Sdiv64, Srem64],
        [Udiv128, Urem128],
        [Sdiv128, Srem128],
    ] {
        let emit = || {
            let mut s = Segment::default();
            crate::live_helpers::emit_all(&pair.into_iter().collect(), &mut s);
            s
        };
        compare(pair[0].symbol(), emit(), emit())?;
    }
    if n != 42 {
        return Err("helper coverage incomplete".into());
    }
    let observe = |op| observations(&[op, 1, 0x40, 0xcb], vec![], vec![], vec![]);
    if observe(0x74)? == observe(0x75)? || observe(0x74)? == observe(0xeb)? {
        return Err("observer missed a changed condition".into());
    }
    eprintln!("HELPERS {n} unrelaxed/relaxed pairs, {checked} flag-conditioned continuations");
    Ok(())
}

pub fn verify_minimum_branches(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    helpers()?;
    enumerate()?;
    let mut certs = inversions(solver)?;
    // For an earlier source the all-short endpoint of the widened item
    // must be at or before the target. For a later source the target must
    // lie at or before its start. Prove neither window can skip an edge.
    let mut smt = SmtBuilder::new("QF_LIA");
    smt.line(
        "(declare-const pc Int)
        (declare-const target Int)
        (declare-const endpoint Int)
        (declare-const extra Int)",
    );
    smt.assert(
        "(and (<= 1 extra) (<= extra 3)
        (<= (- 128) (- target pc)) (<= (- target pc) 127))",
    );
    smt.assert(
        "(or (and (< pc endpoint) (<= endpoint target) (> (- endpoint pc) 127))
                    (and (< endpoint pc) (<= target (- endpoint 2)) (> (- pc endpoint) 126))
                    (and (<= pc target) (distinct (<= extra (- 127 (- target pc)))
                                                 (<= (- (+ target extra) pc) 127)))
                    (and (< target pc) (distinct (<= extra (- 128 (- pc target)))
                                                 (<= (- 128) (- target (+ pc extra))))))",
    );
    certs.push(prove_unsat(
        "branch/crossing_window_and_slack",
        smt.as_str(),
        solver,
        10000,
    )?);
    let mut smt = SmtBuilder::new("QF_LIA");
    smt.line("(declare-const gap Int)");
    smt.assert(
        "(and (>= gap 0) (> (+ gap 4) 127) (> (+ gap 4 2) 128)
        (<= (+ gap 2) 127) (<= (+ gap 2 2) 128))",
    );
    certs.push(prove_non_vacuous(
        "branch/wide_first_misses_mutual_shortening",
        smt.as_str(),
        solver,
        10000,
    )?);
    Ok(certs)
}
