//! Verify the production exchange index against explicit pair enumeration.
//! Independent checks replay each resulting partition on directed edges.

use crate::smt::{ProofCert, SmtBuilder, SolverKind, prove_non_vacuous, prove_unsat};
#[path = "../../src/host_omf/packing/exchange.rs"]
mod exchange;

fn evaluate(
    sizes: &[usize],
    bins: &[usize],
    count: usize,
    limit: usize,
    graph: &[Vec<usize>],
    edges: &[(usize, usize)],
) -> Result<bool, String> {
    let usage = |layout: &[usize]| {
        let mut used = vec![0; count];
        for (&b, &size) in layout.iter().zip(sizes) {
            used[b] += size;
        }
        used
    };
    let legal = |layout: &[usize]| layout[0] == 0 && usage(layout).iter().all(|&n| n <= limit);
    let cost = |layout: &[usize]| {
        edges
            .iter()
            .filter(|&&(i, j)| layout[i] != layout[j])
            .count()
    };
    if !legal(bins) {
        return Err("bad exchange oracle input".into());
    }
    let start = cost(bins);
    let mut trial = bins.to_vec();
    let mut optimal = 0;
    for x in 1..bins.len() {
        for y in x + 1..bins.len() {
            trial.swap(x, y);
            if legal(&trial) {
                optimal = optimal.max(start.saturating_sub(cost(&trial)));
            }
            trial.swap(x, y);
        }
    }
    let proposals = exchange::proposals(sizes, graph, bins, &usage(bins), limit);
    if proposals.first().map_or(0, |s| s.gain as usize) != optimal {
        return Err(format!(
            "missed best swap: need {optimal} on {bins:?} {sizes:?} {edges:?}, got {proposals:?}"
        ));
    }
    for p in &proposals {
        trial.swap(p.left, p.right);
        if p.gain <= 0 || !legal(&trial) || cost(&trial) + p.gain as usize != start {
            return Err(format!(
                "incorrect profitability {p:?}, {sizes:?} {bins:?}, {edges:?}"
            ));
        }
        trial.swap(p.left, p.right);
    }
    let saved = exchange::improve_pairs(sizes, graph, &mut trial, count, limit);
    if !legal(&trial) || cost(&trial) + saved != start || saved < optimal {
        return Err(format!(
            "simultaneous exchange conflict {bins:?} -> {trial:?}, {edges:?}"
        ));
    }
    Ok(saved > 0)
}

fn enumerate() -> Result<(), String> {
    // 3^10 five-vertex multigraphs times four different capacity assignments.
    let mut improvements = 0;
    let mut graph = vec![Vec::new(); 5];
    let mut edges = Vec::new();
    for mut code in 0..3usize.pow(10) {
        for ns in &mut graph {
            ns.clear();
        }
        edges.clear();
        for a in 0..5 {
            for b in a + 1..5 {
                for _ in 0..code % 3 {
                    graph[a].push(b);
                    graph[b].push(a);
                    edges.push((a, b));
                }
                code /= 3;
            }
        }
        for (sizes, bins, count, limit) in [
            ([1, 1, 1, 1, 1], [0, 0, 0, 1, 1], 2, 3),
            ([2, 3, 4, 1, 2], [0, 0, 1, 1, 2], 3, 6),
            ([5, 1, 3, 1, 2], [0, 1, 1, 1, 0], 2, 7),
            ([4, 2, 1, 2, 1], [0, 1, 1, 0, 1], 2, 6),
        ] {
            improvements += usize::from(evaluate(&sizes, &bins, count, limit, &graph, &edges)?);
        }
    }
    if improvements == 0 {
        return Err("no exchange exercised".into());
    }
    eprintln!("PLACEMENT 236196 best-pair oracles, {improvements} strict improvements");
    Ok(())
}

pub fn verify_layout_exchanges(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    enumerate()?;
    let mut smt = SmtBuilder::new("QF_BV");
    for name in ["aa", "bb", "xx", "yy"] {
        smt.declare_bv(name, 32);
        smt.define_bv(&name[..1], 64, &format!("((_ zero_extend 32) {name})"));
    }
    smt.define_bv("limit", 64, "(_ bv65520 64)");
    smt.assert("(and (bvule x a) (bvule y b))");
    smt.define_bool(
        "replay",
        "(and (bvule (bvadd (bvsub a x) y) limit)
        (bvule (bvadd (bvsub b y) x) limit))",
    );
    smt.define_bv(
        "lo",
        64,
        "(ite (bvule (bvadd b x) limit) (_ bv0 64) (bvsub (bvadd b x) limit))",
    );
    smt.define_bv("hi", 64, "(bvsub (bvadd limit x) a)");
    smt.define_bool("window", "(and (bvule lo y) (bvule y hi))");
    smt.assert("(distinct window replay)");
    let witness = prove_non_vacuous(
        "packing/unsigned_upper_bound_wrap",
        smt.as_str(),
        solver,
        10000,
    )?;
    smt.assert("(bvule a (bvadd limit x))");
    let exact = prove_unsat(
        "packing/size_index_checked_sub",
        smt.as_str(),
        solver,
        30000,
    )?;

    // The edge count at each endpoint includes all mutual sites. Both
    // signed scores fit the widened representation for these inputs.
    let mut smt = SmtBuilder::new("QF_BV");
    for name in ["home1", "home2", "away1", "away2", "both"] {
        smt.declare_bv(name, 32);
        smt.define_bv(
            &format!("w{name}"),
            64,
            &format!("((_ zero_extend 32) {name})"),
        );
    }
    smt.assert("(and (bvule both away1) (bvule both away2))");
    smt.define_bv("gain1", 64, "(bvsub waway1 whome1)");
    smt.define_bv("gain2", 64, "(bvsub waway2 whome2)");
    smt.define_bv("old", 64, "(bvadd whome1 whome2)");
    smt.define_bv(
        "new",
        64,
        "(bvadd (bvsub waway1 wboth) (bvsub waway2 wboth))",
    );
    smt.define_bv(
        "gain",
        64,
        "(bvsub (bvadd gain1 gain2) (bvadd wboth wboth))",
    );
    let mistake = format!(
        "{}\n(assert (and (bvsgt (bvadd gain1 gain2) (_ bv0 64))
            (bvule new old) (bvugt both (_ bv0 32))))\n",
        smt.as_str()
    );
    let mutual = prove_non_vacuous("packing/mutual_false_profit", &mistake, solver, 10000)?;
    smt.assert("(distinct gain (bvsub new old))");
    let algebra = prove_unsat(
        "packing/exchange_wrapping_delta",
        smt.as_str(),
        solver,
        10000,
    )?;

    // Bound intermediate signed operations as well as the final comparison.
    // Each incident list occupies at most isize::MAX bytes in Vec<usize>.
    // 2^60-1 elements is an upper bound on either 32- or 64-bit hosts.
    let mut smt = SmtBuilder::new("QF_LIA");
    for name in ["home1", "home2", "away1", "away2", "both"] {
        smt.line(&format!("(declare-const {name} Int)"));
        smt.assert(&format!(
            "(and (<= 0 {name}) (<= {name} 1152921504606846975))"
        ));
    }
    smt.assert("(and (<= both away1) (<= both away2))");
    smt.line(
        "(define-fun gain1 () Int (- away1 home1))
        (define-fun gain2 () Int (- away2 home2))
        (define-fun shared () Int (+ both both))
        (define-fun adjusted () Int (- gain2 shared))
        (define-fun gain () Int (+ gain1 adjusted))
        (define-fun old () Int (+ home1 home2))
        (define-fun new () Int (+ (- away1 both) (- away2 both)))
        (define-fun ok ((n Int)) Bool
           (and (<= (- 9223372036854775808) n) (<= n 9223372036854775807)))",
    );
    smt.assert(
        "(or (not (and (ok gain1) (ok gain2) (ok shared) (ok adjusted)
                 (ok (- gain1)) (ok gain) (ok (- (- home2) shared))))
        (distinct gain (- new old))
        (distinct (> adjusted (- gain1)) (> new old))
        (and (> new old) (<= gain1 0) (<= gain2 0)))",
    );
    let profit = prove_unsat("packing/exchange_signed_gain", smt.as_str(), solver, 10000)?;
    Ok(vec![witness, exact, algebra, profit, mutual])
}

// Use the production planner but independent division-based rounding and
// permutation generation. The reference never groups interchangeable blocks.
#[path = "../../src/host_omf/packing/alignment.rs"]
mod alignment;
use alignment::Block;

fn reference_end(blocks: &[Block], order: &[usize], start: usize) -> usize {
    order.iter().fold(start, |p, &i| {
        let b = blocks[i];
        p.div_ceil(b.align) * b.align + b.size
    })
}

fn enumerate_ends(blocks: &[Block], at: usize, mut remaining: u32, visited: &mut usize) -> usize {
    if remaining == 0 {
        *visited += 1;
        return at;
    }
    let all = remaining;
    let mut best = usize::MAX;
    while remaining != 0 {
        let i = remaining.trailing_zeros() as usize;
        let b = blocks[i];
        let end = at.div_ceil(b.align) * b.align + b.size;
        best = best.min(enumerate_ends(blocks, end, all ^ (1 << i), visited));
        remaining &= remaining - 1;
    }
    best
}

fn check_alignment(blocks: &[Block], start: usize, visits: &mut usize) -> Result<usize, String> {
    let best = enumerate_ends(blocks, start, (1 << blocks.len()) - 1, visits);
    let ids: Vec<_> = (0..blocks.len()).collect();
    let baseline = reference_end(blocks, &ids, start);
    for unit in [1, 16] {
        let order = alignment::improve(start, blocks, unit);
        let saving = best.div_ceil(unit) < baseline.div_ceil(unit);
        if order.is_some() != saving {
            return Err(format!(
                "missed gain or unnecessary reorder {start} {unit} {blocks:?} {order:?}"
            ));
        }
        if let Some(mut order) = order {
            let end = reference_end(blocks, &order, start);
            order.sort_unstable();
            if order != ids || end.div_ceil(unit) != best.div_ceil(unit) {
                return Err(format!(
                    "bad order or cost at {start}, {unit}, {blocks:?}: {end} vs {best}"
                ));
            }
        }
    }
    Ok(best)
}

fn exhaustive_alignment() -> Result<(), String> {
    let mut visits = 0;
    for mask in 0..4096usize {
        let blocks: [Block; 6] = std::array::from_fn(|i| {
            let key = (mask >> (2 * i)) & 3;
            Block {
                align: 2 << key,
                size: [3, 6, 9, 14][key] + (i % 3) * 16,
            }
        });
        check_alignment(&blocks, (mask ^ (mask >> 6)) % 32, &mut visits)?;
    }
    let mut seed = 0xf017_53b2u32;
    for start in 0..128 {
        let blocks: [Block; 8] = std::array::from_fn(|_| {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            Block {
                align: 1 << (seed >> 29),
                size: (seed as usize % 109) + 1,
            }
        });
        check_alignment(&blocks, start, &mut visits)?;
    }
    if visits != 8_110_080 {
        return Err(format!("incomplete permutations: {visits}"));
    }
    eprintln!("ALIGNMENT {visits} permutations of 4224 inputs, byte and paragraph rounding");
    Ok(())
}

// Independently encode every permutation in a fixed case. The production
// endpoint must be reachable, and no strictly earlier endpoint may exist.
fn optimal_order(
    blocks: &[Block],
    start: usize,
    tag: &str,
    solver: SolverKind,
    certs: &mut Vec<ProofCert>,
) -> Result<(), String> {
    let ids: Vec<_> = (0..blocks.len()).collect();
    let order = alignment::improve(start, blocks, 1).unwrap_or(ids);
    let end = reference_end(blocks, &order, start);
    let mut s = SmtBuilder::new("QF_BV");
    let mut names = Vec::new();
    s.define_bv("p0", 32, &format!("(_ bv{start} 32)"));
    for i in 0..blocks.len() {
        let name = format!("i{i}");
        s.declare_bv(&name, 8);
        s.assert(&format!("(bvult {name} (_ bv{} 8))", blocks.len()));
        let select = |f: fn(Block) -> usize| {
            blocks
                .iter()
                .enumerate()
                .fold("#x00000000".into(), |rest, (j, &b)| {
                    format!("(ite (= {name} (_ bv{j} 8)) (_ bv{} 32) {rest})", f(b))
                })
        };
        s.define_bv(&format!("mask{i}"), 32, &select(|b| b.align - 1));
        s.define_bv(
            &format!("p{}", i + 1),
            32,
            &format!(
                "(bvadd (bvand (bvadd p{i} mask{i}) (bvnot mask{i})) {})",
                select(|b| b.size)
            ),
        );
        names.push(name);
    }
    s.assert(&format!("(distinct {})", names.join(" ")));
    let value = format!("p{} (_ bv{end} 32)", blocks.len());
    let equal = format!("{}\n(assert (= {value}))", s.as_str());
    certs.push(prove_non_vacuous(
        &format!("alignment/{tag}_attained"),
        &equal,
        solver,
        15_000,
    )?);
    s.assert(&format!("(bvult {value})"));
    certs.push(prove_unsat(
        &format!("alignment/{tag}_minimal"),
        s.as_str(),
        solver,
        15_000,
    )?);
    Ok(())
}

// The live selector is also compared to a linear scan of every nonempty
// 16-bit bucket mask. The solver universally quantifies the start address
// and one competing pending alignment, including starts rounded to 65536.
fn alignment_choice(solver: SolverKind, certs: &mut Vec<ProofCert>) -> Result<(), String> {
    for pending in 1..=usize::from(u16::MAX) {
        for at in [
            0, 1, 2, 3, 7, 8, 15, 16, 17, 31, 255, 256, 32767, 32768, 65519, pending,
        ] {
            let (end, std::cmp::Reverse(align)) = (0..16)
                .map(|k| 1usize << k)
                .filter(|a| pending & a != 0)
                .map(|a| (at.div_ceil(a) * a, std::cmp::Reverse(a)))
                .min()
                .unwrap();
            let got = alignment::next_alignment(at, pending);
            if got != (end, align) {
                return Err(format!(
                    "pending {pending:x} at {at}: {got:?} vs ({end}, {align})"
                ));
            }
        }
    }
    let mut s = SmtBuilder::new("QF_BV");
    for v in ["bits", "at", "other", "choice"] {
        s.declare_bv(v, 16);
        s.define_bv(&format!("w{v}"), 32, &format!("((_ zero_extend 16) {v})"));
    }
    s.assert("(distinct bits #x0000)");
    s.define_bv("low", 32, "(bvand wbits (bvneg wbits))");
    s.define_bv(
        "start",
        32,
        "(bvand (bvsub (bvadd wat low) #x00000001) (bvneg low))",
    );
    s.define_bv(
        "can",
        32,
        "(bvand wbits (bvxor start (bvsub start #x00000001)))",
    );
    let empty = format!("{}\n(assert (= can #x00000000))", s.as_str());
    certs.push(prove_unsat(
        "alignment/eligible_nonempty",
        &empty,
        solver,
        15_000,
    )?);
    for (name, mask) in [("wchoice", "can"), ("wother", "wbits")] {
        s.assert(&format!(
            "(and (distinct {name} #x00000000)
             (= {name} (bvand {name} (bvneg {name})))
             (= {name} (bvand {name} {mask})))"
        ));
    }
    s.assert("(bvult can (bvadd wchoice wchoice))");
    s.define_bv(
        "alt",
        32,
        "(bvand (bvsub (bvadd wat wother) #x00000001) (bvneg wother))",
    );
    s.assert(
        "(or (bvugt start alt) (and (= start alt) (bvult wchoice wother))
        (distinct (bvand wchoice wbits) wchoice)
        (distinct (bvand start (bvsub wchoice #x00000001)) #x00000000)
        (bvult start wat))",
    );
    certs.push(prove_unsat(
        "alignment/minimum_gap_max_align",
        s.as_str(),
        solver,
        15_000,
    )?);
    Ok(())
}

pub fn verify_alignment_placement(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    exhaustive_alignment()?;
    let mut certs = Vec::new();
    alignment_choice(solver, &mut certs)?;
    let mut s = SmtBuilder::new("QF_BV");
    for a in ["start", "align", "size", "bound"] {
        s.declare_bv(a, 16);
        s.define_bv(&format!("w{a}"), 32, &format!("((_ zero_extend 16) {a})"));
    }
    s.assert("(distinct align #x0000)");
    s.assert("(= (bvand align (bvsub align #x0001)) #x0000)");
    s.define_bv("mask", 32, "(bvsub walign #x00000001)");
    s.define_bv("pos", 32, "(bvand (bvadd wstart mask) (bvnot mask))");
    s.define_bv("end", 32, "(bvadd pos wsize)");
    s.assert(
        "(or (bvult pos wstart) (distinct (bvand pos mask) #x00000000)
           (bvuge (bvsub pos wstart) walign)
           (and (bvuge wbound wstart) (= (bvand wbound mask) #x00000000) (bvult wbound pos))
           (bvult end pos) (bvugt end #x0001ffff))",
    );
    certs.push(prove_unsat(
        "alignment/widened_roundup",
        s.as_str(),
        solver,
        15_000,
    )?);
    let mut s = SmtBuilder::new("QF_BV");
    s.declare_bv("endpoint", 32);
    s.assert("(and (bvuge endpoint #x00010000) (bvule endpoint #x0001ffff))");
    s.assert("(bvult ((_ extract 15 0) endpoint) #xfff0)");
    certs.push(prove_non_vacuous(
        "alignment/mutant_word_wrap",
        s.as_str(),
        solver,
        15_000,
    )?);
    type Sample<'a> = (usize, &'a [(usize, usize)], &'a str);
    let cases: &[Sample<'_>] = &[
        (17, &[(9, 16), (9, 16), (13, 2)], "tail"),
        (
            7,
            &[(4, 4), (21, 16), (37, 16), (3, 8), (14, 2)],
            "same_residue",
        ),
        (
            5,
            &[(1, 2), (3, 8), (5, 4), (7, 16), (6, 2), (2, 8)],
            "mixed",
        ),
        (1, &[(16384, 2), (32752, 32768)], "limit"),
    ];
    for &(start, pairs, name) in cases {
        let blocks: Vec<_> = pairs
            .iter()
            .map(|&(size, align)| Block { size, align })
            .collect();
        optimal_order(&blocks, start, name, solver, &mut certs)?;
    }
    Ok(certs)
}
