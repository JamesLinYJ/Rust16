//! The Lean proofs quantify over graph size. Link the actual algorithm
//! to the certificate via exhaustive small graphs, check the symbolic
//! local conditions separately, and demand a counterexample without rank.
use crate::live_flow::{self, Demand};
use crate::smt::{ProofCert, SmtBuilder, SolverKind, prove_non_vacuous, prove_unsat};

fn forwarding_formula(strict: bool) -> String {
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("entry", 2);
    // Four nodes: the complete BV2 domain. A terminal has an absorbing
    // successor for execution but keeps its separate observable tag.
    for f in ["rep", "succ", "rank", "exit"] {
        let bits = if f == "exit" { 1 } else { 2 };
        for i in 0..4 {
            smt.declare_bv(&format!("{f}{i}"), bits);
        }
        smt.line(&format!(
            "(define-fun {f} ((i (_ BitVec 2))) (_ BitVec {bits})
             (ite (= i #b00) {f}0 (ite (= i #b01) {f}1 (ite (= i #b10) {f}2 {f}3))))"
        ));
    }
    for i in 0..4 {
        let here = format!("(_ bv{i} 2)");
        smt.assert(&format!("(= (rep rep{i}) rep{i})"));
        smt.assert(&format!("(= (= rank{i} #b00) (= rep{i} {here}))"));
        smt.assert(&format!(
            "(ite (= exit{i} #b1) (and (= rep{i} {here}) (= succ{i} {here}))
              (= rep{i} (rep succ{i})))"
        ));
        if strict {
            smt.assert(&format!(
                "(=> (distinct rep{i} {here}) (bvult (rank succ{i}) rank{i}))"
            ));
        }
    }
    smt.line("(define-fun target () (_ BitVec 2) (rep entry))");
    let mut cur = "entry".to_string();
    let mut reached = Vec::new();
    for j in 1..=4 {
        reached.push(format!("(= target {cur})"));
        smt.define_bv(&format!("pc{j}"), 2, &format!("(succ {cur})"));
        cur = format!("pc{j}");
    }
    smt.assert(&format!(
        "(not (and (or {}) (= (exit target) (exit pc4))
          (=> (= (exit pc4) #b1) (= target pc4))
          (=> (= (exit pc4) #b0) (= (rep (succ target)) target))))",
        reached.join(" ")
    ));
    smt.finish()
}

pub fn verify_forwarders(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    const N: usize = 6;
    let count = (N + 1).pow(N as u32);
    for shape in 0..count {
        let mut n = shape;
        let next: [Option<usize>; N] = std::array::from_fn(|_| {
            let d = n % (N + 1);
            n /= N + 1;
            (d < N).then_some(d)
        });
        let (rep, rank) = live_flow::forwarding_proof(&next).ok_or("missing witness")?;
        if !live_flow::valid_targets(&next, &rep, &rank)
            || rep != live_flow::canonical_targets(&next)
        {
            return Err(format!("unverified forwarder graph {shape}"));
        }
        // Independent execution. After N hops a sink or cycle has been
        // reached. The next N hops visit every block of that cycle.
        for start in 0..N {
            let mut p = start;
            for _ in 0..N {
                p = next[p].unwrap_or(p);
            }
            let mut header = p;
            for _ in 0..N {
                p = next[p].unwrap_or(p);
                header = header.min(p);
            }
            if rep[start] != header || rank[start] >= N {
                return Err(format!("wrong representative for {shape}/{start}"));
            }
            let mut walk = start;
            for _ in 0..rank[start] {
                walk = next[walk].ok_or("witness goes beyond sink")?;
            }
            if walk != header || next[header].is_some_and(|j| rep[j] != header) {
                return Err(format!("broken redirect for {shape}/{start}"));
            }
        }
    }
    eprintln!("  [CHECKED] {count} six-node forwarder graphs, every starting node");
    Ok(vec![
        prove_unsat(
            "forwarder_paths_with_rank",
            &forwarding_formula(true),
            solver,
            30_000,
        )?,
        prove_non_vacuous(
            "forwarder_misdirection_without_rank",
            &forwarding_formula(false),
            solver,
            30_000,
        )?,
    ])
}

/// Independently compute the closure by repeated dense scans. Also
/// compare exact read counts and weights with wide, late saturation.
pub fn verify_demand(solver: SolverKind) -> Result<ProofCert, String> {
    const N: usize = 4;
    let weights = [0, 1, 8, u32::MAX];
    for bits in 0usize..(1 << (N * N)) {
        let inputs: [usize; N] = std::array::from_fn(|i| (bits >> (i * N)) & 15);
        for roots in 0usize..16 {
            let mut live = roots;
            for _ in 0..N {
                for (i, &mask) in inputs.iter().enumerate() {
                    if live & (1 << i) != 0 {
                        live |= mask;
                    }
                }
            }
            let mut demand = Demand::new(N);
            let mut counts = [0u64; N];
            let mut costs = [0u64; N];
            for j in 0..N {
                if roots & (1 << j) != 0 {
                    demand.read(j, weights[j]);
                    counts[j] += 1;
                    costs[j] += u64::from(weights[j]);
                }
                for (i, &mask) in inputs.iter().enumerate() {
                    if mask & (1 << j) == 0 {
                        continue;
                    }
                    // Duplicate edges exercise the compact representation.
                    let weight = weights[(i + j) % 4];
                    demand.depend(i, j, weight);
                    demand.depend(i, j, 8);
                    if live & (1 << i) != 0 {
                        counts[j] += 2;
                        costs[j] += u64::from(weight) + 8;
                    }
                }
            }
            let (uses, weighted, order) = demand.resolve();
            let mut seen = 0;
            let mut justified = roots;
            for j in order {
                if j >= N || seen & (1 << j) != 0 || justified & (1 << j) == 0 {
                    return Err(format!("unjustified discovery in {bits}/{roots}"));
                }
                seen |= 1 << j;
                justified |= inputs[j];
            }
            if seen != live
                || seen != justified
                || (0..N).any(|i| {
                    (uses[i] != 0) != (seen & (1 << i) != 0)
                        || u64::from(uses[i]) != counts[i]
                        || u64::from(weighted[i]) != costs[i].min(u64::from(u32::MAX))
                })
            {
                return Err(format!("wrong demand closure or weights in {bits}/{roots}"));
            }
        }
    }
    eprintln!("  [CHECKED] 1048576 four-node dependency graphs and root sets");
    prove_unsat(
        "demand_saturating_coalescing",
        r#"
(set-logic QF_BV)
(declare-const a (_ BitVec 32))
(declare-const b (_ BitVec 32))
(declare-const c (_ BitVec 32))
(define-fun sadd ((x (_ BitVec 32)) (y (_ BitVec 32))) (_ BitVec 32)
  (ite (bvult (bvadd x y) x) #xffffffff (bvadd x y)))
(assert (not (and
  (= (sadd a (sadd b c)) (sadd (sadd a b) c))
  (= (sadd a (sadd b c)) (sadd (sadd a c) b))
  (= (= (sadd a b) #x00000000) (and (= a #x00000000) (= b #x00000000))))))
"#,
        solver,
        30_000,
    )
}

/// Cross-check the production swap-removal index and the dirty/requeue bit
/// against a dense definition, including stale indices left by restore().
fn check_sparse_snapshots() -> Result<(), String> {
    use crate::live_flow::{Facts, Snapshot, Val};
    const N: usize = 4;
    type Dense = [Val; N];
    fn read(f: &Facts) -> Dense {
        std::array::from_fn(|i| f.get(i))
    }
    fn combine(left: Dense, right: Dense) -> Dense {
        std::array::from_fn(|i| {
            if left[i] == right[i] {
                left[i]
            } else {
                Val::Unknown
            }
        })
    }
    fn ensure(f: &mut Facts, s: &Snapshot, expected: Dense) -> Result<(), String> {
        f.restore(s);
        if read(f) != expected || s.len() != expected.iter().filter(|&&v| v != Val::Unknown).count()
        {
            return Err(format!("broken sparse state {s:?}, expected {expected:?}"));
        }
        Ok(())
    }
    // Same low 127 bits. A truncated comparison would retain invalid facts.
    let domain = [Val::Unknown, Val::Const(3), Val::Const(3 | 1 << 127)];
    let mut states = Vec::new();
    let mut scratch = Facts::new(N);
    for code in 0..3usize.pow(N as u32) {
        let dense: Dense = std::array::from_fn(|i| domain[code / 3usize.pow(i as u32) % 3]);
        for i in (0..N).rev() {
            scratch.set(i, Val::Const(u128::MAX));
        }
        for step in 0..N {
            let i = (step + code) % N;
            scratch.set(i, dense[i]);
        }
        let mut first = None;
        if !scratch.join(&mut first) {
            return Err("first visit, even empty, must schedule its block".into());
        }
        let original = first.unwrap();
        ensure(&mut scratch, &original, dense)?;
        for i in 0..N {
            for v in domain {
                let mut next = dense;
                next[i] = v;
                scratch.set(i, v);
                if read(&scratch) != next {
                    return Err("swap removal or reinsertion lost a local".into());
                }
                scratch.restore(&original);
            }
        }
        states.push((dense, original));
    }
    let mut incoming = Facts::new(N);
    let mut triples = 0usize;
    for (a, sa) in &states {
        for (b, sb) in &states {
            incoming.restore(sb);
            let mut pair = Some(sa.clone());
            let ab = combine(*a, *b);
            if incoming.join(&mut pair) != (ab != *a) {
                return Err("second predecessor requeue differs".into());
            }
            ensure(&mut scratch, pair.as_ref().unwrap(), ab)?;
            for (c, sc) in &states {
                incoming.restore(sc);
                let mut result = pair.clone();
                let abc = combine(ab, *c);
                if incoming.join(&mut result) != (abc != ab) || incoming.join(&mut result) {
                    return Err("late change not propagated exactly once".into());
                }
                ensure(&mut scratch, result.as_ref().unwrap(), abc)?;
                // Revisiting a stronger predecessor cannot recover a lost fact.
                incoming.restore(sa);
                if incoming.join(&mut result) {
                    return Err("stale constant reappeared".into());
                }
                ensure(&mut scratch, result.as_ref().unwrap(), abc)?;
                triples += 1;
            }
        }
    }
    if triples != 531441 {
        return Err("incomplete sparse transfer enumeration".into());
    }
    eprintln!("  [CHECKED] {triples} three-predecessor joins of four locals plus revisit");
    Ok(())
}

/// A retained operand may replace the concrete value on any incoming
/// edge, for any deterministic operation. A stale or truncated comparison
/// must be observable by a distinguishing operation.
pub fn verify_sparse_joins(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    check_sparse_snapshots()?;
    let common = r#"
(set-logic QF_UFBV)
(declare-fun op ((_ BitVec 128) (_ BitVec 128)) (_ BitVec 128))
(declare-const x (_ BitVec 128))
(declare-const a (_ BitVec 128))
(declare-const b (_ BitVec 128))
(declare-const c (_ BitVec 128))
(declare-const ka Bool)
(declare-const kb Bool)
(declare-const kc Bool)
(declare-const value (_ BitVec 128))
(declare-const edge (_ BitVec 2))
(assert (bvule edge #b10))
(assert (ite (= edge #b00) (=> ka (= value a))
        (ite (= edge #b01) (=> kb (= value b)) (=> kc (= value c)))))
(define-fun ab () Bool (and ka kb (= a b)))
(define-fun survives () Bool (and ab kc (= a c)))
(define-fun different () Bool (not (= (op x a) (op x value))))
"#;
    let valid = format!(
        "{common}
        (assert (or (and survives different)
                    (xor survives (and kb kc (= b c) ka (= b a)))))"
    );
    let stale = format!(
        "{common}
        (assert (and ab kc (= edge #b10) (distinct a c) different))"
    );
    let truncated = format!(
        "{common}
        (assert (and ab kc (= edge #b10) (= ((_ extract 63 0) a) ((_ extract 63 0) c)) different))"
    );
    Ok(vec![
        prove_unsat("sparse_substitution_and_order", &valid, solver, 30_000)?,
        prove_non_vacuous("sparse_lost_requeue", &stale, solver, 30_000)?,
        prove_non_vacuous("sparse_truncated_compare", &truncated, solver, 30_000)?,
    ])
}

// Use a synchronous, dense iteration with no work list, ordering hints,
// interval discovery or state sharing as the independent reference.
mod regions {
    use super::live_flow::{self, Val};

    const N: usize = 4;
    type Row = [Option<u128>; 2];
    type Inputs = [Option<Row>; N];

    fn outputs(block: usize, [a, b]: Row) -> Row {
        match block {
            0 => [Some(0), Some(1 << 127)],
            1 => [a.map(|v| v ^ 1), a],
            2 => [b.map(|v| v.rotate_left(1)), Some(1)],
            _ => [a.zip(b).map(|(x, y)| x ^ y), None],
        }
    }

    fn enabled(branch: bool, from: usize, to: usize, [a, _]: Row) -> bool {
        !branch || from == 0 || a.is_none_or(|v| v & 1 == (to as u128 & 1))
    }

    fn reference(g: &[usize; N], branch: bool) -> Inputs {
        let mut states: Inputs = [None; N];
        states[0] = Some([None; 2]);
        for _ in 0..=3 * N {
            let mut next = states;
            for (from, entry) in states.iter().enumerate() {
                let Some(s) = *entry else { continue };
                let out = outputs(from, s);
                for (to, slot) in next.iter_mut().enumerate() {
                    if g[from] & (1 << to) == 0 || !enabled(branch, from, to, out) {
                        continue;
                    }
                    *slot = Some(match *slot {
                        None => out,
                        Some(old) => {
                            std::array::from_fn(|i| if old[i] == out[i] { old[i] } else { None })
                        }
                    });
                }
            }
            if next == states {
                return states;
            }
            states = next;
        }
        panic!("dense lattice exceeded its height");
    }

    fn check_order(g: &[usize; N], order: &[usize; N], expected: &[Inputs; 2]) {
        let edges = |b: usize| (0..N).filter(move |to| g[b] & (1 << to) != 0);
        let plan = live_flow::loop_regions(N, order, edges);
        let coupled = |k| (k..N).any(|i| (0..k).any(|j| g[order[i]] & (1 << order[j]) != 0));
        for (j, &b) in order.iter().enumerate() {
            let covered = (j..N).any(|i| (0..=j).any(|t| g[order[i]] & (1 << order[t]) != 0));
            let end = if covered {
                (j + 1..=N).find(|&k| !coupled(k)).unwrap()
            } else {
                0
            };
            assert_eq!(plan.end[b], end, "incorrect closure: {g:?} {order:?} {b}");
            let incoming = |i: &usize| g[*i] & (1 << b) != 0;
            let direct = (0..N).filter(incoming).count() == 1
                && order[..j].iter().any(|&from| g[from] == 1 << b);
            assert_eq!(
                plan.direct[b], direct,
                "incorrect direct edge: {g:?} {order:?} {b}"
            );
        }
        for (mode, want) in expected.iter().enumerate() {
            let mut last: Inputs = [None; N];
            let mut visits = [0; N];
            let live = live_flow::propagate(N, 2, order, edges, |b, f, next| {
                let row: Row = std::array::from_fn(|i| match f.get(i) {
                    Val::Unknown => None,
                    Val::Const(v) => Some(v),
                });
                visits[b] += 1;
                assert!(visits[b] <= 3 && (visits[b] == 1 || plan.end[b] != 0));
                if let Some(prev) = last[b] {
                    assert!(
                        row.iter()
                            .enumerate()
                            .all(|(i, x)| x.is_none() || *x == prev[i])
                    );
                }
                last[b] = Some(row);
                let out = outputs(b, row);
                for (i, val) in out.iter().enumerate() {
                    f.set(i, val.map_or(Val::Unknown, Val::Const));
                }
                next.extend(edges(b).filter(|&to| enabled(mode != 0, b, to, out)));
            });
            assert_eq!(last, *want, "stale input: {g:?} {order:?} {mode}");
            assert_eq!(live.as_slice(), want.map(|s| s.is_some()));
            let witness = last.map(|entry| {
                entry.map(|row| {
                    row.into_iter()
                        .enumerate()
                        .filter_map(|(i, v)| v.map(|x| (i, x)))
                        .collect()
                })
            });
            let replay = |b: usize, f: &mut live_flow::Facts, next: &mut Vec<usize>| {
                let row = want[b].unwrap();
                if !row
                    .into_iter()
                    .enumerate()
                    .all(|(i, v)| f.get(i) == v.map_or(Val::Unknown, Val::Const))
                {
                    return false;
                }
                let out = outputs(b, row);
                for (i, v) in out.into_iter().enumerate() {
                    f.set(i, v.map_or(Val::Unknown, Val::Const));
                }
                next.extend(edges(b).filter(|&to| enabled(mode != 0, b, to, out)));
                true
            };
            live_flow::check_certificate(2, &witness, &live, replay)
                .expect("valid reachable-state certificate");
        }
    }

    pub(super) fn exhaustive() {
        for bits in 0usize..=u16::MAX as usize {
            let g: [usize; N] = std::array::from_fn(|i| bits >> (N * i) & 15);
            let want = [reference(&g, false), reference(&g, true)];
            for order in [
                [0, 1, 2, 3],
                [0, 1, 3, 2],
                [0, 2, 1, 3],
                [0, 2, 3, 1],
                [0, 3, 1, 2],
                [0, 3, 2, 1],
            ] {
                check_order(&g, &order, &want);
            }
        }
        eprintln!("  [CHECKED] 65536 graphs × 6 orders × 2 transfer modes, all entry values");
    }
}

pub fn verify_region_solver(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    regions::exhaustive();
    // Ranks in the compiler are unsigned. Inclusive instead of exclusive
    // ends would release a block on its last live incoming edge.
    let common = r#"
(set-logic QF_BV)
(declare-const source (_ BitVec 64))
(declare-const target (_ BitVec 64))
(declare-const limit (_ BitVec 64))
(declare-const cut (_ BitVec 64))
(assert (bvult source #xffffffffffffffff))
(assert (bvult target cut))
(assert (bvuge source cut))
(assert (bvule limit cut))
"#;
    Ok(vec![
        prove_unsat(
            "no_back_edge_after_release",
            &format!("{common}(assert (bvule (bvadd source (_ bv1 64)) limit))"),
            solver,
            30_000,
        )?,
        prove_non_vacuous(
            "off_by_one_at_release",
            &format!("{common}(assert (= source limit))"),
            solver,
            30_000,
        )?,
    ])
}
