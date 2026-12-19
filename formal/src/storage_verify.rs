//! Interference, dead definitions, and backwards per-bit transfers.
use crate::smt::{ProofCert, SmtBuilder, SolverKind, prove_non_vacuous, prove_unsat};

#[path = "../../backend/src/storage.rs"]
mod storage;

// Compare the production allocator to set arithmetic, not to a second
// implementation of the sweep. Check *all* subsets, including holes.
fn check_slot_programs() -> Result<(), String> {
    let order = [2, 0, 3, 1];
    let mut continuous = 0usize;
    let mut improvements = 0;
    for shape in 0u32..1 << 16 {
        let mask: [u32; 4] = std::array::from_fn(|i| (shape >> (4 * i)) & 15);
        let mut live = storage::Lifetimes::new(4);
        let mut peak = 0;
        for t in 0..4 {
            let point = (0..4).filter(|&i| mask[i] & (1 << t) != 0);
            peak = peak.max(point.clone().count());
            live.record(point);
        }
        let mut first = [0; 4];
        let mut roots = [0, 1, 2, 3];
        live.share_slots(&order, &mut roots);
        let mut count = 0;
        for (index, &i) in order.iter().enumerate() {
            if mask[i] == 0 {
                if roots[i] != i {
                    return Err(format!("unassigned empty range at {shape:#x}"));
                }
                continue;
            }
            *first.iter_mut().find(|m| **m & mask[i] == 0).unwrap() |= mask[i];
            count += usize::from(roots[i] == i);
            if !order[..=index].contains(&roots[i])
                || roots[roots[i]] != roots[i]
                || mask[roots[i]] == 0
                || order[..index]
                    .iter()
                    .any(|&j| roots[j] == roots[i] && mask[i] & mask[j] != 0)
            {
                return Err(format!("invalid aliases at {shape:#x}: {roots:?}"));
            }
        }
        let bound = first.iter().filter(|&&v| v != 0).count();
        let interval = mask.iter().all(|v| (v & !(v << 1)).count_ones() <= 1);
        if count > bound || count < peak || (interval && count != peak) {
            return Err(format!(
                "slot count {count} outside budget {peak}..{bound} at {shape:#x}"
            ));
        }
        continuous += usize::from(interval);
        improvements += usize::from(count < bound);
    }
    if continuous != 11usize.pow(4) || improvements == 0 {
        return Err("interval allocation was not exercised".into());
    }
    eprintln!("SLOTS 65536 lifetimes, {continuous} at the interval bound, {improvements} improved");
    Ok(())
}

/// Enumerate subsets independently of prefix sorting, including zero
/// weights, ties, and the limits where exactly one word fits.
pub fn verify_bp_window(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut changed = 0;
    for mut code in 0..6usize.pow(5) {
        let mut weight = [0u32; 5];
        let input: [_; 5] = std::array::from_fn(|id| {
            let kind = code % 6;
            code /= 6;
            weight[id] = [0, 1, 3][kind / 2];
            (id, if kind & 1 == 0 { 2u64 } else { 4u64 }, 2u16)
        });
        let mut max = [0; 11];
        for subset in 0..32 {
            let mut value = 0;
            let mut words = 0;
            for &(id, bytes, _) in &input {
                if subset & (1 << id) != 0 {
                    value += weight[id];
                    words += bytes as usize / 2;
                }
            }
            for score in &mut max[words..] {
                *score = (*score).max(value);
            }
        }
        for (k, &optimum) in max.iter().enumerate() {
            let mut slots = input;
            storage::improve_frame(128 - 2 * k, &mut slots, &[0, 1, 2, 3, 4], &weight);
            let mut total = 0;
            let mut size = 0;
            for &(id, bytes, _) in &slots {
                size += bytes as usize / 2;
                if size <= k {
                    total += weight[id];
                }
            }
            changed += usize::from(slots != input);
            slots.sort_unstable();
            if slots != input || total != optimum {
                return Err(format!(
                    "BP subset mismatch {k} words {input:?} {weight:?}: {total} vs {optimum}"
                ));
            }
        }
    }
    if changed == 0 {
        return Err("BP subset test did not exercise reordering".into());
    }
    eprintln!("BP 85536 exact subset comparisons, {changed} improved");

    // At the inclusive boundary sign-extension from an x86 disp8 gives
    // exactly the corresponding 16-bit displacement for every covered byte.
    let mut smt = SmtBuilder::new("QF_BV");
    for k in ["frame", "len", "byte"] {
        smt.declare_bv(k, 16);
    }
    smt.assert("(bvule frame (_ bv128 16))");
    smt.assert("(bvule len (_ bv128 16))");
    smt.assert("(bvult byte len)");
    smt.define_bv("end", 16, "(bvadd frame len)");
    smt.define_bv("disp", 16, "(bvsub byte end)");
    smt.assert("(distinct disp ((_ sign_extend 8) ((_ extract 7 0) disp)))");
    smt.assert("(bvule end (_ bv129 16))");
    let beyond = prove_non_vacuous("storage/bp_129_witness", smt.as_str(), solver, 10000)?;
    smt.assert("(bvule end (_ bv128 16))");
    let exact = prove_unsat(
        "storage/bp_window_sign_extension",
        smt.as_str(),
        solver,
        10000,
    )?;
    Ok(vec![beyond, exact])
}

// Brute-force all 3^4 assignments (spill, DI, SI) independently of the
// event order. Also compare fragmented lifetimes with a direct-mask first
// fit, which is a lower bound on the two objectives we must preserve.
fn check_registers(masks: [u8; 4], allow: u8, mode: usize) -> Result<bool, String> {
    use storage::Promotion;
    let mut live = storage::Lifetimes::new(4);
    for t in 0..4 {
        live.record((0..4).filter(|&i| masks[i] & (1 << t) != 0));
    }
    let choices: [Promotion; 4] = std::array::from_fn(|i| {
        let di = [8, 10, 7, 5][i];
        let si = if allow & (1 << i) == 0 {
            0
        } else if mode == 1 {
            di
        } else {
            [5, 6, 7, 4][i]
        };
        let uses = match mode {
            0 => 0,
            1 => di as u32,
            _ => [9, 2, 12, 4][i],
        };
        Promotion {
            local: i,
            di,
            si,
            uses,
        }
    });
    let score = |allocation: [Option<u8>; 4]| -> Option<(u64, u32)> {
        let mut used = [0, 0];
        let mut sum = (0, 0);
        for (i, r) in allocation.into_iter().enumerate() {
            if let Some(r) = r {
                let busy = used.get_mut((r.checked_sub(6)?) as usize)?;
                let gain = if r == 7 { choices[i].di } else { choices[i].si };
                if gain == 0 || masks[i] == 0 || *busy & masks[i] != 0 {
                    return None;
                }
                *busy |= masks[i];
                sum.0 += gain;
                sum.1 += choices[i].uses;
            }
        }
        Some(sum)
    };
    let mut regs = [None; 4];
    live.promote(&mut choices.clone(), &mut regs, mode != 0);
    let actual = score(regs).ok_or_else(|| format!("register conflict {masks:?}: {regs:?}"))?;
    let mut greedy = [None; 4];
    for i in if mode == 2 {
        [2, 0, 3, 1]
    } else {
        [1, 0, 2, 3]
    } {
        for r in [7, 6] {
            greedy[i] = Some(r);
            if score(greedy).is_some() {
                break;
            }
            greedy[i] = None;
        }
    }
    let base = score(greedy).unwrap();
    if actual.0 < base.0 || actual.1 < base.1 {
        return Err(format!(
            "register objective regressed: {actual:?} vs {base:?}"
        ));
    }
    if mode != 2 {
        // Here one objective is constant or proportional to the other,
        // so the Pareto gate must always admit a strictly better optimum.
        for mut variant in 0..81 {
            let alt = std::array::from_fn(|_| {
                let choice = [None, Some(6), Some(7)][variant % 3];
                variant /= 3;
                choice
            });
            if score(alt).is_some_and(|s| s.0 > actual.0 || s.1 > actual.1) {
                return Err(format!(
                    "missed register optimum {masks:?} {allow:x}: {regs:?} vs {alt:?}"
                ));
            }
        }
    }
    Ok(actual != base)
}

pub fn verify_register_schedules(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let intervals: Vec<u8> = (1u8..16)
        .filter(|m| (m & !(m << 1)).count_ones() == 1)
        .collect();
    let mut improved = 0;
    for code in 0..10usize.pow(4) {
        let masks = std::array::from_fn(|i| intervals[code / 10usize.pow(i as u32) % 10]);
        for flags in 0..16 {
            for mode in 0..2 {
                improved += usize::from(check_registers(masks, flags, mode)?);
            }
        }
    }
    for code in 0..65536 {
        let masks = std::array::from_fn(|i| ((code >> (i * 4)) & 15) as u8);
        check_registers(masks, ((code ^ (code >> 9)) & 15) as u8, 2)?;
    }
    if improved == 0 {
        return Err("register solver did not improve any input".into());
    }
    eprintln!("REGISTERS 320000 exact optima, {improved} improved, 65536 general masks");

    // If either register is free, skipping straight to the later release
    // might miss a valuable candidate. With both busy, the *first* release
    // is the exact canonical position after any forced skip.
    let mut smt = SmtBuilder::new("QF_BV");
    for k in ["i", "d", "s"] {
        smt.declare_bv(k, 64);
    }
    smt.define_bv("first", 64, "(ite (bvult d s) d s)");
    smt.define_bv("next", 64, "(bvadd i (_ bv1 64))");
    smt.define_bv("now", 64, "(ite (bvule i first) first i)");
    smt.define_bv("later", 64, "(ite (bvule next first) first next)");
    smt.assert("(bvult i d)");
    smt.assert("(distinct now later)");
    let witness = prove_non_vacuous("storage/one_free_witness", smt.as_str(), solver, 10000)?;
    smt.assert("(bvult i s)");
    let exact = prove_unsat(
        "storage/forced_skip_when_both_busy",
        smt.as_str(),
        solver,
        10000,
    )?;
    Ok(vec![witness, exact])
}

pub fn verify_storage(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    // Compare compressed ranges in the production allocator against the
    // bit-matrix definition for every pair of eight-point lifetimes.
    for old in 0u64..256 {
        for new in 0u64..256 {
            let mut live = storage::Lifetimes::new(2);
            for point in 0..8 {
                let mask = ((old >> point) & 1) | (((new >> point) & 1) << 1);
                live.record(storage::members(&[mask]));
            }
            live.assign(0, 1);
            let reused = live.assign(1, 1).is_some();
            let mut roots = [0, 1];
            live.share_slots(&[0, 1], &mut roots);
            if reused != (new != 0 && old & new == 0)
                || (roots[0] == roots[1]) != (old != 0 && reused)
            {
                return Err(format!("overlap mismatch for {old:#x}, {new:#x}"));
            }
        }
    }
    let mut certs = Vec::new();

    // A candidate can only take one of the bits remaining after the union of
    // all the other occupants at its points. Check across the full word.
    let mut smt = SmtBuilder::new("QF_BV");
    for x in ["allowed", "old", "busy"] {
        smt.declare_bv(x, 64);
    }
    smt.define_bv("free", 64, "(bvand allowed (bvnot (bvor old busy)))");
    smt.define_bv("pick", 64, "(bvand free (bvneg free))");
    smt.assert("(distinct free (_ bv0 64))");
    smt.assert(
        "(or (= pick (_ bv0 64))
        (distinct (bvand pick (bvsub pick (_ bv1 64))) (_ bv0 64))
        (distinct (bvand pick allowed) pick)
        (distinct (bvand pick old) (_ bv0 64)))",
    );
    certs.push(prove_unsat(
        "storage/lowest_available_color",
        smt.as_str(),
        solver,
        10000,
    )?);

    // Derive the summary of two arbitrary backwards use/kill transfers from
    // their endpoints. This is the per-word composition step used by opt.rs.
    let mut smt = SmtBuilder::new("QF_BV");
    for x in ["out", "more", "use1", "use2", "def1", "def2"] {
        smt.declare_bv(x, 64);
    }
    smt.line(
        "(define-fun step ((v (_ BitVec 64))) (_ BitVec 64)
        (bvor use1 (bvand (bvnot def1) (bvor use2 (bvand (bvnot def2) v)))))",
    );
    smt.define_bv("gen", 64, "(step (_ bv0 64))");
    smt.define_bv("pass", 64, "(step (bvnot (_ bv0 64)))");
    smt.assert(
        "(or (distinct (step out) (bvor gen (bvand out pass)))
        (distinct (step (bvor out more)) (bvor (step out) (bvand more pass))))",
    );
    certs.push(prove_unsat(
        "storage/block_transfer_and_monotonicity",
        smt.as_str(),
        solver,
        10000,
    )?);

    // The result of a dead assignment is absent from live-out. If we only
    // recorded live-in and live-out it could overwrite a live register.
    let mut smt = SmtBuilder::new("QF_ABV");
    smt.declare_bv("dst", 6);
    smt.declare_bv("live", 6);
    smt.declare_bv("v", 32);
    smt.line("(declare-const slots (Array (_ BitVec 6) (_ BitVec 32)))");
    smt.assert("(distinct (select (store slots dst v) live) (select slots live))");
    certs.push(prove_non_vacuous(
        "storage/omitting_dead_write_witness",
        smt.as_str(),
        solver,
        10000,
    )?);
    smt.assert("(distinct dst live)");
    certs.push(prove_unsat(
        "storage/dead_write_preserves_live_owner",
        smt.as_str(),
        solver,
        10000,
    )?);

    // Calls overwrite their whole destination, but a projected destination
    // consumes its base/index after the call, even at their final use.
    let mut smt = SmtBuilder::new("QF_BV");
    for x in ["out", "whole", "address"] {
        smt.declare_bv(x, 64);
    }
    smt.define_bv("save", 64, "(bvor (bvand out (bvnot whole)) address)");
    smt.assert("(= (bvand whole address) (_ bv0 64))");
    smt.assert(
        "(or (distinct (bvand save address) address)
        (distinct (bvand save whole) (_ bv0 64))
        (distinct (bvand out (bvor save whole)) out))",
    );
    certs.push(prove_unsat(
        "storage/call_result_address",
        smt.as_str(),
        solver,
        10000,
    )?);
    check_slot_programs()?;
    // Use unsigned half-open endpoints (host indices). The inclusive-end
    // mutation below would admit a simultaneous use at exactly the boundary.
    let mut smt = SmtBuilder::new("QF_BV");
    for name in ["old_end", "start", "t"] {
        smt.declare_bv(name, 64);
    }
    smt.assert("(bvule old_end start)");
    smt.assert("(bvule start t)");
    smt.assert("(bvule t old_end)");
    certs.push(prove_non_vacuous(
        "storage/closed_endpoint_witness",
        smt.as_str(),
        solver,
        10000,
    )?);
    smt.assert("(bvult t old_end)");
    certs.push(prove_unsat(
        "storage/envelope_separation",
        smt.as_str(),
        solver,
        10000,
    )?);
    Ok(certs)
}
