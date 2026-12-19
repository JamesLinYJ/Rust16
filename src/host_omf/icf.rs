//! Relocation-aware identical code folding for extended OMF atoms.
//!
//! First group by exact bytes, relocation shape and any non-foldable targets.
//! Refine those groups until each relocation slot points to a single group.
//! This handles recursive calls and deep call chains without recursion, repeated
//! body hashing, or an iteration limit. Input order decides all winners.

use super::{IcfMode, IcfStats, ParsedObject, Reloc, RelocKind, SectionKind};
use std::collections::{BTreeSet, HashMap, HashSet};

/// Remove a weak atom only if *every* symbol it provides is already supplied.
/// Mixed and multi-public objects may still supply a live symbol.
fn drop_shadowed(atoms: &mut Vec<ParsedObject>) -> usize {
    if atoms.iter().all(|a| a.weak_publics.is_empty()) {
        return 0;
    }
    let mut supplied = HashSet::with_capacity(atoms.len());
    for atom in atoms.iter() {
        for seg in &atom.segments {
            for (name, _) in &seg.publics {
                if !atom.weak_publics.contains(name) {
                    supplied.insert(name.as_str());
                }
            }
        }
    }
    let mut keep = Vec::with_capacity(atoms.len());
    for atom in atoms.iter() {
        let mut needed =
            !atom.is_extended || atom.segments.len() != 1 || atom.segments[0].publics.is_empty();
        for seg in &atom.segments {
            for (name, _) in &seg.publics {
                // Even a retained multi-public object can shadow a later weak atom.
                needed |= !atom.weak_publics.contains(name) || supplied.insert(name.as_str());
            }
        }
        keep.push(needed);
    }
    let before = atoms.len();
    let mut keep = keep.into_iter();
    atoms.retain(|_| keep.next().unwrap());
    before - atoms.len()
}

const FIXED: usize = usize::MAX;

/// A symbol with several live providers must retain its binding and diagnostics.
/// In particular, a weak alias must never redirect calls away from its strong definition.
fn eligible_atoms(
    atoms: &[ParsedObject],
    mode: IcfMode,
    protected: &BTreeSet<String>,
) -> Vec<bool> {
    let mut defined = HashSet::with_capacity(atoms.len());
    let mut ambiguous = HashSet::new();
    let mut taken = HashSet::new();
    for atom in atoms {
        for seg in &atom.segments {
            for (name, _) in &seg.publics {
                if !defined.insert(name.as_str()) {
                    ambiguous.insert(name.as_str());
                }
            }
            if mode == IcfMode::Safe {
                for rel in &seg.relocs {
                    // A Far32 relocation can also initialize a pointer in a data table.
                    if !rel.is_direct_call(seg) {
                        taken.insert(rel.symbol.as_str());
                    }
                }
            }
        }
    }
    atoms
        .iter()
        .map(|atom| {
            let [seg] = atom.segments.as_slice() else {
                return false;
            };
            if !atom.is_extended
                || seg.length == 0
                || seg.data.len() != seg.length
                || seg.publics.is_empty()
                || seg
                    .publics
                    .iter()
                    .any(|(n, off)| *off != 0 || ambiguous.contains(n.as_str()))
            {
                return false;
            }
            match seg.kind {
                SectionKind::Rodata => true,
                SectionKind::Code => {
                    mode != IcfMode::None
                        && atom.splittable_functions
                        && !seg
                            .publics
                            .iter()
                            .any(|(n, _)| protected.contains(n) || taken.contains(n.as_str()))
                }
                SectionKind::Data | SectionKind::Bss => false,
            }
        })
        .collect()
}

#[derive(Hash, PartialEq, Eq)]
struct Shape<'a> {
    kind: SectionKind,
    bytes: &'a [u8],
    // None denotes an edge to an eligible atom. External names must match exactly.
    slots: Vec<(usize, RelocKind, i16, Option<&'a str>)>,
}

fn classify(atoms: &[ParsedObject], eligible: &[bool]) -> Vec<usize> {
    let mut providers = HashMap::with_capacity(atoms.len());
    for (i, atom) in atoms.iter().enumerate() {
        if eligible[i] {
            for (name, _) in &atom.segments[0].publics {
                providers.insert(name.as_str(), i);
            }
        }
    }
    let mut groups = HashMap::with_capacity(providers.len());
    let mut incoming = vec![Vec::new(); atoms.len()];
    let mut class = vec![FIXED; atoms.len()];
    let mut sorted = Vec::new();
    for (i, atom) in atoms.iter().enumerate() {
        if !eligible[i] {
            continue;
        }
        let seg = &atom.segments[0];
        sorted.clear();
        sorted.extend(&seg.relocs);
        sorted.sort_by_key(|r: &&Reloc| r.offset);
        let mut slots = Vec::with_capacity(sorted.len());
        for (slot, r) in sorted.iter().enumerate() {
            let external = match providers.get(r.symbol.as_str()) {
                Some(&dest) => {
                    incoming[dest].push((slot, i));
                    None
                }
                None => Some(r.symbol.as_str()),
            };
            slots.push((r.offset, r.kind, r.addend, external));
        }
        let key = Shape {
            kind: seg.kind,
            bytes: &seg.data,
            slots,
        };
        let next = groups.len();
        class[i] = *groups.entry(key).or_insert(next);
    }
    let count = groups.len();
    drop(groups);
    drop(providers);
    if count != eligible.iter().filter(|&&e| e).count() {
        refine(&mut class, count, &incoming);
    }
    class
}

#[derive(Clone, Copy, Default)]
struct Block {
    start: usize,
    mid: usize,
    end: usize,
}

/// Hopcroft-style partition refinement. For each target block and relocation
/// position, split callers by membership of their target in that block.
/// A block already processed only needs its smaller half requeued. The old
/// union was a splitter, so testing either half also distinguishes the other.
/// Each target moves to a newly queued block at most log2(N) times.
fn refine(class: &mut [usize], count: usize, incoming: &[Vec<(usize, usize)>]) {
    let mut blocks = vec![Block::default(); count];
    let mut order: Vec<_> = (0..class.len()).filter(|&i| class[i] != FIXED).collect();
    order.sort_unstable_by_key(|&i| class[i]);
    let mut pos = vec![0; class.len()];
    for (p, &i) in order.iter().enumerate() {
        pos[i] = p;
        let b = &mut blocks[class[i]];
        if b.end == 0 {
            b.start = p;
            b.mid = p;
        }
        b.end = p + 1;
    }
    let mut by_slot: Vec<Vec<usize>> = Vec::new();
    let mut slots = Vec::new();
    let mut touched = Vec::new();
    let mut next = 0;
    while next < blocks.len() {
        let splitter = blocks[next];
        next += 1;
        // Collect before swapping: this splitter itself might also be split.
        for &target in &order[splitter.start..splitter.end] {
            for &(slot, src) in &incoming[target] {
                if blocks[class[src]].end - blocks[class[src]].start < 2 {
                    continue;
                }
                if slot >= by_slot.len() {
                    by_slot.resize_with(slot + 1, Vec::new);
                }
                if by_slot[slot].is_empty() {
                    slots.push(slot);
                }
                by_slot[slot].push(src);
            }
        }
        for slot in slots.drain(..) {
            // Each caller occurs at most once for this slot. Move the selected
            // members to the front of their block without scanning the rest.
            for src in by_slot[slot].drain(..) {
                let id = class[src];
                let b = &mut blocks[id];
                if b.mid == b.start {
                    touched.push(id);
                }
                let other = order[b.mid];
                order.swap(pos[src], b.mid);
                pos.swap(src, other);
                b.mid += 1;
            }
            for id in touched.drain(..) {
                let b = &mut blocks[id];
                let cut = b.mid;
                b.mid = b.start;
                if cut == b.end {
                    continue;
                }
                let smaller = if cut - b.start <= b.end - cut {
                    let start = b.start;
                    b.start = cut;
                    b.mid = cut;
                    start..cut
                } else {
                    let end = b.end;
                    b.end = cut;
                    cut..end
                };
                for &item in &order[smaller.clone()] {
                    class[item] = blocks.len();
                }
                blocks.push(Block {
                    start: smaller.start,
                    mid: smaller.start,
                    end: smaller.end,
                });
            }
        }
    }
}

/// Fold equivalent CODE and read-only atoms. Public aliases are retained for
/// exports and diagnostics. Canonicalize calls and thunks in one final pass.
pub fn fold_identical_atoms(
    mut atoms: Vec<ParsedObject>,
    mode: IcfMode,
    protected_code_syms: &BTreeSet<String>,
) -> (Vec<ParsedObject>, IcfStats) {
    let mut stats = IcfStats {
        dropped_weak_atoms: drop_shadowed(&mut atoms),
        ..IcfStats::default()
    };
    let eligible = eligible_atoms(&atoms, mode, protected_code_syms);
    let class = classify(&atoms, &eligible);
    let mut winners = vec![FIXED; atoms.len()];
    let mut aliases = HashMap::new();
    let mut keep = vec![true; atoms.len()];
    for (i, &id) in class.iter().enumerate() {
        if id == FIXED {
            continue;
        }
        let winner = winners[id];
        if winner == FIXED {
            winners[id] = i;
            continue;
        }
        let (before, rest) = atoms.split_at_mut(i);
        let to = &mut before[winner];
        let from = &mut rest[0];
        let seg = &mut to.segments[0];
        let other = &mut from.segments[0];
        seg.align = seg.align.max(other.align);
        for (name, _) in &other.publics {
            aliases.insert(name.clone(), winner);
        }
        seg.publics.append(&mut other.publics);
        to.weak_publics
            .extend(std::mem::take(&mut from.weak_publics));
        keep[i] = false;
        match seg.kind {
            SectionKind::Code => {
                stats.folded_code_funcs += 1;
                stats.folded_code_bytes += other.length;
            }
            SectionKind::Rodata => {
                stats.folded_rodata_items += 1;
                stats.folded_rodata_bytes += other.length;
            }
            _ => unreachable!(),
        }
    }
    if !aliases.is_empty() {
        let mut names: Vec<Option<String>> = vec![None; atoms.len()];
        for &winner in aliases.values() {
            names[winner].get_or_insert_with(|| atoms[winner].segments[0].publics[0].0.clone());
        }
        let mut live = keep.into_iter();
        atoms.retain_mut(|atom| {
            if !live.next().unwrap() {
                return false;
            }
            for seg in &mut atom.segments {
                for rel in &mut seg.relocs {
                    if let Some(&winner) = aliases.get(rel.symbol.as_str()) {
                        rel.symbol.clone_from(names[winner].as_ref().unwrap());
                    }
                }
            }
            true
        });
    }
    (atoms, stats)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host_omf::{ParsedSegment, gc_atoms, gc_link_inputs};

    fn code(name: &str, target: Option<&str>) -> ParsedObject {
        let mut data = vec![0xcb];
        let mut relocs = vec![];
        if let Some(dest) = target {
            data = vec![0x9a, 0, 0, 0, 0, 0xcb];
            relocs.push(Reloc {
                offset: 1,
                kind: RelocKind::Far32,
                symbol: dest.into(),
                addend: 0,
            });
        }
        ParsedObject {
            source_name: name.to_string(),
            module_name: String::new(),
            is_extended: true,
            splittable_functions: true,
            segments: vec![ParsedSegment {
                kind: SectionKind::Code,
                length: data.len(),
                align: 2,
                data,
                publics: vec![(name.into(), 0)],
                relocs,
            }],
            weak_publics: BTreeSet::new(),
        }
    }

    fn safe(atoms: Vec<ParsedObject>) -> (Vec<ParsedObject>, IcfStats) {
        fold_identical_atoms(atoms, IcfMode::Safe, &BTreeSet::new())
    }

    #[test]
    fn deep_call_chains_fold_fully_and_distinguish_different_leaves() {
        const N: usize = 1500;
        let mut atoms = vec![];
        for i in 0..N {
            for family in ["a", "b", "c"] {
                let name = format!("{family}{i}");
                let target = format!("{family}{}", i + 1);
                let leaf = if family == "c" {
                    "external_c"
                } else {
                    "external_ab"
                };
                atoms.push(code(&name, Some(if i + 1 == N { leaf } else { &target })));
            }
        }
        let (kept, stats) = safe(atoms);
        assert_eq!(stats.folded_code_funcs, N);
        assert_eq!(kept.len(), 2 * N);
        for (i, chunk) in kept.as_chunks::<2>().0.iter().enumerate() {
            assert_eq!(
                chunk[0].segments[0].publics,
                [(format!("a{i}"), 0), (format!("b{i}"), 0)]
            );
            assert_eq!(chunk[1].segments[0].publics, [(format!("c{i}"), 0)]);
        }
        assert_eq!(safe(kept).1, IcfStats::default());
    }

    #[test]
    fn far_data_pointers_and_non_call_operands_protect_distinct_functions() {
        // Even an incidental 9A byte in a table cannot turn the pointer into a call.
        for (kind, opcode, addend) in [
            (SectionKind::Data, 0x9a, 0),
            (SectionKind::Rodata, 0x9a, 0),
            (SectionKind::Code, 0x90, 0),
            (SectionKind::Code, 0x9a, 1),
        ] {
            let mut table = code("entry", Some("b"));
            let seg = &mut table.segments[0];
            seg.kind = kind;
            seg.data[0] = opcode;
            seg.relocs[0].addend = addend;
            let atoms = vec![code("a", None), code("b", None), table];
            assert_eq!(safe(atoms.clone()).1.folded_code_funcs, 0);
            let (all, stats) = fold_identical_atoms(atoms, IcfMode::All, &BTreeSet::new());
            assert_eq!(stats.folded_code_funcs, 1);
            assert_eq!(all[1].segments[0].relocs[0].symbol, "a");
            assert_eq!(all[1].segments[0].relocs[0].addend, addend);
        }
    }

    #[test]
    fn weak_aliases_cannot_redirect_strong_refs_or_hide_duplicates() {
        let mut mixed = code("weak", None);
        mixed.weak_publics.insert("weak".into());
        mixed.segments[0].publics.push(("other".into(), 0));
        let mut shadowed = code("weak", None);
        shadowed.weak_publics.insert("weak".into());
        let objects = vec![
            code("root", Some("weak")),
            mixed,
            code("weak", Some("external")),
            shadowed,
            code("dup", None),
            code("dup", None),
            code("free", None),
        ];
        let roots = ["root", "other", "dup"];
        let (kept, dropped) = gc_atoms(&objects, &roots);
        let (owned, count) = gc_link_inputs(objects.clone(), &roots);
        assert_eq!((dropped, count), (2, 2));
        assert!(
            kept.iter()
                .zip(&owned)
                .all(|(a, b)| a.source_name == b.source_name)
        );
        assert_eq!(
            gc_link_inputs(objects.clone(), &["not_a_root"]).0.len(),
            objects.len()
        );
        let (folded, stats) = safe(objects);
        assert_eq!(stats.dropped_weak_atoms, 1);
        assert_eq!(stats.folded_code_funcs, 0);
        assert_eq!(folded[0].segments[0].relocs[0].symbol, "weak");
        assert_eq!(folded.iter().filter(|a| a.source_name == "dup").count(), 2);
    }

    #[test]
    fn mutual_recursion_refines_edges_by_slot_not_multiset() {
        let mut a = code("a", Some("b"));
        let b = code("b", Some("a"));
        let mut c = code("c", Some("d"));
        let d = code("d", Some("c"));
        let mut e = code("e", Some("b"));
        for atom in [&mut a, &mut c, &mut e] {
            let seg = &mut atom.segments[0];
            seg.data.splice(5..5, [0x9a, 0, 0, 0, 0]);
            seg.length += 5;
            seg.relocs.push(Reloc {
                offset: 6,
                kind: RelocKind::Far32,
                symbol: "foreign".into(),
                addend: 0,
            });
        }
        c.segments[0].relocs.reverse();
        e.segments[0].relocs[0].symbol = "foreign".into();
        e.segments[0].relocs[1].symbol = "b".into();
        let (kept, stats) = safe(vec![a, b, c, d, e]);
        assert_eq!(stats.folded_code_funcs, 2);
        assert_eq!(
            kept.iter()
                .map(|a| a.source_name.as_str())
                .collect::<Vec<_>>(),
            ["a", "b", "e"]
        );
    }

    #[test]
    fn refinement_matches_naive_fixed_point_on_generated_graphs() {
        let mut seed = 711u32;
        let mut random = |limit| {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            ((seed >> 8) as usize) % limit
        };
        for n in 1..=50 {
            for arity in 1..=4 {
                let count = (n / 5 + 1).min(4);
                let mut labels: Vec<_> = (0..n).map(|i| i % count).collect();
                let mut edges: Vec<Vec<usize>> = (0..n)
                    .map(|_| (0..arity).map(|_| random(n)).collect())
                    .collect();
                // Add an isomorphic copy, perturb a few edges and include cycles.
                labels.extend_from_within(..);
                for i in 0..n {
                    edges.push(
                        edges[i]
                            .iter()
                            .map(|&dst| {
                                if random(11) == 0 {
                                    random(2 * n)
                                } else {
                                    dst + n
                                }
                            })
                            .collect(),
                    );
                }
                let mut incoming = vec![Vec::new(); 2 * n];
                for (src, row) in edges.iter().enumerate() {
                    for (slot, &dst) in row.iter().enumerate() {
                        incoming[dst].push((slot, src));
                    }
                }
                let mut fast = labels.clone();
                refine(&mut fast, count, &incoming);
                let mut slow = labels;
                loop {
                    let mut seen = HashMap::new();
                    let next: Vec<_> = edges
                        .iter()
                        .enumerate()
                        .map(|(i, row)| {
                            let key = (slow[i], row.iter().map(|&j| slow[j]).collect::<Vec<_>>());
                            let id = seen.len();
                            *seen.entry(key).or_insert(id)
                        })
                        .collect();
                    if next == slow {
                        break;
                    }
                    slow = next;
                }
                for i in 0..slow.len() {
                    for j in 0..i {
                        assert_eq!(
                            fast[i] == fast[j],
                            slow[i] == slow[j],
                            "n={n} arity={arity} {i}/{j}"
                        );
                    }
                }
            }
        }
    }
}
