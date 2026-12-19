//! Shared MZ/COM and NE code placement.
//!
//! First-fit defines the fallback. On multi-segment programs, try clustering
//! independently movable functions around common direct CALL FAR targets.
//! The final plan must respect all alignments, segment limits and the original
//! code size budget. No function is split and no instruction length changes.

use super::{
    MAX_SEGMENT_BYTES as LIMIT, ParsedObject, ParsedSegment, Reloc, RelocKind, SectionKind,
};
use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};

mod alignment;
mod exchange;

#[derive(PartialEq, Eq, Clone, Copy)]
pub(crate) enum Image {
    Mz,
    Ne,
}

#[derive(Clone, Copy)]
pub(crate) struct Piece<'a> {
    pub obj: &'a ParsedObject,
    pub seg: &'a ParsedSegment,
    pub bin: usize,
    pub offset: usize,
    index: usize,
    relax: bool,
}

/// Offset in the final segment, with the input location and target borrowed
/// from the object. No string copies for the common successful link path.
#[derive(Clone, Copy)]
pub(crate) struct Fixup<'a> {
    pub source: &'a str,
    pub rel: &'a Reloc,
    pub at: usize,
    pub direct: bool,
}

impl<'a> Fixup<'a> {
    pub(crate) fn at(source: &'a str, rel: &'a Reloc, at: usize) -> Self {
        Self {
            source,
            rel,
            at,
            direct: false,
        }
    }
}

impl<'a> Piece<'a> {
    pub(crate) fn fixups(self) -> impl Iterator<Item = Fixup<'a>> {
        self.seg.relocs.iter().map(move |rel| Fixup {
            source: &self.obj.source_name,
            rel,
            at: self.offset + rel.offset,
            direct: self.relax && rel.is_direct_call(self.seg),
        })
    }

    fn align(self) -> usize {
        self.seg.align.max(2)
    }
    fn cost(self) -> usize {
        self.seg.length.next_multiple_of(self.align())
    }
}

/// Mirrors the legacy layout for non-sectioned code. MZ legacy objects start
/// at offset zero. Whole CGUs use next-fit and functions use first-fit.
fn first_fit(pieces: &mut [Piece<'_>], image: Image) -> Vec<usize> {
    let mut ends = Vec::<usize>::new();
    for p in pieces {
        let split = p.obj.splittable_functions;
        let align = if !split && image == Image::Mz {
            16
        } else {
            p.align()
        };
        let start = if split {
            0
        } else if image == Image::Ne || p.obj.is_extended {
            ends.len().saturating_sub(1)
        } else {
            ends.len()
        };
        let placement = (start..ends.len()).find_map(|b| {
            let base = ends[b].next_multiple_of(align);
            (base + p.seg.length <= LIMIT).then_some((b, base))
        });
        (p.bin, p.offset) = placement.unwrap_or_else(|| {
            ends.push(0);
            (ends.len() - 1, 0)
        });
        ends[p.bin] = p.offset + p.seg.length;
    }
    ends
}

enum Movable {
    Local,
    Crossings(Vec<Vec<usize>>),
}

/// Undirected edge multiplicity is the number of call sites, not an estimate
/// of hotness. Keeping two nodes together removes one loader fixup per edge.
fn call_graph(objects: &[&ParsedObject], parts: &[Piece<'_>]) -> Option<Movable> {
    let mut code = HashMap::with_capacity(parts.len());
    for p in parts {
        // A single fixed runtime prefix is OK. Keep raw assembly and legacy
        // groups in their original layout if any occur between functions.
        if (p.index != 0 && (!p.obj.is_extended || !p.obj.splittable_functions))
            || p.seg.length == 0
            || p.seg.length > LIMIT
            || p.seg.data.len() != p.seg.length
            || !p.align().is_power_of_two()
            || p.align() > LIMIT
        {
            return None;
        }
        for (name, offset) in &p.seg.publics {
            if *offset > p.seg.length || code.insert(name.as_str(), p.index).is_some() {
                return None;
            }
        }
    }
    // Raw code offsets can have an implicit segment association. Keep the
    // canonical layout even if only a non-code table contains such a reference.
    for obj in objects {
        for seg in &obj.segments {
            if seg.kind != SectionKind::Code
                && seg
                    .publics
                    .iter()
                    .any(|(name, _)| code.contains_key(name.as_str()))
            {
                return None;
            }
            if seg.relocs.iter().any(|r| {
                r.kind == RelocKind::CodeOff16
                    || (matches!(r.kind, RelocKind::Near16 | RelocKind::Seg16)
                        && code.contains_key(r.symbol.as_str()))
            }) {
                return None;
            }
        }
    }
    let multi = parts.iter().any(|p| p.bin != 0);
    let mut adj = if multi {
        vec![Vec::new(); parts.len()]
    } else {
        Vec::new()
    };
    let mut crosses = false;
    for p in parts {
        for r in &p.seg.relocs {
            if r.offset
                .checked_add(r.kind.width())
                .is_none_or(|end| end > p.seg.length)
            {
                return None;
            }
            if !multi || !p.relax || !r.is_direct_call(p.seg) {
                continue;
            }
            if let Some(&target) = code.get(r.symbol.as_str())
                && target != p.index
            {
                adj[p.index].push(target);
                adj[target].push(p.index);
                crosses |= parts[target].bin != p.bin;
            }
        }
    }
    Some(if crosses {
        Movable::Crossings(adj)
    } else {
        Movable::Local
    })
}

#[derive(Clone, Copy)]
enum Priority {
    InternalFraction,
    CallsPerByte,
}

/// Grow clusters from the most connected unplaced function. Either favor
/// neighbors with a large fraction of their edges inside the cluster, or
/// those saving the most calls per occupied byte. Input position breaks ties.
fn cluster(
    parts: &[Piece<'_>],
    adj: &[Vec<usize>],
    seeds: &[usize],
    priority: Priority,
) -> Vec<usize> {
    let mut group = vec![usize::MAX; parts.len()];
    let mut weights = vec![0u64; parts.len()];
    let mut frontier = BinaryHeap::new();
    let mut touched = Vec::new();
    for (id, &seed) in seeds.iter().enumerate() {
        if group[seed] != usize::MAX {
            continue;
        }
        let mut left = LIMIT;
        frontier.push((0, Reverse(seed)));
        while let Some((_, Reverse(i))) = frontier.pop() {
            if group[i] != usize::MAX || parts[i].cost() > left {
                continue;
            }
            group[i] = id;
            left -= parts[i].cost();
            for &j in &adj[i] {
                if group[j] != usize::MAX {
                    continue;
                }
                if weights[j] == 0 {
                    touched.push(j);
                }
                weights[j] += 1;
                let score = match priority {
                    Priority::InternalFraction => weights[j] * 1024 / (adj[j].len() as u64 + 1),
                    Priority::CallsPerByte => (weights[j] << 24) / parts[j].cost() as u64,
                };
                frontier.push((score, Reverse(j)));
            }
        }
        // An over-aligned function may fit exactly at offset zero only.
        group[seed] = id;
        for j in touched.drain(..) {
            weights[j] = 0;
        }
    }
    group
}

/// Move a function only when the move strictly reduces cross-segment calls.
/// Reserve rounded lengths so a later descending-alignment layout always fits.
fn improve(
    parts: &[Piece<'_>],
    adj: &[Vec<usize>],
    seeds: &[usize],
    bins: &mut [usize],
    count: usize,
) {
    let mut used = vec![0; count];
    let mut votes = vec![0; count];
    for p in parts {
        used[bins[p.index]] += p.cost();
    }
    for pass in 0..8 {
        let mut moved = false;
        for (rank, &seed) in seeds.iter().enumerate() {
            let i = if pass % 2 == 0 { seed } else { rank };
            if i == 0 {
                continue;
            }
            let size = parts[i].cost();
            let old = bins[i];
            let mut best = old;
            for &j in &adj[i] {
                let b = bins[j];
                votes[b] += 1;
                if used[b] + size <= LIMIT && votes[b] > votes[best] {
                    best = b;
                }
            }
            if votes[best] > votes[old] {
                used[best] += size;
                used[old] -= size;
                bins[i] = best;
                moved = true;
            }
            for &j in &adj[i] {
                votes[bins[j]] = 0;
            }
        }
        if !moved {
            break;
        }
    }
}

/// An affinity cluster can strand several large functions that do not fit
/// together. Retry with the existing segment budget, placing the largest
/// atoms first and leaving space for small functions near the pinned entry.
fn fit_largest(trial: &mut [Piece<'_>], bins: &mut [usize], count: usize) -> bool {
    let mut free = vec![LIMIT; count];
    trial.sort_unstable_by_key(|p| (p.index != 0, Reverse(p.cost()), p.index));
    for p in trial {
        let size = p.cost();
        let bin = if p.index == 0 {
            if size > LIMIT {
                return false;
            }
            0
        } else if let Some(bin) = free.iter().rposition(|&n| n >= size) {
            bin
        } else {
            return false;
        };
        free[bin] -= size;
        bins[p.index] = bin;
    }
    true
}

fn crossing(adj: &[Vec<usize>], bins: &[usize]) -> usize {
    adj.iter()
        .enumerate()
        .map(|(i, ns)| ns.iter().filter(|&&j| i < j && bins[i] != bins[j]).count())
        .sum()
}

/// Recompute the final layout after empty bins have been removed.
/// No heuristic state (cluster, capacity, votes or working bin numbers)
/// is part of this check. A failed check keeps the original placement.
fn checked_layout(before: &[Piece<'_>], trial: &[Piece<'_>], claimed: usize) -> bool {
    if before.len() != trial.len()
        || trial.first().map(|p| (p.index, p.bin, p.offset)) != Some((0, 0, 0))
    {
        return false;
    }
    let mut by_id = vec![None; before.len()];
    for p in trial {
        let Some(orig) = before.get(p.index) else {
            return false;
        };
        if by_id[p.index].replace(p.bin).is_some()
            || orig.index != p.index
            || !std::ptr::eq(orig.obj, p.obj)
            || !std::ptr::eq(orig.seg, p.seg)
            || orig.relax != p.relax
        {
            return false;
        }
    }

    fn size(pieces: &[Piece<'_>]) -> Option<(usize, usize, usize)> {
        let mut ends = Vec::new();
        let mut bytes = 0usize;
        let mut padded = 0usize;
        for p in pieces {
            if p.bin == ends.len() {
                ends.push(0usize);
            }
            let end = ends.get_mut(p.bin)?;
            if p.seg.length == 0
                || p.seg.length != p.seg.data.len()
                || p.offset < *end
                || !p.offset.is_multiple_of(p.align())
            {
                return None;
            }
            *end = p.offset.checked_add(p.seg.length)?;
            if *end > LIMIT {
                return None;
            }
        }
        for &end in &ends {
            bytes = bytes.checked_add(end)?;
            padded = padded.checked_add(end.next_multiple_of(16))?;
        }
        Some((ends.len(), bytes, padded))
    }
    let (Some(old), Some(new)) = (size(before), size(trial)) else {
        return false;
    };
    if new.0 > old.0 || new.1 > old.1 || new.2 > old.2 {
        return false;
    }

    // Count the original *directed* relocations rather than deriving the
    // result from the unordered optimization graph. Unknown/external targets
    // are invariant and never earn credit. Duplicate aliases are ambiguous.
    let mut names = HashMap::with_capacity(before.len());
    for p in before {
        for (name, ofs) in &p.seg.publics {
            if *ofs > p.seg.length || names.insert(name.as_str(), p.index).is_some() {
                return false;
            }
        }
    }
    let (mut old_far, mut new_far) = (0usize, 0usize);
    for p in before {
        for f in p.fixups().filter(|f| f.direct) {
            if let Some(&target) = names.get(f.rel.symbol.as_str()) {
                old_far += usize::from(p.bin != before[target].bin);
                new_far += usize::from(by_id[p.index] != by_id[target]);
            }
        }
    }
    new_far == claimed && new_far < old_far
}

/// Keep the entry and all bin assignments. Even interleaved first-fit
/// output retains its original sequence of bin numbers, so segment creation
/// and site-local relocations follow the same path as the unoptimized link.
fn tighten_bins(parts: &mut [Piece<'_>], image: Image) {
    let unit = if image == Image::Mz { 16 } else { 1 };
    let mut slots: Vec<Vec<usize>> = Vec::new();
    for (i, p) in parts.iter().enumerate().skip(1) {
        if p.bin >= slots.len() {
            slots.resize_with(p.bin + 1, Vec::new);
        }
        slots[p.bin].push(i);
    }
    for (bin, ids) in slots.iter().enumerate() {
        if ids.len() < 2 {
            continue;
        }
        let start = if bin == 0 { parts[0].seg.length } else { 0 };
        let blocks: Vec<_> = ids
            .iter()
            .map(|&i| alignment::Block {
                size: parts[i].seg.length,
                align: parts[i].align(),
            })
            .collect();
        let Some(order) = alignment::improve(start, &blocks, unit) else {
            continue;
        };
        let last = parts[ids[ids.len() - 1]];
        let old = last.offset + last.seg.length;
        let mut cursor = start;
        let mut compact = Vec::with_capacity(ids.len());
        for i in order {
            let mut piece = parts[ids[i]];
            piece.offset = cursor.next_multiple_of(piece.align());
            cursor = piece.offset + piece.seg.length;
            compact.push(piece);
        }
        if cursor <= LIMIT && cursor.next_multiple_of(unit) < old.next_multiple_of(unit) {
            for (&i, p) in ids.iter().zip(compact) {
                parts[i] = p;
            }
        }
    }
}

pub(crate) fn place_code<'a>(
    objects: &[&'a ParsedObject],
    image: Image,
    optimize: bool,
) -> Vec<Piece<'a>> {
    let mut parts = Vec::new();
    for &obj in objects {
        // The resident loader reads the raw off:seg operand of its own
        // call. Compute this once per object and use it in all three stages.
        let relax = image == Image::Ne
            || !obj
                .segments
                .iter()
                .any(|s| s.publics.iter().any(|(name, _)| name == "bind_resident_io"));
        for seg in &obj.segments {
            if seg.kind == SectionKind::Code {
                parts.push(Piece {
                    obj,
                    seg,
                    bin: 0,
                    offset: 0,
                    index: parts.len(),
                    relax,
                });
            }
        }
    }
    let original = first_fit(&mut parts, image);
    if !optimize || parts.len() < 3 {
        return parts;
    }
    let Some(allowed) = call_graph(objects, &parts) else {
        return parts;
    };
    if let Movable::Crossings(adj) = allowed {
        parts = cluster_bins(parts, original, adj, image);
    }
    tighten_bins(&mut parts, image);
    parts
}

fn cluster_bins(
    parts: Vec<Piece<'_>>,
    original: Vec<usize>,
    adj: Vec<Vec<usize>>,
    image: Image,
) -> Vec<Piece<'_>> {
    let mut seeds: Vec<_> = (0..parts.len()).collect();
    seeds.sort_unstable_by_key(|&i| (Reverse(adj[i].len()), i));
    let before: Vec<_> = parts.iter().map(|p| p.bin).collect();
    let mut best_cost = crossing(&adj, &before);
    let sizes: Vec<_> = parts.iter().map(|p| p.cost()).collect();
    let mut best = None;
    let mut trial = parts.clone();
    let mut bins = vec![0; parts.len()];
    // Reuse the same work buffers, also trying local moves on the
    // original first-fit layout. All searches obey the same hard limits.
    let padded = |v: &[usize]| v.iter().map(|n| n.next_multiple_of(16)).sum::<usize>();
    let budget = (original.iter().sum::<usize>(), padded(&original));
    enum Start {
        Cluster(Priority),
        Original,
        Largest,
    }
    let mut spilled = false;
    for start in [
        Start::Cluster(Priority::InternalFraction),
        Start::Cluster(Priority::CallsPerByte),
        Start::Original,
        Start::Largest,
    ] {
        if best_cost == 0 {
            break;
        }
        let count = match start {
            Start::Cluster(priority) => {
                let group = cluster(&parts, &adj, &seeds, priority);
                trial.sort_unstable_by_key(|p| {
                    (p.index != 0, group[p.index], Reverse(p.align()), p.index)
                });
                let count = first_fit(&mut trial, image).len();
                for p in &trial {
                    bins[p.index] = p.bin;
                }
                spilled |= count > original.len();
                count
            }
            Start::Original => {
                bins.copy_from_slice(&before);
                original.len()
            }
            Start::Largest => {
                if !spilled || !fit_largest(&mut trial, &mut bins, original.len()) {
                    continue;
                }
                original.len()
            }
        };
        // Keep every eligible pre-exchange result. Bound the number of
        // full graph sweeps logarithmically even on an adversarial graph.
        for pass in 0..=parts.len().ilog2() {
            if pass != 0 && exchange::improve_pairs(&sizes, &adj, &mut bins, count, LIMIT) == 0 {
                break;
            }
            improve(&parts, &adj, &seeds, &mut bins, count);
            let cost = crossing(&adj, &bins);
            if cost >= best_cost {
                if cost == 0 {
                    break;
                }
                continue;
            }

            trial.sort_unstable_by_key(|p| {
                // Leave the largest rounding loss last in each alignment class:
                // the following class has a weaker constraint, or the bin ends.
                (
                    bins[p.index],
                    p.index != 0,
                    Reverse(p.align()),
                    p.cost() - p.seg.length,
                    p.index,
                )
            });
            let mut ends = Vec::<usize>::new();
            let mut prev = None;
            for p in &mut trial {
                if prev != Some(bins[p.index]) {
                    prev = Some(bins[p.index]);
                    ends.push(0);
                }
                p.bin = ends.len() - 1;
                p.offset = ends[p.bin].next_multiple_of(p.align());
                ends[p.bin] = p.offset + p.seg.length;
            }
            if ends.len() <= original.len()
                && ends.iter().all(|&end| end <= LIMIT)
                && ends.iter().sum::<usize>() <= budget.0
                && padded(&ends) <= budget.1
            {
                best_cost = cost;
                best = Some(trial.clone());
            }
            if cost == 0 {
                break;
            }
        }
    }
    best.filter(|trial| checked_layout(&parts, trial, best_cost))
        .unwrap_or(parts)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host_link::{LinkOptions, link_objects};
    use crate::host_omf::IcfMode;
    use crate::win16_ne::{NeFile, NeLinkOptions, link_ne_objects, parse_def};

    fn atom(i: usize, size: usize, align: usize, targets: &[usize]) -> ParsedObject {
        let name = |j| {
            if j == 0 {
                "_start".into()
            } else {
                format!("f{j}")
            }
        };
        let mut data = vec![0x90; size];
        let mut relocs = Vec::new();
        for (slot, &j) in targets.iter().enumerate() {
            let offset = slot * 5 + 1;
            data[offset - 1] = 0x9a;
            data[offset..offset + 4].fill(0);
            relocs.push(Reloc {
                offset,
                kind: RelocKind::Far32,
                symbol: name(j),
                addend: 0,
            });
        }
        data[size - 1] = 0xcb;
        ParsedObject {
            source_name: name(i),
            module_name: String::new(),
            is_extended: true,
            splittable_functions: true,
            weak_publics: Default::default(),
            segments: vec![ParsedSegment {
                kind: SectionKind::Code,
                length: size,
                align,
                data,
                publics: vec![(name(i), 0)],
                relocs,
            }],
        }
    }

    fn pairs() -> Vec<ParsedObject> {
        vec![
            atom(0, 30_000, 16, &[2, 2, 2]),
            atom(1, 30_000, 8, &[3]),
            atom(2, 30_000, 16, &[]),
            atom(3, 30_000, 8, &[]),
        ]
    }

    #[test]
    fn final_layout_rejects_invalid_pieces_even_with_an_attractive_score() {
        let input = pairs();
        let refs: Vec<_> = input.iter().collect();
        let before = place_code(&refs, Image::Mz, false);
        let chosen = place_code(&refs, Image::Mz, true);
        assert!(checked_layout(&before, &chosen, 0));
        assert!(!checked_layout(&before, &chosen, 1));
        assert!(!checked_layout(&before, &before, 4));
        assert!(!checked_layout(&before, &chosen[..3], 0));
        for problem in 0..10 {
            let mut bad = chosen.clone();
            match problem {
                0 => bad[1] = bad[0], // lost ID
                1 => bad[1].offset = bad[0].offset,
                2 => bad[1].offset += 1,
                3 => bad[1].offset = usize::MAX - 15,
                4 => bad[2].bin = 3,
                5 => bad[1].obj = bad[2].obj,
                6 => bad[1].seg = bad[2].seg,
                7 => bad[1].relax = false,
                8 => bad[1].offset += 16, // legal gap, over budget
                _ => bad.swap(0, 1),
            }
            assert!(!checked_layout(&before, &bad, 0), "mutation {problem}");
        }
    }

    #[test]
    fn protected_far_operands_never_earn_placement_credit() {
        let mut input = pairs();
        input[0].segments[0]
            .publics
            .push(("bind_resident_io".into(), 24));
        input[1].segments[0].relocs.clear();
        let refs: Vec<_> = input.iter().collect();
        let before = place_code(&refs, Image::Mz, false);
        let after = place_code(&refs, Image::Mz, true);
        assert!(after[0].fixups().all(|f| !f.direct));
        assert_eq!(Layout::read(&input, &after), Layout::read(&input, &before));
        // The raw-operand restriction belongs to the MZ resident loader.
        let ne = place_code(&refs, Image::Ne, true);
        assert!(ne[0].fixups().all(|f| f.direct));
        assert_eq!(Layout::read(&input, &ne).far, 0);
    }

    #[test]
    fn direct_call_clusters_reduce_loader_fixups_in_both_formats() {
        let objects = pairs();
        let (mz, stats) = link_objects(
            &objects,
            &LinkOptions {
                icf: IcfMode::None,
                ..LinkOptions::default()
            },
        )
        .unwrap();
        assert_eq!((stats.code_segments, stats.relaxed_calls), (2, 4));
        assert_eq!(stats.code_bytes, 120_000);
        let base = usize::from(u16::from_le_bytes([mz[8], mz[9]])) * 16;
        assert_eq!(&mz[base..base + 3], &[0x90, 0x0e, 0xe8]);
        assert_eq!(5 + u16::from_le_bytes([mz[base + 3], mz[base + 4]]), 30_000);
        let def=parse_def("LIBRARY PACK\nEXETYPE WINDOWS\nCODE PRELOAD FIXED\nDATA NONE\nEXPORTS\n _start @1\n f1 @2\n f2 @3\n f3 @4\n").unwrap();
        let (ne, stats) = link_ne_objects(
            &objects,
            &def,
            &[],
            &NeLinkOptions {
                gc: false,
                icf: IcfMode::None,
                show_stats: false,
            },
        )
        .unwrap();
        assert_eq!(
            (stats.code_segments, stats.relaxed_calls, stats.reloc_count),
            (2, 4, 0)
        );
        let parsed = NeFile::parse(&ne).unwrap();
        let entry = |n| parsed.find_export_ordinal(n).unwrap();
        assert_eq!(entry(1).offset, 0);
        assert_eq!(entry(3).offset, 30_000);
        assert_eq!(entry(2).offset, 0);
        assert_eq!(entry(4).offset, 30_000);
        assert_eq!(parsed.segments[0].data[..5], mz[base..base + 5]);
    }

    #[test]
    fn a_preceding_9a_in_another_atom_is_not_a_call() {
        let mut prefix = atom(0, 2, 2, &[]);
        prefix.segments[0].data[1] = 0x9a;
        let mut pointer = atom(1, 6, 2, &[]);
        pointer.segments[0].relocs.push(Reloc {
            offset: 0,
            kind: RelocKind::Far32,
            symbol: "_start".into(),
            addend: 0,
        });
        let inputs = [prefix, pointer];
        let (mz, mz_stats) = link_objects(&inputs, &LinkOptions::default()).unwrap();
        let base = usize::from(u16::from_le_bytes([mz[8], mz[9]])) * 16;
        assert_eq!(mz_stats.relaxed_calls, 0);
        assert_eq!(&mz[base + 1..base + 6], &[0x9a, 0, 0, 0, 0]);
        let def =
            parse_def("LIBRARY PTR\nEXETYPE WINDOWS\nCODE PRELOAD FIXED\nDATA NONE\n").unwrap();
        let (ne, stats) = link_ne_objects(
            &inputs,
            &def,
            &[],
            &NeLinkOptions {
                gc: false,
                icf: IcfMode::Safe,
                show_stats: false,
            },
        )
        .unwrap();
        assert_eq!((stats.relaxed_calls, stats.reloc_count), (0, 1));
        let parsed = NeFile::parse(&ne).unwrap();
        assert_eq!(parsed.segments[0].data[1], 0x9a);
        assert_eq!(parsed.segments[0].relocs[0].source_offset, 2);
    }

    #[test]
    fn intra_segment_layout_checks_the_linked_entry_and_every_call() {
        let mut objects = vec![
            atom(0, 17, 16, &[1, 2, 3]),
            atom(1, 9, 16, &[2]),
            atom(2, 9, 16, &[3]),
            atom(3, 13, 2, &[1]),
        ];
        objects[0].splittable_functions = false;
        let refs: Vec<_> = objects.iter().collect();
        for image in [Image::Mz, Image::Ne] {
            let base = Layout::read(&objects, &place_code(&refs, image, false));
            let now = Layout::read(&objects, &place_code(&refs, image, true));
            assert_eq!(base.bytes(16), 80);
            assert_eq!(now.bytes(16), 64);
            assert_eq!(now.far, base.far);
            assert_eq!(now.calls, base.calls);
            check_linked_graph(&objects, &now, image);
        }
        for kind in [RelocKind::Near16, RelocKind::CodeOff16, RelocKind::Seg16] {
            objects[3].segments[0].relocs[0].kind = kind;
            let refs: Vec<_> = objects.iter().collect();
            for image in [Image::Mz, Image::Ne] {
                let before = Layout::read(&objects, &place_code(&refs, image, false));
                let after = Layout::read(&objects, &place_code(&refs, image, true));
                assert_eq!(after, before);
            }
        }
    }

    #[test]
    fn alignment_plans_never_expand_large_or_invalid_segments() {
        use super::alignment::{Block, improve};
        for bad in [
            Block { size: 0, align: 2 },
            Block { size: 17, align: 3 },
            Block {
                size: usize::MAX,
                align: 4,
            },
            Block {
                size: 23,
                align: 65536,
            },
            Block {
                size: 40000,
                align: 1,
            },
            Block { size: 15, align: 0 },
        ] {
            assert!(improve(1, &[bad; 2], 16).is_none());
        }
        // One legal swap fits a small item before a large alignment gap.
        let close = [
            Block {
                size: 16385,
                align: 32768,
            },
            Block {
                size: 16366,
                align: 2,
            },
        ];
        assert_eq!(improve(1, &close, 16), Some(vec![1, 0]));
        // At the same original end of 65520, the reverse below would
        // finish at 81904. A wrapped 16-bit end would appear shorter.
        let overflow = [
            Block {
                size: 16384,
                align: 2,
            },
            Block {
                size: 32752,
                align: 32768,
            },
        ];
        assert!(improve(1, &overflow, 16).is_none());
        // More than sixteen classes force bounded search to take the
        // greedy path. Check strict gains, the permutation and determinism.
        let blocks: Vec<_> = (0..1152)
            .map(|i| Block {
                size: 1 + i % 19,
                align: 1 << (1 + (i * 7 / 3) % 4),
            })
            .collect();
        let size = |order: &[usize]| {
            let mut end = 7usize;
            for &i in order {
                let b = blocks[i];
                while !end.is_multiple_of(b.align) {
                    end += 1;
                }
                end += b.size;
            }
            end.div_ceil(16)
        };
        let initial: Vec<_> = (0..blocks.len()).collect();
        let mut order = improve(7, &blocks, 16).unwrap();
        assert_eq!(order, improve(7, &blocks, 16).unwrap());
        assert!(size(&order) < size(&initial));
        order.sort_unstable();
        assert_eq!(order, initial);
    }

    #[test]
    fn raw_references_and_interleaved_assembly_keep_input_order() {
        for kind in [
            None,
            Some(RelocKind::CodeOff16),
            Some(RelocKind::Seg16),
            Some(RelocKind::Near16),
        ] {
            let mut objects = pairs();
            if let Some(kind) = kind {
                objects[1].segments[0].relocs.push(Reloc {
                    offset: 6,
                    kind,
                    symbol: "f3".into(),
                    addend: 0,
                });
            } else {
                objects[1].splittable_functions = false;
            }
            let refs: Vec<_> = objects.iter().collect();
            for image in [Image::Mz, Image::Ne] {
                let plan = place_code(&refs, image, true);
                assert_eq!(
                    plan.iter().map(|p| p.index).collect::<Vec<_>>(),
                    [0, 1, 2, 3]
                );
                assert_eq!(plan[1].bin, 0);
                assert_eq!(plan[2].bin, 1);
            }
        }
    }

    /// Mix graph topology, alignment and size independently. Permute the
    /// storage order so that e.g. neighboring tree nodes need not start in
    /// the same segment. A marker at the end identifies every linked atom.
    fn graph_case(family: &str, sizes: usize, step: usize) -> Vec<ParsedObject> {
        const N: usize = 43;
        let mut state = 0x0679_5983u32;
        let mut next = |bound| {
            state = state.wrapping_mul(1664525).wrapping_add(1013904223);
            (state >> 10) as usize % bound
        };
        let mut graph = vec![Vec::new(); N];
        for i in 0..N {
            let edges: Vec<usize> = match family {
                "chain" => vec![i + 1],
                "tree" => vec![2 * i + 1, 2 * i + 2],
                "hub" if i == 0 => (1..N).collect(),
                "hub" => vec![0, 0],
                "ring" => vec![(i + 1) % N, (i + N - 1) % N],
                "layers" => (0..5).map(|j| (i / 5 + 1) * 5 + j).collect(),
                "disconnected" => (0..7).map(|j| i / 7 * 7 + j).collect(),
                "random" => (0..(next(9) + 1)).map(|_| next(N)).collect(),
                _ => unreachable!(),
            };
            graph[i * step % N] = edges
                .into_iter()
                .filter(|&j| j < N)
                .map(|j| j * step % N)
                .collect();
        }
        graph
            .into_iter()
            .enumerate()
            .map(|(i, edges)| {
                let (size, align) = match sizes {
                    0 => (4096, 16),
                    1 => (257 + next(9500), 1 << next(9)),
                    _ => ([511, 4093, 259, 17_287, 984][i % 5], 1 << (i % 8)),
                };
                let mut item = atom(i, size, align, &edges);
                item.segments[0].data[size - 4..].copy_from_slice(&[0xb8, i as u8, 0, 0xcb]);
                item
            })
            .collect()
    }

    #[derive(Debug, PartialEq, Eq)]
    struct Layout {
        ends: Vec<usize>,
        positions: Vec<(usize, usize)>,
        far: usize,
        calls: usize,
    }

    impl Layout {
        fn read(objects: &[ParsedObject], pieces: &[Piece<'_>]) -> Self {
            let mut positions = vec![None; objects.len()];
            let mut ends = Vec::new();
            for p in pieces {
                assert!(std::ptr::eq(p.obj, &objects[p.index]));
                assert!(std::ptr::eq(p.seg, &p.obj.segments[0]));
                if p.bin == ends.len() {
                    ends.push(0);
                }
                assert!(p.offset >= ends[p.bin] && p.offset.is_multiple_of(p.align()));
                ends[p.bin] = p.offset + p.seg.length;
                assert!(ends[p.bin] <= LIMIT);
                assert_eq!(positions[p.index].replace((p.bin, p.offset)), None);
            }
            let positions: Vec<_> = positions.into_iter().map(Option::unwrap).collect();
            assert_eq!(positions[0], (0, 0));
            let mut far = 0;
            let mut calls = 0;
            for (i, obj) in objects.iter().enumerate() {
                for r in &obj.segments[0].relocs {
                    let j = target_index(&r.symbol);
                    far += usize::from(positions[i].0 != positions[j].0);
                    calls += 1;
                }
            }
            Self {
                ends,
                positions,
                far,
                calls,
            }
        }

        fn bytes(&self, alignment: usize) -> usize {
            self.ends
                .iter()
                .map(|v| v.next_multiple_of(alignment))
                .sum()
        }
    }

    fn target_index(name: &str) -> usize {
        if name == "_start" {
            0
        } else {
            name[1..].parse().unwrap()
        }
    }

    fn word(data: &[u8], p: usize) -> u16 {
        u16::from_le_bytes([data[p], data[p + 1]])
    }

    /// Decode the linked call sites independently of the placement code.
    /// Verify both the address in the instruction and the loader fixup at
    /// each far call. Repeated calls and self edges are counted separately.
    fn check_linked_graph(input: &[ParsedObject], layout: &Layout, image: Image) {
        use crate::win16_ne::{NE_RELOC_PTR32, NE_TARGET_INTERNALREF, NeRelocTarget};
        let mut fixups = HashMap::new();
        let mut segments = Vec::new();
        let mut paragraphs = Vec::new();
        let mut next = 0;
        for &end in &layout.ends {
            paragraphs.push(next);
            next += end.div_ceil(16);
        }
        let (bins, relaxed, relocations) = if image == Image::Mz {
            let (mz, stats) = link_objects(
                input,
                &LinkOptions {
                    icf: IcfMode::None,
                    ..LinkOptions::default()
                },
            )
            .unwrap();
            assert_eq!(stats.code_bytes, layout.bytes(16));
            assert_eq!((word(&mz, 20), word(&mz, 22)), (0, 0));
            let base = usize::from(word(&mz, 8)) * 16;
            for (&para, &end) in paragraphs.iter().zip(&layout.ends) {
                let start = base + para * 16;
                segments.push(mz[start..start + end].to_vec());
            }
            for k in 0..usize::from(word(&mz, 6)) {
                let entry = usize::from(word(&mz, 24)) + 4 * k;
                let off = usize::from(word(&mz, entry));
                let para = usize::from(word(&mz, entry + 2));
                let bin = paragraphs.binary_search(&para).unwrap();
                let dst = usize::from(word(&segments[bin], off));
                let target = paragraphs.binary_search(&dst).unwrap();
                let loc = (target, usize::from(word(&segments[bin], off - 2)));
                assert_eq!(fixups.insert((bin, off - 2), loc), None);
            }
            (stats.code_segments, stats.relaxed_calls, stats.reloc_count)
        } else {
            let mut def = String::from(
                "LIBRARY GRAPHS\nEXETYPE WINDOWS\nCODE PRELOAD FIXED\nDATA NONE\nEXPORTS\n",
            );
            for (i, obj) in input.iter().enumerate() {
                def.push_str(&format!(" {} @{}\n", obj.source_name, i + 1));
            }
            let (ne, stats) = link_ne_objects(
                input,
                &parse_def(&def).unwrap(),
                &[],
                &NeLinkOptions {
                    gc: false,
                    icf: IcfMode::None,
                    show_stats: false,
                },
            )
            .unwrap();
            let parsed = NeFile::parse(&ne).unwrap();
            for (i, &(bin, offset)) in layout.positions.iter().enumerate() {
                let entry = parsed.find_export_ordinal((i + 1) as u16).unwrap();
                assert_eq!(
                    (usize::from(entry.seg_num) - 1, usize::from(entry.offset)),
                    (bin, offset)
                );
            }
            for (bin, seg) in parsed
                .segments
                .into_iter()
                .take(stats.code_segments)
                .enumerate()
            {
                for r in seg.relocs {
                    assert_eq!(
                        (r.source_type, r.flags),
                        (NE_RELOC_PTR32, NE_TARGET_INTERNALREF)
                    );
                    let NeRelocTarget::InternalRef { seg_num, offset } = r.target else {
                        panic!("expected internal call")
                    };
                    let source = (bin, usize::from(r.source_offset));
                    let dst = (usize::from(seg_num) - 1, usize::from(offset));
                    assert_eq!(fixups.insert(source, dst), None);
                }
                segments.push(seg.data);
            }
            (stats.code_segments, stats.relaxed_calls, stats.reloc_count)
        };
        assert_eq!(
            (bins, relaxed, relocations),
            (layout.ends.len(), layout.calls - layout.far, layout.far)
        );
        for (i, obj) in input.iter().enumerate() {
            let (bin, start) = layout.positions[i];
            let segment = &segments[bin];
            let src = &obj.segments[0];
            let end = start + src.length;
            let body = src.relocs.len() * 5;
            assert_eq!(&segment[start + body..end], &src.data[body..]);
            for r in &src.relocs {
                let at = start + r.offset;
                let (to, offset) = layout.positions[target_index(&r.symbol)];
                if bin == to {
                    assert_eq!(&segment[at - 1..at + 2], &[0x90, 0x0e, 0xe8]);
                    let dest = ((at + 4) as u16).wrapping_add(word(segment, at + 2));
                    assert_eq!(usize::from(dest), offset);
                } else {
                    assert_eq!(segment[at - 1], 0x9a);
                    assert_eq!(fixups.remove(&(bin, at)), Some((to, offset)));
                }
            }
        }
        assert!(fixups.is_empty());
    }

    fn check_layouts(objects: &[ParsedObject], totals: &mut (usize, usize, usize)) {
        let refs: Vec<_> = objects.iter().collect();
        for image in [Image::Mz, Image::Ne] {
            let read = |opt| Layout::read(objects, &place_code(&refs, image, opt));
            let before = read(false);
            let after = read(true);
            assert_eq!(after, read(true));
            assert_eq!(after.calls, before.calls);
            assert!(after.ends.len() <= before.ends.len());
            assert!(after.bytes(1) <= before.bytes(1));
            assert!(after.bytes(16) <= before.bytes(16));
            assert!(after.far <= before.far);
            check_linked_graph(objects, &after, image);
            totals.0 += after.calls;
            totals.1 += before.far;
            totals.2 += after.far;
        }
    }

    #[test]
    fn independent_call_graphs_preserve_budgets_and_every_linked_target() {
        for family in [
            "chain",
            "tree",
            "hub",
            "ring",
            "layers",
            "disconnected",
            "random",
        ] {
            let mut totals = (0, 0, 0);
            for sizes in 0..3 {
                for step in [1, 7, 19] {
                    let objects = graph_case(family, sizes, step);
                    check_layouts(&objects, &mut totals);
                }
            }
            eprintln!(
                "layout {family}: {} calls, {} -> {} far",
                totals.0, totals.1, totals.2
            );
        }
    }

    #[test]
    fn generated_layouts_are_deterministic_bounded_and_disjoint() {
        let mut totals = (0, 0, 0);
        let mut seed = 3453u32;
        let mut next = |bound| {
            seed = seed.wrapping_mul(1664525).wrapping_add(1013904223);
            ((seed >> 8) as usize) % bound
        };
        for _ in 0..128 {
            let n = 8 + next(42);
            let input: Vec<_> = (0..n)
                .map(|i| {
                    let targets: Vec<_> = (0..next(12)).map(|_| next(n)).collect();
                    atom(i, 70 + next(16_000), 1 << next(8), &targets)
                })
                .collect();
            check_layouts(&input, &mut totals);
        }
        eprintln!(
            "layout generated: {} calls, {} -> {} far",
            totals.0, totals.1, totals.2
        );
    }

    #[test]
    fn weighted_calls_to_shared_functions_keep_every_relocation() {
        let mut state = 0xb81e_a367u32;
        let mut next = |n| {
            state ^= state << 13;
            state ^= state >> 17;
            state ^= state << 5;
            state as usize % n
        };
        let mut totals = (0, 0, 0);
        for _ in 0..64 {
            let n = 24 + next(32);
            let hubs = [next(n), next(n), next(n)];
            let input: Vec<_> = (0..n)
                .map(|i| {
                    let mut calls = vec![hubs[next(hubs.len())]; 1 + next(8)];
                    for _ in 0..next(8) {
                        calls.push(next(n));
                    }
                    let size = if next(5) == 0 {
                        8_000 + next(8_000)
                    } else {
                        160 + next(3100)
                    };
                    atom(i, size, 1 << next(9), &calls)
                })
                .collect();
            check_layouts(&input, &mut totals);
        }
        eprintln!(
            "layout shared: {} calls, {} -> {} far",
            totals.0, totals.1, totals.2
        );
    }
}
