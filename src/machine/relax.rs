//! Relax recorded local branches in a fixed sequence of opaque byte ranges.
//!
//! No variable alignment or segment wrapping is assumed for short encodings.
//! A short forward jump can span at most 127 bytes. A backward jump can
//! span 126 bytes before its own start. Every surviving branch occupies at
//! least two bytes, so at most 63 other branches on either side can be
//! affected by widening one jump. Each widens at most once.
//!
//! The least-width claim is for this order and the templates left by the
//! inversion and fallthrough passes. See Rust16Formal.Relaxation.

use super::Reloc;

/// The placeholder payload is opaque. Widths and offsets identify the
/// bytes owned by this entry and the symbolic target is authoritative.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BranchEntry {
    pub start: usize,
    pub end: usize,
    pub target_label: usize,
    /// None for JMP or CALL, otherwise the short condition opcode.
    pub condition: Option<u8>,
    /// False for a fixed-width E8 near CALL.
    pub relaxable: bool,
}

#[derive(Clone, Copy)]
struct Jump {
    start: usize,
    end: usize,
    target: usize,
    condition: Option<u8>,
    len: usize,
    call: bool,
}

impl Jump {
    fn wide(self, cpu: u16) -> usize {
        match self.condition {
            None => 3,
            Some(_) if cpu >= 386 => 4,
            Some(_) => 5,
        }
    }
}

fn remap(pos: usize, reductions: &[(usize, usize)]) -> usize {
    let i = reductions.partition_point(|&(end, _)| end <= pos);
    pos - if i == 0 { 0 } else { reductions[i - 1].1 }
}

fn prefix(jumps: &[Jump], reductions: &mut Vec<(usize, usize)>) {
    reductions.clear();
    let mut removed = 0;
    for j in jumps {
        removed += j.end - j.start - j.len;
        reductions.push((j.end, removed));
    }
}

/// Decide elisions right to left. Only an uninterrupted run of already
/// elided instructions can collapse the interval to a forward target.
/// A backward edge to its own start (possibly through earlier elisions)
/// is a loop and must remain a jump.
fn elide(jumps: &mut [Jump]) {
    let mut run = (usize::MAX, 0);
    for j in jumps.iter_mut().rev() {
        let until = if run.0 == j.end { run.1 } else { j.end };
        if j.len == 2 && (j.end..=until).contains(&j.target) {
            j.len = 0;
            run = (j.start, until);
        } else {
            run = (usize::MAX, 0);
        }
    }
}

/// Start at the lower bound, then widen only on evidence which already
/// rules out the short form. Starting from all-wide can strand two jumps
/// that would fit if both were short. Carry remaining displacement slack
/// only for jumps that could overflow, even under the original widths.
fn widen(jumps: &mut [Jump], reductions: &[(usize, usize)], cpu: u16) -> bool {
    let mut candidates = Vec::new();
    let mut pending = Vec::new();
    for (i, j) in jumps.iter_mut().enumerate() {
        if j.len != 2 {
            continue;
        }
        let forward = j.target >= j.end;
        if (forward && j.target - j.end <= 127) || (!forward && j.start + 2 - j.target <= 128) {
            continue;
        }
        let end = j.end - reductions[i].1;
        let target = remap(j.target, reductions);
        let slack = if forward {
            127usize.checked_sub(target - end)
        } else {
            128usize.checked_sub(end - target)
        };
        if let Some(room) = slack {
            candidates.push((i, room));
        } else {
            j.len = j.wide(cpu);
            pending.push((i, candidates.len()));
        }
    }
    if pending.is_empty() {
        return false;
    }
    while let Some((i, rank)) = pending.pop() {
        let expanded = jumps[i];
        // Use ends in the all-short layout. A crossing forward jump
        // includes the expanded item. A crossing backward jump covers
        // that item AND its own two bytes, giving 128 - 2 = 126.
        let end = |j: usize| reductions[j].0 - reductions[j].1;
        let mut lo = rank;
        while lo > 0 && end(i) - end(candidates[lo - 1].0) <= 127 {
            lo -= 1;
        }
        let mut hi = rank;
        while hi < candidates.len() && end(candidates[hi].0) - end(i) <= 126 {
            hi += 1;
        }
        for (offset, (candidate, room)) in candidates[lo..hi].iter_mut().enumerate() {
            let k = *candidate;
            let j = &mut jumps[k];
            if j.len != 2 {
                continue;
            }
            let crosses = if k < i {
                j.target >= expanded.end
            } else {
                j.target <= expanded.start
            };
            if !crosses {
                continue;
            }
            if let Some(next) = room.checked_sub(expanded.len - 2) {
                *room = next;
            } else {
                j.len = j.wide(cpu);
                pending.push((k, lo + offset));
            }
        }
    }
    true
}

/// Validate all symbolic locations before rewriting. Even a partial overlap
/// of a relocation with a placeholder must be rejected.
fn check_metadata(
    bytes: &[u8],
    branches: &[BranchEntry],
    labels: &[usize],
    calls: &[(usize, String)],
    relocs: &[Reloc],
) -> Result<(), String> {
    if labels.last().is_some_and(|&at| at > bytes.len()) {
        return Err("label outside local code".into());
    }
    let mut prev = 0;
    let mut next_label = 0;
    for b in branches {
        let width = if b.condition.is_some() { 5 } else { 3 };
        if b.start < prev
            || b.end > bytes.len()
            || b.end.checked_sub(b.start) != Some(width)
            || b.condition.is_some_and(|cc| !(0x70..=0x7f).contains(&cc))
            || (!b.relaxable && (b.condition.is_some() || bytes[b.start] != 0xe8))
        {
            return Err(format!("invalid local branch at {}", b.start));
        }
        while next_label < labels.len() && labels[next_label] <= b.start {
            next_label += 1;
        }
        if next_label < labels.len() && labels[next_label] < b.end {
            return Err(format!("label inside local branch at {}", b.start));
        }
        prev = b.end;
    }
    let check = |pos: usize, width: usize| -> Result<(), String> {
        let i = branches.partition_point(|b| b.end <= pos);
        let limit = branches.get(i).map_or(bytes.len(), |b| b.start);
        if pos.checked_add(width).is_none_or(|end| end > limit) {
            return Err(format!("invalid external fixup range at {pos}"));
        }
        Ok(())
    };
    for (pos, _) in calls {
        // The preceding CALL opcode must also survive the splice.
        let op = pos.checked_sub(1).ok_or("missing far-call opcode")?;
        check(op, 5)?;
    }
    for r in relocs {
        check(r.offset, r.kind.width())?;
    }
    Ok(())
}

/// Resolve and relax local branches, leaving labels and fixups untouched
/// on every error. Apart from a protected middle entry, a conditional
/// skip over an unconditional jump can be expressed with one inverse Jcc.
pub fn shorten_branches_and_invert(
    bytes: &mut Vec<u8>,
    label_offs: &mut [usize],
    branches: &[BranchEntry],
    publics: &mut [(String, usize)],
    calls: &mut [(usize, String)],
    relocs: &mut [Reloc],
    cpu: u16,
) -> Result<(), String> {
    if branches.is_empty() {
        return Ok(());
    }
    let mut labels = Vec::with_capacity(label_offs.len() + publics.len());
    labels.extend_from_slice(label_offs);
    labels.extend(publics.iter().map(|&(_, off)| off));
    labels.sort_unstable();
    labels.dedup();
    check_metadata(bytes, branches, &labels, calls, relocs)?;
    let target = |b: BranchEntry| {
        label_offs
            .get(b.target_label)
            .copied()
            .ok_or_else(|| format!("unknown branch target label {}", b.target_label))
    };
    let mut jumps = Vec::with_capacity(branches.len());
    let mut iter = branches.iter().copied().peekable();
    while let Some(b) = iter.next() {
        let mut j = Jump {
            start: b.start,
            end: b.end,
            target: target(b)?,
            condition: b.condition,
            call: !b.relaxable,
            len: if b.relaxable { 2 } else { 3 },
        };
        if let Some(cc) = j.condition
            && let Some(&next) = iter.peek()
            && next.relaxable
            && next.condition.is_none()
            && next.start == j.end
            && j.target == next.end
            && labels.binary_search(&j.end).is_err()
        {
            j.condition = Some(cc ^ 1);
            j.target = target(next)?;
            j.end = next.end;
            iter.next();
        }
        jumps.push(j);
    }
    elide(&mut jumps);
    let mut reductions = Vec::with_capacity(jumps.len());
    prefix(&jumps, &mut reductions);
    if widen(&mut jumps, &reductions, cpu) {
        prefix(&jumps, &mut reductions);
    }

    let map = |pos| remap(pos, &reductions);
    let mut out = Vec::with_capacity(map(bytes.len()));
    let mut prev = 0;
    for j in jumps {
        out.extend_from_slice(&bytes[prev..j.start]);
        let dest = map(j.target);
        let delta = dest as isize - (out.len() + j.len) as isize;
        match j.len {
            0 if delta == 0 && j.target >= j.end => {}
            2 => {
                let d = i8::try_from(delta).map_err(|_| format!("rel8 overflow at {}", j.start))?;
                out.extend_from_slice(&[j.condition.unwrap_or(0xeb), d as u8]);
            }
            3..=5 => {
                match (j.len, j.condition) {
                    (3, None) => out.push(if j.call { 0xe8 } else { 0xe9 }),
                    (4, Some(cc)) if cpu >= 386 => {
                        out.extend_from_slice(&[0x0f, 0x80 | (cc & 0xf)])
                    }
                    (5, Some(cc)) => out.extend_from_slice(&[cc ^ 1, 3, 0xe9]),
                    _ => return Err("bad wide branch form".into()),
                }
                out.extend_from_slice(&(delta as u16).to_le_bytes());
            }
            _ => return Err(format!("invalid branch layout at {}", j.start)),
        }
        prev = j.end;
    }
    out.extend_from_slice(&bytes[prev..]);
    *bytes = out;
    for off in label_offs {
        *off = map(*off);
    }
    for (_, off) in publics {
        *off = map(*off);
    }
    for (off, _) in calls {
        *off = map(*off);
    }
    for r in relocs {
        r.offset = map(r.offset);
    }
    Ok(())
}
