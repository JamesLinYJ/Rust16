//! Allocate physical storage by interference at MIR instruction boundaries.
//!
//! A point belongs to every value needed on either side of an operation, and
//! to its destination even when the result is never read. This deliberately
//! forbids assigning an input and a different output to the same location.
//! The order of points only affects compression, never interference.

use std::cmp::Reverse;
use std::collections::BinaryHeap;
use std::ops::Range;

#[path = "registers.rs"]
mod registers;
pub use registers::Promotion;

/// Iterate only set bits, without a per-local scan.
pub fn members(bits: &[u64]) -> impl Iterator<Item = usize> + '_ {
    bits.iter().enumerate().flat_map(|(word, &mask)| {
        std::iter::successors((mask != 0).then_some(mask), |&v| {
            let rest = v & (v - 1);
            (rest != 0).then_some(rest)
        })
        .map(move |v| word * 64 + v.trailing_zeros() as usize)
    })
}

pub struct Lifetimes {
    ranges: Vec<Vec<Range<usize>>>,
    // One occupied-colors mask per point, independent of the local count.
    occupied: Vec<u64>,
}

impl Lifetimes {
    pub fn new(locals: usize) -> Self {
        Self {
            ranges: vec![Vec::new(); locals],
            occupied: Vec::new(),
        }
    }

    pub fn record(&mut self, locals: impl IntoIterator<Item = usize>) {
        let point = self.occupied.len();
        self.occupied.push(0);
        for local in locals {
            let runs = &mut self.ranges[local];
            match runs.last_mut() {
                Some(last) if last.end >= point => last.end = point + 1,
                _ => runs.push(point..point + 1),
            }
        }
    }

    /// Reserve the lowest-numbered allowed color free at *every* point, or
    /// leave storage unchanged. A local with no recorded accesses is never
    /// assigned to an overlapping location by default.
    pub fn assign(&mut self, local: usize, mut allowed: u64) -> Option<usize> {
        let runs = &self.ranges[local];
        if runs.is_empty() || allowed == 0 {
            return None;
        }
        for run in runs {
            for &mask in &self.occupied[run.clone()] {
                allowed &= !mask;
                if allowed == 0 {
                    return None;
                }
            }
        }
        let color = allowed.trailing_zeros() as usize;
        for run in runs {
            for mask in &mut self.occupied[run.clone()] {
                *mask |= 1u64 << color;
            }
        }
        Some(color)
    }

    /// Assign within one rounded size class. The priority order makes the
    /// hottest member of each group its storage owner. Empty lifetimes retain
    /// a dedicated slot and are excluded from both pressure counts.
    pub fn share_slots(&mut self, locals: &[usize], leader: &mut [usize]) {
        self.occupied.fill(0);
        let mut owner = [None; 64];
        let mut slots = 0;
        for &local in locals {
            if self.ranges[local].is_empty() {
                continue;
            }
            let root = self
                .assign(local, u64::MAX)
                .map(|color| *owner[color].get_or_insert(local))
                .unwrap_or(local);
            leader[local] = root;
            slots += usize::from(local == root);
        }
        // The fast bitset path can exploit holes. Skip the sweep when this
        // assignment already meets a lower bound on the real interference.
        if slots <= 1
            || (slots <= 64
                && self
                    .occupied
                    .iter()
                    .any(|m| m.count_ones() as usize == slots))
        {
            return;
        }
        if let Some(plan) = self.interval_plan(locals, slots)
            && let Some(owners) = self.checked_owners(locals, slots, &plan)
        {
            for &(rank, color) in &plan.assignments {
                leader[locals[rank]] = locals[owners[color]];
            }
        }
    }

    // Color [first.start, last.end) in start order. A new color is needed
    // exactly when every previous color intersects the new start. Keep that
    // point as a lower-bound witness. No word-size limit on the color count.
    fn interval_plan(&self, locals: &[usize], limit: usize) -> Option<SlotPlan> {
        let mut order: Vec<_> = locals
            .iter()
            .enumerate()
            .filter_map(|(rank, &id)| {
                let runs = &self.ranges[id];
                Some((runs.first()?.start, rank, runs.last()?.end))
            })
            .collect();
        order.sort_unstable();
        let mut busy = BinaryHeap::new();
        let mut free = BinaryHeap::new();
        let mut plan = SlotPlan {
            assignments: Vec::with_capacity(order.len()),
            slots: 0,
            peak: 0,
        };
        for (start, rank, end) in order {
            while let Some(&Reverse((finish, slot))) = busy.peek() {
                if finish > start {
                    break;
                }
                busy.pop();
                free.push(Reverse(slot));
            }
            let color = if let Some(Reverse(slot)) = free.pop() {
                slot
            } else {
                plan.slots += 1;
                if plan.slots >= limit {
                    return None;
                }
                plan.peak = start;
                plan.slots - 1
            };
            busy.push(Reverse((end, color)));
            plan.assignments.push((rank, color));
        }
        Some(plan)
    }

    // Validation does not depend on the heaps, order construction or their
    // tie-breaking. Check coverage, separation and the lower bound from the
    // original ranges before changing even one leader. For lifetimes with
    // holes this certifies optimality only for the conservative envelopes.
    fn checked_owners(
        &self,
        locals: &[usize],
        limit: usize,
        plan: &SlotPlan,
    ) -> Option<Vec<usize>> {
        if plan.slots == 0 || plan.slots >= limit || plan.slots > locals.len() {
            return None;
        }
        let mut seen = vec![false; locals.len()];
        let mut owners = vec![usize::MAX; plan.slots];
        let mut frontier = vec![0; plan.slots];
        let mut pressure = 0;
        for &(rank, color) in &plan.assignments {
            if color >= plan.slots || std::mem::replace(seen.get_mut(rank)?, true) {
                return None;
            }
            let runs = &self.ranges[locals[rank]];
            let start = runs.first()?.start;
            let end = runs.last()?.end;
            if start < frontier[color] || start >= end {
                return None;
            }
            pressure += usize::from(start <= plan.peak && plan.peak < end);
            frontier[color] = end;
            owners[color] = owners[color].min(rank);
        }
        if pressure != plan.slots
            || owners.contains(&usize::MAX)
            || locals
                .iter()
                .enumerate()
                .any(|(rank, &id)| !seen[rank] && !self.ranges[id].is_empty())
        {
            return None;
        }
        Some(owners)
    }
}

struct SlotPlan {
    assignments: Vec<(usize, usize)>, // (priority rank, color)
    slots: usize,
    peak: usize,
}

/// The existing layout puts ordinary slots of at most four bytes first.
/// Keep that layout on ties, including the order of large and over-aligned
/// objects. Change only which *whole* small slots fit at BP-128 or closer.
/// The cost model counts weighted MIR uses, not hardware cycles.
pub fn improve_frame(
    frame_bytes: usize,
    slots: &mut [(usize, u64, u16)],
    leader: &[usize],
    uses: &[u32],
) {
    let capacity = 128usize.saturating_sub(frame_bytes) / 2;
    let n = slots.partition_point(|&(_, size, align)| align <= 2 && size <= 4);
    if capacity == 0 || n <= capacity / 2 {
        return;
    }
    let small = &mut slots[..n];
    let words = |bytes: u64| if bytes <= 2 { 1 } else { 2 };
    if small.iter().map(|s| words(s.1)).sum::<usize>() <= capacity {
        return;
    }

    // A u32 MIR-local index and a u32 weight imply the *total* fits u64.
    // Count all occupants, including coalesced locals whose own slots vanished.
    let mut heat = vec![0u64; leader.len()];
    for (&root, &freq) in leader.iter().zip(uses) {
        heat[root] += u64::from(freq);
    }
    let mut used = 0;
    let mut old = 0;
    let mut by_cost = [Vec::new(), Vec::new()];
    for &(id, size, _) in small.iter() {
        let cost = words(size);
        used += cost;
        if used <= capacity {
            old += heat[id];
        }
        by_cost[cost - 1].push(id);
    }
    let mut prefix = [vec![0], vec![0]];
    for (k, ids) in by_cost.iter_mut().enumerate() {
        ids.sort_by_key(|&id| Reverse(heat[id]));
        for &id in ids.iter().take(capacity / (k + 1)) {
            let sum = prefix[k].last().copied().unwrap() + heat[id];
            prefix[k].push(sum);
        }
    }
    // For each feasible number of two-word slots, the remaining space
    // should go to the highest-ranked one-word slots. At most 33 splits.
    let mut best = old;
    let mut take = [0; 2];
    for (two, &score) in prefix[1].iter().enumerate() {
        let one = (capacity - 2 * two).min(prefix[0].len() - 1);
        let total = score + prefix[0][one];
        if total > best {
            best = total;
            take = [one, two];
        }
    }
    if best > old {
        let mut selected = vec![false; leader.len()];
        for (ids, count) in by_cost.into_iter().zip(take) {
            for &id in &ids[..count] {
                selected[id] = true;
            }
        }
        // Stable partition: a permutation of ordinary, word-padded slots
        // preserves all following offsets and the exact frame byte count.
        small.sort_by_key(|&(id, _, _)| !selected[id]);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reject_invalid_slot_certificates_before_installing_aliases() {
        let mut live = Lifetimes::new(5);
        live.record([0, 1]);
        live.record([1, 2]);
        live.record([3]);
        let locals = [3, 2, 1, 0, 4];
        let mut plan = live.interval_plan(&locals, 3).unwrap();
        assert_eq!(live.checked_owners(&locals, 3, &plan), Some(vec![0, 1]));
        assert!(live.checked_owners(&locals, 2, &plan).is_none());
        plan.peak = 2;
        assert!(live.checked_owners(&locals, 3, &plan).is_none());
        plan.peak = 1;
        let old = plan.assignments[1];
        for bad in [(3, 0), (3, 7), (2, 0), (4, 1), (5, 1)] {
            plan.assignments[1] = bad;
            assert!(live.checked_owners(&locals, 3, &plan).is_none());
        }
        plan.assignments[1] = old;
        plan.assignments.pop();
        assert!(live.checked_owners(&locals, 3, &plan).is_none());
    }
}
