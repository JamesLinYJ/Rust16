//! Profit-maximizing DI/SI assignments for contiguous lifetimes.
//! The initial coloring handles disjoint runs. Freeze those assignments
//! for both the joint and linear-space interval optimizers.

use super::Lifetimes;
use std::cmp::Reverse;
use std::ops::Range;

/// Candidate benefits include prologue loads and live-across-call saves.
/// A zero SI score excludes that register, e.g. for frequent index scaling.
#[derive(Clone, Copy)]
pub struct Promotion {
    pub local: usize,
    pub di: u64,
    pub si: u64,
    pub uses: u32,
}

impl Promotion {
    fn score(self, reg: u8, speed: bool) -> Merit {
        let net = if reg == 7 { self.di } else { self.si };
        if speed {
            Merit(self.uses.into(), net)
        } else {
            Merit(net, self.uses.into())
        }
    }

    fn allows(self, reg: u8) -> bool {
        reg == 7 || self.si != 0
    }
}

#[derive(Clone, Copy, Default, PartialEq, Eq, PartialOrd, Ord)]
struct Merit(u64, u64);

impl Merit {
    fn plus(self, other: Self) -> Option<Self> {
        Some(Self(
            self.0.checked_add(other.0)?,
            self.1.checked_add(other.1)?,
        ))
    }

    // The priority is target-dependent, but changes must pay their way
    // in both dimensions. This is a gain model, not a cycle prediction.
    fn improves(self, old: Self) -> bool {
        self.0 >= old.0 && self.1 >= old.1 && self != old
    }
}

// Both registers in one solve. Jobs are nonempty single runs in start
// order. A register is free at the first start >= the previous end. If
// both registers are busy, skip to the first release; states with two
// busy registers never need storage.
struct Offer {
    local: usize,
    start: usize,
    end: usize,
    release: usize,
    gain: [Option<Merit>; 2],
}

impl Offer {
    fn order(jobs: &mut [Self]) {
        jobs.sort_unstable_by_key(|j| (j.start, j.end, j.local));
        for i in 0..jobs.len() {
            let end = jobs[i].end;
            jobs[i].release = jobs.partition_point(|j| j.start < end);
        }
    }
}

struct Column {
    first: usize,
    offset: usize,
}

// Per-function cap on additional prices. The linear-space single-register
// sweeps handle large sets with many distinct overlapping release times.
const PAIR_BYTES: usize = 2 * 1024 * 1024;

struct Prices {
    idle: Vec<Merit>,
    columns: Vec<Column>,
    busy: Vec<[Merit; 2]>,
}

impl Prices {
    fn build(jobs: &[Offer]) -> Option<Self> {
        let n = jobs.len();
        let mut columns: Vec<_> = (0..=n).map(|first| Column { first, offset: 0 }).collect();
        for (i, job) in jobs.iter().enumerate() {
            let c = columns.get_mut(job.release)?;
            c.first = c.first.min(i);
        }
        let mut cells = 0usize;
        for (until, c) in columns.iter_mut().enumerate() {
            c.offset = cells;
            cells = cells.checked_add(until.saturating_sub(c.first + 1))?;
        }
        if cells > PAIR_BYTES / std::mem::size_of::<[Merit; 2]>() {
            return None;
        }
        let mut prices = Self {
            idle: vec![Merit::default(); n + 1],
            columns,
            busy: vec![[Merit::default(); 2]; cells],
        };
        let mut active = Vec::new();
        for i in (0..n).rev() {
            prices.idle[i] = prices.best(i, [0, 0], &jobs[i])?.0;
            active.push(i + 1);
            active.retain(|&d| prices.columns[d].first < i);
            for &d in &active {
                let row = prices.columns[d].offset + (d - 1 - i);
                prices.busy[row] = [
                    prices.best(i, [d, 0], &jobs[i])?.0,
                    prices.best(i, [0, d], &jobs[i])?.0,
                ];
            }
        }
        Some(prices)
    }

    fn price(&self, i: usize, free: [usize; 2]) -> Option<Merit> {
        let t = i.max(free[0].min(free[1]));
        for (reg, &d) in free.iter().enumerate() {
            if d > t {
                let col = self.columns.get(d)?;
                if col.first >= t {
                    return None;
                }
                return Some(self.busy.get(col.offset + (d - 1 - t))?[reg]);
            }
        }
        self.idle.get(t).copied()
    }

    fn best(&self, i: usize, free: [usize; 2], job: &Offer) -> Option<(Merit, Option<usize>)> {
        let mut best = (self.price(i + 1, free)?, None);
        for r in 0..2 {
            if free[r] <= i
                && let Some(gain) = job.gain[r]
            {
                let mut next = free;
                next[r] = job.release;
                let score = gain.plus(self.price(i + 1, next)?)?;
                if score > best.0 {
                    best = (score, Some(r));
                }
            }
        }
        Some(best)
    }

    // Verify lower bounds on all outgoing edges, independent of the reverse
    // sweep's active list. This is pairCover in Rust16Formal.Storage.
    fn covers(&self, i: usize, [d, s]: [usize; 2], job: &Offer) -> Option<()> {
        let bound = self.price(i, [d, s])?;
        if bound < self.price(i + 1, [d, s])? {
            return None;
        }
        if d <= i
            && let Some(g) = job.gain[0]
            && bound < g.plus(self.price(i + 1, [job.release, s])?)?
        {
            return None;
        }
        if s <= i
            && let Some(g) = job.gain[1]
            && bound < g.plus(self.price(i + 1, [d, job.release])?)?
        {
            return None;
        }
        Some(())
    }

    fn certify(&self, jobs: &[Offer], chosen: &[Option<usize>]) -> Option<()> {
        let n = jobs.len();
        if !jobs.is_sorted_by_key(|j| j.start) || chosen.len() != n || self.columns.len() != n + 1 {
            return None;
        }
        let mut frontier = [0, 0];
        let mut realized = Merit::default();
        for (i, job) in jobs.iter().enumerate() {
            // Validate the partition boundary, including tied starts.
            let d = job.release;
            if job.start >= job.end
                || d <= i
                || d > n
                || self.columns[d].first > i
                || jobs[d - 1].start >= job.end
                || (d < n && jobs[d].start < job.end)
            {
                return None;
            }
            self.covers(i, [0, 0], job)?;
            if let Some(r) = chosen[i] {
                if r >= 2 || frontier[r] > job.start {
                    return None;
                }
                frontier[r] = job.end;
                realized = realized.plus(job.gain[r]?)?;
            }
        }
        for (d, c) in self.columns.iter().enumerate() {
            for (i, job) in jobs.iter().enumerate().take(d).skip(c.first + 1) {
                self.covers(i, [d, 0], job)?;
                self.covers(i, [0, d], job)?;
            }
        }
        (realized == self.price(0, [0, 0])?).then_some(())
    }

    fn reconstruct(&self, jobs: &[Offer]) -> Option<Vec<Option<usize>>> {
        let mut chosen = Vec::with_capacity(jobs.len());
        let mut free = [0, 0];
        for (i, job) in jobs.iter().enumerate() {
            let (_, take) = self.best(i, free, job)?;
            if let Some(r) = take {
                free[r] = job.release;
            }
            chosen.push(take);
        }
        self.certify(jobs, &chosen)?;
        Some(chosen)
    }
}

fn conflicts(busy: &[Range<usize>], start: usize, end: usize) -> bool {
    let pos = busy.partition_point(|r| r.end <= start);
    busy.get(pos).is_some_and(|r| r.start < end)
}

struct Job {
    local: usize,
    start: usize,
    end: usize,
    gain: Merit,
}

struct Schedule {
    price: Vec<Merit>,
    chosen: Vec<usize>,
}

impl Schedule {
    // Weighted interval scheduling in O(k log k) time and O(k) space.
    fn solve(jobs: &[Job]) -> Option<Self> {
        let mut price = Vec::with_capacity(jobs.len() + 1);
        price.push(Merit::default());
        let mut previous = Vec::with_capacity(jobs.len());
        for (i, job) in jobs.iter().enumerate() {
            let prefix = jobs[..i].partition_point(|j| j.end <= job.start);
            price.push(price[i].max(price[prefix].plus(job.gain)?));
            previous.push(prefix);
        }
        let mut chosen = Vec::new();
        let mut end = jobs.len();
        while end > 0 {
            let i = end - 1;
            if price[i] < price[end] {
                chosen.push(i);
                end = previous[i];
            } else {
                end = i;
            }
        }
        Some(Self { price, chosen })
    }

    // Recheck the reconstruction and a dual upper bound independently of
    // the predecessor table. P(t) is the best value through all jobs ending
    // by t. Nondecreasing P and P(start) + gain <= P(end) telescope along
    // *any* disjoint subset, so a schedule attaining the bound is optimal.
    fn certified(&self, jobs: &[Job], old: Merit) -> Option<()> {
        let best = *self.price.last()?;
        if !best.improves(old)
            || self.price.len() != jobs.len() + 1
            || self.price[0] != Merit::default()
            || !self.price.is_sorted()
            || !jobs.is_sorted_by_key(|j| j.end)
        {
            return None;
        }
        let value = |t| self.price[jobs.partition_point(|j| j.end <= t)];
        for j in jobs {
            if j.start >= j.end || value(j.start).plus(j.gain)? > value(j.end) {
                return None;
            }
        }
        let mut total = Merit::default();
        let mut before = usize::MAX;
        for &index in &self.chosen {
            let j = jobs.get(index)?;
            if j.end > before {
                return None;
            }
            before = j.start;
            total = total.plus(j.gain)?;
        }
        (total == best).then_some(())
    }
}

impl Lifetimes {
    /// Preserve the hole-aware greedy result on ties. If the joint optimum
    /// trades one objective for the other or needs too many prices, try two
    /// one-register optimizations. No scratch mask is consulted on return.
    pub fn promote(&mut self, choices: &mut [Promotion], regs: &mut [Option<u8>], speed: bool) {
        choices.sort_unstable_by_key(|p| (Reverse(p.score(7, speed)), p.local));
        let mut opportunity = false;
        for &p in choices.iter() {
            if let Some(color) = self.assign(p.local, if p.si > 0 { 3 } else { 1 }) {
                regs[p.local] = Some(7 - color as u8);
                opportunity |= color == 1 && p.si < p.di && self.ranges[p.local].len() == 1;
            } else {
                opportunity |= self.ranges[p.local].len() == 1;
            }
        }
        if opportunity && self.improve_pair(choices, regs, speed).is_none() {
            for reg in [7, 6] {
                let _ = self.improve_register(choices, regs, speed, reg);
            }
        }
    }

    // Freeze the fragmented residents, but allow all contiguous candidates
    // to switch registers, leave the frame or return to a stack location.
    fn improve_pair(
        &self,
        choices: &[Promotion],
        regs: &mut [Option<u8>],
        speed: bool,
    ) -> Option<()> {
        let mut fixed = [Vec::new(), Vec::new()];
        let mut jobs = Vec::new();
        let mut old = Merit::default();
        for &p in choices {
            let runs = &self.ranges[p.local];
            if let [interval] = &runs[..] {
                if let Some(r) = regs[p.local] {
                    old = old.plus(p.score(r, speed))?;
                }
                jobs.push(Offer {
                    local: p.local,
                    start: interval.start,
                    end: interval.end,
                    release: 0,
                    gain: [
                        Some(p.score(7, speed)),
                        p.allows(6).then(|| p.score(6, speed)),
                    ],
                });
            } else if let Some(r) = regs[p.local] {
                fixed[(7 - r) as usize].extend_from_slice(runs);
            }
        }
        for (r, busy) in fixed.iter_mut().enumerate() {
            if busy.is_empty() {
                continue;
            }
            busy.sort_unstable_by_key(|a| a.end);
            for j in &mut jobs {
                if conflicts(busy, j.start, j.end) {
                    j.gain[r] = None;
                }
            }
        }
        jobs.retain(|j| j.gain != [None, None]);
        Offer::order(&mut jobs);
        let prices = Prices::build(&jobs)?;
        let best = prices.idle[0];
        if best == old {
            return Some(());
        }
        if !best.improves(old) {
            return None;
        }
        let chosen = prices.reconstruct(&jobs)?;
        for (job, choice) in jobs.iter().zip(chosen) {
            regs[job.local] = choice.map(|r| 7 - r as u8);
        }
        Some(())
    }

    fn improve_register(
        &self,
        choices: &[Promotion],
        regs: &mut [Option<u8>],
        speed: bool,
        reg: u8,
    ) -> Option<()> {
        let mut fixed = Vec::new();
        let mut jobs = Vec::new();
        let mut old = Merit::default();
        let mut residents = 0;
        for &p in choices {
            let current = regs[p.local];
            if !p.allows(reg) || current.is_some_and(|r| r != reg) {
                continue;
            }
            let runs = &self.ranges[p.local];
            if let [interval] = &runs[..] {
                let gain = p.score(reg, speed);
                if current.is_some() {
                    old = old.plus(gain)?;
                    residents += 1;
                }
                jobs.push(Job {
                    local: p.local,
                    start: interval.start,
                    end: interval.end,
                    gain,
                });
            } else if current.is_some() {
                fixed.extend_from_slice(runs);
            }
        }
        if !fixed.is_empty() {
            // Fixed ranges already belong to one register and are disjoint,
            // hence their end order is also their start order.
            fixed.sort_unstable_by_key(|r| r.end);
            jobs.retain(|j| !conflicts(&fixed, j.start, j.end));
        }
        if jobs.len() <= residents {
            return None;
        }
        jobs.sort_unstable_by_key(|j| (j.end, j.start, j.local));
        let schedule = Schedule::solve(&jobs)?;
        schedule.certified(&jobs, old)?;
        for j in &jobs {
            regs[j.local] = None;
        }
        for i in schedule.chosen {
            regs[jobs[i].local] = Some(reg);
        }
        Some(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn offer(id: usize, start: usize, end: usize, gain: u64) -> Offer {
        Offer {
            local: id,
            start,
            end,
            release: 0,
            gain: [Some(Merit(gain, gain)), Some(Merit(gain - 1, gain))],
        }
    }

    #[test]
    fn pair_certificate_rejects_overlap_bad_prices_and_bad_release_indices() {
        let mut jobs = [offer(0, 0, 3, 10), offer(1, 0, 2, 8), offer(2, 2, 4, 5)];
        Offer::order(&mut jobs);
        let mut prices = Prices::build(&jobs).unwrap();
        let best = prices.reconstruct(&jobs).unwrap();
        assert!(
            prices
                .certify(&jobs, &[Some(0), Some(0), Some(0)])
                .is_none()
        );
        assert!(prices.certify(&jobs, &[None; 3]).is_none());
        assert!(prices.certify(&jobs, &[Some(2); 3]).is_none());
        assert!(prices.certify(&jobs, &best[..2]).is_none());
        let old = jobs[0].release;
        jobs[0].release = jobs.len();
        assert!(prices.certify(&jobs, &best).is_none());
        jobs[0].release = old;
        let saved = prices.idle[0];
        prices.idle[0] = Merit::default();
        assert!(prices.certify(&jobs, &best).is_none());
        prices.idle[0] = saved;
        prices.busy.fill([Merit::default(); 2]);
        assert!(prices.certify(&jobs, &best).is_none());
    }

    #[test]
    fn pair_prices_merge_shared_releases_and_fall_back_on_large_tables() {
        let mut clique: Vec<_> = (0..2048).map(|i| offer(i, i, 4096, 20)).collect();
        Offer::order(&mut clique);
        let prices = Prices::build(&clique).unwrap();
        assert_eq!(prices.busy.len(), clique.len() - 1);
        let result = prices.reconstruct(&clique).unwrap();
        assert_eq!(result.iter().flatten().count(), 2);

        let mut dense: Vec<_> = (0..600).map(|i| offer(i, i, i + 300, 5)).collect();
        Offer::order(&mut dense);
        assert!(Prices::build(&dense).is_none());
    }

    #[test]
    fn single_register_bound_catches_a_missing_offer_and_duplicate_use() {
        let jobs = [
            Job {
                local: 0,
                start: 0,
                end: 2,
                gain: Merit(5, 5),
            },
            Job {
                local: 1,
                start: 0,
                end: 4,
                gain: Merit(9, 9),
            },
            Job {
                local: 2,
                start: 2,
                end: 4,
                gain: Merit(6, 6),
            },
        ];
        let old = Merit(9, 9);
        let mut plan = Schedule::solve(&jobs).unwrap();
        assert!(plan.certified(&jobs, old).is_some());
        assert!(plan.certified(&jobs, Merit(4, 12)).is_none());
        plan.chosen.push(0);
        assert!(plan.certified(&jobs, old).is_none());
        plan.chosen = vec![1];
        plan.price[3] = Merit(9, 9);
        assert!(plan.certified(&jobs, Merit::default()).is_none());
        assert!(Merit(u64::MAX, 0).plus(Merit(1, 0)).is_none());
    }
}
