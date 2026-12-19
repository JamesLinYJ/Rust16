//! Capacity-constrained pair exchanges. Each proposed exchange has at
//! least one endpoint with more incident calls into the opposite bin than
//! its own. Test precisely those directions, even if neither endpoint can
//! move alone. Vertex zero is pinned.

use std::cmp::Reverse;

type Rank = (i64, Reverse<usize>);
const EMPTY: Rank = (i64::MIN, Reverse(usize::MAX));

/// Range maximum on partners sorted by rounded byte count. Any extra
/// descent pays for a specific direct edge to the queried endpoint.
#[derive(Default)]
struct Partners {
    items: Vec<(usize, Rank)>,
    tree: Vec<Rank>,
}

impl Partners {
    fn add(&mut self, size: usize, gain: i64, id: usize) {
        self.items.push((size, (gain, Reverse(id))));
    }

    fn build(&mut self) {
        if self.items.len() < 2 {
            return;
        }
        self.items.sort_unstable();
        let n = self.items.len().next_power_of_two();
        self.tree.resize(2 * n, EMPTY);
        for (leaf, &(_, score)) in self.tree[n..].iter_mut().zip(&self.items) {
            *leaf = score;
        }
        for i in (1..n).rev() {
            self.tree[i] = self.tree[2 * i].max(self.tree[2 * i + 1]);
        }
    }

    fn clear(&mut self) {
        self.items.clear();
        self.tree.clear();
    }

    fn best(
        &self,
        lo: usize,
        hi: usize,
        shared: &[i64],
        mut answer: Rank,
        pending: &mut Vec<(usize, usize, usize)>,
    ) -> Rank {
        if self.items.is_empty() || lo > hi || self.tree.get(1).is_some_and(|&top| top <= answer) {
            return answer;
        }
        if let [(len, (weight, Reverse(id)))] = self.items[..] {
            return if (lo..=hi).contains(&len) {
                answer.max((weight - 2 * shared[id], Reverse(id)))
            } else {
                answer
            };
        }
        let first = self.items.partition_point(|v| v.0 < lo);
        let end = self.items.partition_point(|v| v.0 <= hi);
        if first == end {
            return answer;
        }
        pending.push((1, 0, self.tree.len() / 2));
        while let Some((node, a, b)) = pending.pop() {
            let rank = self.tree[node];
            if rank <= answer || b <= first || a >= end {
                continue;
            }
            if a >= first && b <= end {
                let (gain, Reverse(id)) = rank;
                // A mutual call still crosses after a swap. Both of the
                // single moves mistakenly counted a saving on this site.
                answer = answer.max((gain - 2 * shared[id], Reverse(id)));
                if shared[id] == 0 || b - a == 1 {
                    continue;
                }
            }
            let mid = (a + b) / 2;
            pending.push((node * 2, a, mid));
            pending.push((node * 2 + 1, mid, b));
        }
        answer
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct Swap {
    pub gain: i64,
    pub left: usize,
    pub right: usize,
}

/// One best feasible partner per profitable direction. A resident j
/// costs its current internal edges. If it also has edges to the source
/// bin its (higher) exact score is in the directed table. Taking the max
/// over the two tables thus includes residents with zero reverse edges
/// without constructing a vertex-by-bin matrix.
pub(super) fn proposals(
    sizes: &[usize],
    graph: &[Vec<usize>],
    bins: &[usize],
    used: &[usize],
    limit: usize,
) -> Vec<Swap> {
    let mut any: Vec<Partners> = (0..used.len()).map(|_| Partners::default()).collect();
    let mut toward = vec![Vec::new(); used.len()];
    let mut requests = vec![Vec::new(); used.len()];
    let mut votes = vec![0i64; used.len()];
    let mut touched = Vec::new();
    for i in 1..sizes.len() {
        let from = bins[i];
        for &j in &graph[i] {
            let dest = bins[j];
            if votes[dest] == 0 {
                touched.push(dest);
            }
            votes[dest] += 1;
        }
        let own = votes[from];
        any[from].add(sizes[i], -own, i);
        for dest in touched.drain(..) {
            let gain = std::mem::take(&mut votes[dest]) - own;
            if dest == from {
                continue;
            }
            toward[dest].push((i, gain));
            if gain > 0 {
                requests[from].push((i, dest, gain));
            }
        }
    }
    if requests.iter().all(Vec::is_empty) {
        return Vec::new();
    }
    for table in &mut any {
        table.build();
    }

    let mut result = Vec::new();
    let mut shared = vec![0i64; sizes.len()];
    let mut pending = Vec::new();
    let mut directed: Vec<Partners> = (0..used.len()).map(|_| Partners::default()).collect();
    // Build only the reverse edges needed by this source bin. The buckets
    // and the range-query stack are recycled across all source bins.
    for (from, queries) in requests.into_iter().enumerate() {
        if queries.is_empty() {
            continue;
        }
        for &(j, gain) in &toward[from] {
            let dest = bins[j];
            if directed[dest].items.is_empty() {
                touched.push(dest);
            }
            directed[dest].add(sizes[j], gain, j);
        }
        for &dest in &touched {
            directed[dest].build();
        }
        let mut last: Option<usize> = None;
        for (i, dest, gain) in queries {
            if last != Some(i) {
                if let Some(prev) = last {
                    for &j in &graph[prev] {
                        shared[j] = 0;
                    }
                }
                for &j in &graph[i] {
                    shared[j] += 1;
                }
                last = Some(i);
            }
            let Some(high) = (limit + sizes[i]).checked_sub(used[from]) else {
                continue;
            };
            let low = (used[dest] + sizes[i]).saturating_sub(limit);
            let best = directed[dest].best(low, high, &shared, EMPTY, &mut pending);
            let (g, Reverse(j)) = any[dest].best(low, high, &shared, best, &mut pending);
            if g > -gain {
                result.push(Swap {
                    gain: gain + g,
                    left: i.min(j),
                    right: i.max(j),
                });
            }
        }
        if let Some(prev) = last {
            for &j in &graph[prev] {
                shared[j] = 0;
            }
        }
        for dest in touched.drain(..) {
            directed[dest].clear();
        }
    }
    result.sort_unstable_by_key(|p| (Reverse(p.gain), p.left, p.right));
    result.dedup();
    result
}

/// Apply a set of mutually independent improvements. Block both endpoints
/// and their neighbors so recorded gains remain exact. Capacity is checked
/// again since independent edges may still share a bin.
pub(super) fn improve_pairs(
    sizes: &[usize],
    graph: &[Vec<usize>],
    bins: &mut [usize],
    count: usize,
    limit: usize,
) -> usize {
    let mut used = vec![0usize; count];
    for (&size, &bin) in sizes.iter().zip(bins.iter()) {
        used[bin] += size;
    }
    let proposals = proposals(sizes, graph, bins, &used, limit);
    let mut locked = vec![false; bins.len()];
    let mut saved = 0;
    for Swap {
        gain,
        left: x,
        right: y,
    } in proposals
    {
        if locked[x] || locked[y] {
            continue;
        }
        let (a, b) = (bins[x], bins[y]);
        let next_a = used[a] - sizes[x] + sizes[y];
        let next_b = used[b] - sizes[y] + sizes[x];
        if next_a > limit || next_b > limit {
            continue;
        }
        bins.swap(x, y);
        used[a] = next_a;
        used[b] = next_b;
        saved += gain as usize;
        for i in [x, y] {
            locked[i] = true;
            for &j in &graph[i] {
                locked[j] = true;
            }
        }
    }
    saved
}
