//! Integer facts and graph operations used by MIR simplification.
//! Kept independent of rustc so the production data structures can be checked directly.

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Val {
    Const(u128),
    Unknown,
}

/// Unknown locals need no entry. Only the scratch state of the block being
/// processed needs a lookup index. The other blocks store compact snapshots.
pub type Snapshot = Vec<(usize, u128)>;

pub struct Facts {
    values: Snapshot,
    index: Vec<usize>,
}

impl Facts {
    pub fn new(locals: usize) -> Self {
        Self {
            values: Vec::new(),
            index: vec![0; locals],
        }
    }

    pub fn restore(&mut self, from: &Snapshot) {
        self.values.clone_from(from);
        self.reindex();
    }

    fn reindex(&mut self) {
        for (i, &(local, _)) in self.values.iter().enumerate() {
            self.index[local] = i;
        }
    }

    pub fn snapshot(&self) -> Snapshot {
        self.values.clone()
    }

    pub fn get(&self, local: usize) -> Val {
        // Entries for missing locals may be stale after a swap or restore.
        match self.values.get(self.index[local]) {
            Some(&(id, v)) if id == local => Val::Const(v),
            _ => Val::Unknown,
        }
    }

    pub fn set(&mut self, local: usize, value: Val) {
        let pos = self.index[local];
        let present = self.values.get(pos).is_some_and(|&(id, _)| id == local);
        match value {
            Val::Const(v) if present => self.values[pos].1 = v,
            Val::Const(v) => {
                self.index[local] = self.values.len();
                self.values.push((local, v));
            }
            Val::Unknown if present => {
                self.values.swap_remove(pos);
                if let Some(&(moved, _)) = self.values.get(pos) {
                    self.index[moved] = pos;
                }
            }
            Val::Unknown => {}
        }
    }

    /// Join on a reachable edge. A fact survives only if every incoming
    /// path has the same value. `None` means no incoming edge seen yet.
    pub fn join(&self, entry: &mut Option<Snapshot>) -> bool {
        let Some(before) = entry else {
            *entry = Some(self.snapshot());
            return true;
        };
        let count = before.len();
        before.retain(|&(id, v)| self.get(id) == Val::Const(v));
        before.len() != count
    }
}

pub struct Regions {
    pub end: Vec<usize>,
    // Unique forward input from a block that has just one static output.
    pub direct: Vec<bool>,
}

/// Map each block in the supplied traversal to 0 (one pass) or the exclusive
/// end of a region requiring a fixed point. Each edge pointing backwards,
/// including a self-edge, covers its entire closed interval. Overlapping
/// intervals coalesce. The order need not be topological. Reverse postorder
/// keeps the regions small and independent of the numbering of MIR blocks.
pub fn loop_regions<I: IntoIterator<Item = usize>>(
    blocks: usize,
    order: &[usize],
    successors: impl Fn(usize) -> I,
) -> Regions {
    let mut rank = vec![usize::MAX; blocks];
    for (i, &b) in order.iter().enumerate() {
        assert_eq!(rank[b], usize::MAX, "duplicate block in traversal");
        rank[b] = i;
    }
    let mut limit = vec![0; order.len()];
    let mut seen = vec![false; blocks];
    let mut direct = vec![false; blocks];
    for (i, &b) in order.iter().enumerate() {
        let mut targets = successors(b).into_iter().peekable();
        let mut first = true;
        while let Some(next) = targets.next() {
            let j = rank[next];
            assert_ne!(j, usize::MAX, "incomplete traversal");
            direct[next] = !seen[next] && i < j && first && targets.peek().is_none();
            seen[next] = true;
            first = false;
            if j <= i {
                // Origins arrive in strictly increasing order.
                limit[j] = i + 1;
            }
        }
    }
    // Rank is dead now. Reuse it for the map indexed by block number.
    let mut i = 0;
    while i < order.len() {
        let mut end = limit[i];
        if end == 0 {
            rank[order[i]] = 0;
            i += 1;
            continue;
        }
        let mut k = i + 1;
        while k < end {
            end = end.max(limit[k]);
            k += 1;
        }
        for &b in &order[i..end] {
            rank[b] = end;
        }
        i = end;
    }
    Regions { end: rank, direct }
}

/// The transfer may discard static successors. It must never invent an
/// edge. As facts are lost, transfer must preserve or discard each previously
/// known fact and previously unknown facts must stay unknown. A later
/// region cannot change an entry in a finished region. Keep the normal
/// work list inside loops. Stream a fallthrough directly
/// when no other predecessor has yet supplied a state for its destination.
pub fn propagate<I: IntoIterator<Item = usize>>(
    blocks: usize,
    locals: usize,
    order: &[usize],
    successors: impl Fn(usize) -> I,
    mut transfer: impl FnMut(usize, &mut Facts, &mut Vec<usize>),
) -> Vec<bool> {
    use std::collections::VecDeque;

    if blocks == 0 {
        return Vec::new();
    }
    assert_eq!(order.first(), Some(&0));
    let Regions {
        end: region,
        direct,
    } = loop_regions(blocks, order, successors);
    let mut entries = vec![None; blocks];
    let mut live = vec![false; blocks];
    let mut queued = vec![false; blocks];
    let mut work = VecDeque::new();
    let mut scratch = Facts::new(locals);
    let mut outgoing = Vec::new();
    entries[0] = Some(Vec::new());
    let mut carry = false;
    let mut i = 0;
    while i < order.len() {
        let b = order[i];
        let end = region[b];
        if end == 0 {
            i += 1;
            if !carry {
                let Some(input) = entries[b].take() else {
                    continue;
                };
                scratch.values = input;
                scratch.reindex();
            }
            carry = false;
            live[b] = true;
            outgoing.clear();
            transfer(b, &mut scratch, &mut outgoing);
            for &to in &outgoing {
                if order.get(i) == Some(&to) && region[to] == 0 && entries[to].is_none() {
                    carry = true;
                } else {
                    scratch.join(&mut entries[to]);
                }
            }
            continue;
        }

        debug_assert!(!carry);
        for &node in &order[i..end] {
            if entries[node].is_some() {
                queued[node] = true;
                work.push_back(node);
            }
        }
        while let Some(mut node) = work.pop_front() {
            queued[node] = false;
            scratch.restore(entries[node].as_ref().unwrap());
            loop {
                live[node] = true;
                outgoing.clear();
                transfer(node, &mut scratch, &mut outgoing);
                // On a unique forward edge a repeated input can only lose
                // facts. Intersecting with the previous input returns this
                // very state. Increasing ranks rule out a cycle here.
                let [to] = outgoing.as_slice() else { break };
                if region[*to] != end || !direct[*to] {
                    break;
                }
                node = *to;
            }
            for &to in &outgoing {
                if scratch.join(&mut entries[to]) && region[to] == end && !queued[to] {
                    queued[to] = true;
                    work.push_back(to);
                }
            }
        }
        for &node in &order[i..end] {
            entries[node] = None;
        }
        i = end;
    }
    live
}

/// Check the final incoming states as an inductive invariant without using
/// the scheduler, any region metadata or the production merge operation.
/// A weaker invariant is sound. Every retained fact must hold on all edges.
pub fn check_certificate(
    locals: usize,
    inputs: &[Option<Snapshot>],
    live: &[bool],
    mut replay: impl FnMut(usize, &mut Facts, &mut Vec<usize>) -> bool,
) -> Result<usize, String> {
    if inputs.len() != live.len() || inputs.first().and_then(Option::as_deref) != Some(&[]) {
        return Err("flow certificate requires an unconstrained entry".into());
    }
    let mut stamp = vec![usize::MAX; locals];
    for (b, incoming) in inputs.iter().enumerate() {
        if live[b] != incoming.is_some() {
            return Err(format!("inconsistent reachability at bb{b}"));
        }
        for &(id, _) in incoming.iter().flatten() {
            if id >= locals || stamp[id] == b {
                return Err(format!("invalid fact for local {id} at bb{b}"));
            }
            stamp[id] = b;
        }
    }
    let mut scratch = Facts::new(locals);
    let mut seen = vec![false; live.len()];
    let mut work = vec![0];
    let mut outgoing = Vec::new();
    let mut edges = 0;
    seen[0] = true;
    while let Some(b) = work.pop() {
        let input = inputs[b].as_ref().ok_or("uncertified live block")?;
        scratch.restore(input);
        outgoing.clear();
        if !replay(b, &mut scratch, &mut outgoing) {
            return Err(format!("flow transfer mismatch at bb{b}"));
        }
        for &to in &outgoing {
            let Some(Some(required)) = inputs.get(to) else {
                return Err(format!("missing input on bb{b} -> bb{to}"));
            };
            for &(local, value) in required {
                if scratch.get(local) != Val::Const(value) {
                    return Err(format!(
                        "unjustified constant for local {local} on bb{b} -> bb{to}"
                    ));
                }
            }
            if !seen[to] {
                seen[to] = true;
                work.push(to);
            }
            edges += 1;
        }
    }
    if seen != live {
        return Err("flow certificate contains an unreachable block".into());
    }
    Ok(edges)
}

/// A certificate for an effect-free functional graph. The three local
/// checks are the hypotheses of MIRSemantics.ForwardProof. In particular
/// a component cannot merely name another cycle or a foreign exit.
pub fn valid_targets(next: &[Option<usize>], rep: &[usize], rank: &[usize]) -> bool {
    let n = next.len();
    rep.len() == n
        && rank.len() == n
        && next.iter().enumerate().all(|(i, &edge)| {
            let r = rep[i];
            r < n
                && rep[r] == r
                && (rank[i] == 0) == (r == i)
                && match edge {
                    None => r == i,
                    Some(j) => j < n && rep[j] == r && (r == i || rank[j] < rank[i]),
                }
        })
}

/// During a walk the rank cell holds the predecessor, replacing an
/// independently grown path stack. Closing a path overwrites the links
/// with distances to the representative. Each edge is visited O(1) times.
pub fn forwarding_proof(next: &[Option<usize>]) -> Option<(Vec<usize>, Vec<usize>)> {
    const UNSEEN: usize = usize::MAX;
    const OPEN: usize = usize::MAX - 1;
    let n = next.len();
    let mut rep = vec![UNSEEN; n];
    let mut rank = vec![0; n];
    for root in 0..n {
        if rep[root] != UNSEEN {
            continue;
        }
        let mut p = root;
        let mut last = n;
        let (header, mut distance) = loop {
            match *rep.get(p)? {
                OPEN => {
                    // p is the entry to the cycle. Determine the smallest
                    // node and the number of forward edges from p to it.
                    let (mut least, mut offset) = (p, 0);
                    let mut i = next[p]?;
                    let mut steps = 1;
                    while i != p {
                        if i < least {
                            least = i;
                            offset = steps;
                        }
                        steps += 1;
                        i = next[i]?;
                    }
                    break (least, offset);
                }
                UNSEEN => {
                    rep[p] = OPEN;
                    rank[p] = last;
                    last = p;
                    match next[p] {
                        Some(j) => p = j,
                        None => break (p, 0),
                    }
                }
                target => break (target, rank[p]),
            }
        };
        while last != n {
            let prev = rank[last];
            distance = if last == header { 0 } else { distance + 1 };
            rank[last] = distance;
            rep[last] = header;
            last = prev;
        }
    }
    Some((rep, rank))
}

/// Accept only redirects with a checked path. With no forwarders the
/// identity mapping needs neither a work stack nor a rank vector.
pub fn canonical_targets(next: &[Option<usize>]) -> Vec<usize> {
    if next.iter().any(Option::is_some)
        && let Some((rep, rank)) = forwarding_proof(next)
        && valid_targets(next, &rep, &rank)
    {
        return rep;
    }
    (0..next.len()).collect()
}

/// Forward SSA copies to immutable parameters across blocks, and local copies
/// only within their validated lifetime. Read/write positions are in MIR
/// order, before block scheduling. Return storage owners, never alias chains.
pub fn copy_owners<B: Copy + Ord>(
    copies: &[Option<usize>],
    arg_count: usize,
    reads: &[Vec<(B, usize)>],
    writes: &[Vec<(B, usize)>],
) -> Vec<usize> {
    let mut owners = canonical_targets(copies);
    let mut local = Vec::new();
    for (dst, slot) in owners.iter_mut().enumerate() {
        if (1..=arg_count).contains(slot) && writes[*slot].is_empty() {
            continue;
        }
        *slot = dst;
        let (Some(src), [def], Some(&first), Some(&last)) = (
            copies[dst],
            writes[dst].as_slice(),
            reads[dst].first(),
            reads[dst].last(),
        ) else {
            continue;
        };
        if first > *def && last.0 == def.0 {
            local.push((*def, last, src, dst));
        }
    }
    // Local numbers need not follow definition order. If y = x and z = y,
    // forwarding z extends the interval during which x must remain unchanged.
    // Validate that extension against x itself, even for moved temporaries.
    local.sort_unstable();
    for (start, end, src, dst) in local {
        let root = owners[src];
        let defs = &writes[root];
        let next = defs.partition_point(|&pos| pos <= start);
        if defs.get(next).is_none_or(|&pos| pos > end) {
            owners[dst] = root;
        }
    }
    debug_assert!(owners.iter().all(|&owner| owners[owner] == owner));
    owners
}

/// Store one edge per consecutive (destination, input) pair. Keeping
/// multiplicity and weight separately preserves exact use counts. MIR
/// reads are supplied in source-local order, so many repeats coalesce.
#[derive(Clone, Copy)]
struct Dependency {
    previous: usize,
    input: usize,
    count: u32,
    weight: u32,
}

/// A pure assignment contributes reads only when its result is needed.
/// One flat edge pool replaces per-local allocations. The discovery
/// order doubles as the worklist and as a reachability witness.
pub struct Demand {
    uses: Vec<u32>,
    weights: Vec<u32>,
    heads: Vec<usize>,
    edges: Vec<Dependency>,
    order: Vec<usize>,
}

impl Demand {
    const END: usize = usize::MAX;

    pub fn new(locals: usize) -> Self {
        Self {
            uses: vec![0; locals],
            weights: vec![0; locals],
            heads: vec![Self::END; locals],
            edges: Vec::new(),
            order: Vec::new(),
        }
    }

    pub fn depend(&mut self, dst: usize, input: usize, weight: u32) {
        let head = self.heads[dst];
        if head != Self::END && self.edges[head].input == input {
            let edge = &mut self.edges[head];
            edge.count = edge.count.saturating_add(1);
            edge.weight = edge.weight.saturating_add(weight);
            return;
        }
        self.heads[dst] = self.edges.len();
        self.edges.push(Dependency {
            previous: head,
            input,
            count: 1,
            weight,
        });
    }

    fn add(&mut self, input: usize, count: u32, weight: u32) {
        debug_assert_ne!(count, 0);
        if self.uses[input] == 0 {
            self.order.push(input);
        }
        self.uses[input] = self.uses[input].saturating_add(count);
        self.weights[input] = self.weights[input].saturating_add(weight);
    }

    pub fn read(&mut self, input: usize, weight: u32) {
        self.add(input, 1, weight);
    }

    pub fn resolve(mut self) -> (Vec<u32>, Vec<u32>, Vec<usize>) {
        let mut cursor = 0;
        while cursor < self.order.len() {
            let mut head = self.heads[self.order[cursor]];
            cursor += 1;
            while head != Self::END {
                let edge = self.edges[head];
                self.add(edge.input, edge.count, edge.weight);
                head = edge.previous;
            }
        }
        (self.uses, self.weights, self.order)
    }

    pub fn finish(self) -> (Vec<u32>, Vec<u32>) {
        let (uses, weights, _) = self.resolve();
        (uses, weights)
    }
}
