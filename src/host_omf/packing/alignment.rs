//! Reorder independent functions inside one already allocated code segment.
//! Power-of-two alignments divide the largest alignment. Thus two functions
//! with the same alignment and size modulo that period can exchange places:
//! intervening starts shift by a whole period, and the final end is unchanged.
//! This permits one counter per such class in the exact packing algorithm.
use std::cmp::Reverse;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Block {
    pub size: usize,
    pub align: usize,
}

impl Block {
    // Callers validate a complete layout in the 16-bit address space before
    // search. A tentative layout can exceed it, so use host-sized arithmetic.
    fn finish(self, cursor: usize) -> usize {
        let mask = self.align - 1;
        ((cursor + mask) & !mask) + self.size
    }
}

fn end(start: usize, blocks: &[Block], order: &[usize]) -> usize {
    order.iter().fold(start, |at, &i| blocks[i].finish(at))
}

/// All starts are multiples of the smallest alignment. Every length except
/// the last must pay its gap to the next such multiple, in any permutation.
fn lower_bound(start: usize, blocks: &[Block], align: usize) -> usize {
    let mut sum = start.next_multiple_of(align);
    let mut last = 0;
    for b in blocks {
        let rounded = b.size.next_multiple_of(align);
        sum += rounded;
        last = last.max(rounded - b.size);
    }
    sum - last
}

/// Bit k indicates that an alignment of 2^k is pending. The least such
/// alignment sets the earliest possible start. At that start, all alignments
/// through its lowest set bit fit, including all of them at offset zero.
pub(super) fn next_alignment(at: usize, pending: usize) -> (usize, usize) {
    debug_assert!(pending != 0);
    let least = pending.isolate_lowest_one();
    let start = (at + least - 1) & !(least - 1);
    let eligible = pending & (start ^ start.wrapping_sub(1));
    (start, eligible.isolate_highest_one())
}

/// Among equal immediate gaps prefer the most restrictive alignment.
/// Within each bucket, prefer lengths preserving the most alignment for
/// the next placement. There are at most 16 different alignments.
fn greedy(start: usize, blocks: &[Block], align: usize) -> Vec<usize> {
    let mut buckets: [Vec<usize>; u16::BITS as usize] = std::array::from_fn(|_| Vec::new());
    let mut pending = 0;
    for (i, b) in blocks.iter().enumerate() {
        pending |= b.align;
        buckets[b.align.trailing_zeros() as usize].push(i);
    }
    for ids in &mut buckets {
        ids.sort_unstable_by_key(|&i| {
            let n = (blocks[i].size + align - 1) & !(align - 1);
            (n.trailing_zeros(), Reverse(n - blocks[i].size), Reverse(i))
        });
    }
    let mut out = Vec::with_capacity(blocks.len());
    let mut at = start;
    while pending != 0 {
        let (start, a) = next_alignment(at, pending);
        let ids = &mut buckets[a.trailing_zeros() as usize];
        let i = ids.pop().unwrap();
        if ids.is_empty() {
            pending &= !a;
        }
        out.push(i);
        at = start + blocks[i].size;
    }
    out
}

// At most 2^16 two-byte endpoints, independent of input size. Endpoints
// above the segment limit cannot prefix any valid layout.
const STATES: usize = 1 << u16::BITS;

struct Class<'a> {
    ids: &'a [usize],
    stride: usize,
}

impl Class<'_> {
    // The mixed radix digit is the number used from this class. Removing
    // its last member subtracts exactly one stride without borrowing.
    fn predecessor(&self, state: usize) -> Option<(usize, usize)> {
        let n = (state / self.stride) % (self.ids.len() + 1);
        (n != 0).then(|| (state - self.stride, self.ids[n - 1]))
    }
}

/// For each multiset of placed blocks retain only the earliest end.
/// Rounding up to the next alignment is monotone, so a later end cannot
/// improve any suffix, and every order has a last block in some class.
fn exact(start: usize, blocks: &[Block]) -> Option<Vec<usize>> {
    let period = blocks.iter().map(|b| b.align).max()?;
    let key = |i: usize| (blocks[i].align, blocks[i].size % period);
    let mut sorted: Vec<_> = (0..blocks.len()).collect();
    sorted.sort_unstable_by_key(|&i| (key(i), i));
    let mut classes = Vec::new();
    let mut states = 1usize;
    for ids in sorted.chunk_by(|&i, &j| key(i) == key(j)) {
        let stride = states;
        states = states.checked_mul(ids.len() + 1)?;
        if states > STATES {
            return None;
        }
        classes.push(Class { ids, stride });
    }
    let mut best = vec![u16::MAX; states];
    best[0] = start as u16;
    let cost = |prev: u16, block: Block| {
        u16::try_from(block.finish(usize::from(prev))).unwrap_or(u16::MAX)
    };
    // Advance the counter once per state. Active members are stored in
    // descending stride order. A carry drops the lowest active digits,
    // then installs exactly the first digit that could still advance.
    // This avoids division and modulo in every candidate transition.
    let mut digits = vec![0; classes.len()];
    let mut active = Vec::with_capacity(classes.len());
    for state in 1..states {
        for (digit, class) in digits.iter_mut().zip(&classes) {
            if *digit != 0 {
                active.pop();
            }
            if let Some(&i) = class.ids.get(*digit) {
                *digit += 1;
                active.push((class.stride, blocks[i]));
                break;
            }
            *digit = 0;
        }
        debug_assert!(
            active.iter().copied().eq(classes
                .iter()
                .rev()
                .filter_map(|c| { c.predecessor(state).map(|(_, i)| (c.stride, blocks[i])) }))
        );
        let mut least = u16::MAX;
        for &(stride, block) in &active {
            least = least.min(cost(best[state - stride], block));
        }
        best[state] = least;
    }
    let mut state = states - 1;
    if best[state] == u16::MAX {
        return None;
    }
    let mut order = Vec::with_capacity(blocks.len());
    while state != 0 {
        let (prev, i) = classes
            .iter()
            .filter_map(|c| c.predecessor(state))
            .find(|&(p, i)| cost(best[p], blocks[i]) == best[state])?;
        order.push(i);
        state = prev;
    }
    order.reverse();
    Some(order)
}

/// Independently replay the proposed permutation before placing any bytes.
/// No tie causes reordering, including a tie after MZ paragraph rounding.
fn checked(start: usize, blocks: &[Block], order: &[usize], unit: usize, old: usize) -> bool {
    if order.len() != blocks.len() {
        return false;
    }
    let mut used = vec![false; blocks.len()];
    let mut at = start;
    for &i in order {
        if i >= blocks.len() || std::mem::replace(&mut used[i], true) {
            return false;
        }
        let b = blocks[i];
        at = at.next_multiple_of(b.align) + b.size;
        if at >= old {
            return false;
        }
    }
    at.next_multiple_of(unit) < old.next_multiple_of(unit)
}

pub(super) fn improve(start: usize, blocks: &[Block], unit: usize) -> Option<Vec<usize>> {
    if blocks.len() < 2 || start >= STATES || !matches!(unit, 1 | 16) {
        return None;
    }
    let mut old = start;
    let mut align = STATES;
    for b in blocks {
        if b.size == 0 || b.size >= STATES || b.align >= STATES || !b.align.is_power_of_two() {
            return None;
        }
        align = align.min(b.align);
        old = b.finish(old);
        if old >= usize::from(u16::MAX) {
            return None;
        }
    }
    let bound = lower_bound(start, blocks, align).next_multiple_of(unit);
    if bound >= old.next_multiple_of(unit) {
        return None;
    }
    let mut order = greedy(start, blocks, align);
    if end(start, blocks, &order).next_multiple_of(unit) > bound
        && let Some(optimal) = exact(start, blocks)
    {
        order = optimal;
    }
    checked(start, blocks, &order, unit, old).then_some(order)
}
