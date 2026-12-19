//! By-value stack arguments for the 16-bit calling convention.
//!
//! BP stays fixed while SP descends. The caller guarantees a non-aliasing
//! frame source or a relocation-free scalar, and that AX and flags are dead.
//! A rejected plan emits nothing. The existing REP path handles the rest.
use rust16::machine::Segment;

// SUB SP,imm8 / MOV DI,SP / PUSH DS / POP ES / MOV CX,words / REP MOVSW.
const COPY_TAIL: usize = 3 + 2 + 1 + 1 + 3 + 2;

/// Use the fewest possible PUSH instructions. With an odd number of words on
/// 386, the unpaired word goes at the end that moves the other displacements
/// towards disp8. The window cannot span both boundaries of [-128,127].
pub fn frame(code: &mut Segment, cpu: u16, speed: bool, base: i16, size: u64) -> bool {
    let step = if cpu == 386 { 4 } else { 2 };
    if size < 6 || !size.is_multiple_of(2) || size > 8 * step {
        return false;
    }
    let mut left = size as i16;
    if base.checked_add(left - 1).is_none() {
        return false;
    }
    let start = code.bytes.len();
    while left != 0 {
        let pair = step == 4 && left >= 4 && (left % 4 == 0 || base >= 0);
        if pair {
            code.emit(&[0x66]);
        }
        left -= if pair { 4 } else { 2 };
        code.bp_operand(0xff, 6, base + left);
    }
    let lea = if i8::try_from(base).is_ok() { 3 } else { 4 };
    if !speed && code.bytes.len() - start > lea + COPY_TAIL {
        code.bytes.truncate(start);
        return false;
    }
    true
}

// At most eight words. State 0 is unknown. Other states describe the last
// materialized word/pair by its offset. A short immediate leaves it in place.
// Writing AX conservatively forgets the upper half of EAX.
const WORDS: usize = 8;
const STATES: usize = 2 * WORDS;

#[derive(Clone, Copy, Default)]
struct Edge {
    data: [u8; 8],
    len: u8,
    instructions: u8,
    reg: u8,
}

impl Edge {
    fn append(&mut self, inst: &[u8]) {
        let pos = usize::from(self.len);
        self.data[pos..pos + inst.len()].copy_from_slice(inst);
        self.len += inst.len() as u8;
        self.instructions += 1;
    }

    fn direct(reg: u8, x: u32, pair: bool) -> Self {
        let mut e = Self {
            reg,
            ..Self::default()
        };
        let [a, b, c, d] = x.to_le_bytes();
        if pair {
            if i8::try_from(x as i32).is_ok() {
                e.append(&[0x66, 0x6a, a]);
            } else {
                e.append(&[0x66, 0x68, a, b, c, d]);
            }
        } else if i8::try_from(x as i16).is_ok() {
            e.append(&[0x6a, a]);
        } else {
            e.append(&[0x68, a, b]);
        }
        e
    }

    fn via_ax(reg: u8, previous: Option<u32>, next: u8, x: u32, pair: bool) -> Self {
        let mut e = Self {
            reg: next,
            ..Self::default()
        };
        let [a, b, c, d] = x.to_le_bytes();
        if previous == Some(x) {
            e.reg = reg;
        } else if pair {
            if previous == Some(x.wrapping_sub(1)) {
                e.append(&[0x66, 0x40]);
            } else if previous == Some(x.wrapping_add(1)) {
                e.append(&[0x66, 0x48]);
            } else if x == 0 {
                e.append(&[0x66, 0x31, 0xc0]);
            } else {
                e.append(&[0x66, 0xb8, a, b, c, d]);
            }
        } else if previous == Some(u32::from((x as u16).wrapping_sub(1))) {
            e.append(&[0x40]);
        } else if previous == Some(u32::from((x as u16).wrapping_add(1))) {
            e.append(&[0x48]);
        } else if x == 0 {
            e.append(&[0x31, 0xc0]);
        } else if previous.is_some_and(|p| p >> 8 == x >> 8) {
            e.append(&[0xb0, a]);
        } else if previous.is_some_and(|p| p as u8 == a) {
            e.append(&[0xb4, b]);
        } else {
            e.append(&[0xb8, a, b]);
        }
        e.append(if pair { &[0x66, 0x50] } else { &[0x50] });
        e
    }
}

#[derive(Clone, Copy, Default)]
struct Route {
    edge: Edge,
    left: u8,
    bytes: u8,
    instructions: u8,
}

impl Route {
    fn key(self, speed: bool) -> (u8, u8) {
        if speed {
            (self.instructions, self.bytes)
        } else {
            (self.bytes, self.instructions)
        }
    }
}

/// Shortest path through the PUSH templates above. All edges consume one
/// or two high words. An immediate may be locally cheaper but destroy the
/// opportunity to reuse AX later if the same value occurs many times.
pub fn literal(code: &mut Segment, cpu: u16, speed: bool, bits: u128, size: u64) -> bool {
    if !matches!(size, 8 | 16) {
        return false;
    }
    let n = size as usize / 2;
    let extract = |i: usize, pair: bool| {
        let v = (bits >> (16 * i)) as u32;
        if pair { v } else { v & 0xffff }
    };
    let mut table = [[Route::default(); STATES]; WORDS + 1];
    for words in 1..=n {
        for reg in 0..STATES {
            // Only a slice of the already-pushed suffix can be known.
            let at = reg.saturating_sub(1) / 2;
            let full = reg != 0 && reg % 2 == 0;
            if reg != 0 && (at < words || at + usize::from(full) >= n || (full && cpu != 386)) {
                continue;
            }
            let mut best = Route {
                bytes: u8::MAX,
                instructions: u8::MAX,
                ..Route::default()
            };
            for width in 1..=if cpu == 386 && words >= 2 { 2 } else { 1 } {
                let pair = width == 2;
                let left = words - width;
                let x = extract(left, pair);
                let mut consider = |edge: Edge| {
                    let tail = table[left][usize::from(edge.reg)];
                    let route = Route {
                        edge,
                        left: left as u8,
                        bytes: edge.len + tail.bytes,
                        instructions: edge.instructions + tail.instructions,
                    };
                    if route.key(speed) < best.key(speed) {
                        best = route;
                    }
                };
                if matches!(cpu, 186 | 286 | 386) {
                    consider(Edge::direct(reg as u8, x, pair));
                }
                let previous = (reg != 0 && (!pair || full)).then(|| extract(at, pair));
                consider(Edge::via_ax(
                    reg as u8,
                    previous,
                    (2 * left + width) as u8,
                    x,
                    pair,
                ));
            }
            table[words][reg] = best;
        }
    }
    let plan = table[n][0];
    // Charge only MOV SI,offset and the copy. Do not assume a pooled
    // literal goes away. Bound unrolling on speed levels too.
    if usize::from(plan.bytes) > 3 + COPY_TAIL && (!speed || plan.instructions > 10) {
        return false;
    }
    let (mut left, mut reg) = (n, 0);
    while left != 0 {
        let route = table[left][reg];
        code.emit(&route.edge.data[..usize::from(route.edge.len)]);
        left = usize::from(route.left);
        reg = usize::from(route.edge.reg);
    }
    true
}
