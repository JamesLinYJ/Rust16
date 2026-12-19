//! IEEE binary32/64 predicates against one literal or the same value.
//!
//! For an encoding (sign, magnitude), magnitudes above infinity are
//! unordered. Among the remaining values the positive half is increasing,
//! the negative half decreasing, and both zero encodings have equal rank.
//! The lowering below never executes floating-point arithmetic.
use crate::compare::{self, Relation};
use rust16::machine::Segment;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Other {
    Same,
    Bits(u64),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Test {
    Fixed(bool),
    Zero(bool),
    Equal(u64, bool),
    Ordered(bool),
    // Raw unsigned interval [low, end).
    Range(u64, u64),
    // Two intervals [0, pos) and [sign, neg), selected by the sign bit.
    Split(u64, u64),
}

pub fn classify(op: Relation, bytes: i16, other: Other) -> Test {
    use Relation::*;
    use Test::*;
    debug_assert!(matches!(bytes, 4 | 8) && op != Cmp);
    let sign = 1u64 << (8 * bytes - 1);
    let inf = if bytes == 4 {
        0x7f80_0000
    } else {
        0x7ff0_0000_0000_0000
    };
    let Other::Bits(raw) = other else {
        return match op {
            Lt | Gt => Fixed(false),
            _ => Ordered(op != Ne),
        };
    };
    let mag = raw & (sign - 1);
    let neg = raw & sign != 0;
    if mag > inf {
        return Fixed(op == Ne);
    }
    if matches!(op, Eq | Ne) {
        return if mag == 0 {
            Zero(op == Eq)
        } else {
            Equal(raw, op == Eq)
        };
    }
    // After a possible simultaneous reflection of both operands an
    // inequality is either a tail of one ray or a prefix of each ray.
    let less = matches!(op, Lt | Le);
    let strict = matches!(op, Lt | Gt);
    if (mag > 0 && neg == less) || (mag == 0 && strict) {
        let base = if less { sign } else { 0 };
        let low = base + mag + u64::from(strict);
        let end = base + inf + 1;
        if low == end {
            Fixed(false)
        } else if low + 1 == end {
            Equal(low, true)
        } else {
            Range(low, end)
        }
    } else {
        let bound = mag + u64::from(!strict);
        if bound == inf + 1 {
            Ordered(true)
        } else if less {
            Split(bound, sign + inf + 1)
        } else {
            Split(inf + 1, sign + bound)
        }
    }
}

#[derive(Clone, Copy)]
struct Frame {
    base: i16,
    bytes: i16,
    lane: i16,
    cpu: u16,
}

impl Frame {
    fn top(self) -> i16 {
        self.bytes - self.lane
    }

    fn prefix(self, s: &mut Segment) {
        if self.lane == 4 {
            s.emit(&[0x66]);
        }
    }
    fn load(self, s: &mut Segment, i: i16) {
        self.prefix(s);
        s.bp_operand(0x8b, 0, self.base + i);
    }

    // Group-1 (E)AX operation. The signed byte alternative is only
    // shorter for a dword. The accumulator opcode already saves ModR/M.
    fn imm(self, s: &mut Segment, ext: u8, value: u64) {
        self.prefix(s);
        let v = value as u32;
        if self.lane == 4 && (v as i8 as i32 as u32) == v {
            s.emit(&[0x83, 0xc0 | ext << 3, v as u8]);
        } else {
            s.emit(&[0x05 | ext << 3]);
            s.emit(&v.to_le_bytes()[..self.lane as usize]);
        }
    }
    fn or_low(self, s: &mut Segment, from: i16) {
        for i in (from..self.top()).step_by(self.lane as usize) {
            self.prefix(s);
            s.bp_operand(0x0b, 0, self.base + i);
        }
    }
    // CF = (low < limit). On the equality path comparing with one is
    // the common all-zero test at the infinity and signed-zero cuts.
    fn below(self, s: &mut Segment, n: i16, limit: u64) -> Result<(), String> {
        debug_assert!(limit > 0);
        if limit == 1 && n == self.top() && n > self.lane {
            self.load(s, 0);
            self.or_low(s, self.lane);
            self.imm(s, 7, 1);
        } else {
            let skip = (limit.trailing_zeros() / 16 * 2) as i16;
            s.emit(&compare::immediate_flags(
                self.base, n, self.cpu, limit, skip,
            )?);
        }
        Ok(())
    }
    // High lane is already in AX. Use the low part only on a high tie.
    fn finish(self, s: &mut Segment, limit: u64) -> Result<(), String> {
        let shift = 8 * self.top();
        self.imm(s, 7, limit >> shift);
        let lo = limit & ((1 << shift) - 1);
        if lo != 0 {
            s.branch(0x75, "done");
            self.below(s, self.top(), lo)?;
        }
        Ok(())
    }

    fn range(self, s: &mut Segment, lo: u64, end: u64) -> Result<u8, String> {
        let shift = 8 * self.top();
        let low = lo & ((1 << shift) - 1);
        debug_assert!(lo < end && end & ((1 << shift) - 1) == u64::from(shift != 0));
        // If both endpoints have suffix one, subtracting one changes
        // the high lane only when all low words are zero. A single
        // SBB implements that correction for the whole suffix.
        if low <= 1 {
            if low == 1 {
                self.below(s, self.top(), 1)?;
            }
            self.load(s, self.top());
            if shift == 0 && lo == 1 {
                self.prefix(s);
                s.emit(&[0x48]); // DEC EAX
            } else if low != 0 || lo >> shift != 0 {
                self.imm(s, if low == 1 { 3 } else { 5 }, lo >> shift);
            }
            // lo has a zero suffix: on the last high lane, accept
            // exactly the zero suffix, i.e. include infinity itself.
            self.finish(s, end - lo)?;
            return Ok(2);
        }
        // General case: either x < lo or x >= end makes CF true.
        self.below(s, self.bytes, lo)?;
        s.branch(0x72, "done");
        self.below(s, self.bytes, end)?;
        s.emit(&[0xf5]); // CMC
        Ok(3)
    }
    fn split(self, s: &mut Segment, pos: u64, neg: u64) -> Result<(), String> {
        let shift = self.top() * 8;
        // A single comparison against a nonnegative cutoff can reject
        // the rest of the positive half with signed JGE while unsigned
        // JB accepts its prefix. For a negative cutoff, interchange the
        // two outcomes. Both exits already leave the right bit in CF.
        let fits = |v: u64| (v.trailing_zeros() / 16 * 2) as i16 >= self.top();
        if fits(pos) || fits(neg) {
            let positive = fits(pos);
            let (first, second) = if positive { (pos, neg) } else { (neg, pos) };
            self.below(s, self.bytes, first)?;
            s.branch(if positive { 0x72 } else { 0x73 }, "done");
            s.branch(if positive { 0x7d } else { 0x7c }, "done");
            self.below(s, self.bytes, second)?;
            return Ok(());
        }
        self.load(s, self.top());
        if (pos ^ neg) & ((1 << shift) - 1) == 0 {
            // Identical suffixes: select the cutoff with the sign mask.
            // DX = pos ^ (sign_mask & (pos ^ neg)).
            let p = (pos >> shift) as u32;
            let delta = ((pos ^ neg) >> shift) as u32;
            self.prefix(s);
            s.emit(&[0x99]);
            for (op, value) in [(0xe2, delta), (0xf2, p)] {
                if value != 0 {
                    self.prefix(s);
                    s.emit(&[0x81, op]);
                    s.emit(&value.to_le_bytes()[..self.lane as usize]);
                }
            }
            self.prefix(s);
            s.emit(&[0x39, 0xd0]);
            let tail = pos & ((1 << shift) - 1);
            if tail != 0 {
                s.branch(0x75, "done");
                self.below(s, self.top(), tail)?;
            }
        } else {
            self.prefix(s);
            s.emit(&[0x85, 0xc0]);
            s.branch(0x78, "negative");
            self.finish(s, pos)?;
            s.relative(0xe9, "done");
            s.label("negative");
            self.finish(s, neg)?;
        }
        Ok(())
    }
}

/// Return a closed fragment and the Jcc/SETcc condition nibble. Neither
/// path touches the FPU, index registers or the stack.
pub fn emit(base: i16, bytes: i16, cpu: u16, test: Test) -> Result<(Vec<u8>, u8), String> {
    use Test::*;
    let f = Frame {
        base,
        bytes,
        cpu,
        lane: if cpu == 386 { 4 } else { 2 },
    };
    let mut s = Segment::default();
    let cc = match test {
        Fixed(value) => {
            s.emit(&[0x31, 0xc0]);
            if value { 4 } else { 5 }
        }
        Zero(eq) => {
            f.load(&mut s, f.top());
            f.prefix(&mut s);
            s.emit(&[0xd1, 0xe0]);
            f.or_low(&mut s, 0);
            if eq { 4 } else { 5 }
        }
        Equal(x, eq) => {
            s.emit(&compare::immediate_flags(base, bytes, cpu, x, 0)?);
            if eq { 4 } else { 5 }
        }
        Ordered(ok) => {
            f.load(&mut s, f.top());
            // SHL removes the sign. Compare the top lane with the
            // doubled infinity prefix and leave every low lane intact.
            f.prefix(&mut s);
            s.emit(&[0xd1, 0xe0]);
            let inf = if bytes == 4 {
                0x7f80_0000
            } else {
                0x7ff0_0000_0000_0000u64
            };
            f.finish(&mut s, (inf << 1) + if f.top() == 0 { 2 } else { 1 })?;
            if ok { 2 } else { 3 }
        }
        Range(lo, end) => f.range(&mut s, lo, end)?,
        Split(pos, neg) => {
            f.split(&mut s, pos, neg)?;
            2
        }
    };
    s.label("done");
    s.relax_branches_for(cpu)?;
    Ok((s.bytes, cc))
}

/// Size of the alternative by-value helper call at this use. Count
/// argument staging, CALL FAR, stack cleanup and the result test.
/// Give no credit for removing shared helper code or pooled constants.
pub fn call_budget(base: i16, bytes: i16, cpu: u16, other: Other, op: Relation) -> usize {
    let mem = |offset| 3 + usize::from(i8::try_from(offset).is_err());
    let frame = if bytes == 8 {
        let mut code = Segment::default();
        if crate::argument::frame(&mut code, cpu, false, base, 8) {
            code.bytes.len()
        } else {
            mem(base) + 12
        }
    } else if cpu == 386 {
        1 + mem(base)
    } else {
        mem(base) + mem(base + 2)
    };
    let pushed = match other {
        Other::Same => frame,
        Other::Bits(x) if bytes == 8 => {
            let mut code = Segment::default();
            if crate::argument::literal(&mut code, cpu, false, x.into(), 8) {
                code.bytes.len()
            } else {
                15
            }
        }
        Other::Bits(x) if cpu == 386 && i8::try_from(x as i32).is_ok() => 3,
        Other::Bits(x) if matches!(cpu, 186 | 286 | 386) => {
            let immediate = |v| 2 + usize::from(i8::try_from(v as i16).is_err());
            immediate(x) + immediate(x >> 16)
        }
        Other::Bits(_) => 6, // Two register initializations and two PUSHes.
    };
    let flags = if matches!(op, Relation::Eq | Relation::Ne | Relation::Le) {
        2
    } else {
        3
    };
    frame + pushed + 5 + 3 + flags
}
