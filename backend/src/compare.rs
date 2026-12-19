//! Wide scalar comparisons on BP operands. Only the most significant
//! differing limb determines the result. An ordered comparison against a
//! constant can discard zero low limbs of its strict upper threshold.
use crate::wide::Value;
use rust16::machine::Segment;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Relation {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    Cmp,
}

use Relation::*;

impl Relation {
    pub fn reverse(self) -> Self {
        match self {
            Lt => Gt,
            Le => Ge,
            Gt => Lt,
            Ge => Le,
            _ => self,
        }
    }
    fn cc(self, signed: bool) -> u8 {
        match self {
            Eq => 0x74,
            Ne => 0x75,
            Lt => {
                if signed {
                    0x7c
                } else {
                    0x72
                }
            }
            Ge => {
                if signed {
                    0x7d
                } else {
                    0x73
                }
            }
            Le => {
                if signed {
                    0x7e
                } else {
                    0x76
                }
            }
            Gt => {
                if signed {
                    0x7f
                } else {
                    0x77
                }
            }
            Cmp => unreachable!(),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cut {
    Fixed(bool),
    Sign { negative: bool },
    Compare { op: Relation, rhs: u128, skip: i16 },
}

/// XOR the sign bit to rank bit patterns in signed order. Strict and
/// inclusive endpoints are converted in that order, with explicit handling
/// of the two ends. Never use wrapping successor at the maximum rank.
pub fn cut(op: Relation, rhs: u128, bytes: i16, signed: bool) -> Cut {
    debug_assert!(matches!(bytes, 8 | 16));
    let mask = u128::MAX >> (128 - bytes * 8);
    let sign = if signed { 1u128 << (bytes * 8 - 1) } else { 0 };
    let rhs = rhs & mask;
    if matches!(op, Eq | Ne | Cmp) {
        return Cut::Compare { op, rhs, skip: 0 };
    }
    let less = matches!(op, Lt | Le);
    let mut rank = rhs ^ sign;
    if matches!(op, Le | Gt) {
        if rank == mask {
            return Cut::Fixed(less);
        }
        rank += 1;
    }
    if rank == 0 {
        return Cut::Fixed(!less);
    }
    let threshold = rank ^ sign;
    if threshold == 0 {
        return Cut::Sign { negative: less };
    }
    let skip = (threshold.trailing_zeros() / 16 * 2) as i16;
    // Exact quotient zero test, e.g. x <= u32::MAX.
    if !signed && threshold >> (skip * 8) == 1 {
        return Cut::Compare {
            op: if less { Eq } else { Ne },
            rhs: 0,
            skip,
        };
    }
    Cut::Compare {
        op: if less { Lt } else { Ge },
        rhs: threshold,
        skip,
    }
}

#[derive(Clone, Copy)]
struct Test {
    op: Relation,
    a: i16,
    b: Value,
    bytes: i16,
    skip: i16,
    signed: bool,
    dword: bool,
}

fn prefix(code: &mut Segment, n: i16) {
    if n == 4 {
        code.emit(&[0x66]);
    }
}
fn constant(code: &mut Segment, v: u8) {
    if v == 0 {
        code.emit(&[0x31, 0xc0]);
    } else {
        code.emit(&[0xb8, v, 0]);
    }
}
fn materialize(code: &mut Segment, op: Relation, signed: bool, dword: bool) {
    let cc = op.cc(signed);
    if dword {
        code.emit(&[0x0f, 0x90 + (cc & 15), 0xc0, 0x30, 0xe4]);
    } else if cc == 0x72 || cc == 0x73 {
        code.emit(&[0x19, 0xc0]); // CF -> 0 or -1
        if cc == 0x72 {
            code.emit(&[0xf7, 0xd8]);
        } else {
            code.emit(&[0x40]);
        }
    } else {
        // MOV leaves the predicate intact. The taken branch skips DEC AX.
        code.emit(&[0xb8, 1, 0, cc, 1, 0x48]);
    }
}

impl Test {
    fn lane(self, end: i16) -> i16 {
        if self.dword && end - self.skip >= 4 {
            4
        } else {
            2
        }
    }

    fn compare(self, code: &mut Segment, i: i16, n: i16) {
        prefix(code, n);
        match self.b {
            Value::Frame(b) => {
                code.bp_operand(0x8b, 0, self.a + i);
                prefix(code, n);
                code.bp_operand(0x3b, 0, b + i);
            }
            Value::Imm(v) => {
                let v = (v >> (i * 8)) as u32;
                let short = if n == 4 {
                    v as i8 as i32 as u32 == v
                } else {
                    v as i8 as i16 as u16 == v as u16
                };
                code.bp_operand(if short { 0x83 } else { 0x81 }, 7, self.a + i);
                code.emit(&v.to_le_bytes()[..if short { 1 } else { n as usize }]);
            }
        }
    }

    fn tests_zero(self) -> bool {
        matches!(self.op, Eq | Ne) && self.b == Value::Imm(0)
    }

    fn zero(self, code: &mut Segment) {
        let n = self.lane(self.bytes);
        if self.bytes - self.skip == n {
            self.compare(code, self.skip, n);
            return;
        }
        // OR reduces the entire retained suffix. If it starts with a lone
        // 16-bit limb, zero-extend that limb before the first 32-bit OR.
        let mut at = self.skip;
        if self.dword && (self.bytes - at) % 4 != 0 {
            code.emit(&[0x66, 0x0f]);
            code.bp_operand(0xb7, 0, self.a + at);
            at += 2;
        }
        while at < self.bytes {
            prefix(code, n);
            code.bp_operand(if at == self.skip { 0x8b } else { 0x0b }, 0, self.a + at);
            at += n;
        }
    }

    fn signed_split(self) -> bool {
        self.signed && !matches!(self.op, Eq | Ne) && self.bytes - self.skip > self.lane(self.bytes)
    }

    fn lex_prefix(self, flags_only: bool) -> Segment {
        let mut code = Segment::default();
        let split = self.signed_split();
        let mut end = self.bytes;
        while end > self.skip {
            let n = self.lane(end);
            let i = end - n;
            self.compare(&mut code, i, n);
            if split && end == self.bytes {
                if flags_only {
                    // When the high signed lanes differ, ZF=0. Convert SF xor
                    // OF to CF without altering ZF, so *one* unsigned Jcc is
                    // valid whether the difference is high or low.
                    code.branch(0x74, "lower");
                    code.emit(&[0xf8]); // CLC
                    code.branch(0x7f, "flags"); // JG
                    code.emit(&[0xf9]); // STC
                    code.relative(0xe9, "flags");
                    code.label("lower");
                } else {
                    code.branch(0x7c, "less");
                    code.branch(0x7f, "more");
                }
            } else if i > self.skip {
                // Every remaining comparison is unsigned. JNE preserves
                // CF/ZF of the first unequal pair for the common decision.
                code.branch(0x75, "flags");
            }
            end = i;
        }
        code.label("flags");
        code
    }

    fn lex_value(self) -> Result<Vec<u8>, String> {
        let mut code = self.lex_prefix(false);
        let split = self.signed_split();
        if self.op == Cmp {
            code.branch(Lt.cc(self.signed && !split), "less");
            code.branch(Gt.cc(self.signed && !split), "more");
            constant(&mut code, 0);
            code.relative(0xe9, "done");
            code.label("less");
            constant(&mut code, 255);
            code.relative(0xe9, "done");
            code.label("more");
            constant(&mut code, 1);
        } else if split {
            let lt = matches!(self.op, Lt | Le);
            code.branch(self.op.cc(false), "yes");
            code.label(if lt { "more" } else { "less" });
            constant(&mut code, 0);
            code.relative(0xe9, "done");
            code.label(if lt { "less" } else { "more" });
            code.label("yes");
            constant(&mut code, 1);
        } else {
            materialize(&mut code, self.op, self.signed, self.dword);
        }
        code.label("done");
        // This fragment is embedded in a larger function. Resolve only
        // the local branches here and leave OMF serialization to the caller.
        code.relax_branches_for(if self.dword { 386 } else { 86 })?;
        Ok(code.bytes)
    }

    /// For size builds compare the actual length to a branch-free
    /// borrow chain. Only strict less and its complement consume CF or
    /// SF xor OF. The high SBB's ZF is not a full-width equality test.
    fn borrow(self) -> Option<(Segment, Relation)> {
        let Value::Frame(b) = self.b else {
            return None;
        };
        let (a, b, op) = match self.op {
            Lt | Ge => (self.a, b, self.op),
            Gt | Le => (b, self.a, self.op.reverse()),
            _ => return None,
        };
        let mut code = Segment::default();
        let n = if self.dword { 4 } else { 2 };
        for i in (0..self.bytes).step_by(n as usize) {
            prefix(&mut code, n);
            code.bp_operand(0x8b, 0, a + i);
            prefix(&mut code, n);
            code.bp_operand(if i == 0 { 0x3b } else { 0x1b }, 0, b + i);
        }
        Some((code, op))
    }
}

enum Prepared {
    Fixed(u8),
    Sign { top: i16, negative: bool },
    General { test: Test, negate_order: bool },
}

fn prepare(
    op: Relation,
    signed: bool,
    bytes: i16,
    cpu: u16,
    mut a: Value,
    mut b: Value,
) -> Prepared {
    debug_assert!(matches!(bytes, 8 | 16));
    let mut op = op;
    let reverse = matches!(a, Value::Imm(_));
    if reverse {
        std::mem::swap(&mut a, &mut b);
        op = op.reverse();
    }
    let Value::Frame(base) = a else {
        let (Value::Imm(x), Value::Imm(y)) = (a, b) else {
            unreachable!()
        };
        let key = |v: u128| {
            (v & (u128::MAX >> (128 - bytes * 8)))
                ^ if signed { 1u128 << (bytes * 8 - 1) } else { 0 }
        };
        let (x, y) = (key(x), key(y));
        let value = match op {
            Eq => (x == y) as u8,
            Ne => (x != y) as u8,
            Lt => (x < y) as u8,
            Le => (x <= y) as u8,
            Gt => (x > y) as u8,
            Ge => (x >= y) as u8,
            Cmp => y.cmp(&x) as i8 as u8,
        };
        return Prepared::Fixed(value);
    };
    let mut skip = 0;
    if let Value::Imm(bits) = b {
        match cut(op, bits, bytes, signed) {
            Cut::Fixed(v) => return Prepared::Fixed(v as u8),
            Cut::Sign { negative } => {
                return Prepared::Sign {
                    top: base + bytes - 2,
                    negative,
                };
            }
            Cut::Compare {
                op: rel,
                rhs,
                skip: n,
            } => {
                op = rel;
                b = Value::Imm(rhs);
                skip = n;
            }
        }
    }
    let test = Test {
        op,
        a: base,
        b,
        bytes,
        skip,
        signed,
        dword: cpu == 386,
    };
    Prepared::General {
        test,
        negate_order: reverse && op == Cmp,
    }
}

/// AX holds a zero-extended bool or Ordering (0xff/0/1).
/// No input is changed. Arithmetic flags may be clobbered.
pub fn emit(
    op: Relation,
    signed: bool,
    bytes: i16,
    cpu: u16,
    min_size: bool,
    a: Value,
    b: Value,
) -> Result<Vec<u8>, String> {
    let mut code = Segment::default();
    match prepare(op, signed, bytes, cpu, a, b) {
        Prepared::Fixed(v) => constant(&mut code, v),
        Prepared::Sign { top, negative } => {
            code.bp_operand(0x8b, 0, top);
            // CWD then XCHG AX,DX. AX = -1 when the sign bit is set.
            code.emit(&[0x99, 0x92]);
            if negative {
                code.emit(&[0xf7, 0xd8]);
            } else {
                code.emit(&[0x40]);
            }
        }
        Prepared::General { test, .. } if test.tests_zero() => {
            test.zero(&mut code);
            materialize(&mut code, test.op, false, test.dword);
        }
        Prepared::General { test, negate_order } => {
            let mut out = test.lex_value()?;
            if min_size && let Some((mut short, relation)) = test.borrow() {
                materialize(&mut short, relation, signed, test.dword);
                if short.bytes.len() < out.len() {
                    out = short.bytes;
                }
            }
            if negate_order {
                out.extend([0xf6, 0xd8]);
            }
            return Ok(out);
        }
    }
    Ok(code.bytes)
}

/// A known outcome or a local fragment whose flags feed a single Jcc.
/// The caller controls fallthrough, assertion failure and branch relaxation.
pub enum Branch {
    Fixed(bool),
    Flags { bytes: Vec<u8>, opcode: u8 },
}

pub fn branch(
    op: Relation,
    signed: bool,
    bytes: i16,
    cpu: u16,
    min_size: bool,
    a: Value,
    b: Value,
) -> Result<Branch, String> {
    if op == Cmp {
        return Err("Ordering is not a boolean branch condition".into());
    }
    let mut code = Segment::default();
    let opcode = match prepare(op, signed, bytes, cpu, a, b) {
        Prepared::Fixed(v) => return Ok(Branch::Fixed(v != 0)),
        Prepared::Sign { top, negative } => {
            code.bp_operand(0x83, 7, top); // CMP word [BP + top], 0
            code.emit(&[0]);
            if negative { Lt } else { Ge }.cc(true)
        }
        Prepared::General { test, .. } if test.tests_zero() => {
            test.zero(&mut code);
            test.op.cc(false)
        }
        Prepared::General { test, .. } => {
            code = test.lex_prefix(true);
            code.relax_branches_for(cpu)?;
            if min_size
                && let Some((short, relation)) = test.borrow()
                && short.bytes.len() < code.bytes.len()
            {
                return Ok(Branch::Flags {
                    bytes: short.bytes,
                    opcode: relation.cc(signed),
                });
            }
            test.op.cc(signed && !test.signed_split())
        }
    };
    Ok(Branch::Flags {
        bytes: code.bytes,
        opcode,
    })
}

/// Set unsigned CF and ZF by comparing the retained frame prefix with
/// a raw immediate. When dropping low words only CF is meaningful for
/// the original value, and the threshold must have zeros there.
pub fn immediate_flags(
    base: i16,
    bytes: i16,
    cpu: u16,
    rhs: u64,
    skip: i16,
) -> Result<Vec<u8>, String> {
    debug_assert!(matches!(bytes, 2 | 4 | 6 | 8));
    debug_assert!(skip >= 0 && skip < bytes && skip % 2 == 0);
    debug_assert!(skip == 0 || rhs.trailing_zeros() >= skip as u32 * 8);
    let mut code = Test {
        op: Relation::Lt,
        a: base,
        b: Value::Imm(u128::from(rhs)),
        bytes,
        skip,
        signed: false,
        dword: cpu == 386,
    }
    .lex_prefix(true);
    code.relax_branches_for(cpu)?;
    Ok(code.bytes)
}
