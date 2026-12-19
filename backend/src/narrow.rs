//! Variable unsigned arithmetic when one operand fits a single hardware
//! digit. Bounds come from MIR. The selector proposes a digit count and the
//! checker independently validates the omitted prefix before code emission.
//! No signed division, zero divisor or path-dependent assumption is accepted.
use crate::integer::{Interval, Op, Width};
use rust16::machine::Segment;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reduction {
    Zero,
    Dividend,
    Digits(Digits),
}

/// All lengths and offsets are in bytes. For division, active counts the
/// quotient digits, not the dividend digits. An additional high digit can
/// be the initial remainder. For multiplication it counts input digits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Digits {
    op: Op,
    bytes: i16,
    step: i16,
    active: i16,
    high: bool,
    swap: bool,
}

fn above(x: u128, bytes: i16) -> u128 {
    x.checked_shr(8 * bytes as u32).unwrap_or(0)
}

impl Reduction {
    pub fn select(bytes: u64, cpu: u16, op: Op, a: Interval, b: Interval) -> Option<Self> {
        let out = match op {
            Op::Div if a.hi < b.lo => Self::Zero,
            Op::Rem if a.hi < b.lo => Self::Dividend,
            Op::Mul if a.hi == 0 || b.hi == 0 => Self::Zero,
            Op::Mul | Op::Div | Op::Rem if matches!(bytes, 4 | 8 | 16) => {
                let step = if cpu == 386 { 4 } else { 2 };
                let bytes = bytes as i16;
                if bytes == step {
                    return None;
                }
                let swap = op == Op::Mul && a.hi < b.hi;
                let (x, d) = if swap { (b, a) } else { (a, b) };
                if above(d.hi, step) != 0 {
                    return None;
                }
                let largest = if op == Op::Mul {
                    x.hi
                } else {
                    x.hi.checked_div(d.lo)?
                };
                let active = ((u128::BITS - largest.leading_zeros()) as i16 + step * 8 - 1)
                    / (step * 8)
                    * step;
                Self::Digits(Digits {
                    op,
                    bytes,
                    step,
                    active,
                    high: above(x.hi, active) != 0,
                    swap,
                })
            }
            _ => return None,
        };
        out.valid(bytes, cpu, op, a, b).then_some(out)
    }

    /// Do not depend on the selector's leading-zero calculation or division.
    /// The high part of every admissible dividend must be strictly below
    /// every divisor. A skipped high part of a product must be zero.
    pub fn valid(self, bytes: u64, cpu: u16, op: Op, a: Interval, b: Interval) -> bool {
        let Some(w) = Width::new(bytes) else {
            return false;
        };
        if [a, b].iter().any(|x| x.lo > x.hi || x.hi > w.domain().hi) {
            return false;
        }
        let Self::Digits(p) = self else {
            return match self {
                Self::Zero if op == Op::Mul => a.hi == 0 || b.hi == 0,
                Self::Zero => op == Op::Div && a.hi < b.lo,
                Self::Dividend => op == Op::Rem && a.hi < b.lo,
                _ => false,
            };
        };
        if !matches!(op, Op::Mul | Op::Div | Op::Rem)
            || p.op != op
            || !matches!(bytes, 4 | 8 | 16)
            || p.bytes != bytes as i16
            || p.step != (if cpu == 386 { 4 } else { 2 })
            || p.bytes <= p.step
            || p.active <= 0
            || p.active > p.bytes
            || p.active % p.step != 0
            || (p.swap && op != Op::Mul)
        {
            return false;
        }
        let (x, d) = if p.swap { (b, a) } else { (a, b) };
        let r = above(x.hi, p.active);
        above(d.hi, p.step) == 0
            && (p.high == (r > 0))
            && (if op == Op::Mul { r == 0 } else { r < d.lo })
    }
}

pub struct Template {
    pub bytes: Vec<u8>,
    pub looped: bool,
}

impl Digits {
    pub fn swap(self) -> bool {
        self.swap
    }
    pub fn bytes(self) -> i16 {
        self.bytes
    }
    pub fn count(self) -> i16 {
        self.active / self.step
    }

    /// Short scalar outputs live in DX:AX. Wider outputs are streamed
    /// through BP-relative slots. Read the coefficient before any write.
    /// Reject partial overlaps and nonrepresentable offsets atomically.
    pub fn template(self, a: i16, d: i16, out: Option<i16>, speed: bool) -> Option<Template> {
        a.checked_add(self.bytes - 1)?;
        d.checked_add(self.step - 1)?;
        let mut stream = Segment::default();
        if self.bytes == 4 {
            if out.is_some() {
                return None;
            }
            self.scalar(&mut stream, a, d);
        } else {
            let dst = out?;
            dst.checked_add(self.bytes - 1)?;
            if a != dst && a.abs_diff(dst) < self.bytes as u16 {
                return None;
            }
            self.stream(&mut stream, a, d, dst, false);
            if !speed && self.count() > 1 {
                let mut indexed = Segment::default();
                self.stream(&mut indexed, a, d, dst, true);
                if indexed.bytes.len() < stream.bytes.len() {
                    return Some(Template {
                        bytes: indexed.bytes,
                        looped: true,
                    });
                }
            }
        }
        Some(Template {
            bytes: stream.bytes,
            looped: false,
        })
    }

    fn scalar(self, code: &mut Segment, a: i16, d: i16) {
        if self.op == Op::Mul {
            if self.count() == 1 {
                code.bp_operand(0x8b, 0, a);
                code.bp_operand(0xf7, 4, d);
            } else {
                code.bp_operand(0x8b, 3, d);
                code.bp_operand(0x8b, 0, a);
                code.bp_operand(0x8b, 2, a + 2);
                code.emit(crate::integer::MUL32_WORD);
            }
            return;
        }
        if self.active == 4 {
            code.bp_operand(0x8b, 3, d);
            code.bp_operand(0x8b, 0, a + 2);
            code.emit(&[0x31, 0xd2, 0xf7, 0xf3]); // high quotient, DX = remainder
            if self.op == Op::Div {
                code.emit(&[0x89, 0xc1]);
            }
            code.bp_operand(0x8b, 0, a);
            code.emit(&[0xf7, 0xf3]);
        } else {
            if self.high {
                code.bp_operand(0x8b, 2, a + 2);
            } else {
                code.emit(&[0x31, 0xd2]);
            }
            code.bp_operand(0x8b, 0, a);
            code.bp_operand(0xf7, 6, d);
        }
        if self.op == Op::Rem {
            code.emit(&[0x92]);
        }
        if self.op == Op::Rem || self.active == 2 {
            code.emit(&[0x31, 0xd2]);
        } else {
            code.emit(&[0x89, 0xca]);
        }
    }

    fn stream(self, code: &mut Segment, a: i16, d: i16, dst: i16, indexed: bool) {
        let prefix = |c: &mut Segment| {
            if self.step == 4 {
                c.emit(&[0x66]);
            }
        };
        let insn = |c: &mut Segment, b: &[u8]| {
            prefix(c);
            c.emit(b);
        };
        let mem = |c: &mut Segment, op: u8, reg: u8, off: i16| {
            prefix(c);
            c.bp_operand(op, reg, off);
        };
        let offsets = (0..self.active).step_by(self.step as usize);
        mem(code, 0x8b, 3, d);
        let mut written = self.active;
        if indexed {
            indexed_digit(code, self.op, a, dst, self.step, self.active, self.high);
        } else if self.op == Op::Mul {
            for i in offsets {
                mem(code, 0x8b, 0, a + i);
                insn(code, &[0xf7, 0xe3]); // DX:AX = AX * BX
                if i > 0 {
                    insn(code, &[0x01, 0xc8]);
                    if i + self.step < self.bytes {
                        insn(code, &[0x83, 0xd2, 0]);
                    }
                }
                mem(code, 0x89, 0, dst + i);
                if i + self.step < self.active {
                    insn(code, &[0x89, 0xd1]);
                }
            }
        } else {
            if self.high {
                mem(code, 0x8b, 2, a + self.active);
            } else {
                insn(code, &[0x31, 0xd2]);
            }
            for i in offsets.rev() {
                mem(code, 0x8b, 0, a + i);
                insn(code, &[0xf7, 0xf3]); // DX:AX / BX
                if self.op == Op::Div {
                    mem(code, 0x89, 0, dst + i);
                }
            }
        }
        if self.op == Op::Rem {
            mem(code, 0x89, 2, dst);
            written = self.step;
        } else if self.op == Op::Mul && self.active < self.bytes {
            mem(code, 0x89, 2, dst + self.active);
            written += self.step;
        }
        if written < self.bytes {
            insn(code, &[0x31, 0xd2]);
            for i in (written..self.bytes).step_by(self.step as usize) {
                mem(code, 0x89, 2, dst + i);
            }
        }
    }
}

/// BX holds the multiplier or divisor. The saved index is 16 bits even
/// for 386 dword arithmetic. Its signed countdown never underflows past -4.
pub fn indexed_digit(
    code: &mut Segment,
    op: Op,
    a: i16,
    dst: i16,
    step: i16,
    active: i16,
    high: bool,
) {
    debug_assert!(matches!(step, 2 | 4) && active > 0 && active <= 16 && active % step == 0);
    let prefix = |c: &mut Segment| {
        if step == 4 {
            c.emit(&[0x66]);
        }
    };
    let insn = |c: &mut Segment, b: &[u8]| {
        prefix(c);
        c.emit(b);
    };
    let mem = |c: &mut Segment, opcode: u8, off: i16| {
        prefix(c);
        if let Ok(d) = i8::try_from(off) {
            c.emit(&[opcode, 0x42, d as u8]); // AX, [BP+SI+disp8] or reverse
        } else {
            c.emit(&[opcode, 0x82]);
            c.word(off as u16);
        }
    };
    code.emit(&[0x56]);
    if op == Op::Mul {
        code.emit(&[0x31, 0xf6]); // xor si,si
        insn(code, &[0x31, 0xc9]);
    } else {
        code.emit(&[0xbe, (active - step) as u8, 0]);
        if high {
            prefix(code);
            code.bp_operand(0x8b, 2, a + active);
        } else {
            insn(code, &[0x31, 0xd2]);
        }
    }
    let start = code.bytes.len();
    mem(code, 0x8b, a);
    let branch = if op == Op::Mul {
        insn(code, &[0xf7, 0xe3]);
        insn(code, &[0x01, 0xc8]);
        insn(code, &[0x83, 0xd2, 0]);
        insn(code, &[0x89, 0xd1]);
        mem(code, 0x89, dst);
        if step == 2 {
            code.emit(&[0x46, 0x46]);
        } else {
            code.emit(&[0x83, 0xc6, 4]);
        }
        code.emit(&[0x83, 0xfe, active as u8]);
        0x72
    } else {
        insn(code, &[0xf7, 0xf3]);
        if op == Op::Div {
            mem(code, 0x89, dst);
        }
        if step == 2 {
            code.emit(&[0x4e, 0x4e]);
        } else {
            code.emit(&[0x83, 0xee, 4]);
        }
        0x79
    };
    let back = i8::try_from(-2 - (code.bytes.len() - start) as isize).expect("bounded digit loop");
    code.emit(&[branch, back as u8, 0x5e]);
}
