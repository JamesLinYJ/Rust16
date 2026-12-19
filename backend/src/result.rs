//! Write the last complete value directly to the caller's hidden result.
//! The ABI has DF=0, DS=SS and a valid writable result disjoint from this
//! activation (including the by-value argument copies). Only BP-relative
//! inputs or already evaluated scalar registers are admitted. No caller
//! pointer is followed for the inputs. This code is terminal: SI, DI, BX,
//! CX and ES have the same call-clobbered status as in the old epilogue.
use crate::address::MemBase;
use crate::transfer::{Op, Transfer};
use crate::wide::Op as Alu;
use rust16::machine::Segment;

#[derive(Clone, Copy, Debug)]
pub enum ResultOp {
    Copy,
    Unary(Op),
    Binary(Alu),
}

#[derive(Clone, Copy, Debug)]
pub struct ResultPlan {
    from: i16,
    to: i16,
    op: ResultOp,
}

impl ResultPlan {
    pub fn select(op: ResultOp, from: u64, to: u64) -> Option<Self> {
        if !matches!(to, 8 | 16) {
            return None;
        }
        match op {
            ResultOp::Unary(u) => {
                Transfer::select(u, from, to)?;
            }
            _ if from != to => return None,
            _ => {}
        }
        Some(Self {
            from: from as i16,
            to: to as i16,
            op,
        })
    }

    /// The short LOOP adds one taken branch, plus two pointer increments
    /// for binary operators, on every word. Reserve it for minimum-size
    /// builds. REP MOVSW needs no software loop even in the speed profile.
    pub fn unroll(self, speed: bool, min_size: bool) -> bool {
        match self.op {
            ResultOp::Copy => false,
            ResultOp::Binary(_) | ResultOp::Unary(Op::Invert | Op::Negate) => !min_size,
            _ => speed,
        }
    }

    pub fn op(self) -> ResultOp {
        self.op
    }

    /// The input has already been fetched in AX or DX:AX. For frame inputs
    /// the offsets are resolved after the last stack slot has been assigned.
    pub fn emit(
        self,
        code: &mut Segment,
        cpu: u16,
        speed: bool,
        src: Option<i16>,
        rhs: Option<i16>,
    ) {
        debug_assert_eq!(src.is_some(), self.from > 4);
        debug_assert_eq!(rhs.is_some(), matches!(self.op, ResultOp::Binary(_)));
        code.bp_operand(0x8b, 7, 6); // DI = hidden output
        if let Some(at) = src
            && speed
            && (cpu == 386
                || matches!(
                    self.op,
                    ResultOp::Binary(_) | ResultOp::Unary(Op::Invert | Op::Negate)
                ))
        {
            self.unrolled(code, at, rhs, cpu == 386);
            return;
        }
        code.emit(&[0x1e, 0x07]); // ES = DS
        let Some(src) = src else {
            let signed = matches!(self.op, ResultOp::Unary(Op::Cast { signed: true }));
            if self.from == 1 {
                if signed {
                    code.emit(&[0x98]);
                } else {
                    code.emit(&[0x30, 0xe4]);
                }
            }
            code.emit(&[0xab]); // STOSW
            if self.from == 4 {
                code.emit(&[0x92, 0xab]);
            } // XCHG AX,DX; STOSW
            fill(
                code,
                self.to / 2 - if self.from == 4 { 2 } else { 1 },
                signed,
                speed,
            );
            return;
        };
        code.bp_operand(0x8d, 6, src);
        let words = self.from.min(self.to) / 2;
        match self.op {
            ResultOp::Copy | ResultOp::Unary(Op::Cast { .. } | Op::FlipSign) => {
                count(code, words);
                code.emit(&[0xf3, 0xa5]);
                match self.op {
                    ResultOp::Unary(Op::FlipSign) => {
                        MemBase::Reg(7, 0).emit(code, 0x81, 6, -2);
                        code.word(0x8000);
                    }
                    ResultOp::Unary(Op::Cast { signed }) if self.from < self.to => {
                        if signed {
                            MemBase::Reg(7, 0).emit(code, 0x8b, 0, -2);
                        }
                        fill(code, (self.to - self.from) / 2, signed, speed);
                    }
                    _ => {}
                }
            }
            op => {
                if let Some(second) = rhs {
                    code.bp_operand(0x8d, 3, second);
                }
                init_carry(code, op, false);
                count(code, words);
                let start = code.bytes.len();
                code.emit(&[0xad]); // LODSW
                if rhs.is_some() {
                    code.emit(&[alu(op, false), 0x07, 0x43, 0x43]); // [BX], INC preserves CF
                } else {
                    code.emit(&[0xf7, 0xd0]); // NOT preserves CF
                    if matches!(op, ResultOp::Unary(Op::Negate)) {
                        code.emit(&[0x11, 0xd0]);
                    }
                }
                code.emit(&[0xab]);
                let rel = i8::try_from(start as isize - code.bytes.len() as isize - 2).unwrap();
                code.emit(&[0xe2, rel as u8]);
            }
        }
    }

    fn unrolled(self, code: &mut Segment, src: i16, rhs: Option<i16>, dword: bool) {
        let step = if dword { 4 } else { 2 };
        let prefix = |code: &mut Segment| {
            if dword {
                code.emit(&[0x66]);
            }
        };
        let dst = MemBase::Reg(7, 0);
        if matches!(self.op, ResultOp::Unary(Op::Negate)) {
            init_carry(code, self.op, dword);
        }
        for off in (0..self.from.min(self.to)).step_by(step) {
            prefix(code);
            code.bp_operand(0x8b, 0, src + off);
            match self.op {
                ResultOp::Binary(_) => {
                    prefix(code);
                    code.bp_operand(alu(self.op, off == 0), 0, rhs.unwrap() + off);
                }
                ResultOp::Unary(Op::Invert | Op::Negate) => {
                    prefix(code);
                    code.emit(&[0xf7, 0xd0]);
                    if matches!(self.op, ResultOp::Unary(Op::Negate)) {
                        prefix(code);
                        code.emit(&[0x11, 0xd0]);
                    }
                }
                ResultOp::Unary(Op::FlipSign) if off == 4 => {
                    code.emit(&[0x66, 0x35, 0, 0, 0, 0x80]);
                }
                _ => {}
            }
            prefix(code);
            dst.emit(code, 0x89, 0, off);
        }
        if self.from < self.to {
            if matches!(self.op, ResultOp::Unary(Op::Cast { signed: true })) {
                code.emit(&[0x66, 0x99]);
            } else {
                code.emit(&[0x66, 0x31, 0xd2]);
            }
            for off in (self.from..self.to).step_by(4) {
                code.emit(&[0x66]);
                dst.emit(code, 0x89, 2, off);
            }
        }
    }
}

fn alu(op: ResultOp, first: bool) -> u8 {
    match op {
        ResultOp::Binary(Alu::Add) if first => 0x03,
        ResultOp::Binary(Alu::Sub) if first => 0x2b,
        ResultOp::Binary(Alu::Add) => 0x13,
        ResultOp::Binary(Alu::Sub) => 0x1b,
        ResultOp::Binary(Alu::Xor) => 0x33,
        ResultOp::Binary(Alu::Or) => 0x0b,
        ResultOp::Binary(Alu::And) => 0x23,
        _ => unreachable!(),
    }
}

fn init_carry(code: &mut Segment, op: ResultOp, dword: bool) {
    match op {
        ResultOp::Binary(Alu::Add | Alu::Sub) => code.emit(&[0xf8]),
        ResultOp::Unary(Op::Negate) => {
            if dword {
                code.emit(&[0x66]);
            }
            code.emit(&[0x31, 0xd2, 0xf9]); // zero + initial carry for NOT + 1
        }
        _ => {}
    }
}

fn count(code: &mut Segment, n: i16) {
    code.emit(&[0xb9]);
    code.word(n as u16);
}

fn fill(code: &mut Segment, n: i16, signed: bool, speed: bool) {
    if signed {
        code.emit(&[0x99, 0x92]);
    } else {
        code.emit(&[0x31, 0xc0]);
    }
    if n <= 5 || speed {
        for _ in 0..n {
            code.emit(&[0xab]);
        }
    } else {
        count(code, n);
        code.emit(&[0xf3, 0xab]);
    }
}
