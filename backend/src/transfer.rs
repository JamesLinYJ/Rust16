//! One-step wide casts and unary operations. A scalar input/output is in
//! AX or DX:AX (EAX for 32-bit inputs on 386). Wider lanes are BP-relative.
//! No scratch slots or other registers. Offsets refer to validated, nonwrapping
//! spans in a single stack frame. Flags are dead across the assignment.
use rust16::machine::Segment;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    Cast { signed: bool },
    Invert,
    Negate,
    FlipSign,
}

#[derive(Clone, Copy, Debug)]
pub struct Transfer {
    op: Op,
    from: i16,
    to: i16,
}

impl Transfer {
    pub fn select(op: Op, from: u64, to: u64) -> Option<Self> {
        let valid = match op {
            Op::Cast { .. } => {
                [1, 2, 4, 8, 16].contains(&from)
                    && [1, 2, 4, 8, 16].contains(&to)
                    && from != to
                    && from.max(to) >= 8
            }
            Op::Invert | Op::Negate => from == to && matches!(from, 8 | 16),
            Op::FlipSign => from == 8 && to == 8,
        };
        valid.then_some(Self {
            op,
            from: from as i16,
            to: to as i16,
        })
    }

    pub fn input_bytes(self) -> u64 {
        self.from as u64
    }
    pub fn output_bytes(self) -> u64 {
        self.to as u64
    }

    pub fn emit(self, code: &mut Segment, cpu: u16, src: Option<i16>, dst: Option<i16>) {
        debug_assert_eq!(src.is_some(), self.from > 4);
        debug_assert_eq!(dst.is_some(), self.to > 4);
        let lane = if cpu == 386 { 4 } else { 2 };
        let prefix = |code: &mut Segment| {
            if lane == 4 {
                code.emit(&[0x66]);
            }
        };
        let mem = |code: &mut Segment, op, reg, at| {
            prefix(code);
            code.bp_operand(op, reg, at);
        };
        let Some(dst) = dst else {
            // The result ABI is DX:AX even on 386. Never fetch discarded bits.
            let at = src.unwrap();
            if self.to == 1 {
                code.emit(&[0x31, 0xc0]);
                code.bp_operand(0x8a, 0, at);
            } else {
                code.bp_operand(0x8b, 0, at);
                if self.to == 4 {
                    code.bp_operand(0x8b, 2, at + 2);
                }
            }
            return;
        };

        let signed = matches!(self.op, Op::Cast { signed: true });
        let fill = |code: &mut Segment, from: i16| {
            prefix(code);
            if signed {
                code.emit(&[0x99]);
            } else {
                code.emit(&[0x31, 0xd2]);
            }
            for i in (from..self.to).step_by(lane as usize) {
                mem(code, 0x89, 2, dst + i);
            }
        };
        let Some(src) = src else {
            if self.from < lane {
                if lane == 4 {
                    // MOVSX/MOVZX EAX, AL/AX. Incoming high bits are arbitrary.
                    code.emit(&[
                        0x66,
                        0x0f,
                        0xb6 + u8::from(self.from == 2) + 8 * u8::from(signed),
                        0xc0,
                    ]);
                } else if signed {
                    code.emit(&[0x98]);
                } else {
                    code.emit(&[0x30, 0xe4]);
                }
            }
            mem(code, 0x89, 0, dst);
            if self.from > lane {
                mem(code, 0x89, 2, dst + 2);
                if signed {
                    code.emit(&[0x89, 0xd0]);
                }
            }
            fill(code, self.from.max(lane));
            return;
        };

        let n = self.from.min(self.to);
        let delta = i32::from(dst) - i32::from(src);
        let reverse = delta > 0 && delta < i32::from(n);
        let copy = |code: &mut Segment, invert: bool| {
            if src == dst && !invert {
                return;
            }
            for j in (0..n).step_by(lane as usize) {
                let i = if reverse { n - lane - j } else { j };
                if src == dst {
                    mem(code, 0xf7, 2, dst + i);
                } else {
                    mem(code, 0x8b, 0, src + i);
                    if invert {
                        prefix(code);
                        code.emit(&[0xf7, 0xd0]);
                    }
                    mem(code, 0x89, 0, dst + i);
                }
            }
        };
        match self.op {
            Op::Cast { .. } => {
                copy(code, false);
                if self.to > n {
                    // Read the copied sign lane before filling the tail. In
                    // forward order the final load is still in the accumulator.
                    if signed && (reverse || src == dst) {
                        mem(code, 0x8b, 0, dst + (n - lane));
                    }
                    fill(code, n);
                }
            }
            Op::FlipSign => {
                copy(code, false);
                code.bp_operand(0x81, 6, dst + 6);
                code.word(0x8000);
            }
            Op::Invert => copy(code, true),
            Op::Negate => {
                // Borrow must run from low to high. Only a right overlap
                // needs a preliminary backwards move into the output.
                let input = if reverse {
                    copy(code, false);
                    dst
                } else {
                    src
                };
                prefix(code);
                code.emit(&[0x31, 0xd2]);
                for i in (0..n).step_by(lane as usize) {
                    prefix(code);
                    code.emit(&[0x89, 0xd0]);
                    mem(code, if i == 0 { 0x2b } else { 0x1b }, 0, input + i);
                    mem(code, 0x89, 0, dst + i);
                }
            }
        }
    }
}
