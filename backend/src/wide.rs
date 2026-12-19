//! Register and frame templates for 64- and 128-bit integer operations.
//! The operands are immutable until the result is written. Frame aliases
//! must either be exact (read the current limb before storing it) or
//! disjoint. Other placements are staged by the caller.
use rust16::machine::Segment;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Value {
    Frame(i16),
    Imm(u128),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Op {
    Add,
    Sub,
    And,
    Or,
    Xor,
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Shift {
    Left,
    Logical,
    Arithmetic,
}

/// Sizes in bytes. Use dword operations only on targets that have them.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Wide {
    bytes: i16,
    step: i16,
}

impl Wide {
    pub fn new(words: i16, cpu: u16) -> Self {
        debug_assert!(matches!(words, 4 | 8));
        Self {
            bytes: words * 2,
            step: if cpu == 386 { 4 } else { 2 },
        }
    }

    pub fn safe_destination(self, dst: i16, a: Value, b: Value) -> bool {
        [a, b].into_iter().all(|src| match src {
            Value::Frame(off) => dst == off || dst.abs_diff(off) >= self.bytes as u16,
            Value::Imm(_) => true,
        })
    }

    fn prefix(self, code: &mut Segment) {
        if self.step == 4 {
            code.emit(&[0x66]);
        }
    }

    fn mask(self) -> u32 {
        if self.step == 4 { u32::MAX } else { 0xffff }
    }

    fn immediate(self, code: &mut Segment, bits: u32) {
        code.emit(&bits.to_le_bytes()[..self.step as usize]);
    }

    fn short(self, bits: u32) -> bool {
        (bits as i8 as i32 as u32 & self.mask()) == bits
    }

    fn load(self, code: &mut Segment, a: Value, byte: i16) {
        self.prefix(code);
        match a {
            Value::Frame(off) => code.bp_operand(0x8b, 0, off + byte),
            Value::Imm(bits) => {
                // MOV preserves carry even if the limb is zero.
                code.emit(&[0xb8]);
                self.immediate(code, (bits >> (byte * 8)) as u32);
            }
        }
    }

    /// Push high limbs first to match the ordinary 16-bit argument ABI.
    /// Constant shift in little-endian limbs. Walk towards the end that
    /// supplies the fill bits so every source is read before an aliasing
    /// store. On 386 a double shift consumes the adjacent dword, retained
    /// in EDX for the next iteration. No shift count reaches the lane width.
    pub fn fixed_shift(self, code: &mut Segment, dst: i16, src: i16, op: Shift, n: u8) -> bool {
        debug_assert!(self.safe_destination(dst, Value::Frame(src), Value::Imm(0)));
        debug_assert!(i16::from(n) < self.bytes * 8);
        if n == 0 && dst == src {
            return true;
        }
        let left = op == Shift::Left;
        let step = self.step;
        let r = n % (step as u8 * 8);
        let pad = i16::from(n / (step as u8 * 8)) * step;
        let keep = self.bytes - pad;
        let (from, to) = if left {
            (src, dst + pad)
        } else {
            (src + pad, dst)
        };
        let shift_rm = match op {
            Shift::Left => 0xe0,
            Shift::Logical => 0xe8,
            Shift::Arithmetic => 0xf8,
        };
        if step == 2 && r != 0 && keep > step {
            // An unbroken carry chain can operate directly on an exact
            // alias for a one-bit shift without extra scratch registers.
            if n != 1 {
                return false;
            }
            for i in (0..keep).step_by(2) {
                let off = if left { i } else { keep - 2 - i };
                let group = if i == 0 {
                    (shift_rm >> 3) & 7
                } else if left {
                    2
                } else {
                    3
                };
                if dst == src {
                    code.bp_operand(0xd1, group, dst + off);
                } else {
                    code.bp_operand(0x8b, 0, src + off);
                    code.emit(&[0xd1, 0xc0 | (group << 3)]);
                    code.bp_operand(0x89, 0, dst + off);
                }
            }
            return true;
        }

        for i in (0..keep).step_by(step as usize) {
            let off = if left { keep - step - i } else { i };
            if i == 0 || r == 0 {
                self.load(code, Value::Frame(from), off);
            } else {
                code.emit(&[0x66, 0x92]); // xchg eax, edx
            }
            if r != 0 && i + step < keep {
                let neighbor = if left { off - step } else { off + step };
                code.emit(&[0x66]);
                code.bp_operand(0x8b, 2, from + neighbor);
                code.emit(&[0x66, 0x0f, if left { 0xa4 } else { 0xac }, 0xd0, r]);
            } else if r != 0 {
                if step == 4 {
                    code.emit(&[0x66, 0xc1, shift_rm, r]);
                } else if r == 1 {
                    code.emit(&[0xd1, shift_rm]);
                } else {
                    code.emit(&[0xb1, r, 0xd3, shift_rm]);
                }
            }
            self.prefix(code);
            code.bp_operand(0x89, 0, to + off);
        }
        if pad != 0 {
            self.prefix(code);
            if op == Shift::Arithmetic {
                code.emit(&[0x99]); // cwd/cdq of the highest surviving limb
            } else {
                code.emit(&[0x31, 0xd2]); // xor dx,dx or xor edx,edx
            }
            let base = if left { dst } else { dst + keep };
            for i in (0..pad).step_by(step as usize) {
                self.prefix(code);
                code.bp_operand(0x89, 2, base + i);
            }
        }
        true
    }

    pub fn push(self, code: &mut Segment, src: i16) {
        for byte in (0..self.bytes).step_by(self.step as usize).rev() {
            self.prefix(code);
            code.bp_operand(0xff, 6, src + byte);
        }
    }

    /// Produce an integer result, leaving the final CF and OF valid for
    /// checked or saturating add/subtract. All intervening moves preserve
    /// the carry chain. An exact alias can be updated in memory.
    pub fn binary(self, code: &mut Segment, op: Op, dst: i16, mut a: Value, mut b: Value) {
        debug_assert!(self.safe_destination(dst, a, b));
        if op != Op::Sub
            && (b == Value::Frame(dst) || matches!((a, b), (Value::Imm(_), Value::Frame(_))))
        {
            std::mem::swap(&mut a, &mut b);
        }
        let inplace = a == Value::Frame(dst);
        for byte in (0..self.bytes).step_by(self.step as usize) {
            // Group-1 r/m,reg opcode base. Group-1 immediates use the
            // same three operation bits in the ModRM reg field.
            let base = match op {
                Op::Add if byte == 0 => 0x00,
                Op::Add => 0x10,
                Op::Sub if byte == 0 => 0x28,
                Op::Sub => 0x18,
                Op::And => 0x20,
                Op::Or => 0x08,
                Op::Xor => 0x30,
            };
            let at = dst + byte;
            if inplace && let Value::Frame(_) = b {
                self.load(code, b, byte);
                self.prefix(code);
                code.bp_operand(base | 1, 0, at);
                continue;
            }
            if !inplace {
                self.load(code, a, byte);
            }
            match b {
                Value::Frame(off) => {
                    self.prefix(code);
                    code.bp_operand(base | 3, 0, off + byte);
                }
                Value::Imm(bits) => {
                    let v = (bits >> (byte * 8)) as u32 & self.mask();
                    let identity = match op {
                        Op::And => v == self.mask(),
                        Op::Or | Op::Xor => v == 0,
                        Op::Add | Op::Sub => false,
                    };
                    if !identity {
                        let short = self.short(v);
                        self.prefix(code);
                        if inplace {
                            code.bp_operand(if short { 0x83 } else { 0x81 }, base >> 3, at);
                        } else if short {
                            code.emit(&[0x83, 0xc0 | base]);
                        } else {
                            code.emit(&[base | 5]);
                        }
                        if short {
                            code.emit(&[v as u8]);
                        } else {
                            self.immediate(code, v);
                        }
                    }
                }
            }
            if !inplace {
                self.prefix(code);
                code.bp_operand(0x89, 0, at);
            }
        }
    }
}

/// A single nonzero base-65536 digit times an integral number of words.
/// Products are modular. Only unsigned divisions use the digit recurrence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ScaleOp {
    Mul,
    Div,
    Rem,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum ScaleKind {
    Zero,
    Negate,
    Fixed(Shift, u8),
    Mask(u8),
    Digit(ScaleOp, u16, i16),
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Scale {
    wide: Wide,
    kind: ScaleKind,
    looped: bool,
    min_overflow: bool,
}

impl Wide {
    pub fn scale(self, op: ScaleOp, signed: bool, bits: u128, speed: bool) -> Option<Scale> {
        use ScaleKind::*;
        let width = self.bytes as u32 * 8;
        let max = u128::MAX >> (128 - width);
        if bits > max {
            return None;
        }
        let kind = if bits == 0 {
            if op != ScaleOp::Mul {
                return None; // keep the divide-by-zero path
            }
            Zero
        } else if bits == 1 {
            if op == ScaleOp::Rem {
                Zero
            } else {
                Fixed(Shift::Left, 0)
            }
        } else if bits == max && (op == ScaleOp::Mul || signed) {
            // The MIR assert, when present, still checks MIN / -1 or MIN % -1.
            if op == ScaleOp::Rem { Zero } else { Negate }
        } else if op != ScaleOp::Mul && signed {
            return None;
        } else {
            let n = bits.trailing_zeros() as u8;
            let pad = i16::from(n / 16) * 2;
            let digit = u16::try_from(bits >> (8 * pad)).ok()?;
            if bits.is_power_of_two() && op == ScaleOp::Rem {
                Mask(n)
            } else if bits.is_power_of_two()
                && (self.step == 4 || n == 1 || n.is_multiple_of(16) || u32::from(n) >= width - 16)
            {
                Fixed(
                    if op == ScaleOp::Mul {
                        Shift::Left
                    } else {
                        Shift::Logical
                    },
                    n,
                )
            } else {
                Digit(op, digit, pad)
            }
        };
        // With one or two words a saved index and a back edge cost more
        // than expanding the recurrence directly.
        let looped = matches!(kind, Digit(_, _, pad) if !speed && self.bytes - pad > 4);
        let min_overflow = signed && op != ScaleOp::Mul && bits == max;
        Some(Scale {
            wide: self,
            kind,
            looped,
            min_overflow,
        })
    }
}

impl Scale {
    pub fn looped(self) -> bool {
        self.looped
    }

    pub fn can_store(self, dst: i16, src: i16) -> bool {
        // Multiplication writes in ascending order and division in descending
        // order. A word offset then overwrites an unread limb if dst == src.
        // Remainder doesn't store until the last DIV has consumed the input.
        self.wide
            .safe_destination(dst, Value::Frame(src), Value::Imm(0))
            && !(dst == src
                && matches!(self.kind,
                ScaleKind::Digit(ScaleOp::Mul | ScaleOp::Div, _, pad) if pad != 0))
    }

    /// For overflowing_div/rem only. Read all input words before the store.
    pub fn emit_div_flag(self, code: &mut Segment, flag: i16, src: i16) {
        if !self.min_overflow {
            code.bp_operand(0xc6, 0, flag);
            code.emit(&[0]);
            return;
        }
        let high = self.wide.bytes - 2;
        code.bp_operand(0x8b, 0, src + high);
        code.emit(&[0x35, 0, 0x80]); // XOR AX,8000h
        for off in (0..high).step_by(2) {
            code.bp_operand(0x0b, 0, src + off); // OR AX,[lower word]
        }
        // The comparison borrows iff every differing bit is zero.
        code.emit(&[0x83, 0xf8, 1, 0x19, 0xc0, 0xf7, 0xd8]);
        code.bp_operand(0x88, 0, flag);
    }

    pub fn emit(self, code: &mut Segment, dst: i16, src: i16) {
        debug_assert!(self.can_store(dst, src));
        let len = self.wide.bytes;
        match self.kind {
            ScaleKind::Zero => clear_words(code, dst, len),
            ScaleKind::Negate => {
                self.wide
                    .binary(code, Op::Sub, dst, Value::Imm(0), Value::Frame(src));
            }
            ScaleKind::Fixed(op, n) => {
                assert!(self.wide.fixed_shift(code, dst, src, op, n));
            }
            ScaleKind::Mask(n) => {
                let whole = i16::from(n / 16) * 2;
                copy_low(code, dst, src, whole);
                let mut kept = whole;
                if !n.is_multiple_of(16) {
                    code.bp_operand(0x8b, 0, src + whole);
                    code.emit(&[0x25]);
                    code.word((1 << (n % 16)) - 1);
                    code.bp_operand(0x89, 0, dst + whole);
                    kept += 2;
                }
                clear_words(code, dst.wrapping_add(kept), len - kept);
            }
            ScaleKind::Digit(op, digit, pad) => {
                let limit = len - pad;
                let from = if op == ScaleOp::Mul { src } else { src + pad };
                let to = if op == ScaleOp::Mul { dst + pad } else { dst };
                code.emit(&[0xbb]); // mov bx,digit
                code.word(digit);
                if self.looped {
                    digit_loop(code, op, from, to, limit);
                } else {
                    digit_unrolled(code, op, from, to, limit);
                }
                match op {
                    ScaleOp::Mul => clear_words(code, dst, pad),
                    ScaleOp::Div => clear_words(code, dst.wrapping_add(limit), pad),
                    ScaleOp::Rem => {
                        copy_low(code, dst, src, pad);
                        code.bp_operand(0x89, 2, dst + pad);
                        clear_words(code, dst.wrapping_add(pad + 2), limit - 2);
                    }
                }
            }
        }
    }
}

fn clear_words(code: &mut Segment, dst: i16, bytes: i16) {
    if bytes > 0 {
        code.emit(&[0x31, 0xd2]);
        for off in (0..bytes).step_by(2) {
            code.bp_operand(0x89, 2, dst + off);
        }
    }
}

fn copy_low(code: &mut Segment, dst: i16, src: i16, bytes: i16) {
    if src != dst {
        for off in (0..bytes).step_by(2) {
            code.bp_operand(0x8b, 0, src + off);
            code.bp_operand(0x89, 0, dst + off);
        }
    }
}

fn digit_unrolled(code: &mut Segment, op: ScaleOp, from: i16, to: i16, bytes: i16) {
    if op == ScaleOp::Mul {
        for off in (0..bytes).step_by(2) {
            let last = off == bytes - 2;
            code.bp_operand(0x8b, 0, from + off);
            code.emit(&[0xf7, 0xe3]); // mul bx
            if off > 0 {
                code.emit(&[0x01, 0xc8]); // add ax,cx
                if !last {
                    code.emit(&[0x83, 0xd2, 0]); // adc dx,0
                }
            }
            code.bp_operand(0x89, 0, to + off);
            if !last {
                code.emit(&[0x89, 0xd1]); // mov cx,dx
            }
        }
    } else {
        code.emit(&[0x31, 0xd2]);
        for off in (0..bytes).step_by(2).rev() {
            code.bp_operand(0x8b, 0, from + off);
            code.emit(&[0xf7, 0xf3]); // div bx
            if op == ScaleOp::Div {
                code.bp_operand(0x89, 0, to + off);
            }
        }
    }
}

fn digit_loop(code: &mut Segment, op: ScaleOp, from: i16, to: i16, bytes: i16) {
    use crate::integer::Op;
    let digit_op = match op {
        ScaleOp::Mul => Op::Mul,
        ScaleOp::Div => Op::Div,
        ScaleOp::Rem => Op::Rem,
    };
    crate::narrow::indexed_digit(code, digit_op, from, to, 2, bytes, false);
}
