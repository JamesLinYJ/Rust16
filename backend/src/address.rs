//! Canonical 16-bit effective addresses. Only plain BP memory defaults to
//! SS. A BP+index LEA computes a number; a subsequent indirect access
//! still uses DS, matching the original materialization through BX.

use rust16::machine::Segment;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemBase {
    Bp(i16),
    /// BX (3), SI (6), or DI (7).
    Reg(u8, i16),
    /// BX plus an unmodified SI (6) or DI (7).
    Indexed(u8, i16),
}

fn modrm(out: &mut Segment, opcode: u8, reg: u8, rm: u8, offset: i16) {
    debug_assert!(rm < 8 && rm != 6 && reg < 8);
    let field = reg << 3 | rm;
    if offset == 0 {
        out.emit(&[opcode, field]);
    } else if let Ok(short) = i8::try_from(offset) {
        out.emit(&[opcode, 0x40 | field, short as u8]);
    } else {
        out.emit(&[opcode, 0x80 | field]);
        out.word(offset as u16);
    }
}

impl MemBase {
    pub fn offset_by(self, delta: i16) -> Option<Self> {
        match self {
            Self::Bp(off) => off.checked_add(delta).map(Self::Bp),
            Self::Reg(r, off) => Some(Self::Reg(r, off.wrapping_add(delta))),
            Self::Indexed(r, off) => Some(Self::Indexed(r, off.wrapping_add(delta))),
        }
    }

    pub fn emit(self, out: &mut Segment, opcode: u8, reg: u8, extra: i16) {
        match self {
            Self::Bp(off) => out.bp_operand(opcode, reg, off.wrapping_add(extra)),
            Self::Reg(r, off) => {
                let rm = match r {
                    3 => 7,
                    6 => 4,
                    7 => 5,
                    _ => unreachable!("invalid word base register"),
                };
                modrm(out, opcode, reg, rm, off.wrapping_add(extra));
            }
            Self::Indexed(r @ (6 | 7), off) => {
                modrm(out, opcode, reg, r - 6, off.wrapping_add(extra));
            }
            Self::Indexed(..) => unreachable!("invalid word index register"),
        }
    }

    pub fn materialize(self, out: &mut Segment, dst: u8) {
        match self {
            Self::Reg(r, 0) => {
                if dst != r {
                    out.emit(&[0x89, 0xc0 | (r << 3) | dst]);
                }
            }
            Self::Reg(r, 1) if dst == r => out.emit(&[0x40 | dst]),
            Self::Reg(r, -1) if dst == r => out.emit(&[0x48 | dst]),
            _ => self.emit(out, 0x8d, dst, 0),
        }
    }

    /// Preserve the physical index through the access, folding the last
    /// addition into ModRM. Up to four bytes costs at most three ADDs.
    /// Reject unsupported forms before emitting anything.
    pub fn indexed(self, out: &mut Segment, index: u8, stride: u64) -> Option<Self> {
        if !matches!(index, 6 | 7) || !(1..=4).contains(&stride) {
            return None;
        }
        let (off, remaining) = match self {
            Self::Bp(off) => {
                // LEA BX,[BP+SI/DI+disp] consumes one unit of stride.
                modrm(out, 0x8d, 3, index - 4, off);
                if stride == 1 {
                    return Some(Self::Reg(3, 0));
                }
                (0, stride - 2)
            }
            Self::Reg(r, off) => {
                Self::Reg(r, 0).materialize(out, 3);
                (off, stride - 1)
            }
            Self::Indexed(old, off) => {
                Self::Indexed(old, 0).materialize(out, 3);
                (off, stride - 1)
            }
        };
        for _ in 0..remaining {
            out.emit(&[0x01, 0xc3 | (index << 3)]); // add bx,si/di
        }
        Some(Self::Indexed(index, off))
    }
}

/// AX holds a thin pointer. Add an unmodified scaled offset directly,
/// avoiding any save/restore or temporary SI for these small strides.
pub fn add_to_pointer(out: &mut Segment, reg: u8, stride: u64, cpu: u16) -> bool {
    let limit = if cpu < 186 { 4 } else { 3 };
    if !matches!(reg, 1 | 6 | 7) || !(1..=limit).contains(&stride) {
        return false;
    }
    for _ in 0..stride {
        out.emit(&[0x01, 0xc0 | reg << 3]);
    }
    true
}

/// Word-sized index from an ordinary stack slot or an allocated register.
/// No volatile or indirect memory operands are duplicated.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Index {
    Stack(i16),
    Cx,
    Si,
    Di,
}

impl Index {
    pub fn resident(reg: u8) -> Option<Self> {
        match reg {
            6 => Some(Self::Si),
            7 => Some(Self::Di),
            _ => None,
        }
    }

    fn reg(self) -> Option<u8> {
        match self {
            Self::Stack(_) => None,
            Self::Cx => Some(1),
            Self::Si => Some(6),
            Self::Di => Some(7),
        }
    }

    fn operand(self, out: &mut Segment, opcode: u8, dst: u8) {
        if let Self::Stack(off) = self {
            out.bp_operand(opcode, dst, off);
        } else {
            out.emit(&[opcode, 0xc0 | (dst << 3) | self.reg().unwrap()]);
        }
    }

    fn load(self, out: &mut Segment, dst: u8) {
        if self.reg() != Some(dst) {
            self.operand(out, 0x8b, dst);
        }
    }

    fn imul(self, out: &mut Segment, dst: u8, n: u16) {
        if let Ok(small) = i8::try_from(n as i16) {
            self.operand(out, 0x6b, dst);
            out.emit(&[small as u8]);
        } else {
            self.operand(out, 0x69, dst);
            out.word(n);
        }
    }
}

fn add_reg(out: &mut Segment, dst: u8, src: u8) {
    out.emit(&[0x01, 0xc0 | (src << 3) | dst]);
}

/// For the 8086 a single-bit shift costs two bytes. The 186+ path
/// encodes any larger power-of-two shift with one immediate.
fn power(out: &mut Segment, reg: u8, n: u16, cpu: u16) {
    let bits = n.trailing_zeros() as u8;
    if cpu >= 186 && bits > 1 {
        out.emit(&[0xc1, 0xe0 | reg, bits]);
    } else {
        for _ in 0..bits {
            out.emit(&[0xd1, 0xe0 | reg]);
        }
    }
}

/// Thin pointers return in AX. CX and DX are dead and SI/DI are live.
/// For a fat pointer the caller saves the metadata and restores it only
/// after this sequence. No temporary stack word or index save is needed.
pub fn pointer_offset(out: &mut Segment, index: Index, n: u16, cpu: u16, speed: bool) {
    use super::product::{Form, Step};
    if n == 0 {
        return;
    }
    if let Some(r) = index.reg()
        && !(r == 1 && n == 4)
        && add_to_pointer(out, r, n.into(), cpu)
    {
        return;
    }
    if n == 1 {
        index.operand(out, 0x03, 0);
    } else if n.is_power_of_two() {
        if cpu < 186 && n > if speed { 16 } else { 8 } {
            index.load(out, 2);
            out.emit(&[0xb1, n.trailing_zeros() as u8, 0xd3, 0xe2]); // mov cl,k; shl dx,cl
            add_reg(out, 0, 2);
        } else {
            index.load(out, 1);
            power(out, 1, n, cpu);
            add_reg(out, 0, 1);
        }
    } else if cpu >= 186 {
        // IMUL low bits agree for signed and unsigned index values.
        index.imul(out, 1, n);
        add_reg(out, 0, 1);
    } else if n == 3 {
        index.load(out, 1);
        for _ in 0..3 {
            add_reg(out, 0, 1);
        }
    } else if let Some(plan) = Form::Word.shortest(u32::from(n))
        && plan.len() <= if speed { 4 } else { 2 }
    {
        // Keep the original in its own register. Read a stack index once.
        let src = index.reg().unwrap_or_else(|| {
            index.load(out, 1);
            1
        });
        out.emit(&[0x89, 0xc2 | (src << 3)]);
        for i in 0..plan.len() {
            match plan.step(i) {
                Step::Twice => out.emit(&[0xd1, 0xe2]),
                Step::Plus => add_reg(out, 2, src),
                Step::Minus => out.emit(&[0x29, 0xc2 | (src << 3)]),
            }
        }
        add_reg(out, 0, 2);
    } else {
        // CX retains the pointer while DX:AX receives the full product.
        if index == Index::Cx {
            out.emit(&[0x91, 0xba]); // xchg ax,cx; mov dx,n
            out.word(n);
            out.emit(&[0xf7, 0xe2]); // mul dx
        } else {
            out.emit(&[0x89, 0xc1, 0xb8]); // mov cx,ax; mov ax,n
            out.word(n);
            index.operand(out, 0xf7, 4); // mul r/m16
        }
        add_reg(out, 0, 1);
    }
}

/// A nonzero scalar load overwrites AX before anyone can observe it.
/// Use that specific scratch register while preserving CX, DX, SI and DI.
/// A false return emits nothing so the general fallback remains applicable.
pub fn before_load(out: &mut Segment, index: Index, n: u16, cpu: u16) -> bool {
    if n == 0 {
        return true;
    }
    if n == 1 {
        index.operand(out, 0x03, 3);
        return true;
    }
    if n.is_power_of_two() && (cpu >= 186 || n <= 16) {
        index.load(out, 0);
        power(out, 0, n, cpu);
    } else if cpu >= 186 {
        index.imul(out, 0, n);
    } else if n == 3 {
        index.load(out, 0);
        add_reg(out, 3, 0);
        add_reg(out, 3, 0);
    } else {
        return false;
    }
    add_reg(out, 3, 0);
    true
}

/// When AX holds a store value the load-only scratch is unavailable.
/// Two word additions beat saving SI, reading the index, shifting, adding
/// and restoring SI for both displacement widths. Limit this to private
/// stack slots, with no intervening memory write.
pub fn add_private_word_index(out: &mut Segment, off: i16) {
    out.bp_operand(0x03, 3, off);
    out.bp_operand(0x03, 3, off);
}

/// DX holds a slice length. Add the scaled length now and leave the
/// negative constant suffix for the address displacement of the access.
pub fn from_end(out: &mut Segment, suffix: u64, stride: u64, cpu: u16) -> Option<MemBase> {
    if !(1..=if cpu < 186 { 4 } else { 3 }).contains(&stride) {
        return None;
    }
    for _ in 0..stride {
        add_reg(out, 3, 2);
    }
    let bias = (suffix as u16).wrapping_mul(stride as u16).wrapping_neg();
    Some(MemBase::Reg(3, bias as i16))
}
