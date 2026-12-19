//! Addition chains for one accumulator and one saved input. The two
//! tables are built and checked at compiler build time, never by the
//! compiled program. See ABIAndOptimizations.mul_plan_optimal.
use rust16::machine::Segment;

pub const LIMIT: u8 = 9;
const NONE: u8 = LIMIT + 1;

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Step {
    Twice,
    Plus,
    Minus,
}

/// A sentinel 1 followed by two bits per operation. Zero means no
/// witness within the depth limit, with potential LIMIT + 1.
#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub struct Plan(u32);

impl Plan {
    pub const fn len(self) -> u8 {
        if self.0 == 0 {
            NONE
        } else {
            (self.0.ilog2() / 2) as u8
        }
    }

    pub const fn step(self, i: u8) -> Step {
        assert!(i < self.len());
        match (self.0 >> (2 * (self.len() - 1 - i))) & 3 {
            0 => Step::Twice,
            1 => Step::Plus,
            2 => Step::Minus,
            _ => panic!("invalid product operation"),
        }
    }

    pub const fn coefficient(self) -> u32 {
        let mut c = 1u32;
        let mut i = 0;
        while i < self.len() {
            c = match self.step(i) {
                Step::Twice => c.wrapping_add(c),
                Step::Plus => c.wrapping_add(1),
                Step::Minus => c.wrapping_sub(1),
            };
            i += 1;
        }
        c
    }
}

const fn build<const N: usize>() -> [Plan; N] {
    let mut plans = [Plan(0); N];
    let mut queue = [0usize; N];
    let (mut head, mut tail) = (0, 1);
    plans[1] = Plan(1);
    queue[0] = 1;
    while head < tail {
        let x = queue[head];
        head += 1;
        if plans[x].len() == LIMIT {
            continue;
        }
        let edges = [x * 2, x + 1, x + N - 1];
        let mut op = 0;
        while op < 3 {
            let y = edges[op] % N;
            if plans[y].0 == 0 {
                plans[y] = Plan((plans[x].0 << 2) | op as u32);
                queue[tail] = y;
                tail += 1;
            }
            op += 1;
        }
    }
    plans
}

// Independent of queue order. Check a witness for every finite label,
// and a lower-bound certificate on every edge, including the frontier.
// Reject a bad table when building the compiler.
const fn certified<const N: usize>(plans: &[Plan; N]) -> bool {
    if !N.is_power_of_two() || plans[1].len() != 0 {
        return false;
    }
    let mut i = 0;
    while i < N {
        let p = plans[i];
        if p.0 != 0 && (p.len() > LIMIT || p.coefficient() as usize & (N - 1) != i) {
            return false;
        }
        let bound = p.len() + 1;
        if plans[(i + i) & (N - 1)].len() > bound
            || plans[(i + 1) & (N - 1)].len() > bound
            || plans[i.wrapping_sub(1) & (N - 1)].len() > bound
        {
            return false;
        }
        i += 1;
    }
    true
}

static BYTE: [Plan; 256] = build();
// At depth d>=2 coefficients lie in [-2^(d-2), 2^d]. One more
// projection bit than LIMIT therefore suffices for the wider forms.
// Always check the full coefficient before accepting a projected plan.
static WIDE: [Plan; 1 << (LIMIT + 1)] = build();
const _: () = assert!(certified(&BYTE) && certified(&WIDE));

#[derive(Copy, Clone, PartialEq, Eq, Debug)]
pub enum Form {
    Byte,  // AL, saved in AH
    Word,  // AX, saved in DX
    Pair,  // DX:AX, saved in CX:BX
    Index, // SI, saved in DX with the old DX preserved
}

impl Form {
    pub fn shortest(self, value: u32) -> Option<Plan> {
        let (plan, mask) = match self {
            Self::Byte => (BYTE[value as u8 as usize], 0xff),
            Self::Word | Self::Index => (WIDE[value as usize & (WIDE.len() - 1)], 0xffff),
            Self::Pair => (WIDE[value as usize & (WIDE.len() - 1)], u32::MAX),
        };
        (plan.0 != 0 && plan.coefficient() & mask == value).then_some(plan)
    }

    pub fn step_bytes(self) -> usize {
        if self == Self::Pair { 4 } else { 2 }
    }

    pub fn size(self, plan: Plan) -> usize {
        let save = if self == Self::Index {
            4
        } else {
            self.step_bytes()
        };
        save + plan.len() as usize * self.step_bytes()
    }

    pub fn emit_step(self, code: &mut Segment, step: Step) {
        use Step::*;
        code.emit(match (self, step) {
            (Self::Byte, Twice) => &[0xd0, 0xe0],
            (Self::Byte, Plus) => &[0x00, 0xe0],
            (Self::Byte, Minus) => &[0x28, 0xe0],
            (Self::Word, Twice) => &[0xd1, 0xe0],
            (Self::Word, Plus) => &[0x01, 0xd0],
            (Self::Word, Minus) => &[0x29, 0xd0],
            (Self::Pair, Twice) => &[0xd1, 0xe0, 0xd1, 0xd2],
            (Self::Pair, Plus) => &[0x01, 0xd8, 0x11, 0xca],
            (Self::Pair, Minus) => &[0x29, 0xd8, 0x19, 0xca],
            (Self::Index, Twice) => &[0xd1, 0xe6],
            (Self::Index, Plus) => &[0x01, 0xd6],
            (Self::Index, Minus) => &[0x29, 0xd6],
        });
    }

    pub fn emit(self, code: &mut Segment, plan: Plan) {
        let start = code.bytes.len();
        code.emit(match self {
            Self::Byte => &[0x88, 0xc4],
            Self::Word => &[0x89, 0xc2],
            Self::Pair => &[0x89, 0xc3, 0x89, 0xd1],
            Self::Index => &[0x52, 0x89, 0xf2],
        });
        for i in 0..plan.len() {
            self.emit_step(code, plan.step(i));
        }
        if self == Self::Index {
            code.emit(&[0x5a]);
        }
        debug_assert_eq!(code.bytes.len() - start, self.size(plan));
    }

    pub fn try_emit(self, code: &mut Segment, value: u32, budget: usize) -> bool {
        let Some(p) = self.shortest(value) else {
            return false;
        };
        if self.size(p) > budget {
            return false;
        }
        self.emit(code, p);
        true
    }
}

/// For v = 1 + h*2^16 the low result word stays in AX. The
/// correction to DX uses only the low input word. This also covers
/// negative high words in the same residue ring.
pub fn high_correction(code: &mut Segment, h: u16, immediate: bool) {
    match h {
        0 => {}
        1 => code.emit(&[0x01, 0xc2]),      // add dx,ax
        0xffff => code.emit(&[0x29, 0xc2]), // sub dx,ax
        _ if immediate => {
            imul_imm(code, 0xc8, h); // imul cx,ax,h
            code.emit(&[0x01, 0xca]);
        }
        _ if (h as i16).unsigned_abs().is_power_of_two() => {
            let n = (h as i16).unsigned_abs().trailing_zeros() as u8;
            code.emit(&[0x89, 0xc3]); // mov bx,ax
            if n == 1 {
                code.emit(&[0xd1, 0xe3]);
            } else {
                code.emit(&[0xb1, n, 0xd3, 0xe3]); // shl bx,cl
            }
            code.emit(&[if h & 0x8000 == 0 { 0x01 } else { 0x29 }, 0xda]);
        }
        _ => {
            code.emit(&[0x89, 0xc3, 0x89, 0xd1, 0xba]); // bx=ax; cx=dx; dx=h
            code.word(h);
            code.emit(&[0xf7, 0xe2, 0x01, 0xc8, 0x92, 0x89, 0xd8]);
        }
    }
}

/// High multiplier word ±1. BX holds the low multiplier word. Share
/// the low input between both cross terms, requiring only two MULs.
pub fn unit_cross(code: &mut Segment, negative: bool) {
    code.emit(&[0x92, 0x89, 0xd1, 0xf7, 0xe3, 0x91]);
    code.emit(&[if negative { 0x29 } else { 0x01 }, 0xc1]); // cx += ±ax
    code.emit(&[0xf7, 0xe3, 0x01, 0xca]);
}

/// Immediate IMUL keeps exactly the low 16 bits of the product.
pub fn imul_imm(code: &mut Segment, modrm: u8, value: u16) {
    if let Ok(short) = i8::try_from(value as i16) {
        code.emit(&[0x6b, modrm, short as u8]);
    } else {
        code.emit(&[0x69, modrm]);
        code.word(value);
    }
}

/// Compare both encoded bytes and the number of executed instructions.
/// Speed tiers may trade at most one extra two-byte ALU instruction for
/// each eliminated MUL/IMUL. This is a policy, not a cycle prediction.
#[derive(Debug, Copy, Clone)]
pub struct Cost {
    pub bytes: usize,
    pub instructions: usize,
    pub multiplies: usize,
}

impl Cost {
    pub const fn new(bytes: usize, instructions: usize, multiplies: usize) -> Self {
        Self {
            bytes,
            instructions,
            multiplies,
        }
    }

    pub fn budget(self, form: Form, speed: bool) -> usize {
        let extra = if speed { self.multiplies } else { 0 };
        // All plan instructions have two bytes except the two one-byte
        // stack operations needed to preserve DX when scaling SI.
        let discount = if form == Form::Index { 2 } else { 0 };
        let by_count = (2 * (self.instructions + extra)).saturating_sub(discount);
        (self.bytes + 2 * extra).min(by_count)
    }
}

/// The caller handles zero, signed unit factors and lo=0 or 1 separately.
pub fn pair_cost(lo: u16, hi: u16, immediate: bool) -> Cost {
    if immediate {
        let size = |v| if i8::try_from(v as i16).is_ok() { 3 } else { 4 };
        let base = 7 + size(lo);
        match hi {
            0 => Cost::new(base, 4, 2),
            1 | 0xffff => Cost::new(base + 2, 5, 2),
            _ => Cost::new(base + size(hi) + 2, 6, 3),
        }
    } else {
        match hi {
            0 => Cost::new(13, 7, 2),
            1 | 0xffff => Cost::new(15, 8, 2),
            _ => Cost::new(21, 12, 3),
        }
    }
}

pub const NEGATE_PAIR: &[u8] = &[0xf7, 0xd8, 0x83, 0xd2, 0, 0xf7, 0xda];

/// Wrapping AX or AL product, after folding powers of two.
pub fn narrow(code: &mut Segment, v: u16, byte: bool, immediate: bool, speed: bool) {
    if immediate {
        // AL alone is live for bytes. Its signed imm8 residue
        // is always sufficient, even for an unsigned operand.
        let imm = if byte { v as i8 as i16 as u16 } else { v };
        imul_imm(code, 0xc0, imm);
    } else {
        let (form, bytes) = if byte {
            (Form::Byte, 4)
        } else {
            (Form::Word, 5)
        };
        let budget = Cost::new(bytes, 2, 1).budget(form, speed);
        if !form.try_emit(code, v.into(), budget) {
            if byte {
                code.emit(&[0xb4, v as u8, 0xf6, 0xe4]); // mov ah,v; mul ah
            } else {
                code.emit(&[0xb9]);
                code.word(v);
                code.emit(&[0xf7, 0xe1]); // mul cx
            }
        }
    }
}

/// Wrapping low half of a 32 by 32 product on pre-386 targets.
pub fn pair(code: &mut Segment, v: u32, immediate: bool, speed: bool) {
    let lo = v as u16;
    let hi = (v >> 16) as u16;
    if v == u32::MAX {
        code.emit(NEGATE_PAIR);
        return;
    }
    if lo == 0 {
        if immediate {
            imul_imm(code, 0xd0, hi); // imul dx,ax,hi
        } else {
            if hi == u16::MAX {
                code.emit(&[0xf7, 0xd8]);
            } else if !Form::Word.try_emit(
                code,
                hi.into(),
                Cost::new(5, 2, 1).budget(Form::Word, speed),
            ) {
                code.emit(&[0xbb]);
                code.word(hi);
                code.emit(&[0xf7, 0xe3]); // mul bx
            }
            code.emit(&[0x92]); // xchg ax,dx
        }
        code.emit(&[0x31, 0xc0]);
        return;
    }
    if lo == 1 {
        high_correction(code, hi, immediate);
        return;
    }
    if v == 0xffff {
        // -(x - (x << 16)) gives the product by 65535.
        code.emit(&[0x29, 0xc2]); // sub dx,ax
        code.emit(NEGATE_PAIR);
        return;
    }

    let budget = pair_cost(lo, hi, immediate).budget(Form::Pair, speed);
    if Form::Pair.try_emit(code, v, budget) {
        return;
    }
    if matches!(hi, 1 | 0xffff) && Form::Pair.try_emit(code, lo.into(), budget - 2) {
        // A plan saves the original AX in BX, even for a pure shift.
        code.emit(&[if hi == 1 { 0x01 } else { 0x29 }, 0xda]);
        return;
    }
    pair_fallback(code, lo, hi, immediate);
}

/// General constant product whose encoded cost limits chain selection.
pub fn pair_fallback(code: &mut Segment, lo: u16, hi: u16, immediate: bool) {
    if immediate {
        imul_imm(code, 0xca, lo); // imul cx,dx,lo
        match hi {
            0 => {}
            1 => code.emit(&[0x01, 0xc1]),
            0xffff => code.emit(&[0x29, 0xc1]),
            _ => {
                imul_imm(code, 0xd8, hi); // imul bx,ax,hi
                code.emit(&[0x01, 0xd9]);
            }
        }
        code.emit(&[0xbb]);
        code.word(lo);
        code.emit(&[0xf7, 0xe3, 0x01, 0xca]); // mul bx; add dx,cx
    } else {
        code.emit(&[0xbb]);
        code.word(lo);
        match hi {
            0 => code.emit(crate::integer::MUL32_WORD),
            1 | 0xffff => unit_cross(code, hi == 0xffff),
            _ => {
                code.emit(&[0xb9]);
                code.word(hi);
                code.emit(crate::integer::MUL32);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reject_a_missing_witness_and_a_nonminimal_witness() {
        let mut table = BYTE;
        table[3] = Plan(0);
        assert!(!certified(&table));
        // 1 -> 2 -> 1 -> 2 -> 3 has the right value but is too long.
        table[3] = Plan(0b1_00_10_00_01);
        assert_eq!(table[3].coefficient(), 3);
        assert!(!certified(&table));
        table[3] = BYTE[5];
        assert!(!certified(&table));
    }
}
