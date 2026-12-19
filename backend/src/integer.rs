//! Integer constant evaluation on target-width bit patterns. Kept independent
//! of rustc so the full folder can be compared with native Rust in unit tests.

/// AX is the signed dividend and CX the divisor. The caller checks zero.
/// Neither +1 nor -1 reaches IDIV. This keeps the extreme quotients off
/// the 8086 divide path and preserves wrapping semantics after MIR asserts.
/// The two verification crates consume these exact bytes.
pub fn signed_word_division(remainder: bool) -> &'static [u8] {
    if remainder {
        &[
            0x83, 0xf9, 0xff, 0x74, 11, // cmp cx, -1; je zero
            0x83, 0xf9, 1, 0x74, 6, // cmp cx, 1; je zero
            0x99, 0xf7, 0xf9, 0x92, // cwd; idiv cx; xchg ax, dx
            0xeb, 2, 0x31, 0xc0, // jmp done; zero: xor ax, ax
        ]
    } else {
        &[
            0x83, 0xf9, 0xff, 0x74, 10, // cmp cx, -1; je negate
            0x83, 0xf9, 1, 0x74, 7, // cmp cx, 1; je done
            0x99, 0xf7, 0xf9, // cwd; idiv cx
            0xeb, 2, 0xf7, 0xd8, // jmp done; negate: neg ax
        ]
    }
}

/// Source index for output word zero, and a rotation of at most
/// half a word. Whole-word turns can be folded into the result copy.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct WordTurn {
    pub first: i16,
    pub left: bool,
    pub steps: u8,
}

impl WordTurn {
    pub fn new(words: i16, left: bool, count: u8) -> Self {
        debug_assert!(matches!(words, 4 | 8));
        let n = if left { count } else { count.wrapping_neg() };
        let n = n & (words * 16 - 1) as u8;
        let turns = i16::from(n + 7) / 16;
        let rest = n & 15;
        Self {
            first: (words - turns) % words,
            left: rest <= 8,
            steps: rest.min(16 - rest),
        }
    }
}

/// 386 double shifts rotate EDX:EAX in constant work for every count.
/// The hardware uses the low five bits of CL for dword shifts. Bit 5
/// swaps the halves. EBX holds the original low half for the second shift.
pub fn rotate64_386(code: &mut rust16::machine::Segment, left: bool, count: Option<u8>) {
    if let Some(n) = count {
        if n & 32 != 0 {
            code.emit(&[0x66, 0x92]);
        }
        if n & 31 == 0 {
            return;
        }
    } else {
        code.emit(&[0xf6, 0xc1, 32, 0x74, 2, 0x66, 0x92]); // test cl,32; jz +2; xchg eax,edx
    }
    code.emit(&[0x66, 0x89, 0xc3]); // mov ebx,eax
    let op = if left { 0xa4 } else { 0xac };
    for rm in [0xd0, 0xda] {
        if let Some(n) = count {
            code.emit(&[0x66, 0x0f, op, rm, n & 31]);
        } else {
            code.emit(&[0x66, 0x0f, op | 1, rm]);
        }
    }
}

/// Rotate in AL, AX, DX:AX, or (on the 386) EAX. Dynamic counts are
/// passed in CL. A true result marks a closed 16-bit register-only loop
/// or branch, whose internal offsets must stay intact.
pub fn rotate(
    code: &mut rust16::machine::Segment,
    width: u64,
    mut left: bool,
    count: Option<u8>,
    cpu: u16,
    speed: bool,
) -> bool {
    debug_assert!(matches!(width, 1 | 2 | 4));
    let bits = (width * 8) as u8;
    let count = count.map(|n| {
        let n = n & (bits - 1);
        if n > bits / 2 {
            left = !left;
            bits - n
        } else {
            n
        }
    });
    if count == Some(0) {
        return false;
    }
    if width == 2 && count == Some(8) {
        code.emit(&[0x86, 0xc4]); // xchg al,ah
        return false;
    }
    if width <= 2 || cpu == 386 {
        // A pre-286 shift may take all 255 steps even on a byte.
        if count.is_none() && cpu < 286 {
            code.emit(&[0x80, 0xe1, bits - 1]);
        }
        if width == 4 {
            code.emit(&[0x66]);
        }
        let word = u8::from(width != 1);
        let rm = if left { 0xc0 } else { 0xc8 };
        match count {
            Some(1) => code.emit(&[0xd0 | word, rm]),
            Some(n) if cpu >= 186 => code.emit(&[0xc0 | word, rm, n]),
            Some(n) => code.emit(&[0xb1, n, 0xd2 | word, rm]),
            None => code.emit(&[0xd2 | word, rm]),
        }
        return false;
    }

    // A half turn swaps the two words. A quarter turn permutes the
    // four byte registers. At most seven single-bit steps remain.
    let count = count.map(|n| {
        if n > 8 {
            code.emit(&[0x92]);
            left = !left;
            16 - n
        } else {
            n
        }
    });
    if count == Some(0) {
        return false;
    }
    if count == Some(8) {
        let (first, last) = if left { (0xc4, 0xc6) } else { (0xc6, 0xc4) };
        code.emit(&[0x86, first, 0x86, 0xc2, 0x86, last]);
        return false;
    }
    let step: &[u8] = if left {
        // The SHL cleared bit zero. Adding carry cannot leave AL.
        &[0xd1, 0xe0, 0xd1, 0xd2, 0x14, 0] // shl ax; rcl dx; adc al,0
    } else {
        &[0x89, 0xc3, 0xd1, 0xeb, 0xd1, 0xda, 0xd1, 0xd8] // mov bx,ax; shr bx; rcr dx; rcr ax
    };
    if count == Some(1) || (count == Some(2) && speed) {
        code.emit(step);
        if count == Some(2) {
            code.emit(step);
        }
        return false;
    }
    if speed {
        // Rotate each word, then exchange the n wrapped bits. The mask
        // selects low bits for ROL and high bits for ROR. This works
        // even when the residual count is zero.
        let rm = if left { 0xc0 } else { 0xc8 };
        if let Some(n) = count {
            if cpu >= 186 {
                code.emit(&[0xc1, rm, n, 0xc1, rm | 2, n]);
            } else {
                code.emit(&[0xb1, n, 0xd3, rm, 0xd3, rm | 2]);
            }
            let mask = if left {
                (1 << n) - 1
            } else {
                u16::MAX << (16 - n)
            };
            code.emit(&[0x89, 0xc3, 0x31, 0xd3, 0x81, 0xe3]);
            code.word(mask);
        } else {
            code.emit(&[0xf6, 0xc1, 16, 0x74, 1, 0x92]); // test cl,16; jz +1; xchg ax,dx
            code.emit(&[0x80, 0xe1, 15, 0xd3, rm, 0xd3, rm | 2]);
            code.emit(&[0xbb, 0xff, 0xff, 0xd3, if left { 0xe3 } else { 0xeb }]);
            code.emit(&[0xf7, 0xd3, 0x89, 0xc1, 0x31, 0xd1, 0x21, 0xcb]);
        }
        code.emit(&[0x31, 0xd8, 0x31, 0xda]); // xor ax,bx; xor dx,bx
        return count.is_none();
    }
    let distance = step.len() as u8 + 2;
    if let Some(n) = count {
        code.emit(&[0xb9, n, 0]);
    } else {
        code.emit(&[0x83, 0xe1, 31, 0xe3, distance]); // and cx,31; jcxz done
    }
    code.emit(step);
    code.emit(&[0xe2, distance.wrapping_neg()]);
    true
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum BitOp {
    Leading,
    Trailing,
    Population,
    Reverse,
}

impl BitOp {
    /// All loops fit in a short backward branch and touch only AX,
    /// CX, DX and BX. The input is AL/AX/DX:AX. Counts return in DX:AX.
    pub fn emit(self, code: &mut rust16::machine::Segment, width: u64) {
        debug_assert!(matches!(width, 1 | 2 | 4));
        let bits = (width * 8) as u8;
        if self == Self::Reverse {
            // Each destination register shifts out every old bit.
            code.emit(&[0xb9, bits.min(16), 0]);
            if width == 1 {
                code.emit(&[0xd0, 0xe8, 0xd0, 0xd4, 0xe2, 0xfa, 0x86, 0xc4]);
            } else {
                code.emit(&[0xd1, 0xe8, 0xd1, 0xd3, 0xe2, 0xfa]); // AX -> BX
                if width == 4 {
                    code.emit(&[0xb1, 16, 0xd1, 0xea, 0xd1, 0xd0, 0xe2, 0xfa]); // DX -> AX
                    code.emit(&[0x89, 0xda]); // mov dx,bx
                } else {
                    code.emit(&[0x93]); // xchg ax,bx
                }
            }
            return;
        }
        code.emit(&[0x31, 0xdb, 0xb9, bits, 0]); // xor bx,bx; mov cx,bits
        let start = code.bytes.len();
        match (width, self == Self::Leading) {
            (1, true) => code.emit(&[0xd0, 0xe0]),
            (1, false) => code.emit(&[0xd0, 0xe8]),
            (2, true) => code.emit(&[0xd1, 0xe0]),
            (2, false) => code.emit(&[0xd1, 0xe8]),
            (4, true) => code.emit(&[0xd1, 0xe0, 0xd1, 0xd2]),
            (4, false) => code.emit(&[0xd1, 0xea, 0xd1, 0xd8]),
            _ => unreachable!(),
        }
        if self == Self::Population {
            code.emit(&[0x83, 0xd3, 0]); // adc bx,0
        } else {
            code.emit(&[0x72, 3, 0x43]); // jc done; inc bx
        }
        let distance = (code.bytes.len() - start + 2) as u8;
        code.emit(&[0xe2, distance.wrapping_neg(), 0x93, 0x31, 0xd2]);
    }

    /// Use BSF/BSR only on the 386 target. On zero input the destination
    /// is undefined, so provide an explicit fallback before reading it.
    pub fn scan_386(self, code: &mut rust16::machine::Segment, width: u64) {
        debug_assert!(matches!(self, Self::Leading | Self::Trailing));
        let leading = self == Self::Leading;
        let bits = (width * 8) as u8;
        if width == 1 {
            code.emit(&[0x30, 0xe4]); // xor ah,ah
        } else if width == 4 {
            code.emit(&[0x66]);
        }
        code.emit(&[0x0f, if leading { 0xbd } else { 0xbc }, 0xc0]);
        code.emit(&[0x75, 3, 0xb8, if leading { 2 * bits - 1 } else { bits }, 0]);
        if leading {
            code.emit(&[0x83, 0xf0, bits - 1]); // xor ax,bits-1
        }
        code.emit(&[0x31, 0xd2]); // zero-extend to DX:AX
    }
}

/// Split-register shifts with the value in DX:AX. Variable shifts take
/// their count from CL. BX and CX are scratch, SI and DI remain live.
#[derive(Copy, Clone, PartialEq, Eq)]
pub enum Shift32 {
    Left,
    Logical,
    Arithmetic,
}

impl Shift32 {
    pub fn new(left: bool, signed: bool) -> Self {
        if left {
            Self::Left
        } else if signed {
            Self::Arithmetic
        } else {
            Self::Logical
        }
    }

    fn step(self) -> [u8; 4] {
        match self {
            Self::Left => [0xd1, 0xe0, 0xd1, 0xd2], // shl ax,1; rcl dx,1
            Self::Logical => [0xd1, 0xea, 0xd1, 0xd8], // shr dx,1; rcr ax,1
            Self::Arithmetic => [0xd1, 0xfa, 0xd1, 0xd8], // sar dx,1; rcr ax,1
        }
    }

    /// Drop the word shifted completely out of the result. Return the
    /// ModRM byte for shifting the remaining word by a further 0..15.
    fn whole_word(self, code: &mut rust16::machine::Segment) -> u8 {
        match self {
            Self::Left => {
                code.emit(&[0x89, 0xc2, 0x31, 0xc0]); // mov dx,ax; xor ax,ax
                0xe2
            }
            Self::Logical => {
                code.emit(&[0x89, 0xd0, 0x31, 0xd2]); // mov ax,dx; xor dx,dx
                0xe8
            }
            Self::Arithmetic => {
                code.emit(&[0x89, 0xd0, 0x99]); // mov ax,dx; cwd
                0xf8
            }
        }
    }

    /// For 0 < n < 16 shift each half independently, then fill the gap
    /// with the bits from the other half shifted by 16-n.
    fn split(self, code: &mut rust16::machine::Segment, fixed: Option<(u8, bool)>) {
        let (src, lower, upper, carry, dst) = match self {
            Self::Left => (0xc3, 0xe0, 0xe2, 0xeb, 0xda),
            Self::Logical => (0xd3, 0xe8, 0xea, 0xe3, 0xd8),
            Self::Arithmetic => (0xd3, 0xe8, 0xfa, 0xe3, 0xd8),
        };
        code.emit(&[0x89, src]); // save AX (left) or DX (right) in BX
        if let Some((n, true)) = fixed {
            code.emit(&[0xc1, lower, n, 0xc1, upper, n, 0xc1, carry, 16 - n]);
        } else {
            if let Some((n, _)) = fixed {
                code.emit(&[0xb1, n]);
            }
            code.emit(&[0xd3, lower, 0xd3, upper]);
            if let Some((n, _)) = fixed {
                code.emit(&[0xb1, 16 - n]);
            } else {
                code.emit(&[0xf6, 0xd9, 0x80, 0xc1, 16]); // neg cl; add cl,16
            }
            code.emit(&[0xd3, carry]);
        }
        code.emit(&[0x09, dst]);
    }

    /// Keep fixed local jumps out of instruction rewriting. The compact
    /// version is 11 bytes, including count masking and the zero guard.
    pub fn variable(self, code: &mut rust16::machine::Segment, speed: bool) {
        if !speed {
            code.emit(&[0x83, 0xe1, 31, 0xe3, 6]); // and cx,31; jcxz end
            code.emit(&self.step());
            code.emit(&[0xe2, 0xfa]); // loop -6
            return;
        }
        code.emit(&[0x80, 0xe1, 31, 0x74, 0]); // and cl,31; jz end
        let zero = code.bytes.len();
        code.emit(&[0x80, 0xf9, 16, 0x72, 0]); // cmp cl,16; jb split
        let small = code.bytes.len();
        let rm = self.whole_word(code);
        code.emit(&[0x80, 0xe9, 16, 0xd3, rm, 0xeb, 0]); // sub cl,16; shift; jmp end
        let done = code.bytes.len();
        code.bytes[small - 1] = (done - small) as u8;
        self.split(code, None);
        let end = code.bytes.len();
        code.bytes[zero - 1] = (end - zero) as u8;
        code.bytes[done - 1] = (end - done) as u8;
    }

    /// The loop costs 9 bytes. Use it when the selected policy would
    /// otherwise expand a small shift, or to minimize larger shifts at Oz.
    pub fn loop_needed(self, n: u8, unroll: u8, min_size: bool) -> bool {
        (n < 8 && n > unroll)
            || (min_size
                && match n {
                    8 => self == Self::Arithmetic,
                    9..=14 => true,
                    15 => self != Self::Arithmetic,
                    _ => false,
                })
    }

    pub fn fixed(self, code: &mut rust16::machine::Segment, n: u8, immediate: bool, looped: bool) {
        debug_assert!(n < 32);
        if looped {
            code.emit(&[0xb9, n, 0]);
            code.emit(&self.step());
            code.emit(&[0xe2, 0xfa]);
        } else if n >= 16 {
            if n == 24 {
                match self {
                    Self::Left => code.emit(&[0x88, 0xc6, 0x30, 0xd2, 0x31, 0xc0]),
                    Self::Logical => code.emit(&[0x88, 0xf0, 0x30, 0xe4, 0x31, 0xd2]),
                    Self::Arithmetic => code.emit(&[0x88, 0xf0, 0x98, 0x99]),
                }
            } else if n == 31 && self == Self::Arithmetic {
                code.emit(&[0x89, 0xd0, 0x99, 0x89, 0xd0]);
            } else {
                let rm = self.whole_word(code);
                match n - 16 {
                    0 => {}
                    1 => code.emit(&[0xd1, rm]),
                    k if immediate => code.emit(&[0xc1, rm, k]),
                    2 => code.emit(&[0xd1, rm, 0xd1, rm]),
                    k => code.emit(&[0xb1, k, 0xd3, rm]),
                }
            }
        } else if n == 15 {
            // Rotate a single bit across the word boundary in the opposite
            // direction. Carry holds the one bit left for the other half.
            if self == Self::Left {
                code.emit(&[
                    0xd1, 0xea, 0xd1, 0xd8, 0x89, 0xc2, 0x19, 0xc0, 0x25, 0, 0x80,
                ]);
            } else {
                code.emit(&[0xd1, 0xe0, 0xd1, 0xd2, 0x89, 0xd0, 0x19, 0xd2]);
                if self == Self::Logical {
                    code.emit(&[0xf7, 0xda]);
                }
            }
        } else if n >= 10 {
            self.split(code, Some((n, immediate)));
        } else {
            let mut rem = n;
            if rem >= 8 {
                match self {
                    Self::Left => code.emit(&[0x88, 0xd6, 0x88, 0xe2, 0x88, 0xc4, 0x30, 0xc0]),
                    Self::Logical => code.emit(&[0x88, 0xe0, 0x88, 0xd4, 0x88, 0xf2, 0x30, 0xf6]),
                    Self::Arithmetic => {
                        code.emit(&[0x88, 0xe0, 0x88, 0xd4, 0x88, 0xf2]);
                        if immediate {
                            code.emit(&[0xc0, 0xfe, 7]); // sar dh,7
                        } else {
                            code.emit(&[0xd0, 0xe6, 0x18, 0xf6]); // shl dh,1; sbb dh,dh
                        }
                    }
                }
                rem -= 8;
            }
            for _ in 0..rem {
                code.emit(&self.step());
            }
        }
    }
}

/// Full 32-bit product in DX:AX from two equally extended frame words.
pub fn word_product(code: &mut rust16::machine::Segment, lhs: i16, rhs: i16, signed: bool) {
    code.bp_operand(0x8b, 0, lhs);
    code.bp_operand(0xf7, if signed { 5 } else { 4 }, rhs);
}

/// DX:AX *= CX:BX (mod 2^32). The two cross products only contribute
/// their low words. Preserve SI and DI so they can hold live locals.
pub const MUL32: &[u8] = &[
    0x50, 0x52, // push ax; push dx
    0xf7, 0xe1, 0x91, // mul cx; xchg ax,cx
    0x58, 0xf7, 0xe3, 0x01, 0xc1, // pop ax; mul bx; add cx,ax
    0x58, 0xf7, 0xe3, 0x01, 0xca, // pop ax; mul bx; add dx,cx
];

/// DX:AX *= BX (mod 2^32), no memory traffic.
pub const MUL32_WORD: &[u8] = &[
    0x92, 0x89, 0xd1, // xchg ax,dx; mov cx,dx
    0xf7, 0xe3, 0x91, // mul bx; xchg ax,cx
    0xf7, 0xe3, 0x01, 0xca, // mul bx; add dx,cx
];

/// DX:AX / BX, for a known nonzero word divisor. The high half of
/// each numerator is strictly below BX, including the intermediate
/// remainder. Select either the full quotient or the word remainder.
pub fn div32_word(code: &mut rust16::machine::Segment, rem: bool) {
    code.emit(&[
        0x92, 0x89, 0xd1, // xchg ax,dx; mov cx,dx
        0x31, 0xd2, 0xf7, 0xf3, // xor dx,dx; div bx
        0x91, 0xf7, 0xf3, // xchg ax,cx; div bx
    ]);
    if rem {
        code.emit(&[0x92, 0x31, 0xd2]); // xchg ax,dx; xor dx,dx
    } else {
        code.emit(&[0x89, 0xca]); // mov dx,cx
    }
}

/// First adjust a negative dividend by 2^k-1 so SAR rounds toward zero.
/// The signed remainder uses the same bias before and after masking.
/// For a double-word dividend, the sign comes from DX, and the caller
/// only requests remainders strictly smaller in magnitude than 2^15.
pub fn signed_bias(code: &mut rust16::machine::Segment, mask: u16, wide: bool, rem: bool) {
    if wide {
        code.emit(&[0xd1, 0xe2, 0x19, 0xd2]); // shl dx,1; sbb dx,dx
    } else {
        code.emit(&[0x99]); // cwd
    }
    if mask == 1 && !rem {
        code.emit(&[0x29, 0xd0]); // sub ax,dx
        return;
    }
    if mask == 0xff {
        code.emit(&[0x30, 0xf6]); // xor dh,dh
    } else {
        code.arithmetic_word(0xe2, mask); // and dx,mask
    }
    code.emit(&[0x01, 0xd0]); // add ax,dx
    if rem {
        if mask == 0xff {
            code.emit(&[0x30, 0xe4]); // xor ah,ah
        } else {
            code.emit(&[0x25]); // and ax,mask
            code.word(mask);
        }
        code.emit(&[0x29, 0xd0]); // sub ax,dx
        if wide {
            code.emit(&[0x99]); // cwd
        }
    }
}

/// Operand encodings for a checked add, subtract or narrow multiply.
/// AX (or DX:AX) already contains the left operand. Registers for a byte
/// operand must have an encodable low byte.
#[derive(Clone, Copy)]
pub enum CheckedRhs {
    Imm(u32),
    Frame(i16),
    Register(u8),
    Pair, // CX:BX
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum CheckedOp {
    Add,
    Sub,
    Mul,
}

/// Keep the last arithmetic flags intact. ADC/SBB compute OF for the full
/// double-word operation, and MUL/IMUL set CF and OF to the same bit.
/// Return the condition code that means "overflow".
pub fn checked(
    code: &mut rust16::machine::Segment,
    width: u64,
    signed: bool,
    op: CheckedOp,
    rhs: CheckedRhs,
) -> u8 {
    let mul = op == CheckedOp::Mul;
    let sub = op == CheckedOp::Sub;
    debug_assert!(matches!(width, 1 | 2) || (width == 4 && !mul));
    let word = u8::from(width != 1);
    let group = if signed { 5 } else { 4 };
    match rhs {
        CheckedRhs::Imm(v) => {
            // Even +0 and -0 must define carry and overflow.
            let opcode = match op {
                CheckedOp::Add => 0x04 | word,
                CheckedOp::Sub => 0x2c | word,
                CheckedOp::Mul => 0xb1 | (word << 3), // mov cl/cx,imm
            };
            code.emit(&[opcode]);
            if width == 1 {
                code.emit(&[v as u8]);
            } else {
                code.word(v as u16);
            }
            if mul {
                code.emit(&[0xf6 | word, 0xc1 | (group << 3)]);
            } else if width == 4 {
                code.arithmetic_word(if sub { 0xda } else { 0xd2 }, (v >> 16) as u16);
            }
        }
        CheckedRhs::Frame(off) => {
            if mul {
                code.bp_operand(0xf6 | word, group, off);
            } else {
                code.bp_operand(if sub { 0x2a | word } else { 0x02 | word }, 0, off);
                if width == 4 {
                    code.bp_operand(if sub { 0x1b } else { 0x13 }, 2, off + 2);
                }
            }
        }
        CheckedRhs::Register(r) => {
            debug_assert!(width <= 2 && r < if width == 1 { 4 } else { 8 });
            if mul {
                code.emit(&[0xf6 | word, 0xc0 | (group << 3) | r]);
            } else {
                code.emit(&[if sub { 0x2a | word } else { 0x02 | word }, 0xc0 | r]);
            }
        }
        CheckedRhs::Pair => {
            debug_assert!(width == 4);
            if sub {
                code.emit(&[0x29, 0xd8, 0x19, 0xca]); // sub ax,bx; sbb dx,cx
            } else {
                code.emit(&[0x01, 0xd8, 0x11, 0xca]); // add ax,bx; adc dx,cx
            }
        }
    }
    if signed && !mul { 0 } else { 2 }
}

/// Clamp the just-computed add or subtract. The wrapped sign flag is
/// inverted on signed overflow. MOV leaves SF intact, so decrementing
/// MIN on the positive-overflow path produces MAX without a reload.
pub fn saturate(code: &mut rust16::machine::Segment, width: u64, signed: bool, add: bool) {
    debug_assert!(matches!(width, 1 | 2 | 4));
    let clamp: &[u8] = match (signed, add, width) {
        (true, _, 1) => &[0xb8, 0x80, 0, 0x79, 1, 0x48],
        (true, _, 2) => &[0xb8, 0, 0x80, 0x79, 1, 0x48],
        (true, _, 4) => &[0xb8, 0, 0, 0xba, 0, 0x80, 0x79, 2, 0x4a, 0x48],
        (false, true, 1) => &[0xb0, 0xff],
        (false, true, 2) => &[0xb8, 0xff, 0xff],
        (false, true, 4) => &[0xb8, 0xff, 0xff, 0x99],
        (false, false, 1 | 2) => &[0x31, 0xc0],
        (false, false, 4) => &[0x31, 0xc0, 0x99],
        _ => unreachable!(),
    };
    code.emit(&[if signed { 0x71 } else { 0x73 }, clamp.len() as u8]); // jno / jnc
    code.emit(clamp);
    if width == 1 {
        code.emit(&[0x30, 0xe4]);
    }
}

/// Select in registers. First operand AL / AX / DX:AX, second operand
/// CL / CX / CX:BX. Only the most significant word compares as signed.
pub fn minmax(code: &mut rust16::machine::Segment, width: u64, signed: bool, min: bool) {
    debug_assert!(matches!(width, 1 | 2 | 4));
    let less = if signed { 0x7c } else { 0x72 };
    let more = if signed { 0x7f } else { 0x77 };
    if width == 4 {
        code.emit(&[0x39, 0xca]); // cmp dx,cx
        code.emit(&[if min { less } else { more }, 10]);
        code.emit(&[if min { more } else { less }, 4]);
        code.emit(&[0x39, 0xd8, if min { 0x76 } else { 0x73 }, 4]); // cmp ax,bx; jbe/jae
        code.emit(&[0x89, 0xd8, 0x89, 0xca]);
    } else {
        let keep = if min { more ^ 1 } else { less ^ 1 };
        code.emit(&[
            if width == 1 { 0x38 } else { 0x39 },
            0xc8,
            keep,
            2,
            0x89,
            0xc8,
        ]);
        if width == 1 {
            code.emit(&[0x30, 0xe4]);
        }
    }
}

/// Materialize OF or CF in CL. The pre-386 OF sequence contains a
/// fixed short hop and must be kept out of peephole rewriting.
pub fn overflow_to_cl(cc: u8, setcc: bool) -> &'static [u8] {
    match (cc, setcc) {
        (0, true) => &[0x0f, 0x90, 0xc1],        // seto cl
        (2, true) => &[0x0f, 0x92, 0xc1],        // setc cl
        (2, false) => &[0x18, 0xc9, 0xf6, 0xd9], // sbb cl,cl; neg cl
        (0, false) => &[0xb1, 0, 0x71, 1, 0x41], // mov cl,0; jno +1; inc cx
        _ => unreachable!(),
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Eq)]
pub enum Op {
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Xor,
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Shl,
    Shr,
}

#[derive(Copy, Clone)]
pub struct Width {
    bits: u32,
    mask: u128,
}

impl Width {
    pub fn new(bytes: u64) -> Option<Self> {
        if !matches!(bytes, 1 | 2 | 4 | 8 | 16) {
            return None;
        }
        let bits = bytes as u32 * 8;
        Some(Self {
            bits,
            mask: u128::MAX >> (128 - bits),
        })
    }

    pub fn truncate(self, v: u128) -> u128 {
        v & self.mask
    }

    fn signed(self, v: u128) -> i128 {
        let shift = 128 - self.bits;
        ((v << shift) as i128) >> shift
    }

    pub fn cast(self, v: u128, signed: bool, dst: Self) -> u128 {
        dst.truncate(if signed {
            self.signed(v) as u128
        } else {
            self.truncate(v)
        })
    }

    /// Checked arithmetic uses separate MIR overflow tuples and asserts.
    /// Leave exceptional divisors in the original MIR even for narrow types.
    pub fn fold(self, op: Op, signed: bool, a: u128, b: u128) -> Option<u128> {
        let x = self.truncate(a);
        let y = self.truncate(b);
        let shift = (b as u32) & (self.bits - 1);
        let cmp = || {
            if signed {
                self.signed(x).cmp(&self.signed(y))
            } else {
                x.cmp(&y)
            }
        };
        let result = match op {
            Op::Eq => u128::from(x == y),
            Op::Ne => u128::from(x != y),
            Op::Lt => u128::from(cmp().is_lt()),
            Op::Le => u128::from(cmp().is_le()),
            Op::Gt => u128::from(cmp().is_gt()),
            Op::Ge => u128::from(cmp().is_ge()),
            Op::And => x & y,
            Op::Or => x | y,
            Op::Xor => x ^ y,
            Op::Add => x.wrapping_add(y),
            Op::Sub => x.wrapping_sub(y),
            Op::Mul => x.wrapping_mul(y),
            Op::Shl => x << shift,
            Op::Shr if signed => (self.signed(x) >> shift) as u128,
            Op::Shr => x >> shift,
            Op::Div | Op::Rem => {
                if y == 0 || (signed && x == 1 << (self.bits - 1) && y == self.mask) {
                    return None;
                }
                let div = matches!(op, Op::Div);
                if signed {
                    let (lhs, rhs) = (self.signed(x), self.signed(y));
                    (if div { lhs / rhs } else { lhs % rhs }) as u128
                } else if div {
                    x / y
                } else {
                    x % y
                }
            }
        };
        Some(self.truncate(result))
    }
}

/// Closed unsigned bounds. All endpoints are mathematical values in the
/// destination width. Unknown operands use the complete range of their type.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Interval {
    pub lo: u128,
    pub hi: u128,
}

impl Interval {
    pub fn point(v: u128) -> Self {
        Self { lo: v, hi: v }
    }

    pub fn singleton(self) -> Option<u128> {
        (self.lo == self.hi).then_some(self.lo)
    }
}

impl Width {
    pub fn domain(self) -> Interval {
        Interval {
            lo: 0,
            hi: self.mask,
        }
    }

    pub fn project(self, x: Interval) -> Interval {
        if x.lo <= x.hi && x.hi <= self.mask {
            x
        } else {
            self.domain()
        }
    }

    /// Validate an unsigned comparison by covering every achievable ordering,
    /// independently of the decision rules in infer. Crossed endpoints alone
    /// are insufficient for Eq/Ne if two intervals overlap in their interiors.
    pub fn certifies(self, op: Op, x: Interval, y: Interval, result: u128) -> bool {
        if !matches!(op, Op::Eq | Op::Ne | Op::Lt | Op::Le | Op::Gt | Op::Ge)
            || x.lo > x.hi
            || y.lo > y.hi
            || x.hi > self.mask
            || y.hi > self.mask
        {
            return false;
        }
        let check = |a, b| self.fold(op, false, a, b) == Some(result);
        let common = x.lo.max(y.lo);
        check(x.lo, y.hi) && check(x.hi, y.lo) && (common > x.hi.min(y.hi) || check(common, common))
    }

    /// Return a bound only when all inputs are covered. In particular,
    /// reject potentially wrapping endpoint arithmetic, zero divisors,
    /// out-of-range shifts and comparisons with both outcomes possible.
    pub fn infer(self, op: Op, x: Interval, y: Interval) -> Option<Interval> {
        let Interval { lo: a, hi: b } = x;
        let Interval { lo: c, hi: d } = y;
        if a > b || c > d || b > self.mask || d > self.mask {
            return None;
        }
        let truth = |yes: bool, no: bool| (yes || no).then_some(Interval::point(yes as u128));
        let (lo, hi) = match op {
            Op::Eq => return truth(a == d && b == c, b < c || d < a),
            Op::Ne => return truth(b < c || d < a, a == d && b == c),
            Op::Lt => return truth(b < c, d <= a),
            Op::Le => return truth(b <= c, d < a),
            Op::Gt => return truth(d < a, b <= c),
            Op::Ge => return truth(d <= a, b < c),
            Op::And => (0, b.min(d)),
            Op::Or | Op::Xor => {
                let mask = u128::MAX.checked_shr((b | d).leading_zeros()).unwrap_or(0);
                (if matches!(op, Op::Or) { a.max(c) } else { 0 }, mask)
            }
            Op::Add => (a.checked_add(c)?, b.checked_add(d)?),
            Op::Sub => (a.checked_sub(d)?, b.checked_sub(c)?),
            Op::Mul => (a.checked_mul(c)?, b.checked_mul(d)?),
            Op::Div if c > 0 => (a / d, b / c),
            Op::Rem if c > b => (a, b),
            Op::Rem if c > 0 => (0, b.min(d - 1)),
            Op::Shr if d < u128::from(self.bits) => (a >> d, b >> c),
            Op::Shl if d < u128::from(self.bits) && b <= self.mask >> d => (a << c, b << d),
            _ => return None,
        };
        (lo <= hi && hi <= self.mask).then_some(Interval { lo, hi })
    }
}
