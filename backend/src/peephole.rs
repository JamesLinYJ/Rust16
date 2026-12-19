//! Reloc-, label-, and instruction-boundary-safe 16/32-bit real-mode x86 peephole
//! optimizer. Local branches are subsequently relaxed by `rust16::machine::relax`.
//!
//! Operates on a tail span `[start..seg.bytes.len()]` without external branch targets.
//! The emitter may mark an indivisible register-only sequence with internal jumps
//! emitted within a basic block (no `Segment::labels`, `Segment::branches`, or
//! `Segment::publics` exist at offsets `> start`).
//!
//! Architecture (Phase L — Proof-Guided Inductive Dataflow Optimization):
//! 1. **Extended `decode_insn_len`**: Decodes 8086/186/286/386 real-mode instructions
//!    including `0x66` (`o32`), `0x68`/`0x6A` (`push imm16/imm8`), `0x0F` (`80..8F`
//!    `Jcc rel16`, `90..9F` `SETcc`, `AF` `IMUL`, `B6`/`B7`/`BE`/`BF` `MOVZX`/`MOVSX`),
//!    `0xEB`/`0x70..0x7F` short branches, and segment overrides (`26`/`2E`/`36`/`3E`/`64`/`65`).
//! 2. **Unified Linear-Time Whole-Block Forward `AbsState` Pass**: Tracks symbolic
//!    value numbers and constants across all GPRs (`16`/`32`/`8`-bit low) and `[bp+d]`
//!    stack slots (width 1/2/4) across arbitrary block length `N`, generalizing all local
//!    rules (`P1–P7`, `P11–P18`, `P20`) plus native 386 `0x66` 32-bit elisions.
//!    Strictly invalidates all memory slots on any indirect store (`[bx/si/di/moffs]`),
//!    segment-override store, call, string op, `protected` instruction, or unknown barrier (H4 safe),
//!    and invalidates exact overlapping `[bp+d..d+w)` byte ranges on every `[bp+d]` store.
//! 3. **Unified Linear-Time Backward Dead-Register & Dead-Flag Pass**: Tracks exact
//!    separate low-16 (`live_lo16`), high-16 (`live_hi16`), and arithmetic-flag (`live_flags`)
//!    liveness backward from block exit (all-live unless the MIR plan proves an index dead), eliminating dead
//!    pure register writes across arbitrary distance `N` (generalizing `P8`/`P19` for all GPRs)
//!    and folding `mov r, 0 -> xor r, r`, `add r, 1 -> inc r`, `sub r, 1 -> dec r` when flags
//!    are provably dead.

use rust16::machine::Segment;

/// A complete machine-code template whose branches stay inside the
/// template or land at its end. The emitter guarantees it touches only
/// the indicated registers (AX..BX) and flags, with no memory or external
/// entries. It moves as one unit, so its relative displacements never
/// change. Include input registers in the mask even when preserved.
/// The original register definitions and all flags remain live on entry.
#[derive(Clone, Copy, Debug)]
pub struct RegisterSpan {
    pub start: usize,
    pub end: usize,
    pub clobbers: u8,
}

#[derive(Clone, Copy, Debug)]
struct Insn {
    off: usize,
    len: usize,
    protected: bool,
    clobbers: u8,
}

/// Decodes the byte length of one 16/32-bit real-mode x86 instruction at `bytes[pos..]`,
/// returning `None` for any opcode outside the supported subset or if truncated.
pub fn decode_insn_len(bytes: &[u8], pos: usize) -> Option<usize> {
    let first = bytes.get(pos).copied()?;

    // REP / REPE / REPNE prefix followed by string instruction (optional `0x66` for 32-bit).
    if matches!(first, 0xf2 | 0xf3) {
        let next = bytes.get(pos + 1).copied()?;
        if matches!(next, 0xa4..=0xa7 | 0xaa..=0xaf) {
            return Some(2);
        }
        if next == 0x66 {
            let s3 = bytes.get(pos + 2).copied()?;
            if matches!(s3, 0xa5 | 0xa7 | 0xab | 0xad | 0xaf) {
                return Some(3);
            }
        }
        return None;
    }

    // Consume at most one segment override and/or one `0x66` operand-size prefix.
    let mut cur = pos;
    let mut has_seg = false;
    let mut o32 = false;
    loop {
        let b = bytes.get(cur).copied()?;
        match b {
            0x26 | 0x2e | 0x36 | 0x3e | 0x64 | 0x65 => {
                if has_seg {
                    return None;
                }
                has_seg = true;
                cur += 1;
            }
            0x66 => {
                if o32 {
                    return None;
                }
                o32 = true;
                cur += 1;
            }
            _ => break,
        }
    }

    let b = bytes.get(cur).copied()?;
    let imm_w = if o32 { 4 } else { 2 };

    let modrm_extra = |mpos: usize| -> Option<usize> {
        let m = bytes.get(mpos).copied()?;
        let md = m >> 6;
        let rm = m & 7;
        let disp = match md {
            0 => {
                if rm == 6 {
                    2
                } else {
                    0
                }
            }
            1 => 1,
            2 => 2,
            _ => 0,
        };
        if mpos + 1 + disp <= bytes.len() {
            Some(1 + disp)
        } else {
            None
        }
    };

    let body_len = match b {
        // Two-byte 0x0F escape (386+: Jcc rel16, SETcc, IMUL r,r/m, MOVZX/MOVSX)
        0x0f => {
            let sub = bytes.get(cur + 1).copied()?;
            match sub {
                0x80..=0x8f => {
                    if o32 {
                        return None;
                    }
                    4
                }
                0xa4 | 0xac => 3 + modrm_extra(cur + 2)?, // SHLD/SHRD r/m,reg,imm8
                0x90..=0x9f | 0xa5 | 0xad | 0xaf | 0xb6 | 0xb7 | 0xbe | 0xbf => {
                    2 + modrm_extra(cur + 2)?
                }
                _ => return None,
            }
        }
        // 1-byte instructions (excluding 0x9a CALL FAR which is 5 bytes!)
        0x06
        | 0x07
        | 0x0e
        | 0x16
        | 0x17
        | 0x1e
        | 0x1f
        | 0x40..=0x5f
        | 0x90..=0x99
        | 0x9b..=0x9f
        | 0xa4..=0xa7
        | 0xaa..=0xaf
        | 0xc3
        | 0xc9
        | 0xcb
        | 0xf5
        | 0xf8..=0xfd => 1,
        // 2-byte (opcode + imm8 / rel8)
        0x04
        | 0x0c
        | 0x14
        | 0x1c
        | 0x24
        | 0x2c
        | 0x34
        | 0x3c
        | 0x6a
        | 0x70..=0x7f
        | 0xa8
        | 0xb0..=0xb7
        | 0xcd
        | 0xeb => 2,
        // opcode + imm16 (or imm32 under 0x66)
        0x05 | 0x0d | 0x15 | 0x1d | 0x25 | 0x2d | 0x35 | 0x3d | 0x68 | 0xa9 | 0xb8..=0xbf => {
            1 + imm_w
        }
        // opcode + 16-bit moffs (address size stays 16-bit even with 0x66)
        0xa0..=0xa3 => 3,
        // 3-byte rel16 CALL/JMP (reject 0x66 rel32 in 16-bit mode)
        0xe8 | 0xe9 => {
            if o32 {
                return None;
            }
            3
        }
        // 4-byte ENTER imm16, imm8
        0xc8 => {
            if o32 {
                return None;
            }
            4
        }
        // 5-byte CALL FAR / JMP FAR ptr16:16
        0x9a | 0xea => {
            if o32 {
                return None;
            }
            5
        }
        // ModRM only
        0x00..=0x03
        | 0x08..=0x0b
        | 0x10..=0x13
        | 0x18..=0x1b
        | 0x20..=0x23
        | 0x28..=0x2b
        | 0x30..=0x33
        | 0x38..=0x3b
        | 0x84..=0x8e
        | 0xd0..=0xd3
        | 0xfe
        | 0xff => 1 + modrm_extra(cur + 1)?,
        // ModRM + imm8
        0x6b | 0x80 | 0x82 | 0x83 | 0xc0 | 0xc1 | 0xc6 => 1 + modrm_extra(cur + 1)? + 1,
        // ModRM + imm16 (or imm32 under 0x66)
        0x69 | 0x81 | 0xc7 => 1 + modrm_extra(cur + 1)? + imm_w,
        // Group 3 byte (TEST /0,/1 has imm8; NOT/NEG/MUL/IMUL/DIV/IDIV have no imm)
        0xf6 => {
            let m = bytes.get(cur + 1).copied()?;
            let ext = (m >> 3) & 7;
            let imm = if ext <= 1 { 1 } else { 0 };
            1 + modrm_extra(cur + 1)? + imm
        }
        // Group 3 word/dword (TEST /0,/1 has imm16/32)
        0xf7 => {
            let m = bytes.get(cur + 1).copied()?;
            let ext = (m >> 3) & 7;
            let imm = if ext <= 1 { imm_w } else { 0 };
            1 + modrm_extra(cur + 1)? + imm
        }
        _ => return None,
    };

    let total = (cur - pos) + body_len;
    if pos + total <= bytes.len() {
        Some(total)
    } else {
        None
    }
}

/// Decodes `[bp+disp]` displacement for a non-prefixed instruction whose ModRM is `insn[1]`.
/// Returns `Some((reg_field, disp16))` if `m` encodes `[bp+disp8]` or `[bp+disp16]`.
fn bp_modrm(insn: &[u8]) -> Option<(u8, i16)> {
    let m = *insn.get(1)?;
    let md = m >> 6;
    let reg = (m >> 3) & 7;
    let rm = m & 7;
    if rm != 6 {
        return None;
    }
    match md {
        1 if insn.len() >= 3 => Some((reg, insn[2] as i8 as i16)),
        2 if insn.len() >= 4 => Some((reg, i16::from_le_bytes([insn[2], insn[3]]))),
        _ => None,
    }
}

/// Exact length check variant of `bp_modrm` for instructions with no trailing immediate.
fn bp_modrm_exact(insn: &[u8]) -> Option<(u8, i16)> {
    let m = *insn.get(1)?;
    let md = m >> 6;
    let reg = (m >> 3) & 7;
    let rm = m & 7;
    if rm != 6 {
        return None;
    }
    match md {
        1 if insn.len() == 3 => Some((reg, insn[2] as i8 as i16)),
        2 if insn.len() == 4 => Some((reg, i16::from_le_bytes([insn[2], insn[3]]))),
        _ => None,
    }
}

fn is_store_bp_r16(insn: &[u8]) -> Option<(u8, i16)> {
    if insn.first() == Some(&0x89) {
        bp_modrm_exact(insn)
    } else {
        None
    }
}

fn is_load_bp_r16(insn: &[u8]) -> Option<(u8, i16)> {
    if insn.first() == Some(&0x8b) {
        bp_modrm_exact(insn)
    } else {
        None
    }
}

fn is_store_bp_r32(insn: &[u8]) -> Option<(u8, i16)> {
    if insn.first() == Some(&0x66) {
        is_store_bp_r16(&insn[1..])
    } else {
        None
    }
}

fn is_load_bp_r32(insn: &[u8]) -> Option<(u8, i16)> {
    if insn.first() == Some(&0x66) {
        is_load_bp_r16(&insn[1..])
    } else {
        None
    }
}

fn is_push_bp_word(insn: &[u8]) -> Option<i16> {
    if insn.first() == Some(&0xff)
        && let Some((6, disp)) = bp_modrm_exact(insn)
    {
        Some(disp)
    } else {
        None
    }
}

fn is_store_bp_r8(insn: &[u8]) -> Option<(u8, i16)> {
    if insn.first() == Some(&0x88) {
        bp_modrm_exact(insn)
    } else {
        None
    }
}

fn is_load_bp_r8(insn: &[u8]) -> Option<(u8, i16)> {
    if insn.first() == Some(&0x8a) {
        bp_modrm_exact(insn)
    } else {
        None
    }
}

/// Returns the base-register read mask (for ModRM memory addressing modes) and whether
/// the ModRM references memory (`md != 3`).
fn modrm_mem_info(m: u8) -> (bool, u8) {
    let md = m >> 6;
    let rm = m & 7;
    if md == 3 {
        return (false, 0);
    }
    let mask = match rm {
        0 => (1 << 3) | (1 << 6), // [bx+si]
        1 => (1 << 3) | (1 << 7), // [bx+di]
        2 => (1 << 5) | (1 << 6), // [bp+si]
        3 => (1 << 5) | (1 << 7), // [bp+di]
        4 => 1 << 6,              // [si]
        5 => 1 << 7,              // [di]
        6 => {
            if md == 0 {
                0
            } else {
                1 << 5 // [bp+disp]
            }
        }
        7 => 1 << 3, // [bx]
        _ => 0,
    };
    (true, mask)
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Val8 {
    Const(u8),
    Sym(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Val16 {
    Const(u16),
    Sym(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Val32 {
    Const(u32),
    Sym(u32),
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum SlotVal {
    B8(Val8),
    B16(Val16),
    B32(Val32),
}

impl SlotVal {
    fn width(self) -> i32 {
        match self {
            SlotVal::B8(_) => 1,
            SlotVal::B16(_) => 2,
            SlotVal::B32(_) => 4,
        }
    }
}

/// Whole-block abstract symbolic state for sound linear-time forward value numbering.
/// Invariant: for every concrete execution state `s`, every non-`None` entry in `reg16`,
/// `reg32`, `reg8_lo`, and `bp_slots` agrees with `s`, and `flags_zero_ax` / `flags_zero_eax`
/// hold only when `AX == 0` (resp. `EAX == 0`) AND the exact CPU flags equal those produced by
/// `xor ax, ax` (resp. `xor eax, eax`).
struct AbsState {
    reg16: [Option<Val16>; 8],
    reg32: [Option<Val32>; 8],
    reg8_lo: [Option<Val8>; 4],
    /// Known `[bp + disp]` slots (capped at 32 entries so lookup/invalidation is strictly O(1)).
    bp_slots: Vec<(i16, SlotVal)>,
    flags_zero_ax: bool,
    flags_zero_eax: bool,
    next_sym: u32,
}

impl AbsState {
    fn new() -> Self {
        Self {
            reg16: [None; 8],
            reg32: [None; 8],
            reg8_lo: [None; 4],
            bp_slots: Vec::with_capacity(16),
            flags_zero_ax: false,
            flags_zero_eax: false,
            next_sym: 1,
        }
    }

    fn fresh_sym(&mut self) -> u32 {
        // Reserve byte offsets for equal low/high parts of this value.
        // A valid 16-bit code segment has far fewer than 2^30 instructions.
        let id = self.next_sym;
        self.next_sym += 4;
        id
    }

    fn reset_all(&mut self) {
        self.reg16 = [None; 8];
        self.reg32 = [None; 8];
        self.reg8_lo = [None; 4];
        self.bp_slots.clear();
        self.flags_zero_ax = false;
        self.flags_zero_eax = false;
    }

    fn invalidate_all_mem(&mut self) {
        self.bp_slots.clear();
    }

    fn invalidate_bp_range(&mut self, disp: i16, width: i32) {
        let lo = i32::from(disp);
        let hi = lo + width;
        self.bp_slots.retain(|&(d2, v2)| {
            let lo2 = i32::from(d2);
            let hi2 = lo2 + v2.width();
            hi <= lo2 || hi2 <= lo
        });
    }

    fn set_bp(&mut self, disp: i16, val: SlotVal) {
        self.invalidate_bp_range(disp, val.width());
        if self.bp_slots.len() >= 32 {
            self.bp_slots.remove(0);
        }
        self.bp_slots.push((disp, val));
    }

    fn get_bp16(&self, disp: i16) -> Option<Val16> {
        self.bp_slots.iter().find_map(|&(d, v)| {
            let off = i32::from(disp) - i32::from(d);
            match (off, v) {
                (0, SlotVal::B16(x)) => Some(x),
                (0..=2, SlotVal::B32(Val32::Const(x))) => {
                    Some(Val16::Const((x >> (8 * off)) as u16))
                }
                (0..=2, SlotVal::B32(Val32::Sym(x))) => Some(Val16::Sym(x + off as u32)),
                _ => None,
            }
        })
    }

    fn get_bp32(&self, disp: i16) -> Option<Val32> {
        self.bp_slots.iter().find_map(|&(d, v)| {
            if d == disp
                && let SlotVal::B32(v32) = v
            {
                Some(v32)
            } else {
                None
            }
        })
    }

    fn get_bp8(&self, disp: i16) -> Option<Val8> {
        self.bp_slots.iter().find_map(|&(d, v)| {
            let off = i32::from(disp) - i32::from(d);
            match (off, v) {
                (0, SlotVal::B8(x)) => Some(x),
                (0..=1, SlotVal::B16(Val16::Const(x))) => Some(Val8::Const((x >> (8 * off)) as u8)),
                (0..=3, SlotVal::B32(Val32::Const(x))) => Some(Val8::Const((x >> (8 * off)) as u8)),
                (0..=1, SlotVal::B16(Val16::Sym(x))) | (0..=3, SlotVal::B32(Val32::Sym(x))) => {
                    Some(Val8::Sym(x + off as u32))
                }
                _ => None,
            }
        })
    }

    fn clear_flags(&mut self) {
        self.flags_zero_ax = false;
        self.flags_zero_eax = false;
    }

    fn clobber_reg(&mut self, r: u8) {
        let idx = (r & 7) as usize;
        self.reg16[idx] = None;
        self.reg32[idx] = None;
        if idx < 4 {
            self.reg8_lo[idx] = None;
        }
        if idx == 0 {
            self.flags_zero_ax = false;
            self.flags_zero_eax = false;
        }
    }

    fn set_reg16(&mut self, r: u8, v: Val16) {
        let idx = (r & 7) as usize;
        if idx == 4 || idx == 5 {
            self.clobber_reg(r);
            return;
        }
        self.reg16[idx] = Some(v);
        self.reg32[idx] = None;
        if idx < 4 {
            self.reg8_lo[idx] = match v {
                Val16::Const(c) => Some(Val8::Const(c as u8)),
                Val16::Sym(id) => Some(Val8::Sym(id)),
            };
        }
        if idx == 0 && v != Val16::Const(0) {
            self.flags_zero_ax = false;
            self.flags_zero_eax = false;
        }
    }

    fn set_reg32(&mut self, r: u8, v: Val32) {
        let idx = (r & 7) as usize;
        if idx == 4 || idx == 5 {
            self.clobber_reg(r);
            return;
        }
        self.reg32[idx] = Some(v);
        self.reg16[idx] = match v {
            Val32::Const(c) => Some(Val16::Const(c as u16)),
            Val32::Sym(id) => Some(Val16::Sym(id)),
        };
        if idx < 4 {
            self.reg8_lo[idx] = match v {
                Val32::Const(c) => Some(Val8::Const(c as u8)),
                Val32::Sym(id) => Some(Val8::Sym(id)),
            };
        }
        if idx == 0 && v != Val32::Const(0) {
            self.flags_zero_ax = false;
            self.flags_zero_eax = false;
        }
    }

    fn set_reg8_lo(&mut self, r: u8, v: Val8) {
        let idx = (r & 3) as usize;
        self.reg8_lo[idx] = Some(v);
        self.reg16[idx] = None;
        self.reg32[idx] = None;
        if idx == 0 {
            self.flags_zero_ax = false;
            self.flags_zero_eax = false;
        }
    }

    fn clobber_reg8(&mut self, r8: u8) {
        let parent = r8 & 3;
        let is_high = (r8 & 4) != 0;
        self.reg16[parent as usize] = None;
        self.reg32[parent as usize] = None;
        if !is_high {
            self.reg8_lo[parent as usize] = None;
        }
        if parent == 0 {
            self.flags_zero_ax = false;
            self.flags_zero_eax = false;
        }
    }

    fn find_reg8_with(&self, v: Val8) -> Option<u8> {
        self.reg8_lo
            .iter()
            .position(|&r| r == Some(v))
            .map(|r| r as u8)
    }

    /// Replace a read-only BP operand by an equal register. Keep the operand
    /// order (notably for CMP, SBB and ADC), flags and immediate width.
    /// Memory destinations, segment overrides and indirect addresses never match.
    fn forward_bp_read(&self, s: &[u8], out: &mut Vec<u8>) -> bool {
        if self.bp_slots.is_empty() {
            return false;
        }
        let wide = s[0] == 0x66;
        let first = usize::from(wide);
        let escaped = s[first] == 0x0f;
        let op_at = first + usize::from(escaped);
        let body = &s[op_at..];
        let Some((field, disp)) = bp_modrm(body) else {
            return false;
        };
        let op = body[0];
        let word_size = if wide { 4 } else { 2 };
        let width = match (escaped, op) {
            (true, 0xb6 | 0xbe) => 1,
            (true, 0xb7 | 0xbf) => 2,
            (true, 0xaf) => word_size,
            (false, 0x02 | 0x0a | 0x12 | 0x1a | 0x22 | 0x2a | 0x32 | 0x38 | 0x3a | 0x84) => 1,
            (
                false,
                0x03 | 0x0b | 0x13 | 0x1b | 0x23 | 0x2b | 0x33 | 0x39 | 0x3b | 0x85 | 0x69 | 0x6b,
            ) => word_size,
            (false, 0x80) if field == 7 => 1,
            (false, 0x81 | 0x83) if field == 7 => word_size,
            (false, 0xf6) if field == 0 || field >= 4 => 1,
            (false, 0xf7) if field == 0 || field >= 4 => word_size,
            _ => return false,
        };
        let Some(r) = (match width {
            1 => self.get_bp8(disp).and_then(|v| self.find_reg8_with(v)),
            2 => self.get_bp16(disp).and_then(|v| self.find_reg16_with(v)),
            _ => self.get_bp32(disp).and_then(|v| self.find_reg32_with(v)),
        }) else {
            return false;
        };
        let imm_at = if body[1] >> 6 == 1 { 3 } else { 4 };
        out.extend_from_slice(&s[..op_at]);
        match (escaped, r, op, field) {
            (false, 0, 0x80 | 0x81, 7) => out.push(0x3c | (op & 1)), // CMP A, imm
            (false, 0, 0xf6 | 0xf7, 0) => out.push(0xa8 | (op & 1)), // TEST A, imm
            _ => out.extend_from_slice(&[op, 0xc0 | (field << 3) | r]),
        }
        out.extend_from_slice(&body[imm_at..]);
        true
    }

    fn find_reg16_with(&self, v: Val16) -> Option<u8> {
        [0u8, 1, 2, 3, 6, 7]
            .into_iter()
            .find(|&r| self.reg16[r as usize] == Some(v))
    }

    fn find_reg32_with(&self, v: Val32) -> Option<u8> {
        [0u8, 1, 2, 3, 6, 7]
            .into_iter()
            .find(|&r| self.reg32[r as usize] == Some(v))
    }

    /// If dst already equals rhs at this width, then
    ///   MOV dst, src ; OP dst, rhs   ==   OP dst, src
    /// for commutative operations. MOV preserves CF for ADC. A BP load keeps
    /// the same width, address, segment and order, and rhs is never written.
    /// In particular, do not use this identity for SUB, SBB, CMP or TEST.
    fn fold_commutative(&self, load: &[u8], op: &[u8], out: &mut Vec<u8>) -> bool {
        let wide = load[0] == 0x66;
        let (load, op) = if wide {
            let Some(op) = op.strip_prefix(&[0x66]) else {
                return false;
            };
            (&load[1..], op)
        } else {
            (load, op)
        };
        let [alu, m] = *op else { return false };
        let kind = alu & 0xf8;
        if !matches!(kind, 0x00 | 0x08 | 0x10 | 0x20 | 0x30)
            || !matches!(alu & 7, 1 | 3)
            || m < 0xc0
        {
            return false;
        }
        let (a, b) = ((m >> 3) & 7, m & 7);
        let (dst, rhs) = if alu & 2 == 0 { (b, a) } else { (a, b) };
        if dst == rhs || matches!(dst, 4 | 5) || matches!(rhs, 4 | 5) {
            return false;
        }
        let (d, r) = (dst as usize, rhs as usize);
        let equal = if wide {
            self.reg32[d].is_some() && self.reg32[d] == self.reg32[r]
        } else {
            self.reg16[d].is_some() && self.reg16[d] == self.reg16[r]
        };
        if !equal {
            return false;
        }
        let first = out.len();
        match *load {
            [0x8b, modrm, ..]
                if (modrm >> 3) & 7 == dst && (modrm >= 0xc0 || bp_modrm_exact(load).is_some()) =>
            {
                if wide {
                    out.push(0x66);
                }
                out.push(kind | 3);
                out.extend_from_slice(&load[1..]);
            }
            [0x89, modrm] if modrm >= 0xc0 && modrm & 7 == dst => {
                if wide {
                    out.push(0x66);
                }
                out.extend_from_slice(&[kind | 1, modrm]);
            }
            [mov @ 0xb8..=0xbf, ref imm @ ..]
                if mov & 7 == dst && imm.len() == if wide { 4 } else { 2 } =>
            {
                if wide {
                    out.push(0x66);
                }
                let sign = if imm[0] < 0x80 { 0 } else { 0xff };
                if (wide || dst != 0) && imm[1..].iter().all(|&b| b == sign) {
                    out.extend_from_slice(&[0x83, 0xc0 | kind | dst, imm[0]]);
                } else {
                    if dst == 0 {
                        out.push(kind | 5);
                    } else {
                        out.extend_from_slice(&[0x81, 0xc0 | kind | dst]);
                    }
                    out.extend_from_slice(imm);
                }
            }
            _ => return false,
        }
        debug_assert!(out.len() - first < load.len() + op.len() + 2 * usize::from(wide));
        true
    }

    /// Conservatively advance `AbsState` over a decoded non-rewritten instruction `s`.
    fn step_opaque(&mut self, s: &[u8]) {
        if s.is_empty() {
            self.reset_all();
            return;
        }
        let mut cur = 0usize;
        let mut has_seg = false;
        let mut o32 = false;
        while cur < s.len() {
            match s[cur] {
                0x26 | 0x2e | 0x36 | 0x3e | 0x64 | 0x65 => {
                    has_seg = true;
                    cur += 1;
                }
                0x66 => {
                    o32 = true;
                    cur += 1;
                }
                _ => break,
            }
        }
        if cur >= s.len() {
            self.reset_all();
            return;
        }
        let op = s[cur];
        let body = &s[cur..];

        // REP string ops / calls / jumps / interrupts / enter / leave: full barrier
        if matches!(
            op,
            0x70..=0x7f
                | 0x9a
                | 0xa4..=0xa7
                | 0xaa..=0xaf
                | 0xc3
                | 0xc8
                | 0xc9
                | 0xcb
                | 0xcd
                | 0xe8
                | 0xe9
                | 0xea
                | 0xeb
                | 0xf2
                | 0xf3
        ) {
            self.reset_all();
            return;
        }

        // NOP / flag-only / segment push/pop
        match op {
            0x90 => return,
            0x06 | 0x0e | 0x16 | 0x1e | 0x68 | 0x6a => return, // push seg / push imm
            0x07 | 0x17 | 0x1f => return,                      // pop seg (no GPR/BP-slot write)
            0x50..=0x57 => return,                             // push r16/r32
            0x58..=0x5f => {
                let r = op & 7;
                if r == 5 {
                    self.reset_all();
                } else {
                    self.clobber_reg(r);
                }
                return;
            }
            0xf5 | 0xf8..=0xfd => {
                self.clear_flags();
                return;
            }
            0x98 => {
                // cbw / cwde (modifies AX / EAX, no flags, no mem)
                self.clobber_reg(0);
                return;
            }
            0x99 => {
                // cwd / cdq (modifies DX / EDX, no flags, no mem)
                self.clobber_reg(2);
                return;
            }
            0x40..=0x4f => {
                // inc/dec r16/r32
                let r = op & 7;
                if r == 5 {
                    self.reset_all();
                } else {
                    self.clobber_reg(r);
                    self.clear_flags();
                }
                return;
            }
            0xb0..=0xb7 => {
                // mov r8, imm8
                let r8 = op & 7;
                if r8 < 4 {
                    self.set_reg8_lo(r8, Val8::Const(body[1]));
                } else {
                    self.clobber_reg8(r8);
                }
                return;
            }
            0xb8..=0xbf => {
                let r = op & 7;
                if r == 5 {
                    self.reset_all();
                } else if o32 && body.len() == 5 {
                    let v = u32::from_le_bytes([body[1], body[2], body[3], body[4]]);
                    self.set_reg32(r, Val32::Const(v));
                } else if !o32 && body.len() == 3 {
                    let v = u16::from_le_bytes([body[1], body[2]]);
                    self.set_reg16(r, Val16::Const(v));
                } else {
                    self.clobber_reg(r);
                }
                return;
            }
            0x04 | 0x0c | 0x14 | 0x1c | 0x24 | 0x2c | 0x34 => {
                // ALU al, imm8
                self.clobber_reg8(0);
                self.clear_flags();
                return;
            }
            0x05 | 0x0d | 0x15 | 0x1d | 0x25 | 0x2d | 0x35 => {
                // ALU ax/eax, imm16/32
                self.clobber_reg(0);
                self.clear_flags();
                return;
            }
            0x3c | 0x3d | 0xa8 | 0xa9 => {
                // cmp / test accumulator, imm (flags only)
                self.clear_flags();
                return;
            }
            0x0f => {
                if body.len() < 3 {
                    self.reset_all();
                    return;
                }
                let sub = body[1];
                let m = body[2];
                let (is_mem, _) = modrm_mem_info(m);
                match sub {
                    0x90..=0x9f => {
                        // SETcc r/m8 (preserves flags!)
                        if is_mem {
                            if !has_seg && let Some((_, disp)) = bp_modrm(&body[1..]) {
                                self.invalidate_bp_range(disp, 1);
                            } else {
                                self.invalidate_all_mem();
                            }
                        } else {
                            self.clobber_reg8(m & 7);
                        }
                        return;
                    }
                    0xaf | 0xb6 | 0xb7 | 0xbe | 0xbf => {
                        let dst = (m >> 3) & 7;
                        if dst == 5 {
                            self.reset_all();
                        } else {
                            self.clobber_reg(dst);
                            if sub == 0xaf {
                                self.clear_flags();
                            }
                        }
                        return;
                    }
                    _ => {
                        self.reset_all();
                        return;
                    }
                }
            }
            _ => {}
        }

        // ModRM instructions
        if body.len() < 2 {
            self.reset_all();
            return;
        }
        let m = body[1];
        let (is_mem, _) = modrm_mem_info(m);
        let reg = (m >> 3) & 7;
        let rm = m & 7;

        let mem_write_invalidates = |st: &mut AbsState, width: i32| {
            if !has_seg && let Some((_, disp)) = bp_modrm(body) {
                st.invalidate_bp_range(disp, width);
            } else {
                st.invalidate_all_mem();
            }
        };

        match op {
            // `mov r16/32, r/m` (`8B`), `lea r16, mem` (`8D`)
            0x8b | 0x8d => {
                if reg == 5 {
                    self.reset_all();
                } else {
                    self.clobber_reg(reg);
                }
            }
            // `mov r8, r/m8` (`8A`)
            0x8a => {
                self.clobber_reg8(reg);
            }
            // `mov r/m16/32, r` (`89`)
            0x89 => {
                if is_mem {
                    mem_write_invalidates(self, if o32 { 4 } else { 2 });
                } else if rm == 5 {
                    self.reset_all();
                } else {
                    self.clobber_reg(rm);
                }
            }
            // `mov r/m8, r8` (`88`)
            0x88 => {
                if is_mem {
                    mem_write_invalidates(self, 1);
                } else {
                    self.clobber_reg8(rm);
                }
            }
            // `mov r/m8, imm8` (`C6 /0`)
            0xc6 if reg == 0 => {
                if is_mem {
                    if !has_seg && let Some((_, disp)) = bp_modrm(body) {
                        let imm = *body.last().unwrap();
                        self.set_bp(disp, SlotVal::B8(Val8::Const(imm)));
                    } else {
                        self.invalidate_all_mem();
                    }
                } else if rm < 4 {
                    self.set_reg8_lo(rm, Val8::Const(*body.last().unwrap()));
                } else {
                    self.clobber_reg8(rm);
                }
            }
            // `mov r/m16/32, imm16/32` (`C7 /0`)
            0xc7 if reg == 0 => {
                if is_mem {
                    if !has_seg && let Some((_, disp)) = bp_modrm(body) {
                        if o32 && body.len() >= 6 {
                            let n = body.len();
                            let imm = u32::from_le_bytes([
                                body[n - 4],
                                body[n - 3],
                                body[n - 2],
                                body[n - 1],
                            ]);
                            self.set_bp(disp, SlotVal::B32(Val32::Const(imm)));
                        } else if !o32 && body.len() >= 4 {
                            let n = body.len();
                            let imm = u16::from_le_bytes([body[n - 2], body[n - 1]]);
                            self.set_bp(disp, SlotVal::B16(Val16::Const(imm)));
                        } else {
                            self.invalidate_bp_range(disp, if o32 { 4 } else { 2 });
                        }
                    } else {
                        self.invalidate_all_mem();
                    }
                } else if rm == 5 {
                    self.reset_all();
                } else {
                    self.clobber_reg(rm);
                }
            }
            // `cmp` / `test` (flags only, no reg/mem writes!)
            0x38..=0x3b | 0x84 | 0x85 => {
                self.clear_flags();
            }
            // ALU r/m8, r8 (`00,08,10,18,20,28,30`)
            0x00 | 0x08 | 0x10 | 0x18 | 0x20 | 0x28 | 0x30 => {
                self.clear_flags();
                if is_mem {
                    mem_write_invalidates(self, 1);
                } else {
                    self.clobber_reg8(rm);
                }
            }
            // ALU r8, r/m8 (`02,0a,12,1a,22,2a,32`)
            0x02 | 0x0a | 0x12 | 0x1a | 0x22 | 0x2a | 0x32 => {
                self.clear_flags();
                self.clobber_reg8(reg);
            }
            // ALU r/m16/32, r (`01,09,11,19,21,29,31`)
            0x01 | 0x09 | 0x11 | 0x19 | 0x21 | 0x29 | 0x31 => {
                self.clear_flags();
                if is_mem {
                    mem_write_invalidates(self, if o32 { 4 } else { 2 });
                } else if rm == 5 {
                    self.reset_all();
                } else if op == 0x31 && reg == rm {
                    if o32 {
                        self.set_reg32(rm, Val32::Const(0));
                        if rm == 0 {
                            self.flags_zero_eax = true;
                        }
                    } else {
                        self.set_reg16(rm, Val16::Const(0));
                        if rm == 0 {
                            self.flags_zero_ax = true;
                        }
                    }
                } else {
                    self.clobber_reg(rm);
                }
            }
            // ALU r16/32, r/m (`03,0b,13,1b,23,2b,33`)
            0x03 | 0x0b | 0x13 | 0x1b | 0x23 | 0x2b | 0x33 => {
                self.clear_flags();
                if reg == 5 {
                    self.reset_all();
                } else if !is_mem && op == 0x33 && reg == rm {
                    if o32 {
                        self.set_reg32(reg, Val32::Const(0));
                        if reg == 0 {
                            self.flags_zero_eax = true;
                        }
                    } else {
                        self.set_reg16(reg, Val16::Const(0));
                        if reg == 0 {
                            self.flags_zero_ax = true;
                        }
                    }
                } else {
                    self.clobber_reg(reg);
                }
            }
            // Group 1 byte (`80`/`82`) and shifts byte (`C0`/`D0`/`D2`)
            0x80 | 0x82 | 0xc0 | 0xd0 | 0xd2 => {
                self.clear_flags();
                let is_cmp = matches!(op, 0x80 | 0x82) && reg == 7;
                if !is_cmp {
                    if is_mem {
                        mem_write_invalidates(self, 1);
                    } else {
                        self.clobber_reg8(rm);
                    }
                }
            }
            // Group 1 word/dword (`81`/`83`) and shifts word/dword (`C1`/`D1`/`D3`)
            0x81 | 0x83 | 0xc1 | 0xd1 | 0xd3 => {
                self.clear_flags();
                let is_cmp = matches!(op, 0x81 | 0x83) && reg == 7;
                if !is_cmp {
                    if is_mem {
                        mem_write_invalidates(self, if o32 { 4 } else { 2 });
                    } else if rm == 5 {
                        self.reset_all();
                    } else {
                        self.clobber_reg(rm);
                    }
                }
            }
            // IMUL r, r/m, imm (`69`/`6B`)
            0x69 | 0x6b => {
                self.clear_flags();
                if reg == 5 {
                    self.reset_all();
                } else {
                    self.clobber_reg(reg);
                }
            }
            // Group 3 byte (`F6`)
            0xf6 => {
                self.clear_flags();
                match reg {
                    0 | 1 => {} // test r/m8, imm8
                    2 | 3 => {
                        if is_mem {
                            mem_write_invalidates(self, 1);
                        } else {
                            self.clobber_reg8(rm);
                        }
                    }
                    _ => self.clobber_reg(0), // mul/imul/div/idiv -> AX
                }
            }
            // Group 3 word/dword (`F7`)
            0xf7 => {
                self.clear_flags();
                match reg {
                    0 | 1 => {} // test r/m, imm
                    2 | 3 => {
                        if is_mem {
                            mem_write_invalidates(self, if o32 { 4 } else { 2 });
                        } else if rm == 5 {
                            self.reset_all();
                        } else {
                            self.clobber_reg(rm);
                        }
                    }
                    _ => {
                        // mul/imul/div/idiv -> AX/DX (or EAX/EDX)
                        self.clobber_reg(0);
                        self.clobber_reg(2);
                    }
                }
            }
            // Group 4 (`FE`: inc/dec r/m8)
            0xfe if reg <= 1 => {
                self.clear_flags();
                if is_mem {
                    mem_write_invalidates(self, 1);
                } else {
                    self.clobber_reg8(rm);
                }
            }
            // Group 5 (`FF`: inc/dec/push r/m16/32)
            0xff => match reg {
                0 | 1 => {
                    self.clear_flags();
                    if is_mem {
                        mem_write_invalidates(self, if o32 { 4 } else { 2 });
                    } else if rm == 5 {
                        self.reset_all();
                    } else {
                        self.clobber_reg(rm);
                    }
                }
                6 => {} // push r/m (reads mem/reg, pushes below local frame)
                _ => self.reset_all(),
            },
            // `xchg` (`86`/`87`) or `mov r/m16, sreg` (`8C`) or `mov sreg, r/m16` (`8E`)
            _ => self.reset_all(),
        }
    }
}

/// Backward liveness transfer metadata for one decoded instruction.
struct BwdInfo {
    /// Registers whose low 16 bits are read.
    read_lo16: u8,
    /// Registers whose high 16 bits (386 `0x66`) are read.
    read_hi16: u8,
    /// Registers whose low 16 bits are completely overwritten (killed).
    kill_lo16: u8,
    /// Registers whose high 16 bits (386 `0x66`) are completely overwritten (killed).
    kill_hi16: u8,
    reads_flags: bool,
    writes_all_arith_flags: bool,
    /// Pure register def (`r != 4 && r != 5`, 0 flags modified, 0 mem writes): `(reg, is_32bit)`.
    pure_def: Option<(u8, bool)>,
    /// `xor r, r` (`r != 4 && r != 5`, 0 mem writes): `(reg, is_32bit)`.
    xor_zero_def: Option<(u8, bool)>,
    /// True if instruction is a barrier (call/branch/string/asm/unknown) forcing all regs+flags live.
    barrier: bool,
}

impl BwdInfo {
    fn barrier() -> Self {
        Self {
            read_lo16: 0xff,
            read_hi16: 0xff,
            kill_lo16: 0,
            kill_hi16: 0,
            reads_flags: true,
            writes_all_arith_flags: false,
            pure_def: None,
            xor_zero_def: None,
            barrier: true,
        }
    }
}

fn analyze_bwd(s: &[u8]) -> BwdInfo {
    if s.is_empty() {
        return BwdInfo::barrier();
    }
    let mut cur = 0usize;
    let mut has_seg = false;
    let mut o32 = false;
    while cur < s.len() {
        match s[cur] {
            0x26 | 0x2e | 0x36 | 0x3e | 0x64 | 0x65 => {
                has_seg = true;
                cur += 1;
            }
            0x66 => {
                o32 = true;
                cur += 1;
            }
            _ => break,
        }
    }
    if cur >= s.len() {
        return BwdInfo::barrier();
    }
    let op = s[cur];
    let body = &s[cur..];

    let hi_for = |mask: u8| if o32 { mask } else { 0 };
    let no_pure = |rlo, rhi, klo, khi, rf, wf| BwdInfo {
        read_lo16: rlo,
        read_hi16: rhi,
        kill_lo16: klo,
        kill_hi16: khi,
        reads_flags: rf,
        writes_all_arith_flags: wf,
        pure_def: None,
        xor_zero_def: None,
        barrier: false,
    };

    match op {
        0x90 => return no_pure(0, 0, 0, 0, false, false),
        0x50..=0x57 => {
            let bit = 1u8 << (op & 7);
            return no_pure(bit | (1 << 4), hi_for(bit), 0, 0, false, false);
        }
        0x58..=0x5f => {
            let r = op & 7;
            if r == 4 || r == 5 {
                return BwdInfo::barrier();
            }
            let bit = 1u8 << r;
            return no_pure(1 << 4, 0, bit, hi_for(bit), false, false);
        }
        0x68 | 0x6a | 0x06 | 0x0e | 0x16 | 0x1e => {
            return no_pure(1 << 4, 0, 0, 0, false, false);
        }
        0x98 => {
            // CBW/CWDE are pure definitions: their input is in the
            // low half, and they leave flags and all other registers intact.
            return BwdInfo {
                pure_def: Some((0, o32)),
                ..no_pure(1 << 0, 0, 1 << 0, hi_for(1 << 0), false, false)
            };
        }
        0x99 => {
            // CWD/CDQ only define DX/EDX, with no flag side effects.
            return BwdInfo {
                pure_def: Some((2, o32)),
                ..no_pure(1 << 0, hi_for(1 << 0), 1 << 2, hi_for(1 << 2), false, false)
            };
        }
        0x40..=0x4f => {
            // inc/dec r16/32 (preserves CF!)
            let bit = 1u8 << (op & 7);
            return no_pure(bit, hi_for(bit), 0, 0, true, false);
        }
        0xb0..=0xb7 => {
            // mov r8, imm8 (partial reg write: does not kill full 16-bit parent)
            let p = 1u8 << (op & 3);
            return no_pure(p, 0, 0, 0, false, false);
        }
        0xb8..=0xbf => {
            let r = op & 7;
            if r == 4 || r == 5 {
                return BwdInfo::barrier();
            }
            let bit = 1u8 << r;
            return BwdInfo {
                read_lo16: 0,
                read_hi16: 0,
                kill_lo16: bit,
                kill_hi16: hi_for(bit),
                reads_flags: false,
                writes_all_arith_flags: false,
                pure_def: Some((r, o32)),
                xor_zero_def: None,
                barrier: false,
            };
        }
        0x04 | 0x0c | 0x24 | 0x2c | 0x34 | 0x3c | 0xa8 => {
            return no_pure(1 << 0, 0, 0, 0, false, true);
        }
        0x14 | 0x1c => {
            return no_pure(1 << 0, 0, 0, 0, true, true);
        }
        0x05 | 0x0d | 0x25 | 0x2d | 0x35 | 0x3d | 0xa9 => {
            return no_pure(1 << 0, hi_for(1 << 0), 0, 0, false, true);
        }
        0x15 | 0x1d => {
            return no_pure(1 << 0, hi_for(1 << 0), 0, 0, true, true);
        }
        0x0f => {
            if body.len() < 3 {
                return BwdInfo::barrier();
            }
            let sub = body[1];
            let m = body[2];
            let (is_mem, mmask) = modrm_mem_info(m);
            match sub {
                0x90..=0x9f => {
                    let rlo = if is_mem { mmask } else { 1u8 << (m & 3) };
                    return no_pure(rlo, 0, 0, 0, true, false);
                }
                0xb6 | 0xb7 | 0xbe | 0xbf => {
                    let dst = (m >> 3) & 7;
                    if dst == 4 || dst == 5 {
                        return BwdInfo::barrier();
                    }
                    let src_lo = if is_mem {
                        mmask
                    } else if matches!(sub, 0xb6 | 0xbe) {
                        1u8 << (m & 3)
                    } else {
                        1u8 << (m & 7)
                    };
                    let dbit = 1u8 << dst;
                    let safe_pure = !has_seg && (!is_mem || bp_modrm_exact(&body[1..]).is_some());
                    return BwdInfo {
                        read_lo16: src_lo,
                        read_hi16: 0,
                        kill_lo16: dbit,
                        kill_hi16: hi_for(dbit),
                        reads_flags: false,
                        writes_all_arith_flags: false,
                        pure_def: if safe_pure { Some((dst, o32)) } else { None },
                        xor_zero_def: None,
                        barrier: false,
                    };
                }
                0xaf => {
                    let dst = (m >> 3) & 7;
                    let src_lo = if is_mem { mmask } else { 1u8 << (m & 7) };
                    let src_hi = if is_mem { 0 } else { hi_for(1u8 << (m & 7)) };
                    let dbit = 1u8 << dst;
                    return no_pure(dbit | src_lo, hi_for(dbit) | src_hi, 0, 0, false, false);
                }
                _ => return BwdInfo::barrier(),
            }
        }
        _ => {}
    }

    if matches!(
        op,
        0x70..=0x7f
            | 0x9a
            | 0xa0..=0xa7
            | 0xaa..=0xaf
            | 0xc3
            | 0xc8
            | 0xc9
            | 0xcb
            | 0xcd
            | 0xe8
            | 0xe9
            | 0xea
            | 0xeb
            | 0xf2
            | 0xf3
    ) || body.len() < 2
    {
        return BwdInfo::barrier();
    }

    let m = body[1];
    let (is_mem, mmask) = modrm_mem_info(m);
    let reg = (m >> 3) & 7;
    let rm = m & 7;

    match op {
        // `mov r16/32, r/m` (`8B`) — never treat indirect `[bx/si/di]` loads as dead-eliminable (preserves volatile/MMIO!)
        0x8b => {
            if reg == 4 || reg == 5 {
                return BwdInfo::barrier();
            }
            let rlo = if is_mem { mmask } else { 1u8 << rm };
            let rhi = if is_mem { 0 } else { hi_for(1u8 << rm) };
            let kbit = 1u8 << reg;
            let safe_pure = !has_seg && (!is_mem || bp_modrm_exact(body).is_some());
            BwdInfo {
                read_lo16: rlo,
                read_hi16: rhi,
                kill_lo16: kbit,
                kill_hi16: hi_for(kbit),
                reads_flags: false,
                writes_all_arith_flags: false,
                pure_def: if safe_pure { Some((reg, o32)) } else { None },
                xor_zero_def: None,
                barrier: false,
            }
        }
        // `lea r16, mem` (`8D`)
        0x8d if is_mem => {
            if reg == 4 || reg == 5 {
                return BwdInfo::barrier();
            }
            let kbit = 1u8 << reg;
            BwdInfo {
                read_lo16: mmask,
                read_hi16: 0,
                kill_lo16: kbit,
                kill_hi16: hi_for(kbit),
                reads_flags: false,
                writes_all_arith_flags: false,
                pure_def: Some((reg, o32)),
                xor_zero_def: None,
                barrier: false,
            }
        }
        // `mov r/m16/32, r` (`89`)
        0x89 => {
            if is_mem {
                let sbit = 1u8 << reg;
                no_pure(mmask | sbit, hi_for(sbit), 0, 0, false, false)
            } else {
                if rm == 4 || rm == 5 {
                    return BwdInfo::barrier();
                }
                let sbit = 1u8 << reg;
                let kbit = 1u8 << rm;
                BwdInfo {
                    read_lo16: sbit,
                    read_hi16: hi_for(sbit),
                    kill_lo16: kbit,
                    kill_hi16: hi_for(kbit),
                    reads_flags: false,
                    writes_all_arith_flags: false,
                    pure_def: Some((rm, o32)),
                    xor_zero_def: None,
                    barrier: false,
                }
            }
        }
        // `mov r/m8, r8` (`88`)
        0x88 => {
            let sbit = 1u8 << (reg & 3);
            if is_mem {
                no_pure(mmask | sbit, 0, 0, 0, false, false)
            } else {
                no_pure(sbit | (1u8 << (rm & 3)), 0, 0, 0, false, false)
            }
        }
        // `mov r8, r/m8` (`8A`)
        0x8a => {
            let dbit = 1u8 << (reg & 3);
            let sbit = if is_mem { mmask } else { 1u8 << (rm & 3) };
            no_pure(dbit | sbit, 0, 0, 0, false, false)
        }
        // `mov r/m, imm` (`C6`/`C7`)
        0xc6 | 0xc7 if reg == 0 => {
            if is_mem {
                no_pure(mmask, 0, 0, 0, false, false)
            } else if op == 0xc6 {
                no_pure(1u8 << (rm & 3), 0, 0, 0, false, false)
            } else {
                if rm == 4 || rm == 5 {
                    return BwdInfo::barrier();
                }
                let kbit = 1u8 << rm;
                BwdInfo {
                    read_lo16: 0,
                    read_hi16: 0,
                    kill_lo16: kbit,
                    kill_hi16: hi_for(kbit),
                    reads_flags: false,
                    writes_all_arith_flags: false,
                    pure_def: Some((rm, o32)),
                    xor_zero_def: None,
                    barrier: false,
                }
            }
        }
        // `xor r, r` (31 / 33) or `sub r, r` (29 / 2B) — kills register completely and overwrites all arith flags!
        0x29 | 0x2b | 0x31 | 0x33 if !is_mem && reg == rm && reg != 4 && reg != 5 => {
            let kbit = 1u8 << reg;
            BwdInfo {
                read_lo16: 0,
                read_hi16: 0,
                kill_lo16: kbit,
                kill_hi16: hi_for(kbit),
                reads_flags: false,
                writes_all_arith_flags: true,
                pure_def: None,
                xor_zero_def: Some((reg, o32)),
                barrier: false,
            }
        }
        // Standard 16/32-bit binary ALU & cmp/test (no CF read)
        0x01 | 0x03 | 0x09 | 0x0b | 0x21 | 0x23 | 0x29 | 0x2b | 0x31 | 0x33 | 0x39 | 0x3b
        | 0x85 => {
            let rbit = 1u8 << reg;
            let (rlo, rhi) = if is_mem {
                (mmask | rbit, hi_for(rbit))
            } else {
                let mbit = 1u8 << rm;
                (rbit | mbit, hi_for(rbit | mbit))
            };
            no_pure(rlo, rhi, 0, 0, false, true)
        }
        // adc / sbb 16/32-bit (reads CF!)
        0x11 | 0x13 | 0x19 | 0x1b => {
            let rbit = 1u8 << reg;
            let (rlo, rhi) = if is_mem {
                (mmask | rbit, hi_for(rbit))
            } else {
                let mbit = 1u8 << rm;
                (rbit | mbit, hi_for(rbit | mbit))
            };
            no_pure(rlo, rhi, 0, 0, true, true)
        }
        // Byte ALU / cmp / test
        0x00 | 0x02 | 0x08 | 0x0a | 0x20 | 0x22 | 0x28 | 0x2a | 0x30 | 0x32 | 0x38 | 0x3a
        | 0x84 => {
            let rbit = 1u8 << (reg & 3);
            let rlo = if is_mem {
                mmask | rbit
            } else {
                rbit | (1u8 << (rm & 3))
            };
            no_pure(rlo, 0, 0, 0, false, true)
        }
        0x10 | 0x12 | 0x18 | 0x1a => {
            let rbit = 1u8 << (reg & 3);
            let rlo = if is_mem {
                mmask | rbit
            } else {
                rbit | (1u8 << (rm & 3))
            };
            no_pure(rlo, 0, 0, 0, true, true)
        }
        // Group 1 word/dword (`81`/`83`)
        0x81 | 0x83 => {
            let reads_cf = reg == 2 || reg == 3;
            let (rlo, rhi) = if is_mem {
                (mmask, 0)
            } else {
                let mbit = 1u8 << rm;
                (mbit, hi_for(mbit))
            };
            no_pure(rlo, rhi, 0, 0, reads_cf, true)
        }
        // Group 1 byte (`80`/`82`)
        0x80 | 0x82 => {
            let reads_cf = reg == 2 || reg == 3;
            let rlo = if is_mem { mmask } else { 1u8 << (rm & 3) };
            no_pure(rlo, 0, 0, 0, reads_cf, true)
        }
        // IMUL r, r/m, imm (`69`/`6B`) — SF/ZF/AF/PF undefined, so do not claim all flags killed
        0x69 | 0x6b => {
            if reg == 4 || reg == 5 {
                return BwdInfo::barrier();
            }
            let kbit = 1u8 << reg;
            let (rlo, rhi) = if is_mem {
                (mmask, 0)
            } else {
                let mbit = 1u8 << rm;
                (mbit, hi_for(mbit))
            };
            no_pure(rlo, rhi, kbit, hi_for(kbit), false, false)
        }
        // Shifts/rotates (`C0`/`C1`/`D0..D3`) — conservative on flags (count 0 preserves flags!)
        0xc0 | 0xc1 | 0xd0..=0xd3 => {
            let uses_cl = matches!(op, 0xd2 | 0xd3);
            let is_byte = matches!(op, 0xc0 | 0xd0 | 0xd2);
            let (mut rlo, rhi) = if is_mem {
                (mmask, 0)
            } else if is_byte {
                (1u8 << (rm & 3), 0)
            } else {
                let mbit = 1u8 << rm;
                (mbit, hi_for(mbit))
            };
            if uses_cl {
                rlo |= 1 << 1;
            }
            no_pure(rlo, rhi, 0, 0, true, false)
        }
        // Group 3 byte/word (`F6`/`F7`)
        0xf6 | 0xf7 => {
            let is_byte = op == 0xf6;
            let (rlo, rhi) = if is_mem {
                (mmask, 0)
            } else if is_byte {
                (1u8 << (rm & 3), 0)
            } else {
                let mbit = 1u8 << rm;
                (mbit, hi_for(mbit))
            };
            match reg {
                0 | 1 => no_pure(rlo, rhi, 0, 0, false, true), // test
                2 => no_pure(rlo, rhi, 0, 0, false, false),    // not (preserves flags!)
                3 => no_pure(rlo, rhi, 0, 0, false, true),     // neg
                4 | 5 => {
                    // Byte products only overwrite AX. Word and double-word
                    // products replace both halves. Preserve any explicit
                    // DX/EDX input (including the source of IMUL DX).
                    let written = if is_byte { 1 } else { 1 | (1 << 2) };
                    let high = if is_byte { 0 } else { hi_for(written) };
                    no_pure(rlo | 1, rhi | hi_for(1), written, high, false, false)
                }
                _ => {
                    // div / idiv: reads AX & DX (and r/m), leaves all flags undefined
                    let ad = (1 << 0) | (1 << 2);
                    no_pure(rlo | ad, rhi | hi_for(ad), 0, 0, false, false)
                }
            }
        }
        // Group 5 (`FF`): inc/dec/push r/m
        0xff => match reg {
            0 | 1 => {
                let (rlo, rhi) = if is_mem {
                    (mmask, 0)
                } else {
                    let mbit = 1u8 << rm;
                    (mbit, hi_for(mbit))
                };
                no_pure(rlo, rhi, 0, 0, true, false)
            }
            6 => {
                let (rlo, rhi) = if is_mem {
                    (mmask | (1 << 4), 0)
                } else {
                    let mbit = 1u8 << rm;
                    (mbit | (1 << 4), hi_for(mbit))
                };
                no_pure(rlo, rhi, 0, 0, false, false)
            }
            _ => BwdInfo::barrier(),
        },
        _ => BwdInfo::barrier(),
    }
}

/// Apply an `O(N log E)` prefix-sum offset adjustment to calls, relocs and register spans
/// for edits strictly inside `[start..pos]` (sorted ascending by `old_off`).
fn remap_offsets(
    seg: &mut Segment,
    start: usize,
    edits: &[(usize, usize, usize)],
    groups: &mut [RegisterSpan],
) {
    if edits.is_empty() {
        return;
    }
    // Build prefix sum of `(old_end, signed_cumulative_delta)`.
    let mut prefix: Vec<(usize, isize)> = Vec::with_capacity(edits.len());
    let mut acc: isize = 0;
    for &(e_off, old_l, new_l) in edits {
        acc += new_l as isize - old_l as isize;
        prefix.push((e_off + old_l, acc));
    }
    let map_off = |off: usize| -> usize {
        let idx = prefix.partition_point(|&(old_end, _)| old_end <= off);
        if idx == 0 {
            off
        } else {
            (off as isize + prefix[idx - 1].1) as usize
        }
    };
    for group in groups {
        group.start = map_off(group.start);
        group.end = map_off(group.end);
    }
    for (c_off, _) in &mut seg.calls {
        if *c_off >= start {
            *c_off = map_off(*c_off);
        }
    }
    for r in &mut seg.relocs {
        if r.offset >= start {
            r.offset = map_off(r.offset);
        }
    }
}

/// Decode instructions in `seg.bytes[start..]` and mark every instruction overlapping
/// any entry in `seg.calls` or `seg.relocs` as `protected`, in `O(N + K log K)`.
fn decode_block_insns(seg: &Segment, start: usize, groups: &[RegisterSpan]) -> (Vec<Insn>, usize) {
    let len = seg.bytes.len();
    let mut prot: Vec<(usize, usize)> = Vec::new();
    for &(off, _) in &seg.calls {
        if off + 4 > start {
            prot.push((off, off + 4));
        }
    }
    for r in &seg.relocs {
        let w = r.kind.width();
        if r.offset + w > start {
            prot.push((r.offset, r.offset + w));
        }
    }
    prot.sort_unstable();

    let mut insns = Vec::new();
    let mut pos = start;
    let mut p_idx = 0usize;
    let mut groups = groups.iter().peekable();
    while pos < len {
        let (ilen, clobbers) = if groups.peek().is_some_and(|g| g.start == pos) {
            let g = groups.next().unwrap();
            if g.end <= pos || g.end > len || g.clobbers == 0 || g.clobbers & !15 != 0 {
                return (Vec::new(), start);
            }
            (g.end - pos, g.clobbers)
        } else {
            // A relative branch outside an emitter-owned register span
            // cannot be moved without knowing its target. Reject raw
            // loops and prefixed jumps even if the decoder cannot read them.
            let mut raw = &seg.bytes[pos..];
            while matches!(
                raw.first(),
                Some(0x26 | 0x2e | 0x36 | 0x3e | 0x64..=0x67 | 0xf0 | 0xf2 | 0xf3)
            ) {
                raw = &raw[1..];
            }
            if matches!(raw, [0x70..=0x7f | 0xeb | 0xe8 | 0xe9 | 0xe0..=0xe3, ..]
                | [0x0f, 0x80..=0x8f, ..])
            {
                return (Vec::new(), start);
            }
            let Some(ilen) = decode_insn_len(&seg.bytes, pos) else {
                break;
            };
            (ilen, 0)
        };
        let end = pos + ilen;
        if groups.peek().is_some_and(|g| g.start < end) {
            return (Vec::new(), start);
        }
        while p_idx < prot.len() && prot[p_idx].1 <= pos {
            p_idx += 1;
        }
        let protected = p_idx < prot.len() && prot[p_idx].0 < end;
        if protected && clobbers != 0 {
            return (Vec::new(), start);
        }
        insns.push(Insn {
            off: pos,
            len: ilen,
            protected,
            clobbers,
        });
        pos = end;
    }
    if groups.peek().is_some() {
        return (Vec::new(), start);
    }
    (insns, pos)
}

/// A bit per byte of the disp8 part of the local frame. Bit 0 denotes
/// [BP-1], bit 127 denotes [BP-128]. Clip reads at both edges.
pub fn frame_bytes(disp: i16, width: u8) -> u128 {
    let end = -i32::from(disp);
    let lo = (end - i32::from(width)).clamp(0, 128);
    let len = end.clamp(0, 128) - lo;
    if len == 0 {
        0
    } else if len == 128 {
        u128::MAX
    } else {
        ((1u128 << len) - 1) << lo
    }
}

/// At a MIR exit the caller supplies a *subset* of the private bytes dead
/// on every successor. Only drop a pure store fully contained in this set.
/// Reads subtract bytes, uncertain aliases and unmodelled instructions
/// clear the whole set. Never infer that a previous store is dead merely
/// because a later instruction writes through an unrelated address.
fn dead_frame_store(s: &[u8], dead: &mut u128) -> bool {
    let body = s.strip_prefix(&[0x66]).unwrap_or(s);
    let word = if body.len() == s.len() { 2 } else { 4 };
    let op = body[0];
    // Instructions with no memory operand other than push/pop below the frame.
    if matches!(op, 0x04 | 0x05 | 0x0c | 0x0d | 0x14 | 0x15 | 0x1c | 0x1d | 0x24 | 0x25
        | 0x2c | 0x2d | 0x34 | 0x35 | 0x3c | 0x3d | 0x40..=0x5f | 0x68 | 0x6a
        | 0x90..=0x99 | 0xa8 | 0xa9 | 0xb0..=0xbf | 0xf5 | 0xf8..=0xfd)
    {
        return false;
    }
    let (mr, width) = match op {
        0x00 | 0x02 | 0x08 | 0x0a | 0x10 | 0x12 | 0x18 | 0x1a | 0x20 | 0x22 | 0x28 | 0x2a
        | 0x30 | 0x32 | 0x38 | 0x3a | 0x80 | 0x82 | 0x84 | 0x88 | 0x8a | 0xc0 | 0xc6 | 0xd0
        | 0xd2 | 0xf6 | 0xfe => (body, 1),
        0x01 | 0x03 | 0x09 | 0x0b | 0x11 | 0x13 | 0x19 | 0x1b | 0x21 | 0x23 | 0x29 | 0x2b
        | 0x31 | 0x33 | 0x39 | 0x3b | 0x69 | 0x6b | 0x81 | 0x83 | 0x85 | 0x89 | 0x8b | 0xc1
        | 0xc7 | 0xd1 | 0xd3 | 0xf7 => (body, word),
        0xff if (body[1] >> 3) & 7 == 6 => (body, word),
        0x0f if matches!(body[1], 0xb6 | 0xbe) => (&body[1..], 1),
        0x0f if matches!(body[1], 0xb7 | 0xbf) => (&body[1..], 2),
        0x0f if body[1] == 0xaf => (&body[1..], word),
        _ => {
            *dead = 0;
            return false;
        }
    };
    if mr[1] >> 6 == 3 {
        return false;
    }
    let Some((field, disp)) = bp_modrm(mr) else {
        *dead = 0;
        return false;
    };
    let mask = frame_bytes(disp, width);
    if (matches!(op, 0x88 | 0x89) || (matches!(op, 0xc6 | 0xc7) && field == 0))
        && mask.count_ones() == u32::from(width)
        && *dead & mask == mask
    {
        return true;
    }
    *dead &= !mask;
    false
}

/// Optimizes a branch-/label-free straight-line byte span `seg.bytes[start..]` in-place,
/// preserving all `seg.calls` and `seg.relocs` entries and exact x86 semantics/flags at block exit.
pub fn optimize_tail(seg: &mut Segment, start: usize) {
    optimize_exit(seg, start, 0);
}

/// As above, except the MIR caller may certify private frame bytes dead on all exits.
pub fn optimize_exit(seg: &mut Segment, start: usize, dead_bytes: u128) {
    optimize_with_limit(seg, start, dead_bytes, 4);
}

pub fn optimize_with_limit(seg: &mut Segment, start: usize, dead_bytes: u128, rounds: usize) {
    optimize_with_spans(seg, start, dead_bytes, rounds, &mut []);
}

pub fn optimize_with_spans(
    seg: &mut Segment,
    start: usize,
    dead_bytes: u128,
    rounds: usize,
    groups: &mut [RegisterSpan],
) {
    optimize_block(seg, start, dead_bytes, 0, rounds, groups);
}

/// Only a completed MIR edge may relax the all-live register boundary.
/// SI/DI are the sole allocated registers. All other registers and every
/// flag remain observable, including DX:AX for direct results and Jcc flags.
pub fn optimize_block(
    seg: &mut Segment,
    start: usize,
    dead_bytes: u128,
    dead_indices: u8,
    rounds: usize,
    groups: &mut [RegisterSpan],
) {
    if start >= seg.bytes.len() {
        return;
    }

    // Stop after the selected budget or the first unchanged pass.
    for _pass in 0..rounds {
        let mut any_changed = false;

        // --- Pass A: Forward Whole-Block `AbsState` Value Numbering + Stack Pair Elision ---
        {
            let (insns, pos) = decode_block_insns(seg, start, groups);
            if insns.is_empty() {
                return;
            }
            let len = seg.bytes.len();
            let mut out: Vec<u8> = Vec::with_capacity(len - start);
            let mut edits: Vec<(usize, usize, usize)> = Vec::new();
            let mut st = AbsState::new();
            let mut changed = false;
            let mut i = 0usize;

            while i < insns.len() {
                let cur = insns[i];
                let s0 = &seg.bytes[cur.off..cur.off + cur.len];

                if cur.clobbers != 0 {
                    for r in 0..4 {
                        if cur.clobbers & (1 << r) != 0 {
                            st.clobber_reg(r);
                        }
                    }
                    st.clear_flags();
                    out.extend_from_slice(s0);
                    i += 1;
                    continue;
                }
                if cur.protected {
                    st.reset_all();
                    out.extend_from_slice(s0);
                    i += 1;
                    continue;
                }

                // P21: use the pre-load value as the other ALU operand.
                if matches!(s0[0], 0x66 | 0x89 | 0x8b | 0xb8..=0xbf)
                    && let Some(n1) = insns.get(i + 1)
                    && !n1.protected
                    && n1.clobbers == 0
                {
                    let prev = out.len();
                    let s1 = &seg.bytes[n1.off..n1.off + n1.len];
                    if st.fold_commutative(s0, s1, &mut out) {
                        st.step_opaque(&out[prev..]);
                        edits.push((cur.off, cur.len + n1.len, out.len() - prev));
                        changed = true;
                        i += 2;
                        continue;
                    }
                }

                // 4-insn stack no-op (P11): `push dx; push ax; pop ax; pop dx` -> delete
                if i + 3 < insns.len()
                    && !insns[i + 1].protected
                    && insns[i + 1].clobbers == 0
                    && !insns[i + 2].protected
                    && insns[i + 2].clobbers == 0
                    && !insns[i + 3].protected
                    && insns[i + 3].clobbers == 0
                    && s0 == [0x52]
                    && seg.bytes[insns[i + 1].off..insns[i + 1].off + insns[i + 1].len] == [0x50]
                    && seg.bytes[insns[i + 2].off..insns[i + 2].off + insns[i + 2].len] == [0x58]
                    && seg.bytes[insns[i + 3].off..insns[i + 3].off + insns[i + 3].len] == [0x5a]
                {
                    edits.push((cur.off, 4, 0));
                    changed = true;
                    i += 4;
                    continue;
                }

                // 2-insn stack pair (P6): `push r1; pop r2` (r1,r2 != SP,BP)
                if i + 1 < insns.len()
                    && !insns[i + 1].protected
                    && insns[i + 1].clobbers == 0
                    && s0.len() == 1
                    && (s0[0] & 0xf8) == 0x50
                {
                    let n1 = insns[i + 1];
                    let s1 = &seg.bytes[n1.off..n1.off + n1.len];
                    if s1.len() == 1 && (s1[0] & 0xf8) == 0x58 {
                        let r1 = s0[0] & 7;
                        let r2 = s1[0] & 7;
                        if r1 != 4 && r2 != 4 && r1 != 5 && r2 != 5 {
                            if r1 == r2 {
                                edits.push((cur.off, 2, 0));
                                changed = true;
                                i += 2;
                                continue;
                            }
                            if let (Some(v1), Some(v2)) =
                                (st.reg16[r1 as usize], st.reg16[r2 as usize])
                                && v1 == v2
                            {
                                edits.push((cur.off, 2, 0));
                                changed = true;
                                i += 2;
                                continue;
                            }
                            let v1 = st.reg16[r1 as usize].unwrap_or_else(|| {
                                let v = Val16::Sym(st.fresh_sym());
                                st.set_reg16(r1, v);
                                v
                            });
                            st.set_reg16(r2, v1);
                            out.extend_from_slice(&[0x89, 0xc0 | (r1 << 3) | r2]);
                            changed = true;
                            i += 2;
                            continue;
                        }
                    }
                }

                // 2-insn zero-extension fold (P3 generalized across arbitrary distance `N`):
                // `xor ax, ax; mov al, [bp+d]` when `bp_slot(d, 1) == reg8_lo[0]` -> `xor ah, ah`!
                if i + 1 < insns.len()
                    && !insns[i + 1].protected
                    && insns[i + 1].clobbers == 0
                    && s0 == [0x31, 0xc0]
                {
                    let n1 = insns[i + 1];
                    let s1 = &seg.bytes[n1.off..n1.off + n1.len];
                    if let Some((0, d0)) = is_load_bp_r8(s1)
                        && let (Some(bv), Some(rv)) = (st.get_bp8(d0), st.reg8_lo[0])
                        && bv == rv
                    {
                        out.extend_from_slice(&[0x30, 0xe4]); // xor ah, ah (exact flags & AX!)
                        edits.push((cur.off, cur.len + n1.len, 2));
                        st.reg16[0] = match rv {
                            Val8::Const(c) => Some(Val16::Const(u16::from(c))),
                            Val8::Sym(_) => None,
                        };
                        st.reg32[0] = None;
                        st.clear_flags();
                        changed = true;
                        i += 2;
                        continue;
                    }
                }

                // Redundant `xor ax, ax` (P15 generalized across arbitrary non-flag-touching distance!)
                if s0 == [0x31, 0xc0] && st.flags_zero_ax {
                    edits.push((cur.off, cur.len, 0));
                    changed = true;
                    i += 1;
                    continue;
                }
                // Redundant `xor eax, eax` (`66 31 c0`)
                if s0 == [0x66, 0x31, 0xc0] && st.flags_zero_eax {
                    edits.push((cur.off, cur.len, 0));
                    changed = true;
                    i += 1;
                    continue;
                }

                // `mov r16_dst, r16_src` (`89 C0+` or `8B C0+`): subsumes P7, P14, P20 across any distance!
                if s0.len() == 2 && matches!(s0[0], 0x89 | 0x8b) && (s0[1] & 0xc0) == 0xc0 {
                    let (r_src, r_dst) = if s0[0] == 0x89 {
                        ((s0[1] >> 3) & 7, s0[1] & 7)
                    } else {
                        (s0[1] & 7, (s0[1] >> 3) & 7)
                    };
                    if r_src == r_dst {
                        edits.push((cur.off, cur.len, 0));
                        changed = true;
                        i += 1;
                        continue;
                    }
                    if r_src != 4 && r_src != 5 && r_dst != 4 && r_dst != 5 {
                        if let (Some(vs), Some(vd)) =
                            (st.reg16[r_src as usize], st.reg16[r_dst as usize])
                            && vs == vd
                        {
                            edits.push((cur.off, cur.len, 0));
                            changed = true;
                            i += 1;
                            continue;
                        }
                        let vs = st.reg16[r_src as usize].unwrap_or_else(|| {
                            let v = Val16::Sym(st.fresh_sym());
                            st.set_reg16(r_src, v);
                            v
                        });
                        st.set_reg16(r_dst, vs);
                        out.extend_from_slice(s0);
                        i += 1;
                        continue;
                    }
                }

                // `mov r32_dst, r32_src` (`66 89 C0+` or `66 8B C0+`)
                if s0.len() == 3
                    && s0[0] == 0x66
                    && matches!(s0[1], 0x89 | 0x8b)
                    && (s0[2] & 0xc0) == 0xc0
                {
                    let (r_src, r_dst) = if s0[1] == 0x89 {
                        ((s0[2] >> 3) & 7, s0[2] & 7)
                    } else {
                        (s0[2] & 7, (s0[2] >> 3) & 7)
                    };
                    if r_src == r_dst {
                        edits.push((cur.off, cur.len, 0));
                        changed = true;
                        i += 1;
                        continue;
                    }
                    if r_src != 4 && r_src != 5 && r_dst != 4 && r_dst != 5 {
                        if let (Some(vs), Some(vd)) =
                            (st.reg32[r_src as usize], st.reg32[r_dst as usize])
                            && vs == vd
                        {
                            edits.push((cur.off, cur.len, 0));
                            changed = true;
                            i += 1;
                            continue;
                        }
                        let vs = st.reg32[r_src as usize].unwrap_or_else(|| {
                            let v = Val32::Sym(st.fresh_sym());
                            st.set_reg32(r_src, v);
                            v
                        });
                        st.set_reg32(r_dst, vs);
                        out.extend_from_slice(s0);
                        i += 1;
                        continue;
                    }
                }

                // `mov r16, imm16` (`B8+r`, unprotected): redundant constant reload at any distance (subsumes P17!)
                if s0.len() == 3 && (s0[0] & 0xf8) == 0xb8 {
                    let r = s0[0] & 7;
                    let imm = u16::from_le_bytes([s0[1], s0[2]]);
                    if r != 4 && r != 5 {
                        if st.reg16[r as usize] == Some(Val16::Const(imm)) {
                            edits.push((cur.off, cur.len, 0));
                            changed = true;
                            i += 1;
                            continue;
                        }
                        st.set_reg16(r, Val16::Const(imm));
                        out.extend_from_slice(s0);
                        i += 1;
                        continue;
                    }
                }

                // `mov r32, imm32` (`66 B8+r`, unprotected): redundant 32-bit constant reload at any distance!
                if s0.len() == 6 && s0[0] == 0x66 && (s0[1] & 0xf8) == 0xb8 {
                    let r = s0[1] & 7;
                    let imm = u32::from_le_bytes([s0[2], s0[3], s0[4], s0[5]]);
                    if r != 4 && r != 5 {
                        if st.reg32[r as usize] == Some(Val32::Const(imm)) {
                            edits.push((cur.off, cur.len, 0));
                            changed = true;
                            i += 1;
                            continue;
                        }
                        st.set_reg32(r, Val32::Const(imm));
                        out.extend_from_slice(s0);
                        i += 1;
                        continue;
                    }
                }

                // `mov r16, [bp+d]` (`8B`): subsumes P1, P4, P5, P13, P18 across arbitrary distance `N`!
                if let Some((r, disp)) = is_load_bp_r16(s0)
                    && r != 4
                    && r != 5
                {
                    if let Some(bv) = st.get_bp16(disp) {
                        if st.reg16[r as usize] == Some(bv) {
                            edits.push((cur.off, cur.len, 0));
                            changed = true;
                            i += 1;
                            continue;
                        }
                        if let Some(other) = st.find_reg16_with(bv) {
                            out.extend_from_slice(&[0x89, 0xc0 | (other << 3) | r]);
                            edits.push((cur.off, cur.len, 2));
                            st.set_reg16(r, bv);
                            changed = true;
                            i += 1;
                            continue;
                        }
                        if let Val16::Const(c) = bv
                            && cur.len == 4
                        {
                            // disp16 load (4B) -> mov r16, imm16 (3B, 0 mem reads!)
                            out.push(0xb8 | r);
                            out.extend_from_slice(&c.to_le_bytes());
                            edits.push((cur.off, cur.len, 3));
                            st.set_reg16(r, bv);
                            changed = true;
                            i += 1;
                            continue;
                        }
                        st.set_reg16(r, bv);
                    } else {
                        let v = Val16::Sym(st.fresh_sym());
                        st.set_reg16(r, v);
                        st.set_bp(disp, SlotVal::B16(v));
                    }
                    out.extend_from_slice(s0);
                    i += 1;
                    continue;
                }

                // `mov [bp+d], r16` (`89`): subsumes P16 across arbitrary distance `N`!
                if let Some((r, disp)) = is_store_bp_r16(s0)
                    && r != 4
                    && r != 5
                {
                    let rv = st.reg16[r as usize].unwrap_or_else(|| {
                        let v = Val16::Sym(st.fresh_sym());
                        st.set_reg16(r, v);
                        v
                    });
                    if st.get_bp16(disp) == Some(rv) {
                        edits.push((cur.off, cur.len, 0));
                        changed = true;
                        i += 1;
                        continue;
                    }
                    st.set_bp(disp, SlotVal::B16(rv));
                    out.extend_from_slice(s0);
                    i += 1;
                    continue;
                }

                // `mov r32, [bp+d]` (`66 8B`): whole-block 32-bit reload elision & reg forwarding!
                if let Some((r, disp)) = is_load_bp_r32(s0)
                    && r != 4
                    && r != 5
                {
                    if let Some(bv) = st.get_bp32(disp) {
                        if st.reg32[r as usize] == Some(bv) {
                            edits.push((cur.off, cur.len, 0));
                            changed = true;
                            i += 1;
                            continue;
                        }
                        if let Some(other) = st.find_reg32_with(bv) {
                            out.extend_from_slice(&[0x66, 0x89, 0xc0 | (other << 3) | r]);
                            edits.push((cur.off, cur.len, 3));
                            st.set_reg32(r, bv);
                            changed = true;
                            i += 1;
                            continue;
                        }
                        st.set_reg32(r, bv);
                    } else {
                        let v = Val32::Sym(st.fresh_sym());
                        st.set_reg32(r, v);
                        st.set_bp(disp, SlotVal::B32(v));
                    }
                    out.extend_from_slice(s0);
                    i += 1;
                    continue;
                }

                // `mov [bp+d], r32` (`66 89`): whole-block 32-bit redundant store-back elision!
                if let Some((r, disp)) = is_store_bp_r32(s0)
                    && r != 4
                    && r != 5
                {
                    let rv = st.reg32[r as usize].unwrap_or_else(|| {
                        let v = Val32::Sym(st.fresh_sym());
                        st.set_reg32(r, v);
                        v
                    });
                    if st.get_bp32(disp) == Some(rv) {
                        edits.push((cur.off, cur.len, 0));
                        changed = true;
                        i += 1;
                        continue;
                    }
                    st.set_bp(disp, SlotVal::B32(rv));
                    out.extend_from_slice(s0);
                    i += 1;
                    continue;
                }

                // `mov r8_lo, [bp+d]` (`8A`, r < 4): subsumes P2 across arbitrary distance `N`!
                if let Some((r, disp)) = is_load_bp_r8(s0)
                    && r < 4
                {
                    if let Some(bv) = st.get_bp8(disp) {
                        if st.reg8_lo[r as usize] == Some(bv) {
                            edits.push((cur.off, cur.len, 0));
                            changed = true;
                            i += 1;
                            continue;
                        }
                        if let Some(other) = st.find_reg8_with(bv) {
                            out.extend_from_slice(&[0x88, 0xc0 | (other << 3) | r]);
                            edits.push((cur.off, cur.len, 2));
                            st.set_reg8_lo(r, bv);
                            changed = true;
                            i += 1;
                            continue;
                        }
                        st.set_reg8_lo(r, bv);
                    } else {
                        let v = Val8::Sym(st.fresh_sym());
                        st.set_reg8_lo(r, v);
                        st.set_bp(disp, SlotVal::B8(v));
                    }
                    out.extend_from_slice(s0);
                    i += 1;
                    continue;
                }

                // `mov [bp+d], r8_lo` (`88`, r < 4): subsumes P16 (r8) across arbitrary distance `N`!
                if let Some((r, disp)) = is_store_bp_r8(s0)
                    && r < 4
                {
                    let rv = st.reg8_lo[r as usize].unwrap_or_else(|| {
                        let v = Val8::Sym(st.fresh_sym());
                        st.set_reg8_lo(r, v);
                        v
                    });
                    if st.get_bp8(disp) == Some(rv) {
                        edits.push((cur.off, cur.len, 0));
                        changed = true;
                        i += 1;
                        continue;
                    }
                    st.set_bp(disp, SlotVal::B8(rv));
                    out.extend_from_slice(s0);
                    i += 1;
                    continue;
                }

                // `push word [bp+d]` (`FF /6`): subsumes P12 & P12b across arbitrary distance `N`!
                if let Some(disp) = is_push_bp_word(s0)
                    && let Some(bv) = st.get_bp16(disp)
                    && let Some(r) = st.find_reg16_with(bv)
                {
                    out.push(0x50 | r); // 1B push r16 vs 3-4B memory push!
                    edits.push((cur.off, cur.len, 1));
                    changed = true;
                    i += 1;
                    continue;
                }

                // Default: keep verbatim and update `AbsState`.
                let prev = out.len();
                if st.forward_bp_read(s0, &mut out) {
                    st.step_opaque(&out[prev..]);
                    edits.push((cur.off, cur.len, out.len() - prev));
                    changed = true;
                    i += 1;
                    continue;
                }
                st.step_opaque(s0);
                out.extend_from_slice(s0);
                i += 1;
            }

            if changed {
                if pos < len {
                    out.extend_from_slice(&seg.bytes[pos..]);
                }
                remap_offsets(seg, start, &edits, groups);
                seg.bytes.truncate(start);
                seg.bytes.extend_from_slice(&out);
                any_changed = true;
            }
        }

        // --- Pass B: Backward Dead-Register & Dead-Flag Liveness Pass (`O(N)`) ---
        {
            let (insns, pos) = decode_block_insns(seg, start, groups);
            if insns.is_empty() {
                return;
            }
            let n = insns.len();
            // Action per instruction: None = keep, Some(vec) = replace (empty = delete).
            let mut actions: Vec<Option<Vec<u8>>> = vec![None; n];
            // If decoding stopped early, an opaque suffix can still consume
            // all registers. A word write also leaves the high half untouched.
            let exit_live = if pos == seg.bytes.len() {
                !(dead_indices & 0xc0)
            } else {
                0xff
            };
            let mut live_lo16 = exit_live;
            let mut live_hi16 = exit_live;
            let mut live_flags = true; // All CPU flags live-out at block end
            let mut dead = if pos == seg.bytes.len() {
                dead_bytes
            } else {
                0
            };
            let mut changed = false;

            for idx in (0..n).rev() {
                let insn = insns[idx];
                let s = &seg.bytes[insn.off..insn.off + insn.len];

                if insn.clobbers != 0 {
                    // Preserve all possible inputs, including the high
                    // word of EAX for 386 bit scans. No template here
                    // reads or writes the frame.
                    live_lo16 |= insn.clobbers;
                    live_hi16 |= insn.clobbers;
                    live_flags = true;
                    continue;
                }
                if insn.protected {
                    dead = 0;
                    live_lo16 = 0xff;
                    live_hi16 = 0xff;
                    live_flags = true;
                    continue;
                }

                let info = analyze_bwd(s);
                if dead != 0 {
                    if info.barrier || info.kill_lo16 & (1 << 5) != 0 {
                        dead = 0;
                    } else if dead_frame_store(s, &mut dead) {
                        actions[idx] = Some(Vec::new());
                        changed = true;
                        continue;
                    }
                }

                // 1. Dead pure register def (modifies 0 flags, writes 0 memory): subsumes P8 & P19 for ALL GPRs!
                if let Some((r, is32)) = info.pure_def {
                    let bit = 1u8 << r;
                    let dead = if is32 {
                        ((live_lo16 | live_hi16) & bit) == 0
                    } else {
                        (live_lo16 & bit) == 0
                    };
                    if dead {
                        actions[idx] = Some(Vec::new());
                        changed = true;
                        continue;
                    }
                }

                // 2. Dead `xor r, r` / `sub r, r` when both register AND flags are dead!
                if let Some((r, is32)) = info.xor_zero_def
                    && !live_flags
                {
                    let bit = 1u8 << r;
                    let dead = if is32 {
                        ((live_lo16 | live_hi16) & bit) == 0
                    } else {
                        (live_lo16 & bit) == 0
                    };
                    if dead {
                        actions[idx] = Some(Vec::new());
                        changed = true;
                        continue;
                    }
                }

                // 3. Dead-flag compact encodings (strictly gated on `!live_flags` so exit flags stay bit-exact!):
                if !live_flags {
                    // `mov r16, 0` (3B) -> `xor r16, r16` (2B)
                    if s.len() == 3 && (s[0] & 0xf8) == 0xb8 && s[1] == 0 && s[2] == 0 {
                        let r = s[0] & 7;
                        if r != 4 && r != 5 {
                            actions[idx] = Some(vec![0x31, 0xc0 | (r << 3) | r]);
                            changed = true;
                            live_lo16 &= !(1u8 << r);
                            continue;
                        }
                    }
                    // `mov r32, 0` (6B) -> `xor r32, r32` (3B)
                    if s.len() == 6
                        && s[0] == 0x66
                        && (s[1] & 0xf8) == 0xb8
                        && s[2] == 0
                        && s[3] == 0
                        && s[4] == 0
                        && s[5] == 0
                    {
                        let r = s[1] & 7;
                        if r != 4 && r != 5 {
                            actions[idx] = Some(vec![0x66, 0x31, 0xc0 | (r << 3) | r]);
                            changed = true;
                            live_lo16 &= !(1u8 << r);
                            live_hi16 &= !(1u8 << r);
                            continue;
                        }
                    }
                    // `add r16, 1` (`83 C0+r 01`, 3B) -> `inc r16` (1B); `sub r16, 1` (`83 E8+r 01`, 3B) -> `dec r16` (1B)
                    if s.len() == 3 && s[0] == 0x83 && s[2] == 1 {
                        let ext = (s[1] >> 3) & 7;
                        let r = s[1] & 7;
                        if (s[1] & 0xc0) == 0xc0 && r != 4 && r != 5 {
                            if ext == 0 {
                                actions[idx] = Some(vec![0x40 | r]);
                                changed = true;
                                live_lo16 |= 1u8 << r;
                                continue;
                            } else if ext == 5 {
                                actions[idx] = Some(vec![0x48 | r]);
                                changed = true;
                                live_lo16 |= 1u8 << r;
                                continue;
                            }
                        }
                    }
                    // `add r32, 1` (`66 83 C0+r 01`, 4B) -> `inc r32` (2B); `sub r32, 1` -> `dec r32` (2B)
                    if s.len() == 4 && s[0] == 0x66 && s[1] == 0x83 && s[3] == 1 {
                        let ext = (s[2] >> 3) & 7;
                        let r = s[2] & 7;
                        if (s[2] & 0xc0) == 0xc0 && r != 4 && r != 5 {
                            if ext == 0 {
                                actions[idx] = Some(vec![0x66, 0x40 | r]);
                                changed = true;
                                live_lo16 |= 1u8 << r;
                                live_hi16 |= 1u8 << r;
                                continue;
                            } else if ext == 5 {
                                actions[idx] = Some(vec![0x66, 0x48 | r]);
                                changed = true;
                                live_lo16 |= 1u8 << r;
                                live_hi16 |= 1u8 << r;
                                continue;
                            }
                        }
                    }
                }

                // Update backward liveness state
                if info.barrier {
                    live_lo16 = 0xff;
                    live_hi16 = 0xff;
                    live_flags = true;
                } else {
                    live_lo16 = (live_lo16 & !info.kill_lo16) | info.read_lo16;
                    live_hi16 = (live_hi16 & !info.kill_hi16) | info.read_hi16;
                    live_flags = (live_flags && !info.writes_all_arith_flags) || info.reads_flags;
                }
            }

            if changed {
                let len = seg.bytes.len();
                let mut out: Vec<u8> = Vec::with_capacity(len - start);
                let mut edits: Vec<(usize, usize, usize)> = Vec::new();
                for (idx, insn) in insns.iter().enumerate() {
                    if let Some(repl) = &actions[idx] {
                        out.extend_from_slice(repl);
                        if repl.len() != insn.len {
                            edits.push((insn.off, insn.len, repl.len()));
                        }
                    } else {
                        out.extend_from_slice(&seg.bytes[insn.off..insn.off + insn.len]);
                    }
                }
                if pos < len {
                    out.extend_from_slice(&seg.bytes[pos..]);
                }
                remap_offsets(seg, start, &edits, groups);
                seg.bytes.truncate(start);
                seg.bytes.extend_from_slice(&out);
                any_changed = true;
            }
        }

        if !any_changed {
            return;
        }
    }
}
