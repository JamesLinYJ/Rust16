//! Standalone, zero-dependency 16-bit real-mode x86 assembler for `rust16`.
//!
//! Supports Intel syntax (Rust `core::arch::asm!` default) and AT&T syntax
//! (`options(att_syntax)`), multi-statement templates (`\n` / `;`), comments
//! (`//`, `/* ... */`, `#`), local numeric (`1:`, `1f`, `1b`) and named
//! (`.Lfoo:`) labels with automatic short/near branch relaxation, data
//! directives (`db`/`.byte`, `dw`/`.word`, `dd`/`.long`, `.ascii`/`.asciz`,
//! `.zero`/`.space`, `.align`/`.balign`/`.p2align`, `.globl`/`.global`,
//! `.equ`/`.set`), CPU feature gating (8086 / 186 / 286 / 386), and OMF
//! relocation generation (`Near16`, `Far32`, `Thunk16`, `CodeOff16`, `Seg16`).

use std::collections::{HashMap, HashSet};

// ============================================================================
// Public API
// ============================================================================

/// Relocation kind emitted by the 16-bit assembler.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[allow(dead_code)]
pub enum AsmRelocKind {
    /// 2-byte near offset within `DGROUP` (+ optional signed `addend`).
    Near16,
    /// 4-byte far pointer `(off16, seg16)` with MZ/COM segment relocation.
    Far32,
    /// 2-byte non-zero offset within the linker-generated `THUNK` segment.
    Thunk16,
    /// 2-byte raw offset of a `CODE` symbol within its own code segment.
    CodeOff16,
    /// 2-byte segment paragraph with MZ/COM segment relocation.
    Seg16,
}

/// A relocation site within [`AsmOutput::bytes`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AsmReloc {
    pub offset: usize,
    pub kind: AsmRelocKind,
    pub symbol: String,
    pub addend: i16,
}

/// Assembled 16-bit machine code, relocations, and `.globl` public symbols.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct AsmOutput {
    pub bytes: Vec<u8>,
    pub relocs: Vec<AsmReloc>,
    pub publics: Vec<(String, usize)>,
}

/// Assembly syntax dialect.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AsmSyntax {
    Intel,
    Att,
}

/// Assemble 16-bit real-mode x86 assembly using default external symbol
/// classification (`Far32` for direct `call`/`jmp far`, `Seg16` for `seg sym`,
/// `Near16` for 16-bit immediates and memory operands).
#[allow(dead_code)]
pub fn assemble_16(
    source: &str,
    syntax: AsmSyntax,
    allow_186: bool,
    allow_286: bool,
    allow_386: bool,
) -> Result<AsmOutput, String> {
    assemble_16_with_syms(source, syntax, allow_186, allow_286, allow_386, |_| None)
}

/// Assemble 16-bit real-mode x86 assembly with a callback classifying external
/// symbols (e.g. `sym` operands from Rust `asm!`).
pub fn assemble_16_with_syms<F>(
    source: &str,
    syntax: AsmSyntax,
    allow_186: bool,
    allow_286: bool,
    allow_386: bool,
    sym_kind: F,
) -> Result<AsmOutput, String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    let caps = CpuCaps {
        allow_186,
        allow_286,
        allow_386,
    };
    let parsed = parse_source(source, syntax)?;
    assemble_items(&parsed, caps, &sym_kind)
}

// ============================================================================
// Internal Model
// ============================================================================

#[derive(Debug, Clone, Copy)]
struct CpuCaps {
    allow_186: bool,
    allow_286: bool,
    allow_386: bool,
}

impl CpuCaps {
    fn has_186(self) -> bool {
        self.allow_186 || self.allow_286 || self.allow_386
    }

    fn has_286(self) -> bool {
        self.allow_286 || self.allow_386
    }

    fn has_386(self) -> bool {
        self.allow_386
    }

    fn require_186(self, what: &str) -> Result<(), String> {
        if self.has_186() {
            Ok(())
        } else {
            Err(format!("{what} requires 186+ CPU"))
        }
    }

    fn require_286(self, what: &str) -> Result<(), String> {
        if self.has_286() {
            Ok(())
        } else {
            Err(format!("{what} requires 286+ CPU"))
        }
    }

    fn require_386(self, what: &str) -> Result<(), String> {
        if self.has_386() {
            Ok(())
        } else {
            Err(format!("{what} requires 386+ CPU"))
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Size {
    Byte = 1,
    Word = 2,
    Dword = 4,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RegKind {
    Gp8,
    Gp16,
    Gp32,
    Seg,
    Ctrl,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Reg {
    kind: RegKind,
    code: u8,
}

impl Reg {
    fn gp_size(self) -> Option<Size> {
        match self.kind {
            RegKind::Gp8 => Some(Size::Byte),
            RegKind::Gp16 => Some(Size::Word),
            RegKind::Gp32 => Some(Size::Dword),
            RegKind::Seg | RegKind::Ctrl => None,
        }
    }
}

fn parse_register(name: &str) -> Option<Reg> {
    let lower = name.to_ascii_lowercase();
    let (kind, code) = match lower.as_str() {
        "al" => (RegKind::Gp8, 0),
        "cl" => (RegKind::Gp8, 1),
        "dl" => (RegKind::Gp8, 2),
        "bl" => (RegKind::Gp8, 3),
        "ah" => (RegKind::Gp8, 4),
        "ch" => (RegKind::Gp8, 5),
        "dh" => (RegKind::Gp8, 6),
        "bh" => (RegKind::Gp8, 7),
        "ax" => (RegKind::Gp16, 0),
        "cx" => (RegKind::Gp16, 1),
        "dx" => (RegKind::Gp16, 2),
        "bx" => (RegKind::Gp16, 3),
        "sp" => (RegKind::Gp16, 4),
        "bp" => (RegKind::Gp16, 5),
        "si" => (RegKind::Gp16, 6),
        "di" => (RegKind::Gp16, 7),
        "eax" => (RegKind::Gp32, 0),
        "ecx" => (RegKind::Gp32, 1),
        "edx" => (RegKind::Gp32, 2),
        "ebx" => (RegKind::Gp32, 3),
        "esp" => (RegKind::Gp32, 4),
        "ebp" => (RegKind::Gp32, 5),
        "esi" => (RegKind::Gp32, 6),
        "edi" => (RegKind::Gp32, 7),
        "es" => (RegKind::Seg, 0),
        "cs" => (RegKind::Seg, 1),
        "ss" => (RegKind::Seg, 2),
        "ds" => (RegKind::Seg, 3),
        "fs" => (RegKind::Seg, 4),
        "gs" => (RegKind::Seg, 5),
        "cr0" => (RegKind::Ctrl, 0),
        "cr2" => (RegKind::Ctrl, 2),
        "cr3" => (RegKind::Ctrl, 3),
        "cr4" => (RegKind::Ctrl, 4),
        _ => return None,
    };
    Some(Reg { kind, code })
}

fn seg_prefix_byte(seg_code: u8, caps: CpuCaps) -> Result<u8, String> {
    match seg_code {
        0 => Ok(0x26), // ES
        1 => Ok(0x2E), // CS
        2 => Ok(0x36), // SS
        3 => Ok(0x3E), // DS
        4 => {
            caps.require_386("FS segment")?;
            Ok(0x64)
        }
        5 => {
            caps.require_386("GS segment")?;
            Ok(0x65)
        }
        _ => Err("invalid segment register".into()),
    }
}

fn check_reg_caps(reg: Reg, caps: CpuCaps) -> Result<(), String> {
    match reg.kind {
        RegKind::Gp32 => caps.require_386("32-bit register"),
        RegKind::Seg if reg.code >= 4 => caps.require_386("FS/GS segment register"),
        RegKind::Ctrl => caps.require_386("control register"),
        _ => Ok(()),
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum LabelRef {
    Named(String),
    Numeric { num: u32, forward: bool },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SymHint {
    Default,
    Offset,
    Seg,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Expr {
    Const(i64),
    Sym {
        name: String,
        addend: i64,
        hint: SymHint,
    },
    LabelDiff {
        lhs: LabelRef,
        rhs: LabelRef,
        addend: i64,
    },
    NumericLabel(u32, bool),
}

impl Expr {
    fn as_const(&self) -> Option<i64> {
        match self {
            Expr::Const(v) => Some(*v),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum AddrMode {
    Addr16 {
        /// Encoded 16-bit ModRM r/m (0..=7) when a base/index is present, or None for `[disp16]`.
        rm: Option<u8>,
        disp: i64,
        sym: Option<(String, SymHint)>,
    },
    Addr32 {
        base: Option<u8>,
        index: Option<u8>,
        scale: u8,
        disp: i64,
        sym: Option<(String, SymHint)>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct MemOp {
    seg: Option<u8>,
    size: Option<Size>,
    is_far: bool,
    addr: AddrMode,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum JumpHint {
    Auto,
    Short,
    Near,
    Far,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum Operand {
    Reg(Reg),
    Mem(MemOp),
    Imm(Expr, Option<Size>),
    FarPtr {
        seg: i64,
        off: i64,
    },
    /// AT&T `*operand` explicit indirect marker.
    Indirect(Box<Operand>),
    /// Branch/call operand carrying an optional `short`/`near`/`far` qualifier.
    Target {
        expr: Expr,
        hint: JumpHint,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum RepPrefix {
    Rep,   // F3 (REP / REPE / REPZ)
    Repne, // F2 (REPNE / REPNZ)
}

#[derive(Debug, Clone, Default)]
struct Prefixes {
    lock: bool,
    rep: Option<RepPrefix>,
    seg: Option<u8>,
    op32: bool,
    addr32: bool,
}

#[derive(Debug, Clone)]
struct ParsedInst {
    line: usize,
    prefixes: Prefixes,
    mnemonic: String,
    size_hint: Option<Size>,
    operands: Vec<Operand>,
}

#[derive(Debug, Clone)]
enum DataItem {
    Bytes(Vec<u8>),
    Word(Expr),
    Dword(Expr),
    FarPtr { seg: i64, off: i64 },
}

#[derive(Debug, Clone)]
enum Item {
    NamedLabel { line: usize, name: String },
    NumericLabel { num: u32 },
    Public(String),
    Align { align: usize, fill: Option<u8> },
    Data { line: usize, items: Vec<DataItem> },
    Inst(ParsedInst),
}

// ============================================================================
// Lexer
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
enum TokKind {
    Ident(String),
    Int(i64),
    NumericLabelRef { num: u32, forward: bool },
    Str(Vec<u8>),
    Colon,
    Comma,
    LBracket,
    RBracket,
    LParen,
    RParen,
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    Amp,
    Pipe,
    Caret,
    Tilde,
    Shl,
    Shr,
    Dollar,
    Eq,
}

#[derive(Debug, Clone)]
struct Tok {
    kind: TokKind,
}

#[derive(Debug, Clone)]
struct RawStmt {
    line: usize,
    syntax: AsmSyntax,
    tokens: Vec<Tok>,
}

fn lex_statements(source: &str, initial_syntax: AsmSyntax) -> Result<Vec<RawStmt>, String> {
    let bytes = source.as_bytes();
    let len = bytes.len();
    let mut i = 0usize;
    let mut line = 1usize;
    let mut stmts = Vec::new();
    let mut cur: Vec<Tok> = Vec::new();
    let mut stmt_line = 1usize;
    let mut cur_syntax = initial_syntax;

    let flush = |cur: &mut Vec<Tok>,
                 stmts: &mut Vec<RawStmt>,
                 stmt_line: usize,
                 cur_syntax: &mut AsmSyntax| {
        if cur.is_empty() {
            return;
        }
        // Handle inline `.intel_syntax` / `.att_syntax` directives immediately so
        // subsequent statements tokenize with the active syntax rules.
        if let TokKind::Ident(ref kw) = cur[0].kind {
            if kw.eq_ignore_ascii_case(".intel_syntax") {
                *cur_syntax = AsmSyntax::Intel;
                cur.clear();
                return;
            }
            if kw.eq_ignore_ascii_case(".att_syntax") {
                *cur_syntax = AsmSyntax::Att;
                cur.clear();
                return;
            }
        }
        stmts.push(RawStmt {
            line: stmt_line,
            syntax: *cur_syntax,
            tokens: std::mem::take(cur),
        });
    };

    while i < len {
        let b = bytes[i];
        // Whitespace
        if b == b' ' || b == b'\t' || b == b'\r' {
            i += 1;
            continue;
        }
        if b == b'\n' {
            flush(&mut cur, &mut stmts, stmt_line, &mut cur_syntax);
            i += 1;
            line += 1;
            stmt_line = line;
            continue;
        }
        if b == b';' {
            flush(&mut cur, &mut stmts, stmt_line, &mut cur_syntax);
            i += 1;
            stmt_line = line;
            continue;
        }
        // Comments: //, #, /* ... */
        if b == b'#' || (b == b'/' && i + 1 < len && bytes[i + 1] == b'/') {
            while i < len && bytes[i] != b'\n' {
                i += 1;
            }
            continue;
        }
        if b == b'/' && i + 1 < len && bytes[i + 1] == b'*' {
            let start_line = line;
            i += 2;
            let mut closed = false;
            while i + 1 < len {
                if bytes[i] == b'\n' {
                    line += 1;
                }
                if bytes[i] == b'*' && bytes[i + 1] == b'/' {
                    i += 2;
                    closed = true;
                    break;
                }
                i += 1;
            }
            if !closed {
                return Err(format!("line {start_line}: unterminated block comment"));
            }
            continue;
        }

        if cur.is_empty() {
            stmt_line = line;
        }

        // String literal
        if b == b'"' {
            i += 1;
            let mut out = Vec::new();
            let mut closed = false;
            while i < len {
                let c = bytes[i];
                if c == b'"' {
                    i += 1;
                    closed = true;
                    break;
                }
                if c == b'\n' {
                    return Err(format!("line {line}: unterminated string literal"));
                }
                if c == b'\\' {
                    let (ch, next_i) = parse_escape(bytes, i + 1, line)?;
                    out.push(ch);
                    i = next_i;
                } else {
                    out.push(c);
                    i += 1;
                }
            }
            if !closed {
                return Err(format!("line {line}: unterminated string literal"));
            }
            cur.push(Tok {
                kind: TokKind::Str(out),
            });
            continue;
        }

        // Character literal (as integer value, or multi-byte string in db if needed)
        if b == b'\'' {
            i += 1;
            if i >= len {
                return Err(format!("line {line}: unterminated character literal"));
            }
            let mut chars = Vec::new();
            let mut closed = false;
            while i < len {
                let c = bytes[i];
                if c == b'\'' {
                    i += 1;
                    closed = true;
                    break;
                }
                if c == b'\n' {
                    return Err(format!("line {line}: unterminated character literal"));
                }
                if c == b'\\' {
                    let (ch, next_i) = parse_escape(bytes, i + 1, line)?;
                    chars.push(ch);
                    i = next_i;
                } else {
                    chars.push(c);
                    i += 1;
                }
            }
            if !closed || chars.is_empty() {
                return Err(format!("line {line}: invalid character literal"));
            }
            if chars.len() == 1 {
                cur.push(Tok {
                    kind: TokKind::Int(chars[0] as i64),
                });
            } else {
                cur.push(Tok {
                    kind: TokKind::Str(chars),
                });
            }
            continue;
        }

        // Two-char operators
        if b == b'<' && i + 1 < len && bytes[i + 1] == b'<' {
            cur.push(Tok { kind: TokKind::Shl });
            i += 2;
            continue;
        }
        if b == b'>' && i + 1 < len && bytes[i + 1] == b'>' {
            cur.push(Tok { kind: TokKind::Shr });
            i += 2;
            continue;
        }

        // Single-char punctuation
        let single = match b {
            b':' => Some(TokKind::Colon),
            b',' => Some(TokKind::Comma),
            b'[' => Some(TokKind::LBracket),
            b']' => Some(TokKind::RBracket),
            b'(' => Some(TokKind::LParen),
            b')' => Some(TokKind::RParen),
            b'+' => Some(TokKind::Plus),
            b'-' => Some(TokKind::Minus),
            b'*' => Some(TokKind::Star),
            b'/' => Some(TokKind::Slash),
            b'%' => Some(TokKind::Percent),
            b'&' => Some(TokKind::Amp),
            b'|' => Some(TokKind::Pipe),
            b'^' => Some(TokKind::Caret),
            b'~' => Some(TokKind::Tilde),
            b'$' => Some(TokKind::Dollar),
            b'=' => Some(TokKind::Eq),
            _ => None,
        };
        if let Some(kind) = single {
            cur.push(Tok { kind });
            i += 1;
            continue;
        }

        // Numbers & numeric local label refs (`1f`, `1b`, `0x21`, `0FFh`, `1010b`, `0b1010`, `0o77`)
        if b.is_ascii_digit() {
            let start = i;
            while i < len && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_') {
                i += 1;
            }
            let raw = &source[start..i];
            let tok_kind = parse_number_or_local_ref(raw, line)?;
            cur.push(Tok { kind: tok_kind });
            continue;
        }

        // Identifiers (labels, mnemonics, registers, symbols)
        if b.is_ascii_alphabetic() || b == b'_' || b == b'.' {
            let start = i;
            i += 1;
            while i < len
                && (bytes[i].is_ascii_alphanumeric()
                    || bytes[i] == b'_'
                    || bytes[i] == b'.'
                    || bytes[i] == b'$')
            {
                i += 1;
            }
            cur.push(Tok {
                kind: TokKind::Ident(source[start..i].to_string()),
            });
            continue;
        }

        return Err(format!("line {line}: unexpected character '{}'", b as char));
    }
    flush(&mut cur, &mut stmts, stmt_line, &mut cur_syntax);
    Ok(stmts)
}

fn parse_escape(bytes: &[u8], i: usize, line: usize) -> Result<(u8, usize), String> {
    if i >= bytes.len() {
        return Err(format!("line {line}: trailing backslash in literal"));
    }
    match bytes[i] {
        b'n' => Ok((b'\n', i + 1)),
        b'r' => Ok((b'\r', i + 1)),
        b't' => Ok((b'\t', i + 1)),
        b'0' => Ok((0, i + 1)),
        b'\\' => Ok((b'\\', i + 1)),
        b'"' => Ok((b'"', i + 1)),
        b'\'' => Ok((b'\'', i + 1)),
        b'x' | b'X' => {
            if i + 2 >= bytes.len() {
                return Err(format!("line {line}: incomplete \\x escape"));
            }
            let hex = std::str::from_utf8(&bytes[i + 1..i + 3])
                .map_err(|_| format!("line {line}: invalid \\x escape"))?;
            let val = u8::from_str_radix(hex, 16)
                .map_err(|_| format!("line {line}: invalid hex escape \\x{hex}"))?;
            Ok((val, i + 3))
        }
        other => Ok((other, i + 1)),
    }
}

fn checked_u64_to_i64(v: u64, raw: &str, line: usize) -> Result<i64, String> {
    i64::try_from(v).map_err(|_| format!("line {line}: numeric literal '{raw}' overflows i64"))
}

fn parse_number_or_local_ref(raw: &str, line: usize) -> Result<TokKind, String> {
    let cleaned: String = raw.chars().filter(|&c| c != '_').collect();
    let lower = cleaned.to_ascii_lowercase();

    // Prefixed bases: 0x, 0b, 0o
    if let Some(hex) = lower.strip_prefix("0x") {
        if hex.is_empty() {
            return Err(format!("line {line}: invalid hex literal '{raw}'"));
        }
        let v = u64::from_str_radix(hex, 16)
            .map_err(|_| format!("line {line}: invalid hex literal '{raw}'"))?;
        return Ok(TokKind::Int(checked_u64_to_i64(v, raw, line)?));
    }
    if let Some(bin) = lower.strip_prefix("0b") {
        if bin.is_empty() {
            // Bare `0b` is a backward reference to numeric label `0:`.
            return Ok(TokKind::NumericLabelRef {
                num: 0,
                forward: false,
            });
        }
        let v = u64::from_str_radix(bin, 2)
            .map_err(|_| format!("line {line}: invalid binary literal '{raw}'"))?;
        return Ok(TokKind::Int(checked_u64_to_i64(v, raw, line)?));
    }
    if let Some(oct) = lower.strip_prefix("0o") {
        if oct.is_empty() {
            return Err(format!("line {line}: invalid octal literal '{raw}'"));
        }
        let v = u64::from_str_radix(oct, 8)
            .map_err(|_| format!("line {line}: invalid octal literal '{raw}'"))?;
        return Ok(TokKind::Int(checked_u64_to_i64(v, raw, line)?));
    }

    // Trailing 'h' -> hex (e.g. 21h, 0FFh)
    if let Some(hex) = lower.strip_suffix('h')
        && !hex.is_empty()
        && hex.chars().all(|c| c.is_ascii_hexdigit())
    {
        let v = u64::from_str_radix(hex, 16)
            .map_err(|_| format!("line {line}: invalid hex literal '{raw}'"))?;
        return Ok(TokKind::Int(checked_u64_to_i64(v, raw, line)?));
    }

    // Trailing 'o' or 'q' -> octal
    if let Some(oct) = lower.strip_suffix('o').or_else(|| lower.strip_suffix('q'))
        && !oct.is_empty()
        && oct.chars().all(|c| ('0'..='7').contains(&c))
    {
        let v = u64::from_str_radix(oct, 8)
            .map_err(|_| format!("line {line}: invalid octal literal '{raw}'"))?;
        return Ok(TokKind::Int(checked_u64_to_i64(v, raw, line)?));
    }

    // Local numeric label forward reference: `<digits>f` (only if all digits before `f`)
    if let Some(digits) = lower.strip_suffix('f')
        && !digits.is_empty()
        && digits.chars().all(|c| c.is_ascii_digit())
    {
        let num = digits
            .parse::<u32>()
            .map_err(|_| format!("line {line}: local label number overflow '{raw}'"))?;
        return Ok(TokKind::NumericLabelRef { num, forward: true });
    }

    // Local numeric label backward reference `<digits>b` OR binary literal `<0/1>+b`:
    // Disambiguate cleanly:
    // - Single digit (`0b`..`9b`) or any digit >= '2' (`2b`, `12b`): always local label ref.
    // - Multi-digit all 0/1 with `b` suffix (len >= 4, e.g. `1010b`): binary literal;
    //   shorter (`0b`..`99b`) is NumericLabelRef, while `0b...` always parses binary at any width.
    if let Some(digits) = lower.strip_suffix('b')
        && !digits.is_empty()
        && digits.chars().all(|c| c.is_ascii_digit())
    {
        if digits.len() >= 4 && digits.chars().all(|c| c == '0' || c == '1') {
            let v = u64::from_str_radix(digits, 2)
                .map_err(|_| format!("line {line}: invalid binary literal '{raw}'"))?;
            return Ok(TokKind::Int(checked_u64_to_i64(v, raw, line)?));
        }
        let num = digits
            .parse::<u32>()
            .map_err(|_| format!("line {line}: local label number overflow '{raw}'"))?;
        return Ok(TokKind::NumericLabelRef {
            num,
            forward: false,
        });
    }

    // Plain decimal
    if lower.chars().all(|c| c.is_ascii_digit()) {
        let v = lower
            .parse::<u64>()
            .map_err(|_| format!("line {line}: invalid integer literal '{raw}'"))?;
        return Ok(TokKind::Int(checked_u64_to_i64(v, raw, line)?));
    }

    Err(format!("line {line}: invalid numeric literal '{raw}'"))
}

// ============================================================================
// Parser (Statements, Directives, Expressions, Operands)
// ============================================================================

struct Parser<'a> {
    toks: &'a [Tok],
    pos: usize,
    line: usize,
    syntax: AsmSyntax,
    equs: &'a HashMap<String, i64>,
}

impl<'a> Parser<'a> {
    fn new(
        toks: &'a [Tok],
        line: usize,
        syntax: AsmSyntax,
        equs: &'a HashMap<String, i64>,
    ) -> Self {
        Self {
            toks,
            pos: 0,
            line,
            syntax,
            equs,
        }
    }

    fn peek(&self) -> Option<&'a TokKind> {
        self.toks.get(self.pos).map(|t| &t.kind)
    }

    fn peek_at(&self, offset: usize) -> Option<&'a TokKind> {
        self.toks.get(self.pos + offset).map(|t| &t.kind)
    }

    fn next(&mut self) -> Option<&'a TokKind> {
        let t = self.toks.get(self.pos).map(|t| &t.kind);
        if t.is_some() {
            self.pos += 1;
        }
        t
    }

    fn at_end(&self) -> bool {
        self.pos >= self.toks.len()
    }

    fn eat(&mut self, expected: &TokKind) -> bool {
        if self.peek() == Some(expected) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn err(&self, msg: impl Into<String>) -> String {
        format!("line {}: {}", self.line, msg.into())
    }

    // ----- Constant / Symbolic Expression Parser -----

    fn parse_expr(&mut self) -> Result<Expr, String> {
        self.parse_bitor()
    }

    fn parse_bitor(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_bitxor()?;
        while self.eat(&TokKind::Pipe) {
            let rhs = self.parse_bitxor()?;
            lhs = Expr::Const(self.require_const(&lhs, "|")? | self.require_const(&rhs, "|")?);
        }
        Ok(lhs)
    }

    fn parse_bitxor(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_bitand()?;
        while self.eat(&TokKind::Caret) {
            let rhs = self.parse_bitand()?;
            lhs = Expr::Const(self.require_const(&lhs, "^")? ^ self.require_const(&rhs, "^")?);
        }
        Ok(lhs)
    }

    fn parse_bitand(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_shift()?;
        while self.eat(&TokKind::Amp) {
            let rhs = self.parse_shift()?;
            lhs = Expr::Const(self.require_const(&lhs, "&")? & self.require_const(&rhs, "&")?);
        }
        Ok(lhs)
    }

    fn parse_shift(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_add()?;
        loop {
            if self.eat(&TokKind::Shl) {
                let rhs = self.parse_add()?;
                let l = self.require_const(&lhs, "<<")?;
                let r = self.require_const(&rhs, "<<")?;
                lhs = Expr::Const(l.wrapping_shl(r as u32));
            } else if self.eat(&TokKind::Shr) {
                let rhs = self.parse_add()?;
                let l = self.require_const(&lhs, ">>")?;
                let r = self.require_const(&rhs, ">>")?;
                lhs = Expr::Const(((l as u64).wrapping_shr(r as u32)) as i64);
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_add(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_mul()?;
        loop {
            if self.eat(&TokKind::Plus) {
                let rhs = self.parse_mul()?;
                lhs = combine_add(lhs, rhs, self.line)?;
            } else if self.eat(&TokKind::Minus) {
                let rhs = self.parse_mul()?;
                lhs = combine_sub(lhs, rhs, self.line)?;
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_mul(&mut self) -> Result<Expr, String> {
        let mut lhs = self.parse_unary()?;
        loop {
            if self.eat(&TokKind::Star) {
                let rhs = self.parse_unary()?;
                lhs = Expr::Const(
                    self.require_const(&lhs, "*")?
                        .wrapping_mul(self.require_const(&rhs, "*")?),
                );
            } else if self.eat(&TokKind::Slash) {
                let rhs = self.parse_unary()?;
                let r = self.require_const(&rhs, "/")?;
                if r == 0 {
                    return Err(self.err("division by zero in expression"));
                }
                lhs = Expr::Const(self.require_const(&lhs, "/")?.wrapping_div(r));
            } else if self.eat(&TokKind::Percent) {
                let rhs = self.parse_unary()?;
                let r = self.require_const(&rhs, "%")?;
                if r == 0 {
                    return Err(self.err("modulo by zero in expression"));
                }
                lhs = Expr::Const(self.require_const(&lhs, "%")?.wrapping_rem(r));
            } else {
                break;
            }
        }
        Ok(lhs)
    }

    fn parse_unary(&mut self) -> Result<Expr, String> {
        if self.eat(&TokKind::Plus) {
            return self.parse_unary();
        }
        if self.eat(&TokKind::Minus) {
            let v = self.parse_unary()?;
            let c = self.require_const(&v, "unary -")?;
            return Ok(Expr::Const(c.wrapping_neg()));
        }
        if self.eat(&TokKind::Tilde) {
            let v = self.parse_unary()?;
            let c = self.require_const(&v, "~")?;
            return Ok(Expr::Const(!c));
        }
        self.parse_primary()
    }

    fn parse_primary(&mut self) -> Result<Expr, String> {
        match self.peek() {
            Some(TokKind::Int(v)) => {
                let v = *v;
                self.pos += 1;
                Ok(Expr::Const(v))
            }
            Some(TokKind::NumericLabelRef { num, forward }) => {
                let (num, forward) = (*num, *forward);
                self.pos += 1;
                Ok(Expr::NumericLabel(num, forward))
            }
            Some(TokKind::LParen) => {
                self.pos += 1;
                let e = self.parse_expr()?;
                if !self.eat(&TokKind::RParen) {
                    return Err(self.err("expected ')' in expression"));
                }
                Ok(e)
            }
            Some(TokKind::Ident(s)) => {
                let s = s.clone();
                self.pos += 1;
                if self.syntax == AsmSyntax::Intel {
                    if s.eq_ignore_ascii_case("offset") {
                        let inner = self.parse_unary()?;
                        return match inner {
                            Expr::Sym { name, addend, .. } => Ok(Expr::Sym {
                                name,
                                addend,
                                hint: SymHint::Offset,
                            }),
                            Expr::Const(v) => Ok(Expr::Const(v)),
                            _ => Err(self.err("expected symbol after 'offset'")),
                        };
                    }
                    if s.eq_ignore_ascii_case("seg") {
                        let inner = self.parse_unary()?;
                        return match inner {
                            Expr::Sym {
                                name, addend: 0, ..
                            } => Ok(Expr::Sym {
                                name,
                                addend: 0,
                                hint: SymHint::Seg,
                            }),
                            _ => Err(self.err("expected symbol after 'seg'")),
                        };
                    }
                }
                if let Some(&val) = self.equs.get(&s) {
                    return Ok(Expr::Const(val));
                }
                Ok(Expr::Sym {
                    name: s,
                    addend: 0,
                    hint: SymHint::Default,
                })
            }
            _ => Err(self.err("expected expression")),
        }
    }

    fn require_const(&self, e: &Expr, op: &str) -> Result<i64, String> {
        e.as_const()
            .ok_or_else(|| self.err(format!("operator '{op}' requires constant operands")))
    }

    // ----- Operand Parsers -----

    fn parse_operand(&mut self, is_branch: bool, is_io: bool) -> Result<Operand, String> {
        match self.syntax {
            AsmSyntax::Intel => self.parse_intel_operand(is_branch),
            AsmSyntax::Att => self.parse_att_operand(is_branch, is_io),
        }
    }

    fn parse_intel_operand(&mut self, is_branch: bool) -> Result<Operand, String> {
        let mut size_opt: Option<Size> = None;
        let mut jump_hint = JumpHint::Auto;
        let mut seg_override: Option<u8> = None;

        // Parse optional leading qualifiers: `byte/word/dword [ptr]`, `short/near/far [ptr]`, `es:`
        loop {
            // Segment override `es:` before `[...]` or `word ptr` or `disp[...]`
            if let (Some(TokKind::Ident(s)), Some(TokKind::Colon)) = (self.peek(), self.peek_at(1))
                && let Some(Reg {
                    kind: RegKind::Seg,
                    code,
                }) = parse_register(s)
            {
                if seg_override.is_some() {
                    return Err(self.err("duplicate segment override"));
                }
                seg_override = Some(code);
                self.pos += 2;
                continue;
            }
            if let Some(TokKind::Ident(s)) = self.peek() {
                if s.eq_ignore_ascii_case("byte") {
                    if size_opt.is_some() {
                        return Err(self.err("duplicate size specifier"));
                    }
                    size_opt = Some(Size::Byte);
                    self.pos += 1;
                    self.eat_ident_ci("ptr");
                    continue;
                }
                if s.eq_ignore_ascii_case("word") {
                    if size_opt.is_some() {
                        return Err(self.err("duplicate size specifier"));
                    }
                    size_opt = Some(Size::Word);
                    self.pos += 1;
                    self.eat_ident_ci("ptr");
                    continue;
                }
                if s.eq_ignore_ascii_case("dword") {
                    if size_opt.is_some() {
                        return Err(self.err("duplicate size specifier"));
                    }
                    size_opt = Some(Size::Dword);
                    self.pos += 1;
                    self.eat_ident_ci("ptr");
                    continue;
                }
                if s.eq_ignore_ascii_case("short") {
                    jump_hint = JumpHint::Short;
                    self.pos += 1;
                    continue;
                }
                if s.eq_ignore_ascii_case("near") {
                    jump_hint = JumpHint::Near;
                    self.pos += 1;
                    self.eat_ident_ci("ptr");
                    continue;
                }
                if s.eq_ignore_ascii_case("far") {
                    jump_hint = JumpHint::Far;
                    self.pos += 1;
                    self.eat_ident_ci("ptr");
                    continue;
                }
            }
            break;
        }

        // Bracketed memory operand `[ ... ]`
        if self.peek() == Some(&TokKind::LBracket) {
            return self.parse_intel_bracket_mem(
                seg_override,
                size_opt,
                jump_hint == JumpHint::Far,
                None,
            );
        }

        // Plain register (only when no seg_override and no `[` following)
        if seg_override.is_none()
            && size_opt.is_none()
            && let Some(TokKind::Ident(s)) = self.peek()
            && matches!(self.peek_at(1), None | Some(TokKind::Comma))
            && let Some(reg) = parse_register(s)
        {
            if matches!(jump_hint, JumpHint::Far | JumpHint::Short) {
                return Err(
                    self.err("cannot use 'far' or 'short' qualifier with a register operand")
                );
            }
            self.pos += 1;
            return Ok(Operand::Reg(reg));
        }

        // Parse an expression; it might be:
        // - `disp[bx+si]` (GAS Intel outer displacement)
        // - `seg:off` (direct far pointer `0xF000:0xFFF0`)
        // - `es:0x1234` (direct segment-overridden address)
        // - branch target (if `is_branch` or `jump_hint != Auto`)
        // - immediate expression
        let expr = self.parse_expr()?;

        // GAS Intel form `disp[bx+si]` / `sym[bx]`
        if self.peek() == Some(&TokKind::LBracket) {
            return self.parse_intel_bracket_mem(
                seg_override,
                size_opt,
                jump_hint == JumpHint::Far,
                Some(expr),
            );
        }

        // Direct far pointer `seg:off` (e.g. `0xF000:0xFFF0`)
        if self.eat(&TokKind::Colon) {
            let off_expr = self.parse_expr()?;
            let seg = self.require_const(&expr, "far pointer segment")?;
            let off = self.require_const(&off_expr, "far pointer offset")?;
            return Ok(Operand::FarPtr { seg, off });
        }

        // Segment override without brackets (e.g. `es:0x6C` or `es:my_var` in GAS Intel)
        if let Some(seg) = seg_override {
            let addr = expr_to_direct_addr16(expr, self.line)?;
            return Ok(Operand::Mem(MemOp {
                seg: Some(seg),
                size: size_opt,
                is_far: jump_hint == JumpHint::Far,
                addr,
            }));
        }

        if is_branch || jump_hint != JumpHint::Auto {
            return Ok(Operand::Target {
                expr,
                hint: jump_hint,
            });
        }

        Ok(Operand::Imm(expr, size_opt))
    }

    fn parse_intel_bracket_mem(
        &mut self,
        mut seg_override: Option<u8>,
        size_opt: Option<Size>,
        is_far: bool,
        outer_expr: Option<Expr>,
    ) -> Result<Operand, String> {
        if !self.eat(&TokKind::LBracket) {
            return Err(self.err("expected '['"));
        }

        // Support NASM-style `[es:bx+4]` inside brackets
        if let (Some(TokKind::Ident(s)), Some(TokKind::Colon)) = (self.peek(), self.peek_at(1))
            && let Some(Reg {
                kind: RegKind::Seg,
                code,
            }) = parse_register(s)
        {
            if seg_override.is_some() {
                return Err(self.err("duplicate segment override"));
            }
            seg_override = Some(code);
            self.pos += 2;
        }

        let mut regs16: Vec<u8> = Vec::new();
        let mut regs32: Vec<(u8, u8)> = Vec::new(); // (reg_code, scale)
        let mut disp: i64 = 0;
        let mut sym: Option<(String, SymHint)> = None;

        if let Some(outer) = outer_expr {
            apply_mem_expr(outer, 1, &mut disp, &mut sym, self.line)?;
        }

        let mut sign: i64 = 1;
        let mut first = true;
        while self.peek() != Some(&TokKind::RBracket) && !self.at_end() {
            if !first {
                if self.eat(&TokKind::Plus) {
                    sign = 1;
                } else if self.eat(&TokKind::Minus) {
                    sign = -1;
                } else {
                    return Err(self.err("expected '+' or '-' inside memory operand"));
                }
            } else {
                first = false;
                if self.eat(&TokKind::Plus) {
                    sign = 1;
                } else if self.eat(&TokKind::Minus) {
                    sign = -1;
                }
            }
            // Allow unary `+`/`-` chained (e.g. `[bp + -4]` from Rust `const` substitution)
            while matches!(self.peek(), Some(TokKind::Plus | TokKind::Minus)) {
                if self.eat(&TokKind::Minus) {
                    sign = -sign;
                } else {
                    self.pos += 1;
                }
            }

            // Check if this term is a register (possibly scaled: `eax*4` or `4*eax`)
            if let Some(TokKind::Ident(s)) = self.peek()
                && let Some(reg) = parse_register(s)
            {
                self.pos += 1;
                if sign < 0 {
                    return Err(self.err("cannot subtract a register in memory operand"));
                }
                let mut scale = 1u8;
                if self.eat(&TokKind::Star) {
                    let sc_expr = self.parse_unary()?;
                    let sc = self.require_const(&sc_expr, "scale")?;
                    scale = validate_scale(sc, self.line)?;
                }
                match reg.kind {
                    RegKind::Gp16 => {
                        if scale != 1 {
                            return Err(
                                self.err("16-bit addressing does not support register scaling")
                            );
                        }
                        regs16.push(reg.code);
                    }
                    RegKind::Gp32 => {
                        regs32.push((reg.code, scale));
                    }
                    _ => {
                        return Err(self.err(format!("invalid register '{s}' in memory operand")));
                    }
                }
                continue;
            }

            // Check `scale * reg32` (e.g. `4*ecx`)
            if let (Some(TokKind::Int(sc)), Some(TokKind::Star), Some(TokKind::Ident(s))) =
                (self.peek(), self.peek_at(1), self.peek_at(2))
                && let Some(reg) = parse_register(s)
                && reg.kind == RegKind::Gp32
            {
                if sign < 0 {
                    return Err(self.err("cannot subtract a register in memory operand"));
                }
                let scale = validate_scale(*sc, self.line)?;
                self.pos += 3;
                regs32.push((reg.code, scale));
                continue;
            }

            // Otherwise parse a term (mul-level so `+`/`-` stays in our loop!)
            let term = self.parse_mul()?;
            apply_mem_expr(term, sign, &mut disp, &mut sym, self.line)?;
        }

        if !self.eat(&TokKind::RBracket) {
            return Err(self.err("expected ']' to close memory operand"));
        }

        let addr = build_addr_mode(&regs16, &regs32, disp, sym, self.line)?;
        Ok(Operand::Mem(MemOp {
            seg: seg_override,
            size: size_opt,
            is_far,
            addr,
        }))
    }

    fn parse_att_operand(&mut self, is_branch: bool, is_io: bool) -> Result<Operand, String> {
        // Explicit indirect `*...` (used by `call *%ax`, `jmp *(%bx)`, `call *sym`)
        if self.eat(&TokKind::Star) {
            let inner = self.parse_att_operand(false, false)?;
            return Ok(Operand::Indirect(Box::new(inner)));
        }

        // Immediate `$expr`
        if self.eat(&TokKind::Dollar) {
            let expr = self.parse_expr()?;
            return Ok(Operand::Imm(expr, None));
        }

        // Register `%reg` OR segment-overridden memory `%seg:...`
        if self.peek() == Some(&TokKind::Percent) {
            if let Some(TokKind::Ident(name)) = self.peek_at(1) {
                let reg = parse_register(name)
                    .ok_or_else(|| self.err(format!("unknown register '%{name}'")))?;
                if reg.kind == RegKind::Seg && self.peek_at(2) == Some(&TokKind::Colon) {
                    self.pos += 3;
                    return self.parse_att_mem(Some(reg.code));
                }
                self.pos += 2;
                return Ok(Operand::Reg(reg));
            }
            return Err(self.err("expected register name after '%'"));
        }

        // Memory starting with `(%base...)` / `(,%index...)` (not parenthesized expr `(4+8)(%bx)`).
        // Also accept GAS AT&T `(%dx)` as port register ONLY for `in`/`out`.
        if self.peek() == Some(&TokKind::LParen)
            && matches!(
                self.peek_at(1),
                Some(TokKind::Percent | TokKind::Comma | TokKind::RParen)
            )
        {
            if is_io
                && self.peek_at(1) == Some(&TokKind::Percent)
                && matches!(self.peek_at(2), Some(TokKind::Ident(s)) if s.eq_ignore_ascii_case("dx"))
                && self.peek_at(3) == Some(&TokKind::RParen)
            {
                self.pos += 4;
                return Ok(Operand::Reg(Reg {
                    kind: RegKind::Gp16,
                    code: 2,
                }));
            }
            return self.parse_att_mem(None);
        }

        // Bare expression:
        // - If `is_branch` and not followed by `(` -> direct branch/call target!
        // - Else -> memory operand `disp[(%base, %index, scale)]` or `[sym]` / `[disp16]`!
        if is_branch {
            let expr = self.parse_expr()?;
            if self.peek() == Some(&TokKind::LParen) {
                return self.parse_att_mem_with_disp(None, Some(expr));
            }
            return Ok(Operand::Target {
                expr,
                hint: JumpHint::Auto,
            });
        }

        self.parse_att_mem(None)
    }

    fn parse_att_mem(&mut self, seg: Option<u8>) -> Result<Operand, String> {
        let is_bare_paren_mem = self.peek() == Some(&TokKind::LParen)
            && matches!(
                self.peek_at(1),
                Some(TokKind::Percent | TokKind::Comma | TokKind::RParen)
            );
        let disp_expr = if is_bare_paren_mem {
            None
        } else {
            Some(self.parse_expr()?)
        };
        self.parse_att_mem_with_disp(seg, disp_expr)
    }

    fn parse_att_mem_with_disp(
        &mut self,
        seg: Option<u8>,
        disp_expr: Option<Expr>,
    ) -> Result<Operand, String> {
        let mut disp: i64 = 0;
        let mut sym: Option<(String, SymHint)> = None;
        if let Some(e) = disp_expr {
            apply_mem_expr(e, 1, &mut disp, &mut sym, self.line)?;
        }

        let mut regs16: Vec<u8> = Vec::new();
        let mut regs32: Vec<(u8, u8)> = Vec::new();

        if self.eat(&TokKind::LParen) {
            if self.peek() == Some(&TokKind::RParen) {
                return Err(self.err("empty '()' in AT&T memory operand"));
            }
            // Optional base register
            let base_reg = if self.peek() == Some(&TokKind::Percent) {
                Some(self.parse_att_reg()?)
            } else {
                None
            };
            let mut index_reg = None;
            let mut scale = 1u8;
            if self.eat(&TokKind::Comma) {
                if self.peek() == Some(&TokKind::Percent) {
                    index_reg = Some(self.parse_att_reg()?);
                }
                if self.eat(&TokKind::Comma) {
                    if index_reg.is_none() {
                        return Err(
                            self.err("AT&T memory operand scale requires an index register")
                        );
                    }
                    let sc_expr = self.parse_expr()?;
                    let sc = self.require_const(&sc_expr, "scale")?;
                    scale = validate_scale(sc, self.line)?;
                }
            }
            if !self.eat(&TokKind::RParen) {
                return Err(self.err("expected ')' in AT&T memory operand"));
            }
            if base_reg.is_none() && index_reg.is_none() {
                return Err(
                    self.err("AT&T memory operand '()' must contain a base or index register")
                );
            }

            if let Some(r) = base_reg {
                match r.kind {
                    RegKind::Gp16 => regs16.push(r.code),
                    RegKind::Gp32 => regs32.push((r.code, 1)),
                    _ => return Err(self.err("invalid base register in memory operand")),
                }
            }
            if let Some(r) = index_reg {
                match r.kind {
                    RegKind::Gp16 => {
                        if scale != 1 {
                            return Err(self.err("16-bit addressing does not support scaling"));
                        }
                        regs16.push(r.code);
                    }
                    RegKind::Gp32 => regs32.push((r.code, scale)),
                    _ => return Err(self.err("invalid index register in memory operand")),
                }
            }
        }

        let addr = build_addr_mode(&regs16, &regs32, disp, sym, self.line)?;
        Ok(Operand::Mem(MemOp {
            seg,
            size: None,
            is_far: false,
            addr,
        }))
    }

    fn parse_att_reg(&mut self) -> Result<Reg, String> {
        if !self.eat(&TokKind::Percent) {
            return Err(self.err("expected '%' before register"));
        }
        if let Some(TokKind::Ident(s)) = self.next() {
            parse_register(s).ok_or_else(|| self.err(format!("unknown register '%{s}'")))
        } else {
            Err(self.err("expected register name after '%'"))
        }
    }

    fn eat_ident_ci(&mut self, expected: &str) -> bool {
        if let Some(TokKind::Ident(s)) = self.peek()
            && s.eq_ignore_ascii_case(expected)
        {
            self.pos += 1;
            return true;
        }
        false
    }
}

fn validate_scale(sc: i64, line: usize) -> Result<u8, String> {
    match sc {
        1 | 2 | 4 | 8 => Ok(sc as u8),
        _ => Err(format!(
            "line {line}: invalid index scale {sc} (must be 1, 2, 4, or 8)"
        )),
    }
}

fn combine_add(lhs: Expr, rhs: Expr, line: usize) -> Result<Expr, String> {
    match (lhs, rhs) {
        (Expr::Const(a), Expr::Const(b)) => Ok(Expr::Const(a.wrapping_add(b))),
        (Expr::Sym { name, addend, hint }, Expr::Const(b))
        | (Expr::Const(b), Expr::Sym { name, addend, hint }) => Ok(Expr::Sym {
            name,
            addend: addend.wrapping_add(b),
            hint,
        }),
        (Expr::LabelDiff { lhs, rhs, addend }, Expr::Const(b))
        | (Expr::Const(b), Expr::LabelDiff { lhs, rhs, addend }) => Ok(Expr::LabelDiff {
            lhs,
            rhs,
            addend: addend.wrapping_add(b),
        }),
        _ => Err(format!(
            "line {line}: cannot add two symbols/labels in expression"
        )),
    }
}

fn combine_sub(lhs: Expr, rhs: Expr, line: usize) -> Result<Expr, String> {
    match (lhs, rhs) {
        (Expr::Const(a), Expr::Const(b)) => Ok(Expr::Const(a.wrapping_sub(b))),
        (Expr::Sym { name, addend, hint }, Expr::Const(b)) => Ok(Expr::Sym {
            name,
            addend: addend.wrapping_sub(b),
            hint,
        }),
        (Expr::LabelDiff { lhs, rhs, addend }, Expr::Const(b)) => Ok(Expr::LabelDiff {
            lhs,
            rhs,
            addend: addend.wrapping_sub(b),
        }),
        // Label difference: `label_a - label_b`
        (
            Expr::Sym {
                name: a,
                addend: aa,
                hint: SymHint::Default,
            },
            Expr::Sym {
                name: b,
                addend: ba,
                hint: SymHint::Default,
            },
        ) => Ok(Expr::LabelDiff {
            lhs: LabelRef::Named(a),
            rhs: LabelRef::Named(b),
            addend: aa.wrapping_sub(ba),
        }),
        (Expr::NumericLabel(na, fa), Expr::NumericLabel(nb, fb)) => Ok(Expr::LabelDiff {
            lhs: LabelRef::Numeric {
                num: na,
                forward: fa,
            },
            rhs: LabelRef::Numeric {
                num: nb,
                forward: fb,
            },
            addend: 0,
        }),
        (
            Expr::Sym {
                name: a,
                addend: aa,
                hint: SymHint::Default,
            },
            Expr::NumericLabel(nb, fb),
        ) => Ok(Expr::LabelDiff {
            lhs: LabelRef::Named(a),
            rhs: LabelRef::Numeric {
                num: nb,
                forward: fb,
            },
            addend: aa,
        }),
        (
            Expr::NumericLabel(na, fa),
            Expr::Sym {
                name: b,
                addend: ba,
                hint: SymHint::Default,
            },
        ) => Ok(Expr::LabelDiff {
            lhs: LabelRef::Numeric {
                num: na,
                forward: fa,
            },
            rhs: LabelRef::Named(b),
            addend: ba.wrapping_neg(),
        }),
        _ => Err(format!("line {line}: unsupported symbolic subtraction")),
    }
}

fn apply_mem_expr(
    expr: Expr,
    sign: i64,
    disp: &mut i64,
    sym: &mut Option<(String, SymHint)>,
    line: usize,
) -> Result<(), String> {
    match expr {
        Expr::Const(v) => {
            *disp = disp.wrapping_add(sign.wrapping_mul(v));
            Ok(())
        }
        Expr::Sym { name, addend, hint } => {
            if sign < 0 {
                return Err(format!(
                    "line {line}: cannot negate symbol '{name}' in memory operand"
                ));
            }
            if sym.is_some() {
                return Err(format!(
                    "line {line}: multiple symbols in one memory operand"
                ));
            }
            *sym = Some((name, hint));
            *disp = disp.wrapping_add(addend);
            Ok(())
        }
        _ => Err(format!(
            "line {line}: unsupported expression in memory operand"
        )),
    }
}

fn expr_to_direct_addr16(expr: Expr, line: usize) -> Result<AddrMode, String> {
    let mut disp = 0;
    let mut sym = None;
    apply_mem_expr(expr, 1, &mut disp, &mut sym, line)?;
    Ok(AddrMode::Addr16 {
        rm: None,
        disp,
        sym,
    })
}

fn build_addr_mode(
    regs16: &[u8],
    regs32: &[(u8, u8)],
    disp: i64,
    sym: Option<(String, SymHint)>,
    line: usize,
) -> Result<AddrMode, String> {
    if !regs16.is_empty() && !regs32.is_empty() {
        return Err(format!(
            "line {line}: cannot mix 16-bit and 32-bit registers in memory operand"
        ));
    }

    if !regs32.is_empty() {
        let (base, index, scale) = match regs32 {
            [(r, 1)] => (Some(*r), None, 1),
            [(r, sc)] => (None, Some(*r), *sc),
            // Canonicalize `[reg + esp]` -> `base = esp, index = reg, scale = 1`
            [(r1, 1), (4, 1)] if *r1 != 4 => (Some(4), Some(*r1), 1),
            [(r1, 1), (r2, sc)] => (Some(*r1), Some(*r2), *sc),
            [(r1, sc), (r2, 1)] => (Some(*r2), Some(*r1), *sc),
            _ => {
                return Err(format!(
                    "line {line}: invalid 32-bit memory addressing registers"
                ));
            }
        };
        if index == Some(4) {
            return Err(format!(
                "line {line}: ESP cannot be used as an index register"
            ));
        }
        return Ok(AddrMode::Addr32 {
            base,
            index,
            scale,
            disp,
            sym,
        });
    }

    // 16-bit ModRM addressing combinations:
    // BX=3, BP=5, SI=6, DI=7
    let rm = match regs16 {
        [] => None,
        [6] => Some(4),             // [si]
        [7] => Some(5),             // [di]
        [5] => Some(6),             // [bp]
        [3] => Some(7),             // [bx]
        [3, 6] | [6, 3] => Some(0), // [bx+si]
        [3, 7] | [7, 3] => Some(1), // [bx+di]
        [5, 6] | [6, 5] => Some(2), // [bp+si]
        [5, 7] | [7, 5] => Some(3), // [bp+di]
        _ => {
            return Err(format!(
                "line {line}: invalid 16-bit addressing mode (valid: bx, bp, si, di, bx+si, bx+di, bp+si, bp+di)"
            ));
        }
    };
    Ok(AddrMode::Addr16 { rm, disp, sym })
}

// ============================================================================
// Top-Level Statement Parsing
// ============================================================================

fn parse_source(source: &str, initial_syntax: AsmSyntax) -> Result<Vec<Item>, String> {
    let raw_stmts = lex_statements(source, initial_syntax)?;
    let mut items = Vec::new();
    let mut equs: HashMap<String, i64> = HashMap::new();

    for stmt in raw_stmts {
        let mut p = Parser::new(&stmt.tokens, stmt.line, stmt.syntax, &equs);

        // 1. Leading labels (`foo:`, `1:`) — can be multiple on one statement
        loop {
            match (p.peek(), p.peek_at(1)) {
                (Some(TokKind::Int(n)), Some(TokKind::Colon)) => {
                    let num = u32::try_from(*n)
                        .map_err(|_| p.err("numeric label must be non-negative"))?;
                    p.pos += 2;
                    items.push(Item::NumericLabel { num });
                }
                (Some(TokKind::Ident(s)), Some(TokKind::Colon)) => {
                    // Don't consume a segment register prefix like `es: lodsb` as a label!
                    if matches!(
                        parse_register(s),
                        Some(Reg {
                            kind: RegKind::Seg,
                            ..
                        })
                    ) {
                        break;
                    }
                    let name = s.clone();
                    p.pos += 2;
                    items.push(Item::NamedLabel {
                        line: stmt.line,
                        name,
                    });
                }
                _ => break,
            }
        }

        if p.at_end() {
            continue;
        }

        // 2. Symbol equation `NAME = expr`
        if let (Some(TokKind::Ident(name)), Some(TokKind::Eq)) = (p.peek(), p.peek_at(1)) {
            let name = name.clone();
            p.pos += 2;
            let expr = p.parse_expr()?;
            let val = p.require_const(&expr, "=")?;
            if !p.at_end() {
                return Err(p.err("unexpected trailing tokens after '=' directive"));
            }
            equs.insert(name, val);
            continue;
        }

        // 3. Directives
        if let Some(TokKind::Ident(kw)) = p.peek() {
            let lower = kw.to_ascii_lowercase();
            match lower.as_str() {
                ".code16" | ".text" | ".local" => {
                    // Accepted no-op GAS directives
                    continue;
                }
                ".globl" | ".global" | "global" => {
                    p.pos += 1;
                    loop {
                        if let Some(TokKind::Ident(sym)) = p.next() {
                            items.push(Item::Public(sym.clone()));
                        } else {
                            return Err(p.err("expected symbol name after .globl/global"));
                        }
                        if !p.eat(&TokKind::Comma) {
                            break;
                        }
                    }
                    if !p.at_end() {
                        return Err(p.err("unexpected trailing tokens after .globl"));
                    }
                    continue;
                }
                ".equ" | ".set" => {
                    p.pos += 1;
                    let name = match p.next() {
                        Some(TokKind::Ident(s)) => s.clone(),
                        _ => return Err(p.err("expected identifier after .equ/.set")),
                    };
                    if !p.eat(&TokKind::Comma) {
                        return Err(p.err("expected ',' in .equ/.set"));
                    }
                    let expr = p.parse_expr()?;
                    let val = p.require_const(&expr, ".equ")?;
                    if !p.at_end() {
                        return Err(p.err("unexpected trailing tokens in .equ/.set"));
                    }
                    equs.insert(name, val);
                    continue;
                }
                "db" | ".byte" => {
                    p.pos += 1;
                    let data = parse_db_items(&mut p)?;
                    items.push(Item::Data {
                        line: stmt.line,
                        items: data,
                    });
                    continue;
                }
                "dw" | ".word" | ".short" | ".2byte" => {
                    p.pos += 1;
                    let data = parse_dw_items(&mut p)?;
                    items.push(Item::Data {
                        line: stmt.line,
                        items: data,
                    });
                    continue;
                }
                "dd" | ".long" | ".4byte" => {
                    p.pos += 1;
                    let data = parse_dd_items(&mut p)?;
                    items.push(Item::Data {
                        line: stmt.line,
                        items: data,
                    });
                    continue;
                }
                ".ascii" | ".asciz" | ".string" => {
                    let nul = lower != ".ascii";
                    p.pos += 1;
                    let mut bytes = Vec::new();
                    loop {
                        match p.next() {
                            Some(TokKind::Str(s)) => {
                                bytes.extend_from_slice(s);
                                if nul {
                                    bytes.push(0);
                                }
                            }
                            _ => {
                                return Err(p.err(format!("expected string literal after {lower}")));
                            }
                        }
                        if !p.eat(&TokKind::Comma) {
                            break;
                        }
                    }
                    if !p.at_end() {
                        return Err(p.err(format!("unexpected trailing tokens after {lower}")));
                    }
                    items.push(Item::Data {
                        line: stmt.line,
                        items: vec![DataItem::Bytes(bytes)],
                    });
                    continue;
                }
                ".zero" | ".space" | ".skip" => {
                    p.pos += 1;
                    let count_expr = p.parse_expr()?;
                    let count = p.require_const(&count_expr, &lower)?;
                    if !(0..=65536).contains(&count) {
                        return Err(p.err(format!("invalid {lower} size {count}")));
                    }
                    let fill = if p.eat(&TokKind::Comma) {
                        let f_expr = p.parse_expr()?;
                        let f = p.require_const(&f_expr, &lower)?;
                        check_byte_range(f, stmt.line)?
                    } else {
                        0u8
                    };
                    if !p.at_end() {
                        return Err(p.err(format!("unexpected trailing tokens after {lower}")));
                    }
                    items.push(Item::Data {
                        line: stmt.line,
                        items: vec![DataItem::Bytes(vec![fill; count as usize])],
                    });
                    continue;
                }
                ".align" | ".balign" | ".p2align" => {
                    p.pos += 1;
                    let a_expr = p.parse_expr()?;
                    let raw_a = p.require_const(&a_expr, &lower)?;
                    let align = if lower == ".p2align" {
                        if !(0..=15).contains(&raw_a) {
                            return Err(p.err(format!("invalid .p2align power {raw_a}")));
                        }
                        1usize << (raw_a as u32)
                    } else {
                        if raw_a <= 0 || raw_a > 4096 {
                            return Err(p.err(format!("invalid alignment {raw_a}")));
                        }
                        raw_a as usize
                    };
                    let fill = if p.eat(&TokKind::Comma) {
                        let f_expr = p.parse_expr()?;
                        let f = p.require_const(&f_expr, &lower)?;
                        Some(check_byte_range(f, stmt.line)?)
                    } else {
                        None
                    };
                    if !p.at_end() {
                        return Err(p.err(format!("unexpected trailing tokens after {lower}")));
                    }
                    items.push(Item::Align { align, fill });
                    continue;
                }
                _ => {}
            }
        }

        // 4. Instruction (optional prefixes + mnemonic + operands)
        let inst = parse_instruction(&mut p)?;
        items.push(Item::Inst(inst));
    }

    Ok(items)
}

fn parse_db_items(p: &mut Parser<'_>) -> Result<Vec<DataItem>, String> {
    let mut bytes = Vec::new();
    loop {
        match p.peek() {
            Some(TokKind::Str(s)) => {
                bytes.extend_from_slice(s);
                p.pos += 1;
            }
            _ => {
                let expr = p.parse_expr()?;
                let v = p.require_const(&expr, "db/.byte")?;
                bytes.push(check_byte_range(v, p.line)?);
            }
        }
        if !p.eat(&TokKind::Comma) {
            break;
        }
    }
    if !p.at_end() {
        return Err(p.err("unexpected trailing tokens in db/.byte"));
    }
    Ok(vec![DataItem::Bytes(bytes)])
}

fn parse_dw_items(p: &mut Parser<'_>) -> Result<Vec<DataItem>, String> {
    let mut out = Vec::new();
    loop {
        let expr = p.parse_expr()?;
        out.push(DataItem::Word(expr));
        if !p.eat(&TokKind::Comma) {
            break;
        }
    }
    if !p.at_end() {
        return Err(p.err("unexpected trailing tokens in dw/.word"));
    }
    Ok(out)
}

fn parse_dd_items(p: &mut Parser<'_>) -> Result<Vec<DataItem>, String> {
    let mut out = Vec::new();
    loop {
        let expr = p.parse_expr()?;
        if p.eat(&TokKind::Colon) {
            let off_expr = p.parse_expr()?;
            let seg = p.require_const(&expr, "dd seg:off")?;
            let off = p.require_const(&off_expr, "dd seg:off")?;
            out.push(DataItem::FarPtr { seg, off });
        } else {
            out.push(DataItem::Dword(expr));
        }
        if !p.eat(&TokKind::Comma) {
            break;
        }
    }
    if !p.at_end() {
        return Err(p.err("unexpected trailing tokens in dd/.long"));
    }
    Ok(out)
}

fn parse_instruction(p: &mut Parser<'_>) -> Result<ParsedInst, String> {
    let mut prefixes = Prefixes::default();

    // Parse leading prefixes: `lock`, `rep`/`repe`/`repz`/`repne`/`repnz`, `es:`/`cs:`/`ss:`/`ds:`/`fs:`/`gs:`
    while let Some(TokKind::Ident(s)) = p.peek() {
        let lower = s.to_ascii_lowercase();
        match lower.as_str() {
            "lock" => {
                if prefixes.lock {
                    return Err(p.err("duplicate 'lock' prefix"));
                }
                if prefixes.rep.is_some() {
                    return Err(p.err("cannot combine 'lock' and 'rep' prefixes"));
                }
                prefixes.lock = true;
                p.pos += 1;
                if p.at_end() {
                    return Ok(ParsedInst {
                        line: p.line,
                        prefixes,
                        mnemonic: "__prefix_only".into(),
                        size_hint: None,
                        operands: Vec::new(),
                    });
                }
            }
            "rep" | "repe" | "repz" => {
                if prefixes.rep.is_some() {
                    return Err(p.err("duplicate 'rep' prefix"));
                }
                if prefixes.lock {
                    return Err(p.err("cannot combine 'lock' and 'rep' prefixes"));
                }
                prefixes.rep = Some(RepPrefix::Rep);
                p.pos += 1;
                if p.at_end() {
                    return Ok(ParsedInst {
                        line: p.line,
                        prefixes,
                        mnemonic: "__prefix_only".into(),
                        size_hint: None,
                        operands: Vec::new(),
                    });
                }
            }
            "repne" | "repnz" => {
                if prefixes.rep.is_some() {
                    return Err(p.err("duplicate 'rep' prefix"));
                }
                if prefixes.lock {
                    return Err(p.err("cannot combine 'lock' and 'rep' prefixes"));
                }
                prefixes.rep = Some(RepPrefix::Repne);
                p.pos += 1;
                if p.at_end() {
                    return Ok(ParsedInst {
                        line: p.line,
                        prefixes,
                        mnemonic: "__prefix_only".into(),
                        size_hint: None,
                        operands: Vec::new(),
                    });
                }
            }
            "es" | "cs" | "ss" | "ds" | "fs" | "gs" => {
                if prefixes.seg.is_some() {
                    return Err(p.err("duplicate segment override prefix"));
                }
                let code = parse_register(&lower).unwrap().code;
                p.pos += 1;
                p.eat(&TokKind::Colon);
                prefixes.seg = Some(code);
                if p.at_end() {
                    return Ok(ParsedInst {
                        line: p.line,
                        prefixes,
                        mnemonic: "__prefix_only".into(),
                        size_hint: None,
                        operands: Vec::new(),
                    });
                }
            }
            "o32" | "data32" => {
                prefixes.op32 = true;
                p.pos += 1;
                if p.at_end() {
                    return Ok(ParsedInst {
                        line: p.line,
                        prefixes,
                        mnemonic: "__prefix_only".into(),
                        size_hint: None,
                        operands: Vec::new(),
                    });
                }
            }
            "a32" | "addr32" => {
                prefixes.addr32 = true;
                p.pos += 1;
                if p.at_end() {
                    return Ok(ParsedInst {
                        line: p.line,
                        prefixes,
                        mnemonic: "__prefix_only".into(),
                        size_hint: None,
                        operands: Vec::new(),
                    });
                }
            }
            _ => break,
        }
    }

    let raw_mnem = match p.next() {
        Some(TokKind::Ident(s)) => s.to_ascii_lowercase(),
        _ => return Err(p.err("expected instruction mnemonic")),
    };

    let (mnemonic, size_hint) = normalize_mnemonic(&raw_mnem, p.syntax);
    let is_branch = is_branch_or_call_mnemonic(&mnemonic);
    let is_io = matches!(mnemonic.as_str(), "in" | "out");

    let mut operands = Vec::new();
    if !p.at_end() {
        loop {
            operands.push(p.parse_operand(is_branch, is_io)?);
            if !p.eat(&TokKind::Comma) {
                break;
            }
        }
    }
    if !p.at_end() {
        return Err(p.err(format!("unexpected trailing token in '{raw_mnem}'")));
    }

    // AT&T syntax adjustments
    if p.syntax == AsmSyntax::Att {
        match mnemonic.as_str() {
            // `lcall $seg, $off` / `ljmp $seg, $off` -> `FarPtr { seg, off }`
            "lcall" | "ljmp" if operands.len() == 2 => {
                if let (Operand::Imm(seg_e, _), Operand::Imm(off_e, _)) =
                    (&operands[0], &operands[1])
                {
                    let seg = seg_e
                        .as_const()
                        .ok_or_else(|| p.err("lcall/ljmp segment must be constant"))?;
                    let off = off_e
                        .as_const()
                        .ok_or_else(|| p.err("lcall/ljmp offset must be constant"))?;
                    operands = vec![Operand::FarPtr { seg, off }];
                } else {
                    return Err(p.err("lcall/ljmp with 2 operands expects $seg, $off"));
                }
            }
            // `enter $size, $level` keeps Intel operand order!
            "enter" => {}
            // All other multi-operand instructions in AT&T reverse operand order (src, dst -> dst, src)
            _ if operands.len() >= 2 => {
                operands.reverse();
            }
            _ => {}
        }
    }

    Ok(ParsedInst {
        line: p.line,
        prefixes,
        mnemonic,
        size_hint,
        operands,
    })
}

fn is_branch_or_call_mnemonic(m: &str) -> bool {
    matches!(
        m,
        "jmp"
            | "ljmp"
            | "call"
            | "lcall"
            | "jcxz"
            | "jecxz"
            | "loop"
            | "loope"
            | "loopz"
            | "loopne"
            | "loopnz"
    ) || jcc_code(m).is_some()
}

/// Normalize AT&T aliases and size suffixes (`b`/`w`/`l`) without mangling
/// base mnemonics that naturally end in `b`, `w`, or `l` (like `sub`, `shl`, `mul`, `jb`, `movsb`).
fn normalize_mnemonic(raw: &str, syntax: AsmSyntax) -> (String, Option<Size>) {
    // Explicit aliases valid in both or AT&T
    match raw {
        "cbtw" => return ("cbw".into(), None),
        "cwtd" => return ("cwd".into(), None),
        "cwtl" => return ("cwde".into(), None),
        "cltd" => return ("cdq".into(), None),
        "movzbw" => return ("movzx_b_w".into(), None),
        "movzbl" => return ("movzx_b_l".into(), None),
        "movzwl" => return ("movzx_w_l".into(), None),
        "movzb" => return ("movzx_b".into(), None),
        "movzw" => return ("movzx_w".into(), None),
        "movsbw" => return ("movsx_b_w".into(), None),
        "movsbl" => return ("movsx_b_l".into(), None),
        "movswl" => return ("movsx_w_l".into(), None),
        "lret" | "lretw" => return ("retf".into(), None),
        "retn" | "retw" => return ("ret".into(), None),
        "iretw" => return ("iret".into(), None),
        "pushfw" => return ("pushf".into(), None),
        "popfw" => return ("popf".into(), None),
        "pushaw" => return ("pusha".into(), None),
        "popaw" => return ("popa".into(), None),
        "xlatb" => return ("xlat".into(), None),
        "fwait" => return ("wait".into(), None),
        "sal" => return ("shl".into(), None),
        _ => {}
    }

    // If this is already a known exact mnemonic, never strip a suffix!
    if is_exact_base_mnemonic(raw) {
        return (raw.into(), None);
    }

    // Try stripping AT&T size suffix (`b`, `w`, `l`)
    if raw.len() >= 3
        && (syntax == AsmSyntax::Att || is_always_suffixable_mnemonic(&raw[..raw.len() - 1]))
    {
        let base = &raw[..raw.len() - 1];
        let suffix = raw.as_bytes()[raw.len() - 1];
        let sz = match suffix {
            b'b' => Some(Size::Byte),
            b'w' => Some(Size::Word),
            b'l' => Some(Size::Dword),
            _ => None,
        };
        if let Some(sz) = sz {
            let norm_base = if base == "sal" { "shl" } else { base };
            if is_suffixable_mnemonic(norm_base) {
                return (norm_base.into(), Some(sz));
            }
        }
    }

    (raw.into(), None)
}

fn is_exact_base_mnemonic(m: &str) -> bool {
    matches!(
        m,
        "mov"
            | "xchg"
            | "lea"
            | "lds"
            | "les"
            | "lss"
            | "lfs"
            | "lgs"
            | "push"
            | "pop"
            | "pushf"
            | "popf"
            | "pushfd"
            | "popfd"
            | "pusha"
            | "popa"
            | "pushad"
            | "popad"
            | "lahf"
            | "sahf"
            | "xlat"
            | "cbw"
            | "cwd"
            | "cwde"
            | "cdq"
            | "movzx"
            | "movsx"
            | "add"
            | "adc"
            | "sub"
            | "sbb"
            | "and"
            | "or"
            | "xor"
            | "cmp"
            | "test"
            | "inc"
            | "dec"
            | "neg"
            | "not"
            | "mul"
            | "imul"
            | "div"
            | "idiv"
            | "daa"
            | "das"
            | "aaa"
            | "aas"
            | "aam"
            | "aad"
            | "shl"
            | "sal"
            | "shr"
            | "sar"
            | "rol"
            | "ror"
            | "rcl"
            | "rcr"
            | "shld"
            | "shrd"
            | "bt"
            | "bts"
            | "btr"
            | "btc"
            | "bsf"
            | "bsr"
            | "jmp"
            | "ljmp"
            | "call"
            | "lcall"
            | "ret"
            | "retf"
            | "iret"
            | "iretd"
            | "jcxz"
            | "jecxz"
            | "loop"
            | "loope"
            | "loopz"
            | "loopne"
            | "loopnz"
            | "enter"
            | "leave"
            | "bound"
            | "int"
            | "int3"
            | "into"
            | "in"
            | "out"
            | "cli"
            | "sti"
            | "cld"
            | "std"
            | "clc"
            | "stc"
            | "cmc"
            | "hlt"
            | "nop"
            | "wait"
            | "lock"
            | "rep"
            | "repne"
            | "pause"
            | "clts"
            | "lar"
            | "lsl"
            | "verr"
            | "verw"
            | "smsw"
            | "lmsw"
            | "lgdt"
            | "sgdt"
            | "lidt"
            | "sidt"
            | "lldt"
            | "ltr"
            | "sldt"
            | "str"
            | "arpl"
            | "rdmsr"
            | "wrmsr"
            | "cpuid"
            | "wbinvd"
            | "invd"
            | "rdtsc"
            | "bswap"
            | "movsb"
            | "movsw"
            | "movsd"
            | "stosb"
            | "stosw"
            | "stosd"
            | "lodsb"
            | "lodsw"
            | "lodsd"
            | "cmpsb"
            | "cmpsw"
            | "cmpsd"
            | "scasb"
            | "scasw"
            | "scasd"
            | "insb"
            | "insw"
            | "insd"
            | "outsb"
            | "outsw"
            | "outsd"
    ) || jcc_code(m).is_some()
        || setcc_code(m).is_some()
}

fn is_suffixable_mnemonic(m: &str) -> bool {
    matches!(
        m,
        "mov"
            | "xchg"
            | "lea"
            | "lds"
            | "les"
            | "lss"
            | "lfs"
            | "lgs"
            | "push"
            | "pop"
            | "add"
            | "adc"
            | "sub"
            | "sbb"
            | "and"
            | "or"
            | "xor"
            | "cmp"
            | "test"
            | "inc"
            | "dec"
            | "neg"
            | "not"
            | "mul"
            | "imul"
            | "div"
            | "idiv"
            | "shl"
            | "shr"
            | "sar"
            | "rol"
            | "ror"
            | "rcl"
            | "rcr"
            | "shld"
            | "shrd"
            | "bt"
            | "bts"
            | "btr"
            | "btc"
            | "bsf"
            | "bsr"
            | "in"
            | "out"
            | "call"
            | "jmp"
            | "lcall"
            | "ljmp"
            | "lar"
            | "lsl"
            | "verr"
            | "verw"
            | "smsw"
            | "lmsw"
            | "lgdt"
            | "sgdt"
            | "lidt"
            | "sidt"
            | "lldt"
            | "ltr"
            | "sldt"
            | "str"
            | "arpl"
            | "bswap"
    )
}

fn is_always_suffixable_mnemonic(m: &str) -> bool {
    matches!(m, "in" | "out")
}

fn jcc_code(m: &str) -> Option<u8> {
    Some(match m {
        "jo" => 0x0,
        "jno" => 0x1,
        "jb" | "jc" | "jnae" => 0x2,
        "jae" | "jnb" | "jnc" => 0x3,
        "je" | "jz" => 0x4,
        "jne" | "jnz" => 0x5,
        "jbe" | "jna" => 0x6,
        "ja" | "jnbe" => 0x7,
        "js" => 0x8,
        "jns" => 0x9,
        "jp" | "jpe" => 0xA,
        "jnp" | "jpo" => 0xB,
        "jl" | "jnge" => 0xC,
        "jge" | "jnl" => 0xD,
        "jle" | "jng" => 0xE,
        "jg" | "jnle" => 0xF,
        _ => return None,
    })
}

fn setcc_code(m: &str) -> Option<u8> {
    let rest = m.strip_prefix("set")?;
    Some(match rest {
        "o" => 0x0,
        "no" => 0x1,
        "b" | "c" | "nae" => 0x2,
        "ae" | "nb" | "nc" => 0x3,
        "e" | "z" => 0x4,
        "ne" | "nz" => 0x5,
        "be" | "na" => 0x6,
        "a" | "nbe" => 0x7,
        "s" => 0x8,
        "ns" => 0x9,
        "p" | "pe" => 0xA,
        "np" | "po" => 0xB,
        "l" | "nge" => 0xC,
        "ge" | "nl" => 0xD,
        "le" | "ng" => 0xE,
        "g" | "nle" => 0xF,
        _ => return None,
    })
}

// ============================================================================
// Multi-Pass Layout, Branch Relaxation & Assembly
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum BranchKind {
    Jmp {
        hint: JumpHint,
        is_near: bool,
    },
    Jcc {
        cc: u8,
        hint: JumpHint,
        is_near: bool,
    },
    CallNear,
    Jcxz,
    Jecxz,
    Loop(u8), // E0 = loopne, E1 = loope, E2 = loop
}

impl BranchKind {
    fn len(self, caps: CpuCaps) -> usize {
        match self {
            BranchKind::Jmp { is_near: false, .. } => 2,
            BranchKind::Jmp { is_near: true, .. } => 3,
            BranchKind::Jcc { is_near: false, .. } => 2,
            BranchKind::Jcc { is_near: true, .. } => {
                if caps.has_386() {
                    4 // 0F 8x rel16
                } else {
                    5 // 7(cc^1) 03 E9 rel16
                }
            }
            BranchKind::CallNear => 3,
            BranchKind::Jcxz => 2,
            BranchKind::Jecxz => 3, // 67 E3 rel8
            BranchKind::Loop(_) => 2,
        }
    }
}

enum LoweredItem {
    NamedLabel(String),
    NumericLabel {
        num: u32,
    },
    Public(String),
    Align {
        align: usize,
        fill: Option<u8>,
    },
    Fixed(Buf),
    DataExpr {
        line: usize,
        items: Vec<DataItem>,
    },
    Branch {
        line: usize,
        kind: BranchKind,
        target: LabelRef,
    },
}

fn assemble_items<F>(items: &[Item], caps: CpuCaps, sym_kind: &F) -> Result<AsmOutput, String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    // Collect all defined named labels & globals first so we know whether a
    // symbol in `jmp foo` / `call foo` is a local label or an external symbol.
    let mut defined_labels: HashSet<String> = HashSet::new();
    let mut public_set: HashSet<String> = HashSet::new();
    for item in items {
        match item {
            Item::NamedLabel { line, name } => {
                if !defined_labels.insert(name.clone()) {
                    return Err(format!("line {line}: duplicate label '{name}'"));
                }
            }
            Item::Public(name) => {
                public_set.insert(name.clone());
            }
            _ => {}
        }
    }

    // Lower every item into either a fixed byte buffer, a relaxable branch, or data exprs.
    let mut lowered: Vec<LoweredItem> = Vec::with_capacity(items.len());
    for item in items {
        match item {
            Item::NamedLabel { name, .. } => {
                lowered.push(LoweredItem::NamedLabel(name.clone()));
            }
            Item::NumericLabel { num } => {
                lowered.push(LoweredItem::NumericLabel { num: *num });
            }
            Item::Public(name) => lowered.push(LoweredItem::Public(name.clone())),
            Item::Align { align, fill } => lowered.push(LoweredItem::Align {
                align: *align,
                fill: *fill,
            }),
            Item::Data { line, items: list } => {
                lowered.push(LoweredItem::DataExpr {
                    line: *line,
                    items: list.clone(),
                });
            }
            Item::Inst(inst) => {
                lowered.push(lower_inst(
                    inst,
                    caps,
                    &defined_labels,
                    &public_set,
                    sym_kind,
                )?);
            }
        }
    }

    // Pass 2: Fixed-point branch relaxation.
    let mut offsets: Vec<usize> = vec![0; lowered.len() + 1];
    let max_iters = lowered.len() + 8;
    for _ in 0..max_iters {
        let mut cursor = 0usize;
        let mut named_offs: HashMap<&str, usize> = HashMap::new();
        let mut num_offs: HashMap<u32, Vec<(usize, usize)>> = HashMap::new();

        for (idx, it) in lowered.iter().enumerate() {
            offsets[idx] = cursor;
            match it {
                LoweredItem::NamedLabel(name) => {
                    named_offs.insert(name.as_str(), cursor);
                }
                LoweredItem::NumericLabel { num } => {
                    num_offs.entry(*num).or_default().push((idx, cursor));
                }
                LoweredItem::Public(_) => {}
                LoweredItem::Align { align, .. } => {
                    let rem = cursor % *align;
                    if rem != 0 {
                        cursor += *align - rem;
                    }
                }
                LoweredItem::Fixed(buf) => cursor += buf.bytes.len(),
                LoweredItem::DataExpr { items: list, .. } => {
                    for d in list {
                        cursor += match d {
                            DataItem::Bytes(b) => b.len(),
                            DataItem::Word(_) => 2,
                            DataItem::Dword(_) | DataItem::FarPtr { .. } => 4,
                        };
                    }
                }
                LoweredItem::Branch { kind, .. } => cursor += kind.len(caps),
            }
        }
        offsets[lowered.len()] = cursor;

        let mut upgrades: Vec<(usize, BranchKind)> = Vec::new();
        for (idx, it) in lowered.iter().enumerate() {
            let LoweredItem::Branch { line, kind, target } = it else {
                continue;
            };
            let target_off = resolve_label_ref(target, idx, &named_offs, &num_offs, *line)?;
            let next_ip = offsets[idx] + kind.len(caps);
            let rel = target_off as isize - next_ip as isize;

            match *kind {
                BranchKind::Jmp {
                    hint: JumpHint::Auto,
                    is_near: false,
                } if !(-128..=127).contains(&rel) => {
                    upgrades.push((
                        idx,
                        BranchKind::Jmp {
                            hint: JumpHint::Auto,
                            is_near: true,
                        },
                    ));
                }
                BranchKind::Jcc {
                    cc,
                    hint: JumpHint::Auto,
                    is_near: false,
                } if !(-128..=127).contains(&rel) => {
                    upgrades.push((
                        idx,
                        BranchKind::Jcc {
                            cc,
                            hint: JumpHint::Auto,
                            is_near: true,
                        },
                    ));
                }
                _ => {}
            }
        }

        if upgrades.is_empty() {
            // 16-bit real-mode code segment cannot exceed 65,536 bytes.
            if offsets[lowered.len()] > 65536 {
                return Err(format!(
                    "assembled 16-bit block exceeds 64 KiB segment limit ({} bytes)",
                    offsets[lowered.len()]
                ));
            }
            // Pass 3: Final emission using converged offsets.
            let mut out = AsmOutput::default();
            let mut emitted_publics: HashSet<String> = HashSet::new();
            for (idx, it) in lowered.iter().enumerate() {
                debug_assert_eq!(out.bytes.len(), offsets[idx]);
                match it {
                    LoweredItem::NamedLabel(_) | LoweredItem::NumericLabel { .. } => {}
                    LoweredItem::Public(name) => {
                        if let Some(&off) = named_offs.get(name.as_str())
                            && emitted_publics.insert(name.clone())
                        {
                            out.publics.push((name.clone(), off));
                        }
                    }
                    LoweredItem::Align { align, fill } => {
                        let rem = out.bytes.len() % *align;
                        if rem != 0 {
                            let pad = *align - rem;
                            let byte = fill.unwrap_or(0x90);
                            out.bytes.resize(out.bytes.len() + pad, byte);
                        }
                    }
                    LoweredItem::Fixed(buf) => {
                        let base = out.bytes.len();
                        out.bytes.extend_from_slice(&buf.bytes);
                        for r in &buf.relocs {
                            out.relocs.push(AsmReloc {
                                offset: base + r.offset,
                                kind: r.kind,
                                symbol: r.symbol.clone(),
                                addend: r.addend,
                            });
                        }
                        for fix in &buf.label_diffs {
                            let l =
                                resolve_label_ref(&fix.lhs, idx, &named_offs, &num_offs, fix.line)?
                                    as i64;
                            let r =
                                resolve_label_ref(&fix.rhs, idx, &named_offs, &num_offs, fix.line)?
                                    as i64;
                            let val = l - r + fix.addend;
                            let pos = base + fix.offset;
                            match fix.size {
                                Size::Byte => {
                                    out.bytes[pos] = check_byte_range(val, fix.line)?;
                                }
                                Size::Word => {
                                    let w = check_word_range(val, fix.line)?;
                                    out.bytes[pos..pos + 2].copy_from_slice(&w.to_le_bytes());
                                }
                                Size::Dword => {
                                    let d = check_dword_range(val, fix.line)?;
                                    out.bytes[pos..pos + 4].copy_from_slice(&d.to_le_bytes());
                                }
                            }
                        }
                    }
                    LoweredItem::DataExpr { line, items: list } => {
                        for d in list {
                            emit_data_item(
                                d,
                                *line,
                                idx,
                                &named_offs,
                                &num_offs,
                                &defined_labels,
                                &public_set,
                                sym_kind,
                                &mut out,
                            )?;
                        }
                    }
                    LoweredItem::Branch { line, kind, target } => {
                        let target_off =
                            resolve_label_ref(target, idx, &named_offs, &num_offs, *line)?;
                        let next_ip = offsets[idx] + kind.len(caps);
                        let rel = target_off as isize - next_ip as isize;
                        emit_branch(*kind, rel, caps, *line, &mut out.bytes)?;
                    }
                }
            }
            return Ok(out);
        }
        drop(named_offs);
        for (idx, new_kind) in upgrades {
            if let LoweredItem::Branch { kind, .. } = &mut lowered[idx] {
                *kind = new_kind;
            }
        }
    }

    Err("branch relaxation did not converge".into())
}

fn resolve_label_ref(
    target: &LabelRef,
    cur_idx: usize,
    named_offs: &HashMap<&str, usize>,
    num_offs: &HashMap<u32, Vec<(usize, usize)>>,
    line: usize,
) -> Result<usize, String> {
    match target {
        LabelRef::Named(name) => named_offs
            .get(name.as_str())
            .copied()
            .ok_or_else(|| format!("line {line}: undefined local label '{name}'")),
        LabelRef::Numeric { num, forward } => {
            let list = num_offs.get(num).ok_or_else(|| {
                format!(
                    "line {line}: undefined local numeric label '{num}{}'",
                    if *forward { 'f' } else { 'b' }
                )
            })?;
            if *forward {
                list.iter()
                    .find(|&&(idx, _)| idx > cur_idx)
                    .map(|&(_, off)| off)
                    .ok_or_else(|| format!("line {line}: no forward local label '{num}:'"))
            } else {
                list.iter()
                    .rev()
                    .find(|&&(idx, _)| idx < cur_idx)
                    .map(|&(_, off)| off)
                    .ok_or_else(|| format!("line {line}: no backward local label '{num}:'"))
            }
        }
    }
}

fn emit_branch(
    kind: BranchKind,
    rel: isize,
    caps: CpuCaps,
    line: usize,
    out: &mut Vec<u8>,
) -> Result<(), String> {
    // On 16-bit real-mode x86, `IP` wraps modulo 65,536, so `rel16` (`E9`, `E8`, `0F 8x`)
    // reaches any offset within the same 64 KiB segment (`-65535..=65535`, encoded as
    // `(target_off - next_ip) mod 65536`).
    let near_rel16 = |what: &str| -> Result<u16, String> {
        if (-65535..=65535).contains(&rel) {
            Ok((rel as i32) as u16)
        } else {
            Err(format!(
                "line {line}: {what} target out of 16-bit segment range ({rel})"
            ))
        }
    };
    match kind {
        BranchKind::Jmp { is_near: false, .. } => {
            let d = i8::try_from(rel)
                .map_err(|_| format!("line {line}: short jmp target out of range ({rel})"))?;
            out.extend_from_slice(&[0xEB, d as u8]);
        }
        BranchKind::Jmp { is_near: true, .. } => {
            let d = near_rel16("near jmp")?;
            out.push(0xE9);
            out.extend_from_slice(&d.to_le_bytes());
        }
        BranchKind::Jcc {
            cc, is_near: false, ..
        } => {
            let d = i8::try_from(rel)
                .map_err(|_| format!("line {line}: short jcc target out of range ({rel})"))?;
            out.extend_from_slice(&[0x70 | (cc & 0x0F), d as u8]);
        }
        BranchKind::Jcc {
            cc, is_near: true, ..
        } => {
            let d = near_rel16("near jcc")?;
            if caps.has_386() {
                out.extend_from_slice(&[0x0F, 0x80 | (cc & 0x0F)]);
                out.extend_from_slice(&d.to_le_bytes());
            } else {
                // 8086/186/286 safe inverted short branch over near JMP rel16
                out.extend_from_slice(&[0x70 | ((cc ^ 1) & 0x0F), 0x03, 0xE9]);
                out.extend_from_slice(&d.to_le_bytes());
            }
        }
        BranchKind::CallNear => {
            let d = near_rel16("near call")?;
            out.push(0xE8);
            out.extend_from_slice(&d.to_le_bytes());
        }
        BranchKind::Jcxz => {
            let d = i8::try_from(rel)
                .map_err(|_| format!("line {line}: jcxz target out of range ({rel})"))?;
            out.extend_from_slice(&[0xE3, d as u8]);
        }
        BranchKind::Jecxz => {
            let d = i8::try_from(rel)
                .map_err(|_| format!("line {line}: jecxz target out of range ({rel})"))?;
            out.extend_from_slice(&[0x67, 0xE3, d as u8]);
        }
        BranchKind::Loop(op) => {
            let d = i8::try_from(rel)
                .map_err(|_| format!("line {line}: loop target out of range ({rel})"))?;
            out.extend_from_slice(&[op, d as u8]);
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn emit_data_item<F>(
    item: &DataItem,
    line: usize,
    cur_idx: usize,
    named_offs: &HashMap<&str, usize>,
    num_offs: &HashMap<u32, Vec<(usize, usize)>>,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
    out: &mut AsmOutput,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    match item {
        DataItem::Bytes(b) => out.bytes.extend_from_slice(b),
        DataItem::Word(expr) => match expr {
            Expr::Const(v) => {
                let w = check_word_range(*v, line)?;
                out.bytes.extend_from_slice(&w.to_le_bytes());
            }
            Expr::LabelDiff { lhs, rhs, addend } => {
                let l = resolve_label_ref(lhs, cur_idx, named_offs, num_offs, line)? as i64;
                let r = resolve_label_ref(rhs, cur_idx, named_offs, num_offs, line)? as i64;
                let w = check_word_range(l - r + *addend, line)?;
                out.bytes.extend_from_slice(&w.to_le_bytes());
            }
            Expr::Sym { name, addend, hint } => {
                let kind = resolve_16bit_reloc_kind(
                    name,
                    *hint,
                    defined_labels,
                    public_set,
                    sym_kind,
                    line,
                )?;
                let add = check_addend_i16(*addend, line)?;
                out.relocs.push(AsmReloc {
                    offset: out.bytes.len(),
                    kind,
                    symbol: name.clone(),
                    addend: add,
                });
                out.bytes.extend_from_slice(&[0, 0]);
            }
            Expr::NumericLabel(_, _) => {
                return Err(format!(
                    "line {line}: cannot emit absolute address of local numeric label in dw/.word"
                ));
            }
        },
        DataItem::Dword(expr) => match expr {
            Expr::Const(v) => {
                let d = check_dword_range(*v, line)?;
                out.bytes.extend_from_slice(&d.to_le_bytes());
            }
            Expr::LabelDiff { lhs, rhs, addend } => {
                let l = resolve_label_ref(lhs, cur_idx, named_offs, num_offs, line)? as i64;
                let r = resolve_label_ref(rhs, cur_idx, named_offs, num_offs, line)? as i64;
                let d = check_dword_range(l - r + *addend, line)?;
                out.bytes.extend_from_slice(&d.to_le_bytes());
            }
            Expr::Sym { name, addend, .. } => {
                let add = check_addend_i16(*addend, line)?;
                out.relocs.push(AsmReloc {
                    offset: out.bytes.len(),
                    kind: AsmRelocKind::Far32,
                    symbol: name.clone(),
                    addend: add,
                });
                out.bytes.extend_from_slice(&[0, 0, 0, 0]);
            }
            _ => return Err(format!("line {line}: unsupported expression in dd/.long")),
        },
        DataItem::FarPtr { seg, off } => {
            let o = check_word_range(*off, line)?;
            let s = check_word_range(*seg, line)?;
            out.bytes.extend_from_slice(&o.to_le_bytes());
            out.bytes.extend_from_slice(&s.to_le_bytes());
        }
    }
    Ok(())
}

// ============================================================================
// Instruction Encoding Engine
// ============================================================================

#[derive(Debug, Clone)]
struct LabelDiffFixup {
    offset: usize,
    size: Size,
    lhs: LabelRef,
    rhs: LabelRef,
    addend: i64,
    line: usize,
}

#[derive(Debug, Default, Clone)]
struct Buf {
    bytes: Vec<u8>,
    relocs: Vec<AsmReloc>,
    label_diffs: Vec<LabelDiffFixup>,
}

impl Buf {
    fn push(&mut self, b: u8) {
        self.bytes.push(b);
    }

    fn emit(&mut self, s: &[u8]) {
        self.bytes.extend_from_slice(s);
    }

    fn word(&mut self, w: u16) {
        self.bytes.extend_from_slice(&w.to_le_bytes());
    }

    fn dword(&mut self, d: u32) {
        self.bytes.extend_from_slice(&d.to_le_bytes());
    }

    fn reloc16(&mut self, kind: AsmRelocKind, symbol: String, addend: i16) {
        self.relocs.push(AsmReloc {
            offset: self.bytes.len(),
            kind,
            symbol,
            addend,
        });
        self.word(0);
    }

    fn reloc_far32(&mut self, symbol: String, addend: i16) {
        self.relocs.push(AsmReloc {
            offset: self.bytes.len(),
            kind: AsmRelocKind::Far32,
            symbol,
            addend,
        });
        self.emit(&[0, 0, 0, 0]);
    }
}

fn check_byte_range(v: i64, line: usize) -> Result<u8, String> {
    if (-128..=255).contains(&v) {
        Ok(v as u8)
    } else {
        Err(format!("line {line}: immediate {v} out of 8-bit range"))
    }
}

fn check_word_range(v: i64, line: usize) -> Result<u16, String> {
    if (-32768..=65535).contains(&v) {
        Ok(v as u16)
    } else {
        Err(format!("line {line}: immediate {v} out of 16-bit range"))
    }
}

fn check_dword_range(v: i64, line: usize) -> Result<u32, String> {
    if (-(1i64 << 31)..=(1i64 << 32) - 1).contains(&v) {
        Ok(v as u32)
    } else {
        Err(format!("line {line}: immediate {v} out of 32-bit range"))
    }
}

fn check_u8_range(v: i64, line: usize, what: &str) -> Result<u8, String> {
    if (0..=255).contains(&v) {
        Ok(v as u8)
    } else {
        Err(format!("line {line}: {what} ({v}) out of range 0..=255"))
    }
}

fn check_u16_range(v: i64, line: usize, what: &str) -> Result<u16, String> {
    if (0..=65535).contains(&v) {
        Ok(v as u16)
    } else {
        Err(format!("line {line}: {what} ({v}) out of range 0..=65535"))
    }
}

fn check_addend_i16(v: i64, line: usize) -> Result<i16, String> {
    i16::try_from(v).map_err(|_| format!("line {line}: relocation addend {v} out of i16 range"))
}

/// Validates that `v` fits in `size` first (preventing silent truncation of out-of-range
/// 64-bit constants), then returns `Some(imm8)` if `v` can be losslessly represented as
/// a sign-extended 8-bit immediate for that operand width.
fn fits_sign_ext_i8(v: i64, size: Size, line: usize) -> Result<Option<u8>, String> {
    match size {
        Size::Word => {
            let w = check_word_range(v, line)? as i16;
            Ok(i8::try_from(w).ok().map(|b| b as u8))
        }
        Size::Dword => {
            let d = check_dword_range(v, line)? as i32;
            Ok(i8::try_from(d).ok().map(|b| b as u8))
        }
        Size::Byte => Ok(None),
    }
}

fn resolve_16bit_reloc_kind<F>(
    name: &str,
    hint: SymHint,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
    line: usize,
) -> Result<AsmRelocKind, String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    if hint == SymHint::Seg {
        return Ok(AsmRelocKind::Seg16);
    }
    if defined_labels.contains(name) {
        if public_set.contains(name) {
            return Ok(AsmRelocKind::CodeOff16);
        }
        return Err(format!(
            "line {line}: cannot take absolute address of non-global local label '{name}'"
        ));
    }
    match sym_kind(name) {
        Some(AsmRelocKind::Near16) => Ok(AsmRelocKind::Near16),
        Some(AsmRelocKind::Thunk16) => Ok(AsmRelocKind::Thunk16),
        Some(AsmRelocKind::CodeOff16) => Ok(AsmRelocKind::CodeOff16),
        Some(AsmRelocKind::Seg16) => Ok(AsmRelocKind::Seg16),
        // Explicit `offset <fn>` yields the raw CODE segment offset (`CodeOff16`) so
        // `mov ax, seg isr; mov dx, offset isr` forms a valid `CS:IP` far pointer;
        // bare `<fn>` maps to its rust16 `Thunk16` function pointer.
        Some(AsmRelocKind::Far32) if hint == SymHint::Offset => Ok(AsmRelocKind::CodeOff16),
        Some(AsmRelocKind::Far32) => Ok(AsmRelocKind::Thunk16),
        None => Ok(AsmRelocKind::Near16),
    }
}

fn emit_prefixes(
    buf: &mut Buf,
    prefixes: &Prefixes,
    mem: Option<&MemOp>,
    op_size: Option<Size>,
    caps: CpuCaps,
) -> Result<(), String> {
    // Reject illegal dual Group 1 prefixes (`LOCK` + `REP*`).
    if prefixes.lock && prefixes.rep.is_some() {
        return Err("cannot combine 'lock' and 'rep' prefixes".into());
    }
    // Canonical Intel SDM & 8086-safe prefix order:
    // Group 1 (`LOCK` 0xF0 / `REP` 0xF3 / `REPNE` 0xF2) MUST precede Group 2 (segment override).
    // On 8086/8088, an interrupt during `REP <seg> <string>` restarts at the last prefix byte:
    // placing `REP` before `<seg>` ensures `IRET` keeps the segment override intact (stopping
    // early with `CX > 0` instead of silently switching to `DS:` and corrupting memory).
    if prefixes.lock {
        buf.push(0xF0);
    }
    if let Some(rep) = prefixes.rep {
        buf.push(match rep {
            RepPrefix::Rep => 0xF3,
            RepPrefix::Repne => 0xF2,
        });
    }
    // Segment override (from instruction prefix or memory operand); reject conflicting overrides.
    let seg = match (prefixes.seg, mem.and_then(|m| m.seg)) {
        (Some(a), Some(b)) if a != b => {
            return Err("conflicting segment override prefixes on the same instruction".into());
        }
        (Some(s), _) | (_, Some(s)) => Some(s),
        (None, None) => None,
    };
    if let Some(s) = seg {
        buf.push(seg_prefix_byte(s, caps)?);
    }
    // Operand-size override (0x66 for 32-bit operations in 16-bit mode)
    if prefixes.op32 || op_size == Some(Size::Dword) {
        caps.require_386("32-bit operand")?;
        buf.push(0x66);
    }
    // Address-size override (0x67 for 32-bit addressing in 16-bit mode)
    let is_addr32 = matches!(
        mem,
        Some(MemOp {
            addr: AddrMode::Addr32 { .. },
            ..
        })
    );
    if prefixes.addr32 || is_addr32 {
        caps.require_386("32-bit addressing")?;
        buf.push(0x67);
    }
    Ok(())
}

fn emit_modrm_reg(buf: &mut Buf, reg_field: u8, rm_reg: u8) {
    buf.push(0xC0 | ((reg_field & 7) << 3) | (rm_reg & 7));
}

fn emit_modrm_mem<F>(
    buf: &mut Buf,
    reg_field: u8,
    mem: &MemOp,
    line: usize,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    let reg_bits = (reg_field & 7) << 3;
    match &mem.addr {
        AddrMode::Addr16 {
            rm: None,
            disp,
            sym,
        } => {
            buf.push(reg_bits | 6);
            if let Some((name, hint)) = sym {
                let kind = resolve_16bit_reloc_kind(
                    name,
                    *hint,
                    defined_labels,
                    public_set,
                    sym_kind,
                    line,
                )?;
                let addend = check_addend_i16(*disp, line)?;
                buf.reloc16(kind, name.clone(), addend);
            } else {
                buf.word(check_word_range(*disp, line)?);
            }
        }
        AddrMode::Addr16 {
            rm: Some(rm_code),
            disp,
            sym,
        } => {
            if let Some((name, hint)) = sym {
                buf.push(0x80 | reg_bits | (*rm_code & 7));
                let kind = resolve_16bit_reloc_kind(
                    name,
                    *hint,
                    defined_labels,
                    public_set,
                    sym_kind,
                    line,
                )?;
                let addend = check_addend_i16(*disp, line)?;
                buf.reloc16(kind, name.clone(), addend);
            } else if *disp == 0 && *rm_code != 6 {
                buf.push(reg_bits | (*rm_code & 7));
            } else if let Ok(d8) = i8::try_from(*disp) {
                buf.push(0x40 | reg_bits | (*rm_code & 7));
                buf.push(d8 as u8);
            } else {
                buf.push(0x80 | reg_bits | (*rm_code & 7));
                buf.word(check_word_range(*disp, line)?);
            }
        }
        AddrMode::Addr32 {
            base,
            index,
            scale,
            disp,
            sym,
        } => {
            if sym.is_some() {
                return Err(format!(
                    "line {line}: symbolic relocations are not supported in 32-bit addressing mode"
                ));
            }
            let scale_bits = match scale {
                1 => 0u8,
                2 => 1,
                4 => 2,
                8 => 3,
                _ => unreachable!(),
            };
            let need_sib = index.is_some() || *base == Some(4);
            match (*base, *index) {
                (None, None) => {
                    buf.push(reg_bits | 5);
                    buf.dword(check_dword_range(*disp, line)?);
                }
                (None, Some(idx)) => {
                    buf.push(reg_bits | 4);
                    buf.push((scale_bits << 6) | ((idx & 7) << 3) | 5);
                    buf.dword(check_dword_range(*disp, line)?);
                }
                (Some(b), _) => {
                    let (mod_bits, disp_len) = if *disp == 0 && b != 5 {
                        (0x00u8, 0usize)
                    } else if i8::try_from(*disp).is_ok() {
                        (0x40u8, 1usize)
                    } else {
                        (0x80u8, 4usize)
                    };
                    if need_sib {
                        let idx = index.unwrap_or(4);
                        buf.push(mod_bits | reg_bits | 4);
                        buf.push((scale_bits << 6) | ((idx & 7) << 3) | (b & 7));
                    } else {
                        buf.push(mod_bits | reg_bits | (b & 7));
                    }
                    if disp_len == 1 {
                        buf.push(*disp as i8 as u8);
                    } else if disp_len == 4 {
                        buf.dword(check_dword_range(*disp, line)?);
                    }
                }
            }
        }
    }
    Ok(())
}

fn emit_imm<F>(
    buf: &mut Buf,
    expr: &Expr,
    size: Size,
    line: usize,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    match expr {
        Expr::Const(v) => match size {
            Size::Byte => buf.push(check_byte_range(*v, line)?),
            Size::Word => buf.word(check_word_range(*v, line)?),
            Size::Dword => buf.dword(check_dword_range(*v, line)?),
        },
        Expr::Sym { name, addend, hint } => {
            if size != Size::Word {
                return Err(format!(
                    "line {line}: symbolic immediate '{name}' requires 16-bit operand"
                ));
            }
            let kind =
                resolve_16bit_reloc_kind(name, *hint, defined_labels, public_set, sym_kind, line)?;
            let add = check_addend_i16(*addend, line)?;
            buf.reloc16(kind, name.clone(), add);
        }
        Expr::LabelDiff { lhs, rhs, addend } => {
            buf.label_diffs.push(LabelDiffFixup {
                offset: buf.bytes.len(),
                size,
                lhs: lhs.clone(),
                rhs: rhs.clone(),
                addend: *addend,
                line,
            });
            match size {
                Size::Byte => buf.push(0),
                Size::Word => buf.word(0),
                Size::Dword => buf.dword(0),
            }
        }
        _ => {
            return Err(format!(
                "line {line}: unsupported expression in immediate operand"
            ));
        }
    }
    Ok(())
}

enum RmOp<'a> {
    Reg(Reg),
    Mem(&'a MemOp),
}

fn emit_modrm_rm<F>(
    buf: &mut Buf,
    reg_field: u8,
    rm: RmOp<'_>,
    line: usize,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    match rm {
        RmOp::Reg(r) => {
            emit_modrm_reg(buf, reg_field, r.code);
            Ok(())
        }
        RmOp::Mem(m) => emit_modrm_mem(
            buf,
            reg_field,
            m,
            line,
            defined_labels,
            public_set,
            sym_kind,
        ),
    }
}

fn lower_inst<F>(
    inst: &ParsedInst,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<LoweredItem, String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    let line = inst.line;
    let m = inst.mnemonic.as_str();

    // Check register capabilities on all register operands up front
    for op in &inst.operands {
        match op {
            Operand::Reg(r) => check_reg_caps(*r, caps)?,
            Operand::Indirect(inner) => {
                if let Operand::Reg(r) = inner.as_ref() {
                    check_reg_caps(*r, caps)?;
                }
            }
            _ => {}
        }
    }

    // Standalone prefix statement (`es:`, `lock`, `rep`, `es: rep`, etc.)
    if m == "__prefix_only" {
        let mut buf = Buf::default();
        emit_prefixes(&mut buf, &inst.prefixes, None, None, caps)?;
        return Ok(LoweredItem::Fixed(buf));
    }

    // ----- Conditional jumps Jcc -----
    if let Some(cc) = jcc_code(m) {
        if inst.operands.len() != 1 {
            return Err(format!("line {line}: '{m}' expects 1 target operand"));
        }
        let (target, hint) = extract_local_branch_target(&inst.operands[0], line, m)?;
        if hint == JumpHint::Far {
            return Err(format!("line {line}: '{m}' does not support far jump"));
        }
        let is_near = hint == JumpHint::Near;
        return Ok(LoweredItem::Branch {
            line,
            kind: BranchKind::Jcc { cc, hint, is_near },
            target,
        });
    }

    // ----- JCXZ / JECXZ / LOOP* -----
    match m {
        "jcxz" | "jecxz" | "loop" | "loope" | "loopz" | "loopne" | "loopnz" => {
            if inst.operands.len() != 1 {
                return Err(format!("line {line}: '{m}' expects 1 target operand"));
            }
            if m == "jecxz" || inst.prefixes.addr32 {
                caps.require_386("jecxz/a32")?;
            }
            let (target, hint) = extract_local_branch_target(&inst.operands[0], line, m)?;
            if matches!(hint, JumpHint::Near | JumpHint::Far) {
                return Err(format!(
                    "line {line}: '{m}' only supports short rel8 target"
                ));
            }
            let kind = match m {
                "jcxz" if inst.prefixes.addr32 => BranchKind::Jecxz,
                "jcxz" => BranchKind::Jcxz,
                "jecxz" => BranchKind::Jecxz,
                "loop" => BranchKind::Loop(0xE2),
                "loope" | "loopz" => BranchKind::Loop(0xE1),
                "loopne" | "loopnz" => BranchKind::Loop(0xE0),
                _ => unreachable!(),
            };
            return Ok(LoweredItem::Branch { line, kind, target });
        }
        _ => {}
    }

    // ----- JMP / LJMP -----
    if m == "jmp" || m == "ljmp" {
        return lower_jmp(
            inst,
            m == "ljmp",
            caps,
            defined_labels,
            public_set,
            sym_kind,
        );
    }

    // ----- CALL / LCALL -----
    if m == "call" || m == "lcall" {
        return lower_call(
            inst,
            m == "lcall",
            caps,
            defined_labels,
            public_set,
            sym_kind,
        );
    }

    // ----- SETcc (386+) -----
    if let Some(cc) = setcc_code(m) {
        caps.require_386(m)?;
        let mut buf = Buf::default();
        if inst.operands.len() != 1 {
            return Err(format!("line {line}: '{m}' expects 1 operand"));
        }
        match &inst.operands[0] {
            Operand::Reg(r) if r.kind == RegKind::Gp8 => {
                emit_prefixes(&mut buf, &inst.prefixes, None, None, caps)?;
                buf.emit(&[0x0F, 0x90 | cc]);
                emit_modrm_reg(&mut buf, 0, r.code);
            }
            Operand::Mem(mem) => {
                if let Some(sz) = mem.size.or(inst.size_hint)
                    && sz != Size::Byte
                {
                    return Err(format!("line {line}: '{m}' requires an 8-bit operand"));
                }
                emit_prefixes(&mut buf, &inst.prefixes, Some(mem), None, caps)?;
                buf.emit(&[0x0F, 0x90 | cc]);
                emit_modrm_mem(&mut buf, 0, mem, line, defined_labels, public_set, sym_kind)?;
            }
            _ => {
                return Err(format!(
                    "line {line}: '{m}' requires an 8-bit register or memory operand"
                ));
            }
        }
        return Ok(LoweredItem::Fixed(buf));
    }

    // ----- Fixed-size instructions -----
    let mut buf = Buf::default();
    match m {
        // Zero-operand instructions
        "nop" => {
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, None, caps)?;
            buf.push(0x90);
        }
        "pause" => {
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, None, caps)?;
            buf.emit(&[0xF3, 0x90]);
        }
        "hlt" => {
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, None, caps)?;
            buf.push(0xF4);
        }
        "wait" => {
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, None, caps)?;
            buf.push(0x9B);
        }
        "lock" => {
            expect_n_ops(inst, 0)?;
            buf.push(0xF0);
        }
        "rep" => {
            expect_n_ops(inst, 0)?;
            buf.push(0xF3);
        }
        "repne" => {
            expect_n_ops(inst, 0)?;
            buf.push(0xF2);
        }
        "cli" => emit_zero_op(&mut buf, inst, 0xFA, caps)?,
        "sti" => emit_zero_op(&mut buf, inst, 0xFB, caps)?,
        "cld" => emit_zero_op(&mut buf, inst, 0xFC, caps)?,
        "std" => emit_zero_op(&mut buf, inst, 0xFD, caps)?,
        "clc" => emit_zero_op(&mut buf, inst, 0xF8, caps)?,
        "stc" => emit_zero_op(&mut buf, inst, 0xF9, caps)?,
        "cmc" => emit_zero_op(&mut buf, inst, 0xF5, caps)?,
        "lahf" => emit_zero_op(&mut buf, inst, 0x9F, caps)?,
        "sahf" => emit_zero_op(&mut buf, inst, 0x9E, caps)?,
        "cbw" => emit_zero_op(&mut buf, inst, 0x98, caps)?,
        "cwd" => emit_zero_op(&mut buf, inst, 0x99, caps)?,
        "cwde" => {
            caps.require_386("cwde")?;
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, Some(Size::Dword), caps)?;
            buf.push(0x98);
        }
        "cdq" => {
            caps.require_386("cdq")?;
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, Some(Size::Dword), caps)?;
            buf.push(0x99);
        }
        "pushf" => emit_zero_op(&mut buf, inst, 0x9C, caps)?,
        "popf" => emit_zero_op(&mut buf, inst, 0x9D, caps)?,
        "pushfd" => {
            caps.require_386("pushfd")?;
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, Some(Size::Dword), caps)?;
            buf.push(0x9C);
        }
        "popfd" => {
            caps.require_386("popfd")?;
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, Some(Size::Dword), caps)?;
            buf.push(0x9D);
        }
        "pusha" => {
            caps.require_186("pusha")?;
            emit_zero_op(&mut buf, inst, 0x60, caps)?;
        }
        "popa" => {
            caps.require_186("popa")?;
            emit_zero_op(&mut buf, inst, 0x61, caps)?;
        }
        "pushad" => {
            caps.require_386("pushad")?;
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, Some(Size::Dword), caps)?;
            buf.push(0x60);
        }
        "popad" => {
            caps.require_386("popad")?;
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, Some(Size::Dword), caps)?;
            buf.push(0x61);
        }
        "leave" => {
            caps.require_286("leave")?;
            emit_zero_op(&mut buf, inst, 0xC9, caps)?;
        }
        "int3" => emit_zero_op(&mut buf, inst, 0xCC, caps)?,
        "into" => emit_zero_op(&mut buf, inst, 0xCE, caps)?,
        "iret" => emit_zero_op(&mut buf, inst, 0xCF, caps)?,
        "iretd" => {
            caps.require_386("iretd")?;
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, Some(Size::Dword), caps)?;
            buf.push(0xCF);
        }
        "daa" => emit_zero_op(&mut buf, inst, 0x27, caps)?,
        "das" => emit_zero_op(&mut buf, inst, 0x2F, caps)?,
        "aaa" => emit_zero_op(&mut buf, inst, 0x37, caps)?,
        "aas" => emit_zero_op(&mut buf, inst, 0x3F, caps)?,
        "clts" => {
            caps.require_286("clts")?;
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, None, caps)?;
            buf.emit(&[0x0F, 0x06]);
        }
        "rdmsr" => {
            caps.require_386("rdmsr")?;
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, None, caps)?;
            buf.emit(&[0x0F, 0x32]);
        }
        "wrmsr" => {
            caps.require_386("wrmsr")?;
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, None, caps)?;
            buf.emit(&[0x0F, 0x30]);
        }
        "cpuid" => {
            caps.require_386("cpuid")?;
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, None, caps)?;
            buf.emit(&[0x0F, 0xA2]);
        }
        "wbinvd" => {
            caps.require_386("wbinvd")?;
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, None, caps)?;
            buf.emit(&[0x0F, 0x09]);
        }
        "invd" => {
            caps.require_386("invd")?;
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, None, caps)?;
            buf.emit(&[0x0F, 0x08]);
        }
        "rdtsc" => {
            caps.require_386("rdtsc")?;
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, None, caps)?;
            buf.emit(&[0x0F, 0x31]);
        }
        "aam" | "aad" => {
            let op = if m == "aam" { 0xD4 } else { 0xD5 };
            let base = match inst.operands.as_slice() {
                [] => 10u8,
                [Operand::Imm(e, _)] => {
                    let v = e
                        .as_const()
                        .ok_or_else(|| format!("line {line}: '{m}' requires constant base"))?;
                    check_u8_range(v, line, &format!("'{m}' base"))?
                }
                _ => return Err(format!("line {line}: invalid operands for '{m}'")),
            };
            emit_prefixes(&mut buf, &inst.prefixes, None, None, caps)?;
            buf.emit(&[op, base]);
        }
        "xlat" => {
            let seg_mem = match inst.operands.as_slice() {
                [] => None,
                [Operand::Mem(mem)] => Some(mem),
                _ => return Err(format!("line {line}: invalid operand for 'xlat'")),
            };
            emit_prefixes(&mut buf, &inst.prefixes, seg_mem, None, caps)?;
            buf.push(0xD7);
        }

        // String instructions
        "movsb" => emit_zero_op(&mut buf, inst, 0xA4, caps)?,
        "movsw" => emit_zero_op(&mut buf, inst, 0xA5, caps)?,
        "movsd" => {
            caps.require_386("movsd")?;
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, Some(Size::Dword), caps)?;
            buf.push(0xA5);
        }
        "cmpsb" => emit_zero_op(&mut buf, inst, 0xA6, caps)?,
        "cmpsw" => emit_zero_op(&mut buf, inst, 0xA7, caps)?,
        "cmpsd" => {
            caps.require_386("cmpsd")?;
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, Some(Size::Dword), caps)?;
            buf.push(0xA7);
        }
        "stosb" => emit_zero_op(&mut buf, inst, 0xAA, caps)?,
        "stosw" => emit_zero_op(&mut buf, inst, 0xAB, caps)?,
        "stosd" => {
            caps.require_386("stosd")?;
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, Some(Size::Dword), caps)?;
            buf.push(0xAB);
        }
        "lodsb" => emit_zero_op(&mut buf, inst, 0xAC, caps)?,
        "lodsw" => emit_zero_op(&mut buf, inst, 0xAD, caps)?,
        "lodsd" => {
            caps.require_386("lodsd")?;
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, Some(Size::Dword), caps)?;
            buf.push(0xAD);
        }
        "scasb" => emit_zero_op(&mut buf, inst, 0xAE, caps)?,
        "scasw" => emit_zero_op(&mut buf, inst, 0xAF, caps)?,
        "scasd" => {
            caps.require_386("scasd")?;
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, Some(Size::Dword), caps)?;
            buf.push(0xAF);
        }
        "insb" => {
            caps.require_186("insb")?;
            emit_zero_op(&mut buf, inst, 0x6C, caps)?;
        }
        "insw" => {
            caps.require_186("insw")?;
            emit_zero_op(&mut buf, inst, 0x6D, caps)?;
        }
        "insd" => {
            caps.require_386("insd")?;
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, Some(Size::Dword), caps)?;
            buf.push(0x6D);
        }
        "outsb" => {
            caps.require_186("outsb")?;
            emit_zero_op(&mut buf, inst, 0x6E, caps)?;
        }
        "outsw" => {
            caps.require_186("outsw")?;
            emit_zero_op(&mut buf, inst, 0x6F, caps)?;
        }
        "outsd" => {
            caps.require_386("outsd")?;
            expect_n_ops(inst, 0)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, Some(Size::Dword), caps)?;
            buf.push(0x6F);
        }

        // RET / RETF
        "ret" | "retf" => encode_ret(&mut buf, inst, m == "retf", caps)?,

        // INT imm8
        "int" => encode_int(&mut buf, inst, caps)?,

        // ENTER imm16, imm8 (286+)
        "enter" => encode_enter(&mut buf, inst, caps)?,

        // I/O
        "in" => encode_in(&mut buf, inst, caps)?,
        "out" => encode_out(&mut buf, inst, caps)?,

        // Data movement
        "mov" => encode_mov(&mut buf, inst, caps, defined_labels, public_set, sym_kind)?,
        "xchg" => encode_xchg(&mut buf, inst, caps, defined_labels, public_set, sym_kind)?,
        "lea" => encode_lea(&mut buf, inst, caps, defined_labels, public_set, sym_kind)?,
        "lds" => encode_far_ptr_load(
            &mut buf,
            inst,
            &[0xC5],
            false,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "les" => encode_far_ptr_load(
            &mut buf,
            inst,
            &[0xC4],
            false,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "lss" => encode_far_ptr_load(
            &mut buf,
            inst,
            &[0x0F, 0xB2],
            true,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "lfs" => encode_far_ptr_load(
            &mut buf,
            inst,
            &[0x0F, 0xB4],
            true,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "lgs" => encode_far_ptr_load(
            &mut buf,
            inst,
            &[0x0F, 0xB5],
            true,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "bound" => {
            caps.require_186("bound")?;
            encode_far_ptr_load(
                &mut buf,
                inst,
                &[0x62],
                false,
                caps,
                defined_labels,
                public_set,
                sym_kind,
            )?;
        }
        "push" => encode_push(&mut buf, inst, caps, defined_labels, public_set, sym_kind)?,
        "pop" => encode_pop(&mut buf, inst, caps, defined_labels, public_set, sym_kind)?,
        "movzx" => encode_movzx_movsx(
            &mut buf,
            inst,
            false,
            None,
            None,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "movsx" => encode_movzx_movsx(
            &mut buf,
            inst,
            true,
            None,
            None,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "movzx_b_w" => encode_movzx_movsx(
            &mut buf,
            inst,
            false,
            Some(Size::Byte),
            Some(Size::Word),
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "movzx_b_l" => encode_movzx_movsx(
            &mut buf,
            inst,
            false,
            Some(Size::Byte),
            Some(Size::Dword),
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "movzx_w_l" => encode_movzx_movsx(
            &mut buf,
            inst,
            false,
            Some(Size::Word),
            Some(Size::Dword),
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "movzx_b" => encode_movzx_movsx(
            &mut buf,
            inst,
            false,
            Some(Size::Byte),
            None,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "movzx_w" => encode_movzx_movsx(
            &mut buf,
            inst,
            false,
            Some(Size::Word),
            None,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "movsx_b_w" => encode_movzx_movsx(
            &mut buf,
            inst,
            true,
            Some(Size::Byte),
            Some(Size::Word),
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "movsx_b_l" => encode_movzx_movsx(
            &mut buf,
            inst,
            true,
            Some(Size::Byte),
            Some(Size::Dword),
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "movsx_w_l" => encode_movzx_movsx(
            &mut buf,
            inst,
            true,
            Some(Size::Word),
            Some(Size::Dword),
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,

        // Group 1 ALU
        "add" => encode_alu(
            &mut buf,
            inst,
            0,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "or" => encode_alu(
            &mut buf,
            inst,
            1,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "adc" => encode_alu(
            &mut buf,
            inst,
            2,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "sbb" => encode_alu(
            &mut buf,
            inst,
            3,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "and" => encode_alu(
            &mut buf,
            inst,
            4,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "sub" => encode_alu(
            &mut buf,
            inst,
            5,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "xor" => encode_alu(
            &mut buf,
            inst,
            6,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "cmp" => encode_alu(
            &mut buf,
            inst,
            7,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,

        // TEST
        "test" => encode_test(&mut buf, inst, caps, defined_labels, public_set, sym_kind)?,

        // INC / DEC
        "inc" => encode_inc_dec(
            &mut buf,
            inst,
            false,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "dec" => encode_inc_dec(
            &mut buf,
            inst,
            true,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,

        // Unary Group 3
        "not" => encode_unary_grp3(
            &mut buf,
            inst,
            2,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "neg" => encode_unary_grp3(
            &mut buf,
            inst,
            3,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "mul" => encode_unary_grp3(
            &mut buf,
            inst,
            4,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "div" => encode_unary_grp3(
            &mut buf,
            inst,
            6,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "idiv" => encode_unary_grp3(
            &mut buf,
            inst,
            7,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "imul" => encode_imul(&mut buf, inst, caps, defined_labels, public_set, sym_kind)?,

        // Shifts / Rotates
        "rol" => encode_shift(
            &mut buf,
            inst,
            0,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "ror" => encode_shift(
            &mut buf,
            inst,
            1,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "rcl" => encode_shift(
            &mut buf,
            inst,
            2,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "rcr" => encode_shift(
            &mut buf,
            inst,
            3,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "shl" => encode_shift(
            &mut buf,
            inst,
            4,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "shr" => encode_shift(
            &mut buf,
            inst,
            5,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "sar" => encode_shift(
            &mut buf,
            inst,
            7,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,

        // 386 double-precision shifts & bit ops
        "shld" => encode_shld_shrd(
            &mut buf,
            inst,
            false,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "shrd" => encode_shld_shrd(
            &mut buf,
            inst,
            true,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "bt" => encode_bit_op(
            &mut buf,
            inst,
            0xA3,
            4,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "bts" => encode_bit_op(
            &mut buf,
            inst,
            0xAB,
            5,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "btr" => encode_bit_op(
            &mut buf,
            inst,
            0xB3,
            6,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "btc" => encode_bit_op(
            &mut buf,
            inst,
            0xBB,
            7,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "bsf" => encode_bsf_bsr(
            &mut buf,
            inst,
            0xBC,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "bsr" => encode_bsf_bsr(
            &mut buf,
            inst,
            0xBD,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "bswap" => encode_bswap(&mut buf, inst, caps)?,

        // Protected-mode 286+/386+ descriptor & selector instructions
        "lar" => encode_lar_lsl(
            &mut buf,
            inst,
            0x02,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "lsl" => encode_lar_lsl(
            &mut buf,
            inst,
            0x03,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "sldt" => encode_grp6_pm(
            &mut buf,
            inst,
            0,
            true,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "str" => encode_grp6_pm(
            &mut buf,
            inst,
            1,
            true,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "lldt" => encode_grp6_pm(
            &mut buf,
            inst,
            2,
            false,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "ltr" => encode_grp6_pm(
            &mut buf,
            inst,
            3,
            false,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "verr" => encode_grp6_pm(
            &mut buf,
            inst,
            4,
            false,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "verw" => encode_grp6_pm(
            &mut buf,
            inst,
            5,
            false,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "sgdt" => encode_dt_mem(
            &mut buf,
            inst,
            0,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "sidt" => encode_dt_mem(
            &mut buf,
            inst,
            1,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "lgdt" => encode_dt_mem(
            &mut buf,
            inst,
            2,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "lidt" => encode_dt_mem(
            &mut buf,
            inst,
            3,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "smsw" => encode_grp7_msw(
            &mut buf,
            inst,
            4,
            true,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "lmsw" => encode_grp7_msw(
            &mut buf,
            inst,
            6,
            false,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        )?,
        "arpl" => encode_arpl(&mut buf, inst, caps, defined_labels, public_set, sym_kind)?,

        other => {
            return Err(format!("line {line}: unsupported instruction '{other}'"));
        }
    }

    Ok(LoweredItem::Fixed(buf))
}

fn expect_n_ops(inst: &ParsedInst, n: usize) -> Result<(), String> {
    if inst.operands.len() != n {
        Err(format!(
            "line {}: '{}' expects {n} operand(s), got {}",
            inst.line,
            inst.mnemonic,
            inst.operands.len()
        ))
    } else {
        Ok(())
    }
}

fn emit_zero_op(buf: &mut Buf, inst: &ParsedInst, opcode: u8, caps: CpuCaps) -> Result<(), String> {
    expect_n_ops(inst, 0)?;
    emit_prefixes(buf, &inst.prefixes, None, None, caps)?;
    buf.push(opcode);
    Ok(())
}

fn extract_local_branch_target(
    op: &Operand,
    line: usize,
    mnem: &str,
) -> Result<(LabelRef, JumpHint), String> {
    let (expr, hint) = match op {
        Operand::Target { expr, hint } => (expr, *hint),
        Operand::Imm(expr, _) => (expr, JumpHint::Auto),
        _ => return Err(format!("line {line}: '{mnem}' expects a label target")),
    };
    let target = match expr {
        Expr::NumericLabel(num, forward) => LabelRef::Numeric {
            num: *num,
            forward: *forward,
        },
        Expr::Sym {
            name,
            addend: 0,
            hint: SymHint::Default,
        } => LabelRef::Named(name.clone()),
        _ => {
            return Err(format!(
                "line {line}: '{mnem}' expects a local label target"
            ));
        }
    };
    Ok((target, hint))
}

fn lower_jmp<F>(
    inst: &ParsedInst,
    force_far: bool,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<LoweredItem, String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    expect_n_ops(inst, 1)?;
    let line = inst.line;
    let op = &inst.operands[0];

    // Direct far pointer `jmp 0xF000:0xFFF0` / `ljmp $0xF000, $0xFFF0`
    if let Operand::FarPtr { seg, off } = op {
        let mut buf = Buf::default();
        emit_prefixes(&mut buf, &inst.prefixes, None, None, caps)?;
        buf.push(0xEA);
        buf.word(check_word_range(*off, line)?);
        buf.word(check_word_range(*seg, line)?);
        return Ok(LoweredItem::Fixed(buf));
    }

    // Indirect `jmp r/m16` or `jmp far m16:16`
    let indirect_op = match op {
        Operand::Indirect(inner) => Some(inner.as_ref()),
        Operand::Reg(_) | Operand::Mem(_) => Some(op),
        _ => None,
    };
    if let Some(target_op) = indirect_op {
        return encode_indirect_branch(
            inst,
            target_op,
            force_far,
            4,
            5,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        );
    }

    // Direct label or external symbol
    let (expr, hint) = match op {
        Operand::Target { expr, hint } => (expr, *hint),
        Operand::Imm(expr, _) => (expr, JumpHint::Auto),
        _ => return Err(format!("line {line}: invalid operand for 'jmp'")),
    };
    let is_far = force_far || hint == JumpHint::Far;
    match expr {
        Expr::NumericLabel(num, forward) => {
            if is_far {
                return Err(format!(
                    "line {line}: cannot far-jump to local numeric label"
                ));
            }
            let is_near = hint == JumpHint::Near;
            Ok(LoweredItem::Branch {
                line,
                kind: BranchKind::Jmp { hint, is_near },
                target: LabelRef::Numeric {
                    num: *num,
                    forward: *forward,
                },
            })
        }
        Expr::Sym {
            name,
            addend,
            hint: SymHint::Default,
        } => {
            if !is_far && *addend == 0 && defined_labels.contains(name) {
                let is_near = hint == JumpHint::Near;
                return Ok(LoweredItem::Branch {
                    line,
                    kind: BranchKind::Jmp { hint, is_near },
                    target: LabelRef::Named(name.clone()),
                });
            }
            if is_far || sym_kind(name) == Some(AsmRelocKind::Far32) {
                let mut buf = Buf::default();
                emit_prefixes(&mut buf, &inst.prefixes, None, None, caps)?;
                buf.push(0xEA);
                buf.reloc_far32(name.clone(), check_addend_i16(*addend, line)?);
                return Ok(LoweredItem::Fixed(buf));
            }
            Err(format!(
                "line {line}: undefined label '{name}' (use 'jmp far {name}' for external far jump)"
            ))
        }
        _ => Err(format!("line {line}: invalid jmp target")),
    }
}

fn lower_call<F>(
    inst: &ParsedInst,
    force_far: bool,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<LoweredItem, String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    expect_n_ops(inst, 1)?;
    let line = inst.line;
    let op = &inst.operands[0];

    // Direct far pointer `call 0xF000:0xFFF0` / `lcall $0xF000, $0xFFF0`
    if let Operand::FarPtr { seg, off } = op {
        let mut buf = Buf::default();
        emit_prefixes(&mut buf, &inst.prefixes, None, None, caps)?;
        buf.push(0x9A);
        buf.word(check_word_range(*off, line)?);
        buf.word(check_word_range(*seg, line)?);
        return Ok(LoweredItem::Fixed(buf));
    }

    // Indirect `call r/m16` or `call far m16:16`
    let indirect_op = match op {
        Operand::Indirect(inner) => Some(inner.as_ref()),
        Operand::Reg(_) | Operand::Mem(_) => Some(op),
        _ => None,
    };
    if let Some(target_op) = indirect_op {
        return encode_indirect_branch(
            inst,
            target_op,
            force_far,
            2,
            3,
            caps,
            defined_labels,
            public_set,
            sym_kind,
        );
    }

    // Direct label or external symbol
    let (expr, hint) = match op {
        Operand::Target { expr, hint } => (expr, *hint),
        Operand::Imm(expr, _) => (expr, JumpHint::Auto),
        _ => return Err(format!("line {line}: invalid operand for 'call'")),
    };
    let is_far = force_far || hint == JumpHint::Far;
    match expr {
        Expr::NumericLabel(num, forward) => {
            if is_far {
                return Err(format!("line {line}: cannot far-call local numeric label"));
            }
            Ok(LoweredItem::Branch {
                line,
                kind: BranchKind::CallNear,
                target: LabelRef::Numeric {
                    num: *num,
                    forward: *forward,
                },
            })
        }
        Expr::Sym {
            name,
            addend,
            hint: SymHint::Default,
        } => {
            if !is_far && *addend == 0 && defined_labels.contains(name) {
                return Ok(LoweredItem::Branch {
                    line,
                    kind: BranchKind::CallNear,
                    target: LabelRef::Named(name.clone()),
                });
            }
            if hint == JumpHint::Near {
                return Err(format!(
                    "line {line}: near call target '{name}' is not a local label"
                ));
            }
            if sym_kind(name) == Some(AsmRelocKind::Near16) {
                return Err(format!(
                    "line {line}: cannot directly call data symbol '{name}'"
                ));
            }
            let mut buf = Buf::default();
            emit_prefixes(&mut buf, &inst.prefixes, None, None, caps)?;
            buf.push(0x9A);
            buf.reloc_far32(name.clone(), check_addend_i16(*addend, line)?);
            Ok(LoweredItem::Fixed(buf))
        }
        _ => Err(format!("line {line}: invalid call target")),
    }
}

#[allow(clippy::too_many_arguments)]
fn encode_indirect_branch<F>(
    inst: &ParsedInst,
    op: &Operand,
    force_far: bool,
    near_ext: u8,
    far_ext: u8,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<LoweredItem, String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    let line = inst.line;
    let mut buf = Buf::default();
    match op {
        Operand::Reg(r) => {
            if force_far {
                return Err(format!(
                    "line {line}: far indirect '{}' requires a memory operand, not a register",
                    inst.mnemonic
                ));
            }
            let op_size = match r.kind {
                RegKind::Gp16 => Size::Word,
                RegKind::Gp32 => Size::Dword,
                _ => {
                    return Err(format!(
                        "line {line}: indirect '{}' requires a 16-bit (or 32-bit) register",
                        inst.mnemonic
                    ));
                }
            };
            check_size_match(op_size, inst.size_hint, line, &inst.mnemonic)?;
            emit_prefixes(&mut buf, &inst.prefixes, None, Some(op_size), caps)?;
            buf.push(0xFF);
            emit_modrm_reg(&mut buf, near_ext, r.code);
        }
        Operand::Mem(mem) => {
            if mem.size == Some(Size::Byte) || inst.size_hint == Some(Size::Byte) {
                return Err(format!(
                    "line {line}: indirect '{}' cannot use byte operand",
                    inst.mnemonic
                ));
            }
            let is_far = force_far || mem.is_far || mem.size == Some(Size::Dword);
            let op_size = if !is_far && inst.size_hint == Some(Size::Dword) {
                Some(Size::Dword)
            } else {
                None
            };
            emit_prefixes(&mut buf, &inst.prefixes, Some(mem), op_size, caps)?;
            buf.push(0xFF);
            emit_modrm_mem(
                &mut buf,
                if is_far { far_ext } else { near_ext },
                mem,
                line,
                defined_labels,
                public_set,
                sym_kind,
            )?;
        }
        _ => {
            return Err(format!(
                "line {line}: invalid indirect '{}' operand",
                inst.mnemonic
            ));
        }
    }
    Ok(LoweredItem::Fixed(buf))
}

fn encode_ret(buf: &mut Buf, inst: &ParsedInst, is_far: bool, caps: CpuCaps) -> Result<(), String> {
    let line = inst.line;
    emit_prefixes(buf, &inst.prefixes, None, None, caps)?;
    match inst.operands.as_slice() {
        [] => buf.push(if is_far { 0xCB } else { 0xC3 }),
        [Operand::Imm(e, _)] => {
            let v = e
                .as_const()
                .ok_or_else(|| format!("line {line}: ret operand must be constant"))?;
            buf.push(if is_far { 0xCA } else { 0xC2 });
            buf.word(check_u16_range(v, line, "ret stack pop count")?);
        }
        _ => {
            return Err(format!(
                "line {line}: invalid operands for '{}'",
                inst.mnemonic
            ));
        }
    }
    Ok(())
}

fn encode_int(buf: &mut Buf, inst: &ParsedInst, caps: CpuCaps) -> Result<(), String> {
    expect_n_ops(inst, 1)?;
    let line = inst.line;
    let Operand::Imm(e, _) = &inst.operands[0] else {
        return Err(format!(
            "line {line}: 'int' requires an 8-bit immediate interrupt vector"
        ));
    };
    let v = e
        .as_const()
        .ok_or_else(|| format!("line {line}: 'int' vector must be constant"))?;
    let vec = check_u8_range(v, line, "interrupt vector")?;
    emit_prefixes(buf, &inst.prefixes, None, None, caps)?;
    buf.emit(&[0xCD, vec]);
    Ok(())
}

fn encode_enter(buf: &mut Buf, inst: &ParsedInst, caps: CpuCaps) -> Result<(), String> {
    caps.require_286("enter")?;
    expect_n_ops(inst, 2)?;
    let line = inst.line;
    let (Operand::Imm(sz_e, _), Operand::Imm(lvl_e, _)) = (&inst.operands[0], &inst.operands[1])
    else {
        return Err(format!("line {line}: 'enter' requires imm16, imm8"));
    };
    let sz = sz_e
        .as_const()
        .ok_or_else(|| format!("line {line}: 'enter' size must be constant"))?;
    let lvl = lvl_e
        .as_const()
        .ok_or_else(|| format!("line {line}: 'enter' nesting level must be constant"))?;
    emit_prefixes(buf, &inst.prefixes, None, None, caps)?;
    buf.push(0xC8);
    buf.word(check_u16_range(sz, line, "enter frame size")?);
    buf.push(check_u8_range(lvl, line, "enter nesting level")?);
    Ok(())
}

fn encode_in(buf: &mut Buf, inst: &ParsedInst, caps: CpuCaps) -> Result<(), String> {
    expect_n_ops(inst, 2)?;
    let line = inst.line;
    let Operand::Reg(dst) = inst.operands[0] else {
        return Err(format!(
            "line {line}: 'in' destination must be AL, AX, or EAX"
        ));
    };
    let size = match (dst.kind, dst.code) {
        (RegKind::Gp8, 0) => Size::Byte,
        (RegKind::Gp16, 0) => Size::Word,
        (RegKind::Gp32, 0) => Size::Dword,
        _ => {
            return Err(format!(
                "line {line}: 'in' destination must be AL, AX, or EAX"
            ));
        }
    };
    if let Some(h) = inst.size_hint
        && h != size
    {
        return Err(format!(
            "line {line}: 'in' size suffix does not match accumulator"
        ));
    }
    emit_prefixes(buf, &inst.prefixes, None, Some(size), caps)?;
    match &inst.operands[1] {
        Operand::Reg(Reg {
            kind: RegKind::Gp16,
            code: 2,
        }) => {
            buf.push(if size == Size::Byte { 0xEC } else { 0xED });
        }
        Operand::Imm(e, _) => {
            let v = e
                .as_const()
                .ok_or_else(|| format!("line {line}: 'in' port must be constant or DX"))?;
            let port = check_u8_range(v, line, "'in' immediate port")?;
            buf.emit(&[if size == Size::Byte { 0xE4 } else { 0xE5 }, port]);
        }
        _ => return Err(format!("line {line}: 'in' port must be DX or imm8")),
    }
    Ok(())
}

fn encode_out(buf: &mut Buf, inst: &ParsedInst, caps: CpuCaps) -> Result<(), String> {
    expect_n_ops(inst, 2)?;
    let line = inst.line;
    let Operand::Reg(src) = inst.operands[1] else {
        return Err(format!("line {line}: 'out' value must be AL, AX, or EAX"));
    };
    let size = match (src.kind, src.code) {
        (RegKind::Gp8, 0) => Size::Byte,
        (RegKind::Gp16, 0) => Size::Word,
        (RegKind::Gp32, 0) => Size::Dword,
        _ => return Err(format!("line {line}: 'out' value must be AL, AX, or EAX")),
    };
    if let Some(h) = inst.size_hint
        && h != size
    {
        return Err(format!(
            "line {line}: 'out' size suffix does not match accumulator"
        ));
    }
    emit_prefixes(buf, &inst.prefixes, None, Some(size), caps)?;
    match &inst.operands[0] {
        Operand::Reg(Reg {
            kind: RegKind::Gp16,
            code: 2,
        }) => {
            buf.push(if size == Size::Byte { 0xEE } else { 0xEF });
        }
        Operand::Imm(e, _) => {
            let v = e
                .as_const()
                .ok_or_else(|| format!("line {line}: 'out' port must be constant or DX"))?;
            let port = check_u8_range(v, line, "'out' immediate port")?;
            buf.emit(&[if size == Size::Byte { 0xE6 } else { 0xE7 }, port]);
        }
        _ => return Err(format!("line {line}: 'out' port must be DX or imm8")),
    }
    Ok(())
}

fn check_size_match(a: Size, b: Option<Size>, line: usize, ctx: &str) -> Result<(), String> {
    if let Some(sb) = b
        && a != sb
    {
        return Err(format!("line {line}: operand size mismatch in '{ctx}'"));
    }
    Ok(())
}

fn resolve_mem_size(mem: &MemOp, inst: &ParsedInst, ctx: &str) -> Result<Size, String> {
    match (mem.size, inst.size_hint) {
        (Some(a), Some(b)) if a != b => Err(format!(
            "line {}: conflicting operand sizes in '{ctx}'",
            inst.line
        )),
        (Some(s), _) | (_, Some(s)) => Ok(s),
        (None, None) => Err(format!(
            "line {}: ambiguous operand size in '{ctx}' (specify byte ptr / word ptr / dword ptr or AT&T suffix)",
            inst.line
        )),
    }
}

fn is_direct_moffs16(mem: &MemOp) -> bool {
    matches!(mem.addr, AddrMode::Addr16 { rm: None, .. })
}

fn emit_moffs16<F>(
    buf: &mut Buf,
    mem: &MemOp,
    line: usize,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    let AddrMode::Addr16 {
        rm: None,
        disp,
        sym,
    } = &mem.addr
    else {
        unreachable!()
    };
    if let Some((name, hint)) = sym {
        let kind =
            resolve_16bit_reloc_kind(name, *hint, defined_labels, public_set, sym_kind, line)?;
        buf.reloc16(kind, name.clone(), check_addend_i16(*disp, line)?);
    } else {
        buf.word(check_word_range(*disp, line)?);
    }
    Ok(())
}

fn encode_mov<F>(
    buf: &mut Buf,
    inst: &ParsedInst,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    expect_n_ops(inst, 2)?;
    let line = inst.line;
    match (&inst.operands[0], &inst.operands[1]) {
        // Control register moves (386): `mov cr0, eax` / `mov eax, cr0`
        (Operand::Reg(dst), Operand::Reg(src))
            if dst.kind == RegKind::Ctrl || src.kind == RegKind::Ctrl =>
        {
            caps.require_386("control register move")?;
            check_size_match(Size::Dword, inst.size_hint, line, "mov")?;
            emit_prefixes(buf, &inst.prefixes, None, None, caps)?;
            if dst.kind == RegKind::Ctrl && src.kind == RegKind::Gp32 {
                buf.emit(&[0x0F, 0x22]);
                emit_modrm_reg(buf, dst.code, src.code);
            } else if src.kind == RegKind::Ctrl && dst.kind == RegKind::Gp32 {
                buf.emit(&[0x0F, 0x20]);
                emit_modrm_reg(buf, src.code, dst.code);
            } else {
                return Err(format!(
                    "line {line}: control register mov requires 32-bit GPR"
                ));
            }
        }

        // Segment register destination: `mov sreg, r/m16` (`8E /r`)
        (
            Operand::Reg(Reg {
                kind: RegKind::Seg,
                code: sreg,
            }),
            src,
        ) => {
            if *sreg == 1 {
                return Err(format!("line {line}: cannot mov into CS"));
            }
            check_size_match(Size::Word, inst.size_hint, line, "mov")?;
            match src {
                Operand::Reg(r) if r.kind == RegKind::Gp16 => {
                    emit_prefixes(buf, &inst.prefixes, None, None, caps)?;
                    buf.push(0x8E);
                    emit_modrm_reg(buf, *sreg, r.code);
                }
                Operand::Mem(mem) => {
                    check_size_match(Size::Word, mem.size, line, "mov")?;
                    emit_prefixes(buf, &inst.prefixes, Some(mem), None, caps)?;
                    buf.push(0x8E);
                    emit_modrm_mem(buf, *sreg, mem, line, defined_labels, public_set, sym_kind)?;
                }
                Operand::Imm(_, _) => {
                    return Err(format!(
                        "line {line}: cannot mov immediate directly into segment register"
                    ));
                }
                _ => {
                    return Err(format!(
                        "line {line}: mov to segment register requires r/m16"
                    ));
                }
            }
        }

        // Segment register source: `mov r/m16, sreg` (`8C /r`)
        (
            dst,
            Operand::Reg(Reg {
                kind: RegKind::Seg,
                code: sreg,
            }),
        ) => {
            check_size_match(Size::Word, inst.size_hint, line, "mov")?;
            match dst {
                Operand::Reg(r) if r.kind == RegKind::Gp16 => {
                    emit_prefixes(buf, &inst.prefixes, None, None, caps)?;
                    buf.push(0x8C);
                    emit_modrm_reg(buf, *sreg, r.code);
                }
                Operand::Mem(mem) => {
                    check_size_match(Size::Word, mem.size, line, "mov")?;
                    emit_prefixes(buf, &inst.prefixes, Some(mem), None, caps)?;
                    buf.push(0x8C);
                    emit_modrm_mem(buf, *sreg, mem, line, defined_labels, public_set, sym_kind)?;
                }
                _ => {
                    return Err(format!(
                        "line {line}: mov from segment register requires r/m16"
                    ));
                }
            }
        }

        // Reg <- Reg
        (Operand::Reg(dst), Operand::Reg(src)) => {
            let sz = dst
                .gp_size()
                .ok_or_else(|| format!("line {line}: invalid mov dst"))?;
            let src_sz = src
                .gp_size()
                .ok_or_else(|| format!("line {line}: invalid mov src"))?;
            if sz != src_sz {
                return Err(format!("line {line}: operand size mismatch in 'mov'"));
            }
            check_size_match(sz, inst.size_hint, line, "mov")?;
            emit_prefixes(buf, &inst.prefixes, None, Some(sz), caps)?;
            buf.push(if sz == Size::Byte { 0x88 } else { 0x89 });
            emit_modrm_reg(buf, src.code, dst.code);
        }

        // Reg <- Mem
        (Operand::Reg(dst), Operand::Mem(mem)) => {
            let sz = dst
                .gp_size()
                .ok_or_else(|| format!("line {line}: invalid mov dst"))?;
            check_size_match(sz, mem.size, line, "mov")?;
            check_size_match(sz, inst.size_hint, line, "mov")?;
            emit_prefixes(buf, &inst.prefixes, Some(mem), Some(sz), caps)?;
            if dst.code == 0 && is_direct_moffs16(mem) {
                buf.push(if sz == Size::Byte { 0xA0 } else { 0xA1 });
                emit_moffs16(buf, mem, line, defined_labels, public_set, sym_kind)?;
            } else {
                buf.push(if sz == Size::Byte { 0x8A } else { 0x8B });
                emit_modrm_mem(
                    buf,
                    dst.code,
                    mem,
                    line,
                    defined_labels,
                    public_set,
                    sym_kind,
                )?;
            }
        }

        // Mem <- Reg
        (Operand::Mem(mem), Operand::Reg(src)) => {
            let sz = src
                .gp_size()
                .ok_or_else(|| format!("line {line}: invalid mov src"))?;
            check_size_match(sz, mem.size, line, "mov")?;
            check_size_match(sz, inst.size_hint, line, "mov")?;
            emit_prefixes(buf, &inst.prefixes, Some(mem), Some(sz), caps)?;
            if src.code == 0 && is_direct_moffs16(mem) {
                buf.push(if sz == Size::Byte { 0xA2 } else { 0xA3 });
                emit_moffs16(buf, mem, line, defined_labels, public_set, sym_kind)?;
            } else {
                buf.push(if sz == Size::Byte { 0x88 } else { 0x89 });
                emit_modrm_mem(
                    buf,
                    src.code,
                    mem,
                    line,
                    defined_labels,
                    public_set,
                    sym_kind,
                )?;
            }
        }

        // Reg <- Imm
        (Operand::Reg(dst), Operand::Imm(expr, imm_sz)) => {
            let sz = dst
                .gp_size()
                .ok_or_else(|| format!("line {line}: invalid mov dst"))?;
            check_size_match(sz, inst.size_hint, line, "mov")?;
            check_size_match(sz, *imm_sz, line, "mov")?;
            emit_prefixes(buf, &inst.prefixes, None, Some(sz), caps)?;
            buf.push((if sz == Size::Byte { 0xB0 } else { 0xB8 }) | dst.code);
            emit_imm(buf, expr, sz, line, defined_labels, public_set, sym_kind)?;
        }

        // Mem <- Imm
        (Operand::Mem(mem), Operand::Imm(expr, imm_sz)) => {
            let sz = resolve_mem_size(mem, inst, "mov")?;
            check_size_match(sz, *imm_sz, line, "mov")?;
            emit_prefixes(buf, &inst.prefixes, Some(mem), Some(sz), caps)?;
            buf.push(if sz == Size::Byte { 0xC6 } else { 0xC7 });
            emit_modrm_mem(buf, 0, mem, line, defined_labels, public_set, sym_kind)?;
            emit_imm(buf, expr, sz, line, defined_labels, public_set, sym_kind)?;
        }

        _ => return Err(format!("line {line}: invalid operands for 'mov'")),
    }
    Ok(())
}

fn encode_xchg<F>(
    buf: &mut Buf,
    inst: &ParsedInst,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    expect_n_ops(inst, 2)?;
    let line = inst.line;
    match (&inst.operands[0], &inst.operands[1]) {
        (Operand::Reg(a), Operand::Reg(b)) => {
            let sz = a
                .gp_size()
                .ok_or_else(|| format!("line {line}: invalid xchg operand"))?;
            let sz_b = b
                .gp_size()
                .ok_or_else(|| format!("line {line}: invalid xchg operand"))?;
            if sz != sz_b {
                return Err(format!("line {line}: operand size mismatch in 'xchg'"));
            }
            check_size_match(sz, inst.size_hint, line, "xchg")?;
            emit_prefixes(buf, &inst.prefixes, None, Some(sz), caps)?;
            if sz != Size::Byte && (a.code == 0 || b.code == 0) {
                let other = if a.code == 0 { b.code } else { a.code };
                buf.push(0x90 | other);
            } else {
                buf.push(if sz == Size::Byte { 0x86 } else { 0x87 });
                emit_modrm_reg(buf, b.code, a.code);
            }
        }
        (Operand::Reg(r), Operand::Mem(mem)) | (Operand::Mem(mem), Operand::Reg(r)) => {
            let sz = r
                .gp_size()
                .ok_or_else(|| format!("line {line}: invalid xchg operand"))?;
            check_size_match(sz, mem.size, line, "xchg")?;
            check_size_match(sz, inst.size_hint, line, "xchg")?;
            emit_prefixes(buf, &inst.prefixes, Some(mem), Some(sz), caps)?;
            buf.push(if sz == Size::Byte { 0x86 } else { 0x87 });
            emit_modrm_mem(buf, r.code, mem, line, defined_labels, public_set, sym_kind)?;
        }
        _ => return Err(format!("line {line}: invalid operands for 'xchg'")),
    }
    Ok(())
}

fn encode_lea<F>(
    buf: &mut Buf,
    inst: &ParsedInst,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    expect_n_ops(inst, 2)?;
    let line = inst.line;
    let (Operand::Reg(dst), Operand::Mem(mem)) = (&inst.operands[0], &inst.operands[1]) else {
        return Err(format!("line {line}: 'lea' requires register, memory"));
    };
    let sz = match dst.kind {
        RegKind::Gp16 => Size::Word,
        RegKind::Gp32 => Size::Dword,
        _ => {
            return Err(format!(
                "line {line}: 'lea' destination must be 16-bit or 32-bit register"
            ));
        }
    };
    check_size_match(sz, inst.size_hint, line, "lea")?;
    emit_prefixes(buf, &inst.prefixes, Some(mem), Some(sz), caps)?;
    buf.push(0x8D);
    emit_modrm_mem(
        buf,
        dst.code,
        mem,
        line,
        defined_labels,
        public_set,
        sym_kind,
    )?;
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn encode_far_ptr_load<F>(
    buf: &mut Buf,
    inst: &ParsedInst,
    opcodes: &[u8],
    need_386: bool,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    if need_386 {
        caps.require_386(&inst.mnemonic)?;
    }
    expect_n_ops(inst, 2)?;
    let line = inst.line;
    let (Operand::Reg(dst), Operand::Mem(mem)) = (&inst.operands[0], &inst.operands[1]) else {
        return Err(format!(
            "line {line}: '{}' requires register, memory",
            inst.mnemonic
        ));
    };
    let sz = match dst.kind {
        RegKind::Gp16 => Size::Word,
        RegKind::Gp32 => Size::Dword,
        _ => {
            return Err(format!(
                "line {line}: '{}' destination must be 16-bit or 32-bit register",
                inst.mnemonic
            ));
        }
    };
    check_size_match(sz, inst.size_hint, line, &inst.mnemonic)?;
    emit_prefixes(buf, &inst.prefixes, Some(mem), Some(sz), caps)?;
    buf.emit(opcodes);
    emit_modrm_mem(
        buf,
        dst.code,
        mem,
        line,
        defined_labels,
        public_set,
        sym_kind,
    )?;
    Ok(())
}

fn encode_push<F>(
    buf: &mut Buf,
    inst: &ParsedInst,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    expect_n_ops(inst, 1)?;
    let line = inst.line;
    match &inst.operands[0] {
        Operand::Reg(r) => match r.kind {
            RegKind::Gp16 => {
                check_size_match(Size::Word, inst.size_hint, line, "push")?;
                emit_prefixes(buf, &inst.prefixes, None, Some(Size::Word), caps)?;
                buf.push(0x50 | r.code);
            }
            RegKind::Gp32 => {
                check_size_match(Size::Dword, inst.size_hint, line, "push")?;
                emit_prefixes(buf, &inst.prefixes, None, Some(Size::Dword), caps)?;
                buf.push(0x50 | r.code);
            }
            RegKind::Seg => {
                let sz = match inst.size_hint {
                    None | Some(Size::Word) => Size::Word,
                    Some(Size::Dword) => Size::Dword,
                    Some(Size::Byte) => {
                        return Err(format!("line {line}: cannot push segment register as byte"));
                    }
                };
                emit_prefixes(buf, &inst.prefixes, None, Some(sz), caps)?;
                match r.code {
                    0 => buf.push(0x06),
                    1 => buf.push(0x0E),
                    2 => buf.push(0x16),
                    3 => buf.push(0x1E),
                    4 => buf.emit(&[0x0F, 0xA0]),
                    5 => buf.emit(&[0x0F, 0xA8]),
                    _ => unreachable!(),
                }
            }
            _ => {
                return Err(format!(
                    "line {line}: cannot push 8-bit or control register"
                ));
            }
        },
        Operand::Mem(mem) => {
            let sz = match (mem.size, inst.size_hint) {
                (Some(a), Some(b)) if a != b => {
                    return Err(format!("line {line}: conflicting operand sizes in 'push'"));
                }
                (Some(s), _) | (_, Some(s)) => s,
                (None, None) => Size::Word,
            };
            if sz == Size::Byte {
                return Err(format!("line {line}: cannot push byte memory operand"));
            }
            emit_prefixes(buf, &inst.prefixes, Some(mem), Some(sz), caps)?;
            buf.push(0xFF);
            emit_modrm_mem(buf, 6, mem, line, defined_labels, public_set, sym_kind)?;
        }
        Operand::Imm(expr, imm_sz) => {
            caps.require_186("push immediate")?;
            if inst.size_hint == Some(Size::Byte) {
                return Err(format!(
                    "line {line}: push immediate must be 16-bit or 32-bit"
                ));
            }
            let sz = match (*imm_sz, inst.size_hint) {
                (Some(Size::Byte), Some(Size::Dword)) => Size::Dword,
                (Some(Size::Byte), None | Some(Size::Word)) => Size::Word,
                (Some(a), Some(b)) if a != b => {
                    return Err(format!("line {line}: conflicting operand sizes in 'push'"));
                }
                (Some(s), _) | (_, Some(s)) => s,
                (None, None) => Size::Word,
            };
            emit_prefixes(buf, &inst.prefixes, None, Some(sz), caps)?;
            if *imm_sz == Some(Size::Byte) {
                let v = expr.as_const().ok_or_else(|| {
                    format!("line {line}: 'push byte' requires constant immediate")
                })?;
                let b = i8::try_from(v).map_err(|_| {
                    format!("line {line}: 'push byte' immediate {v} out of signed i8 range")
                })?;
                buf.emit(&[0x6A, b as u8]);
                return Ok(());
            }
            if let Some(v) = expr.as_const()
                && let Some(b) = fits_sign_ext_i8(v, sz, line)?
            {
                buf.emit(&[0x6A, b]);
                return Ok(());
            }
            buf.push(0x68);
            emit_imm(buf, expr, sz, line, defined_labels, public_set, sym_kind)?;
        }
        _ => return Err(format!("line {line}: invalid operand for 'push'")),
    }
    Ok(())
}

fn encode_pop<F>(
    buf: &mut Buf,
    inst: &ParsedInst,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    expect_n_ops(inst, 1)?;
    let line = inst.line;
    match &inst.operands[0] {
        Operand::Reg(r) => match r.kind {
            RegKind::Gp16 => {
                check_size_match(Size::Word, inst.size_hint, line, "pop")?;
                emit_prefixes(buf, &inst.prefixes, None, Some(Size::Word), caps)?;
                buf.push(0x58 | r.code);
            }
            RegKind::Gp32 => {
                check_size_match(Size::Dword, inst.size_hint, line, "pop")?;
                emit_prefixes(buf, &inst.prefixes, None, Some(Size::Dword), caps)?;
                buf.push(0x58 | r.code);
            }
            RegKind::Seg => {
                if r.code == 1 {
                    return Err(format!("line {line}: 'pop cs' is illegal"));
                }
                let sz = match inst.size_hint {
                    None | Some(Size::Word) => Size::Word,
                    Some(Size::Dword) => Size::Dword,
                    Some(Size::Byte) => {
                        return Err(format!("line {line}: cannot pop segment register as byte"));
                    }
                };
                emit_prefixes(buf, &inst.prefixes, None, Some(sz), caps)?;
                match r.code {
                    0 => buf.push(0x07),
                    2 => buf.push(0x17),
                    3 => buf.push(0x1F),
                    4 => buf.emit(&[0x0F, 0xA1]),
                    5 => buf.emit(&[0x0F, 0xA9]),
                    _ => unreachable!(),
                }
            }
            _ => return Err(format!("line {line}: cannot pop 8-bit or control register")),
        },
        Operand::Mem(mem) => {
            let sz = match (mem.size, inst.size_hint) {
                (Some(a), Some(b)) if a != b => {
                    return Err(format!("line {line}: conflicting operand sizes in 'pop'"));
                }
                (Some(s), _) | (_, Some(s)) => s,
                (None, None) => Size::Word,
            };
            if sz == Size::Byte {
                return Err(format!("line {line}: cannot pop byte memory operand"));
            }
            emit_prefixes(buf, &inst.prefixes, Some(mem), Some(sz), caps)?;
            buf.push(0x8F);
            emit_modrm_mem(buf, 0, mem, line, defined_labels, public_set, sym_kind)?;
        }
        _ => return Err(format!("line {line}: invalid operand for 'pop'")),
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn encode_movzx_movsx<F>(
    buf: &mut Buf,
    inst: &ParsedInst,
    signed: bool,
    forced_src: Option<Size>,
    forced_dst: Option<Size>,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    let name = if signed { "movsx" } else { "movzx" };
    caps.require_386(name)?;
    expect_n_ops(inst, 2)?;
    let line = inst.line;

    let Operand::Reg(dst) = inst.operands[0] else {
        return Err(format!(
            "line {line}: '{name}' destination must be a 16-bit or 32-bit register"
        ));
    };
    let dst_sz = match dst.kind {
        RegKind::Gp16 => Size::Word,
        RegKind::Gp32 => Size::Dword,
        _ => {
            return Err(format!(
                "line {line}: '{name}' destination must be 16-bit or 32-bit register"
            ));
        }
    };
    check_size_match(dst_sz, forced_dst, line, name)?;

    let (src_sz, mem_opt, rm) = match &inst.operands[1] {
        Operand::Reg(r) => {
            let sz = r
                .gp_size()
                .ok_or_else(|| format!("line {line}: invalid '{name}' source"))?;
            check_size_match(sz, forced_src, line, name)?;
            (sz, None, RmOp::Reg(*r))
        }
        Operand::Mem(mem) => {
            let sz = match (mem.size, forced_src) {
                (Some(a), Some(b)) if a != b => {
                    return Err(format!("line {line}: conflicting source size in '{name}'"));
                }
                (Some(s), _) | (_, Some(s)) => s,
                (None, None) => {
                    return Err(format!(
                        "line {line}: ambiguous memory source size in '{name}' (use byte ptr or word ptr)"
                    ));
                }
            };
            (sz, Some(mem), RmOp::Mem(mem))
        }
        _ => return Err(format!("line {line}: invalid source operand for '{name}'")),
    };

    let op2 = match (signed, src_sz, dst_sz) {
        (false, Size::Byte, Size::Word) | (false, Size::Byte, Size::Dword) => 0xB6u8,
        (false, Size::Word, Size::Dword) => 0xB7u8,
        (true, Size::Byte, Size::Word) | (true, Size::Byte, Size::Dword) => 0xBEu8,
        (true, Size::Word, Size::Dword) => 0xBFu8,
        _ => {
            return Err(format!(
                "line {line}: '{name}' requires source narrower than destination"
            ));
        }
    };

    emit_prefixes(buf, &inst.prefixes, mem_opt, Some(dst_sz), caps)?;
    buf.emit(&[0x0F, op2]);
    emit_modrm_rm(
        buf,
        dst.code,
        rm,
        line,
        defined_labels,
        public_set,
        sym_kind,
    )?;
    Ok(())
}

fn encode_alu<F>(
    buf: &mut Buf,
    inst: &ParsedInst,
    alu_op: u8, // 0=add, 1=or, 2=adc, 3=sbb, 4=and, 5=sub, 6=xor, 7=cmp
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    expect_n_ops(inst, 2)?;
    let line = inst.line;
    let base = alu_op << 3;
    match (&inst.operands[0], &inst.operands[1]) {
        (Operand::Reg(dst), Operand::Reg(src)) => {
            let sz = dst
                .gp_size()
                .ok_or_else(|| format!("line {line}: invalid ALU reg"))?;
            let src_sz = src
                .gp_size()
                .ok_or_else(|| format!("line {line}: invalid ALU reg"))?;
            if sz != src_sz {
                return Err(format!(
                    "line {line}: operand size mismatch in '{}'",
                    inst.mnemonic
                ));
            }
            check_size_match(sz, inst.size_hint, line, &inst.mnemonic)?;
            emit_prefixes(buf, &inst.prefixes, None, Some(sz), caps)?;
            buf.push(base | if sz == Size::Byte { 0 } else { 1 });
            emit_modrm_reg(buf, src.code, dst.code);
        }
        (Operand::Reg(dst), Operand::Mem(mem)) => {
            let sz = dst
                .gp_size()
                .ok_or_else(|| format!("line {line}: invalid ALU reg"))?;
            check_size_match(sz, mem.size, line, &inst.mnemonic)?;
            check_size_match(sz, inst.size_hint, line, &inst.mnemonic)?;
            emit_prefixes(buf, &inst.prefixes, Some(mem), Some(sz), caps)?;
            buf.push(base | if sz == Size::Byte { 2 } else { 3 });
            emit_modrm_mem(
                buf,
                dst.code,
                mem,
                line,
                defined_labels,
                public_set,
                sym_kind,
            )?;
        }
        (Operand::Mem(mem), Operand::Reg(src)) => {
            let sz = src
                .gp_size()
                .ok_or_else(|| format!("line {line}: invalid ALU reg"))?;
            check_size_match(sz, mem.size, line, &inst.mnemonic)?;
            check_size_match(sz, inst.size_hint, line, &inst.mnemonic)?;
            emit_prefixes(buf, &inst.prefixes, Some(mem), Some(sz), caps)?;
            buf.push(base | if sz == Size::Byte { 0 } else { 1 });
            emit_modrm_mem(
                buf,
                src.code,
                mem,
                line,
                defined_labels,
                public_set,
                sym_kind,
            )?;
        }
        (Operand::Reg(dst), Operand::Imm(expr, imm_sz)) => {
            let sz = dst
                .gp_size()
                .ok_or_else(|| format!("line {line}: invalid ALU reg"))?;
            check_size_match(sz, inst.size_hint, line, &inst.mnemonic)?;
            if *imm_sz != Some(Size::Byte) {
                check_size_match(sz, *imm_sz, line, &inst.mnemonic)?;
            }
            emit_prefixes(buf, &inst.prefixes, None, Some(sz), caps)?;
            if sz == Size::Byte {
                if dst.code == 0 {
                    buf.push(base | 4);
                    emit_imm(
                        buf,
                        expr,
                        Size::Byte,
                        line,
                        defined_labels,
                        public_set,
                        sym_kind,
                    )?;
                } else {
                    buf.push(0x80);
                    emit_modrm_reg(buf, alu_op, dst.code);
                    emit_imm(
                        buf,
                        expr,
                        Size::Byte,
                        line,
                        defined_labels,
                        public_set,
                        sym_kind,
                    )?;
                }
            } else if let Some(v) = expr.as_const() {
                if let Some(b) = fits_sign_ext_i8(v, sz, line)? {
                    buf.push(0x83);
                    emit_modrm_reg(buf, alu_op, dst.code);
                    buf.push(b);
                } else if *imm_sz == Some(Size::Byte) {
                    return Err(format!(
                        "line {line}: 'byte' immediate {v} out of signed i8 range in '{}'",
                        inst.mnemonic
                    ));
                } else if dst.code == 0 {
                    buf.push(base | 5);
                    emit_imm(buf, expr, sz, line, defined_labels, public_set, sym_kind)?;
                } else {
                    buf.push(0x81);
                    emit_modrm_reg(buf, alu_op, dst.code);
                    emit_imm(buf, expr, sz, line, defined_labels, public_set, sym_kind)?;
                }
            } else if dst.code == 0 {
                buf.push(base | 5);
                emit_imm(buf, expr, sz, line, defined_labels, public_set, sym_kind)?;
            } else {
                buf.push(0x81);
                emit_modrm_reg(buf, alu_op, dst.code);
                emit_imm(buf, expr, sz, line, defined_labels, public_set, sym_kind)?;
            }
        }
        (Operand::Mem(mem), Operand::Imm(expr, imm_sz)) => {
            let sz = resolve_mem_size(mem, inst, &inst.mnemonic)?;
            if *imm_sz != Some(Size::Byte) {
                check_size_match(sz, *imm_sz, line, &inst.mnemonic)?;
            }
            emit_prefixes(buf, &inst.prefixes, Some(mem), Some(sz), caps)?;
            if sz == Size::Byte {
                buf.push(0x80);
                emit_modrm_mem(buf, alu_op, mem, line, defined_labels, public_set, sym_kind)?;
                emit_imm(
                    buf,
                    expr,
                    Size::Byte,
                    line,
                    defined_labels,
                    public_set,
                    sym_kind,
                )?;
            } else if let Some(v) = expr.as_const() {
                if let Some(b) = fits_sign_ext_i8(v, sz, line)? {
                    buf.push(0x83);
                    emit_modrm_mem(buf, alu_op, mem, line, defined_labels, public_set, sym_kind)?;
                    buf.push(b);
                } else if *imm_sz == Some(Size::Byte) {
                    return Err(format!(
                        "line {line}: 'byte' immediate {v} out of signed i8 range in '{}'",
                        inst.mnemonic
                    ));
                } else {
                    buf.push(0x81);
                    emit_modrm_mem(buf, alu_op, mem, line, defined_labels, public_set, sym_kind)?;
                    emit_imm(buf, expr, sz, line, defined_labels, public_set, sym_kind)?;
                }
            } else {
                buf.push(0x81);
                emit_modrm_mem(buf, alu_op, mem, line, defined_labels, public_set, sym_kind)?;
                emit_imm(buf, expr, sz, line, defined_labels, public_set, sym_kind)?;
            }
        }
        _ => {
            return Err(format!(
                "line {line}: invalid operands for '{}'",
                inst.mnemonic
            ));
        }
    }
    Ok(())
}

fn encode_test<F>(
    buf: &mut Buf,
    inst: &ParsedInst,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    expect_n_ops(inst, 2)?;
    let line = inst.line;
    match (&inst.operands[0], &inst.operands[1]) {
        (Operand::Reg(dst), Operand::Reg(src)) => {
            let sz = dst
                .gp_size()
                .ok_or_else(|| format!("line {line}: invalid test reg"))?;
            let src_sz = src
                .gp_size()
                .ok_or_else(|| format!("line {line}: invalid test reg"))?;
            if sz != src_sz {
                return Err(format!("line {line}: operand size mismatch in 'test'"));
            }
            check_size_match(sz, inst.size_hint, line, "test")?;
            emit_prefixes(buf, &inst.prefixes, None, Some(sz), caps)?;
            buf.push(if sz == Size::Byte { 0x84 } else { 0x85 });
            emit_modrm_reg(buf, src.code, dst.code);
        }
        (Operand::Mem(mem), Operand::Reg(r)) | (Operand::Reg(r), Operand::Mem(mem)) => {
            let sz = r
                .gp_size()
                .ok_or_else(|| format!("line {line}: invalid test reg"))?;
            check_size_match(sz, mem.size, line, "test")?;
            check_size_match(sz, inst.size_hint, line, "test")?;
            emit_prefixes(buf, &inst.prefixes, Some(mem), Some(sz), caps)?;
            buf.push(if sz == Size::Byte { 0x84 } else { 0x85 });
            emit_modrm_mem(buf, r.code, mem, line, defined_labels, public_set, sym_kind)?;
        }
        (Operand::Reg(dst), Operand::Imm(expr, imm_sz)) => {
            let sz = dst
                .gp_size()
                .ok_or_else(|| format!("line {line}: invalid test reg"))?;
            check_size_match(sz, inst.size_hint, line, "test")?;
            check_size_match(sz, *imm_sz, line, "test")?;
            emit_prefixes(buf, &inst.prefixes, None, Some(sz), caps)?;
            if dst.code == 0 {
                buf.push(if sz == Size::Byte { 0xA8 } else { 0xA9 });
            } else {
                buf.push(if sz == Size::Byte { 0xF6 } else { 0xF7 });
                emit_modrm_reg(buf, 0, dst.code);
            }
            emit_imm(buf, expr, sz, line, defined_labels, public_set, sym_kind)?;
        }
        (Operand::Mem(mem), Operand::Imm(expr, imm_sz)) => {
            let sz = resolve_mem_size(mem, inst, "test")?;
            check_size_match(sz, *imm_sz, line, "test")?;
            emit_prefixes(buf, &inst.prefixes, Some(mem), Some(sz), caps)?;
            buf.push(if sz == Size::Byte { 0xF6 } else { 0xF7 });
            emit_modrm_mem(buf, 0, mem, line, defined_labels, public_set, sym_kind)?;
            emit_imm(buf, expr, sz, line, defined_labels, public_set, sym_kind)?;
        }
        _ => return Err(format!("line {line}: invalid operands for 'test'")),
    }
    Ok(())
}

fn encode_inc_dec<F>(
    buf: &mut Buf,
    inst: &ParsedInst,
    is_dec: bool,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    expect_n_ops(inst, 1)?;
    let line = inst.line;
    let ext = if is_dec { 1 } else { 0 };
    match &inst.operands[0] {
        Operand::Reg(r) => {
            let sz = r
                .gp_size()
                .ok_or_else(|| format!("line {line}: invalid inc/dec reg"))?;
            check_size_match(sz, inst.size_hint, line, &inst.mnemonic)?;
            emit_prefixes(buf, &inst.prefixes, None, Some(sz), caps)?;
            if sz == Size::Byte {
                buf.push(0xFE);
                emit_modrm_reg(buf, ext, r.code);
            } else {
                buf.push((if is_dec { 0x48 } else { 0x40 }) | r.code);
            }
        }
        Operand::Mem(mem) => {
            let sz = resolve_mem_size(mem, inst, &inst.mnemonic)?;
            emit_prefixes(buf, &inst.prefixes, Some(mem), Some(sz), caps)?;
            buf.push(if sz == Size::Byte { 0xFE } else { 0xFF });
            emit_modrm_mem(buf, ext, mem, line, defined_labels, public_set, sym_kind)?;
        }
        _ => {
            return Err(format!(
                "line {line}: invalid operand for '{}'",
                inst.mnemonic
            ));
        }
    }
    Ok(())
}

fn encode_unary_grp3<F>(
    buf: &mut Buf,
    inst: &ParsedInst,
    ext: u8, // 2=not, 3=neg, 4=mul, 5=imul, 6=div, 7=idiv
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    expect_n_ops(inst, 1)?;
    let line = inst.line;
    match &inst.operands[0] {
        Operand::Reg(r) => {
            let sz = r
                .gp_size()
                .ok_or_else(|| format!("line {line}: invalid operand"))?;
            check_size_match(sz, inst.size_hint, line, &inst.mnemonic)?;
            emit_prefixes(buf, &inst.prefixes, None, Some(sz), caps)?;
            buf.push(if sz == Size::Byte { 0xF6 } else { 0xF7 });
            emit_modrm_reg(buf, ext, r.code);
        }
        Operand::Mem(mem) => {
            let sz = resolve_mem_size(mem, inst, &inst.mnemonic)?;
            emit_prefixes(buf, &inst.prefixes, Some(mem), Some(sz), caps)?;
            buf.push(if sz == Size::Byte { 0xF6 } else { 0xF7 });
            emit_modrm_mem(buf, ext, mem, line, defined_labels, public_set, sym_kind)?;
        }
        _ => {
            return Err(format!(
                "line {line}: invalid operand for '{}'",
                inst.mnemonic
            ));
        }
    }
    Ok(())
}

fn encode_imul<F>(
    buf: &mut Buf,
    inst: &ParsedInst,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    let line = inst.line;
    match inst.operands.as_slice() {
        // 1-operand 8086 form: `imul r/m` (`F6 /5`, `F7 /5`)
        [_] => encode_unary_grp3(buf, inst, 5, caps, defined_labels, public_set, sym_kind),

        // 2-operand forms:
        // - `imul r16/32, imm` (186+, shorthand for `imul r, r, imm`)
        // - `imul r16/32, r/m16/32` (386+, `0F AF /r`)
        [Operand::Reg(dst), Operand::Imm(expr, imm_sz)] => {
            caps.require_186("imul reg, imm")?;
            let sz = match dst.kind {
                RegKind::Gp16 => Size::Word,
                RegKind::Gp32 => Size::Dword,
                _ => {
                    return Err(format!(
                        "line {line}: 2-op imul requires 16-bit or 32-bit dest"
                    ));
                }
            };
            check_size_match(sz, inst.size_hint, line, "imul")?;
            emit_imul_imm(
                buf,
                inst,
                *dst,
                RmOp::Reg(*dst),
                None,
                expr,
                *imm_sz,
                sz,
                caps,
                defined_labels,
                public_set,
                sym_kind,
            )
        }
        [Operand::Reg(dst), src] => {
            caps.require_386("2-operand imul reg, r/m")?;
            let sz = match dst.kind {
                RegKind::Gp16 => Size::Word,
                RegKind::Gp32 => Size::Dword,
                _ => {
                    return Err(format!(
                        "line {line}: 2-op imul requires 16-bit or 32-bit dest"
                    ));
                }
            };
            check_size_match(sz, inst.size_hint, line, "imul")?;
            let (mem_opt, rm) = match src {
                Operand::Reg(r) => {
                    let r_sz = r.gp_size().ok_or_else(|| {
                        format!("line {line}: invalid register operand for 'imul'")
                    })?;
                    if r_sz != sz {
                        return Err(format!("line {line}: operand size mismatch in 'imul'"));
                    }
                    (None, RmOp::Reg(*r))
                }
                Operand::Mem(m) => {
                    check_size_match(sz, m.size, line, "imul")?;
                    (Some(m), RmOp::Mem(m))
                }
                _ => return Err(format!("line {line}: invalid operands for 'imul'")),
            };
            emit_prefixes(buf, &inst.prefixes, mem_opt, Some(sz), caps)?;
            buf.emit(&[0x0F, 0xAF]);
            emit_modrm_rm(
                buf,
                dst.code,
                rm,
                line,
                defined_labels,
                public_set,
                sym_kind,
            )
        }

        // 3-operand 186+ form: `imul r16/32, r/m16/32, imm` (`6B /r ib` / `69 /r iw`)
        [Operand::Reg(dst), src, Operand::Imm(expr, imm_sz)] => {
            caps.require_186("3-operand imul")?;
            let sz = match dst.kind {
                RegKind::Gp16 => Size::Word,
                RegKind::Gp32 => Size::Dword,
                _ => {
                    return Err(format!(
                        "line {line}: 3-op imul requires 16-bit or 32-bit dest"
                    ));
                }
            };
            check_size_match(sz, inst.size_hint, line, "imul")?;
            let (mem_opt, rm) = match src {
                Operand::Reg(r) => {
                    let r_sz = r.gp_size().ok_or_else(|| {
                        format!("line {line}: invalid register operand for 'imul'")
                    })?;
                    if r_sz != sz {
                        return Err(format!("line {line}: operand size mismatch in 'imul'"));
                    }
                    (None, RmOp::Reg(*r))
                }
                Operand::Mem(m) => {
                    check_size_match(sz, m.size, line, "imul")?;
                    (Some(m), RmOp::Mem(m))
                }
                _ => {
                    return Err(format!(
                        "line {line}: invalid source operand for 3-op 'imul'"
                    ));
                }
            };
            emit_imul_imm(
                buf,
                inst,
                *dst,
                rm,
                mem_opt,
                expr,
                *imm_sz,
                sz,
                caps,
                defined_labels,
                public_set,
                sym_kind,
            )
        }

        _ => Err(format!("line {line}: invalid operands for 'imul'")),
    }
}

#[allow(clippy::too_many_arguments)]
fn emit_imul_imm<F>(
    buf: &mut Buf,
    inst: &ParsedInst,
    dst: Reg,
    rm: RmOp<'_>,
    mem_opt: Option<&MemOp>,
    expr: &Expr,
    imm_sz: Option<Size>,
    sz: Size,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    let line = inst.line;
    if imm_sz != Some(Size::Byte) {
        check_size_match(sz, imm_sz, line, "imul")?;
    }
    emit_prefixes(buf, &inst.prefixes, mem_opt, Some(sz), caps)?;
    if let Some(v) = expr.as_const() {
        if let Some(b) = fits_sign_ext_i8(v, sz, line)? {
            buf.push(0x6B);
            emit_modrm_rm(
                buf,
                dst.code,
                rm,
                line,
                defined_labels,
                public_set,
                sym_kind,
            )?;
            buf.push(b);
            return Ok(());
        }
        if imm_sz == Some(Size::Byte) {
            return Err(format!(
                "line {line}: 'byte' immediate {v} out of signed i8 range in 'imul'"
            ));
        }
    }
    buf.push(0x69);
    emit_modrm_rm(
        buf,
        dst.code,
        rm,
        line,
        defined_labels,
        public_set,
        sym_kind,
    )?;
    emit_imm(buf, expr, sz, line, defined_labels, public_set, sym_kind)
}

fn encode_shift<F>(
    buf: &mut Buf,
    inst: &ParsedInst,
    ext: u8, // 0=rol, 1=ror, 2=rcl, 3=rcr, 4=shl/sal, 5=shr, 7=sar
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    let line = inst.line;
    if inst.operands.is_empty() || inst.operands.len() > 2 {
        return Err(format!(
            "line {line}: '{}' expects 1 or 2 operands",
            inst.mnemonic
        ));
    }

    let (sz, mem_opt, rm) = match &inst.operands[0] {
        Operand::Reg(r) => {
            let sz = r
                .gp_size()
                .ok_or_else(|| format!("line {line}: invalid shift destination"))?;
            check_size_match(sz, inst.size_hint, line, &inst.mnemonic)?;
            (sz, None, RmOp::Reg(*r))
        }
        Operand::Mem(mem) => {
            let sz = resolve_mem_size(mem, inst, &inst.mnemonic)?;
            (sz, Some(mem), RmOp::Mem(mem))
        }
        _ => {
            return Err(format!(
                "line {line}: invalid destination for '{}'",
                inst.mnemonic
            ));
        }
    };

    // Single operand (GAS shorthand for count 1)
    if inst.operands.len() == 1 {
        emit_prefixes(buf, &inst.prefixes, mem_opt, Some(sz), caps)?;
        buf.push(if sz == Size::Byte { 0xD0 } else { 0xD1 });
        emit_modrm_rm(buf, ext, rm, line, defined_labels, public_set, sym_kind)?;
        return Ok(());
    }

    match &inst.operands[1] {
        Operand::Reg(Reg {
            kind: RegKind::Gp8,
            code: 1,
        }) => {
            // Count in CL
            emit_prefixes(buf, &inst.prefixes, mem_opt, Some(sz), caps)?;
            buf.push(if sz == Size::Byte { 0xD2 } else { 0xD3 });
            emit_modrm_rm(buf, ext, rm, line, defined_labels, public_set, sym_kind)?;
        }
        Operand::Imm(expr, _) => {
            let count = expr
                .as_const()
                .ok_or_else(|| format!("line {line}: shift count must be constant or CL"))?;
            let count = check_u8_range(count, line, "shift count")?;
            if count == 1 {
                emit_prefixes(buf, &inst.prefixes, mem_opt, Some(sz), caps)?;
                buf.push(if sz == Size::Byte { 0xD0 } else { 0xD1 });
                emit_modrm_rm(buf, ext, rm, line, defined_labels, public_set, sym_kind)?;
            } else if caps.has_186() {
                emit_prefixes(buf, &inst.prefixes, mem_opt, Some(sz), caps)?;
                buf.push(if sz == Size::Byte { 0xC0 } else { 0xC1 });
                emit_modrm_rm(buf, ext, rm, line, defined_labels, public_set, sym_kind)?;
                buf.push(count);
            } else {
                // Pure 8086: unroll small immediate shift counts (`0..=16`) into repeated count-1 ops
                if inst.prefixes.lock && count > 1 {
                    return Err(format!(
                        "line {line}: 'lock' cannot be combined with unrolled multi-bit shift on 8086"
                    ));
                }
                if count > 16 {
                    return Err(format!(
                        "line {line}: shift by immediate {count} (> 16) requires 186+ CPU"
                    ));
                }
                for _ in 0..count {
                    let rm_copy = match &inst.operands[0] {
                        Operand::Reg(r) => RmOp::Reg(*r),
                        Operand::Mem(m) => RmOp::Mem(m),
                        _ => unreachable!(),
                    };
                    emit_prefixes(buf, &inst.prefixes, mem_opt, Some(sz), caps)?;
                    buf.push(if sz == Size::Byte { 0xD0 } else { 0xD1 });
                    emit_modrm_rm(
                        buf,
                        ext,
                        rm_copy,
                        line,
                        defined_labels,
                        public_set,
                        sym_kind,
                    )?;
                }
            }
        }
        _ => return Err(format!("line {line}: shift count must be CL or immediate")),
    }
    Ok(())
}

fn encode_shld_shrd<F>(
    buf: &mut Buf,
    inst: &ParsedInst,
    is_right: bool,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    caps.require_386(&inst.mnemonic)?;
    expect_n_ops(inst, 3)?;
    let line = inst.line;
    let Operand::Reg(src_reg) = inst.operands[1] else {
        return Err(format!(
            "line {line}: '{}' second operand must be 16/32-bit reg",
            inst.mnemonic
        ));
    };
    let sz = match src_reg.kind {
        RegKind::Gp16 => Size::Word,
        RegKind::Gp32 => Size::Dword,
        _ => {
            return Err(format!(
                "line {line}: '{}' requires 16/32-bit operands",
                inst.mnemonic
            ));
        }
    };
    check_size_match(sz, inst.size_hint, line, &inst.mnemonic)?;
    let (mem_opt, rm) = match &inst.operands[0] {
        Operand::Reg(r) => {
            let r_sz = r.gp_size().ok_or_else(|| {
                format!(
                    "line {line}: invalid register operand for '{}'",
                    inst.mnemonic
                )
            })?;
            if r_sz != sz {
                return Err(format!(
                    "line {line}: operand size mismatch in '{}'",
                    inst.mnemonic
                ));
            }
            (None, RmOp::Reg(*r))
        }
        Operand::Mem(m) => {
            check_size_match(sz, m.size, line, &inst.mnemonic)?;
            (Some(m), RmOp::Mem(m))
        }
        _ => {
            return Err(format!(
                "line {line}: invalid destination for '{}'",
                inst.mnemonic
            ));
        }
    };
    emit_prefixes(buf, &inst.prefixes, mem_opt, Some(sz), caps)?;
    match &inst.operands[2] {
        Operand::Reg(Reg {
            kind: RegKind::Gp8,
            code: 1,
        }) => {
            buf.emit(&[0x0F, if is_right { 0xAD } else { 0xA5 }]);
            emit_modrm_rm(
                buf,
                src_reg.code,
                rm,
                line,
                defined_labels,
                public_set,
                sym_kind,
            )?;
        }
        Operand::Imm(e, _) => {
            let c = e.as_const().ok_or_else(|| {
                format!(
                    "line {line}: '{}' count must be constant or CL",
                    inst.mnemonic
                )
            })?;
            let cnt = check_u8_range(c, line, &format!("'{}' count", inst.mnemonic))?;
            buf.emit(&[0x0F, if is_right { 0xAC } else { 0xA4 }]);
            emit_modrm_rm(
                buf,
                src_reg.code,
                rm,
                line,
                defined_labels,
                public_set,
                sym_kind,
            )?;
            buf.push(cnt);
        }
        _ => {
            return Err(format!(
                "line {line}: '{}' count must be CL or imm8",
                inst.mnemonic
            ));
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn encode_bit_op<F>(
    buf: &mut Buf,
    inst: &ParsedInst,
    reg_op2: u8,
    imm_ext: u8,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    caps.require_386(&inst.mnemonic)?;
    expect_n_ops(inst, 2)?;
    let line = inst.line;
    match (&inst.operands[0], &inst.operands[1]) {
        (dst, Operand::Reg(bit_reg)) => {
            let sz = match bit_reg.kind {
                RegKind::Gp16 => Size::Word,
                RegKind::Gp32 => Size::Dword,
                _ => {
                    return Err(format!(
                        "line {line}: '{}' requires 16/32-bit operands",
                        inst.mnemonic
                    ));
                }
            };
            check_size_match(sz, inst.size_hint, line, &inst.mnemonic)?;
            let (mem_opt, rm) = match dst {
                Operand::Reg(r) => {
                    let r_sz = r.gp_size().ok_or_else(|| {
                        format!(
                            "line {line}: invalid register operand for '{}'",
                            inst.mnemonic
                        )
                    })?;
                    if r_sz != sz {
                        return Err(format!(
                            "line {line}: operand size mismatch in '{}'",
                            inst.mnemonic
                        ));
                    }
                    (None, RmOp::Reg(*r))
                }
                Operand::Mem(m) => {
                    check_size_match(sz, m.size, line, &inst.mnemonic)?;
                    (Some(m), RmOp::Mem(m))
                }
                _ => {
                    return Err(format!(
                        "line {line}: invalid destination for '{}'",
                        inst.mnemonic
                    ));
                }
            };
            emit_prefixes(buf, &inst.prefixes, mem_opt, Some(sz), caps)?;
            buf.emit(&[0x0F, reg_op2]);
            emit_modrm_rm(
                buf,
                bit_reg.code,
                rm,
                line,
                defined_labels,
                public_set,
                sym_kind,
            )?;
        }
        (dst, Operand::Imm(expr, _)) => {
            let bit = expr.as_const().ok_or_else(|| {
                format!(
                    "line {line}: '{}' bit index must be constant",
                    inst.mnemonic
                )
            })?;
            let bit_u8 = check_u8_range(bit, line, &format!("'{}' bit index", inst.mnemonic))?;
            let (sz, mem_opt, rm) = match dst {
                Operand::Reg(r) => {
                    let sz = match r.kind {
                        RegKind::Gp16 => Size::Word,
                        RegKind::Gp32 => Size::Dword,
                        _ => {
                            return Err(format!(
                                "line {line}: '{}' requires 16/32-bit dest",
                                inst.mnemonic
                            ));
                        }
                    };
                    check_size_match(sz, inst.size_hint, line, &inst.mnemonic)?;
                    (sz, None, RmOp::Reg(*r))
                }
                Operand::Mem(m) => {
                    let sz = resolve_mem_size(m, inst, &inst.mnemonic)?;
                    if sz == Size::Byte {
                        return Err(format!(
                            "line {line}: '{}' requires 16/32-bit operand",
                            inst.mnemonic
                        ));
                    }
                    (sz, Some(m), RmOp::Mem(m))
                }
                _ => {
                    return Err(format!(
                        "line {line}: invalid destination for '{}'",
                        inst.mnemonic
                    ));
                }
            };
            emit_prefixes(buf, &inst.prefixes, mem_opt, Some(sz), caps)?;
            buf.emit(&[0x0F, 0xBA]);
            emit_modrm_rm(buf, imm_ext, rm, line, defined_labels, public_set, sym_kind)?;
            buf.push(bit_u8);
        }
        _ => {
            return Err(format!(
                "line {line}: invalid operands for '{}'",
                inst.mnemonic
            ));
        }
    }
    Ok(())
}

fn encode_bsf_bsr<F>(
    buf: &mut Buf,
    inst: &ParsedInst,
    op2: u8,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    caps.require_386(&inst.mnemonic)?;
    expect_n_ops(inst, 2)?;
    let line = inst.line;
    let Operand::Reg(dst) = inst.operands[0] else {
        return Err(format!(
            "line {line}: '{}' destination must be 16/32-bit reg",
            inst.mnemonic
        ));
    };
    let sz = match dst.kind {
        RegKind::Gp16 => Size::Word,
        RegKind::Gp32 => Size::Dword,
        _ => {
            return Err(format!(
                "line {line}: '{}' requires 16/32-bit reg",
                inst.mnemonic
            ));
        }
    };
    check_size_match(sz, inst.size_hint, line, &inst.mnemonic)?;
    let (mem_opt, rm) = match &inst.operands[1] {
        Operand::Reg(r) => {
            let r_sz = r.gp_size().ok_or_else(|| {
                format!(
                    "line {line}: invalid register operand for '{}'",
                    inst.mnemonic
                )
            })?;
            if r_sz != sz {
                return Err(format!(
                    "line {line}: operand size mismatch in '{}'",
                    inst.mnemonic
                ));
            }
            (None, RmOp::Reg(*r))
        }
        Operand::Mem(m) => {
            check_size_match(sz, m.size, line, &inst.mnemonic)?;
            (Some(m), RmOp::Mem(m))
        }
        _ => {
            return Err(format!(
                "line {line}: invalid source for '{}'",
                inst.mnemonic
            ));
        }
    };
    emit_prefixes(buf, &inst.prefixes, mem_opt, Some(sz), caps)?;
    buf.emit(&[0x0F, op2]);
    emit_modrm_rm(
        buf,
        dst.code,
        rm,
        line,
        defined_labels,
        public_set,
        sym_kind,
    )
}

fn encode_bswap(buf: &mut Buf, inst: &ParsedInst, caps: CpuCaps) -> Result<(), String> {
    caps.require_386("bswap")?;
    expect_n_ops(inst, 1)?;
    let line = inst.line;
    let Operand::Reg(r) = inst.operands[0] else {
        return Err(format!("line {line}: 'bswap' requires a 32-bit GPR"));
    };
    if r.kind != RegKind::Gp32 {
        return Err(format!("line {line}: 'bswap' requires a 32-bit GPR"));
    }
    check_size_match(Size::Dword, inst.size_hint, line, "bswap")?;
    emit_prefixes(buf, &inst.prefixes, None, Some(Size::Dword), caps)?;
    buf.emit(&[0x0F, 0xC8 | r.code]);
    Ok(())
}

/// Encodes `LAR` (`0F 02 /r`) and `LSL` (`0F 03 /r`) — 286+ (32-bit dest requires 386+).
#[allow(clippy::too_many_arguments)]
fn encode_lar_lsl<F>(
    buf: &mut Buf,
    inst: &ParsedInst,
    op2: u8,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    caps.require_286(&inst.mnemonic)?;
    expect_n_ops(inst, 2)?;
    let line = inst.line;
    let Operand::Reg(dst) = inst.operands[0] else {
        return Err(format!(
            "line {line}: '{}' destination must be 16/32-bit reg",
            inst.mnemonic
        ));
    };
    let dst_sz = match dst.kind {
        RegKind::Gp16 => Size::Word,
        RegKind::Gp32 => Size::Dword,
        _ => {
            return Err(format!(
                "line {line}: '{}' destination must be 16/32-bit reg",
                inst.mnemonic
            ));
        }
    };
    check_size_match(dst_sz, inst.size_hint, line, &inst.mnemonic)?;
    let (mem_opt, rm) = match &inst.operands[1] {
        Operand::Reg(r) => match r.kind {
            RegKind::Gp16 => (None, RmOp::Reg(*r)),
            RegKind::Gp32 if dst_sz == Size::Dword => (None, RmOp::Reg(*r)),
            _ => {
                return Err(format!(
                    "line {line}: invalid selector register for '{}'",
                    inst.mnemonic
                ));
            }
        },
        Operand::Mem(m) => {
            // Intel SDM: `LAR`/`LSL` always read a 16-bit selector from memory.
            check_size_match(Size::Word, m.size, line, &inst.mnemonic)?;
            (Some(m), RmOp::Mem(m))
        }
        _ => {
            return Err(format!(
                "line {line}: invalid source for '{}'",
                inst.mnemonic
            ));
        }
    };
    emit_prefixes(buf, &inst.prefixes, mem_opt, Some(dst_sz), caps)?;
    buf.emit(&[0x0F, op2]);
    emit_modrm_rm(
        buf,
        dst.code,
        rm,
        line,
        defined_labels,
        public_set,
        sym_kind,
    )
}

/// Encodes Group 6 (`0F 00 /ext`): `SLDT`(/0), `STR`(/1), `LLDT`(/2), `LTR`(/3), `VERR`(/4), `VERW`(/5).
#[allow(clippy::too_many_arguments)]
fn encode_grp6_pm<F>(
    buf: &mut Buf,
    inst: &ParsedInst,
    ext: u8,
    allow_r32: bool,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    caps.require_286(&inst.mnemonic)?;
    expect_n_ops(inst, 1)?;
    let line = inst.line;
    let (op_size, mem_opt, rm) = match &inst.operands[0] {
        Operand::Reg(r) => match r.kind {
            RegKind::Gp16 => {
                check_size_match(Size::Word, inst.size_hint, line, &inst.mnemonic)?;
                (Size::Word, None, RmOp::Reg(*r))
            }
            RegKind::Gp32 if allow_r32 => {
                check_size_match(Size::Dword, inst.size_hint, line, &inst.mnemonic)?;
                (Size::Dword, None, RmOp::Reg(*r))
            }
            _ => {
                return Err(format!(
                    "line {line}: '{}' requires a 16-bit register or memory operand",
                    inst.mnemonic
                ));
            }
        },
        Operand::Mem(m) => {
            check_size_match(Size::Word, m.size, line, &inst.mnemonic)?;
            check_size_match(Size::Word, inst.size_hint, line, &inst.mnemonic)?;
            (Size::Word, Some(m), RmOp::Mem(m))
        }
        _ => {
            return Err(format!(
                "line {line}: invalid operand for '{}'",
                inst.mnemonic
            ));
        }
    };
    emit_prefixes(buf, &inst.prefixes, mem_opt, Some(op_size), caps)?;
    buf.emit(&[0x0F, 0x00]);
    emit_modrm_rm(buf, ext, rm, line, defined_labels, public_set, sym_kind)
}

/// Encodes Group 7 memory-only descriptor table ops (`0F 01 /0..3`): `SGDT`, `SIDT`, `LGDT`, `LIDT`.
#[allow(clippy::too_many_arguments)]
fn encode_dt_mem<F>(
    buf: &mut Buf,
    inst: &ParsedInst,
    ext: u8,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    caps.require_286(&inst.mnemonic)?;
    expect_n_ops(inst, 1)?;
    let line = inst.line;
    let Operand::Mem(mem) = &inst.operands[0] else {
        return Err(format!(
            "line {line}: '{}' requires a memory operand",
            inst.mnemonic
        ));
    };
    if mem.size == Some(Size::Byte) || inst.size_hint == Some(Size::Byte) {
        return Err(format!(
            "line {line}: '{}' cannot use byte operand",
            inst.mnemonic
        ));
    }
    let op_size = match (mem.size, inst.size_hint) {
        (Some(a), Some(b)) if a != b => {
            return Err(format!(
                "line {line}: conflicting operand sizes in '{}'",
                inst.mnemonic
            ));
        }
        (Some(Size::Dword), _) | (_, Some(Size::Dword)) => Some(Size::Dword),
        _ => None,
    };
    emit_prefixes(buf, &inst.prefixes, Some(mem), op_size, caps)?;
    buf.emit(&[0x0F, 0x01]);
    emit_modrm_mem(buf, ext, mem, line, defined_labels, public_set, sym_kind)
}

/// Encodes `SMSW` (`0F 01 /4`) and `LMSW` (`0F 01 /6`).
#[allow(clippy::too_many_arguments)]
fn encode_grp7_msw<F>(
    buf: &mut Buf,
    inst: &ParsedInst,
    ext: u8,
    allow_r32: bool,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    caps.require_286(&inst.mnemonic)?;
    expect_n_ops(inst, 1)?;
    let line = inst.line;
    let (op_size, mem_opt, rm) = match &inst.operands[0] {
        Operand::Reg(r) => match r.kind {
            RegKind::Gp16 => {
                check_size_match(Size::Word, inst.size_hint, line, &inst.mnemonic)?;
                (Size::Word, None, RmOp::Reg(*r))
            }
            RegKind::Gp32 if allow_r32 => {
                check_size_match(Size::Dword, inst.size_hint, line, &inst.mnemonic)?;
                (Size::Dword, None, RmOp::Reg(*r))
            }
            _ => {
                return Err(format!(
                    "line {line}: '{}' requires a 16-bit register or memory operand",
                    inst.mnemonic
                ));
            }
        },
        Operand::Mem(m) => {
            check_size_match(Size::Word, m.size, line, &inst.mnemonic)?;
            check_size_match(Size::Word, inst.size_hint, line, &inst.mnemonic)?;
            (Size::Word, Some(m), RmOp::Mem(m))
        }
        _ => {
            return Err(format!(
                "line {line}: invalid operand for '{}'",
                inst.mnemonic
            ));
        }
    };
    emit_prefixes(buf, &inst.prefixes, mem_opt, Some(op_size), caps)?;
    buf.emit(&[0x0F, 0x01]);
    emit_modrm_rm(buf, ext, rm, line, defined_labels, public_set, sym_kind)
}

/// Encodes `ARPL r/m16, r16` (`63 /r`) — 286+.
fn encode_arpl<F>(
    buf: &mut Buf,
    inst: &ParsedInst,
    caps: CpuCaps,
    defined_labels: &HashSet<String>,
    public_set: &HashSet<String>,
    sym_kind: &F,
) -> Result<(), String>
where
    F: Fn(&str) -> Option<AsmRelocKind>,
{
    caps.require_286("arpl")?;
    expect_n_ops(inst, 2)?;
    let line = inst.line;
    check_size_match(Size::Word, inst.size_hint, line, "arpl")?;
    let Operand::Reg(src) = inst.operands[1] else {
        return Err(format!(
            "line {line}: 'arpl' second operand must be a 16-bit GPR"
        ));
    };
    if src.kind != RegKind::Gp16 {
        return Err(format!(
            "line {line}: 'arpl' second operand must be a 16-bit GPR"
        ));
    }
    let (mem_opt, rm) = match &inst.operands[0] {
        Operand::Reg(r) if r.kind == RegKind::Gp16 => (None, RmOp::Reg(*r)),
        Operand::Mem(m) => {
            check_size_match(Size::Word, m.size, line, "arpl")?;
            (Some(m), RmOp::Mem(m))
        }
        _ => return Err(format!("line {line}: 'arpl' first operand must be r/m16")),
    };
    emit_prefixes(buf, &inst.prefixes, mem_opt, Some(Size::Word), caps)?;
    buf.push(0x63);
    emit_modrm_rm(
        buf,
        src.code,
        rm,
        line,
        defined_labels,
        public_set,
        sym_kind,
    )
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn asm86(src: &str) -> Vec<u8> {
        assemble_16(src, AsmSyntax::Intel, false, false, false)
            .unwrap_or_else(|e| panic!("8086 asm failed for:\n{src}\nerr: {e}"))
            .bytes
    }

    fn asm186(src: &str) -> Vec<u8> {
        assemble_16(src, AsmSyntax::Intel, true, false, false)
            .unwrap_or_else(|e| panic!("186 asm failed for:\n{src}\nerr: {e}"))
            .bytes
    }

    fn asm286(src: &str) -> Vec<u8> {
        assemble_16(src, AsmSyntax::Intel, true, true, false)
            .unwrap_or_else(|e| panic!("286 asm failed for:\n{src}\nerr: {e}"))
            .bytes
    }

    fn asm386(src: &str) -> Vec<u8> {
        assemble_16(src, AsmSyntax::Intel, true, true, true)
            .unwrap_or_else(|e| panic!("386 asm failed for:\n{src}\nerr: {e}"))
            .bytes
    }

    fn asm86_att(src: &str) -> Vec<u8> {
        assemble_16(src, AsmSyntax::Att, false, false, false)
            .unwrap_or_else(|e| panic!("8086 AT&T asm failed for:\n{src}\nerr: {e}"))
            .bytes
    }

    #[test]
    fn test_all_16bit_addressing_modes() {
        assert_eq!(asm86("mov ax, [bx+si]"), vec![0x8B, 0x00]);
        assert_eq!(asm86("mov ax, [si+bx]"), vec![0x8B, 0x00]);
        assert_eq!(asm86("mov ax, [bx+di]"), vec![0x8B, 0x01]);
        assert_eq!(asm86("mov ax, [bp+si]"), vec![0x8B, 0x02]);
        assert_eq!(asm86("mov ax, [bp+di]"), vec![0x8B, 0x03]);
        assert_eq!(asm86("mov ax, [si]"), vec![0x8B, 0x04]);
        assert_eq!(asm86("mov ax, [di]"), vec![0x8B, 0x05]);
        // [bp] MUST encode as mod=01, rm=6, disp8=0
        assert_eq!(asm86("mov ax, [bp]"), vec![0x8B, 0x46, 0x00]);
        assert_eq!(asm86("mov ax, [bx]"), vec![0x8B, 0x07]);
        // Direct moffs16 shortcut for AX/AL
        assert_eq!(asm86("mov ax, [0x1234]"), vec![0xA1, 0x34, 0x12]);
        assert_eq!(asm86("mov [0x1234], al"), vec![0xA2, 0x34, 0x12]);
        assert_eq!(asm86("mov bx, [0x1234]"), vec![0x8B, 0x1E, 0x34, 0x12]);
        // disp8 and disp16
        assert_eq!(asm86("mov cx, [bp-4]"), vec![0x8B, 0x4E, 0xFC]);
        assert_eq!(asm86("mov cx, [bp + -4]"), vec![0x8B, 0x4E, 0xFC]);
        assert_eq!(
            asm86("mov dx, [bx+si+0x1234]"),
            vec![0x8B, 0x90, 0x34, 0x12]
        );
        // Segment overrides (outside & inside brackets)
        assert_eq!(asm86("mov ax, es:[bx+4]"), vec![0x26, 0x8B, 0x47, 0x04]);
        assert_eq!(asm86("mov ax, [es:bx+4]"), vec![0x26, 0x8B, 0x47, 0x04]);
        assert_eq!(
            asm86("mov byte ptr cs:[di], 0x55"),
            vec![0x2E, 0xC6, 0x05, 0x55]
        );
        assert_eq!(
            asm86("mov word ptr ss:[bp+8], 0x1234"),
            vec![0x36, 0xC7, 0x46, 0x08, 0x34, 0x12]
        );
        // GAS Intel outer displacement
        assert_eq!(asm86("mov ax, -6[bp]"), vec![0x8B, 0x46, 0xFA]);
        // Illegal 16-bit addressing modes
        assert!(assemble_16("mov ax, [ax]", AsmSyntax::Intel, false, false, false).is_err());
        assert!(assemble_16("mov ax, [bx+bp]", AsmSyntax::Intel, false, false, false).is_err());
        assert!(assemble_16("mov ax, [si+di]", AsmSyntax::Intel, false, false, false).is_err());
    }

    #[test]
    fn test_data_movement_instructions() {
        assert_eq!(asm86("mov al, 0x42"), vec![0xB0, 0x42]);
        assert_eq!(asm86("mov bh, 0xFF"), vec![0xB7, 0xFF]);
        assert_eq!(asm86("mov ax, 0x1234"), vec![0xB8, 0x34, 0x12]);
        assert_eq!(asm86("mov ax, bx"), vec![0x89, 0xD8]);
        assert_eq!(asm86("mov ds, ax"), vec![0x8E, 0xD8]);
        assert_eq!(asm86("mov ax, cs"), vec![0x8C, 0xC8]);
        assert!(assemble_16("mov cs, ax", AsmSyntax::Intel, false, false, false).is_err());
        assert!(assemble_16("mov ds, 0x1000", AsmSyntax::Intel, false, false, false).is_err());

        assert_eq!(asm86("xchg ax, bx"), vec![0x93]);
        assert_eq!(asm86("xchg bx, ax"), vec![0x93]);
        assert_eq!(asm86("xchg cx, dx"), vec![0x87, 0xD1]);
        assert_eq!(asm86("xchg al, [bx]"), vec![0x86, 0x07]);

        assert_eq!(asm86("lea si, [bp-10]"), vec![0x8D, 0x76, 0xF6]);
        assert_eq!(asm86("lds bx, [si+4]"), vec![0xC5, 0x5C, 0x04]);
        assert_eq!(asm86("les di, [bp+6]"), vec![0xC4, 0x7E, 0x06]);

        assert_eq!(
            asm86("push ax; push ds; push cs; push word ptr [bx]"),
            vec![0x50, 0x1E, 0x0E, 0xFF, 0x37]
        );
        assert_eq!(
            asm86("pop dx; pop es; pop word ptr [bp-2]"),
            vec![0x5A, 0x07, 0x8F, 0x46, 0xFE]
        );
        assert!(assemble_16("pop cs", AsmSyntax::Intel, false, false, false).is_err());
        assert_eq!(
            asm86("pushf; popf; lahf; sahf; xlat; xlatb; cbw; cwd"),
            vec![0x9C, 0x9D, 0x9F, 0x9E, 0xD7, 0xD7, 0x98, 0x99]
        );
        assert_eq!(asm86("es: xlat"), vec![0x26, 0xD7]);
    }

    #[test]
    fn test_alu_and_sign_ext_immediates() {
        assert_eq!(asm86("add al, 5"), vec![0x04, 0x05]);
        assert_eq!(asm86("add bl, 5"), vec![0x80, 0xC3, 0x05]);
        // Sign-extended imm8 fits: -1 == 0xFFFF -> 83 C0 FF
        assert_eq!(asm86("add ax, -1"), vec![0x83, 0xC0, 0xFF]);
        assert_eq!(asm86("add bx, 10"), vec![0x83, 0xC3, 0x0A]);
        // 0xFF (255) does NOT fit in signed i8 -> MUST use 16-bit immediate!
        assert_eq!(asm86("and ax, 0xFF"), vec![0x25, 0xFF, 0x00]);
        assert_eq!(asm86("and bx, 0xFF"), vec![0x81, 0xE3, 0xFF, 0x00]);
        assert_eq!(
            asm86("sub word ptr [bp-4], 128"),
            vec![0x81, 0x6E, 0xFC, 0x80, 0x00]
        );
        assert_eq!(
            asm86("sub word ptr [bp-4], -128"),
            vec![0x83, 0x6E, 0xFC, 0x80]
        );

        assert_eq!(asm86("adc ax, cx"), vec![0x11, 0xC8]);
        assert_eq!(asm86("sbb dx, [bx]"), vec![0x1B, 0x17]);
        assert_eq!(asm86("or [si], cl"), vec![0x08, 0x0C]);
        assert_eq!(asm86("xor ax, ax"), vec![0x31, 0xC0]);
        assert_eq!(asm86("cmp dh, 0x30"), vec![0x80, 0xFE, 0x30]);

        assert_eq!(asm86("test al, 0x80"), vec![0xA8, 0x80]);
        assert_eq!(asm86("test ax, 0x1234"), vec![0xA9, 0x34, 0x12]);
        assert_eq!(asm86("test bx, 0x000F"), vec![0xF7, 0xC3, 0x0F, 0x00]);
        assert_eq!(asm86("test ax, bx"), vec![0x85, 0xD8]);

        assert_eq!(
            asm86("inc ax; dec di; inc cl; dec byte ptr [bx]; inc word ptr [si]"),
            vec![0x40, 0x4F, 0xFE, 0xC1, 0xFE, 0x0F, 0xFF, 0x04]
        );
        assert_eq!(
            asm86("not ax; neg bl; mul cx; imul dx; div word ptr [bp+4]; idiv byte ptr [di]"),
            vec![
                0xF7, 0xD0, 0xF6, 0xDB, 0xF7, 0xE1, 0xF7, 0xEA, 0xF7, 0x76, 0x04, 0xF6, 0x3D
            ]
        );
    }

    #[test]
    fn test_shifts_and_rotates() {
        assert_eq!(
            asm86("shl ax, 1; sal bx, cl; shr al, 1; sar byte ptr [si], cl"),
            vec![0xD1, 0xE0, 0xD3, 0xE3, 0xD0, 0xE8, 0xD2, 0x3C]
        );
        assert_eq!(
            asm86("rol cx, 1; ror dx, cl; rcl al, 1; rcr ah, cl"),
            vec![0xD1, 0xC1, 0xD3, 0xCA, 0xD0, 0xD0, 0xD2, 0xDC]
        );
        // Pure 8086 unrolls constant shifts > 1
        assert_eq!(asm86("shl ax, 3"), vec![0xD1, 0xE0, 0xD1, 0xE0, 0xD1, 0xE0]);
        // 186+ emits C1 /4 ib
        assert_eq!(asm186("shl ax, 3"), vec![0xC1, 0xE0, 0x03]);
        assert_eq!(asm186("ror byte ptr [bx], 4"), vec![0xC0, 0x0F, 0x04]);
        // 8086 rejects excessive unroll
        assert!(assemble_16("shl ax, 20", AsmSyntax::Intel, false, false, false).is_err());
    }

    #[test]
    fn test_control_flow_and_local_labels() {
        // Forward & backward numeric labels, short jumps
        let code = asm86(
            "
            xor cx, cx
        1:
            inc cx
            cmp cx, 5
            jne 1b
            jmp 1f
            nop
        1:
            ret
        ",
        );
        // xor cx,cx (2) | 1: inc cx (1) | cmp cx,5 (3) | jne -6 (2) | jmp +1 (2) | nop (1) | 1: ret (1)
        assert_eq!(
            code,
            vec![
                0x31,
                0xC9,
                0x41,
                0x83,
                0xF9,
                0x05,
                0x75,
                (-6i8) as u8,
                0xEB,
                0x01,
                0x90,
                0xC3,
            ]
        );

        // Local call, loop, jcxz, ret imm16, retf, iret, indirect call/jmp, far ptr
        assert_eq!(
            asm86("call 1f; ret; 1: ret 4; retf; retf 6; iret"),
            vec![
                0xE8, 0x01, 0x00, 0xC3, 0xC2, 0x04, 0x00, 0xCB, 0xCA, 0x06, 0x00, 0xCF
            ]
        );
        assert_eq!(
            asm86("1: jcxz 2f; loop 1b; loope 1b; loopne 1b; 2: nop"),
            vec![
                0xE3,
                0x06,
                0xE2,
                (-4i8) as u8,
                0xE1,
                (-6i8) as u8,
                0xE0,
                (-8i8) as u8,
                0x90
            ]
        );
        assert_eq!(
            asm86(
                "call ax; call word ptr [bx]; call far [si]; jmp dx; jmp word ptr [di]; jmp far [bp+4]"
            ),
            vec![
                0xFF, 0xD0, 0xFF, 0x17, 0xFF, 0x1C, 0xFF, 0xE2, 0xFF, 0x25, 0xFF, 0x6E, 0x04
            ]
        );
        assert_eq!(
            asm86("jmp far 0xF000:0xFFF0; call 0x1000:0x0020"),
            vec![0xEA, 0xF0, 0xFF, 0x00, 0xF0, 0x9A, 0x20, 0x00, 0x00, 0x10]
        );
    }

    #[test]
    fn test_branch_relaxation_8086_vs_386() {
        // Jump over 140 NOPs: must relax short -> near!
        let mut src = String::from("je .Lfar\n");
        for _ in 0..140 {
            src.push_str("nop\n");
        }
        src.push_str(".Lfar:\nret\n");

        let b86 = asm86(&src);
        // On 8086: JNE +3 (75 03) + JMP rel16 (E9 8C 00) + 140 NOPs + RET
        assert_eq!(&b86[0..5], &[0x75, 0x03, 0xE9, 140, 0x00]);
        assert_eq!(b86.len(), 5 + 140 + 1);

        let b386 = asm386(&src);
        // On 386: JE rel16 (0F 84 8C 00) + 140 NOPs + RET
        assert_eq!(&b386[0..4], &[0x0F, 0x84, 140, 0x00]);
        assert_eq!(b386.len(), 4 + 140 + 1);
    }

    #[test]
    fn test_system_io_flags_and_strings() {
        assert_eq!(asm86("int 0x21; int3; into"), vec![0xCD, 0x21, 0xCC, 0xCE]);
        assert_eq!(
            asm86("in al, 0x60; in ax, 0x64; in al, dx; in ax, dx"),
            vec![0xE4, 0x60, 0xE5, 0x64, 0xEC, 0xED]
        );
        assert_eq!(
            asm86("out 0x60, al; out 0x64, ax; out dx, al; out dx, ax"),
            vec![0xE6, 0x60, 0xE7, 0x64, 0xEE, 0xEF]
        );
        assert_eq!(
            asm86("cli; sti; cld; std; clc; stc; cmc; hlt; nop; wait"),
            vec![0xFA, 0xFB, 0xFC, 0xFD, 0xF8, 0xF9, 0xF5, 0xF4, 0x90, 0x9B]
        );
        assert_eq!(
            asm86(
                "rep movsb; rep movsw; rep stosb; rep stosw; lodsb; lodsw; repe cmpsb; repne scasw"
            ),
            vec![
                0xF3, 0xA4, 0xF3, 0xA5, 0xF3, 0xAA, 0xF3, 0xAB, 0xAC, 0xAD, 0xF3, 0xA6, 0xF2, 0xAF
            ]
        );
        assert_eq!(
            asm86("lock add word ptr [bx], 1"),
            vec![0xF0, 0x83, 0x07, 0x01]
        );
    }

    #[test]
    fn test_cpu_gating_186_286_386() {
        // 186+ instructions rejected on 8086, accepted on 186+
        for s in [
            "pusha",
            "popa",
            "push 42",
            "imul ax, bx, 10",
            "insb",
            "outsw",
        ] {
            assert!(
                assemble_16(s, AsmSyntax::Intel, false, false, false).is_err(),
                "8086 should reject: {s}"
            );
            assert!(
                assemble_16(s, AsmSyntax::Intel, true, false, false).is_ok(),
                "186 should accept: {s}"
            );
        }
        assert_eq!(
            asm186("pusha; popa; push 42; push 0x1234"),
            vec![0x60, 0x61, 0x6A, 0x2A, 0x68, 0x34, 0x12]
        );

        // 286+ instructions rejected on 8086/186, accepted on 286+
        for s in ["enter 16, 0", "leave"] {
            assert!(
                assemble_16(s, AsmSyntax::Intel, true, false, false).is_err(),
                "186 should reject: {s}"
            );
            assert!(
                assemble_16(s, AsmSyntax::Intel, true, true, false).is_ok(),
                "286 should accept: {s}"
            );
        }
        assert_eq!(
            asm286("enter 16, 0; leave"),
            vec![0xC8, 0x10, 0x00, 0x00, 0xC9]
        );

        // 386+ instructions rejected on 286, accepted on 386
        for s in [
            "mov eax, ebx",
            "mov ax, fs:[bx]",
            "push gs",
            "movzx ax, bl",
            "movsx eax, word ptr [si]",
            "setc al",
            "setne byte ptr [bx]",
            "imul ax, bx",
            "shld ax, bx, 4",
            "bt ax, 3",
            "bsf ax, cx",
            "lss sp, [bx]",
            "mov eax, [ebx+ecx*4+8]",
        ] {
            assert!(
                assemble_16(s, AsmSyntax::Intel, true, true, false).is_err(),
                "286 should reject: {s}"
            );
            assert!(
                assemble_16(s, AsmSyntax::Intel, true, true, true).is_ok(),
                "386 should accept: {s}"
            );
        }
        assert_eq!(asm386("movzx ax, bl"), vec![0x0F, 0xB6, 0xC3]);
        assert_eq!(asm386("movsx dx, byte ptr [si]"), vec![0x0F, 0xBE, 0x14]);
        assert_eq!(
            asm386("movzx eax, word ptr [bx]"),
            vec![0x66, 0x0F, 0xB7, 0x07]
        );
        assert_eq!(
            asm386("setc al; setnz byte ptr [di]"),
            vec![0x0F, 0x92, 0xC0, 0x0F, 0x95, 0x05]
        );
        assert_eq!(
            asm386("mov eax, 0x12345678"),
            vec![0x66, 0xB8, 0x78, 0x56, 0x34, 0x12]
        );
        assert_eq!(asm386("push fs; pop gs"), vec![0x0F, 0xA0, 0x0F, 0xA9]);
    }

    #[test]
    fn test_att_syntax() {
        assert_eq!(asm86_att("movw $0x1234, %ax"), asm86("mov ax, 0x1234"));
        assert_eq!(
            asm86_att("movb $0x30, %ah; int $0x21"),
            asm86("mov ah, 0x30; int 0x21")
        );
        assert_eq!(asm86_att("subw %bx, %ax"), asm86("sub ax, bx"));
        assert_eq!(asm86_att("cmpw $5, %cx"), asm86("cmp cx, 5"));
        assert_eq!(asm86_att("movw -4(%bp), %ax"), asm86("mov ax, [bp-4]"));
        assert_eq!(
            asm86_att("movw 8(%bx, %si), %dx"),
            asm86("mov dx, [bx+si+8]")
        );
        assert_eq!(asm86_att("movb %al, %es:(%di)"), asm86("mov es:[di], al"));
        assert_eq!(asm86_att("addw $1, (%bx)"), asm86("add word ptr [bx], 1"));
        assert_eq!(
            asm86_att("outb %al, $0x60; inb $0x60, %al; outw %ax, %dx; inw %dx, %ax"),
            asm86("out 0x60, al; in al, 0x60; out dx, ax; in ax, dx")
        );
        assert_eq!(
            asm86_att("shlw %cl, %ax; shlw %bx"),
            asm86("shl ax, cl; shl bx, 1")
        );
        assert_eq!(
            asm86_att("call *%ax; jmp *(%bx); lcall $0xF000, $0xFFF0; lret"),
            asm86("call ax; jmp word ptr [bx]; call far 0xF000:0xFFF0; retf")
        );
        assert_eq!(
            assemble_16(
                "movzbw %bl, %ax; movsbl (%si), %eax",
                AsmSyntax::Att,
                true,
                true,
                true
            )
            .unwrap()
            .bytes,
            asm386("movzx ax, bl; movsx eax, byte ptr [si]")
        );
    }

    #[test]
    fn test_relocations_and_directives() {
        let out = assemble_16_with_syms(
            "
            .globl my_entry
            my_entry:
                mov ax, offset my_data
                mov bx, my_data + 4
                mov cx, [my_data + 2]
                mov dx, my_fn
                mov si, seg my_data
                call my_fn
                jmp far other_fn
                retf
            .Ltbl:
                .byte 1, 2, 'A'
                .ascii \"hi\"
                .asciz \"ok\"
                .word my_data + 6, .Lend - .Ltbl
            .Lend:
            ",
            AsmSyntax::Intel,
            false,
            false,
            false,
            |s| match s {
                "my_data" => Some(AsmRelocKind::Near16),
                "my_fn" | "other_fn" => Some(AsmRelocKind::Far32),
                _ => None,
            },
        )
        .unwrap();

        assert_eq!(out.publics, vec![("my_entry".to_string(), 0)]);
        assert_eq!(out.relocs.len(), 8);
        assert_eq!(
            out.relocs[0],
            AsmReloc {
                offset: 1,
                kind: AsmRelocKind::Near16,
                symbol: "my_data".into(),
                addend: 0
            }
        );
        assert_eq!(
            out.relocs[1],
            AsmReloc {
                offset: 4,
                kind: AsmRelocKind::Near16,
                symbol: "my_data".into(),
                addend: 4
            }
        );
        assert_eq!(
            out.relocs[2],
            AsmReloc {
                offset: 8,
                kind: AsmRelocKind::Near16,
                symbol: "my_data".into(),
                addend: 2
            }
        );
        assert_eq!(
            out.relocs[3],
            AsmReloc {
                offset: 11,
                kind: AsmRelocKind::Thunk16,
                symbol: "my_fn".into(),
                addend: 0
            }
        );
        assert_eq!(
            out.relocs[4],
            AsmReloc {
                offset: 14,
                kind: AsmRelocKind::Seg16,
                symbol: "my_data".into(),
                addend: 0
            }
        );
        assert_eq!(
            out.relocs[5],
            AsmReloc {
                offset: 17,
                kind: AsmRelocKind::Far32,
                symbol: "my_fn".into(),
                addend: 0
            }
        );
        assert_eq!(
            out.relocs[6],
            AsmReloc {
                offset: 22,
                kind: AsmRelocKind::Far32,
                symbol: "other_fn".into(),
                addend: 0
            }
        );
        // .Ltbl starts right after retf (offset 27): 3 bytes + 2 ("hi") + 3 ("ok\0") = 8 bytes before .word
        assert_eq!(
            out.relocs[7],
            AsmReloc {
                offset: 27 + 8,
                kind: AsmRelocKind::Near16,
                symbol: "my_data".into(),
                addend: 6
            }
        );
        // `.Lend - .Ltbl` = 8 + 4 = 12
        let tail = &out.bytes[27..];
        assert_eq!(tail, &[1, 2, b'A', b'h', b'i', b'o', b'k', 0, 0, 0, 12, 0]);
    }

    #[test]
    fn test_comments_and_expressions() {
        let b = asm86(
            "
            // line comment
            /* multi-line
               block comment */
            .equ PORT, 0x60
            MASK = (1 << 4) | 0x03
            mov al, MASK # trailing hash comment
            out PORT, al ; in al, PORT + 4
        ",
        );
        assert_eq!(b, vec![0xB0, 0x13, 0xE6, 0x60, 0xE4, 0x64]);
    }

    #[test]
    fn test_all_jcc_and_setcc_codes() {
        let jccs = [
            ("jo", 0x70),
            ("jno", 0x71),
            ("jb", 0x72),
            ("jc", 0x72),
            ("jnae", 0x72),
            ("jae", 0x73),
            ("jnb", 0x73),
            ("jnc", 0x73),
            ("je", 0x74),
            ("jz", 0x74),
            ("jne", 0x75),
            ("jnz", 0x75),
            ("jbe", 0x76),
            ("jna", 0x76),
            ("ja", 0x77),
            ("jnbe", 0x77),
            ("js", 0x78),
            ("jns", 0x79),
            ("jp", 0x7A),
            ("jpe", 0x7A),
            ("jnp", 0x7B),
            ("jpo", 0x7B),
            ("jl", 0x7C),
            ("jnge", 0x7C),
            ("jge", 0x7D),
            ("jnl", 0x7D),
            ("jle", 0x7E),
            ("jng", 0x7E),
            ("jg", 0x7F),
            ("jnle", 0x7F),
        ];
        for (mnem, op) in jccs {
            assert_eq!(
                asm86(&format!("{mnem} 1f; 1:")),
                vec![op, 0x00],
                "failed {mnem}"
            );
        }
        let setccs = [
            ("seto", 0x90),
            ("setno", 0x91),
            ("setb", 0x92),
            ("setc", 0x92),
            ("setae", 0x93),
            ("setnc", 0x93),
            ("sete", 0x94),
            ("setz", 0x94),
            ("setne", 0x95),
            ("setnz", 0x95),
            ("setbe", 0x96),
            ("seta", 0x97),
            ("sets", 0x98),
            ("setns", 0x99),
            ("setp", 0x9A),
            ("setnp", 0x9B),
            ("setl", 0x9C),
            ("setge", 0x9D),
            ("setle", 0x9E),
            ("setg", 0x9F),
        ];
        for (mnem, op) in setccs {
            assert_eq!(
                asm386(&format!("{mnem} al")),
                vec![0x0F, op, 0xC0],
                "failed {mnem}"
            );
        }
    }

    #[test]
    fn test_att_io_paren_dx_and_relocs() {
        assert_eq!(
            asm86_att("inb (%dx), %al; outw %ax, (%dx)"),
            vec![0xEC, 0xEF]
        );
        // (%dx) MUST still be rejected in memory operands of non-I/O instructions
        assert!(assemble_16("movw (%dx), %ax", AsmSyntax::Att, false, false, false).is_err());

        let out = assemble_16_with_syms(
            "
            movw $my_data, %ax
            movw my_data, %ax
            movw my_data+4(%bx), %cx
            movw %ax, my_data+2
            call my_fn
            call *my_ptr
            ",
            AsmSyntax::Att,
            false,
            false,
            false,
            |s| match s {
                "my_data" | "my_ptr" => Some(AsmRelocKind::Near16),
                "my_fn" => Some(AsmRelocKind::Far32),
                _ => None,
            },
        )
        .unwrap();
        assert_eq!(out.relocs.len(), 6);
        assert_eq!(
            out.relocs[0],
            AsmReloc {
                offset: 1,
                kind: AsmRelocKind::Near16,
                symbol: "my_data".into(),
                addend: 0
            }
        );
        assert_eq!(
            out.relocs[1],
            AsmReloc {
                offset: 4,
                kind: AsmRelocKind::Near16,
                symbol: "my_data".into(),
                addend: 0
            }
        );
        assert_eq!(
            out.relocs[2],
            AsmReloc {
                offset: 8,
                kind: AsmRelocKind::Near16,
                symbol: "my_data".into(),
                addend: 4
            }
        );
        assert_eq!(
            out.relocs[3],
            AsmReloc {
                offset: 11,
                kind: AsmRelocKind::Near16,
                symbol: "my_data".into(),
                addend: 2
            }
        );
        assert_eq!(
            out.relocs[4],
            AsmReloc {
                offset: 14,
                kind: AsmRelocKind::Far32,
                symbol: "my_fn".into(),
                addend: 0
            }
        );
        assert_eq!(
            out.relocs[5],
            AsmReloc {
                offset: 20,
                kind: AsmRelocKind::Near16,
                symbol: "my_ptr".into(),
                addend: 0
            }
        );
        assert_eq!(out.bytes[0], 0xB8);
        assert_eq!(out.bytes[3], 0xA1);
        assert_eq!(&out.bytes[6..8], &[0x8B, 0x8F]);
        assert_eq!(out.bytes[10], 0xA3);
        assert_eq!(out.bytes[13], 0x9A);
        assert_eq!(&out.bytes[18..20], &[0xFF, 0x16]);
    }

    #[test]
    fn test_cascading_relaxation_and_label_diff_imm() {
        // Place outer `je .Lend` at 127 bytes initially, with an inner `jmp .Lfar`
        // that must relax from 2B -> 3B, pushing `je .Lend` to 128 bytes so it
        // MUST also relax in the second fixed-point iteration!
        let mut src = String::from("mov cx, .Lend - .Lstart\n.Lstart:\nje .Lend\njmp .Lfar\n");
        for _ in 0..125 {
            src.push_str("nop\n");
        }
        src.push_str(".Lend:\n");
        for _ in 0..10 {
            src.push_str("nop\n");
        }
        src.push_str(".Lfar:\nret\n");

        let b86 = asm86(&src);
        // mov cx, imm16 (3B) | .Lstart: je .Lend -> relaxed to 5B (75 03 E9 ..) | jmp .Lfar -> 3B | 125 nops | .Lend
        // Distance .Lend - .Lstart = 5 + 3 + 125 = 133!
        assert_eq!(&b86[0..3], &[0xB9, 133, 0x00]);
        // je .Lend jumps over 3B (jmp .Lfar) + 125 nops = 128 bytes
        assert_eq!(&b86[3..8], &[0x75, 0x03, 0xE9, 128, 0x00]);
        // jmp .Lfar jumps over 125 + 10 = 135 bytes
        assert_eq!(&b86[8..11], &[0xE9, 135, 0x00]);
    }

    #[test]
    fn test_386_addressing_and_extended_ops() {
        // [eax], [ebp] (disp8=0), [esp+4] (SIB=0x24), [ebx+ecx*4+8]
        assert_eq!(asm386("mov ax, [eax]"), vec![0x67, 0x8B, 0x00]);
        assert_eq!(asm386("mov ax, [ebp]"), vec![0x67, 0x8B, 0x45, 0x00]);
        assert_eq!(
            asm386("mov eax, [esp+4]"),
            vec![0x66, 0x67, 0x8B, 0x44, 0x24, 0x04]
        );
        assert_eq!(
            asm386("mov eax, [ebx+ecx*4+8]"),
            vec![0x66, 0x67, 0x8B, 0x44, 0x8B, 0x08]
        );
        assert_eq!(
            asm386("shld ax, bx, 4; shrd dx, cx, cl"),
            vec![0x0F, 0xA4, 0xD8, 0x04, 0x0F, 0xAD, 0xCA]
        );
        assert_eq!(
            asm386("bt ax, 5; bts word ptr [bx], cx; bsf dx, si; bsr ax, di"),
            vec![
                0x0F, 0xBA, 0xE0, 0x05, 0x0F, 0xAB, 0x0F, 0x0F, 0xBC, 0xD6, 0x0F, 0xBD, 0xC7
            ]
        );
    }

    #[test]
    fn test_inline_asm_fixtures_and_errors() {
        // Exact templates from tests/fixtures/inline_asm.rs & examples/dos16/fullrust
        assert_eq!(
            asm86("xor ax, ax\n2:\nadd ax, cx\ndec cx\njnz 2b"),
            vec![0x31, 0xC0, 0x01, 0xC8, 0x49, 0x75, (-5i8) as u8]
        );
        assert_eq!(
            asm86("push bx\nmov ax, 0x3000\nint 0x21\npop bx"),
            vec![0x53, 0xB8, 0x00, 0x30, 0xCD, 0x21, 0x5B]
        );
        assert_eq!(asm86_att("xorw %bx, %ax"), vec![0x31, 0xD8]);
        assert_eq!(asm86(""), Vec::<u8>::new());
        assert_eq!(asm86("// only comments\n# here too\n"), Vec::<u8>::new());

        // Error checks
        assert!(assemble_16("mov [bx], 1", AsmSyntax::Intel, false, false, false).is_err());
        assert!(assemble_16("mov ax, bl", AsmSyntax::Intel, false, false, false).is_err());
        assert!(assemble_16("mov [bx], [si]", AsmSyntax::Intel, false, false, false).is_err());
        assert!(assemble_16("foo: nop; foo: ret", AsmSyntax::Intel, false, false, false).is_err());
        assert!(assemble_16("je missing_lbl", AsmSyntax::Intel, false, false, false).is_err());
        assert!(assemble_16("jmp 1f", AsmSyntax::Intel, false, false, false).is_err());
        assert!(assemble_16("int 256", AsmSyntax::Intel, false, false, false).is_err());
        assert!(assemble_16("bogus_op ax", AsmSyntax::Intel, false, false, false).is_err());
    }

    #[test]
    fn test_over_32k_near_branch_u16_wraparound() {
        // 40,000-byte span (> 32,767) inside a 64 KiB real-mode code segment:
        // modular 16-bit IP arithmetic (`(next_ip + disp16) & 0xFFFF == target`) MUST succeed.
        let fwd_src = "
            jmp .Lend
            je .Lend
            call .Lend
            .zero 40000
        .Lend:
            ret
        ";
        // 8086: jmp (3B) + je relaxed (5B) + call (3B) + 40000 zero bytes + ret (1B)
        let b86 = asm86(fwd_src);
        assert_eq!(b86.len(), 3 + 5 + 3 + 40000 + 1);
        let end86 = (3 + 5 + 3 + 40000) as u16;
        // jmp .Lend at 0 (next_ip = 3)
        let jmp_disp = u16::from_le_bytes([b86[1], b86[2]]);
        assert_eq!(b86[0], 0xE9);
        assert_eq!(3u16.wrapping_add(jmp_disp), end86);
        // je .Lend at 3 (75 03 E9 lo hi, next_ip = 8)
        assert_eq!(&b86[3..6], &[0x75, 0x03, 0xE9]);
        let je_disp = u16::from_le_bytes([b86[6], b86[7]]);
        assert_eq!(8u16.wrapping_add(je_disp), end86);
        // call .Lend at 8 (E8 lo hi, next_ip = 11)
        assert_eq!(b86[8], 0xE8);
        let call_disp = u16::from_le_bytes([b86[9], b86[10]]);
        assert_eq!(11u16.wrapping_add(call_disp), end86);

        // 386: je relaxed uses 4-byte `0F 84 rel16`
        let b386 = asm386(fwd_src);
        assert_eq!(b386.len(), 3 + 4 + 3 + 40000 + 1);
        let end386 = (3 + 4 + 3 + 40000) as u16;
        assert_eq!(&b386[3..5], &[0x0F, 0x84]);
        let je386_disp = u16::from_le_bytes([b386[5], b386[6]]);
        assert_eq!(7u16.wrapping_add(je386_disp), end386);

        // Backward > 32 KiB near jump, conditional jump, and near call back to offset 0
        let bwd_src = "
        .Lstart:
            .zero 40000
            jmp .Lstart
            jne .Lstart
            call .Lstart
        ";
        let bb86 = asm86(bwd_src);
        assert_eq!(bb86.len(), 40000 + 3 + 5 + 3);
        let b_jmp = u16::from_le_bytes([bb86[40001], bb86[40002]]);
        assert_eq!(40003u16.wrapping_add(b_jmp), 0);
        let b_jne = u16::from_le_bytes([bb86[40006], bb86[40007]]);
        assert_eq!(40008u16.wrapping_add(b_jne), 0);
        let b_call = u16::from_le_bytes([bb86[40009], bb86[40010]]);
        assert_eq!(40011u16.wrapping_add(b_call), 0);

        // Exceeding 64 KiB segment limit MUST be rejected
        assert!(assemble_16(".zero 65536\nnop\n", AsmSyntax::Intel, false, false, false).is_err());
    }

    #[test]
    fn test_negative_disp_boundaries() {
        // Exact disp8 vs disp16 boundaries on [bp + disp] and [bx + disp]
        assert_eq!(asm86("mov ax, [bp-32768]"), vec![0x8B, 0x86, 0x00, 0x80]);
        assert_eq!(asm86("mov ax, [bp-129]"), vec![0x8B, 0x86, 0x7F, 0xFF]);
        assert_eq!(asm86("mov ax, [bp-128]"), vec![0x8B, 0x46, 0x80]);
        assert_eq!(asm86("mov ax, [bp-1]"), vec![0x8B, 0x46, 0xFF]);
        assert_eq!(asm86("mov ax, [bp]"), vec![0x8B, 0x46, 0x00]);
        assert_eq!(asm86("mov ax, [bp+127]"), vec![0x8B, 0x46, 0x7F]);
        assert_eq!(asm86("mov ax, [bp+128]"), vec![0x8B, 0x86, 0x80, 0x00]);
        assert_eq!(asm86("mov ax, [bp+32767]"), vec![0x8B, 0x86, 0xFF, 0x7F]);
        assert_eq!(asm86("mov ax, [bx+65535]"), vec![0x8B, 0x87, 0xFF, 0xFF]);
        assert_eq!(asm86("mov ax, [bx+0]"), vec![0x8B, 0x07]);
        assert_eq!(asm86("mov ax, [bx-128]"), vec![0x8B, 0x47, 0x80]);
        assert_eq!(asm86("mov ax, [bx-129]"), vec![0x8B, 0x87, 0x7F, 0xFF]);

        // AT&T parity on the same negative/positive boundaries
        assert_eq!(
            asm86_att("movw -32768(%bp), %ax"),
            asm86("mov ax, [bp-32768]")
        );
        assert_eq!(asm86_att("movw -129(%bp), %ax"), asm86("mov ax, [bp-129]"));
        assert_eq!(asm86_att("movw -128(%bp), %ax"), asm86("mov ax, [bp-128]"));
        assert_eq!(asm86_att("movw 127(%bp), %ax"), asm86("mov ax, [bp+127]"));
        assert_eq!(asm86_att("movw 128(%bp), %ax"), asm86("mov ax, [bp+128]"));

        // Out of 16-bit displacement range MUST error
        assert!(assemble_16("mov ax, [bp-32769]", AsmSyntax::Intel, false, false, false).is_err());
        assert!(assemble_16("mov ax, [bx+65536]", AsmSyntax::Intel, false, false, false).is_err());
    }

    #[test]
    fn test_prefix_ordering_and_conflicts_on_8086() {
        // Group 1 (REP/LOCK) MUST precede Group 2 (segment override) for Intel SDM & 8086 safety.
        assert_eq!(asm86("rep es: movsb"), vec![0xF3, 0x26, 0xA4]);
        assert_eq!(asm86("es: rep movsb"), vec![0xF3, 0x26, 0xA4]);
        assert_eq!(asm86("repne cs: cmpsw"), vec![0xF2, 0x2E, 0xA7]);
        assert_eq!(asm86("cs: repne cmpsw"), vec![0xF2, 0x2E, 0xA7]);
        assert_eq!(
            asm86("lock add word ptr es:[bx], 1"),
            vec![0xF0, 0x26, 0x83, 0x07, 0x01]
        );
        assert_eq!(
            asm86("lock es: add word ptr [bx], 1"),
            vec![0xF0, 0x26, 0x83, 0x07, 0x01]
        );
        // Standalone multi-prefix statements must preserve ALL prefixes
        assert_eq!(asm86("es: rep; movsb"), vec![0xF3, 0x26, 0xA4]);
        assert_eq!(
            asm86("es: lock; inc word ptr [bx]"),
            vec![0xF0, 0x26, 0xFF, 0x07]
        );

        // Illegal/conflicting prefix combinations MUST be rejected
        assert!(assemble_16("lock rep movsb", AsmSyntax::Intel, false, false, false).is_err());
        assert!(assemble_16("rep lock movsb", AsmSyntax::Intel, false, false, false).is_err());
        assert!(assemble_16("es: cs: movsb", AsmSyntax::Intel, false, false, false).is_err());
        assert!(assemble_16("es: mov ax, cs:[bx]", AsmSyntax::Intel, false, false, false).is_err());
        assert!(assemble_16("mov ax, es:cs:[bx]", AsmSyntax::Intel, false, false, false).is_err());
        assert!(
            assemble_16(
                "lock shl word ptr [bx], 3",
                AsmSyntax::Intel,
                false,
                false,
                false
            )
            .is_err()
        );
        // Single-bit lock shift IS valid on 8086, and lock imm8 shift IS valid on 186+
        assert_eq!(asm86("lock shl word ptr [bx], 1"), vec![0xF0, 0xD1, 0x27]);
        assert_eq!(
            asm186("lock shl word ptr [bx], 3"),
            vec![0xF0, 0xC1, 0x27, 0x03]
        );
    }

    #[test]
    fn test_imul_1_2_3_operand_forms_intel_and_att() {
        // 1-operand (8086)
        assert_eq!(asm86("imul cl"), vec![0xF6, 0xE9]);
        assert_eq!(asm86_att("imulb %cl"), asm86("imul cl"));
        assert_eq!(asm86("imul cx"), vec![0xF7, 0xE9]);
        assert_eq!(asm86_att("imulw %cx"), asm86("imul cx"));
        assert_eq!(asm86("imul word ptr [bp-4]"), vec![0xF7, 0x6E, 0xFC]);
        assert_eq!(asm86_att("imulw -4(%bp)"), asm86("imul word ptr [bp-4]"));

        // 2-operand imm (186+)
        assert_eq!(asm186("imul ax, 10"), vec![0x6B, 0xC0, 0x0A]);
        assert_eq!(
            assemble_16("imulw $10, %ax", AsmSyntax::Att, true, false, false)
                .unwrap()
                .bytes,
            asm186("imul ax, 10")
        );
        assert_eq!(asm186("imul ax, 300"), vec![0x69, 0xC0, 0x2C, 0x01]);
        assert_eq!(
            assemble_16("imulw $300, %ax", AsmSyntax::Att, true, false, false)
                .unwrap()
                .bytes,
            asm186("imul ax, 300")
        );

        // 2-operand reg, r/m (386+)
        assert_eq!(asm386("imul ax, bx"), vec![0x0F, 0xAF, 0xC3]);
        assert_eq!(
            assemble_16("imulw %bx, %ax", AsmSyntax::Att, true, true, true)
                .unwrap()
                .bytes,
            asm386("imul ax, bx")
        );
        assert_eq!(asm386("imul dx, [si+2]"), vec![0x0F, 0xAF, 0x54, 0x02]);
        assert_eq!(
            assemble_16("imulw 2(%si), %dx", AsmSyntax::Att, true, true, true)
                .unwrap()
                .bytes,
            asm386("imul dx, [si+2]")
        );
        assert_eq!(asm386("imul eax, ecx"), vec![0x66, 0x0F, 0xAF, 0xC1]);

        // 3-operand reg, r/m, imm (186+)
        assert_eq!(asm186("imul ax, bx, -5"), vec![0x6B, 0xC3, 0xFB]);
        assert_eq!(
            assemble_16("imulw $-5, %bx, %ax", AsmSyntax::Att, true, false, false)
                .unwrap()
                .bytes,
            asm186("imul ax, bx, -5")
        );
        assert_eq!(
            asm186("imul cx, [bp+4], 0x1234"),
            vec![0x69, 0x4E, 0x04, 0x34, 0x12]
        );
        assert_eq!(
            assemble_16(
                "imulw $0x1234, 4(%bp), %cx",
                AsmSyntax::Att,
                true,
                false,
                false
            )
            .unwrap()
            .bytes,
            asm186("imul cx, [bp+4], 0x1234")
        );

        // Segment/control regs MUST be rejected as GPR operands
        for bad in [
            "imul ax, ds",
            "imul ax, cs, 10",
            "shld ds, bx, 4",
            "bt ds, ax",
            "bsf ax, es",
            "bsr dx, cs",
        ] {
            assert!(
                assemble_16(bad, AsmSyntax::Intel, true, true, true).is_err(),
                "should reject segment reg in '{bad}'"
            );
        }
    }

    #[test]
    fn test_att_operand_directions_in_out_sub_cmp_div() {
        // SUB / CMP direction (AT&T `op src, dst` == Intel `op dst, src`)
        assert_eq!(asm86_att("subb %bl, %al"), asm86("sub al, bl"));
        assert_eq!(asm86_att("subw %bx, %ax"), asm86("sub ax, bx"));
        assert_eq!(asm86_att("subw $5, (%si)"), asm86("sub word ptr [si], 5"));
        assert_eq!(asm86_att("subw (%si), %bx"), asm86("sub bx, [si]"));
        assert_eq!(asm86_att("cmpb %bh, %al"), asm86("cmp al, bh"));
        assert_eq!(asm86_att("cmpw $0x100, %ax"), asm86("cmp ax, 0x100"));
        assert_eq!(asm86_att("cmpw %cx, 4(%bp)"), asm86("cmp [bp+4], cx"));
        assert_eq!(asm86_att("cmpw 4(%bp), %cx"), asm86("cmp cx, [bp+4]"));

        // DIV / IDIV 1-operand
        assert_eq!(asm86_att("divb %cl"), asm86("div cl"));
        assert_eq!(asm86_att("divw %cx"), asm86("div cx"));
        assert_eq!(asm86_att("idivb (%si)"), asm86("idiv byte ptr [si]"));
        assert_eq!(asm86_att("idivw -2(%bp)"), asm86("idiv word ptr [bp-2]"));

        // IN / OUT both `(%dx)` and `%dx` and `$imm8`
        assert_eq!(asm86_att("inb (%dx), %al"), asm86("in al, dx"));
        assert_eq!(asm86_att("inw %dx, %ax"), asm86("in ax, dx"));
        assert_eq!(asm86_att("inb $0x60, %al"), asm86("in al, 0x60"));
        assert_eq!(asm86_att("inw $0x64, %ax"), asm86("in ax, 0x64"));
        assert_eq!(asm86_att("outb %al, (%dx)"), asm86("out dx, al"));
        assert_eq!(asm86_att("outw %ax, %dx"), asm86("out dx, ax"));
        assert_eq!(asm86_att("outb %al, $0x60"), asm86("out 0x60, al"));
        assert_eq!(asm86_att("outw %ax, $0x64"), asm86("out 0x64, ax"));

        // Parenthesized AT&T displacement `(4+8)(%bx)` + malformed parens rejection
        assert_eq!(asm86_att("movw (4+8)(%bx), %ax"), asm86("mov ax, [bx+12]"));
        assert!(assemble_16("movw (), %ax", AsmSyntax::Att, false, false, false).is_err());
        assert!(assemble_16("movw (%bx, , 2), %ax", AsmSyntax::Att, false, false, false).is_err());
    }

    #[test]
    fn test_immediate_overflow_qualifiers_and_sib_fixes() {
        // Out-of-range immediates MUST NOT silently truncate through sign-ext i8 shortcut or u64 wrap
        for bad in [
            "add ax, 0x10001",
            "add ax, 0x10000",
            "add ax, -32769",
            "push 0x10005",
            "imul ax, bx, 0x10002",
            "add eax, 0x100000001",
            "mov al, 0xFFFFFFFFFFFFFFFF",
            "mov ax, 18446744073709551615",
            "call far ax",
            "jmp far ax",
            "jmp short ax",
            "mov al, word 5",
            "mov byte word [bx], 1",
            "ret -4",
            "retf -2",
            "enter -4, 0",
            "enter 16, -1",
            "shld ax, bx, -1",
            "bt ax, -1",
            "aam -1",
        ] {
            assert!(
                assemble_16(bad, AsmSyntax::Intel, true, true, true).is_err(),
                "should reject '{bad}'"
            );
        }
        for bad_att in [
            "pushb %ds",
            "popb %ds",
            "movb %ax, %ds",
            "callb *(%bx)",
            "callw *%eax",
        ] {
            assert!(
                assemble_16(bad_att, AsmSyntax::Att, true, true, true).is_err(),
                "should reject AT&T '{bad_att}'"
            );
        }

        // Valid sized immediates, 32-bit `[eax+esp]` SIB canonicalization, & duplicate `.globl` dedup
        assert_eq!(asm386("push dword 5"), vec![0x66, 0x6A, 0x05]);
        assert_eq!(
            asm386("push dword 0x12345678"),
            vec![0x66, 0x68, 0x78, 0x56, 0x34, 0x12]
        );
        assert_eq!(asm186("push byte -5"), vec![0x6A, 0xFB]);
        assert_eq!(
            asm386("mov eax, [eax+esp]"),
            vec![0x66, 0x67, 0x8B, 0x04, 0x04]
        );
        let pub_out = assemble_16(
            ".globl f; .globl f; f: ret",
            AsmSyntax::Intel,
            false,
            false,
            false,
        )
        .unwrap();
        assert_eq!(pub_out.publics, vec![("f".to_string(), 0)]);
    }

    #[test]
    fn test_win16_protected_mode_and_msr_instructions() {
        // 286+ protected-mode descriptor & selector instructions
        assert_eq!(asm286("lar ax, bx"), vec![0x0F, 0x02, 0xC3]);
        assert_eq!(asm286("lar ax, [si]"), vec![0x0F, 0x02, 0x04]);
        assert_eq!(asm286("lsl cx, dx"), vec![0x0F, 0x03, 0xCA]);
        assert_eq!(
            asm286("verr ax; verr word ptr [bx]"),
            vec![0x0F, 0x00, 0xE0, 0x0F, 0x00, 0x27]
        );
        assert_eq!(
            asm286("verw cx; verw [di+2]"),
            vec![0x0F, 0x00, 0xE9, 0x0F, 0x00, 0x6D, 0x02]
        );
        assert_eq!(
            asm286("smsw ax; smsw word ptr [bx]"),
            vec![0x0F, 0x01, 0xE0, 0x0F, 0x01, 0x27]
        );
        assert_eq!(asm286("lmsw ax"), vec![0x0F, 0x01, 0xF0]);
        assert_eq!(
            asm286("lgdt [bx]; sgdt [si+4]"),
            vec![0x0F, 0x01, 0x17, 0x0F, 0x01, 0x44, 0x04]
        );
        assert_eq!(
            asm286("lidt [bp-6]; sidt [0x1234]"),
            vec![0x0F, 0x01, 0x5E, 0xFA, 0x0F, 0x01, 0x0E, 0x34, 0x12]
        );
        assert_eq!(
            asm286("lldt ax; lldt word ptr [si]"),
            vec![0x0F, 0x00, 0xD0, 0x0F, 0x00, 0x14]
        );
        assert_eq!(
            asm286("ltr dx; sldt ax; str bx"),
            vec![0x0F, 0x00, 0xDA, 0x0F, 0x00, 0xC0, 0x0F, 0x00, 0xCB]
        );
        assert_eq!(asm286("clts; arpl [bx], ax"), vec![0x0F, 0x06, 0x63, 0x07]);

        // 386+ 32-bit protected-mode, CR0/CR3/CR4, MSR, CPUID, WBINVD, BSWAP
        assert_eq!(
            asm386("lar eax, bx; lar eax, ebx; lar eax, word ptr [si]"),
            vec![
                0x66, 0x0F, 0x02, 0xC3, 0x66, 0x0F, 0x02, 0xC3, 0x66, 0x0F, 0x02, 0x04
            ]
        );
        assert_eq!(
            asm386("lsl ecx, [bp+4]; smsw eax; o32 lgdt [bx]"),
            vec![
                0x66, 0x0F, 0x03, 0x4E, 0x04, 0x66, 0x0F, 0x01, 0xE0, 0x66, 0x0F, 0x01, 0x17
            ]
        );
        assert_eq!(
            asm386("rdmsr; wrmsr; cpuid; wbinvd; invd; rdtsc"),
            vec![
                0x0F, 0x32, 0x0F, 0x30, 0x0F, 0xA2, 0x0F, 0x09, 0x0F, 0x08, 0x0F, 0x31
            ]
        );
        assert_eq!(
            asm386(
                "mov eax, cr0; mov cr0, eax; mov eax, cr3; mov cr3, eax; mov eax, cr4; mov cr4, eax"
            ),
            vec![
                0x0F, 0x20, 0xC0, 0x0F, 0x22, 0xC0, 0x0F, 0x20, 0xD8, 0x0F, 0x22, 0xD8, 0x0F, 0x20,
                0xE0, 0x0F, 0x22, 0xE0
            ]
        );
        assert_eq!(
            asm386("bswap eax; bswap edi"),
            vec![0x66, 0x0F, 0xC8, 0x66, 0x0F, 0xCF]
        );

        // AT&T syntax parity for protected-mode & MSR ops
        assert_eq!(
            assemble_16(
                "larw %bx, %ax; larl (%si), %eax; lslw %dx, %cx; verr %ax; verw 2(%di); smsw %ax; lgdt (%bx); lgdtl (%bx); lldt %ax; ltr %dx; arpl %ax, (%bx); clts; rdmsr; wrmsr; cpuid; wbinvd",
                AsmSyntax::Att, true, true, true
            ).unwrap().bytes,
            asm386("lar ax, bx; lar eax, [si]; lsl cx, dx; verr ax; verw [di+2]; smsw ax; lgdt [bx]; o32 lgdt [bx]; lldt ax; ltr dx; arpl [bx], ax; clts; rdmsr; wrmsr; cpuid; wbinvd")
        );

        // Strict CPU gating: 286 ops rejected on 186; 386/MSR ops rejected on 286
        for pm286 in [
            "lar ax, bx",
            "lsl cx, dx",
            "verr ax",
            "verw bx",
            "smsw ax",
            "lmsw ax",
            "lgdt [bx]",
            "sgdt [bx]",
            "lidt [bx]",
            "sidt [bx]",
            "lldt ax",
            "ltr ax",
            "sldt ax",
            "str ax",
            "clts",
            "arpl [bx], ax",
        ] {
            assert!(
                assemble_16(pm286, AsmSyntax::Intel, true, false, false).is_err(),
                "186 should reject: {pm286}"
            );
            assert!(
                assemble_16(pm286, AsmSyntax::Intel, true, true, false).is_ok(),
                "286 should accept: {pm286}"
            );
        }
        for pm386 in [
            "rdmsr",
            "wrmsr",
            "cpuid",
            "wbinvd",
            "invd",
            "rdtsc",
            "bswap eax",
            "lar eax, bx",
            "lsl ecx, [bp+4]",
            "smsw eax",
            "o32 lgdt [bx]",
            "a32 rep movsd",
            "mov eax, cr4",
        ] {
            assert!(
                assemble_16(pm386, AsmSyntax::Intel, true, true, false).is_err(),
                "286 should reject: {pm386}"
            );
            assert!(
                assemble_16(pm386, AsmSyntax::Intel, true, true, true).is_ok(),
                "386 should accept: {pm386}"
            );
        }
        // Invalid operands rejected
        for bad in [
            "lgdt ax",
            "sgdt bx",
            "lidt cx",
            "sidt dx",
            "verr eax",
            "verw al",
            "lldt eax",
            "ltr bl",
            "lmsw eax",
            "lar al, bl",
            "lar eax, dword ptr [si]",
            "bswap ax",
            "arpl eax, ebx",
        ] {
            assert!(
                assemble_16(bad, AsmSyntax::Intel, true, true, true).is_err(),
                "should reject: {bad}"
            );
        }
    }

    #[test]
    fn test_win16_386_in_16bit_lfb_and_trampoline_relocs() {
        // 32-bit GPRs + 0x67 [es:edi]/[fs:esi] LFB addressing + a32 string ops + 32-bit I/O
        assert_eq!(
            asm386("mov [es:edi], eax"),
            vec![0x26, 0x66, 0x67, 0x89, 0x07]
        );
        assert_eq!(
            asm386("mov eax, [es:edi]"),
            vec![0x26, 0x66, 0x67, 0x8B, 0x07]
        );
        assert_eq!(
            asm386("mov [es:edi], al; mov [es:edi], ax"),
            vec![0x26, 0x67, 0x88, 0x07, 0x26, 0x67, 0x89, 0x07]
        );
        assert_eq!(
            asm386("mov [fs:esi+4], edx; mov ebx, [gs:ecx+8]"),
            vec![
                0x64, 0x66, 0x67, 0x89, 0x56, 0x04, 0x65, 0x66, 0x67, 0x8B, 0x59, 0x08
            ]
        );
        assert_eq!(
            asm386("mov [es:ebp], ecx; mov eax, [edx]; mov ecx, [eax]"),
            vec![
                0x26, 0x66, 0x67, 0x89, 0x4D, 0x00, 0x66, 0x67, 0x8B, 0x02, 0x66, 0x67, 0x8B, 0x08
            ]
        );
        assert_eq!(
            asm386("a32 rep movsd; a32 rep stosd; a32 rep movsb"),
            vec![
                0xF3, 0x66, 0x67, 0xA5, 0xF3, 0x66, 0x67, 0xAB, 0xF3, 0x67, 0xA4
            ]
        );
        assert_eq!(
            asm386(
                "in eax, dx; out dx, eax; pushfd; popfd; push fs; pop gs; mov fs, ax; mov ax, gs"
            ),
            vec![
                0x66, 0xED, 0x66, 0xEF, 0x66, 0x9C, 0x66, 0x9D, 0x0F, 0xA0, 0x0F, 0xA9, 0x8E, 0xE0,
                0x8C, 0xE8
            ]
        );

        // Win16 FAR PASCAL export trampoline pattern with Seg16, Near16, Far32, and `retf imm16`
        let out = assemble_16(
            "
            .globl Enable
            Enable:
                push ds
                mov ax, seg __RUST16_DGROUP
                mov ds, ax
                mov bx, offset DRIVER_STATE
                call far enable_impl
                pop ds
                retf 14
            ",
            AsmSyntax::Intel,
            true,
            true,
            true,
        )
        .unwrap();
        assert_eq!(out.publics, vec![("Enable".to_string(), 0)]);
        // push ds (1E) | mov ax, seg (B8 00 00) | mov ds, ax (8E D8) | mov bx, off (BB 00 00)
        // call far (9A 00 00 00 00) | pop ds (1F) | retf 14 (CA 0E 00)
        assert_eq!(
            out.bytes,
            vec![
                0x1E, 0xB8, 0x00, 0x00, 0x8E, 0xD8, 0xBB, 0x00, 0x00, 0x9A, 0x00, 0x00, 0x00, 0x00,
                0x1F, 0xCA, 0x0E, 0x00,
            ]
        );
        assert_eq!(
            out.relocs,
            vec![
                AsmReloc {
                    offset: 2,
                    kind: AsmRelocKind::Seg16,
                    symbol: "__RUST16_DGROUP".into(),
                    addend: 0
                },
                AsmReloc {
                    offset: 7,
                    kind: AsmRelocKind::Near16,
                    symbol: "DRIVER_STATE".into(),
                    addend: 0
                },
                AsmReloc {
                    offset: 10,
                    kind: AsmRelocKind::Far32,
                    symbol: "enable_impl".into(),
                    addend: 0
                },
            ]
        );

        // TSR ISR vector installation: `seg isr` -> `Seg16`, `offset isr` -> `CodeOff16` (same CODE seg),
        // while bare `mov bx, isr` keeps `Thunk16` for Rust `fn()` pointers.
        let isr_out = assemble_16_with_syms(
            "mov ax, seg my_isr; mov dx, offset my_isr; mov bx, my_isr",
            AsmSyntax::Intel,
            false,
            false,
            false,
            |s| (s == "my_isr").then_some(AsmRelocKind::Far32),
        )
        .unwrap();
        assert_eq!(
            isr_out.relocs,
            vec![
                AsmReloc {
                    offset: 1,
                    kind: AsmRelocKind::Seg16,
                    symbol: "my_isr".into(),
                    addend: 0
                },
                AsmReloc {
                    offset: 4,
                    kind: AsmRelocKind::CodeOff16,
                    symbol: "my_isr".into(),
                    addend: 0
                },
                AsmReloc {
                    offset: 7,
                    kind: AsmRelocKind::Thunk16,
                    symbol: "my_isr".into(),
                    addend: 0
                },
            ]
        );
    }
}
