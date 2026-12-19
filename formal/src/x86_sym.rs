//! Exact 16-bit real-mode 8086 operational semantics & symbolic execution engine.
//!
//! Decodes ACTUAL emitted 8086 machine-code bytes (from `backend/src/helpers.rs`,
//! `src/runtime.rs`, `backend/src/asm16.rs`, or linked binaries) and translates
//! execution into bit-exact SMT-LIB2 (`QF_BV` / `QF_ABV`) formulas with automatic
//! DAG sharing (`define-fun`) and min-PC path merging (no exponential path blowup).

use crate::smt::{SmtBuilder, bv_lit};
use std::collections::{BTreeMap, BTreeSet};

pub const REG_AX: usize = 0;
pub const REG_CX: usize = 1;
pub const REG_DX: usize = 2;
pub const REG_BX: usize = 3;
pub const REG_SP: usize = 4;
pub const REG_BP: usize = 5;
pub const REG_SI: usize = 6;
pub const REG_DI: usize = 7;

pub const SEG_ES: usize = 0;
pub const SEG_CS: usize = 1;
pub const SEG_SS: usize = 2;
pub const SEG_DS: usize = 3;

/// Symbolic 16-bit bitvector value (constant-folded whenever concrete).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Bv16 {
    Const(u16),
    Sym(String),
}

impl Bv16 {
    pub fn smt(&self) -> String {
        match self {
            Bv16::Const(v) => bv_lit(*v as u128, 16),
            Bv16::Sym(s) => s.clone(),
        }
    }
}

/// Symbolic 8-bit bitvector value (constant-folded whenever concrete).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Bv8 {
    Const(u8),
    Sym(String),
}

impl Bv8 {
    pub fn smt(&self) -> String {
        match self {
            Bv8::Const(v) => bv_lit(*v as u128, 8),
            Bv8::Sym(s) => s.clone(),
        }
    }
}

/// Symbolic boolean (flags, path conditions).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum SymBool {
    Const(bool),
    Sym(String),
}

impl SymBool {
    pub fn smt(&self) -> String {
        match self {
            SymBool::Const(true) => "true".into(),
            SymBool::Const(false) => "false".into(),
            SymBool::Sym(s) => s.clone(),
        }
    }
}

/// Memory addressing model for the symbolic executor.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MemModel {
    /// Single 64 KiB DGROUP byte array `(Array (_ BitVec 16) (_ BitVec 8))`.
    /// Requires `DS == SS` (verified dynamically whenever segment differs!).
    Flat16,
    /// Pure `QF_BV` concrete-slot 16-bit memory (no SMT `Array` theory at all!).
    /// Every concrete address reads/writes an individual `(_ BitVec 8)` variable; fails
    /// immediately if any symbolic-address access is attempted (sound & 100x faster for stack frames).
    Flat16Bv,
    /// Full 16:16 segmented byte array `(Array (_ BitVec 32) (_ BitVec 8))` keyed by `(concat seg16 off16)`.
    /// Used for `RT.OBJ` far memory (`ES` != `DS`/`SS`) and interrupt dispatchers (`INT 21h/10h/16h/1Ah`).
    Segmented32,
}

/// Exact symbolic byte-addressable memory with sound concrete-address write overlay.
///
/// Any write to a concrete key `(seg, off)` (or `off` in `Flat16`) updates `overlay`.
/// Any read/write using a symbolic address flushes `overlay` into the SMT array `base`
/// first, guaranteeing 100% soundness with respect to arbitrary pointer aliasing while
/// keeping stack-frame computations in pure `QF_BV`!
#[derive(Clone, Debug)]
pub struct SymMem {
    pub model: MemModel,
    pub base: String,
    /// Pending concrete-address byte writes not yet flushed into `base`.
    /// Key is `off as u32` in `Flat16`, or `((seg as u32) << 16) | (off as u32)` in `Segmented32`.
    pub overlay: BTreeMap<u32, Bv8>,
    /// Optional observer for exact single-path footprint proofs. Every
    /// write is still applied. A path merge invalidates the trace.
    pub(crate) writes: Option<Vec<(Bv16, Bv16, Bv8)>>,
}

impl SymMem {
    pub fn new(smt: &mut SmtBuilder, model: MemModel, name: &str) -> Self {
        match model {
            MemModel::Flat16 => {
                smt.line(&format!(
                    "(declare-const {name} (Array (_ BitVec 16) (_ BitVec 8)))"
                ));
            }
            MemModel::Flat16Bv => {
                // Pure QF_BV: no Array declaration needed; concrete addresses are declared lazily.
            }
            MemModel::Segmented32 => {
                smt.line(&format!(
                    "(declare-const {name} (Array (_ BitVec 32) (_ BitVec 8)))"
                ));
            }
        }
        Self {
            model,
            base: name.to_string(),
            overlay: BTreeMap::new(),
            writes: None,
        }
    }

    pub fn addr_bits(&self) -> u32 {
        match self.model {
            MemModel::Flat16 | MemModel::Flat16Bv => 16,
            MemModel::Segmented32 => 32,
        }
    }

    fn flush_to_array(&mut self, smt: &mut SmtBuilder) {
        if self.model == MemModel::Flat16Bv {
            panic!("Flat16Bv cannot flush to SMT Array (symbolic memory address encountered)");
        }
        if self.overlay.is_empty() {
            return;
        }
        let bits = self.addr_bits();
        let mut expr = self.base.clone();
        for (&k, v) in &self.overlay {
            let k_lit = bv_lit(k as u128, bits);
            expr = format!("(store {expr} {k_lit} {})", v.smt());
        }
        let fresh = smt.fresh("mem");
        smt.line(&format!(
            "(define-fun {fresh} () (Array (_ BitVec {bits}) (_ BitVec 8)) {expr})"
        ));
        self.base = fresh;
        self.overlay.clear();
    }

    fn concrete_key(&self, seg: &Bv16, off: &Bv16) -> Option<u32> {
        match self.model {
            MemModel::Flat16 | MemModel::Flat16Bv => match off {
                Bv16::Const(o) => Some(*o as u32),
                Bv16::Sym(_) => None,
            },
            MemModel::Segmented32 => match (seg, off) {
                (Bv16::Const(s), Bv16::Const(o)) => Some(((*s as u32) << 16) | (*o as u32)),
                _ => None,
            },
        }
    }

    fn smt_addr(&self, seg: &Bv16, off: &Bv16) -> String {
        match self.model {
            MemModel::Flat16 | MemModel::Flat16Bv => off.smt(),
            MemModel::Segmented32 => format!("(concat {} {})", seg.smt(), off.smt()),
        }
    }

    pub fn read_u8(&mut self, smt: &mut SmtBuilder, seg: &Bv16, off: &Bv16) -> Bv8 {
        if let Some(k) = self.concrete_key(seg, off) {
            if let Some(v) = self.overlay.get(&k) {
                return v.clone();
            }
            if self.model == MemModel::Flat16Bv {
                let sym = smt.fresh(&format!("{}_u{k:04x}", self.base));
                smt.declare_bv(&sym, 8);
                let v = Bv8::Sym(sym);
                self.overlay.insert(k, v.clone());
                return v;
            }
            let addr = bv_lit(k as u128, self.addr_bits());
            let fresh = smt.fresh("b");
            smt.define_bv(&fresh, 8, &format!("(select {} {addr})", self.base));
            return Bv8::Sym(fresh);
        }
        self.flush_to_array(smt);
        let addr = self.smt_addr(seg, off);
        let fresh = smt.fresh("b");
        smt.define_bv(&fresh, 8, &format!("(select {} {addr})", self.base));
        Bv8::Sym(fresh)
    }

    pub fn write_u8(&mut self, smt: &mut SmtBuilder, seg: &Bv16, off: &Bv16, val: Bv8) {
        if let Some(writes) = &mut self.writes {
            writes.push((seg.clone(), off.clone(), val.clone()));
        }
        if let Some(k) = self.concrete_key(seg, off) {
            self.overlay.insert(k, val);
            return;
        }
        // In the segmented model concat(seg,off) cannot intersect a
        // different known segment, even for a symbolic offset. Keeping
        // those cached bytes avoids reloading a known stack via SELECT.
        let disjoint = matches!((self.model, seg),
            (MemModel::Segmented32, Bv16::Const(s))
                if self.overlay.keys().all(|key| key >> 16 != u32::from(*s)));
        if !disjoint {
            self.flush_to_array(smt);
        }
        let bits = self.addr_bits();
        let addr = self.smt_addr(seg, off);
        let fresh = smt.fresh("mem");
        smt.line(&format!(
            "(define-fun {fresh} () (Array (_ BitVec {bits}) (_ BitVec 8)) (store {} {addr} {}))",
            self.base,
            val.smt()
        ));
        self.base = fresh;
    }

    pub fn read_u16(&mut self, smt: &mut SmtBuilder, seg: &Bv16, off: &Bv16) -> Bv16 {
        let lo = self.read_u8(smt, seg, off);
        let off1 = bv16_add_const(smt, off, 1);
        let hi = self.read_u8(smt, seg, &off1);
        bv16_from_bytes(smt, lo, hi)
    }

    pub fn write_u16(&mut self, smt: &mut SmtBuilder, seg: &Bv16, off: &Bv16, val: &Bv16) {
        let lo = bv16_lo(smt, val);
        let hi = bv16_hi(smt, val);
        let off1 = bv16_add_const(smt, off, 1);
        self.write_u8(smt, seg, off, lo);
        self.write_u8(smt, seg, &off1, hi);
    }

    /// Materialize the complete SMT array expression representing this memory state.
    pub fn as_smt_array(&mut self, smt: &mut SmtBuilder) -> String {
        self.flush_to_array(smt);
        self.base.clone()
    }
}

/// Exact 8086 CPU flags.
#[derive(Clone, Debug)]
pub struct Flags16 {
    pub cf: SymBool,
    pub pf: SymBool,
    pub zf: SymBool,
    pub sf: SymBool,
    pub if_: SymBool,
    pub df: SymBool,
    pub of: SymBool,
    /// Preserved opaque bits (AF / reserved bits) so `PUSHF; POPF` is bit-exact.
    pub extra: Bv16,
}

impl Flags16 {
    pub fn fresh_symbolic(smt: &mut SmtBuilder, prefix: &str) -> Self {
        let extra_n = format!("{prefix}_extra");
        smt.declare_bv(&extra_n, 16);
        let mut mk = |f: &str| {
            let n = format!("{prefix}_{f}");
            smt.declare_bool(&n);
            SymBool::Sym(n)
        };
        Self {
            cf: mk("cf"),
            pf: mk("pf"),
            zf: mk("zf"),
            sf: mk("sf"),
            if_: mk("if"),
            df: mk("df"),
            of: mk("of"),
            extra: Bv16::Sym(extra_n),
        }
    }

    /// Pack flags into the standard 16-bit 8086 FLAGS word.
    pub fn pack(&self, smt: &mut SmtBuilder) -> Bv16 {
        // Mask out CF(0), PF(2), ZF(6), SF(7), IF(9), DF(10), OF(11) from extra, then OR in flag bits.
        // Mask of preserved bits = !(0x0EC5) = 0xF13A (preserving AF bit 4 = 0x0010; bit 1 always 1 -> OR 0x0002).
        let bit = |b: &SymBool, mask: u16| -> String {
            format!("(ite {} {} #x0000)", b.smt(), bv_lit(mask as u128, 16))
        };
        let expr = format!(
            "(bvor (bvand {} #xf13a) #x0002 {} {} {} {} {} {} {})",
            self.extra.smt(),
            bit(&self.cf, 1 << 0),
            bit(&self.pf, 1 << 2),
            bit(&self.zf, 1 << 6),
            bit(&self.sf, 1 << 7),
            bit(&self.if_, 1 << 9),
            bit(&self.df, 1 << 10),
            bit(&self.of, 1 << 11),
        );
        let n = smt.fresh("flags");
        smt.define_bv(&n, 16, &expr);
        Bv16::Sym(n)
    }

    /// Unpack a 16-bit FLAGS word into individual flag booleans + extra bits.
    pub fn unpack(smt: &mut SmtBuilder, word: &Bv16) -> Self {
        let get_bit = |smt: &mut SmtBuilder, bit: u32| -> SymBool {
            match word {
                Bv16::Const(v) => SymBool::Const(((v >> bit) & 1) != 0),
                Bv16::Sym(s) => {
                    let n = smt.fresh("f");
                    smt.define_bool(&n, &format!("(= ((_ extract {bit} {bit}) {s}) #b1)"));
                    SymBool::Sym(n)
                }
            }
        };
        Self {
            cf: get_bit(smt, 0),
            pf: get_bit(smt, 2),
            zf: get_bit(smt, 6),
            sf: get_bit(smt, 7),
            if_: get_bit(smt, 9),
            df: get_bit(smt, 10),
            of: get_bit(smt, 11),
            extra: word.clone(),
        }
    }
}

/// Complete 16-bit real-mode 8086 symbolic execution state.
#[derive(Clone, Debug)]
pub struct CpuState {
    pub regs: [Bv16; 8],
    pub segs: [Bv16; 4],
    pub flags: Flags16,
    pub mem: SymMem,
    pub path_cond: SymBool,
    /// Optional log of software interrupt invocations `(vector, pre_regs, pre_segs, pre_flags_word)`.
    pub int_log: Vec<IntEvent>,
}

#[derive(Clone, Debug)]
pub struct Mul16Event {
    pub ax_in: Bv16,
    pub src_in: Bv16,
    pub prod_sym: String,
}

#[derive(Clone, Debug)]
pub struct IntEvent {
    pub vector: u8,
    pub regs_in: [Bv16; 8],
    pub segs_in: [Bv16; 4],
    pub df_in: SymBool,
    pub path_cond: SymBool,
}

/// Outcome of executing a 16-bit function symbolically from entry to `RETF`/`RET`/abort.
#[derive(Clone, Debug)]
pub struct ExecSummary {
    /// Merged state across all normal-return (`RETF` / `RET`) paths, if any path returned.
    pub returned: Option<CpuState>,
    /// Condition under which `rust16_abort` (or a registered abort far-call target) was invoked.
    pub aborted: SymBool,
    /// Condition under which CPU divide-by-zero / quotient-overflow trap occurred.
    pub trapped: SymBool,
    /// Condition under which a symbolic loop exceeded `max_backedge_visits`.
    /// Must be proved `UNSAT` (identically `false`) for bounded unrolling to be 100% sound!
    pub unroll_overflow: SymBool,
    /// Ordered log of hardware 16x16->32 `MUL` instructions when `abstract_mul16` is enabled.
    pub mul16_log: Vec<Mul16Event>,
    /// Ordered log of x87 control words loaded via `FLDCW` (`D9 /5`) when `x87_present == Some(true)`.
    pub x87_cw_loads: Vec<Bv16>,
    /// Total symbolic instructions executed across all visited PCs.
    pub steps_executed: usize,
}

/// Configuration for running symbolic execution on a code buffer.
/// Software interrupt hook callback invoked when symbolic execution hits `INT imm8`.
pub type IntHandler<'a> = &'a dyn Fn(&mut SmtBuilder, &mut CpuState, u8);

pub struct ExecConfig<'a> {
    pub code: &'a [u8],
    pub entry_pc: usize,
    /// Map from code offset of `0x9A` far-call operand (i.e. `call_pc + 1`) to symbol name.
    pub far_calls: BTreeMap<usize, String>,
    /// Maximum instruction steps before failing (prevents accidental infinite loops).
    pub max_steps: usize,
    /// Optional software interrupt handler: mutates state when `INT imm8` executes.
    pub int_handler: Option<IntHandler<'a>>,
    /// Whether `Flat16` strictly rejects accesses using `ES` or `CS` segment overrides.
    pub strict_flat_seg: bool,
    /// Whether `RET` (near `0xC3`) terminates top-level execution (in addition to `RETF` `0xCB`).
    pub stop_on_near_ret: bool,
    /// When true, each `MUL r/m16` (`0xF7 /4`) introduces a fresh 32-bit symbolic product
    /// variable `mul16_p_k` and logs `(ax_in, src_in, mul16_p_k)` in `ExecSummary::mul16_log`
    /// (zero Ackermannization, pure `QF_BV`!).
    pub abstract_mul16: bool,
    /// Optional per-back-edge unroll limit for symbolic-count bounded loops (e.g., `Some(32)`
    /// for IEEE-754 `f32` normalization/alignment loops). Any path exceeding the bound is
    /// accumulated into `ExecSummary::unroll_overflow` so the solver proves it unreachable!
    pub max_backedge_visits: Option<usize>,
    /// When `Some(top_sp)`, `RETF` (`0xCB`) executes real nested 8086 far-return (`pop IP; pop CS;
    /// CS = ret_cs; jump IP`) whenever `SP != top_sp`, and returns from top-level when `SP == top_sp`.
    pub nested_retf_top_sp: Option<u16>,
    /// Optional non-wait x87 probe model (`DB E3` `FNINIT`, `DD /7` `FNSTSW`, `D9 /7` `FNSTCW`,
    /// `D9 /5` `FLDCW`). `None` strictly rejects ALL x87 (`D8..DF`) & `WAIT` (`9B`) opcodes!
    pub x87_present: Option<bool>,
}

impl<'a> ExecConfig<'a> {
    pub fn new(code: &'a [u8], entry_pc: usize) -> Self {
        Self {
            code,
            entry_pc,
            far_calls: BTreeMap::new(),
            max_steps: 50_000,
            int_handler: None,
            strict_flat_seg: true,
            stop_on_near_ret: false,
            abstract_mul16: false,
            max_backedge_visits: None,
            nested_retf_top_sp: None,
            x87_present: None,
        }
    }
}

// ============================================================================
// Pure Bitvector & Boolean Builders (with exact constant folding + DAG sharing)
// ============================================================================

pub fn bool_not(smt: &mut SmtBuilder, a: &SymBool) -> SymBool {
    match a {
        SymBool::Const(b) => SymBool::Const(!b),
        SymBool::Sym(s) => {
            let n = smt.fresh("not");
            smt.define_bool(&n, &format!("(not {s})"));
            SymBool::Sym(n)
        }
    }
}

pub fn bool_and(smt: &mut SmtBuilder, a: &SymBool, b: &SymBool) -> SymBool {
    match (a, b) {
        (SymBool::Const(false), _) | (_, SymBool::Const(false)) => SymBool::Const(false),
        (SymBool::Const(true), x) | (x, SymBool::Const(true)) => x.clone(),
        (SymBool::Sym(x), SymBool::Sym(y)) if x == y => a.clone(),
        (SymBool::Sym(x), SymBool::Sym(y)) => {
            let n = smt.fresh("and");
            smt.define_bool(&n, &format!("(and {x} {y})"));
            SymBool::Sym(n)
        }
    }
}

pub fn bool_or(smt: &mut SmtBuilder, a: &SymBool, b: &SymBool) -> SymBool {
    match (a, b) {
        (SymBool::Const(true), _) | (_, SymBool::Const(true)) => SymBool::Const(true),
        (SymBool::Const(false), x) | (x, SymBool::Const(false)) => x.clone(),
        (SymBool::Sym(x), SymBool::Sym(y)) if x == y => a.clone(),
        (SymBool::Sym(x), SymBool::Sym(y)) => {
            let n = smt.fresh("or");
            smt.define_bool(&n, &format!("(or {x} {y})"));
            SymBool::Sym(n)
        }
    }
}

pub fn bool_xor(smt: &mut SmtBuilder, a: &SymBool, b: &SymBool) -> SymBool {
    match (a, b) {
        (SymBool::Const(x), SymBool::Const(y)) => SymBool::Const(x ^ y),
        (SymBool::Const(false), x) | (x, SymBool::Const(false)) => x.clone(),
        (SymBool::Const(true), x) | (x, SymBool::Const(true)) => bool_not(smt, x),
        (SymBool::Sym(x), SymBool::Sym(y)) if x == y => SymBool::Const(false),
        (SymBool::Sym(x), SymBool::Sym(y)) => {
            let n = smt.fresh("xor");
            smt.define_bool(&n, &format!("(xor {x} {y})"));
            SymBool::Sym(n)
        }
    }
}

pub fn bool_ite(smt: &mut SmtBuilder, c: &SymBool, t: &SymBool, e: &SymBool) -> SymBool {
    if t == e {
        return t.clone();
    }
    match c {
        SymBool::Const(true) => t.clone(),
        SymBool::Const(false) => e.clone(),
        SymBool::Sym(cs) => {
            let n = smt.fresh("bite");
            smt.define_bool(&n, &format!("(ite {cs} {} {})", t.smt(), e.smt()));
            SymBool::Sym(n)
        }
    }
}

pub fn bv16_ite(smt: &mut SmtBuilder, c: &SymBool, t: &Bv16, e: &Bv16) -> Bv16 {
    if t == e {
        return t.clone();
    }
    match c {
        SymBool::Const(true) => t.clone(),
        SymBool::Const(false) => e.clone(),
        SymBool::Sym(cs) => {
            let n = smt.fresh("wite");
            smt.define_bv(&n, 16, &format!("(ite {cs} {} {})", t.smt(), e.smt()));
            Bv16::Sym(n)
        }
    }
}

pub fn bv8_ite(smt: &mut SmtBuilder, c: &SymBool, t: &Bv8, e: &Bv8) -> Bv8 {
    if t == e {
        return t.clone();
    }
    match c {
        SymBool::Const(true) => t.clone(),
        SymBool::Const(false) => e.clone(),
        SymBool::Sym(cs) => {
            let n = smt.fresh("byite");
            smt.define_bv(&n, 8, &format!("(ite {cs} {} {})", t.smt(), e.smt()));
            Bv8::Sym(n)
        }
    }
}

pub fn bv16_lo(smt: &mut SmtBuilder, v: &Bv16) -> Bv8 {
    match v {
        Bv16::Const(x) => Bv8::Const(*x as u8),
        Bv16::Sym(s) => {
            if let Some([Some(b), _]) = smt.word_parts.get(s) {
                return Bv8::Const(*b);
            }
            let n = smt.fresh("lo");
            smt.define_bv(&n, 8, &format!("((_ extract 7 0) {s})"));
            Bv8::Sym(n)
        }
    }
}

pub fn bv16_hi(smt: &mut SmtBuilder, v: &Bv16) -> Bv8 {
    match v {
        Bv16::Const(x) => Bv8::Const((*x >> 8) as u8),
        Bv16::Sym(s) => {
            if let Some([_, Some(b)]) = smt.word_parts.get(s) {
                return Bv8::Const(*b);
            }
            let n = smt.fresh("hi");
            smt.define_bv(&n, 8, &format!("((_ extract 15 8) {s})"));
            Bv8::Sym(n)
        }
    }
}

pub fn bv16_from_bytes(smt: &mut SmtBuilder, lo: Bv8, hi: Bv8) -> Bv16 {
    match (lo, hi) {
        (Bv8::Const(l), Bv8::Const(h)) => Bv16::Const(u16::from_le_bytes([l, h])),
        (l, h) => {
            let n = smt.fresh("w");
            smt.define_bv(&n, 16, &format!("(concat {} {})", h.smt(), l.smt()));
            let parts = [l, h].map(|b| match b {
                Bv8::Const(x) => Some(x),
                Bv8::Sym(_) => None,
            });
            if parts != [None, None] {
                smt.word_parts.insert(n.clone(), parts);
            }
            Bv16::Sym(n)
        }
    }
}

pub fn bv16_add_const(smt: &mut SmtBuilder, v: &Bv16, delta: u16) -> Bv16 {
    if delta == 0 {
        return v.clone();
    }
    match v {
        Bv16::Const(x) => Bv16::Const(x.wrapping_add(delta)),
        Bv16::Sym(s) => {
            let n = smt.fresh("ea");
            smt.define_bv(
                &n,
                16,
                &format!("(bvadd {s} {})", bv_lit(delta as u128, 16)),
            );
            Bv16::Sym(n)
        }
    }
}

pub fn bv16_add(smt: &mut SmtBuilder, a: &Bv16, b: &Bv16) -> Bv16 {
    match (a, b) {
        (Bv16::Const(x), Bv16::Const(y)) => Bv16::Const(x.wrapping_add(*y)),
        (Bv16::Const(0), x) | (x, Bv16::Const(0)) => x.clone(),
        _ => {
            let n = smt.fresh("ea");
            smt.define_bv(&n, 16, &format!("(bvadd {} {})", a.smt(), b.smt()));
            Bv16::Sym(n)
        }
    }
}

fn parity_u8_const(v: u8) -> bool {
    v.count_ones().is_multiple_of(2)
}

fn parity_u8_sym(smt: &mut SmtBuilder, byte_expr: &str) -> SymBool {
    let mut terms = Vec::with_capacity(8);
    for i in 0..8 {
        terms.push(format!("(= ((_ extract {i} {i}) {byte_expr}) #b1)"));
    }
    // Even parity = !(b0 ^ b1 ^ ... ^ b7)
    let mut acc = terms[0].clone();
    for t in &terms[1..] {
        acc = format!("(xor {acc} {t})");
    }
    let n = smt.fresh("pf");
    smt.define_bool(&n, &format!("(not {acc})"));
    SymBool::Sym(n)
}

fn set_szp_16(smt: &mut SmtBuilder, flags: &mut Flags16, res: &Bv16) {
    match res {
        Bv16::Const(v) => {
            flags.zf = SymBool::Const(*v == 0);
            flags.sf = SymBool::Const((*v & 0x8000) != 0);
            flags.pf = SymBool::Const(parity_u8_const(*v as u8));
        }
        Bv16::Sym(s) => {
            let z = smt.fresh("zf");
            smt.define_bool(&z, &format!("(= {s} #x0000)"));
            let sf = smt.fresh("sf");
            smt.define_bool(&sf, &format!("(= ((_ extract 15 15) {s}) #b1)"));
            flags.zf = SymBool::Sym(z);
            flags.sf = SymBool::Sym(sf);
            flags.pf = parity_u8_sym(smt, &format!("((_ extract 7 0) {s})"));
        }
    }
}

fn set_szp_8(smt: &mut SmtBuilder, flags: &mut Flags16, res: &Bv8) {
    match res {
        Bv8::Const(v) => {
            flags.zf = SymBool::Const(*v == 0);
            flags.sf = SymBool::Const((*v & 0x80) != 0);
            flags.pf = SymBool::Const(parity_u8_const(*v));
        }
        Bv8::Sym(s) => {
            let z = smt.fresh("zf");
            smt.define_bool(&z, &format!("(= {s} #x00)"));
            let sf = smt.fresh("sf");
            smt.define_bool(&sf, &format!("(= ((_ extract 7 7) {s}) #b1)"));
            flags.zf = SymBool::Sym(z);
            flags.sf = SymBool::Sym(sf);
            flags.pf = parity_u8_sym(smt, s);
        }
    }
}

// ============================================================================
// Exact 8086 ALU Operations (8-bit and 16-bit)
// ============================================================================

fn alu16_add_adc(
    smt: &mut SmtBuilder,
    flags: &mut Flags16,
    a: &Bv16,
    b: &Bv16,
    cin: &SymBool,
    update_cf: bool,
) -> Bv16 {
    if let (Bv16::Const(av), Bv16::Const(bv), SymBool::Const(c)) = (a, b, cin) {
        let sum = (*av as u32) + (*bv as u32) + (if *c { 1 } else { 0 });
        let res = sum as u16;
        if update_cf {
            flags.cf = SymBool::Const(sum > 0xFFFF);
        }
        let sa = (*av & 0x8000) != 0;
        let sb = (*bv & 0x8000) != 0;
        let sr = (res & 0x8000) != 0;
        flags.of = SymBool::Const((sa == sb) && (sr != sa));
        let rv = Bv16::Const(res);
        set_szp_16(smt, flags, &rv);
        return rv;
    }
    let c17 = match cin {
        SymBool::Const(false) => "(_ bv0 17)".to_string(),
        SymBool::Const(true) => "(_ bv1 17)".to_string(),
        SymBool::Sym(cs) => format!("(ite {cs} (_ bv1 17) (_ bv0 17))"),
    };
    let sum = smt.fresh("sum17");
    smt.define_bv(
        &sum,
        17,
        &format!(
            "(bvadd ((_ zero_extend 1) {}) ((_ zero_extend 1) {}) {c17})",
            a.smt(),
            b.smt()
        ),
    );
    let res = smt.fresh("w");
    smt.define_bv(&res, 16, &format!("((_ extract 15 0) {sum})"));
    if update_cf {
        let cf = smt.fresh("cf");
        smt.define_bool(&cf, &format!("(= ((_ extract 16 16) {sum}) #b1)"));
        flags.cf = SymBool::Sym(cf);
    }
    let of = smt.fresh("of");
    smt.define_bool(
        &of,
        &format!(
            "(and (= ((_ extract 15 15) {}) ((_ extract 15 15) {})) (not (= ((_ extract 15 15) {res}) ((_ extract 15 15) {}))))",
            a.smt(),
            b.smt(),
            a.smt()
        ),
    );
    flags.of = SymBool::Sym(of);
    let rv = Bv16::Sym(res);
    set_szp_16(smt, flags, &rv);
    rv
}

fn alu16_sub_sbb(
    smt: &mut SmtBuilder,
    flags: &mut Flags16,
    a: &Bv16,
    b: &Bv16,
    cin: &SymBool,
    update_cf: bool,
) -> Bv16 {
    if let (Bv16::Const(av), Bv16::Const(bv), SymBool::Const(c)) = (a, b, cin) {
        let subtrahend = (*bv as u32) + (if *c { 1 } else { 0 });
        let borrow = (*av as u32) < subtrahend;
        let res = (*av).wrapping_sub(*bv).wrapping_sub(if *c { 1 } else { 0 });
        if update_cf {
            flags.cf = SymBool::Const(borrow);
        }
        let sa = (*av & 0x8000) != 0;
        let sb = (*bv & 0x8000) != 0;
        let sr = (res & 0x8000) != 0;
        flags.of = SymBool::Const((sa != sb) && (sr != sa));
        let rv = Bv16::Const(res);
        set_szp_16(smt, flags, &rv);
        return rv;
    }
    if matches!(cin, SymBool::Const(false)) {
        // Plain SUB/CMP: direct `bvsub` + `bvult` avoids 17-bit ripple-borrow circuits and
        // dramatically speeds up multi-word compare/subtract proofs in both Z3 and CVC5!
        let res = smt.fresh("w");
        smt.define_bv(&res, 16, &format!("(bvsub {} {})", a.smt(), b.smt()));
        if update_cf {
            let cf = smt.fresh("cf");
            smt.define_bool(&cf, &format!("(bvult {} {})", a.smt(), b.smt()));
            flags.cf = SymBool::Sym(cf);
        }
        let of = smt.fresh("of");
        smt.define_bool(
            &of,
            &format!(
                "(and (not (= ((_ extract 15 15) {}) ((_ extract 15 15) {}))) (not (= ((_ extract 15 15) {res}) ((_ extract 15 15) {}))))",
                a.smt(),
                b.smt(),
                a.smt()
            ),
        );
        flags.of = SymBool::Sym(of);
        let rv = Bv16::Sym(res);
        set_szp_16(smt, flags, &rv);
        return rv;
    }
    let c17 = match cin {
        SymBool::Const(false) => "(_ bv0 17)".to_string(),
        SymBool::Const(true) => "(_ bv1 17)".to_string(),
        SymBool::Sym(cs) => format!("(ite {cs} (_ bv1 17) (_ bv0 17))"),
    };
    let diff = smt.fresh("diff17");
    smt.define_bv(
        &diff,
        17,
        &format!(
            "(bvsub (bvsub ((_ zero_extend 1) {}) ((_ zero_extend 1) {})) {c17})",
            a.smt(),
            b.smt()
        ),
    );
    let res = smt.fresh("w");
    smt.define_bv(&res, 16, &format!("((_ extract 15 0) {diff})"));
    if update_cf {
        let cf = smt.fresh("cf");
        smt.define_bool(&cf, &format!("(= ((_ extract 16 16) {diff}) #b1)"));
        flags.cf = SymBool::Sym(cf);
    }
    let of = smt.fresh("of");
    smt.define_bool(
        &of,
        &format!(
            "(and (not (= ((_ extract 15 15) {}) ((_ extract 15 15) {}))) (not (= ((_ extract 15 15) {res}) ((_ extract 15 15) {}))))",
            a.smt(),
            b.smt(),
            a.smt()
        ),
    );
    flags.of = SymBool::Sym(of);
    let rv = Bv16::Sym(res);
    set_szp_16(smt, flags, &rv);
    rv
}

fn alu8_add_adc(
    smt: &mut SmtBuilder,
    flags: &mut Flags16,
    a: &Bv8,
    b: &Bv8,
    cin: &SymBool,
    update_cf: bool,
) -> Bv8 {
    if let (Bv8::Const(av), Bv8::Const(bv), SymBool::Const(c)) = (a, b, cin) {
        let sum = (*av as u16) + (*bv as u16) + (if *c { 1 } else { 0 });
        let res = sum as u8;
        if update_cf {
            flags.cf = SymBool::Const(sum > 0xFF);
        }
        let sa = (*av & 0x80) != 0;
        let sb = (*bv & 0x80) != 0;
        let sr = (res & 0x80) != 0;
        flags.of = SymBool::Const((sa == sb) && (sr != sa));
        let rv = Bv8::Const(res);
        set_szp_8(smt, flags, &rv);
        return rv;
    }
    let c9 = match cin {
        SymBool::Const(false) => "(_ bv0 9)".to_string(),
        SymBool::Const(true) => "(_ bv1 9)".to_string(),
        SymBool::Sym(cs) => format!("(ite {cs} (_ bv1 9) (_ bv0 9))"),
    };
    let sum = smt.fresh("sum9");
    smt.define_bv(
        &sum,
        9,
        &format!(
            "(bvadd ((_ zero_extend 1) {}) ((_ zero_extend 1) {}) {c9})",
            a.smt(),
            b.smt()
        ),
    );
    let res = smt.fresh("b");
    smt.define_bv(&res, 8, &format!("((_ extract 7 0) {sum})"));
    if update_cf {
        let cf = smt.fresh("cf");
        smt.define_bool(&cf, &format!("(= ((_ extract 8 8) {sum}) #b1)"));
        flags.cf = SymBool::Sym(cf);
    }
    let of = smt.fresh("of");
    smt.define_bool(
        &of,
        &format!(
            "(and (= ((_ extract 7 7) {}) ((_ extract 7 7) {})) (not (= ((_ extract 7 7) {res}) ((_ extract 7 7) {}))))",
            a.smt(),
            b.smt(),
            a.smt()
        ),
    );
    flags.of = SymBool::Sym(of);
    let rv = Bv8::Sym(res);
    set_szp_8(smt, flags, &rv);
    rv
}

fn alu8_sub_sbb(
    smt: &mut SmtBuilder,
    flags: &mut Flags16,
    a: &Bv8,
    b: &Bv8,
    cin: &SymBool,
    update_cf: bool,
) -> Bv8 {
    if let (Bv8::Const(av), Bv8::Const(bv), SymBool::Const(c)) = (a, b, cin) {
        let subtrahend = (*bv as u16) + (if *c { 1 } else { 0 });
        let borrow = (*av as u16) < subtrahend;
        let res = (*av).wrapping_sub(*bv).wrapping_sub(if *c { 1 } else { 0 });
        if update_cf {
            flags.cf = SymBool::Const(borrow);
        }
        let sa = (*av & 0x80) != 0;
        let sb = (*bv & 0x80) != 0;
        let sr = (res & 0x80) != 0;
        flags.of = SymBool::Const((sa != sb) && (sr != sa));
        let rv = Bv8::Const(res);
        set_szp_8(smt, flags, &rv);
        return rv;
    }
    let c9 = match cin {
        SymBool::Const(false) => "(_ bv0 9)".to_string(),
        SymBool::Const(true) => "(_ bv1 9)".to_string(),
        SymBool::Sym(cs) => format!("(ite {cs} (_ bv1 9) (_ bv0 9))"),
    };
    let diff = smt.fresh("diff9");
    smt.define_bv(
        &diff,
        9,
        &format!(
            "(bvsub (bvsub ((_ zero_extend 1) {}) ((_ zero_extend 1) {})) {c9})",
            a.smt(),
            b.smt()
        ),
    );
    let res = smt.fresh("b");
    smt.define_bv(&res, 8, &format!("((_ extract 7 0) {diff})"));
    if update_cf {
        let cf = smt.fresh("cf");
        smt.define_bool(&cf, &format!("(= ((_ extract 8 8) {diff}) #b1)"));
        flags.cf = SymBool::Sym(cf);
    }
    let of = smt.fresh("of");
    smt.define_bool(
        &of,
        &format!(
            "(and (not (= ((_ extract 7 7) {}) ((_ extract 7 7) {}))) (not (= ((_ extract 7 7) {res}) ((_ extract 7 7) {}))))",
            a.smt(),
            b.smt(),
            a.smt()
        ),
    );
    flags.of = SymBool::Sym(of);
    let rv = Bv8::Sym(res);
    set_szp_8(smt, flags, &rv);
    rv
}

fn alu16_logic(smt: &mut SmtBuilder, flags: &mut Flags16, op: &str, a: &Bv16, b: &Bv16) -> Bv16 {
    let rv = match (a, b) {
        (Bv16::Const(av), Bv16::Const(bv)) => Bv16::Const(match op {
            "bvand" => av & bv,
            "bvor" => av | bv,
            "bvxor" => av ^ bv,
            _ => unreachable!(),
        }),
        _ if op == "bvxor" && a == b => Bv16::Const(0),
        _ if op == "bvand" && matches!(b, Bv16::Const(0)) => Bv16::Const(0),
        _ if op == "bvor" && matches!(b, Bv16::Const(0)) => a.clone(),
        _ => {
            let n = smt.fresh("w");
            smt.define_bv(&n, 16, &format!("({op} {} {})", a.smt(), b.smt()));
            Bv16::Sym(n)
        }
    };
    flags.cf = SymBool::Const(false);
    flags.of = SymBool::Const(false);
    set_szp_16(smt, flags, &rv);
    rv
}

fn alu8_logic(smt: &mut SmtBuilder, flags: &mut Flags16, op: &str, a: &Bv8, b: &Bv8) -> Bv8 {
    let rv = match (a, b) {
        (Bv8::Const(av), Bv8::Const(bv)) => Bv8::Const(match op {
            "bvand" => av & bv,
            "bvor" => av | bv,
            "bvxor" => av ^ bv,
            _ => unreachable!(),
        }),
        _ if op == "bvxor" && a == b => Bv8::Const(0),
        _ if op == "bvand" && matches!(b, Bv8::Const(0)) => Bv8::Const(0),
        _ if op == "bvor" && matches!(b, Bv8::Const(0)) => a.clone(),
        _ => {
            let n = smt.fresh("b");
            smt.define_bv(&n, 8, &format!("({op} {} {})", a.smt(), b.smt()));
            Bv8::Sym(n)
        }
    };
    flags.cf = SymBool::Const(false);
    flags.of = SymBool::Const(false);
    set_szp_8(smt, flags, &rv);
    rv
}

fn alu16_op(
    smt: &mut SmtBuilder,
    flags: &mut Flags16,
    kind: u8,
    a: &Bv16,
    b: &Bv16,
) -> Option<Bv16> {
    let old_cf = flags.cf.clone();
    match kind {
        0 => Some(alu16_add_adc(
            smt,
            flags,
            a,
            b,
            &SymBool::Const(false),
            true,
        )),
        1 => Some(alu16_logic(smt, flags, "bvor", a, b)),
        2 => Some(alu16_add_adc(smt, flags, a, b, &old_cf, true)),
        3 => Some(alu16_sub_sbb(smt, flags, a, b, &old_cf, true)),
        4 => Some(alu16_logic(smt, flags, "bvand", a, b)),
        5 => Some(alu16_sub_sbb(
            smt,
            flags,
            a,
            b,
            &SymBool::Const(false),
            true,
        )),
        6 => Some(alu16_logic(smt, flags, "bvxor", a, b)),
        7 => {
            let _ = alu16_sub_sbb(smt, flags, a, b, &SymBool::Const(false), true);
            None
        }
        _ => unreachable!(),
    }
}

fn alu8_op(smt: &mut SmtBuilder, flags: &mut Flags16, kind: u8, a: &Bv8, b: &Bv8) -> Option<Bv8> {
    let old_cf = flags.cf.clone();
    match kind {
        0 => Some(alu8_add_adc(smt, flags, a, b, &SymBool::Const(false), true)),
        1 => Some(alu8_logic(smt, flags, "bvor", a, b)),
        2 => Some(alu8_add_adc(smt, flags, a, b, &old_cf, true)),
        3 => Some(alu8_sub_sbb(smt, flags, a, b, &old_cf, true)),
        4 => Some(alu8_logic(smt, flags, "bvand", a, b)),
        5 => Some(alu8_sub_sbb(smt, flags, a, b, &SymBool::Const(false), true)),
        6 => Some(alu8_logic(smt, flags, "bvxor", a, b)),
        7 => {
            let _ = alu8_sub_sbb(smt, flags, a, b, &SymBool::Const(false), true);
            None
        }
        _ => unreachable!(),
    }
}

fn shift16_by_1(
    smt: &mut SmtBuilder,
    flags: &mut Flags16,
    kind: u8,
    v: &Bv16,
) -> Result<Bv16, String> {
    let old_cf = flags.cf.clone();
    if let Bv16::Const(x) = v {
        let can_fold = !matches!(kind, 2 | 3) || matches!(old_cf, SymBool::Const(_));
        if can_fold {
            let c = matches!(old_cf, SymBool::Const(true));
            let (res, new_cf, new_of, szp) = match kind {
                0 => {
                    let nc = (x & 0x8000) != 0;
                    let r = x.rotate_left(1);
                    (r, nc, ((r & 0x8000) != 0) ^ nc, false)
                }
                1 => {
                    let nc = (x & 1) != 0;
                    let r = x.rotate_right(1);
                    (r, nc, (((r >> 15) ^ (r >> 14)) & 1) != 0, false)
                }
                2 => {
                    let nc = (x & 0x8000) != 0;
                    let r = (x << 1) | if c { 1 } else { 0 };
                    (r, nc, ((r & 0x8000) != 0) ^ nc, false)
                }
                3 => {
                    let nc = (x & 1) != 0;
                    let r = (x >> 1) | if c { 0x8000 } else { 0 };
                    (r, nc, (((r >> 15) ^ (r >> 14)) & 1) != 0, false)
                }
                4 => {
                    let nc = (x & 0x8000) != 0;
                    let r = x << 1;
                    (r, nc, ((r & 0x8000) != 0) ^ nc, true)
                }
                5 => {
                    let nc = (x & 1) != 0;
                    let r = x >> 1;
                    (r, nc, (x & 0x8000) != 0, true)
                }
                7 => {
                    let nc = (x & 1) != 0;
                    let r = ((*x as i16) >> 1) as u16;
                    (r, nc, false, true)
                }
                _ => return Err(format!("invalid 8086 shift kind /{kind}")),
            };
            flags.cf = SymBool::Const(new_cf);
            flags.of = SymBool::Const(new_of);
            let rv = Bv16::Const(res);
            if szp {
                set_szp_16(smt, flags, &rv);
            }
            return Ok(rv);
        }
    }
    let vs = v.smt();
    let msb = smt.fresh("msb");
    smt.define_bool(&msb, &format!("(= ((_ extract 15 15) {vs}) #b1)"));
    let lsb = smt.fresh("lsb");
    smt.define_bool(&lsb, &format!("(= ((_ extract 0 0) {vs}) #b1)"));
    let msb_b = SymBool::Sym(msb);
    let lsb_b = SymBool::Sym(lsb);

    let cf_bit = match &old_cf {
        SymBool::Const(false) => "#b0".to_string(),
        SymBool::Const(true) => "#b1".to_string(),
        SymBool::Sym(s) => format!("(ite {s} #b1 #b0)"),
    };

    let res = smt.fresh("sh16");
    let (new_cf, new_of, szp) = match kind {
        0 => {
            smt.define_bv(
                &res,
                16,
                &format!("(concat ((_ extract 14 0) {vs}) ((_ extract 15 15) {vs}))"),
            );
            let r_msb = smt.fresh("rmsb");
            smt.define_bool(&r_msb, &format!("(= ((_ extract 15 15) {res}) #b1)"));
            let of = bool_xor(smt, &SymBool::Sym(r_msb), &msb_b);
            (msb_b, of, false)
        }
        1 => {
            smt.define_bv(
                &res,
                16,
                &format!("(concat ((_ extract 0 0) {vs}) ((_ extract 15 1) {vs}))"),
            );
            let b15 = smt.fresh("b15");
            let b14 = smt.fresh("b14");
            smt.define_bool(&b15, &format!("(= ((_ extract 15 15) {res}) #b1)"));
            smt.define_bool(&b14, &format!("(= ((_ extract 14 14) {res}) #b1)"));
            let of = bool_xor(smt, &SymBool::Sym(b15), &SymBool::Sym(b14));
            (lsb_b, of, false)
        }
        2 => {
            smt.define_bv(
                &res,
                16,
                &format!("(concat ((_ extract 14 0) {vs}) {cf_bit})"),
            );
            let r_msb = smt.fresh("rmsb");
            smt.define_bool(&r_msb, &format!("(= ((_ extract 15 15) {res}) #b1)"));
            let of = bool_xor(smt, &SymBool::Sym(r_msb), &msb_b);
            (msb_b, of, false)
        }
        3 => {
            smt.define_bv(
                &res,
                16,
                &format!("(concat {cf_bit} ((_ extract 15 1) {vs}))"),
            );
            let b15 = smt.fresh("b15");
            let b14 = smt.fresh("b14");
            smt.define_bool(&b15, &format!("(= ((_ extract 15 15) {res}) #b1)"));
            smt.define_bool(&b14, &format!("(= ((_ extract 14 14) {res}) #b1)"));
            let of = bool_xor(smt, &SymBool::Sym(b15), &SymBool::Sym(b14));
            (lsb_b, of, false)
        }
        4 => {
            smt.define_bv(&res, 16, &format!("(concat ((_ extract 14 0) {vs}) #b0)"));
            let r_msb = smt.fresh("rmsb");
            smt.define_bool(&r_msb, &format!("(= ((_ extract 15 15) {res}) #b1)"));
            let of = bool_xor(smt, &SymBool::Sym(r_msb), &msb_b);
            (msb_b, of, true)
        }
        5 => {
            smt.define_bv(&res, 16, &format!("(concat #b0 ((_ extract 15 1) {vs}))"));
            (lsb_b, msb_b, true)
        }
        7 => {
            smt.define_bv(
                &res,
                16,
                &format!("(concat ((_ extract 15 15) {vs}) ((_ extract 15 1) {vs}))"),
            );
            (lsb_b, SymBool::Const(false), true)
        }
        _ => return Err(format!("invalid 8086 shift kind /{kind}")),
    };
    flags.cf = new_cf;
    flags.of = new_of;
    let rv = Bv16::Sym(res);
    if szp {
        set_szp_16(smt, flags, &rv);
    }
    Ok(rv)
}

fn shift8_by_1(
    smt: &mut SmtBuilder,
    flags: &mut Flags16,
    kind: u8,
    v: &Bv8,
) -> Result<Bv8, String> {
    let old_cf = flags.cf.clone();
    if let Bv8::Const(x) = v {
        let can_fold = !matches!(kind, 2 | 3) || matches!(old_cf, SymBool::Const(_));
        if can_fold {
            let c = matches!(old_cf, SymBool::Const(true));
            let (res, new_cf, new_of, szp) = match kind {
                0 => {
                    let nc = (x & 0x80) != 0;
                    let r = x.rotate_left(1);
                    (r, nc, ((r & 0x80) != 0) ^ nc, false)
                }
                1 => {
                    let nc = (x & 1) != 0;
                    let r = x.rotate_right(1);
                    (r, nc, (((r >> 7) ^ (r >> 6)) & 1) != 0, false)
                }
                2 => {
                    let nc = (x & 0x80) != 0;
                    let r = (x << 1) | if c { 1 } else { 0 };
                    (r, nc, ((r & 0x80) != 0) ^ nc, false)
                }
                3 => {
                    let nc = (x & 1) != 0;
                    let r = (x >> 1) | if c { 0x80 } else { 0 };
                    (r, nc, (((r >> 7) ^ (r >> 6)) & 1) != 0, false)
                }
                4 => {
                    let nc = (x & 0x80) != 0;
                    let r = x << 1;
                    (r, nc, ((r & 0x80) != 0) ^ nc, true)
                }
                5 => {
                    let nc = (x & 1) != 0;
                    let r = x >> 1;
                    (r, nc, (x & 0x80) != 0, true)
                }
                7 => {
                    let nc = (x & 1) != 0;
                    let r = ((*x as i8) >> 1) as u8;
                    (r, nc, false, true)
                }
                _ => return Err(format!("invalid 8086 8-bit shift kind /{kind}")),
            };
            flags.cf = SymBool::Const(new_cf);
            flags.of = SymBool::Const(new_of);
            let rv = Bv8::Const(res);
            if szp {
                set_szp_8(smt, flags, &rv);
            }
            return Ok(rv);
        }
    }
    let vs = v.smt();
    let msb = smt.fresh("msb8");
    smt.define_bool(&msb, &format!("(= ((_ extract 7 7) {vs}) #b1)"));
    let lsb = smt.fresh("lsb8");
    smt.define_bool(&lsb, &format!("(= ((_ extract 0 0) {vs}) #b1)"));
    let msb_b = SymBool::Sym(msb);
    let lsb_b = SymBool::Sym(lsb);
    let cf_bit = match &old_cf {
        SymBool::Const(false) => "#b0".to_string(),
        SymBool::Const(true) => "#b1".to_string(),
        SymBool::Sym(s) => format!("(ite {s} #b1 #b0)"),
    };
    let res = smt.fresh("sh8");
    let (new_cf, new_of, szp) = match kind {
        0 => {
            smt.define_bv(
                &res,
                8,
                &format!("(concat ((_ extract 6 0) {vs}) ((_ extract 7 7) {vs}))"),
            );
            let r_msb = smt.fresh("rmsb8");
            smt.define_bool(&r_msb, &format!("(= ((_ extract 7 7) {res}) #b1)"));
            (
                msb_b.clone(),
                bool_xor(smt, &SymBool::Sym(r_msb), &msb_b),
                false,
            )
        }
        1 => {
            smt.define_bv(
                &res,
                8,
                &format!("(concat ((_ extract 0 0) {vs}) ((_ extract 7 1) {vs}))"),
            );
            let b7 = smt.fresh("b7");
            let b6 = smt.fresh("b6");
            smt.define_bool(&b7, &format!("(= ((_ extract 7 7) {res}) #b1)"));
            smt.define_bool(&b6, &format!("(= ((_ extract 6 6) {res}) #b1)"));
            (
                lsb_b,
                bool_xor(smt, &SymBool::Sym(b7), &SymBool::Sym(b6)),
                false,
            )
        }
        2 => {
            smt.define_bv(
                &res,
                8,
                &format!("(concat ((_ extract 6 0) {vs}) {cf_bit})"),
            );
            let r_msb = smt.fresh("rmsb8");
            smt.define_bool(&r_msb, &format!("(= ((_ extract 7 7) {res}) #b1)"));
            (
                msb_b.clone(),
                bool_xor(smt, &SymBool::Sym(r_msb), &msb_b),
                false,
            )
        }
        3 => {
            smt.define_bv(
                &res,
                8,
                &format!("(concat {cf_bit} ((_ extract 7 1) {vs}))"),
            );
            let b7 = smt.fresh("b7");
            let b6 = smt.fresh("b6");
            smt.define_bool(&b7, &format!("(= ((_ extract 7 7) {res}) #b1)"));
            smt.define_bool(&b6, &format!("(= ((_ extract 6 6) {res}) #b1)"));
            (
                lsb_b,
                bool_xor(smt, &SymBool::Sym(b7), &SymBool::Sym(b6)),
                false,
            )
        }
        4 => {
            smt.define_bv(&res, 8, &format!("(concat ((_ extract 6 0) {vs}) #b0)"));
            let r_msb = smt.fresh("rmsb8");
            smt.define_bool(&r_msb, &format!("(= ((_ extract 7 7) {res}) #b1)"));
            (
                msb_b.clone(),
                bool_xor(smt, &SymBool::Sym(r_msb), &msb_b),
                true,
            )
        }
        5 => {
            smt.define_bv(&res, 8, &format!("(concat #b0 ((_ extract 7 1) {vs}))"));
            (lsb_b, msb_b, true)
        }
        7 => {
            smt.define_bv(
                &res,
                8,
                &format!("(concat ((_ extract 7 7) {vs}) ((_ extract 7 1) {vs}))"),
            );
            (lsb_b, SymBool::Const(false), true)
        }
        _ => return Err(format!("invalid 8086 8-bit shift kind /{kind}")),
    };
    flags.cf = new_cf;
    flags.of = new_of;
    let rv = Bv8::Sym(res);
    if szp {
        set_szp_8(smt, flags, &rv);
    }
    Ok(rv)
}

// ============================================================================
// CpuState Helpers & State Merging
// ============================================================================

impl CpuState {
    pub fn read_r8(&self, smt: &mut SmtBuilder, r: u8) -> Bv8 {
        if r < 4 {
            bv16_lo(smt, &self.regs[r as usize])
        } else {
            bv16_hi(smt, &self.regs[(r - 4) as usize])
        }
    }

    pub fn write_r8(&mut self, smt: &mut SmtBuilder, r: u8, val: Bv8) {
        if r < 4 {
            let hi = bv16_hi(smt, &self.regs[r as usize]);
            self.regs[r as usize] = bv16_from_bytes(smt, val, hi);
        } else {
            let lo = bv16_lo(smt, &self.regs[(r - 4) as usize]);
            self.regs[(r - 4) as usize] = bv16_from_bytes(smt, lo, val);
        }
    }

    pub fn push16(&mut self, smt: &mut SmtBuilder, val: &Bv16) {
        let new_sp = bv16_add_const(smt, &self.regs[REG_SP], 0xFFFE); // sp - 2
        self.regs[REG_SP] = new_sp.clone();
        let ss = self.segs[SEG_SS].clone();
        self.mem.write_u16(smt, &ss, &new_sp, val);
    }

    pub fn pop16(&mut self, smt: &mut SmtBuilder) -> Bv16 {
        let sp = self.regs[REG_SP].clone();
        let ss = self.segs[SEG_SS].clone();
        let val = self.mem.read_u16(smt, &ss, &sp);
        self.regs[REG_SP] = bv16_add_const(smt, &sp, 2);
        val
    }

    pub fn eval_cc(&self, smt: &mut SmtBuilder, cc: u8) -> SymBool {
        match cc & 0x0F {
            0x0 => self.flags.of.clone(),
            0x1 => bool_not(smt, &self.flags.of),
            0x2 => self.flags.cf.clone(),
            0x3 => bool_not(smt, &self.flags.cf),
            0x4 => self.flags.zf.clone(),
            0x5 => bool_not(smt, &self.flags.zf),
            0x6 => bool_or(smt, &self.flags.cf, &self.flags.zf),
            0x7 => {
                let c_or_z = bool_or(smt, &self.flags.cf, &self.flags.zf);
                bool_not(smt, &c_or_z)
            }
            0x8 => self.flags.sf.clone(),
            0x9 => bool_not(smt, &self.flags.sf),
            0xA => self.flags.pf.clone(),
            0xB => bool_not(smt, &self.flags.pf),
            0xC => bool_xor(smt, &self.flags.sf, &self.flags.of),
            0xD => {
                let l = bool_xor(smt, &self.flags.sf, &self.flags.of);
                bool_not(smt, &l)
            }
            0xE => {
                let l = bool_xor(smt, &self.flags.sf, &self.flags.of);
                bool_or(smt, &self.flags.zf, &l)
            }
            0xF => {
                let l = bool_xor(smt, &self.flags.sf, &self.flags.of);
                let le = bool_or(smt, &self.flags.zf, &l);
                bool_not(smt, &le)
            }
            _ => unreachable!(),
        }
    }
}

/// Merge two mutually-exclusive states reaching the same program counter into a single ITE state.
pub fn merge_states(smt: &mut SmtBuilder, mut a: CpuState, mut b: CpuState) -> CpuState {
    let pick_a = a.path_cond.clone();
    let new_pc_cond = bool_or(smt, &a.path_cond, &b.path_cond);

    let regs = std::array::from_fn(|i| bv16_ite(smt, &pick_a, &a.regs[i], &b.regs[i]));
    let segs = std::array::from_fn(|i| bv16_ite(smt, &pick_a, &a.segs[i], &b.segs[i]));
    let flags = Flags16 {
        cf: bool_ite(smt, &pick_a, &a.flags.cf, &b.flags.cf),
        pf: bool_ite(smt, &pick_a, &a.flags.pf, &b.flags.pf),
        zf: bool_ite(smt, &pick_a, &a.flags.zf, &b.flags.zf),
        sf: bool_ite(smt, &pick_a, &a.flags.sf, &b.flags.sf),
        if_: bool_ite(smt, &pick_a, &a.flags.if_, &b.flags.if_),
        df: bool_ite(smt, &pick_a, &a.flags.df, &b.flags.df),
        of: bool_ite(smt, &pick_a, &a.flags.of, &b.flags.of),
        extra: bv16_ite(smt, &pick_a, &a.flags.extra, &b.flags.extra),
    };

    let mem = if a.mem.base == b.mem.base {
        let mut keys = BTreeSet::new();
        keys.extend(a.mem.overlay.keys().copied());
        keys.extend(b.mem.overlay.keys().copied());
        let mut overlay = BTreeMap::new();
        let bits = a.mem.addr_bits();
        for k in keys {
            let missing_val = |smt: &mut SmtBuilder, base: &str| -> Bv8 {
                if a.mem.model == MemModel::Flat16Bv {
                    let n = smt.fresh(&format!("{base}_m{k:04x}"));
                    smt.declare_bv(&n, 8);
                    Bv8::Sym(n)
                } else {
                    let n = smt.fresh("b");
                    smt.define_bv(
                        &n,
                        8,
                        &format!("(select {base} {})", bv_lit(k as u128, bits)),
                    );
                    Bv8::Sym(n)
                }
            };
            let va = match a.mem.overlay.get(&k) {
                Some(v) => v.clone(),
                None => missing_val(smt, &a.mem.base),
            };
            let vb = match b.mem.overlay.get(&k) {
                Some(v) => v.clone(),
                None => missing_val(smt, &b.mem.base),
            };
            overlay.insert(k, bv8_ite(smt, &pick_a, &va, &vb));
        }
        SymMem {
            model: a.mem.model,
            base: a.mem.base,
            overlay,
            writes: None,
        }
    } else {
        let arr_a = a.mem.as_smt_array(smt);
        let arr_b = b.mem.as_smt_array(smt);
        let bits = a.mem.addr_bits();
        let fresh = smt.fresh("mem_ite");
        smt.line(&format!(
            "(define-fun {fresh} () (Array (_ BitVec {bits}) (_ BitVec 8)) (ite {} {arr_a} {arr_b}))",
            pick_a.smt()
        ));
        SymMem {
            model: a.mem.model,
            base: fresh,
            overlay: BTreeMap::new(),
            writes: None,
        }
    };

    // Merge int_log conservatively when both branches invoked the same interrupt count.
    let int_log = if a.int_log.len() == b.int_log.len() {
        a.int_log
            .into_iter()
            .zip(b.int_log)
            .map(|(ea, eb)| IntEvent {
                vector: ea.vector,
                regs_in: std::array::from_fn(|i| {
                    bv16_ite(smt, &pick_a, &ea.regs_in[i], &eb.regs_in[i])
                }),
                segs_in: std::array::from_fn(|i| {
                    bv16_ite(smt, &pick_a, &ea.segs_in[i], &eb.segs_in[i])
                }),
                df_in: bool_ite(smt, &pick_a, &ea.df_in, &eb.df_in),
                path_cond: bool_ite(smt, &pick_a, &ea.path_cond, &eb.path_cond),
            })
            .collect()
    } else if a.int_log.is_empty() {
        b.int_log
    } else {
        a.int_log
    };

    CpuState {
        regs,
        segs,
        flags,
        mem,
        path_cond: new_pc_cond,
        int_log,
    }
}

// ============================================================================
// ModRM Decoder & Instruction Stepper
// ============================================================================

#[derive(Clone, Debug)]
enum RmLoc {
    Reg(u8),
    Mem { seg: usize, off: Bv16 },
}

fn read_u8_code(code: &[u8], pc: &mut usize) -> Result<u8, String> {
    if *pc >= code.len() {
        return Err(format!(
            "truncated 8086 instruction at offset 0x{:04x}",
            *pc
        ));
    }
    let b = code[*pc];
    *pc += 1;
    Ok(b)
}

fn read_u16_code(code: &[u8], pc: &mut usize) -> Result<u16, String> {
    let lo = read_u8_code(code, pc)?;
    let hi = read_u8_code(code, pc)?;
    Ok(u16::from_le_bytes([lo, hi]))
}

fn decode_modrm(
    smt: &mut SmtBuilder,
    state: &CpuState,
    code: &[u8],
    pc: &mut usize,
    seg_override: Option<usize>,
) -> Result<(u8, RmLoc), String> {
    let modrm = read_u8_code(code, pc)?;
    let md = (modrm >> 6) & 3;
    let reg = (modrm >> 3) & 7;
    let rm = modrm & 7;
    if md == 3 {
        return Ok((reg, RmLoc::Reg(rm)));
    }
    if md == 0 && rm == 6 {
        let disp = read_u16_code(code, pc)?;
        return Ok((
            reg,
            RmLoc::Mem {
                seg: seg_override.unwrap_or(SEG_DS),
                off: Bv16::Const(disp),
            },
        ));
    }
    let (default_seg, base_off) = match rm {
        0 => (
            SEG_DS,
            bv16_add(smt, &state.regs[REG_BX], &state.regs[REG_SI]),
        ),
        1 => (
            SEG_DS,
            bv16_add(smt, &state.regs[REG_BX], &state.regs[REG_DI]),
        ),
        2 => (
            SEG_SS,
            bv16_add(smt, &state.regs[REG_BP], &state.regs[REG_SI]),
        ),
        3 => (
            SEG_SS,
            bv16_add(smt, &state.regs[REG_BP], &state.regs[REG_DI]),
        ),
        4 => (SEG_DS, state.regs[REG_SI].clone()),
        5 => (SEG_DS, state.regs[REG_DI].clone()),
        6 => (SEG_SS, state.regs[REG_BP].clone()),
        7 => (SEG_DS, state.regs[REG_BX].clone()),
        _ => unreachable!(),
    };
    let disp: u16 = match md {
        0 => 0,
        1 => (read_u8_code(code, pc)? as i8) as i16 as u16,
        2 => read_u16_code(code, pc)?,
        _ => unreachable!(),
    };
    let off = bv16_add_const(smt, &base_off, disp);
    Ok((
        reg,
        RmLoc::Mem {
            seg: seg_override.unwrap_or(default_seg),
            off,
        },
    ))
}

fn check_seg_access(cfg: &ExecConfig<'_>, state: &CpuState, seg: usize) -> Result<(), String> {
    if matches!(state.mem.model, MemModel::Flat16 | MemModel::Flat16Bv) && cfg.strict_flat_seg {
        if seg == SEG_ES || seg == SEG_CS {
            return Err(format!(
                "Flat16 symbolic execution encountered non-DGROUP segment override ({seg}); use MemModel::Segmented32"
            ));
        }
        if state.segs[SEG_DS] != state.segs[SEG_SS] {
            return Err("Flat16 invariant violated: DS != SS".into());
        }
    }
    Ok(())
}

fn read_rm16(
    smt: &mut SmtBuilder,
    cfg: &ExecConfig<'_>,
    state: &mut CpuState,
    loc: &RmLoc,
) -> Result<Bv16, String> {
    match loc {
        RmLoc::Reg(r) => Ok(state.regs[*r as usize].clone()),
        RmLoc::Mem { seg, off } => {
            check_seg_access(cfg, state, *seg)?;
            let s = state.segs[*seg].clone();
            Ok(state.mem.read_u16(smt, &s, off))
        }
    }
}

fn write_rm16(
    smt: &mut SmtBuilder,
    cfg: &ExecConfig<'_>,
    state: &mut CpuState,
    loc: &RmLoc,
    val: Bv16,
) -> Result<(), String> {
    match loc {
        RmLoc::Reg(r) => {
            state.regs[*r as usize] = val;
            Ok(())
        }
        RmLoc::Mem { seg, off } => {
            check_seg_access(cfg, state, *seg)?;
            let s = state.segs[*seg].clone();
            state.mem.write_u16(smt, &s, off, &val);
            Ok(())
        }
    }
}

fn read_rm8(
    smt: &mut SmtBuilder,
    cfg: &ExecConfig<'_>,
    state: &mut CpuState,
    loc: &RmLoc,
) -> Result<Bv8, String> {
    match loc {
        RmLoc::Reg(r) => Ok(state.read_r8(smt, *r)),
        RmLoc::Mem { seg, off } => {
            check_seg_access(cfg, state, *seg)?;
            let s = state.segs[*seg].clone();
            Ok(state.mem.read_u8(smt, &s, off))
        }
    }
}

fn write_rm8(
    smt: &mut SmtBuilder,
    cfg: &ExecConfig<'_>,
    state: &mut CpuState,
    loc: &RmLoc,
    val: Bv8,
) -> Result<(), String> {
    match loc {
        RmLoc::Reg(r) => {
            state.write_r8(smt, *r, val);
            Ok(())
        }
        RmLoc::Mem { seg, off } => {
            check_seg_access(cfg, state, *seg)?;
            let s = state.segs[*seg].clone();
            state.mem.write_u8(smt, &s, off, val);
            Ok(())
        }
    }
}

#[allow(clippy::large_enum_variant)]
enum StepOutcome {
    Next(usize, CpuState),
    Branch {
        taken_pc: usize,
        taken: CpuState,
        fall_pc: usize,
        fall: CpuState,
    },
    Returned(CpuState),
    Aborted(SymBool),
}

#[allow(clippy::too_many_arguments)]
fn step_one(
    smt: &mut SmtBuilder,
    cfg: &ExecConfig<'_>,
    mut state: CpuState,
    start_pc: usize,
    trapped: &mut SymBool,
    mul16_log: &mut Vec<Mul16Event>,
    x87_cw_loads: &mut Vec<Bv16>,
) -> Result<StepOutcome, String> {
    let code = cfg.code;
    let mut pc = start_pc;
    let mut seg_override: Option<usize> = None;
    let mut rep_prefix: Option<u8> = None;

    // Parse legacy prefixes.
    let op = loop {
        let b = read_u8_code(code, &mut pc)?;
        match b {
            0x26 => seg_override = Some(SEG_ES),
            0x2E => seg_override = Some(SEG_CS),
            0x36 => seg_override = Some(SEG_SS),
            0x3E => seg_override = Some(SEG_DS),
            0xF0 => {} // LOCK
            0xF2 | 0xF3 => rep_prefix = Some(b),
            _ => break b,
        }
    };

    match op {
        // ALU r/m, r and r, r/m (0x00..=0x3B, low 3 bits 0..3)
        0x00..=0x3B if (op & 0x07) <= 3 => {
            let kind = (op >> 3) & 7;
            let is_word = (op & 1) != 0;
            let reg_is_dst = (op & 2) != 0;
            let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            if is_word {
                let rmv = read_rm16(smt, cfg, &mut state, &loc)?;
                let rv = state.regs[reg as usize].clone();
                if reg_is_dst {
                    if let Some(res) = alu16_op(smt, &mut state.flags, kind, &rv, &rmv) {
                        state.regs[reg as usize] = res;
                    }
                } else if let Some(res) = alu16_op(smt, &mut state.flags, kind, &rmv, &rv) {
                    write_rm16(smt, cfg, &mut state, &loc, res)?;
                }
            } else {
                let rmv = read_rm8(smt, cfg, &mut state, &loc)?;
                let rv = state.read_r8(smt, reg);
                if reg_is_dst {
                    if let Some(res) = alu8_op(smt, &mut state.flags, kind, &rv, &rmv) {
                        state.write_r8(smt, reg, res);
                    }
                } else if let Some(res) = alu8_op(smt, &mut state.flags, kind, &rmv, &rv) {
                    write_rm8(smt, cfg, &mut state, &loc, res)?;
                }
            }
        }
        // ALU AL, imm8 / AX, imm16 (0x04..=0x3D)
        0x04..=0x3D if (op & 0x07) == 4 || (op & 0x07) == 5 => {
            let kind = (op >> 3) & 7;
            if (op & 1) == 0 {
                let imm = Bv8::Const(read_u8_code(code, &mut pc)?);
                let al = state.read_r8(smt, 0);
                if let Some(res) = alu8_op(smt, &mut state.flags, kind, &al, &imm) {
                    state.write_r8(smt, 0, res);
                }
            } else {
                let imm = Bv16::Const(read_u16_code(code, &mut pc)?);
                let ax = state.regs[REG_AX].clone();
                if let Some(res) = alu16_op(smt, &mut state.flags, kind, &ax, &imm) {
                    state.regs[REG_AX] = res;
                }
            }
        }
        // PUSH/POP segment registers
        0x06 => {
            let v = state.segs[SEG_ES].clone();
            state.push16(smt, &v);
        }
        0x07 => {
            state.segs[SEG_ES] = state.pop16(smt);
        }
        0x0E => {
            let v = state.segs[SEG_CS].clone();
            state.push16(smt, &v);
        }
        0x16 => {
            let v = state.segs[SEG_SS].clone();
            state.push16(smt, &v);
        }
        0x17 => {
            state.segs[SEG_SS] = state.pop16(smt);
        }
        0x1E => {
            let v = state.segs[SEG_DS].clone();
            state.push16(smt, &v);
        }
        0x1F => {
            state.segs[SEG_DS] = state.pop16(smt);
        }
        // INC r16 (preserves CF!)
        0x40..=0x47 => {
            let r = (op - 0x40) as usize;
            let v = state.regs[r].clone();
            state.regs[r] = alu16_add_adc(
                smt,
                &mut state.flags,
                &v,
                &Bv16::Const(1),
                &SymBool::Const(false),
                false,
            );
        }
        // DEC r16 (preserves CF!)
        0x48..=0x4F => {
            let r = (op - 0x48) as usize;
            let v = state.regs[r].clone();
            state.regs[r] = alu16_sub_sbb(
                smt,
                &mut state.flags,
                &v,
                &Bv16::Const(1),
                &SymBool::Const(false),
                false,
            );
        }
        // PUSH r16 / POP r16
        0x50..=0x57 => {
            let r = (op - 0x50) as usize;
            let v = state.regs[r].clone();
            state.push16(smt, &v);
        }
        0x58..=0x5F => {
            let r = (op - 0x58) as usize;
            state.regs[r] = state.pop16(smt);
        }
        // Jcc rel8
        0x70..=0x7F => {
            let disp = read_u8_code(code, &mut pc)? as i8 as isize;
            let target = (pc as isize + disp) as usize;
            let cond = state.eval_cc(smt, op - 0x70);
            return match cond {
                SymBool::Const(true) => Ok(StepOutcome::Next(target, state)),
                SymBool::Const(false) => Ok(StepOutcome::Next(pc, state)),
                SymBool::Sym(_) => {
                    let not_cond = bool_not(smt, &cond);
                    let mut taken = state.clone();
                    taken.path_cond = bool_and(smt, &state.path_cond, &cond);
                    let mut fall = state;
                    fall.path_cond = bool_and(smt, &fall.path_cond, &not_cond);
                    Ok(StepOutcome::Branch {
                        taken_pc: target,
                        taken,
                        fall_pc: pc,
                        fall,
                    })
                }
            };
        }
        // Group 1: 0x80 (r/m8, imm8), 0x81 (r/m16, imm16), 0x83 (r/m16, sext(imm8))
        0x80 => {
            let (kind, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let imm = Bv8::Const(read_u8_code(code, &mut pc)?);
            let rmv = read_rm8(smt, cfg, &mut state, &loc)?;
            if let Some(res) = alu8_op(smt, &mut state.flags, kind, &rmv, &imm) {
                write_rm8(smt, cfg, &mut state, &loc, res)?;
            }
        }
        0x81 | 0x83 => {
            let (kind, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let imm = if op == 0x81 {
                Bv16::Const(read_u16_code(code, &mut pc)?)
            } else {
                Bv16::Const((read_u8_code(code, &mut pc)? as i8) as i16 as u16)
            };
            let rmv = read_rm16(smt, cfg, &mut state, &loc)?;
            if let Some(res) = alu16_op(smt, &mut state.flags, kind, &rmv, &imm) {
                write_rm16(smt, cfg, &mut state, &loc, res)?;
            }
        }
        // TEST r/m, r
        0x84 => {
            let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let rmv = read_rm8(smt, cfg, &mut state, &loc)?;
            let rv = state.read_r8(smt, reg);
            let _ = alu8_logic(smt, &mut state.flags, "bvand", &rmv, &rv);
        }
        0x85 => {
            let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let rmv = read_rm16(smt, cfg, &mut state, &loc)?;
            let rv = state.regs[reg as usize].clone();
            let _ = alu16_logic(smt, &mut state.flags, "bvand", &rmv, &rv);
        }
        // XCHG r8, r/m8 and r16, r/m16
        0x86 => {
            let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let rmv = read_rm8(smt, cfg, &mut state, &loc)?;
            let rv = state.read_r8(smt, reg);
            state.write_r8(smt, reg, rmv);
            write_rm8(smt, cfg, &mut state, &loc, rv)?;
        }
        0x87 => {
            let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let rmv = read_rm16(smt, cfg, &mut state, &loc)?;
            let rv = state.regs[reg as usize].clone();
            state.regs[reg as usize] = rmv;
            write_rm16(smt, cfg, &mut state, &loc, rv)?;
        }
        // MOV r/m, r and r, r/m
        0x88 => {
            let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let v = state.read_r8(smt, reg);
            write_rm8(smt, cfg, &mut state, &loc, v)?;
        }
        0x89 => {
            let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let v = state.regs[reg as usize].clone();
            write_rm16(smt, cfg, &mut state, &loc, v)?;
        }
        0x8A => {
            let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let v = read_rm8(smt, cfg, &mut state, &loc)?;
            state.write_r8(smt, reg, v);
        }
        0x8B => {
            let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let v = read_rm16(smt, cfg, &mut state, &loc)?;
            state.regs[reg as usize] = v;
        }
        // MOV r/m16, Sreg / MOV Sreg, r/m16
        0x8C => {
            let (sreg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let v = state.segs[(sreg & 3) as usize].clone();
            write_rm16(smt, cfg, &mut state, &loc, v)?;
        }
        0x8E => {
            let (sreg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let v = read_rm16(smt, cfg, &mut state, &loc)?;
            state.segs[(sreg & 3) as usize] = v;
        }
        // LEA r16, m
        0x8D => {
            let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            match loc {
                RmLoc::Mem { off, .. } => state.regs[reg as usize] = off,
                RmLoc::Reg(_) => {
                    return Err(format!("invalid LEA reg operand at 0x{start_pc:04x}"));
                }
            }
        }
        // NOP / XCHG AX, r16
        0x90 => {}
        0x91..=0x97 => {
            let r = (op - 0x90) as usize;
            state.regs.swap(REG_AX, r);
        }
        // CBW
        0x98 => {
            let al = state.read_r8(smt, 0);
            state.regs[REG_AX] = match al {
                Bv8::Const(b) => Bv16::Const((b as i8) as i16 as u16),
                Bv8::Sym(s) => {
                    let n = smt.fresh("cbw");
                    smt.define_bv(&n, 16, &format!("((_ sign_extend 8) {s})"));
                    Bv16::Sym(n)
                }
            };
        }
        // CWD
        0x99 => {
            state.regs[REG_DX] = match &state.regs[REG_AX] {
                Bv16::Const(v) => Bv16::Const(if (*v & 0x8000) != 0 { 0xFFFF } else { 0x0000 }),
                Bv16::Sym(s) => {
                    let n = smt.fresh("cwd");
                    smt.define_bv(
                        &n,
                        16,
                        &format!("(ite (= ((_ extract 15 15) {s}) #b1) #xffff #x0000)"),
                    );
                    Bv16::Sym(n)
                }
            };
        }
        // CALL FAR ptr16:16
        0x9A => {
            let reloc_pos = pc;
            let _off = read_u16_code(code, &mut pc)?;
            let _seg = read_u16_code(code, &mut pc)?;
            if let Some(sym) = cfg.far_calls.get(&reloc_pos) {
                if sym == "rust16_abort" || sym == "fail" {
                    return Ok(StepOutcome::Aborted(state.path_cond));
                }
                return Err(format!("unhandled far call to '{sym}' at 0x{start_pc:04x}"));
            }
            return Err(format!("unknown far call at 0x{start_pc:04x}"));
        }
        // PUSHF / POPF
        0x9C => {
            let w = state.flags.pack(smt);
            state.push16(smt, &w);
        }
        0x9D => {
            let w = state.pop16(smt);
            state.flags = Flags16::unpack(smt, &w);
        }
        // MOV AL/AX, [moffs16] and reverse
        0xA0 => {
            let ofs = Bv16::Const(read_u16_code(code, &mut pc)?);
            let seg = seg_override.unwrap_or(SEG_DS);
            check_seg_access(cfg, &state, seg)?;
            let sv = state.segs[seg].clone();
            let v = state.mem.read_u8(smt, &sv, &ofs);
            state.write_r8(smt, 0, v);
        }
        0xA1 => {
            let ofs = Bv16::Const(read_u16_code(code, &mut pc)?);
            let seg = seg_override.unwrap_or(SEG_DS);
            check_seg_access(cfg, &state, seg)?;
            let sv = state.segs[seg].clone();
            state.regs[REG_AX] = state.mem.read_u16(smt, &sv, &ofs);
        }
        0xA2 => {
            let ofs = Bv16::Const(read_u16_code(code, &mut pc)?);
            let seg = seg_override.unwrap_or(SEG_DS);
            check_seg_access(cfg, &state, seg)?;
            let sv = state.segs[seg].clone();
            let al = state.read_r8(smt, 0);
            state.mem.write_u8(smt, &sv, &ofs, al);
        }
        0xA3 => {
            let ofs = Bv16::Const(read_u16_code(code, &mut pc)?);
            let seg = seg_override.unwrap_or(SEG_DS);
            check_seg_access(cfg, &state, seg)?;
            let sv = state.segs[seg].clone();
            let ax = state.regs[REG_AX].clone();
            state.mem.write_u16(smt, &sv, &ofs, &ax);
        }
        // CMPSB / REPE CMPSB (0xA6) — compares [DS:SI] - [ES:DI], stops early when ZF==0 under F3!
        0xA6 => {
            let delta = match state.flags.df {
                SymBool::Const(false) => Bv16::Const(1),
                SymBool::Const(true) => Bv16::Const(0xFFFF),
                SymBool::Sym(_) => {
                    bv16_ite(smt, &state.flags.df, &Bv16::Const(0xFFFF), &Bv16::Const(1))
                }
            };
            let src_seg = seg_override.unwrap_or(SEG_DS);
            match rep_prefix {
                None => {
                    let ss = state.segs[src_seg].clone();
                    let es = state.segs[SEG_ES].clone();
                    let si = state.regs[REG_SI].clone();
                    let di = state.regs[REG_DI].clone();
                    let a = state.mem.read_u8(smt, &ss, &si);
                    let b = state.mem.read_u8(smt, &es, &di);
                    let _ =
                        alu8_sub_sbb(smt, &mut state.flags, &a, &b, &SymBool::Const(false), true);
                    state.regs[REG_SI] = bv16_add(smt, &si, &delta);
                    state.regs[REG_DI] = bv16_add(smt, &di, &delta);
                }
                Some(0xF3) => {
                    let reps = match state.regs[REG_CX] {
                        Bv16::Const(c) => c as usize,
                        Bv16::Sym(_) => return Err("REPE CMPSB has symbolic CX".into()),
                    };
                    if reps > 0 {
                        let mut active = SymBool::Const(true);
                        let mut cur_si = state.regs[REG_SI].clone();
                        let mut cur_di = state.regs[REG_DI].clone();
                        let ss = state.segs[src_seg].clone();
                        let es = state.segs[SEG_ES].clone();
                        for _ in 0..reps {
                            let a = state.mem.read_u8(smt, &ss, &cur_si);
                            let b = state.mem.read_u8(smt, &es, &cur_di);
                            let mut next_fl = state.flags.clone();
                            let _ = alu8_sub_sbb(
                                smt,
                                &mut next_fl,
                                &a,
                                &b,
                                &SymBool::Const(false),
                                true,
                            );
                            let next_si = bv16_add(smt, &cur_si, &delta);
                            let next_di = bv16_add(smt, &cur_di, &delta);
                            let next_cx = bv16_add_const(smt, &state.regs[REG_CX], 0xFFFF);
                            state.regs[REG_SI] =
                                bv16_ite(smt, &active, &next_si, &state.regs[REG_SI]);
                            state.regs[REG_DI] =
                                bv16_ite(smt, &active, &next_di, &state.regs[REG_DI]);
                            state.regs[REG_CX] =
                                bv16_ite(smt, &active, &next_cx, &state.regs[REG_CX]);
                            state.flags.cf = bool_ite(smt, &active, &next_fl.cf, &state.flags.cf);
                            state.flags.pf = bool_ite(smt, &active, &next_fl.pf, &state.flags.pf);
                            state.flags.zf = bool_ite(smt, &active, &next_fl.zf, &state.flags.zf);
                            state.flags.sf = bool_ite(smt, &active, &next_fl.sf, &state.flags.sf);
                            state.flags.of = bool_ite(smt, &active, &next_fl.of, &state.flags.of);
                            cur_si = next_si;
                            cur_di = next_di;
                            active = bool_and(smt, &active, &next_fl.zf);
                        }
                    }
                }
                Some(other) => return Err(format!("unsupported prefix 0x{other:02x} on CMPSB")),
            }
        }
        // String ops (with concrete CX REP support)
        0xA4 | 0xA5 | 0xAA | 0xAB | 0xAC | 0xAD => {
            let step_bytes: u16 = if matches!(op, 0xA5 | 0xAB | 0xAD) {
                2
            } else {
                1
            };
            let reps = match rep_prefix {
                None => 1usize,
                Some(0xF3) => match state.regs[REG_CX] {
                    Bv16::Const(c) => c as usize,
                    Bv16::Sym(_) => {
                        return Err(format!(
                            "REP string op 0x{op:02x} at 0x{start_pc:04x} has symbolic CX (verify with inductive loop proof or concrete bound)"
                        ));
                    }
                },
                Some(other) => {
                    return Err(format!(
                        "unsupported prefix 0x{other:02x} on string op 0x{op:02x}"
                    ));
                }
            };
            let delta = match state.flags.df {
                SymBool::Const(false) => Bv16::Const(step_bytes),
                SymBool::Const(true) => Bv16::Const(0u16.wrapping_sub(step_bytes)),
                SymBool::Sym(_) => bv16_ite(
                    smt,
                    &state.flags.df,
                    &Bv16::Const(0u16.wrapping_sub(step_bytes)),
                    &Bv16::Const(step_bytes),
                ),
            };
            let src_seg = seg_override.unwrap_or(SEG_DS);
            for _ in 0..reps {
                match op {
                    0xA4 => {
                        let ss = state.segs[src_seg].clone();
                        let es = state.segs[SEG_ES].clone();
                        let si = state.regs[REG_SI].clone();
                        let di = state.regs[REG_DI].clone();
                        let b = state.mem.read_u8(smt, &ss, &si);
                        state.mem.write_u8(smt, &es, &di, b);
                        state.regs[REG_SI] = bv16_add(smt, &si, &delta);
                        state.regs[REG_DI] = bv16_add(smt, &di, &delta);
                    }
                    0xA5 => {
                        let ss = state.segs[src_seg].clone();
                        let es = state.segs[SEG_ES].clone();
                        let si = state.regs[REG_SI].clone();
                        let di = state.regs[REG_DI].clone();
                        let w = state.mem.read_u16(smt, &ss, &si);
                        state.mem.write_u16(smt, &es, &di, &w);
                        state.regs[REG_SI] = bv16_add(smt, &si, &delta);
                        state.regs[REG_DI] = bv16_add(smt, &di, &delta);
                    }
                    0xAA => {
                        let es = state.segs[SEG_ES].clone();
                        let di = state.regs[REG_DI].clone();
                        let al = state.read_r8(smt, 0);
                        state.mem.write_u8(smt, &es, &di, al);
                        state.regs[REG_DI] = bv16_add(smt, &di, &delta);
                    }
                    0xAB => {
                        let es = state.segs[SEG_ES].clone();
                        let di = state.regs[REG_DI].clone();
                        let ax = state.regs[REG_AX].clone();
                        state.mem.write_u16(smt, &es, &di, &ax);
                        state.regs[REG_DI] = bv16_add(smt, &di, &delta);
                    }
                    0xAC => {
                        let ss = state.segs[src_seg].clone();
                        let si = state.regs[REG_SI].clone();
                        let b = state.mem.read_u8(smt, &ss, &si);
                        state.write_r8(smt, 0, b);
                        state.regs[REG_SI] = bv16_add(smt, &si, &delta);
                    }
                    0xAD => {
                        let ss = state.segs[src_seg].clone();
                        let si = state.regs[REG_SI].clone();
                        state.regs[REG_AX] = state.mem.read_u16(smt, &ss, &si);
                        state.regs[REG_SI] = bv16_add(smt, &si, &delta);
                    }
                    _ => unreachable!(),
                }
            }
            if rep_prefix.is_some() {
                state.regs[REG_CX] = Bv16::Const(0);
            }
        }
        // TEST AL/AX, imm
        0xA8 => {
            let imm = Bv8::Const(read_u8_code(code, &mut pc)?);
            let al = state.read_r8(smt, 0);
            let _ = alu8_logic(smt, &mut state.flags, "bvand", &al, &imm);
        }
        0xA9 => {
            let imm = Bv16::Const(read_u16_code(code, &mut pc)?);
            let ax = state.regs[REG_AX].clone();
            let _ = alu16_logic(smt, &mut state.flags, "bvand", &ax, &imm);
        }
        // MOV r8, imm8 / MOV r16, imm16
        0xB0..=0xB7 => {
            let imm = Bv8::Const(read_u8_code(code, &mut pc)?);
            state.write_r8(smt, op - 0xB0, imm);
        }
        0xB8..=0xBF => {
            let imm = Bv16::Const(read_u16_code(code, &mut pc)?);
            state.regs[(op - 0xB8) as usize] = imm;
        }
        // RET / RETF
        0xC3 => {
            if cfg.stop_on_near_ret {
                return Ok(StepOutcome::Returned(state));
            }
            let ret_ip = state.pop16(smt);
            match ret_ip {
                Bv16::Const(t) => return Ok(StepOutcome::Next(t as usize, state)),
                Bv16::Sym(_) => return Err("symbolic near RET target unsupported".into()),
            }
        }
        0xCB => {
            if let Some(top_sp) = cfg.nested_retf_top_sp
                && state.regs[REG_SP] != Bv16::Const(top_sp)
            {
                let ret_ip = state.pop16(smt);
                let ret_cs = state.pop16(smt);
                state.segs[SEG_CS] = ret_cs;
                match ret_ip {
                    Bv16::Const(t) => return Ok(StepOutcome::Next(t as usize, state)),
                    Bv16::Sym(_) => return Err("symbolic nested RETF target unsupported".into()),
                }
            }
            return Ok(StepOutcome::Returned(state));
        }
        0xC6 => {
            let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            if reg != 0 {
                return Err(format!("invalid C6 /{reg} at 0x{start_pc:04x}"));
            }
            let imm = Bv8::Const(read_u8_code(code, &mut pc)?);
            write_rm8(smt, cfg, &mut state, &loc, imm)?;
        }
        0xC7 => {
            let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            if reg != 0 {
                return Err(format!("invalid C7 /{reg} at 0x{start_pc:04x}"));
            }
            let imm = Bv16::Const(read_u16_code(code, &mut pc)?);
            write_rm16(smt, cfg, &mut state, &loc, imm)?;
        }
        // INT imm8
        0xCD => {
            let vec = read_u8_code(code, &mut pc)?;
            state.int_log.push(IntEvent {
                vector: vec,
                regs_in: state.regs.clone(),
                segs_in: state.segs.clone(),
                df_in: state.flags.df.clone(),
                path_cond: state.path_cond.clone(),
            });
            if let Some(handler) = cfg.int_handler {
                handler(smt, &mut state, vec);
            } else {
                return Err(format!(
                    "INT 0x{vec:02x} at 0x{start_pc:04x} encountered without int_handler"
                ));
            }
        }
        // Group 2 shifts by 1 or CL
        0xD0 => {
            let (kind, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let v = read_rm8(smt, cfg, &mut state, &loc)?;
            let res = shift8_by_1(smt, &mut state.flags, kind, &v)?;
            write_rm8(smt, cfg, &mut state, &loc, res)?;
        }
        0xD1 => {
            let (kind, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let v = read_rm16(smt, cfg, &mut state, &loc)?;
            let res = shift16_by_1(smt, &mut state.flags, kind, &v)?;
            write_rm16(smt, cfg, &mut state, &loc, res)?;
        }
        0xD2 | 0xD3 => {
            let (kind, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let cl = state.read_r8(smt, 1);
            let Bv8::Const(cnt) = cl else {
                return Err(format!("symbolic CL shift at 0x{start_pc:04x}"));
            };
            if op == 0xD2 {
                let mut v = read_rm8(smt, cfg, &mut state, &loc)?;
                for _ in 0..cnt {
                    v = shift8_by_1(smt, &mut state.flags, kind, &v)?;
                }
                write_rm8(smt, cfg, &mut state, &loc, v)?;
            } else {
                let mut v = read_rm16(smt, cfg, &mut state, &loc)?;
                for _ in 0..cnt {
                    v = shift16_by_1(smt, &mut state.flags, kind, &v)?;
                }
                write_rm16(smt, cfg, &mut state, &loc, v)?;
            }
        }
        // LOOPNE / LOOPE / LOOP / JCXZ (none modify FLAGS!)
        0xE0..=0xE3 => {
            let disp = read_u8_code(code, &mut pc)? as i8 as isize;
            let target = (pc as isize + disp) as usize;
            let is_zero_bv16 = |smt: &mut SmtBuilder, v: &Bv16| -> SymBool {
                match v {
                    Bv16::Const(c) => SymBool::Const(*c == 0),
                    Bv16::Sym(s) => {
                        let name = smt.fresh("z");
                        smt.define_bool(&name, &format!("(= {s} #x0000)"));
                        SymBool::Sym(name)
                    }
                }
            };
            let cond = if op == 0xE3 {
                is_zero_bv16(smt, &state.regs[REG_CX])
            } else {
                let cx1 = bv16_add_const(smt, &state.regs[REG_CX], 0xFFFF);
                state.regs[REG_CX] = cx1.clone();
                let cx_z = is_zero_bv16(smt, &cx1);
                let cx_nz = bool_not(smt, &cx_z);
                match op {
                    0xE0 => {
                        let not_zf = bool_not(smt, &state.flags.zf);
                        bool_and(smt, &cx_nz, &not_zf)
                    }
                    0xE1 => bool_and(smt, &cx_nz, &state.flags.zf),
                    0xE2 => cx_nz,
                    _ => unreachable!(),
                }
            };
            return match cond {
                SymBool::Const(true) => Ok(StepOutcome::Next(target, state)),
                SymBool::Const(false) => Ok(StepOutcome::Next(pc, state)),
                SymBool::Sym(_) => {
                    let not_cond = bool_not(smt, &cond);
                    let mut taken = state.clone();
                    taken.path_cond = bool_and(smt, &state.path_cond, &cond);
                    let mut fall = state;
                    fall.path_cond = bool_and(smt, &fall.path_cond, &not_cond);
                    Ok(StepOutcome::Branch {
                        taken_pc: target,
                        taken,
                        fall_pc: pc,
                        fall,
                    })
                }
            };
        }
        // CALL rel16 / JMP rel16 / JMP rel8
        0xE8 => {
            let disp = read_u16_code(code, &mut pc)? as i16 as isize;
            let target = (pc as isize + disp) as usize;
            state.push16(smt, &Bv16::Const(pc as u16));
            return Ok(StepOutcome::Next(target, state));
        }
        0xE9 => {
            let disp = read_u16_code(code, &mut pc)? as i16 as isize;
            let target = (pc as isize + disp) as usize;
            return Ok(StepOutcome::Next(target, state));
        }
        0xEB => {
            let disp = read_u8_code(code, &mut pc)? as i8 as isize;
            let target = (pc as isize + disp) as usize;
            return Ok(StepOutcome::Next(target, state));
        }
        // Flag ops
        0xF5 => state.flags.cf = bool_not(smt, &state.flags.cf),
        0xF8 => state.flags.cf = SymBool::Const(false),
        0xF9 => state.flags.cf = SymBool::Const(true),
        0xFA => state.flags.if_ = SymBool::Const(false),
        0xFB => state.flags.if_ = SymBool::Const(true),
        0xFC => state.flags.df = SymBool::Const(false),
        0xFD => state.flags.df = SymBool::Const(true),
        // Group 3 (8-bit)
        0xF6 => {
            let (kind, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let v = read_rm8(smt, cfg, &mut state, &loc)?;
            match kind {
                0 | 1 => {
                    let imm = Bv8::Const(read_u8_code(code, &mut pc)?);
                    let _ = alu8_logic(smt, &mut state.flags, "bvand", &v, &imm);
                }
                2 => {
                    let res = match v {
                        Bv8::Const(x) => Bv8::Const(!x),
                        Bv8::Sym(s) => {
                            let n = smt.fresh("not8");
                            smt.define_bv(&n, 8, &format!("(bvnot {s})"));
                            Bv8::Sym(n)
                        }
                    };
                    write_rm8(smt, cfg, &mut state, &loc, res)?;
                }
                3 => {
                    let res = alu8_sub_sbb(
                        smt,
                        &mut state.flags,
                        &Bv8::Const(0),
                        &v,
                        &SymBool::Const(false),
                        true,
                    );
                    write_rm8(smt, cfg, &mut state, &loc, res)?;
                }
                4 => {
                    let al = state.read_r8(smt, 0);
                    let prod = smt.fresh("mul8");
                    smt.define_bv(
                        &prod,
                        16,
                        &format!(
                            "(bvmul ((_ zero_extend 8) {}) ((_ zero_extend 8) {}))",
                            al.smt(),
                            v.smt()
                        ),
                    );
                    let ov = smt.fresh("mul8_ov");
                    smt.define_bool(&ov, &format!("(not (= ((_ extract 15 8) {prod}) #x00))"));
                    state.regs[REG_AX] = Bv16::Sym(prod);
                    state.flags.cf = SymBool::Sym(ov.clone());
                    state.flags.of = SymBool::Sym(ov);
                }
                5 => {
                    let al = state.read_r8(smt, 0);
                    let prod = smt.fresh("imul8");
                    smt.define_bv(
                        &prod,
                        16,
                        &format!(
                            "(bvmul ((_ sign_extend 8) {}) ((_ sign_extend 8) {}))",
                            al.smt(),
                            v.smt()
                        ),
                    );
                    let ov = smt.fresh("imul8_ov");
                    smt.define_bool(
                        &ov,
                        &format!("(not (= {prod} ((_ sign_extend 8) ((_ extract 7 0) {prod}))))"),
                    );
                    state.regs[REG_AX] = Bv16::Sym(prod);
                    state.flags.cf = SymBool::Sym(ov.clone());
                    state.flags.of = SymBool::Sym(ov);
                }
                _ => return Err(format!("unsupported F6 /{kind} at 0x{start_pc:04x}")),
            }
        }
        // Group 3 (16-bit)
        0xF7 => {
            let (kind, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let v = read_rm16(smt, cfg, &mut state, &loc)?;
            match kind {
                0 | 1 => {
                    let imm = Bv16::Const(read_u16_code(code, &mut pc)?);
                    let _ = alu16_logic(smt, &mut state.flags, "bvand", &v, &imm);
                }
                2 => {
                    // NOT preserves all flags!
                    let res = match v {
                        Bv16::Const(x) => Bv16::Const(!x),
                        Bv16::Sym(s) => {
                            let n = smt.fresh("not16");
                            smt.define_bv(&n, 16, &format!("(bvnot {s})"));
                            Bv16::Sym(n)
                        }
                    };
                    write_rm16(smt, cfg, &mut state, &loc, res)?;
                }
                3 => {
                    let res = alu16_sub_sbb(
                        smt,
                        &mut state.flags,
                        &Bv16::Const(0),
                        &v,
                        &SymBool::Const(false),
                        true,
                    );
                    write_rm16(smt, cfg, &mut state, &loc, res)?;
                }
                4 => {
                    let ax = state.regs[REG_AX].clone();
                    if cfg.abstract_mul16 {
                        let prod = smt.fresh("mul16p");
                        smt.declare_bv(&prod, 32);
                        mul16_log.push(Mul16Event {
                            ax_in: ax,
                            src_in: v,
                            prod_sym: prod.clone(),
                        });
                        let lo = smt.fresh("mlo");
                        let hi = smt.fresh("mhi");
                        smt.define_bv(&lo, 16, &format!("((_ extract 15 0) {prod})"));
                        smt.define_bv(&hi, 16, &format!("((_ extract 31 16) {prod})"));
                        let ov = smt.fresh("mov");
                        smt.define_bool(&ov, &format!("(not (= {hi} #x0000))"));
                        state.regs[REG_AX] = Bv16::Sym(lo);
                        state.regs[REG_DX] = Bv16::Sym(hi);
                        state.flags.cf = SymBool::Sym(ov.clone());
                        state.flags.of = SymBool::Sym(ov);
                    } else {
                        match (&ax, &v) {
                            (Bv16::Const(a), Bv16::Const(b)) => {
                                let p = (*a as u32) * (*b as u32);
                                let lo = p as u16;
                                let hi = (p >> 16) as u16;
                                state.regs[REG_AX] = Bv16::Const(lo);
                                state.regs[REG_DX] = Bv16::Const(hi);
                                state.flags.cf = SymBool::Const(hi != 0);
                                state.flags.of = SymBool::Const(hi != 0);
                            }
                            _ => {
                                let prod = smt.fresh("mul32");
                                smt.define_bv(
                                    &prod,
                                    32,
                                    &format!(
                                        "(bvmul ((_ zero_extend 16) {}) ((_ zero_extend 16) {}))",
                                        ax.smt(),
                                        v.smt()
                                    ),
                                );
                                let lo = smt.fresh("mlo");
                                let hi = smt.fresh("mhi");
                                smt.define_bv(&lo, 16, &format!("((_ extract 15 0) {prod})"));
                                smt.define_bv(&hi, 16, &format!("((_ extract 31 16) {prod})"));
                                let ov = smt.fresh("mov");
                                smt.define_bool(&ov, &format!("(not (= {hi} #x0000))"));
                                state.regs[REG_AX] = Bv16::Sym(lo);
                                state.regs[REG_DX] = Bv16::Sym(hi);
                                state.flags.cf = SymBool::Sym(ov.clone());
                                state.flags.of = SymBool::Sym(ov);
                            }
                        }
                    }
                }
                5 => {
                    let ax = state.regs[REG_AX].clone();
                    match (&ax, &v) {
                        (Bv16::Const(a), Bv16::Const(b)) => {
                            let p = ((*a as i16) as i32) * ((*b as i16) as i32);
                            let lo = p as u16;
                            let hi = ((p as u32) >> 16) as u16;
                            let ov = p != (lo as i16 as i32);
                            state.regs[REG_AX] = Bv16::Const(lo);
                            state.regs[REG_DX] = Bv16::Const(hi);
                            state.flags.cf = SymBool::Const(ov);
                            state.flags.of = SymBool::Const(ov);
                        }
                        _ => {
                            let prod = smt.fresh("imul32");
                            smt.define_bv(
                                &prod,
                                32,
                                &format!(
                                    "(bvmul ((_ sign_extend 16) {}) ((_ sign_extend 16) {}))",
                                    ax.smt(),
                                    v.smt()
                                ),
                            );
                            let lo = smt.fresh("imlo");
                            let hi = smt.fresh("imhi");
                            smt.define_bv(&lo, 16, &format!("((_ extract 15 0) {prod})"));
                            smt.define_bv(&hi, 16, &format!("((_ extract 31 16) {prod})"));
                            let ov = smt.fresh("imov");
                            smt.define_bool(
                                &ov,
                                &format!("(not (= {prod} ((_ sign_extend 16) {lo})))"),
                            );
                            state.regs[REG_AX] = Bv16::Sym(lo);
                            state.regs[REG_DX] = Bv16::Sym(hi);
                            state.flags.cf = SymBool::Sym(ov.clone());
                            state.flags.of = SymBool::Sym(ov);
                        }
                    }
                }
                6 => {
                    // Unsigned DIV r/m16: DX:AX / v -> AX = q, DX = r
                    let num = smt.fresh("divn32");
                    smt.define_bv(
                        &num,
                        32,
                        &format!(
                            "(concat {} {})",
                            state.regs[REG_DX].smt(),
                            state.regs[REG_AX].smt()
                        ),
                    );
                    let den = smt.fresh("divd32");
                    smt.define_bv(&den, 32, &format!("((_ zero_extend 16) {})", v.smt()));
                    let q32 = smt.fresh("divq32");
                    let r32 = smt.fresh("divr32");
                    smt.define_bv(&q32, 32, &format!("(bvudiv {num} {den})"));
                    smt.define_bv(&r32, 32, &format!("(bvurem {num} {den})"));
                    let t = smt.fresh("divtrap");
                    smt.define_bool(
                        &t,
                        &format!(
                            "(and {} (or (= {} #x0000) (bvugt {q32} #x0000ffff)))",
                            state.path_cond.smt(),
                            v.smt()
                        ),
                    );
                    *trapped = bool_or(smt, trapped, &SymBool::Sym(t));
                    let ax = smt.fresh("q16");
                    let dx = smt.fresh("r16");
                    smt.define_bv(&ax, 16, &format!("((_ extract 15 0) {q32})"));
                    smt.define_bv(&dx, 16, &format!("((_ extract 15 0) {r32})"));
                    state.regs[REG_AX] = Bv16::Sym(ax);
                    state.regs[REG_DX] = Bv16::Sym(dx);
                }
                7 => {
                    // Signed IDIV r/m16: DX:AX / v -> AX = q, DX = r
                    let num = smt.fresh("idivn32");
                    smt.define_bv(
                        &num,
                        32,
                        &format!(
                            "(concat {} {})",
                            state.regs[REG_DX].smt(),
                            state.regs[REG_AX].smt()
                        ),
                    );
                    let den = smt.fresh("idivd32");
                    smt.define_bv(&den, 32, &format!("((_ sign_extend 16) {})", v.smt()));
                    let q32 = smt.fresh("idivq32");
                    let r32 = smt.fresh("idivr32");
                    smt.define_bv(&q32, 32, &format!("(bvsdiv {num} {den})"));
                    smt.define_bv(&r32, 32, &format!("(bvsrem {num} {den})"));
                    let ax = smt.fresh("iq16");
                    let dx = smt.fresh("ir16");
                    smt.define_bv(&ax, 16, &format!("((_ extract 15 0) {q32})"));
                    smt.define_bv(&dx, 16, &format!("((_ extract 15 0) {r32})"));
                    let t = smt.fresh("idivtrap");
                    smt.define_bool(
                        &t,
                        &format!(
                            "(and {} (or (= {} #x0000) (not (= {q32} ((_ sign_extend 16) {ax})))))",
                            state.path_cond.smt(),
                            v.smt()
                        ),
                    );
                    *trapped = bool_or(smt, trapped, &SymBool::Sym(t));
                    state.regs[REG_AX] = Bv16::Sym(ax);
                    state.regs[REG_DX] = Bv16::Sym(dx);
                }
                _ => unreachable!(),
            }
        }
        // Group 4 (8-bit INC/DEC)
        0xFE => {
            let (kind, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let v = read_rm8(smt, cfg, &mut state, &loc)?;
            let res = match kind {
                0 => alu8_add_adc(
                    smt,
                    &mut state.flags,
                    &v,
                    &Bv8::Const(1),
                    &SymBool::Const(false),
                    false,
                ),
                1 => alu8_sub_sbb(
                    smt,
                    &mut state.flags,
                    &v,
                    &Bv8::Const(1),
                    &SymBool::Const(false),
                    false,
                ),
                _ => return Err(format!("unsupported FE /{kind} at 0x{start_pc:04x}")),
            };
            write_rm8(smt, cfg, &mut state, &loc, res)?;
        }
        // Group 5 (16-bit INC/DEC/CALL/JMP/PUSH)
        0xFF => {
            let (kind, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let v = read_rm16(smt, cfg, &mut state, &loc)?;
            match kind {
                0 => {
                    let res = alu16_add_adc(
                        smt,
                        &mut state.flags,
                        &v,
                        &Bv16::Const(1),
                        &SymBool::Const(false),
                        false,
                    );
                    write_rm16(smt, cfg, &mut state, &loc, res)?;
                }
                1 => {
                    let res = alu16_sub_sbb(
                        smt,
                        &mut state.flags,
                        &v,
                        &Bv16::Const(1),
                        &SymBool::Const(false),
                        false,
                    );
                    write_rm16(smt, cfg, &mut state, &loc, res)?;
                }
                4 => {
                    // JMP near r/m16
                    match v {
                        Bv16::Const(t) => return Ok(StepOutcome::Next(t as usize, state)),
                        Bv16::Sym(_) => {
                            return Err(format!("symbolic indirect JMP at 0x{start_pc:04x}"));
                        }
                    }
                }
                6 => {
                    state.push16(smt, &v);
                }
                _ => return Err(format!("unsupported FF /{kind} at 0x{start_pc:04x}")),
            }
        }
        // Non-wait x87 probe instructions (ONLY allowed when `cfg.x87_present` is `Some(...)`!):
        // `DB E3` (`FNINIT`), `DD /7` (`FNSTSW m16`), `D9 /7` (`FNSTCW m16`), `D9 /5` (`FLDCW m16`).
        0xDB if cfg.x87_present.is_some() => {
            let sub = read_u8_code(code, &mut pc)?;
            if sub != 0xE3 {
                return Err(format!(
                    "unsupported x87 DB 0x{sub:02x} at 0x{start_pc:04x}"
                ));
            }
            // `FNINIT`: resets SW=0x0000, CW=0x037F when present; bus NOP when absent.
        }
        0xDD if cfg.x87_present.is_some() => {
            let (kind, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            if kind != 7 {
                return Err(format!("unsupported x87 DD /{kind} at 0x{start_pc:04x}"));
            }
            if cfg.x87_present == Some(true) {
                write_rm16(smt, cfg, &mut state, &loc, Bv16::Const(0x0000))?;
            }
        }
        0xD9 if cfg.x87_present.is_some() => {
            let (kind, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            match kind {
                7 => {
                    // `FNSTCW m16`: writes default reset CW 0x037F if x87 present; bus NOP if absent.
                    if cfg.x87_present == Some(true) {
                        write_rm16(smt, cfg, &mut state, &loc, Bv16::Const(0x037F))?;
                    }
                }
                5 => {
                    // `FLDCW m16`: loads CW into x87 if present; bus NOP if absent.
                    let cw = read_rm16(smt, cfg, &mut state, &loc)?;
                    if cfg.x87_present == Some(true) {
                        x87_cw_loads.push(cw);
                    }
                }
                _ => return Err(format!("unsupported x87 D9 /{kind} at 0x{start_pc:04x}")),
            }
        }
        _ => {
            return Err(format!(
                "unimplemented 8086 opcode 0x{op:02x} at offset 0x{start_pc:04x}"
            ));
        }
    }

    Ok(StepOutcome::Next(pc, state))
}

/// Execute to an instruction boundary without substituting a synthetic
/// return. Only a forward, single-path, trap-free prefix is eligible.
/// Callers can prove a concrete value at this boundary and continue
/// execution from the same register, flag and memory state.
pub fn execute_prefix(
    smt: &mut SmtBuilder,
    cfg: &ExecConfig<'_>,
    mut state: CpuState,
    end: usize,
) -> Result<CpuState, String> {
    let mut pc = cfg.entry_pc;
    if end > cfg.code.len() || pc > end {
        return Err("bad symbolic prefix bounds".into());
    }
    let mut trapped = SymBool::Const(false);
    let mut mul = Vec::new();
    let mut cw = Vec::new();
    while pc < end {
        match step_one(smt, cfg, state, pc, &mut trapped, &mut mul, &mut cw)? {
            StepOutcome::Next(next, st) if next > pc && next <= end => {
                state = st;
                pc = next;
            }
            _ => return Err(format!("non-linear prefix before {end} at {pc}")),
        }
    }
    if trapped != SymBool::Const(false) || !mul.is_empty() || !cw.is_empty() {
        return Err("trap or abstract event in symbolic prefix".into());
    }
    Ok(state)
}

/// Symbolically execute an 8086 routine from `cfg.entry_pc` using min-PC path merging
/// until every execution path reaches `RETF` (or `RET` if `stop_on_near_ret`) or aborts.
pub fn execute_function(
    smt: &mut SmtBuilder,
    cfg: &ExecConfig<'_>,
    initial: CpuState,
) -> Result<ExecSummary, String> {
    let mut pending: BTreeMap<usize, CpuState> = BTreeMap::new();
    pending.insert(cfg.entry_pc, initial);

    let mut returned: Option<CpuState> = None;
    let mut aborted = SymBool::Const(false);
    let mut trapped = SymBool::Const(false);
    let mut unroll_overflow = SymBool::Const(false);
    let mut mul16_log: Vec<Mul16Event> = Vec::new();
    let mut x87_cw_loads: Vec<Bv16> = Vec::new();
    let mut backedge_counts: BTreeMap<(usize, usize), usize> = BTreeMap::new();
    let mut steps_executed = 0usize;

    let mut enqueue = |smt: &mut SmtBuilder,
                       map: &mut BTreeMap<usize, CpuState>,
                       from_pc: usize,
                       to_pc: usize,
                       st: CpuState| {
        if let Some(limit) = cfg.max_backedge_visits
            && to_pc <= from_pc
        {
            let cnt = backedge_counts.entry((from_pc, to_pc)).or_insert(0);
            if *cnt >= limit {
                unroll_overflow = bool_or(smt, &unroll_overflow, &st.path_cond);
                return;
            }
            *cnt += 1;
        }
        if let Some(existing) = map.remove(&to_pc) {
            let merged = merge_states(smt, existing, st);
            map.insert(to_pc, merged);
        } else {
            map.insert(to_pc, st);
        }
    };

    while let Some((&pc, _)) = pending.iter().next() {
        let state = pending.remove(&pc).unwrap();
        steps_executed += 1;
        if steps_executed > cfg.max_steps {
            return Err(format!(
                "symbolic execution exceeded max_steps ({}) at pc=0x{pc:04x} (possible non-terminating symbolic loop)",
                cfg.max_steps
            ));
        }

        match step_one(
            smt,
            cfg,
            state,
            pc,
            &mut trapped,
            &mut mul16_log,
            &mut x87_cw_loads,
        )? {
            StepOutcome::Next(next_pc, next_state) => {
                enqueue(smt, &mut pending, pc, next_pc, next_state);
            }
            StepOutcome::Branch {
                taken_pc,
                taken,
                fall_pc,
                fall,
            } => {
                enqueue(smt, &mut pending, pc, taken_pc, taken);
                enqueue(smt, &mut pending, pc, fall_pc, fall);
            }
            StepOutcome::Returned(st) => {
                returned = match returned {
                    None => Some(st),
                    Some(prev) => Some(merge_states(smt, prev, st)),
                };
            }
            StepOutcome::Aborted(cond) => {
                aborted = bool_or(smt, &aborted, &cond);
            }
        }
    }

    Ok(ExecSummary {
        returned,
        aborted,
        trapped,
        unroll_overflow,
        mul16_log,
        x87_cw_loads,
        steps_executed,
    })
}

/// Audit a real-mode 8086 instruction stream that may contain ONLY the 4 non-wait x87 probe
/// opcodes (`DB E3` `FNINIT`, `DD /7` `FNSTSW`, `D9 /7` `FNSTCW`, `D9 /5` `FLDCW`) and
/// strictly FORBIDS `0x9B` (`WAIT`), all 186+/286+/386+ opcodes, and all other `D8..DF` opcodes!
pub fn audit_8086_with_nonwait_x87_probe(code: &[u8]) -> Result<usize, String> {
    let mut pc = 0usize;
    let mut count = 0usize;
    while pc < code.len() {
        let start = pc;
        let op = loop {
            let b = read_u8_code(code, &mut pc)?;
            match b {
                0x26 | 0x2E | 0x36 | 0x3E | 0xF0 | 0xF2 | 0xF3 => continue,
                0x64..=0x67 => {
                    return Err(format!(
                        "386+ prefix 0x{b:02x} at 0x{start:04x} forbidden in 8086 mode"
                    ));
                }
                _ => break b,
            }
        };
        if op == 0x9B {
            return Err(format!(
                "WAIT (0x9B) at 0x{start:04x} forbidden in non-wait x87 probe!"
            ));
        }
        let skip_modrm = |pc: &mut usize| -> Result<u8, String> {
            let modrm = read_u8_code(code, pc)?;
            let md = (modrm >> 6) & 3;
            let reg = (modrm >> 3) & 7;
            let rm = modrm & 7;
            match md {
                0 if rm == 6 => {
                    let _ = read_u16_code(code, pc)?;
                }
                1 => {
                    let _ = read_u8_code(code, pc)?;
                }
                2 => {
                    let _ = read_u16_code(code, pc)?;
                }
                _ => {}
            }
            Ok(reg)
        };
        match op {
            0xDB => {
                let sub = read_u8_code(code, &mut pc)?;
                if sub != 0xE3 {
                    return Err(format!("forbidden x87 DB 0x{sub:02x} at 0x{start:04x}"));
                }
            }
            0xDD => {
                let reg = skip_modrm(&mut pc)?;
                if reg != 7 {
                    return Err(format!("forbidden x87 DD /{reg} at 0x{start:04x}"));
                }
            }
            0xD9 => {
                let reg = skip_modrm(&mut pc)?;
                if reg != 5 && reg != 7 {
                    return Err(format!("forbidden x87 D9 /{reg} at 0x{start:04x}"));
                }
            }
            _ => {
                // Step one pure-8086 instruction cleanly via the exact same decoder lengths:
                let rest = &code[start..];
                let mut tmp = start;
                let op2 = loop {
                    let b = read_u8_code(code, &mut tmp)?;
                    if matches!(b, 0x26 | 0x2E | 0x36 | 0x3E | 0xF0 | 0xF2 | 0xF3) {
                        continue;
                    }
                    break b;
                };
                match op2 {
                    0x00..=0x3B if (op2 & 7) <= 3 => {
                        skip_modrm(&mut tmp)?;
                    }
                    0x04..=0x3D if (op2 & 7) == 4 => {
                        read_u8_code(code, &mut tmp)?;
                    }
                    0x04..=0x3D if (op2 & 7) == 5 => {
                        read_u16_code(code, &mut tmp)?;
                    }
                    0x06
                    | 0x07
                    | 0x0E
                    | 0x16
                    | 0x17
                    | 0x1E
                    | 0x1F
                    | 0x27
                    | 0x2F
                    | 0x37
                    | 0x3F
                    | 0x40..=0x5F
                    | 0x90..=0x99
                    | 0x9C..=0x9F
                    | 0xA4..=0xA7
                    | 0xAA..=0xAF
                    | 0xC3
                    | 0xCB
                    | 0xCC
                    | 0xCE
                    | 0xCF
                    | 0xD7
                    | 0xF4
                    | 0xF5
                    | 0xF8..=0xFD => {}
                    0x70..=0x7F | 0xA8 | 0xB0..=0xB7 | 0xCD | 0xD4 | 0xD5 | 0xE0..=0xE7 | 0xEB => {
                        read_u8_code(code, &mut tmp)?;
                    }
                    0x80 | 0x82 | 0x83 => {
                        skip_modrm(&mut tmp)?;
                        read_u8_code(code, &mut tmp)?;
                    }
                    0x81 => {
                        skip_modrm(&mut tmp)?;
                        read_u16_code(code, &mut tmp)?;
                    }
                    0x84..=0x8F | 0xC4 | 0xC5 | 0xD0..=0xD3 | 0xFE | 0xFF => {
                        skip_modrm(&mut tmp)?;
                    }
                    0x9A | 0xEA => {
                        read_u16_code(code, &mut tmp)?;
                        read_u16_code(code, &mut tmp)?;
                    }
                    0xA0..=0xA3 | 0xA9 | 0xB8..=0xBF | 0xC2 | 0xCA | 0xE8 | 0xE9 => {
                        read_u16_code(code, &mut tmp)?;
                    }
                    0xC6 => {
                        skip_modrm(&mut tmp)?;
                        read_u8_code(code, &mut tmp)?;
                    }
                    0xC7 => {
                        skip_modrm(&mut tmp)?;
                        read_u16_code(code, &mut tmp)?;
                    }
                    0xEC..=0xEF => {}
                    0xF6 => {
                        let reg = skip_modrm(&mut tmp)?;
                        if reg <= 1 {
                            read_u8_code(code, &mut tmp)?;
                        }
                    }
                    0xF7 => {
                        let reg = skip_modrm(&mut tmp)?;
                        if reg <= 1 {
                            read_u16_code(code, &mut tmp)?;
                        }
                    }
                    _ => {
                        return Err(format!(
                            "unrecognized 8086 opcode 0x{op2:02x} at 0x{start:04x} (rest len {})",
                            rest.len()
                        ));
                    }
                }
                pc = tmp;
            }
        }
        count += 1;
    }
    Ok(count)
}

/// Pure-8086 opcode whitelist audit: decodes an entire instruction stream from `start..end`
/// (with jump-reachable linear decoding) and rejects any 186/286/386+ opcodes.
pub fn audit_pure_8086_stream(code: &[u8]) -> Result<usize, String> {
    walk_pure_8086(code, |_, _| {})
}

/// Enumerate instruction boundaries with the same strict opcode and
/// operand checks used by the byte-stream audit.
pub(crate) fn walk_pure_8086(
    code: &[u8],
    mut visit: impl FnMut(usize, usize),
) -> Result<usize, String> {
    let mut pc = 0usize;
    let mut count = 0usize;
    while pc < code.len() {
        let start = pc;
        let op = loop {
            let b = read_u8_code(code, &mut pc)?;
            match b {
                0x26 | 0x2E | 0x36 | 0x3E | 0xF0 | 0xF2 | 0xF3 => continue,
                0x64..=0x67 => {
                    return Err(format!(
                        "386+ prefix 0x{b:02x} at 0x{start:04x} forbidden in 8086 mode"
                    ));
                }
                _ => break b,
            }
        };
        // Reject known 186/286/386 opcodes
        match op {
            0x0F => {
                return Err(format!(
                    "286/386 0x0F escape at 0x{start:04x} forbidden in 8086 mode"
                ));
            }
            0x60..=0x63 | 0x68..=0x6F | 0xC0 | 0xC1 | 0xC8 | 0xC9 => {
                return Err(format!(
                    "186+ opcode 0x{op:02x} at 0x{start:04x} forbidden in 8086 mode"
                ));
            }
            _ => {}
        }
        // Skip operands cleanly using exact 8086 instruction lengths
        let skip_modrm = |pc: &mut usize| -> Result<u8, String> {
            let modrm = read_u8_code(code, pc)?;
            let md = (modrm >> 6) & 3;
            let reg = (modrm >> 3) & 7;
            let rm = modrm & 7;
            match md {
                0 if rm == 6 => {
                    let _ = read_u16_code(code, pc)?;
                }
                1 => {
                    let _ = read_u8_code(code, pc)?;
                }
                2 => {
                    let _ = read_u16_code(code, pc)?;
                }
                _ => {}
            }
            Ok(reg)
        };
        match op {
            0x00..=0x3B if (op & 7) <= 3 => {
                skip_modrm(&mut pc)?;
            }
            0x04..=0x3D if (op & 7) == 4 => {
                read_u8_code(code, &mut pc)?;
            }
            0x04..=0x3D if (op & 7) == 5 => {
                read_u16_code(code, &mut pc)?;
            }
            0x06
            | 0x07
            | 0x0E
            | 0x16
            | 0x17
            | 0x1E
            | 0x1F
            | 0x27
            | 0x2F
            | 0x37
            | 0x3F
            | 0x40..=0x5F
            | 0x90..=0x99
            | 0x9B..=0x9F
            | 0xA4..=0xA7
            | 0xAA..=0xAF
            | 0xC3
            | 0xCB
            | 0xCC
            | 0xCE
            | 0xCF
            | 0xD7
            | 0xF4
            | 0xF5
            | 0xF8..=0xFD => {}
            0x70..=0x7F | 0xA8 | 0xB0..=0xB7 | 0xCD | 0xD4 | 0xD5 | 0xE0..=0xE7 | 0xEB => {
                read_u8_code(code, &mut pc)?;
            }
            0x80 | 0x82 | 0x83 => {
                skip_modrm(&mut pc)?;
                read_u8_code(code, &mut pc)?;
            }
            0x81 => {
                skip_modrm(&mut pc)?;
                read_u16_code(code, &mut pc)?;
            }
            0x84..=0x8F | 0xC4 | 0xC5 | 0xD0..=0xD3 | 0xFE | 0xFF => {
                skip_modrm(&mut pc)?;
            }
            0x9A | 0xEA => {
                read_u16_code(code, &mut pc)?;
                read_u16_code(code, &mut pc)?;
            }
            0xA0..=0xA3 | 0xA9 | 0xB8..=0xBF | 0xC2 | 0xCA | 0xE8 | 0xE9 => {
                read_u16_code(code, &mut pc)?;
            }
            0xC6 => {
                skip_modrm(&mut pc)?;
                read_u8_code(code, &mut pc)?;
            }
            0xC7 => {
                skip_modrm(&mut pc)?;
                read_u16_code(code, &mut pc)?;
            }
            0xEC..=0xEF => {}
            0xF6 => {
                let reg = skip_modrm(&mut pc)?;
                if reg <= 1 {
                    read_u8_code(code, &mut pc)?;
                }
            }
            0xF7 => {
                let reg = skip_modrm(&mut pc)?;
                if reg <= 1 {
                    read_u16_code(code, &mut pc)?;
                }
            }
            _ => {
                return Err(format!(
                    "unrecognized 8086 opcode 0x{op:02x} at 0x{start:04x}"
                ));
            }
        }
        visit(start, pc);
        count += 1;
    }
    Ok(count)
}
