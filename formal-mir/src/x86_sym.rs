//! Exact 16-bit real-mode 8086 operational semantics & symbolic execution engine
//! for MIR template proofs and end-to-end `rustc` compiled `.OBJ` translation validation.
//!
//! Features:
//! - Bit-exact 8086 ALU, flags (`CF, PF, ZF, SF, IF, DF, OF` + preserved `PUSHF/POPF` bits),
//!   ModRM addressing, string instructions (`REP MOVSB/W`, `REP STOSB/W`, `REPE CMPSB`),
//!   8/16-bit `MUL/IMUL/DIV/IDIV` (with exact division-by-zero & overflow trap tracking),
//!   and BOTH concrete AND symbolic `CL` shifts/rotates (`0xD2` / `0xD3`).
//! - Call-stack-aware min-PC state merging (`(Reverse(depth), call_stack, pc)`): handles
//!   intra-CGU relaxed near calls (`90 0E E8 rel16`), relocated `CALL FAR` / `JMP FAR`,
//!   and indirect `Thunk16` dispatch (`JMP AX` over registered trampolines, even when `AX`
//!   is a symbolic `ITE` expression!) without losing concrete return addresses.
//! - Optional top-level `RETF` stack pop (`pop_top_retf`), proving `SP_after == SP_before + 4`
//!   and exact preservation of `[ret_ip, ret_cs]` on the caller's stack frame.

use crate::smt::{SmtBuilder, SolverKind, bv_lit, is_unsat_quiet};
use std::cmp::Reverse;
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
    /// Requires `DS == SS` (and `ES == DS` on string instructions).
    Flat16,
    /// Pure `QF_BV` concrete-slot 16-bit memory (no SMT `Array` theory).
    Flat16Bv,
    /// Full 16:16 segmented byte array `(Array (_ BitVec 32) (_ BitVec 8))`.
    Segmented32,
}

/// Exact symbolic byte-addressable memory with sound concrete-address write overlay.
#[derive(Clone, Debug)]
pub struct SymMem {
    pub model: MemModel,
    pub init_base: String,
    pub base: String,
    /// Concrete-address writes performed since `base` (`mem_init` or last flushed array).
    pub overlay: BTreeMap<u32, Bv8>,
    /// Pre-seeded & lazily-discovered initial bytes of `init_base` (`mem_init`).
    pub init_known: BTreeMap<u32, Bv8>,
    /// Set to `true` whenever a symbolic memory address is read or written.
    pub saw_symbolic_addr: bool,
    /// When `true` on `Flat16Bv`, encountering a symbolic address sets `saw_symbolic_addr`
    /// without panicking so callers can cleanly re-run in `QF_ABV` (`MemModel::Flat16`).
    pub probe_symbolic_only: bool,
}

impl SymMem {
    pub fn new(smt: &mut SmtBuilder, model: MemModel, name: &str) -> Self {
        match model {
            MemModel::Flat16 => {
                smt.line(&format!(
                    "(declare-const {name} (Array (_ BitVec 16) (_ BitVec 8)))"
                ));
            }
            MemModel::Flat16Bv => {}
            MemModel::Segmented32 => {
                smt.line(&format!(
                    "(declare-const {name} (Array (_ BitVec 32) (_ BitVec 8)))"
                ));
            }
        }
        Self {
            model,
            init_base: name.to_string(),
            base: name.to_string(),
            overlay: BTreeMap::new(),
            init_known: BTreeMap::new(),
            saw_symbolic_addr: false,
            probe_symbolic_only: false,
        }
    }

    pub fn addr_bits(&self) -> u32 {
        match self.model {
            MemModel::Flat16 | MemModel::Flat16Bv => 16,
            MemModel::Segmented32 => 32,
        }
    }

    pub fn lookup_or_declare_init_u8(&mut self, smt: &mut SmtBuilder, k: u32) -> Bv8 {
        if let Some(v) = self.init_known.get(&k) {
            return v.clone();
        }
        if self.model == MemModel::Flat16Bv {
            let sym = format!("{}_u{k:04x}", self.init_base);
            smt.ensure_bv_declared(&sym, 8);
            let v = Bv8::Sym(sym);
            self.init_known.insert(k, v.clone());
            return v;
        }
        let addr = bv_lit(k as u128, self.addr_bits());
        let fresh = smt.fresh("b");
        smt.define_bv(&fresh, 8, &format!("(select {} {addr})", self.base));
        Bv8::Sym(fresh)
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
                return self.lookup_or_declare_init_u8(smt, k);
            }
            if self.base == self.init_base
                && let Some(v) = self.init_known.get(&k)
            {
                return v.clone();
            }
            let addr = bv_lit(k as u128, self.addr_bits());
            let fresh = smt.fresh("b");
            smt.define_bv(&fresh, 8, &format!("(select {} {addr})", self.base));
            return Bv8::Sym(fresh);
        }
        self.saw_symbolic_addr = true;
        if self.model == MemModel::Flat16Bv && self.probe_symbolic_only {
            return Bv8::Const(0);
        }
        self.flush_to_array(smt);
        let addr = self.smt_addr(seg, off);
        let fresh = smt.fresh("b");
        smt.define_bv(&fresh, 8, &format!("(select {} {addr})", self.base));
        Bv8::Sym(fresh)
    }

    pub fn write_u8(&mut self, smt: &mut SmtBuilder, seg: &Bv16, off: &Bv16, val: Bv8) {
        if let Some(k) = self.concrete_key(seg, off) {
            self.overlay.insert(k, val);
            return;
        }
        self.saw_symbolic_addr = true;
        if self.model == MemModel::Flat16Bv && self.probe_symbolic_only {
            return;
        }
        self.flush_to_array(smt);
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

    pub fn read_u32(&mut self, smt: &mut SmtBuilder, seg: &Bv16, off: &Bv16) -> String {
        let lo = self.read_u16(smt, seg, off);
        let off2 = bv16_add_const(smt, off, 2);
        let hi = self.read_u16(smt, seg, &off2);
        let n = smt.fresh("dw");
        smt.define_bv(&n, 32, &format!("(concat {} {})", hi.smt(), lo.smt()));
        n
    }

    pub fn write_u32(&mut self, smt: &mut SmtBuilder, seg: &Bv16, off: &Bv16, sym32: &str) {
        let lo_n = smt.fresh("dwlo");
        let hi_n = smt.fresh("dwhi");
        smt.define_bv(&lo_n, 16, &format!("((_ extract 15 0) {sym32})"));
        smt.define_bv(&hi_n, 16, &format!("((_ extract 31 16) {sym32})"));
        let off2 = bv16_add_const(smt, off, 2);
        self.write_u16(smt, seg, off, &Bv16::Sym(lo_n));
        self.write_u16(smt, seg, &off2, &Bv16::Sym(hi_n));
    }

    pub fn read_u64(&mut self, smt: &mut SmtBuilder, seg: &Bv16, off: &Bv16) -> String {
        let lo = self.read_u32(smt, seg, off);
        let off4 = bv16_add_const(smt, off, 4);
        let hi = self.read_u32(smt, seg, &off4);
        let n = smt.fresh("qw");
        smt.define_bv(&n, 64, &format!("(concat {hi} {lo})"));
        n
    }

    pub fn write_u64(&mut self, smt: &mut SmtBuilder, seg: &Bv16, off: &Bv16, sym64: &str) {
        let lo_n = smt.fresh("qwlo");
        let hi_n = smt.fresh("qwhi");
        smt.define_bv(&lo_n, 32, &format!("((_ extract 31 0) {sym64})"));
        smt.define_bv(&hi_n, 32, &format!("((_ extract 63 32) {sym64})"));
        let off4 = bv16_add_const(smt, off, 4);
        self.write_u32(smt, seg, off, &lo_n);
        self.write_u32(smt, seg, &off4, &hi_n);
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

    /// Standard ABI entry flags (arbitrary `CF/PF/ZF/SF/IF/OF`, `DF == 0` per System V / rust16 ABI).
    pub fn fresh_abi_entry(smt: &mut SmtBuilder, prefix: &str) -> Self {
        let mut fl = Self::fresh_symbolic(smt, prefix);
        fl.df = SymBool::Const(false);
        fl
    }

    pub fn pack(&self, smt: &mut SmtBuilder) -> Bv16 {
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

/// Symbolic 8087/287/387 register-stack element (pushed at back = `ST(0)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum X87Slot {
    /// 32-bit IEEE-754 value (`(_ BitVec 32)` SMT term).
    F32(String),
    /// 64-bit IEEE-754 value (`(_ BitVec 64)` SMT term).
    F64(String),
}

/// Symbolic 8087/287/387 FPU state (Control Word, Status Word, and 8-register stack).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct X87State {
    pub cw: Bv16,
    pub sw: Bv16,
    /// `stack.last()` is `ST(0)`, `stack[len - 1 - i]` is `ST(i)` (`len <= 8`).
    pub stack: Vec<X87Slot>,
}

impl Default for X87State {
    fn default() -> Self {
        Self {
            cw: Bv16::Const(0x037F),
            sw: Bv16::Const(0x0000),
            stack: Vec::new(),
        }
    }
}

/// Complete 16-bit real-mode 8086 (+ optional 8087) symbolic execution state.
#[derive(Clone, Debug)]
pub struct CpuState {
    pub regs: [Bv16; 8],
    pub segs: [Bv16; 4],
    pub flags: Flags16,
    pub mem: SymMem,
    pub path_cond: SymBool,
    /// Upper 16 bits `[31:16]` of 386 32-bit GPRs `EAX..EDI` (untouched by 16-bit instructions).
    pub regs_hi: [Bv16; 8],
    /// Self-validating `(ax_at_cwd, dx_from_cwd)` witness recorded by `CWD` (`0x99`).
    pub cwd_pair: Option<(Bv16, Bv16)>,
    /// Self-validating `([eax_lo, eax_hi], [edx_lo, edx_hi])` witness recorded by 386 `CDQ` (`66 99`).
    pub cdq_pair: Option<([Bv16; 2], [Bv16; 2])>,
    /// Symbolic 8087/287/387 coprocessor state.
    pub x87: X87State,
}

#[derive(Clone, Debug)]
pub struct Mul16Event {
    pub ax_in: Bv16,
    pub src_in: Bv16,
    pub prod_sym: String,
}

/// Outcome of executing a 16-bit function symbolically from entry to `RETF`/`RET`/abort.
#[derive(Clone, Debug)]
pub struct ExecSummary {
    /// Merged state across all normal-return (`RETF` / `RET`) paths.
    pub returned: Option<CpuState>,
    /// Popped `(ret_ip, ret_cs)` when `pop_top_retf` is enabled.
    pub ret_addr_popped: Option<(Bv16, Bv16)>,
    /// Condition under which `rust16_abort` / `fail` was invoked.
    pub aborted: SymBool,
    /// Condition under which CPU divide-by-zero / overflow / invalid indirect target trap occurred.
    pub trapped: SymBool,
    /// Condition under which a symbolic loop exceeded `max_backedge_visits`.
    pub unroll_overflow: SymBool,
    /// Condition under which `FWAIT` (`0x9B`) or a non-probe x87 opcode executed while `has_x87_hw == false`.
    pub x87_wait_on_absent_hw: SymBool,
    /// Condition under which an x87 arithmetic/store opcode executed with any exception unmasked (`(cw & 0x3F) != 0x3F`) or stack overflow/underflow.
    pub x87_unmasked_exception_possible: SymBool,
    /// Total x87 (`0x9B` / `0xD8..=0xDF`) instructions executed across visited paths.
    pub x87_insns_executed: usize,
    /// Ordered log of 16x16->32 `MUL` instructions when `abstract_mul16` is enabled.
    pub mul16_log: Vec<Mul16Event>,
    /// True if any visited execution step read or wrote a symbolic memory address.
    pub saw_symbolic_addr: bool,
    /// Total symbolic instructions executed across all visited PCs.
    pub steps_executed: usize,
}

/// Custom external far-call hook: returns `Ok(true)` if handled in-place, `Ok(false)` to fall back.
pub type FarCallHook<'a> = &'a dyn Fn(&mut SmtBuilder, &mut CpuState, &str) -> Result<bool, String>;

/// CPU model numbers are identifiers. In particular 8086 and 8088 precede 186.
/// Keep the public numeric configuration, then decode once before dispatch or CFG construction.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(crate) enum Isa {
    I8086,
    I186,
    I286,
    I386,
}

impl TryFrom<u16> for Isa {
    type Error = String;

    fn try_from(model: u16) -> Result<Self, String> {
        match model {
            86 | 88 | 8086 | 8088 => Ok(Self::I8086),
            186 => Ok(Self::I186),
            286 => Ok(Self::I286),
            386 => Ok(Self::I386),
            _ => Err(format!("unsupported symbolic x86 CPU model {model}")),
        }
    }
}

/// Configuration for running symbolic execution on a code buffer.
pub struct ExecConfig<'a> {
    pub code: &'a [u8],
    pub entry_pc: usize,
    /// Map from code offset of `0x9A` far-call operand (`call_pc + 1`) to symbol name.
    pub far_calls: BTreeMap<usize, String>,
    /// Optional semantic summary hook for external `far_calls` (e.g. `compiler_builtins` or drop glue).
    pub far_call_hook: Option<FarCallHook<'a>>,
    /// Code segment paragraph matching `segs[SEG_CS]` for in-buffer `CALL FAR` / `JMP FAR`.
    pub code_seg: u16,
    /// Registered valid indirect `JMP r/m16` / `CALL r/m16` target offsets (e.g. `Thunk16` trampolines).
    pub known_indirect_targets: Vec<u16>,
    /// Entry PCs of diverging panic/abort functions (`-> !`, e.g. `core::panicking::*`);
    /// reaching any PC in `abort_pcs` records `aborted |= state.path_cond`.
    pub abort_pcs: BTreeSet<usize>,
    /// Maximum instruction steps before failing.
    pub max_steps: usize,
    /// Whether `Flat16` strictly rejects accesses using `ES` or `CS` segment overrides.
    pub strict_flat_seg: bool,
    /// Whether `RET` (near `0xC3`) terminates top-level execution when `call_stack` is empty.
    pub stop_on_near_ret: bool,
    /// When true, `MUL r/m16` (`0xF7 /4`) introduces a fresh 32-bit product symbol and logs it.
    pub abstract_mul16: bool,
    /// Optional per-back-edge unroll limit for bounded loops.
    pub max_backedge_visits: Option<usize>,
    /// When `Some(top_sp)`, `RETF` executes nested 8086 far-return whenever `SP != top_sp`.
    pub nested_retf_top_sp: Option<u16>,
    /// When true, top-level `RETF` pops `(ret_ip, ret_cs)` off the stack so `SP_after == SP_before + 4`.
    pub pop_top_retf: bool,
    /// Target x86 CPU tier (`8086` default: unmasked 8-bit `CL`; `>= 186` e.g. `286`/`386`: `CL & 0x1F` + `0xC0`/`0xC1`).
    pub cpu_tier: u16,
    /// Whether an 8087/287/387 hardware FPU is physically installed (`false` = bare 8086 by default; can be symbolic!).
    pub has_x87_hw: SymBool,
    /// Optional dual-solver infeasible-branch pruner: drops a branch target iff all configured solvers prove its `path_cond` is `UNSAT`.
    pub prune_infeasible_branches: Option<SolverKind>,
}

impl<'a> ExecConfig<'a> {
    pub fn new(code: &'a [u8], entry_pc: usize) -> Self {
        Self {
            code,
            entry_pc,
            far_calls: BTreeMap::new(),
            far_call_hook: None,
            code_seg: 0x1000,
            known_indirect_targets: Vec::new(),
            abort_pcs: BTreeSet::new(),
            max_steps: 100_000,
            strict_flat_seg: true,
            stop_on_near_ret: false,
            abstract_mul16: false,
            max_backedge_visits: None,
            nested_retf_top_sp: None,
            pop_top_retf: false,
            cpu_tier: 8086,
            has_x87_hw: SymBool::Const(false),
            prune_infeasible_branches: None,
        }
    }
}

/// Returns `true` if `sym` is a diverging Rust/DOS panic or abort entry point (`-> !`).
pub fn is_diverging_abort_symbol(sym: &str) -> bool {
    sym == "rust16_abort"
        || sym == "fail"
        || sym == "rust_begin_unwind"
        || sym.contains("panicking")
        || sym.contains("panic_bounds_check")
        || sym.contains("panic_const")
        || sym.contains("slice_end_index")
        || sym.contains("slice_start_index")
        || sym.contains("slice_index_order")
}

// ============================================================================
// Pure Bitvector & Boolean Builders (with constant folding + DAG sharing)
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

fn possible_bv8(smt: &SmtBuilder, v: &Bv8) -> Option<BTreeSet<u8>> {
    match v {
        Bv8::Const(b) => Some(BTreeSet::from([*b])),
        Bv8::Sym(s) => smt.get_bv8_consts(s).cloned(),
    }
}

fn possible_bv16(smt: &SmtBuilder, v: &Bv16) -> Option<BTreeSet<u16>> {
    match v {
        Bv16::Const(w) => Some(BTreeSet::from([*w])),
        Bv16::Sym(s) => smt.get_bv16_consts(s).cloned(),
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
            if let (Some(mut st), Some(se)) = (possible_bv16(smt, t), possible_bv16(smt, e)) {
                st.extend(se);
                smt.record_bv16_consts(&n, st);
            }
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
            if let (Bv8::Sym(ts), Bv8::Sym(es)) = (t, e) {
                smt.record_bv8_ite(&n, cs, ts, es);
            }
            if let (Some(mut st), Some(se)) = (possible_bv8(smt, t), possible_bv8(smt, e)) {
                st.extend(se);
                smt.record_bv8_consts(&n, st);
            }
            Bv8::Sym(n)
        }
    }
}

pub fn bv16_lo(smt: &mut SmtBuilder, v: &Bv16) -> Bv8 {
    match v {
        Bv16::Const(x) => Bv8::Const(*x as u8),
        Bv16::Sym(s) => {
            let n = smt.fresh("lo");
            smt.define_bv(&n, 8, &format!("((_ extract 7 0) {s})"));
            if let Some(sv) = smt.get_bv16_consts(s).cloned() {
                smt.record_bv8_consts(&n, sv.into_iter().map(|w| w as u8).collect());
            }
            Bv8::Sym(n)
        }
    }
}

pub fn bv16_hi(smt: &mut SmtBuilder, v: &Bv16) -> Bv8 {
    match v {
        Bv16::Const(x) => Bv8::Const((*x >> 8) as u8),
        Bv16::Sym(s) => {
            let n = smt.fresh("hi");
            smt.define_bv(&n, 8, &format!("((_ extract 15 8) {s})"));
            if let Some(sv) = smt.get_bv16_consts(s).cloned() {
                smt.record_bv8_consts(&n, sv.into_iter().map(|w| (w >> 8) as u8).collect());
            }
            Bv8::Sym(n)
        }
    }
}

pub fn bv16_from_bytes(smt: &mut SmtBuilder, lo: Bv8, hi: Bv8) -> Bv16 {
    let dom = match (possible_bv8(smt, &lo), possible_bv8(smt, &hi)) {
        (Some(slo), Some(shi)) if slo.len() * shi.len() <= 16 => {
            let mut out = BTreeSet::new();
            for &l in &slo {
                for &h in &shi {
                    out.insert(u16::from_le_bytes([l, h]));
                }
            }
            Some(out)
        }
        _ => None,
    };
    match (lo, hi) {
        (Bv8::Const(l), Bv8::Const(h)) => Bv16::Const(u16::from_le_bytes([l, h])),
        (Bv8::Sym(l), Bv8::Sym(h)) => {
            if let (Some(pl), Some(ph)) = (smt.lo16_parent(&l), smt.hi16_parent(&h))
                && pl == ph
            {
                return Bv16::Sym(pl.to_string());
            }
            let ite_lift = match (smt.bv8_ite_parts(&l), smt.bv8_ite_parts(&h)) {
                (Some((cl, tl, el)), Some((ch, th, eh))) if cl == ch => match (
                    smt.lo16_parent(tl),
                    smt.hi16_parent(th),
                    smt.lo16_parent(el),
                    smt.hi16_parent(eh),
                ) {
                    (Some(wt1), Some(wt2), Some(we1), Some(we2)) if wt1 == wt2 && we1 == we2 => {
                        Some((cl.to_string(), wt1.to_string(), we1.to_string()))
                    }
                    _ => None,
                },
                _ => None,
            };
            if let Some((cond_s, wt_s, we_s)) = ite_lift {
                return bv16_ite(
                    smt,
                    &SymBool::Sym(cond_s),
                    &Bv16::Sym(wt_s),
                    &Bv16::Sym(we_s),
                );
            }
            let n = smt.fresh("w");
            smt.define_bv(&n, 16, &format!("(concat {h} {l})"));
            if let Some(d) = dom {
                smt.record_bv16_consts(&n, d);
            }
            Bv16::Sym(n)
        }
        (l, h) => {
            let n = smt.fresh("w");
            smt.define_bv(&n, 16, &format!("(concat {} {})", h.smt(), l.smt()));
            if let Some(d) = dom {
                smt.record_bv16_consts(&n, d);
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
// Exact 8086 ALU & Shift Operations (8-bit and 16-bit)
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
    if matches!(cin, SymBool::Const(false)) && a == b {
        if update_cf {
            flags.cf = SymBool::Const(false);
        }
        flags.of = SymBool::Const(false);
        let rv = Bv16::Const(0);
        set_szp_16(smt, flags, &rv);
        return rv;
    }
    if matches!(cin, SymBool::Const(false)) {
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
    if matches!(cin, SymBool::Const(false)) && a == b {
        if update_cf {
            flags.cf = SymBool::Const(false);
        }
        flags.of = SymBool::Const(false);
        let rv = Bv8::Const(0);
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
            (
                msb_b.clone(),
                bool_xor(smt, &SymBool::Sym(r_msb), &msb_b),
                false,
            )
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
            (
                lsb_b,
                bool_xor(smt, &SymBool::Sym(b15), &SymBool::Sym(b14)),
                false,
            )
        }
        2 => {
            smt.define_bv(
                &res,
                16,
                &format!("(concat ((_ extract 14 0) {vs}) {cf_bit})"),
            );
            let r_msb = smt.fresh("rmsb");
            smt.define_bool(&r_msb, &format!("(= ((_ extract 15 15) {res}) #b1)"));
            (
                msb_b.clone(),
                bool_xor(smt, &SymBool::Sym(r_msb), &msb_b),
                false,
            )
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
            (
                lsb_b,
                bool_xor(smt, &SymBool::Sym(b15), &SymBool::Sym(b14)),
                false,
            )
        }
        4 => {
            smt.define_bv(&res, 16, &format!("(concat ((_ extract 14 0) {vs}) #b0)"));
            let r_msb = smt.fresh("rmsb");
            smt.define_bool(&r_msb, &format!("(= ((_ extract 15 15) {res}) #b1)"));
            (
                msb_b.clone(),
                bool_xor(smt, &SymBool::Sym(r_msb), &msb_b),
                true,
            )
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

/// Exact symbolic 8-bit shift/rotate by `CL` (`0xD2`) over all `2^8` shift counts `0..=255`.
fn shift8_by_sym_cl(
    smt: &mut SmtBuilder,
    flags: &mut Flags16,
    kind: u8,
    v: &Bv8,
    cl: &str,
) -> Result<Bv8, String> {
    let vs = v.smt();
    let old_fl = flags.clone();
    let nz_n = smt.fresh("cl8_nz");
    smt.define_bool(&nz_n, &format!("(not (= {cl} #x00))"));
    let nz = SymBool::Sym(nz_n);
    let res = smt.fresh("sh8cl");
    let cf_n = smt.fresh("cf8cl");
    let of_n = smt.fresh("of8cl");

    match kind {
        0 => {
            // ROL r/m8, cl
            smt.define_bv(
                &res,
                8,
                &format!(
                    "(let ((amt (bvand {cl} #x07))) (bvor (bvshl {vs} amt) (bvlshr {vs} (bvand (bvsub #x08 amt) #x07))))"
                ),
            );
            smt.define_bool(&cf_n, &format!("(= ((_ extract 0 0) {res}) #b1)"));
            smt.define_bool(
                &of_n,
                &format!("(not (= ((_ extract 7 7) {res}) ((_ extract 0 0) {res})))"),
            );
            flags.cf = bool_ite(smt, &nz, &SymBool::Sym(cf_n), &old_fl.cf);
            flags.of = bool_ite(smt, &nz, &SymBool::Sym(of_n), &old_fl.of);
        }
        1 => {
            // ROR r/m8, cl
            smt.define_bv(
                &res,
                8,
                &format!(
                    "(let ((amt (bvand {cl} #x07))) (bvor (bvlshr {vs} amt) (bvshl {vs} (bvand (bvsub #x08 amt) #x07))))"
                ),
            );
            smt.define_bool(&cf_n, &format!("(= ((_ extract 7 7) {res}) #b1)"));
            smt.define_bool(
                &of_n,
                &format!("(not (= ((_ extract 7 7) {res}) ((_ extract 6 6) {res})))"),
            );
            flags.cf = bool_ite(smt, &nz, &SymBool::Sym(cf_n), &old_fl.cf);
            flags.of = bool_ite(smt, &nz, &SymBool::Sym(of_n), &old_fl.of);
        }
        4 => {
            // SHL r/m8, cl (real 8086: full 8-bit count 0..=255)
            smt.define_bv(&res, 8, &format!("(bvshl {vs} {cl})"));
            smt.define_bool(
                &cf_n,
                &format!(
                    "(and (bvule {cl} #x08) (= ((_ extract 7 7) (bvshl {vs} (bvsub {cl} #x01))) #b1))"
                ),
            );
            smt.define_bool(
                &of_n,
                &format!("(xor (= ((_ extract 7 7) {res}) #b1) {cf_n})"),
            );
            let mut upd = old_fl.clone();
            set_szp_8(smt, &mut upd, &Bv8::Sym(res.clone()));
            flags.cf = bool_ite(smt, &nz, &SymBool::Sym(cf_n), &old_fl.cf);
            flags.of = bool_ite(smt, &nz, &SymBool::Sym(of_n), &old_fl.of);
            flags.zf = bool_ite(smt, &nz, &upd.zf, &old_fl.zf);
            flags.sf = bool_ite(smt, &nz, &upd.sf, &old_fl.sf);
            flags.pf = bool_ite(smt, &nz, &upd.pf, &old_fl.pf);
        }
        5 => {
            // SHR r/m8, cl
            smt.define_bv(&res, 8, &format!("(bvlshr {vs} {cl})"));
            smt.define_bool(
                &cf_n,
                &format!(
                    "(and (bvule {cl} #x08) (= ((_ extract 0 0) (bvlshr {vs} (bvsub {cl} #x01))) #b1))"
                ),
            );
            smt.define_bool(&of_n, &format!("(= ((_ extract 7 7) {vs}) #b1)"));
            let mut upd = old_fl.clone();
            set_szp_8(smt, &mut upd, &Bv8::Sym(res.clone()));
            flags.cf = bool_ite(smt, &nz, &SymBool::Sym(cf_n), &old_fl.cf);
            flags.of = bool_ite(smt, &nz, &SymBool::Sym(of_n), &old_fl.of);
            flags.zf = bool_ite(smt, &nz, &upd.zf, &old_fl.zf);
            flags.sf = bool_ite(smt, &nz, &upd.sf, &old_fl.sf);
            flags.pf = bool_ite(smt, &nz, &upd.pf, &old_fl.pf);
        }
        7 => {
            // SAR r/m8, cl
            smt.define_bv(&res, 8, &format!("(bvashr {vs} {cl})"));
            smt.define_bool(
                &cf_n,
                &format!("(= ((_ extract 0 0) (bvashr {vs} (bvsub {cl} #x01))) #b1)"),
            );
            let mut upd = old_fl.clone();
            set_szp_8(smt, &mut upd, &Bv8::Sym(res.clone()));
            flags.cf = bool_ite(smt, &nz, &SymBool::Sym(cf_n), &old_fl.cf);
            flags.of = bool_ite(smt, &nz, &SymBool::Const(false), &old_fl.of);
            flags.zf = bool_ite(smt, &nz, &upd.zf, &old_fl.zf);
            flags.sf = bool_ite(smt, &nz, &upd.sf, &old_fl.sf);
            flags.pf = bool_ite(smt, &nz, &upd.pf, &old_fl.pf);
        }
        _ => {
            return Err(format!(
                "symbolic CL unsupported for 8-bit shift kind /{kind}"
            ));
        }
    }
    Ok(Bv8::Sym(res))
}

/// Exact symbolic 16-bit shift/rotate by `CL` (`0xD3`) over all `2^8` shift counts `0..=255`.
fn shift16_by_sym_cl(
    smt: &mut SmtBuilder,
    flags: &mut Flags16,
    kind: u8,
    v: &Bv16,
    cl: &str,
) -> Result<Bv16, String> {
    let vs = v.smt();
    let old_fl = flags.clone();
    let cl16 = smt.fresh("cl16");
    smt.define_bv(&cl16, 16, &format!("((_ zero_extend 8) {cl})"));
    let nz_n = smt.fresh("cl16_nz");
    smt.define_bool(&nz_n, &format!("(not (= {cl} #x00))"));
    let nz = SymBool::Sym(nz_n);
    let res = smt.fresh("sh16cl");
    let cf_n = smt.fresh("cf16cl");
    let of_n = smt.fresh("of16cl");

    match kind {
        0 => {
            smt.define_bv(
                &res,
                16,
                &format!(
                    "(let ((amt (bvand {cl16} #x000f))) (bvor (bvshl {vs} amt) (bvlshr {vs} (bvand (bvsub #x0010 amt) #x000f))))"
                ),
            );
            smt.define_bool(&cf_n, &format!("(= ((_ extract 0 0) {res}) #b1)"));
            smt.define_bool(
                &of_n,
                &format!("(not (= ((_ extract 15 15) {res}) ((_ extract 0 0) {res})))"),
            );
            flags.cf = bool_ite(smt, &nz, &SymBool::Sym(cf_n), &old_fl.cf);
            flags.of = bool_ite(smt, &nz, &SymBool::Sym(of_n), &old_fl.of);
        }
        1 => {
            smt.define_bv(
                &res,
                16,
                &format!(
                    "(let ((amt (bvand {cl16} #x000f))) (bvor (bvlshr {vs} amt) (bvshl {vs} (bvand (bvsub #x0010 amt) #x000f))))"
                ),
            );
            smt.define_bool(&cf_n, &format!("(= ((_ extract 15 15) {res}) #b1)"));
            smt.define_bool(
                &of_n,
                &format!("(not (= ((_ extract 15 15) {res}) ((_ extract 14 14) {res})))"),
            );
            flags.cf = bool_ite(smt, &nz, &SymBool::Sym(cf_n), &old_fl.cf);
            flags.of = bool_ite(smt, &nz, &SymBool::Sym(of_n), &old_fl.of);
        }
        4 => {
            smt.define_bv(&res, 16, &format!("(bvshl {vs} {cl16})"));
            smt.define_bool(
                &cf_n,
                &format!(
                    "(and (bvule {cl16} #x0010) (= ((_ extract 15 15) (bvshl {vs} (bvsub {cl16} #x0001))) #b1))"
                ),
            );
            smt.define_bool(
                &of_n,
                &format!("(xor (= ((_ extract 15 15) {res}) #b1) {cf_n})"),
            );
            let mut upd = old_fl.clone();
            set_szp_16(smt, &mut upd, &Bv16::Sym(res.clone()));
            flags.cf = bool_ite(smt, &nz, &SymBool::Sym(cf_n), &old_fl.cf);
            flags.of = bool_ite(smt, &nz, &SymBool::Sym(of_n), &old_fl.of);
            flags.zf = bool_ite(smt, &nz, &upd.zf, &old_fl.zf);
            flags.sf = bool_ite(smt, &nz, &upd.sf, &old_fl.sf);
            flags.pf = bool_ite(smt, &nz, &upd.pf, &old_fl.pf);
        }
        5 => {
            smt.define_bv(&res, 16, &format!("(bvlshr {vs} {cl16})"));
            smt.define_bool(
                &cf_n,
                &format!(
                    "(and (bvule {cl16} #x0010) (= ((_ extract 0 0) (bvlshr {vs} (bvsub {cl16} #x0001))) #b1))"
                ),
            );
            smt.define_bool(&of_n, &format!("(= ((_ extract 15 15) {vs}) #b1)"));
            let mut upd = old_fl.clone();
            set_szp_16(smt, &mut upd, &Bv16::Sym(res.clone()));
            flags.cf = bool_ite(smt, &nz, &SymBool::Sym(cf_n), &old_fl.cf);
            flags.of = bool_ite(smt, &nz, &SymBool::Sym(of_n), &old_fl.of);
            flags.zf = bool_ite(smt, &nz, &upd.zf, &old_fl.zf);
            flags.sf = bool_ite(smt, &nz, &upd.sf, &old_fl.sf);
            flags.pf = bool_ite(smt, &nz, &upd.pf, &old_fl.pf);
        }
        7 => {
            smt.define_bv(&res, 16, &format!("(bvashr {vs} {cl16})"));
            smt.define_bool(
                &cf_n,
                &format!("(= ((_ extract 0 0) (bvashr {vs} (bvsub {cl16} #x0001))) #b1)"),
            );
            let mut upd = old_fl.clone();
            set_szp_16(smt, &mut upd, &Bv16::Sym(res.clone()));
            flags.cf = bool_ite(smt, &nz, &SymBool::Sym(cf_n), &old_fl.cf);
            flags.of = bool_ite(smt, &nz, &SymBool::Const(false), &old_fl.of);
            flags.zf = bool_ite(smt, &nz, &upd.zf, &old_fl.zf);
            flags.sf = bool_ite(smt, &nz, &upd.sf, &old_fl.sf);
            flags.pf = bool_ite(smt, &nz, &upd.pf, &old_fl.pf);
        }
        _ => {
            return Err(format!(
                "symbolic CL unsupported for 16-bit shift kind /{kind}"
            ));
        }
    }
    Ok(Bv16::Sym(res))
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
        let new_sp = bv16_add_const(smt, &self.regs[REG_SP], 0xFFFE);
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

    pub fn read_r32(&self, smt: &mut SmtBuilder, r: usize) -> String {
        match (&self.regs_hi[r], &self.regs[r]) {
            (Bv16::Const(hi), Bv16::Const(lo)) => {
                format!("#x{:08x}", ((*hi as u32) << 16) | (*lo as u32))
            }
            (hi, lo) => {
                let n = smt.fresh("r32");
                smt.define_bv(&n, 32, &format!("(concat {} {})", hi.smt(), lo.smt()));
                n
            }
        }
    }

    pub fn write_r32(&mut self, smt: &mut SmtBuilder, r: usize, expr32: &str) {
        if expr32.len() == 10
            && expr32.starts_with("#x")
            && let Ok(v) = u32::from_str_radix(&expr32[2..], 16)
        {
            self.regs[r] = Bv16::Const(v as u16);
            self.regs_hi[r] = Bv16::Const((v >> 16) as u16);
            return;
        }
        let sym32 = if expr32.starts_with('(') {
            let n = smt.fresh("v32");
            smt.define_bv(&n, 32, expr32);
            n
        } else {
            expr32.to_string()
        };
        let lo = smt.fresh("rlo");
        let hi = smt.fresh("rhi");
        smt.define_bv(&lo, 16, &format!("((_ extract 15 0) {sym32})"));
        smt.define_bv(&hi, 16, &format!("((_ extract 31 16) {sym32})"));
        self.regs[r] = Bv16::Sym(lo);
        self.regs_hi[r] = Bv16::Sym(hi);
    }

    pub fn push32(&mut self, smt: &mut SmtBuilder, val32: &str) {
        let new_sp = bv16_add_const(smt, &self.regs[REG_SP], 0xFFFC);
        self.regs[REG_SP] = new_sp.clone();
        let ss = self.segs[SEG_SS].clone();
        let sym = if val32.starts_with('(') {
            let n = smt.fresh("p32");
            smt.define_bv(&n, 32, val32);
            n
        } else {
            val32.to_string()
        };
        self.mem.write_u32(smt, &ss, &new_sp, &sym);
    }

    pub fn pop32(&mut self, smt: &mut SmtBuilder) -> String {
        let sp = self.regs[REG_SP].clone();
        let ss = self.segs[SEG_SS].clone();
        let val = self.mem.read_u32(smt, &ss, &sp);
        self.regs[REG_SP] = bv16_add_const(smt, &sp, 4);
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

/// Merge two mutually-exclusive states reaching the same `(call_stack, pc)` into one ITE state.
pub fn merge_states(smt: &mut SmtBuilder, mut a: CpuState, mut b: CpuState) -> CpuState {
    let pick_a = a.path_cond.clone();
    let new_pc_cond = bool_or(smt, &a.path_cond, &b.path_cond);

    let regs = std::array::from_fn(|i| bv16_ite(smt, &pick_a, &a.regs[i], &b.regs[i]));
    let regs_hi = std::array::from_fn(|i| bv16_ite(smt, &pick_a, &a.regs_hi[i], &b.regs_hi[i]));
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

    let saw_symbolic_addr = a.mem.saw_symbolic_addr || b.mem.saw_symbolic_addr;
    let probe_symbolic_only = a.mem.probe_symbolic_only || b.mem.probe_symbolic_only;
    let init_base = a.mem.init_base.clone();
    let mut init_known = a.mem.init_known.clone();
    for (&k, v) in &b.mem.init_known {
        init_known.entry(k).or_insert_with(|| v.clone());
    }

    let mem = if a.mem.base == b.mem.base {
        let mut keys = BTreeSet::new();
        keys.extend(a.mem.overlay.keys().copied());
        keys.extend(b.mem.overlay.keys().copied());
        let mut overlay = BTreeMap::new();
        let bits = a.mem.addr_bits();
        let can_use_init = a.mem.model == MemModel::Flat16Bv || a.mem.base == init_base;
        for k in keys {
            let mut missing_val = |smt: &mut SmtBuilder, base: &str| -> Bv8 {
                if can_use_init && let Some(v) = init_known.get(&k) {
                    return v.clone();
                }
                if a.mem.model == MemModel::Flat16Bv {
                    let sym = format!("{init_base}_u{k:04x}");
                    smt.ensure_bv_declared(&sym, 8);
                    let v = Bv8::Sym(sym);
                    init_known.insert(k, v.clone());
                    v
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
            init_base,
            base: a.mem.base,
            overlay,
            init_known,
            saw_symbolic_addr,
            probe_symbolic_only,
        }
    } else if a.mem.model == MemModel::Flat16Bv && probe_symbolic_only {
        SymMem {
            model: a.mem.model,
            init_base,
            base: a.mem.base,
            overlay: BTreeMap::new(),
            init_known,
            saw_symbolic_addr: true,
            probe_symbolic_only,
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
            init_base,
            base: fresh,
            overlay: BTreeMap::new(),
            init_known,
            saw_symbolic_addr,
            probe_symbolic_only,
        }
    };

    let cwd_pair = if a.cwd_pair == b.cwd_pair {
        a.cwd_pair
    } else {
        None
    };
    let cdq_pair = if a.cdq_pair == b.cdq_pair {
        a.cdq_pair
    } else {
        None
    };

    let x87_stack = if a.x87.stack == b.x87.stack {
        a.x87.stack
    } else if a.x87.stack.len() == b.x87.stack.len() {
        let mut merged_st = Vec::with_capacity(a.x87.stack.len());
        for (sa, sb) in a.x87.stack.into_iter().zip(b.x87.stack) {
            match (sa, sb) {
                (X87Slot::F32(xa), X87Slot::F32(xb)) => {
                    let n = smt.fresh("x87s32");
                    smt.define_bv(&n, 32, &format!("(ite {} {xa} {xb})", pick_a.smt()));
                    merged_st.push(X87Slot::F32(n));
                }
                (X87Slot::F64(xa), X87Slot::F64(xb)) => {
                    let n = smt.fresh("x87s64");
                    smt.define_bv(&n, 64, &format!("(ite {} {xa} {xb})", pick_a.smt()));
                    merged_st.push(X87Slot::F64(n));
                }
                _ => {}
            }
        }
        merged_st
    } else {
        Vec::new()
    };
    let x87 = X87State {
        cw: bv16_ite(smt, &pick_a, &a.x87.cw, &b.x87.cw),
        sw: bv16_ite(smt, &pick_a, &a.x87.sw, &b.x87.sw),
        stack: x87_stack,
    };

    CpuState {
        regs,
        segs,
        flags,
        mem,
        path_cond: new_pc_cond,
        regs_hi,
        cwd_pair,
        cdq_pair,
        x87,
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

fn read_u32_code(code: &[u8], pc: &mut usize) -> Result<u32, String> {
    let b0 = read_u8_code(code, pc)?;
    let b1 = read_u8_code(code, pc)?;
    let b2 = read_u8_code(code, pc)?;
    let b3 = read_u8_code(code, pc)?;
    Ok(u32::from_le_bytes([b0, b1, b2, b3]))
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
        if seg == SEG_CS {
            return Err(
                "Flat16 symbolic execution encountered CS segment override; use MemModel::Segmented32"
                    .to_string(),
            );
        }
        if seg == SEG_ES && state.segs[SEG_ES] != state.segs[SEG_DS] {
            return Err("Flat16 ES access requires ES == DS".into());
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

fn read_rm32(
    smt: &mut SmtBuilder,
    cfg: &ExecConfig<'_>,
    state: &mut CpuState,
    loc: &RmLoc,
) -> Result<String, String> {
    match loc {
        RmLoc::Reg(r) => Ok(state.read_r32(smt, *r as usize)),
        RmLoc::Mem { seg, off } => {
            check_seg_access(cfg, state, *seg)?;
            let s = state.segs[*seg].clone();
            Ok(state.mem.read_u32(smt, &s, off))
        }
    }
}

fn write_rm32(
    smt: &mut SmtBuilder,
    cfg: &ExecConfig<'_>,
    state: &mut CpuState,
    loc: &RmLoc,
    val32: &str,
) -> Result<(), String> {
    match loc {
        RmLoc::Reg(r) => {
            state.write_r32(smt, *r as usize, val32);
            Ok(())
        }
        RmLoc::Mem { seg, off } => {
            check_seg_access(cfg, state, *seg)?;
            let s = state.segs[*seg].clone();
            let sym = if val32.starts_with('(') {
                let n = smt.fresh("m32");
                smt.define_bv(&n, 32, val32);
                n
            } else {
                val32.to_string()
            };
            state.mem.write_u32(smt, &s, off, &sym);
            Ok(())
        }
    }
}

fn set_szp_32(smt: &mut SmtBuilder, flags: &mut Flags16, val32: &str) {
    let zf = smt.fresh("zf32");
    let sf = smt.fresh("sf32");
    let lo8 = smt.fresh("p8");
    smt.define_bool(&zf, &format!("(= {val32} #x00000000)"));
    smt.define_bool(&sf, &format!("(= ((_ extract 31 31) {val32}) #b1)"));
    smt.define_bv(&lo8, 8, &format!("((_ extract 7 0) {val32})"));
    let mut tmp = flags.clone();
    set_szp_8(smt, &mut tmp, &Bv8::Sym(lo8));
    flags.zf = SymBool::Sym(zf);
    flags.sf = SymBool::Sym(sf);
    flags.pf = tmp.pf;
}

fn alu32_add_adc(
    smt: &mut SmtBuilder,
    flags: &mut Flags16,
    a: &str,
    b: &str,
    cin: &SymBool,
    update_cf: bool,
) -> String {
    let sum33 = smt.fresh("add33");
    let cin33 = match cin {
        SymBool::Const(false) => "(_ bv0 33)".to_string(),
        SymBool::Const(true) => "(_ bv1 33)".to_string(),
        SymBool::Sym(c) => format!("(ite {c} (_ bv1 33) (_ bv0 33))"),
    };
    smt.define_bv(
        &sum33,
        33,
        &format!("(bvadd (bvadd ((_ zero_extend 1) {a}) ((_ zero_extend 1) {b})) {cin33})"),
    );
    let res = smt.fresh("add32");
    smt.define_bv(&res, 32, &format!("((_ extract 31 0) {sum33})"));
    if update_cf {
        let cf = smt.fresh("cf32");
        smt.define_bool(&cf, &format!("(= ((_ extract 32 32) {sum33}) #b1)"));
        flags.cf = SymBool::Sym(cf);
    }
    let of = smt.fresh("of32");
    smt.define_bool(
        &of,
        &format!(
            "(and (= ((_ extract 31 31) {a}) ((_ extract 31 31) {b}))
                  (not (= ((_ extract 31 31) {res}) ((_ extract 31 31) {a}))))"
        ),
    );
    flags.of = SymBool::Sym(of);
    set_szp_32(smt, flags, &res);
    res
}

fn alu32_sub_sbb(
    smt: &mut SmtBuilder,
    flags: &mut Flags16,
    a: &str,
    b: &str,
    bin: &SymBool,
    update_cf: bool,
) -> String {
    if a == b && matches!(bin, SymBool::Const(false)) {
        if update_cf {
            flags.cf = SymBool::Const(false);
        }
        flags.of = SymBool::Const(false);
        set_szp_32(smt, flags, "#x00000000");
        return "#x00000000".to_string();
    }
    let bin33 = match bin {
        SymBool::Const(false) => "(_ bv0 33)".to_string(),
        SymBool::Const(true) => "(_ bv1 33)".to_string(),
        SymBool::Sym(c) => format!("(ite {c} (_ bv1 33) (_ bv0 33))"),
    };
    let diff33 = smt.fresh("sub33");
    smt.define_bv(
        &diff33,
        33,
        &format!("(bvsub (bvsub ((_ zero_extend 1) {a}) ((_ zero_extend 1) {b})) {bin33})"),
    );
    let res = smt.fresh("sub32");
    smt.define_bv(&res, 32, &format!("((_ extract 31 0) {diff33})"));
    if update_cf {
        let cf = smt.fresh("cf32");
        smt.define_bool(&cf, &format!("(= ((_ extract 32 32) {diff33}) #b1)"));
        flags.cf = SymBool::Sym(cf);
    }
    let of = smt.fresh("of32");
    smt.define_bool(
        &of,
        &format!(
            "(and (not (= ((_ extract 31 31) {a}) ((_ extract 31 31) {b})))
                  (not (= ((_ extract 31 31) {res}) ((_ extract 31 31) {a}))))"
        ),
    );
    flags.of = SymBool::Sym(of);
    set_szp_32(smt, flags, &res);
    res
}

fn alu32_logic(smt: &mut SmtBuilder, flags: &mut Flags16, op: &str, a: &str, b: &str) -> String {
    if op == "bvxor" && a == b {
        flags.cf = SymBool::Const(false);
        flags.of = SymBool::Const(false);
        set_szp_32(smt, flags, "#x00000000");
        return "#x00000000".to_string();
    }
    let res = smt.fresh("log32");
    smt.define_bv(&res, 32, &format!("({op} {a} {b})"));
    flags.cf = SymBool::Const(false);
    flags.of = SymBool::Const(false);
    set_szp_32(smt, flags, &res);
    res
}

fn alu32_op(
    smt: &mut SmtBuilder,
    flags: &mut Flags16,
    kind: u8,
    a: &str,
    b: &str,
) -> Option<String> {
    match kind {
        0 => Some(alu32_add_adc(
            smt,
            flags,
            a,
            b,
            &SymBool::Const(false),
            true,
        )),
        1 => Some(alu32_logic(smt, flags, "bvor", a, b)),
        2 => {
            let c = flags.cf.clone();
            Some(alu32_add_adc(smt, flags, a, b, &c, true))
        }
        3 => {
            let c = flags.cf.clone();
            Some(alu32_sub_sbb(smt, flags, a, b, &c, true))
        }
        4 => Some(alu32_logic(smt, flags, "bvand", a, b)),
        5 => Some(alu32_sub_sbb(
            smt,
            flags,
            a,
            b,
            &SymBool::Const(false),
            true,
        )),
        6 => Some(alu32_logic(smt, flags, "bvxor", a, b)),
        7 => {
            let _ = alu32_sub_sbb(smt, flags, a, b, &SymBool::Const(false), true);
            None
        }
        _ => unreachable!(),
    }
}

fn shift32_op(
    smt: &mut SmtBuilder,
    flags: &mut Flags16,
    kind: u8,
    val32: &str,
    imm_cnt: Option<u8>,
    cl8: &Bv8,
) -> Result<String, String> {
    let cnt32 = match imm_cnt {
        Some(c) => format!("#x{:08x}", (c & 0x1F) as u32),
        None => {
            let n = smt.fresh("shc32");
            smt.define_bv(
                &n,
                32,
                &format!("((_ zero_extend 24) (bvand {} #x1f))", cl8.smt()),
            );
            n
        }
    };
    let nz = smt.fresh("shnz32");
    smt.define_bool(&nz, &format!("(not (= {cnt32} #x00000000))"));
    let nz_b = SymBool::Sym(nz);
    let old_fl = flags.clone();
    let res = smt.fresh("sh32");
    let cf_n = smt.fresh("shcf32");
    let of_n = smt.fresh("shof32");
    match kind {
        0 => {
            smt.define_bv(
                &res,
                32,
                &format!(
                    "(bvor (bvshl {val32} {cnt32}) (bvlshr {val32} (bvand (bvsub #x00000020 {cnt32}) #x0000001f)))"
                ),
            );
            smt.define_bool(&cf_n, &format!("(= ((_ extract 0 0) {res}) #b1)"));
            smt.define_bool(
                &of_n,
                &format!("(not (= ((_ extract 31 31) {res}) ((_ extract 0 0) {res})))"),
            );
            flags.cf = bool_ite(smt, &nz_b, &SymBool::Sym(cf_n), &old_fl.cf);
            flags.of = bool_ite(smt, &nz_b, &SymBool::Sym(of_n), &old_fl.of);
        }
        1 => {
            smt.define_bv(
                &res,
                32,
                &format!(
                    "(bvor (bvlshr {val32} {cnt32}) (bvshl {val32} (bvand (bvsub #x00000020 {cnt32}) #x0000001f)))"
                ),
            );
            smt.define_bool(&cf_n, &format!("(= ((_ extract 31 31) {res}) #b1)"));
            smt.define_bool(
                &of_n,
                &format!("(not (= ((_ extract 31 31) {res}) ((_ extract 30 30) {res})))"),
            );
            flags.cf = bool_ite(smt, &nz_b, &SymBool::Sym(cf_n), &old_fl.cf);
            flags.of = bool_ite(smt, &nz_b, &SymBool::Sym(of_n), &old_fl.of);
        }
        4 | 6 => {
            smt.define_bv(&res, 32, &format!("(bvshl {val32} {cnt32})"));
            smt.define_bool(
                &cf_n,
                &format!("(= ((_ extract 31 31) (bvshl {val32} (bvsub {cnt32} #x00000001))) #b1)"),
            );
            smt.define_bool(
                &of_n,
                &format!("(xor (= ((_ extract 31 31) {res}) #b1) {cf_n})"),
            );
            let mut upd = old_fl.clone();
            set_szp_32(smt, &mut upd, &res);
            flags.cf = bool_ite(smt, &nz_b, &SymBool::Sym(cf_n), &old_fl.cf);
            flags.of = bool_ite(smt, &nz_b, &SymBool::Sym(of_n), &old_fl.of);
            flags.zf = bool_ite(smt, &nz_b, &upd.zf, &old_fl.zf);
            flags.sf = bool_ite(smt, &nz_b, &upd.sf, &old_fl.sf);
            flags.pf = bool_ite(smt, &nz_b, &upd.pf, &old_fl.pf);
        }
        5 => {
            smt.define_bv(&res, 32, &format!("(bvlshr {val32} {cnt32})"));
            smt.define_bool(
                &cf_n,
                &format!("(= ((_ extract 0 0) (bvlshr {val32} (bvsub {cnt32} #x00000001))) #b1)"),
            );
            smt.define_bool(&of_n, &format!("(= ((_ extract 31 31) {val32}) #b1)"));
            let mut upd = old_fl.clone();
            set_szp_32(smt, &mut upd, &res);
            flags.cf = bool_ite(smt, &nz_b, &SymBool::Sym(cf_n), &old_fl.cf);
            flags.of = bool_ite(smt, &nz_b, &SymBool::Sym(of_n), &old_fl.of);
            flags.zf = bool_ite(smt, &nz_b, &upd.zf, &old_fl.zf);
            flags.sf = bool_ite(smt, &nz_b, &upd.sf, &old_fl.sf);
            flags.pf = bool_ite(smt, &nz_b, &upd.pf, &old_fl.pf);
        }
        7 => {
            smt.define_bv(&res, 32, &format!("(bvashr {val32} {cnt32})"));
            smt.define_bool(
                &cf_n,
                &format!("(= ((_ extract 0 0) (bvashr {val32} (bvsub {cnt32} #x00000001))) #b1)"),
            );
            let mut upd = old_fl.clone();
            set_szp_32(smt, &mut upd, &res);
            flags.cf = bool_ite(smt, &nz_b, &SymBool::Sym(cf_n), &old_fl.cf);
            flags.of = bool_ite(smt, &nz_b, &SymBool::Const(false), &old_fl.of);
            flags.zf = bool_ite(smt, &nz_b, &upd.zf, &old_fl.zf);
            flags.sf = bool_ite(smt, &nz_b, &upd.sf, &old_fl.sf);
            flags.pf = bool_ite(smt, &nz_b, &upd.pf, &old_fl.pf);
        }
        _ => return Err(format!("unsupported 32-bit shift /{kind}")),
    }
    Ok(res)
}

#[allow(clippy::too_many_arguments)]
fn step_one_386_o32(
    smt: &mut SmtBuilder,
    cfg: &ExecConfig<'_>,
    mut state: CpuState,
    call_stack: Vec<usize>,
    start_pc: usize,
    mut pc: usize,
    op: u8,
    seg_override: Option<usize>,
    trace: &mut StepTrace,
) -> Result<StepOutcome, String> {
    let code = cfg.code;
    match op {
        0x01 | 0x03 | 0x09 | 0x0B | 0x11 | 0x13 | 0x19 | 0x1B | 0x21 | 0x23 | 0x29 | 0x2B
        | 0x31 | 0x33 | 0x39 | 0x3B => {
            let kind = (op >> 3) & 7;
            let reg_is_dst = (op & 2) != 0;
            let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let rv = state.read_r32(smt, reg as usize);
            let rmv = if matches!(loc, RmLoc::Reg(rm) if rm == reg) {
                rv.clone()
            } else {
                read_rm32(smt, cfg, &mut state, &loc)?
            };
            if reg_is_dst {
                if let Some(res) = alu32_op(smt, &mut state.flags, kind, &rv, &rmv) {
                    state.write_r32(smt, reg as usize, &res);
                }
            } else if let Some(res) = alu32_op(smt, &mut state.flags, kind, &rmv, &rv) {
                write_rm32(smt, cfg, &mut state, &loc, &res)?;
            }
        }
        0x05 | 0x0D | 0x15 | 0x1D | 0x25 | 0x2D | 0x35 | 0x3D => {
            let kind = (op >> 3) & 7;
            let imm = format!("#x{:08x}", read_u32_code(code, &mut pc)?);
            let eax = state.read_r32(smt, REG_AX);
            if let Some(res) = alu32_op(smt, &mut state.flags, kind, &eax, &imm) {
                state.write_r32(smt, REG_AX, &res);
            }
        }
        0x0F => {
            let sub_op = read_u8_code(code, &mut pc)?;
            match sub_op {
                0x90..=0x9F => {
                    let (_, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
                    let cond = state.eval_cc(smt, sub_op - 0x90);
                    let v = bv8_ite(smt, &cond, &Bv8::Const(1), &Bv8::Const(0));
                    write_rm8(smt, cfg, &mut state, &loc, v)?;
                }
                0xA4 | 0xA5 | 0xAC | 0xAD => {
                    let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
                    let dst = read_rm32(smt, cfg, &mut state, &loc)?;
                    let src = state.read_r32(smt, reg as usize);
                    let cnt64 = if sub_op == 0xA4 || sub_op == 0xAC {
                        let imm = (read_u8_code(code, &mut pc)? & 0x1F) as u64;
                        format!("#x{imm:016x}")
                    } else {
                        let cl = state.read_r8(smt, 1).smt();
                        let n = smt.fresh("shdc64");
                        smt.define_bv(&n, 64, &format!("((_ zero_extend 56) (bvand {cl} #x1f))"));
                        n
                    };
                    let res = smt.fresh("shd32");
                    if sub_op == 0xA4 || sub_op == 0xA5 {
                        smt.define_bv(
                            &res,
                            32,
                            &format!("((_ extract 63 32) (bvshl (concat {dst} {src}) {cnt64}))"),
                        );
                    } else {
                        smt.define_bv(
                            &res,
                            32,
                            &format!("((_ extract 31 0) (bvlshr (concat {src} {dst}) {cnt64}))"),
                        );
                    }
                    set_szp_32(smt, &mut state.flags, &res);
                    write_rm32(smt, cfg, &mut state, &loc, &res)?;
                }
                0xAF => {
                    let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
                    let a = state.read_r32(smt, reg as usize);
                    let b = read_rm32(smt, cfg, &mut state, &loc)?;
                    let prod = smt.fresh("imul64");
                    smt.define_bv(
                        &prod,
                        64,
                        &format!("(bvmul ((_ sign_extend 32) {a}) ((_ sign_extend 32) {b}))"),
                    );
                    let lo = smt.fresh("imlo32");
                    smt.define_bv(&lo, 32, &format!("((_ extract 31 0) {prod})"));
                    let ov = smt.fresh("imov32");
                    smt.define_bool(&ov, &format!("(not (= {prod} ((_ sign_extend 32) {lo})))"));
                    state.write_r32(smt, reg as usize, &lo);
                    state.flags.cf = SymBool::Sym(ov.clone());
                    state.flags.of = SymBool::Sym(ov);
                }
                0xB6 | 0xBE => {
                    let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
                    let v8 = read_rm8(smt, cfg, &mut state, &loc)?.smt();
                    let ext = if sub_op == 0xB6 {
                        format!("((_ zero_extend 24) {v8})")
                    } else {
                        format!("((_ sign_extend 24) {v8})")
                    };
                    state.write_r32(smt, reg as usize, &ext);
                }
                0xB7 | 0xBF => {
                    let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
                    let v16 = read_rm16(smt, cfg, &mut state, &loc)?.smt();
                    let ext = if sub_op == 0xB7 {
                        format!("((_ zero_extend 16) {v16})")
                    } else {
                        format!("((_ sign_extend 16) {v16})")
                    };
                    state.write_r32(smt, reg as usize, &ext);
                }
                _ => {
                    return Err(format!(
                        "unimplemented 386 0x66 0x0F 0x{sub_op:02x} at 0x{start_pc:04x}"
                    ));
                }
            }
        }
        0x40..=0x47 => {
            let r = (op - 0x40) as usize;
            let v = state.read_r32(smt, r);
            let res = alu32_add_adc(
                smt,
                &mut state.flags,
                &v,
                "#x00000001",
                &SymBool::Const(false),
                false,
            );
            state.write_r32(smt, r, &res);
        }
        0x48..=0x4F => {
            let r = (op - 0x48) as usize;
            let v = state.read_r32(smt, r);
            let res = alu32_sub_sbb(
                smt,
                &mut state.flags,
                &v,
                "#x00000001",
                &SymBool::Const(false),
                false,
            );
            state.write_r32(smt, r, &res);
        }
        0x50..=0x57 => {
            let v = state.read_r32(smt, (op - 0x50) as usize);
            state.push32(smt, &v);
        }
        0x58..=0x5F => {
            let v = state.pop32(smt);
            state.write_r32(smt, (op - 0x58) as usize, &v);
        }
        0x68 => {
            let imm = format!("#x{:08x}", read_u32_code(code, &mut pc)?);
            state.push32(smt, &imm);
        }
        0x6A => {
            let imm = (read_u8_code(code, &mut pc)? as i8) as i32 as u32;
            state.push32(smt, &format!("#x{imm:08x}"));
        }
        0x69 | 0x6B => {
            let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let src = read_rm32(smt, cfg, &mut state, &loc)?;
            let imm32 = if op == 0x69 {
                read_u32_code(code, &mut pc)?
            } else {
                (read_u8_code(code, &mut pc)? as i8) as i32 as u32
            };
            let prod = smt.fresh("imul64");
            smt.define_bv(
                &prod,
                64,
                &format!("(bvmul ((_ sign_extend 32) {src}) ((_ sign_extend 32) #x{imm32:08x}))"),
            );
            let lo = smt.fresh("imlo32");
            smt.define_bv(&lo, 32, &format!("((_ extract 31 0) {prod})"));
            let ov = smt.fresh("imov32");
            smt.define_bool(&ov, &format!("(not (= {prod} ((_ sign_extend 32) {lo})))"));
            state.write_r32(smt, reg as usize, &lo);
            state.flags.cf = SymBool::Sym(ov.clone());
            state.flags.of = SymBool::Sym(ov);
        }
        0x81 | 0x83 => {
            let (kind, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let imm32 = if op == 0x81 {
                read_u32_code(code, &mut pc)?
            } else {
                (read_u8_code(code, &mut pc)? as i8) as i32 as u32
            };
            let rmv = read_rm32(smt, cfg, &mut state, &loc)?;
            if let Some(res) =
                alu32_op(smt, &mut state.flags, kind, &rmv, &format!("#x{imm32:08x}"))
            {
                write_rm32(smt, cfg, &mut state, &loc, &res)?;
            }
        }
        0x85 => {
            let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let rmv = read_rm32(smt, cfg, &mut state, &loc)?;
            let rv = state.read_r32(smt, reg as usize);
            let _ = alu32_logic(smt, &mut state.flags, "bvand", &rmv, &rv);
        }
        0x87 => {
            let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let rmv = read_rm32(smt, cfg, &mut state, &loc)?;
            let rv = state.read_r32(smt, reg as usize);
            state.write_r32(smt, reg as usize, &rmv);
            write_rm32(smt, cfg, &mut state, &loc, &rv)?;
        }
        0x89 => {
            let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let v = state.read_r32(smt, reg as usize);
            write_rm32(smt, cfg, &mut state, &loc, &v)?;
        }
        0x8B => {
            let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let v = read_rm32(smt, cfg, &mut state, &loc)?;
            state.write_r32(smt, reg as usize, &v);
        }
        0x8D => {
            let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            match loc {
                RmLoc::Mem { off, .. } => {
                    let s = off.smt();
                    state.write_r32(smt, reg as usize, &format!("((_ zero_extend 16) {s})"));
                }
                RmLoc::Reg(_) => {
                    return Err(format!(
                        "invalid 32-bit LEA reg operand at 0x{start_pc:04x}"
                    ));
                }
            }
        }
        0x90 => {}
        0x91..=0x97 => {
            let r = (op - 0x90) as usize;
            state.regs.swap(REG_AX, r);
            state.regs_hi.swap(REG_AX, r);
        }
        0x98 => {
            let ax = state.regs[REG_AX].smt();
            state.write_r32(smt, REG_AX, &format!("((_ sign_extend 16) {ax})"));
        }
        0x99 => {
            let eax = state.read_r32(smt, REG_AX);
            let edx = smt.fresh("cdq32");
            smt.define_bv(
                &edx,
                32,
                &format!("(ite (= ((_ extract 31 31) {eax}) #b1) #xffffffff #x00000000)"),
            );
            state.write_r32(smt, REG_DX, &edx);
            state.cdq_pair = Some((
                [state.regs[REG_AX].clone(), state.regs_hi[REG_AX].clone()],
                [state.regs[REG_DX].clone(), state.regs_hi[REG_DX].clone()],
            ));
        }
        0xA1 => {
            let ofs = Bv16::Const(read_u16_code(code, &mut pc)?);
            let seg = seg_override.unwrap_or(SEG_DS);
            check_seg_access(cfg, &state, seg)?;
            let sv = state.segs[seg].clone();
            let v = state.mem.read_u32(smt, &sv, &ofs);
            state.write_r32(smt, REG_AX, &v);
        }
        0xA3 => {
            let ofs = Bv16::Const(read_u16_code(code, &mut pc)?);
            let seg = seg_override.unwrap_or(SEG_DS);
            check_seg_access(cfg, &state, seg)?;
            let sv = state.segs[seg].clone();
            let eax = state.read_r32(smt, REG_AX);
            state.mem.write_u32(smt, &sv, &ofs, &eax);
        }
        0xA9 => {
            let imm = format!("#x{:08x}", read_u32_code(code, &mut pc)?);
            let eax = state.read_r32(smt, REG_AX);
            let _ = alu32_logic(smt, &mut state.flags, "bvand", &eax, &imm);
        }
        0xB8..=0xBF => {
            let r = (op - 0xB8) as usize;
            let imm = read_u32_code(code, &mut pc)?;
            state.regs[r] = Bv16::Const(imm as u16);
            state.regs_hi[r] = Bv16::Const((imm >> 16) as u16);
        }
        0xC1 | 0xD1 | 0xD3 => {
            let (kind, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let cnt = match op {
                0xD1 => Some(1u8),
                0xC1 => Some(read_u8_code(code, &mut pc)?),
                0xD3 => None,
                _ => unreachable!(),
            };
            let rmv = read_rm32(smt, cfg, &mut state, &loc)?;
            let cl = state.read_r8(smt, 1);
            let res = shift32_op(smt, &mut state.flags, kind, &rmv, cnt, &cl)?;
            write_rm32(smt, cfg, &mut state, &loc, &res)?;
        }
        0xC7 => {
            let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            if reg != 0 {
                return Err(format!("invalid 66 C7 /{reg} at 0x{start_pc:04x}"));
            }
            let imm = format!("#x{:08x}", read_u32_code(code, &mut pc)?);
            write_rm32(smt, cfg, &mut state, &loc, &imm)?;
        }
        0xF7 => {
            let (kind, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let v = read_rm32(smt, cfg, &mut state, &loc)?;
            match kind {
                0 | 1 => {
                    let imm = format!("#x{:08x}", read_u32_code(code, &mut pc)?);
                    let _ = alu32_logic(smt, &mut state.flags, "bvand", &v, &imm);
                }
                2 => {
                    write_rm32(smt, cfg, &mut state, &loc, &format!("(bvnot {v})"))?;
                }
                3 => {
                    let res = alu32_sub_sbb(
                        smt,
                        &mut state.flags,
                        "#x00000000",
                        &v,
                        &SymBool::Const(false),
                        true,
                    );
                    write_rm32(smt, cfg, &mut state, &loc, &res)?;
                }
                4 => {
                    let eax = state.read_r32(smt, REG_AX);
                    let prod = smt.fresh("mul64");
                    smt.define_bv(
                        &prod,
                        64,
                        &format!("(bvmul ((_ zero_extend 32) {eax}) ((_ zero_extend 32) {v}))"),
                    );
                    let lo = smt.fresh("mlo32");
                    let hi = smt.fresh("mhi32");
                    smt.define_bv(&lo, 32, &format!("((_ extract 31 0) {prod})"));
                    smt.define_bv(&hi, 32, &format!("((_ extract 63 32) {prod})"));
                    let ov = smt.fresh("mov32");
                    smt.define_bool(&ov, &format!("(not (= {hi} #x00000000))"));
                    state.write_r32(smt, REG_AX, &lo);
                    state.write_r32(smt, REG_DX, &hi);
                    state.flags.cf = SymBool::Sym(ov.clone());
                    state.flags.of = SymBool::Sym(ov);
                }
                5 => {
                    let eax = state.read_r32(smt, REG_AX);
                    let prod = smt.fresh("imul64");
                    smt.define_bv(
                        &prod,
                        64,
                        &format!("(bvmul ((_ sign_extend 32) {eax}) ((_ sign_extend 32) {v}))"),
                    );
                    let lo = smt.fresh("imlo32");
                    let hi = smt.fresh("imhi32");
                    smt.define_bv(&lo, 32, &format!("((_ extract 31 0) {prod})"));
                    smt.define_bv(&hi, 32, &format!("((_ extract 63 32) {prod})"));
                    let ov = smt.fresh("imov32");
                    smt.define_bool(&ov, &format!("(not (= {prod} ((_ sign_extend 32) {lo})))"));
                    state.write_r32(smt, REG_AX, &lo);
                    state.write_r32(smt, REG_DX, &hi);
                    state.flags.cf = SymBool::Sym(ov.clone());
                    state.flags.of = SymBool::Sym(ov);
                }
                6 => {
                    let eax = state.read_r32(smt, REG_AX);
                    let edx_is_zero = state.regs[REG_DX] == Bv16::Const(0)
                        && state.regs_hi[REG_DX] == Bv16::Const(0);
                    if edx_is_zero {
                        let q = smt.fresh("uq32");
                        let r = smt.fresh("ur32");
                        smt.define_bv(&q, 32, &format!("(bvudiv {eax} {v})"));
                        smt.define_bv(&r, 32, &format!("(bvurem {eax} {v})"));
                        let t = smt.fresh("div32trap");
                        smt.define_bool(
                            &t,
                            &format!("(and {} (= {v} #x00000000))", state.path_cond.smt()),
                        );
                        trace.trapped = bool_or(smt, &trace.trapped, &SymBool::Sym(t));
                        state.write_r32(smt, REG_AX, &q);
                        state.write_r32(smt, REG_DX, &r);
                    } else {
                        let edx = state.read_r32(smt, REG_DX);
                        let num = smt.fresh("divn64");
                        let den = smt.fresh("divd64");
                        smt.define_bv(&num, 64, &format!("(concat {edx} {eax})"));
                        smt.define_bv(&den, 64, &format!("((_ zero_extend 32) {v})"));
                        let q64 = smt.fresh("divq64");
                        let r64 = smt.fresh("divr64");
                        smt.define_bv(&q64, 64, &format!("(bvudiv {num} {den})"));
                        smt.define_bv(&r64, 64, &format!("(bvurem {num} {den})"));
                        let t = smt.fresh("div32trap");
                        smt.define_bool(
                            &t,
                            &format!(
                                "(and {} (or (= {v} #x00000000) (bvugt {q64} #x00000000ffffffff)))",
                                state.path_cond.smt()
                            ),
                        );
                        trace.trapped = bool_or(smt, &trace.trapped, &SymBool::Sym(t));
                        state.write_r32(smt, REG_AX, &format!("((_ extract 31 0) {q64})"));
                        state.write_r32(smt, REG_DX, &format!("((_ extract 31 0) {r64})"));
                    }
                }
                7 => {
                    let cur_ax_pair = [state.regs[REG_AX].clone(), state.regs_hi[REG_AX].clone()];
                    let cur_dx_pair = [state.regs[REG_DX].clone(), state.regs_hi[REG_DX].clone()];
                    let is_exact_cdq = state
                        .cdq_pair
                        .as_ref()
                        .is_some_and(|(ca, cd)| ca == &cur_ax_pair && cd == &cur_dx_pair);
                    let eax = state.read_r32(smt, REG_AX);
                    if is_exact_cdq {
                        let q = smt.fresh("iq32");
                        let r = smt.fresh("ir32");
                        smt.define_bv(&q, 32, &format!("(bvsdiv {eax} {v})"));
                        smt.define_bv(&r, 32, &format!("(bvsrem {eax} {v})"));
                        let t = smt.fresh("idiv32trap");
                        smt.define_bool(
                            &t,
                            &format!(
                                "(and {} (or (= {v} #x00000000) (and (= {eax} #x80000000) (= {v} #xffffffff))))",
                                state.path_cond.smt()
                            ),
                        );
                        trace.trapped = bool_or(smt, &trace.trapped, &SymBool::Sym(t));
                        state.write_r32(smt, REG_AX, &q);
                        state.write_r32(smt, REG_DX, &r);
                    } else {
                        let edx = state.read_r32(smt, REG_DX);
                        let num = smt.fresh("idivn64");
                        let den = smt.fresh("idivd64");
                        smt.define_bv(&num, 64, &format!("(concat {edx} {eax})"));
                        smt.define_bv(&den, 64, &format!("((_ sign_extend 32) {v})"));
                        let q64 = smt.fresh("idivq64");
                        let r64 = smt.fresh("idivr64");
                        smt.define_bv(&q64, 64, &format!("(bvsdiv {num} {den})"));
                        smt.define_bv(&r64, 64, &format!("(bvsrem {num} {den})"));
                        let ql = smt.fresh("iq32");
                        smt.define_bv(&ql, 32, &format!("((_ extract 31 0) {q64})"));
                        let t = smt.fresh("idiv32trap");
                        smt.define_bool(
                            &t,
                            &format!(
                                "(and {} (or (= {v} #x00000000) (not (= {q64} ((_ sign_extend 32) {ql})))))",
                                state.path_cond.smt()
                            ),
                        );
                        trace.trapped = bool_or(smt, &trace.trapped, &SymBool::Sym(t));
                        state.write_r32(smt, REG_AX, &ql);
                        state.write_r32(smt, REG_DX, &format!("((_ extract 31 0) {r64})"));
                    }
                }
                _ => unreachable!(),
            }
        }
        0xFF => {
            let (kind, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let v = read_rm32(smt, cfg, &mut state, &loc)?;
            match kind {
                0 => {
                    let res = alu32_add_adc(
                        smt,
                        &mut state.flags,
                        &v,
                        "#x00000001",
                        &SymBool::Const(false),
                        false,
                    );
                    write_rm32(smt, cfg, &mut state, &loc, &res)?;
                }
                1 => {
                    let res = alu32_sub_sbb(
                        smt,
                        &mut state.flags,
                        &v,
                        "#x00000001",
                        &SymBool::Const(false),
                        false,
                    );
                    write_rm32(smt, cfg, &mut state, &loc, &res)?;
                }
                6 => {
                    state.push32(smt, &v);
                }
                _ => return Err(format!("unsupported 66 FF /{kind} at 0x{start_pc:04x}")),
            }
        }
        _ => {
            return Err(format!(
                "unimplemented 386 0x66 opcode 0x{op:02x} at offset 0x{start_pc:04x}"
            ));
        }
    }
    Ok(StepOutcome::Next {
        pc,
        call_stack,
        state,
    })
}

enum StepOutcome {
    Next {
        pc: usize,
        call_stack: Vec<usize>,
        state: CpuState,
    },
    Branches(Vec<(usize, Vec<usize>, CpuState)>),
    Returned {
        state: CpuState,
        popped_addr: Option<(Bv16, Bv16)>,
    },
    Aborted(SymBool),
}

fn dispatch_indirect_jump(
    smt: &mut SmtBuilder,
    cfg: &ExecConfig<'_>,
    state: CpuState,
    call_stack: Vec<usize>,
    target_val: Bv16,
    trapped: &mut SymBool,
    start_pc: usize,
) -> Result<StepOutcome, String> {
    match target_val {
        Bv16::Const(t) => Ok(StepOutcome::Next {
            pc: t as usize,
            call_stack,
            state,
        }),
        Bv16::Sym(sym) => {
            if cfg.known_indirect_targets.is_empty() {
                return Err(format!(
                    "symbolic indirect target '{sym}' at 0x{start_pc:04x} without known_indirect_targets"
                ));
            }
            // Self-certifying target domain pruning: any target pruned by `get_bv16_consts` is
            // STILL verified unreachable by Z3 + CVC5 via `ind_trap` below!
            let active_targets: Vec<u16> = match smt.get_bv16_consts(&sym) {
                Some(domain) => cfg
                    .known_indirect_targets
                    .iter()
                    .copied()
                    .filter(|t| domain.contains(t))
                    .collect(),
                None => cfg.known_indirect_targets.clone(),
            };
            if active_targets.is_empty() {
                *trapped = bool_or(smt, trapped, &state.path_cond);
                return Ok(StepOutcome::Branches(Vec::new()));
            }
            let mut valid_disj = Vec::with_capacity(active_targets.len());
            let mut branches = Vec::with_capacity(active_targets.len());
            for t in active_targets {
                let eq_n = smt.fresh("ind_eq");
                smt.define_bool(&eq_n, &format!("(= {sym} {})", bv_lit(t as u128, 16)));
                valid_disj.push(eq_n.clone());
                let mut st_t = state.clone();
                st_t.path_cond = bool_and(smt, &state.path_cond, &SymBool::Sym(eq_n));
                branches.push((t as usize, call_stack.clone(), st_t));
            }
            let bad = smt.fresh("ind_trap");
            smt.define_bool(
                &bad,
                &format!(
                    "(and {} (not (or {})))",
                    state.path_cond.smt(),
                    valid_disj.join(" ")
                ),
            );
            *trapped = bool_or(smt, trapped, &SymBool::Sym(bad));
            Ok(StepOutcome::Branches(branches))
        }
    }
}

struct StepTrace {
    trapped: SymBool,
    mul16_log: Vec<Mul16Event>,
    x87_wait_on_absent_hw: SymBool,
    x87_unmasked_exception_possible: SymBool,
    x87_insns_executed: usize,
}

fn record_x87_wait_if_absent(
    smt: &mut SmtBuilder,
    cfg: &ExecConfig<'_>,
    state: &CpuState,
    trace: &mut StepTrace,
) {
    let no_hw = bool_not(smt, &cfg.has_x87_hw);
    let hit = bool_and(smt, &state.path_cond, &no_hw);
    trace.x87_wait_on_absent_hw = bool_or(smt, &trace.x87_wait_on_absent_hw, &hit);
}

fn check_x87_masked_cw(smt: &mut SmtBuilder, state: &CpuState, trace: &mut StepTrace) {
    let unmasked = match &state.x87.cw {
        Bv16::Const(cw) => SymBool::Const((cw & 0x003F) != 0x003F),
        Bv16::Sym(s) => {
            let n = smt.fresh("x87_unm");
            smt.define_bool(&n, &format!("(not (= (bvand {s} #x003f) #x003f))"));
            SymBool::Sym(n)
        }
    };
    let hit = bool_and(smt, &state.path_cond, &unmasked);
    trace.x87_unmasked_exception_possible =
        bool_or(smt, &trace.x87_unmasked_exception_possible, &hit);
}

fn apply_x87_binop(
    smt: &mut SmtBuilder,
    cw: &Bv16,
    op_name: &str,
    lhs: X87Slot,
    rhs: X87Slot,
) -> X87Slot {
    let cws = cw.smt();
    match (lhs, rhs) {
        (X87Slot::F32(a), X87Slot::F32(b)) => {
            let fn_name = format!("x87_f32_{op_name}");
            smt.ensure_raw_decl(
                &fn_name,
                &format!(
                    "(declare-fun {fn_name} ((_ BitVec 16) (_ BitVec 32) (_ BitVec 32)) (_ BitVec 32))"
                ),
            );
            let n = smt.fresh("xf32");
            smt.define_bv(&n, 32, &format!("({fn_name} {cws} {a} {b})"));
            X87Slot::F32(n)
        }
        (la, rb) => {
            let to64 = |smt: &mut SmtBuilder, sl: X87Slot| -> String {
                match sl {
                    X87Slot::F64(s) => s,
                    X87Slot::F32(s32) => {
                        smt.ensure_raw_decl(
                            "x87_widen_32_64",
                            "(declare-fun x87_widen_32_64 ((_ BitVec 32)) (_ BitVec 64))",
                        );
                        let w = smt.fresh("xw64");
                        smt.define_bv(&w, 64, &format!("(x87_widen_32_64 {s32})"));
                        w
                    }
                }
            };
            let a = to64(smt, la);
            let b = to64(smt, rb);
            let fn_name = format!("x87_f64_{op_name}");
            smt.ensure_raw_decl(
                &fn_name,
                &format!(
                    "(declare-fun {fn_name} ((_ BitVec 16) (_ BitVec 64) (_ BitVec 64)) (_ BitVec 64))"
                ),
            );
            let n = smt.fresh("xf64");
            smt.define_bv(&n, 64, &format!("({fn_name} {cws} {a} {b})"));
            X87Slot::F64(n)
        }
    }
}

fn step_one(
    isa: Isa,
    smt: &mut SmtBuilder,
    cfg: &ExecConfig<'_>,
    mut state: CpuState,
    mut call_stack: Vec<usize>,
    start_pc: usize,
    trace: &mut StepTrace,
) -> Result<StepOutcome, String> {
    let code = cfg.code;
    let mut pc = start_pc;
    let mut seg_override: Option<usize> = None;
    let mut rep_prefix: Option<u8> = None;
    let mut op_size_32 = false;

    let op = loop {
        let b = read_u8_code(code, &mut pc)?;
        match b {
            0x26 => seg_override = Some(SEG_ES),
            0x2E => seg_override = Some(SEG_CS),
            0x36 => seg_override = Some(SEG_SS),
            0x3E => seg_override = Some(SEG_DS),
            0x66 if isa >= Isa::I386 => op_size_32 = true,
            0xF0 => {}
            0xF2 | 0xF3 => rep_prefix = Some(b),
            _ => break b,
        }
    };

    if op_size_32 {
        return step_one_386_o32(
            smt,
            cfg,
            state,
            call_stack,
            start_pc,
            pc,
            op,
            seg_override,
            trace,
        );
    }

    match op {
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
        0x06 => {
            let v = state.segs[SEG_ES].clone();
            state.push16(smt, &v);
        }
        0x07 => {
            state.segs[SEG_ES] = state.pop16(smt);
        }
        0x0F if isa >= Isa::I386 => {
            let sub_op = read_u8_code(code, &mut pc)?;
            match sub_op {
                0x80..=0x8F => {
                    let disp = read_u16_code(code, &mut pc)?;
                    let target = (pc as u16).wrapping_add(disp) as usize;
                    let cond = state.eval_cc(smt, sub_op - 0x80);
                    return match cond {
                        SymBool::Const(true) => Ok(StepOutcome::Next {
                            pc: target,
                            call_stack,
                            state,
                        }),
                        SymBool::Const(false) => Ok(StepOutcome::Next {
                            pc,
                            call_stack,
                            state,
                        }),
                        SymBool::Sym(_) => {
                            let not_cond = bool_not(smt, &cond);
                            let mut taken = state.clone();
                            taken.path_cond = bool_and(smt, &state.path_cond, &cond);
                            let mut fall = state;
                            fall.path_cond = bool_and(smt, &fall.path_cond, &not_cond);
                            Ok(StepOutcome::Branches(vec![
                                (target, call_stack.clone(), taken),
                                (pc, call_stack, fall),
                            ]))
                        }
                    };
                }
                0x90..=0x9F => {
                    let (_, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
                    let cond = state.eval_cc(smt, sub_op - 0x90);
                    let v = bv8_ite(smt, &cond, &Bv8::Const(1), &Bv8::Const(0));
                    write_rm8(smt, cfg, &mut state, &loc, v)?;
                }
                0xA4 | 0xA5 | 0xAC | 0xAD => {
                    let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
                    let dst = read_rm16(smt, cfg, &mut state, &loc)?;
                    let src = state.regs[reg as usize].clone();
                    let cnt32 = if sub_op == 0xA4 || sub_op == 0xAC {
                        let imm = (read_u8_code(code, &mut pc)? & 0x1F) as u32;
                        format!("#x{imm:08x}")
                    } else {
                        let cl = state.read_r8(smt, 1).smt();
                        let n = smt.fresh("shdc32");
                        smt.define_bv(&n, 32, &format!("((_ zero_extend 24) (bvand {cl} #x1f))"));
                        n
                    };
                    let res = smt.fresh("shd16");
                    if sub_op == 0xA4 || sub_op == 0xA5 {
                        smt.define_bv(
                            &res,
                            16,
                            &format!(
                                "((_ extract 31 16) (bvshl (concat {} {}) {cnt32}))",
                                dst.smt(),
                                src.smt()
                            ),
                        );
                    } else {
                        smt.define_bv(
                            &res,
                            16,
                            &format!(
                                "((_ extract 15 0) (bvlshr (concat {} {}) {cnt32}))",
                                src.smt(),
                                dst.smt()
                            ),
                        );
                    }
                    let rv = Bv16::Sym(res);
                    set_szp_16(smt, &mut state.flags, &rv);
                    write_rm16(smt, cfg, &mut state, &loc, rv)?;
                }
                0xAF => {
                    let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
                    let a = state.regs[reg as usize].clone();
                    let b = read_rm16(smt, cfg, &mut state, &loc)?;
                    let prod = smt.fresh("imul32");
                    smt.define_bv(
                        &prod,
                        32,
                        &format!(
                            "(bvmul ((_ sign_extend 16) {}) ((_ sign_extend 16) {}))",
                            a.smt(),
                            b.smt()
                        ),
                    );
                    let lo = smt.fresh("imlo");
                    smt.define_bv(&lo, 16, &format!("((_ extract 15 0) {prod})"));
                    let ov = smt.fresh("imov");
                    smt.define_bool(&ov, &format!("(not (= {prod} ((_ sign_extend 16) {lo})))"));
                    state.regs[reg as usize] = Bv16::Sym(lo);
                    state.flags.cf = SymBool::Sym(ov.clone());
                    state.flags.of = SymBool::Sym(ov);
                }
                0xB6 | 0xBE => {
                    let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
                    let v8 = read_rm8(smt, cfg, &mut state, &loc)?;
                    let res = match (sub_op, v8) {
                        (0xB6, Bv8::Const(b)) => Bv16::Const(b as u16),
                        (_, Bv8::Const(b)) => Bv16::Const((b as i8) as i16 as u16),
                        (0xB6, Bv8::Sym(s)) => {
                            let n = smt.fresh("mzx16");
                            smt.define_bv(&n, 16, &format!("((_ zero_extend 8) {s})"));
                            Bv16::Sym(n)
                        }
                        (_, Bv8::Sym(s)) => {
                            let n = smt.fresh("msx16");
                            smt.define_bv(&n, 16, &format!("((_ sign_extend 8) {s})"));
                            Bv16::Sym(n)
                        }
                    };
                    state.regs[reg as usize] = res;
                }
                _ => {
                    return Err(format!(
                        "unimplemented 386 0x0F 0x{sub_op:02x} at 0x{start_pc:04x}"
                    ));
                }
            }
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
        0x50..=0x57 => {
            let r = (op - 0x50) as usize;
            let v = state.regs[r].clone();
            state.push16(smt, &v);
        }
        0x58..=0x5F => {
            let r = (op - 0x58) as usize;
            state.regs[r] = state.pop16(smt);
        }
        0x68 if isa >= Isa::I186 => {
            let imm = Bv16::Const(read_u16_code(code, &mut pc)?);
            state.push16(smt, &imm);
        }
        0x6A if isa >= Isa::I186 => {
            let imm = Bv16::Const((read_u8_code(code, &mut pc)? as i8) as i16 as u16);
            state.push16(smt, &imm);
        }
        0x69 | 0x6B if isa >= Isa::I186 => {
            let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let rmv = read_rm16(smt, cfg, &mut state, &loc)?;
            let imm: u16 = if op == 0x69 {
                read_u16_code(code, &mut pc)?
            } else {
                (read_u8_code(code, &mut pc)? as i8) as i16 as u16
            };
            match &rmv {
                Bv16::Const(a) => {
                    let p = ((*a as i16) as i32) * ((imm as i16) as i32);
                    let lo = p as u16;
                    let ov = p != (lo as i16 as i32);
                    state.regs[reg as usize] = Bv16::Const(lo);
                    state.flags.cf = SymBool::Const(ov);
                    state.flags.of = SymBool::Const(ov);
                }
                Bv16::Sym(s) => {
                    let prod = smt.fresh("imul3op");
                    smt.define_bv(
                        &prod,
                        32,
                        &format!(
                            "(bvmul ((_ sign_extend 16) {s}) ((_ sign_extend 16) {}))",
                            bv_lit(imm as u128, 16)
                        ),
                    );
                    let lo = smt.fresh("im3lo");
                    smt.define_bv(&lo, 16, &format!("((_ extract 15 0) {prod})"));
                    let ov = smt.fresh("im3ov");
                    smt.define_bool(&ov, &format!("(not (= {prod} ((_ sign_extend 16) {lo})))"));
                    state.regs[reg as usize] = Bv16::Sym(lo);
                    state.flags.cf = SymBool::Sym(ov.clone());
                    state.flags.of = SymBool::Sym(ov);
                }
            }
        }
        0x70..=0x7F => {
            let disp = (read_u8_code(code, &mut pc)? as i8) as i16 as u16;
            let target = (pc as u16).wrapping_add(disp) as usize;
            let cond = state.eval_cc(smt, op - 0x70);
            return match cond {
                SymBool::Const(true) => Ok(StepOutcome::Next {
                    pc: target,
                    call_stack,
                    state,
                }),
                SymBool::Const(false) => Ok(StepOutcome::Next {
                    pc,
                    call_stack,
                    state,
                }),
                SymBool::Sym(_) => {
                    let not_cond = bool_not(smt, &cond);
                    let mut taken = state.clone();
                    taken.path_cond = bool_and(smt, &state.path_cond, &cond);
                    let mut fall = state;
                    fall.path_cond = bool_and(smt, &fall.path_cond, &not_cond);
                    Ok(StepOutcome::Branches(vec![
                        (target, call_stack.clone(), taken),
                        (pc, call_stack, fall),
                    ]))
                }
            };
        }
        0x80 | 0x82 => {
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
        0x8D => {
            let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            match loc {
                RmLoc::Mem { off, .. } => state.regs[reg as usize] = off,
                RmLoc::Reg(_) => {
                    return Err(format!("invalid LEA reg operand at 0x{start_pc:04x}"));
                }
            }
        }
        0x90 => {}
        0x91..=0x97 => {
            let r = (op - 0x90) as usize;
            state.regs.swap(REG_AX, r);
        }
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
        0x99 => {
            let ax_cur = state.regs[REG_AX].clone();
            let dx_new = match &ax_cur {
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
            state.regs[REG_DX] = dx_new.clone();
            state.cwd_pair = Some((ax_cur, dx_new));
        }
        0x9A => {
            let reloc_pos = pc;
            let off = read_u16_code(code, &mut pc)?;
            let seg = read_u16_code(code, &mut pc)?;
            if let Some(sym) = cfg.far_calls.get(&reloc_pos) {
                if is_diverging_abort_symbol(sym) {
                    return Ok(StepOutcome::Aborted(state.path_cond));
                }
                if let Some(hook) = cfg.far_call_hook
                    && hook(smt, &mut state, sym)?
                {
                    return Ok(StepOutcome::Next {
                        pc,
                        call_stack,
                        state,
                    });
                }
            }
            if seg == cfg.code_seg && (off as usize) < code.len() {
                let cs = state.segs[SEG_CS].clone();
                state.push16(smt, &cs);
                state.push16(smt, &Bv16::Const(pc as u16));
                state.segs[SEG_CS] = Bv16::Const(seg);
                call_stack.push(pc);
                return Ok(StepOutcome::Next {
                    pc: off as usize,
                    call_stack,
                    state,
                });
            }
            if let Some(sym) = cfg.far_calls.get(&reloc_pos) {
                return Err(format!("unhandled far call to '{sym}' at 0x{start_pc:04x}"));
            }
            return Err(format!(
                "unknown far call {seg:04x}:{off:04x} at 0x{start_pc:04x}"
            ));
        }
        0x9B => {
            trace.x87_insns_executed += 1;
            record_x87_wait_if_absent(smt, cfg, &state, trace);
        }
        0x9C => {
            let w = state.flags.pack(smt);
            state.push16(smt, &w);
        }
        0x9D => {
            let w = state.pop16(smt);
            state.flags = Flags16::unpack(smt, &w);
        }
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
        0xA6 => {
            let src_seg = seg_override.unwrap_or(SEG_DS);
            check_seg_access(cfg, &state, src_seg)?;
            check_seg_access(cfg, &state, SEG_ES)?;
            let delta = match state.flags.df {
                SymBool::Const(false) => Bv16::Const(1),
                SymBool::Const(true) => Bv16::Const(0xFFFF),
                SymBool::Sym(_) => {
                    bv16_ite(smt, &state.flags.df, &Bv16::Const(0xFFFF), &Bv16::Const(1))
                }
            };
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
        0xA4 | 0xA5 | 0xAA | 0xAB | 0xAC | 0xAD => {
            let src_seg = seg_override.unwrap_or(SEG_DS);
            if matches!(op, 0xA4 | 0xA5 | 0xAC | 0xAD) {
                check_seg_access(cfg, &state, src_seg)?;
            }
            if matches!(op, 0xA4 | 0xA5 | 0xAA | 0xAB) {
                check_seg_access(cfg, &state, SEG_ES)?;
            }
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
                            "REP string op 0x{op:02x} at 0x{start_pc:04x} has symbolic CX"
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
        0xB0..=0xB7 => {
            let imm = Bv8::Const(read_u8_code(code, &mut pc)?);
            state.write_r8(smt, op - 0xB0, imm);
        }
        0xB8..=0xBF => {
            let imm = Bv16::Const(read_u16_code(code, &mut pc)?);
            state.regs[(op - 0xB8) as usize] = imm;
        }
        0xC0 | 0xC1 if isa >= Isa::I186 => {
            let (kind, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let cnt = read_u8_code(code, &mut pc)? & 0x1F;
            if op == 0xC0 {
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
        0xC2 => {
            let pop_bytes = read_u16_code(code, &mut pc)?;
            if cfg.stop_on_near_ret && call_stack.is_empty() {
                state.regs[REG_SP] = bv16_add_const(smt, &state.regs[REG_SP], pop_bytes);
                return Ok(StepOutcome::Returned {
                    state,
                    popped_addr: None,
                });
            }
            let ret_ip = state.pop16(smt);
            state.regs[REG_SP] = bv16_add_const(smt, &state.regs[REG_SP], pop_bytes);
            let _ = call_stack.pop();
            match ret_ip {
                Bv16::Const(t) => {
                    return Ok(StepOutcome::Next {
                        pc: t as usize,
                        call_stack,
                        state,
                    });
                }
                Bv16::Sym(_) => return Err("symbolic near RET imm16 target unsupported".into()),
            }
        }
        0xC3 => {
            if cfg.stop_on_near_ret && call_stack.is_empty() {
                return Ok(StepOutcome::Returned {
                    state,
                    popped_addr: None,
                });
            }
            let ret_ip = state.pop16(smt);
            let _ = call_stack.pop();
            match ret_ip {
                Bv16::Const(t) => {
                    return Ok(StepOutcome::Next {
                        pc: t as usize,
                        call_stack,
                        state,
                    });
                }
                Bv16::Sym(_) => return Err("symbolic near RET target unsupported".into()),
            }
        }
        0xCA => {
            let pop_bytes = read_u16_code(code, &mut pc)?;
            let is_nested = if let Some(top_sp) = cfg.nested_retf_top_sp {
                state.regs[REG_SP] != Bv16::Const(top_sp)
            } else {
                !call_stack.is_empty()
            };
            if is_nested {
                let ret_ip = state.pop16(smt);
                let ret_cs = state.pop16(smt);
                state.regs[REG_SP] = bv16_add_const(smt, &state.regs[REG_SP], pop_bytes);
                state.segs[SEG_CS] = ret_cs;
                let _ = call_stack.pop();
                match ret_ip {
                    Bv16::Const(t) => {
                        return Ok(StepOutcome::Next {
                            pc: t as usize,
                            call_stack,
                            state,
                        });
                    }
                    Bv16::Sym(_) => {
                        return Err("symbolic nested RETF imm16 target unsupported".into());
                    }
                }
            }
            let popped_addr = if cfg.pop_top_retf {
                let ret_ip = state.pop16(smt);
                let ret_cs = state.pop16(smt);
                state.segs[SEG_CS] = ret_cs.clone();
                Some((ret_ip, ret_cs))
            } else {
                None
            };
            state.regs[REG_SP] = bv16_add_const(smt, &state.regs[REG_SP], pop_bytes);
            return Ok(StepOutcome::Returned { state, popped_addr });
        }
        0xCB => {
            if let Some(top_sp) = cfg.nested_retf_top_sp {
                if state.regs[REG_SP] != Bv16::Const(top_sp) {
                    let ret_ip = state.pop16(smt);
                    let ret_cs = state.pop16(smt);
                    state.segs[SEG_CS] = ret_cs;
                    let _ = call_stack.pop();
                    match ret_ip {
                        Bv16::Const(t) => {
                            return Ok(StepOutcome::Next {
                                pc: t as usize,
                                call_stack,
                                state,
                            });
                        }
                        Bv16::Sym(_) => {
                            return Err("symbolic nested RETF target unsupported".into());
                        }
                    }
                }
            } else if !call_stack.is_empty() {
                let ret_ip = state.pop16(smt);
                let ret_cs = state.pop16(smt);
                state.segs[SEG_CS] = ret_cs;
                let _ = call_stack.pop();
                match ret_ip {
                    Bv16::Const(t) => {
                        return Ok(StepOutcome::Next {
                            pc: t as usize,
                            call_stack,
                            state,
                        });
                    }
                    Bv16::Sym(_) => return Err("symbolic nested RETF target unsupported".into()),
                }
            }
            let popped_addr = if cfg.pop_top_retf {
                let ret_ip = state.pop16(smt);
                let ret_cs = state.pop16(smt);
                state.segs[SEG_CS] = ret_cs.clone();
                Some((ret_ip, ret_cs))
            } else {
                None
            };
            return Ok(StepOutcome::Returned { state, popped_addr });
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
        0xC8 if isa >= Isa::I186 => {
            let alloc_size = read_u16_code(code, &mut pc)?;
            let level = read_u8_code(code, &mut pc)? & 0x1F;
            if level != 0 {
                return Err(format!(
                    "ENTER nesting level {level} != 0 unsupported at 0x{start_pc:04x}"
                ));
            }
            let bp = state.regs[REG_BP].clone();
            state.push16(smt, &bp);
            state.regs[REG_BP] = state.regs[REG_SP].clone();
            state.regs[REG_SP] =
                bv16_add_const(smt, &state.regs[REG_SP], 0u16.wrapping_sub(alloc_size));
        }
        0xC9 if isa >= Isa::I186 => {
            state.regs[REG_SP] = state.regs[REG_BP].clone();
            state.regs[REG_BP] = state.pop16(smt);
        }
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
            let raw_cl = state.read_r8(smt, 1);
            let cl = if isa >= Isa::I186 {
                match raw_cl {
                    Bv8::Const(c) => Bv8::Const(c & 0x1F),
                    Bv8::Sym(s) => {
                        let m = smt.fresh("cl_m5");
                        smt.define_bv(&m, 8, &format!("(bvand {s} #x1f)"));
                        Bv8::Sym(m)
                    }
                }
            } else {
                raw_cl
            };
            match cl {
                Bv8::Const(cnt) => {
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
                Bv8::Sym(cl_sym) => {
                    if op == 0xD2 {
                        let v = read_rm8(smt, cfg, &mut state, &loc)?;
                        let res = shift8_by_sym_cl(smt, &mut state.flags, kind, &v, &cl_sym)?;
                        write_rm8(smt, cfg, &mut state, &loc, res)?;
                    } else {
                        let v = read_rm16(smt, cfg, &mut state, &loc)?;
                        let res = shift16_by_sym_cl(smt, &mut state.flags, kind, &v, &cl_sym)?;
                        write_rm16(smt, cfg, &mut state, &loc, res)?;
                    }
                }
            }
        }
        0xD8..=0xDF => {
            trace.x87_insns_executed += 1;
            let next_modrm = *code
                .get(pc)
                .ok_or_else(|| format!("truncated x87 ModRM at 0x{start_pc:04x}"))?;
            let is_reg = (next_modrm >> 6) == 3;

            // Non-wait x87 probe/control instructions (do NOT sample TEST/BUSY pin on 8086!):
            // - `DB E3` (`FNINIT`), `DB E2` (`FNCLEX`), `DB E0/E1` (`FNENI`/`FNDISI` on 8087)
            // - `D9 /7` (`FNSTCW m16`), `DD /7` (`FNSTSW m16`), `DF E0` (`FNSTSW AX`)
            if op == 0xDB && is_reg {
                let _ = read_u8_code(code, &mut pc)?;
                match next_modrm {
                    0xE0 | 0xE1 | 0xE4 => {} // FNENI / FNDISI / FSETPM (8087/287 NOP on 387)
                    0xE2 => {
                        let cleared = match &state.x87.sw {
                            Bv16::Const(w) => Bv16::Const(w & 0x7F00),
                            Bv16::Sym(s) => {
                                let n = smt.fresh("sw_clx");
                                smt.define_bv(&n, 16, &format!("(bvand {s} #x7f00)"));
                                Bv16::Sym(n)
                            }
                        };
                        state.x87.sw = bv16_ite(smt, &cfg.has_x87_hw, &cleared, &state.x87.sw);
                    }
                    0xE3 => {
                        state.x87.cw =
                            bv16_ite(smt, &cfg.has_x87_hw, &Bv16::Const(0x037F), &state.x87.cw);
                        state.x87.sw =
                            bv16_ite(smt, &cfg.has_x87_hw, &Bv16::Const(0x0000), &state.x87.sw);
                        if cfg.has_x87_hw == SymBool::Const(true) {
                            state.x87.stack.clear();
                        }
                    }
                    _ => {
                        return Err(format!(
                            "unsupported x87 0xDB 0x{next_modrm:02x} at 0x{start_pc:04x}"
                        ));
                    }
                }
            } else if op == 0xDF && next_modrm == 0xE0 {
                let _ = read_u8_code(code, &mut pc)?;
                state.regs[REG_AX] =
                    bv16_ite(smt, &cfg.has_x87_hw, &state.x87.sw, &state.regs[REG_AX]);
            } else {
                let (reg, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
                if op == 0xD9 && !is_reg && reg == 7 {
                    // FNSTCW m16 (non-wait): writes CW only if hardware x87 is present!
                    let old_w = read_rm16(smt, cfg, &mut state, &loc)?;
                    let new_w = bv16_ite(smt, &cfg.has_x87_hw, &state.x87.cw, &old_w);
                    write_rm16(smt, cfg, &mut state, &loc, new_w)?;
                } else if op == 0xDD && !is_reg && reg == 7 {
                    // FNSTSW m16 (non-wait): writes SW only if hardware x87 is present!
                    let old_w = read_rm16(smt, cfg, &mut state, &loc)?;
                    let new_w = bv16_ite(smt, &cfg.has_x87_hw, &state.x87.sw, &old_w);
                    write_rm16(smt, cfg, &mut state, &loc, new_w)?;
                } else {
                    // All other x87 opcodes require hardware x87 to be present!
                    record_x87_wait_if_absent(smt, cfg, &state, trace);
                    let pop_st0 = |state: &mut CpuState,
                                   trace: &mut StepTrace,
                                   smt: &mut SmtBuilder|
                     -> X87Slot {
                        match state.x87.stack.pop() {
                            Some(v) => v,
                            None => {
                                trace.x87_unmasked_exception_possible = bool_or(
                                    smt,
                                    &trace.x87_unmasked_exception_possible,
                                    &state.path_cond,
                                );
                                X87Slot::F64(bv_lit(0, 64))
                            }
                        }
                    };
                    let push_st = |state: &mut CpuState,
                                   trace: &mut StepTrace,
                                   smt: &mut SmtBuilder,
                                   v: X87Slot| {
                        if state.x87.stack.len() >= 8 {
                            trace.x87_unmasked_exception_possible = bool_or(
                                smt,
                                &trace.x87_unmasked_exception_possible,
                                &state.path_cond,
                            );
                        } else {
                            state.x87.stack.push(v);
                        }
                    };
                    match (op, is_reg) {
                        (0xD9, false) if reg == 5 => {
                            // FLDCW m16
                            let w = read_rm16(smt, cfg, &mut state, &loc)?;
                            state.x87.cw = bv16_ite(smt, &cfg.has_x87_hw, &w, &state.x87.cw);
                        }
                        (0xD9, false) if reg == 0 => {
                            // FLD dword ptr [m32]
                            let RmLoc::Mem { seg, off } = loc else {
                                unreachable!()
                            };
                            check_seg_access(cfg, &state, seg)?;
                            let sv = state.segs[seg].clone();
                            let v32 = state.mem.read_u32(smt, &sv, &off);
                            push_st(&mut state, trace, smt, X87Slot::F32(v32));
                        }
                        (0xDD, false) if reg == 0 => {
                            // FLD qword ptr [m64]
                            let RmLoc::Mem { seg, off } = loc else {
                                unreachable!()
                            };
                            check_seg_access(cfg, &state, seg)?;
                            let sv = state.segs[seg].clone();
                            let v64 = state.mem.read_u64(smt, &sv, &off);
                            push_st(&mut state, trace, smt, X87Slot::F64(v64));
                        }
                        (0xD9, false) if reg == 2 || reg == 3 => {
                            // FST / FSTP dword ptr [m32]
                            check_x87_masked_cw(smt, &state, trace);
                            let RmLoc::Mem { seg, off } = loc else {
                                unreachable!()
                            };
                            check_seg_access(cfg, &state, seg)?;
                            let slot = if reg == 3 {
                                pop_st0(&mut state, trace, smt)
                            } else {
                                state
                                    .x87
                                    .stack
                                    .last()
                                    .cloned()
                                    .unwrap_or_else(|| X87Slot::F32(bv_lit(0, 32)))
                            };
                            let out32 = match slot {
                                X87Slot::F32(s32) => s32,
                                X87Slot::F64(s64) => {
                                    smt.ensure_raw_decl(
                                        "x87_narrow_64_32",
                                        "(declare-fun x87_narrow_64_32 ((_ BitVec 16) (_ BitVec 64)) (_ BitVec 32))",
                                    );
                                    let n = smt.fresh("xn32");
                                    smt.define_bv(
                                        &n,
                                        32,
                                        &format!("(x87_narrow_64_32 {} {s64})", state.x87.cw.smt()),
                                    );
                                    n
                                }
                            };
                            let sv = state.segs[seg].clone();
                            state.mem.write_u32(smt, &sv, &off, &out32);
                        }
                        (0xDD, false) if reg == 2 || reg == 3 => {
                            // FST / FSTP qword ptr [m64]
                            check_x87_masked_cw(smt, &state, trace);
                            let RmLoc::Mem { seg, off } = loc else {
                                unreachable!()
                            };
                            check_seg_access(cfg, &state, seg)?;
                            let slot = if reg == 3 {
                                pop_st0(&mut state, trace, smt)
                            } else {
                                state
                                    .x87
                                    .stack
                                    .last()
                                    .cloned()
                                    .unwrap_or_else(|| X87Slot::F64(bv_lit(0, 64)))
                            };
                            let out64 = match slot {
                                X87Slot::F64(s64) => s64,
                                X87Slot::F32(s32) => {
                                    smt.ensure_raw_decl(
                                        "x87_widen_32_64",
                                        "(declare-fun x87_widen_32_64 ((_ BitVec 32)) (_ BitVec 64))",
                                    );
                                    let n = smt.fresh("xw64");
                                    smt.define_bv(&n, 64, &format!("(x87_widen_32_64 {s32})"));
                                    n
                                }
                            };
                            let sv = state.segs[seg].clone();
                            state.mem.write_u64(smt, &sv, &off, &out64);
                        }
                        (0xD8, false) | (0xDC, false) if matches!(reg, 0 | 1 | 4 | 5 | 6 | 7) => {
                            // Memory arithmetic: FADD(/0), FMUL(/1), FSUB(/4), FSUBR(/5), FDIV(/6), FDIVR(/7)
                            check_x87_masked_cw(smt, &state, trace);
                            let RmLoc::Mem { seg, off } = loc else {
                                unreachable!()
                            };
                            check_seg_access(cfg, &state, seg)?;
                            let sv = state.segs[seg].clone();
                            let mem_slot = if op == 0xD8 {
                                X87Slot::F32(state.mem.read_u32(smt, &sv, &off))
                            } else {
                                X87Slot::F64(state.mem.read_u64(smt, &sv, &off))
                            };
                            let st0 = pop_st0(&mut state, trace, smt);
                            let cw = state.x87.cw.clone();
                            let res = match reg {
                                0 => apply_x87_binop(smt, &cw, "add", st0, mem_slot),
                                1 => apply_x87_binop(smt, &cw, "mul", st0, mem_slot),
                                4 => apply_x87_binop(smt, &cw, "sub", st0, mem_slot),
                                5 => apply_x87_binop(smt, &cw, "sub", mem_slot, st0),
                                6 => apply_x87_binop(smt, &cw, "div", st0, mem_slot),
                                7 => apply_x87_binop(smt, &cw, "div", mem_slot, st0),
                                _ => unreachable!(),
                            };
                            push_st(&mut state, trace, smt, res);
                        }
                        (0xD8, true) | (0xDC, true) | (0xDE, true)
                            if matches!(reg, 0 | 1 | 4 | 5 | 6 | 7) =>
                        {
                            // Register / pop arithmetic (`D8`: dst=ST(0); `DC`: dst=ST(i); `DE`: dst=ST(i) & pop)
                            // Note Intel 8087 encoding: for `DC`/`DE`, `/4`=FSUBR(P) (`ST(0)-ST(i)`), `/5`=FSUB(P) (`ST(i)-ST(0)`),
                            // `/6`=FDIVR(P) (`ST(0)/ST(i)`), `/7`=FDIV(P) (`ST(i)/ST(0)`), whereas for `D8` `/4`=FSUB, `/5`=FSUBR!
                            check_x87_masked_cw(smt, &state, trace);
                            let idx = (next_modrm & 7) as usize;
                            let len = state.x87.stack.len();
                            if len == 0 || idx >= len {
                                trace.x87_unmasked_exception_possible = bool_or(
                                    smt,
                                    &trace.x87_unmasked_exception_possible,
                                    &state.path_cond,
                                );
                            } else {
                                let st0 = state.x87.stack[len - 1].clone();
                                let sti = state.x87.stack[len - 1 - idx].clone();
                                let cw = state.x87.cw.clone();
                                let res = if op == 0xD8 {
                                    match reg {
                                        0 => apply_x87_binop(smt, &cw, "add", st0, sti),
                                        1 => apply_x87_binop(smt, &cw, "mul", st0, sti),
                                        4 => apply_x87_binop(smt, &cw, "sub", st0, sti),
                                        5 => apply_x87_binop(smt, &cw, "sub", sti, st0),
                                        6 => apply_x87_binop(smt, &cw, "div", st0, sti),
                                        7 => apply_x87_binop(smt, &cw, "div", sti, st0),
                                        _ => unreachable!(),
                                    }
                                } else {
                                    match reg {
                                        0 => apply_x87_binop(smt, &cw, "add", sti, st0),
                                        1 => apply_x87_binop(smt, &cw, "mul", sti, st0),
                                        4 => apply_x87_binop(smt, &cw, "sub", st0, sti),
                                        5 => apply_x87_binop(smt, &cw, "sub", sti, st0),
                                        6 => apply_x87_binop(smt, &cw, "div", st0, sti),
                                        7 => apply_x87_binop(smt, &cw, "div", sti, st0),
                                        _ => unreachable!(),
                                    }
                                };
                                if op == 0xD8 {
                                    state.x87.stack[len - 1] = res;
                                } else {
                                    state.x87.stack[len - 1 - idx] = res;
                                    if op == 0xDE {
                                        state.x87.stack.pop();
                                    }
                                }
                            }
                        }
                        (0xD9, true) if (0xC0..=0xC7).contains(&next_modrm) => {
                            // FLD ST(i)
                            let idx = (next_modrm & 7) as usize;
                            let len = state.x87.stack.len();
                            if idx < len {
                                let v = state.x87.stack[len - 1 - idx].clone();
                                push_st(&mut state, trace, smt, v);
                            } else {
                                trace.x87_unmasked_exception_possible = bool_or(
                                    smt,
                                    &trace.x87_unmasked_exception_possible,
                                    &state.path_cond,
                                );
                            }
                        }
                        (0xD9, true) if (0xC8..=0xCF).contains(&next_modrm) => {
                            // FXCH ST(i)
                            let idx = (next_modrm & 7) as usize;
                            let len = state.x87.stack.len();
                            if idx < len {
                                state.x87.stack.swap(len - 1, len - 1 - idx);
                            }
                        }
                        (0xD9, true) if next_modrm == 0xE0 || next_modrm == 0xE1 => {
                            // FCHS (`D9 E0`) / FABS (`D9 E1`)
                            let st0 = pop_st0(&mut state, trace, smt);
                            let res = match st0 {
                                X87Slot::F32(s) => {
                                    let n = smt.fresh("x32s");
                                    let expr = if next_modrm == 0xE0 {
                                        format!("(bvxor {s} #x80000000)")
                                    } else {
                                        format!("(bvand {s} #x7fffffff)")
                                    };
                                    smt.define_bv(&n, 32, &expr);
                                    X87Slot::F32(n)
                                }
                                X87Slot::F64(s) => {
                                    let n = smt.fresh("x64s");
                                    let expr = if next_modrm == 0xE0 {
                                        format!("(bvxor {s} #x8000000000000000)")
                                    } else {
                                        format!("(bvand {s} #x7fffffffffffffff)")
                                    };
                                    smt.define_bv(&n, 64, &expr);
                                    X87Slot::F64(n)
                                }
                            };
                            push_st(&mut state, trace, smt, res);
                        }
                        (0xD9, true) if next_modrm == 0xFA => {
                            // FSQRT (`D9 FA`)
                            check_x87_masked_cw(smt, &state, trace);
                            let st0 = pop_st0(&mut state, trace, smt);
                            let cws = state.x87.cw.smt();
                            let res = match st0 {
                                X87Slot::F32(s) => {
                                    smt.ensure_raw_decl(
                                        "x87_f32_sqrt",
                                        "(declare-fun x87_f32_sqrt ((_ BitVec 16) (_ BitVec 32)) (_ BitVec 32))",
                                    );
                                    let n = smt.fresh("xsq32");
                                    smt.define_bv(&n, 32, &format!("(x87_f32_sqrt {cws} {s})"));
                                    X87Slot::F32(n)
                                }
                                X87Slot::F64(s) => {
                                    smt.ensure_raw_decl(
                                        "x87_f64_sqrt",
                                        "(declare-fun x87_f64_sqrt ((_ BitVec 16) (_ BitVec 64)) (_ BitVec 64))",
                                    );
                                    let n = smt.fresh("xsq64");
                                    smt.define_bv(&n, 64, &format!("(x87_f64_sqrt {cws} {s})"));
                                    X87Slot::F64(n)
                                }
                            };
                            push_st(&mut state, trace, smt, res);
                        }
                        (0xDD, true) if (0xD8..=0xDF).contains(&next_modrm) => {
                            // FSTP ST(i) (`DD D8+i`; `DD D8` = pop ST(0))
                            let idx = (next_modrm & 7) as usize;
                            let len = state.x87.stack.len();
                            if idx < len {
                                let st0 = state.x87.stack[len - 1].clone();
                                state.x87.stack[len - 1 - idx] = st0;
                                state.x87.stack.pop();
                            } else {
                                trace.x87_unmasked_exception_possible = bool_or(
                                    smt,
                                    &trace.x87_unmasked_exception_possible,
                                    &state.path_cond,
                                );
                            }
                        }
                        _ => {
                            return Err(format!(
                                "unsupported x87 opcode 0x{op:02x} modrm=0x{next_modrm:02x} at 0x{start_pc:04x}"
                            ));
                        }
                    }
                }
            }
        }
        0xE0..=0xE3 => {
            let disp = (read_u8_code(code, &mut pc)? as i8) as i16 as u16;
            let target = (pc as u16).wrapping_add(disp) as usize;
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
                SymBool::Const(true) => Ok(StepOutcome::Next {
                    pc: target,
                    call_stack,
                    state,
                }),
                SymBool::Const(false) => Ok(StepOutcome::Next {
                    pc,
                    call_stack,
                    state,
                }),
                SymBool::Sym(_) => {
                    let not_cond = bool_not(smt, &cond);
                    let mut taken = state.clone();
                    taken.path_cond = bool_and(smt, &state.path_cond, &cond);
                    let mut fall = state;
                    fall.path_cond = bool_and(smt, &fall.path_cond, &not_cond);
                    Ok(StepOutcome::Branches(vec![
                        (target, call_stack.clone(), taken),
                        (pc, call_stack, fall),
                    ]))
                }
            };
        }
        0xE8 => {
            let disp = read_u16_code(code, &mut pc)?;
            let target = (pc as u16).wrapping_add(disp) as usize;
            state.push16(smt, &Bv16::Const(pc as u16));
            call_stack.push(pc);
            return Ok(StepOutcome::Next {
                pc: target,
                call_stack,
                state,
            });
        }
        0xE9 => {
            let disp = read_u16_code(code, &mut pc)?;
            let target = (pc as u16).wrapping_add(disp) as usize;
            return Ok(StepOutcome::Next {
                pc: target,
                call_stack,
                state,
            });
        }
        0xEA => {
            let reloc_pos = pc;
            let off = read_u16_code(code, &mut pc)?;
            let seg = read_u16_code(code, &mut pc)?;
            if let Some(sym) = cfg.far_calls.get(&reloc_pos) {
                if is_diverging_abort_symbol(sym) {
                    return Ok(StepOutcome::Aborted(state.path_cond));
                }
                if let Some(hook) = cfg.far_call_hook
                    && hook(smt, &mut state, sym)?
                {
                    let is_nested = if let Some(top_sp) = cfg.nested_retf_top_sp {
                        state.regs[REG_SP] != Bv16::Const(top_sp)
                    } else {
                        !call_stack.is_empty()
                    };
                    if is_nested {
                        let ret_ip = state.pop16(smt);
                        let ret_cs = state.pop16(smt);
                        state.segs[SEG_CS] = ret_cs;
                        let _ = call_stack.pop();
                        return match ret_ip {
                            Bv16::Const(t) => Ok(StepOutcome::Next {
                                pc: t as usize,
                                call_stack,
                                state,
                            }),
                            Bv16::Sym(_) => {
                                Err("symbolic nested JMP FAR return unsupported".into())
                            }
                        };
                    }
                    let popped_addr = if cfg.pop_top_retf {
                        let ret_ip = state.pop16(smt);
                        let ret_cs = state.pop16(smt);
                        state.segs[SEG_CS] = ret_cs.clone();
                        Some((ret_ip, ret_cs))
                    } else {
                        None
                    };
                    return Ok(StepOutcome::Returned { state, popped_addr });
                }
            }
            if seg != cfg.code_seg || (off as usize) >= code.len() {
                return Err(format!(
                    "out-of-segment JMP FAR {seg:04x}:{off:04x} at 0x{start_pc:04x}"
                ));
            }
            state.segs[SEG_CS] = Bv16::Const(seg);
            return Ok(StepOutcome::Next {
                pc: off as usize,
                call_stack,
                state,
            });
        }
        0xEB => {
            let disp = (read_u8_code(code, &mut pc)? as i8) as i16 as u16;
            let target = (pc as u16).wrapping_add(disp) as usize;
            return Ok(StepOutcome::Next {
                pc: target,
                call_stack,
                state,
            });
        }
        0xF5 => state.flags.cf = bool_not(smt, &state.flags.cf),
        0xF8 => state.flags.cf = SymBool::Const(false),
        0xF9 => state.flags.cf = SymBool::Const(true),
        0xFA => state.flags.if_ = SymBool::Const(false),
        0xFB => state.flags.if_ = SymBool::Const(true),
        0xFC => state.flags.df = SymBool::Const(false),
        0xFD => state.flags.df = SymBool::Const(true),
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
                6 => {
                    let num = state.regs[REG_AX].smt();
                    let den = smt.fresh("divd16");
                    smt.define_bv(&den, 16, &format!("((_ zero_extend 8) {})", v.smt()));
                    let q16 = smt.fresh("divq16");
                    let r16 = smt.fresh("divr16");
                    smt.define_bv(&q16, 16, &format!("(bvudiv {num} {den})"));
                    smt.define_bv(&r16, 16, &format!("(bvurem {num} {den})"));
                    let t = smt.fresh("div8trap");
                    smt.define_bool(
                        &t,
                        &format!(
                            "(and {} (or (= {} #x00) (bvugt {q16} #x00ff)))",
                            state.path_cond.smt(),
                            v.smt()
                        ),
                    );
                    trace.trapped = bool_or(smt, &trace.trapped, &SymBool::Sym(t));
                    let ax = smt.fresh("div8ax");
                    smt.define_bv(
                        &ax,
                        16,
                        &format!("(concat ((_ extract 7 0) {r16}) ((_ extract 7 0) {q16}))"),
                    );
                    state.regs[REG_AX] = Bv16::Sym(ax);
                }
                7 => {
                    let num = state.regs[REG_AX].smt();
                    let den = smt.fresh("idivd16");
                    smt.define_bv(&den, 16, &format!("((_ sign_extend 8) {})", v.smt()));
                    let q16 = smt.fresh("idivq16");
                    let r16 = smt.fresh("idivr16");
                    smt.define_bv(&q16, 16, &format!("(bvsdiv {num} {den})"));
                    smt.define_bv(&r16, 16, &format!("(bvsrem {num} {den})"));
                    let ql = smt.fresh("iq8");
                    smt.define_bv(&ql, 8, &format!("((_ extract 7 0) {q16})"));
                    let t = smt.fresh("idiv8trap");
                    smt.define_bool(
                        &t,
                        &format!(
                            "(and {} (or (= {} #x00) (not (= {q16} ((_ sign_extend 8) {ql})))))",
                            state.path_cond.smt(),
                            v.smt()
                        ),
                    );
                    trace.trapped = bool_or(smt, &trace.trapped, &SymBool::Sym(t));
                    let ax = smt.fresh("idiv8ax");
                    smt.define_bv(&ax, 16, &format!("(concat ((_ extract 7 0) {r16}) {ql})"));
                    state.regs[REG_AX] = Bv16::Sym(ax);
                }
                _ => unreachable!(),
            }
        }
        0xF7 => {
            let (kind, loc) = decode_modrm(smt, &state, code, &mut pc, seg_override)?;
            let v = read_rm16(smt, cfg, &mut state, &loc)?;
            match kind {
                0 | 1 => {
                    let imm = Bv16::Const(read_u16_code(code, &mut pc)?);
                    let _ = alu16_logic(smt, &mut state.flags, "bvand", &v, &imm);
                }
                2 => {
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
                        trace.mul16_log.push(Mul16Event {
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
                    if state.regs[REG_DX] == Bv16::Const(0) {
                        // Exact 16-bit fast path when DX == 0 (`0000:AX / v` == 16-bit `AX /u v`)
                        let ax_s = state.regs[REG_AX].smt();
                        let v_s = v.smt();
                        let ax = smt.fresh("q16");
                        let dx = smt.fresh("r16");
                        smt.define_bv(&ax, 16, &format!("(bvudiv {ax_s} {v_s})"));
                        smt.define_bv(&dx, 16, &format!("(bvurem {ax_s} {v_s})"));
                        let t = smt.fresh("divtrap");
                        smt.define_bool(
                            &t,
                            &format!("(and {} (= {v_s} #x0000))", state.path_cond.smt()),
                        );
                        trace.trapped = bool_or(smt, &trace.trapped, &SymBool::Sym(t));
                        state.regs[REG_AX] = Bv16::Sym(ax);
                        state.regs[REG_DX] = Bv16::Sym(dx);
                    } else {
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
                        trace.trapped = bool_or(smt, &trace.trapped, &SymBool::Sym(t));
                        let ax = smt.fresh("q16");
                        let dx = smt.fresh("r16");
                        smt.define_bv(&ax, 16, &format!("((_ extract 15 0) {q32})"));
                        smt.define_bv(&dx, 16, &format!("((_ extract 15 0) {r32})"));
                        state.regs[REG_AX] = Bv16::Sym(ax);
                        state.regs[REG_DX] = Bv16::Sym(dx);
                    }
                }
                7 => {
                    let is_exact_cwd = state.cwd_pair.as_ref().is_some_and(|(ca, cd)| {
                        ca == &state.regs[REG_AX] && cd == &state.regs[REG_DX]
                    });
                    if is_exact_cwd {
                        // Self-validated `CWD` (`DX:AX == sign_extend(16, AX)`): proved 100%
                        // bit-identical to 16-bit `(bvsdiv AX v)` / `(bvsrem AX v)`!
                        let ax_s = state.regs[REG_AX].smt();
                        let v_s = v.smt();
                        let ax = smt.fresh("iq16");
                        let dx = smt.fresh("ir16");
                        smt.define_bv(&ax, 16, &format!("(bvsdiv {ax_s} {v_s})"));
                        smt.define_bv(&dx, 16, &format!("(bvsrem {ax_s} {v_s})"));
                        let t = smt.fresh("idivtrap");
                        smt.define_bool(
                            &t,
                            &format!(
                                "(and {} (or (= {v_s} #x0000) (and (= {ax_s} #x8000) (= {v_s} #xffff))))",
                                state.path_cond.smt()
                            ),
                        );
                        trace.trapped = bool_or(smt, &trace.trapped, &SymBool::Sym(t));
                        state.regs[REG_AX] = Bv16::Sym(ax);
                        state.regs[REG_DX] = Bv16::Sym(dx);
                    } else {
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
                        trace.trapped = bool_or(smt, &trace.trapped, &SymBool::Sym(t));
                        state.regs[REG_AX] = Bv16::Sym(ax);
                        state.regs[REG_DX] = Bv16::Sym(dx);
                    }
                }
                _ => unreachable!(),
            }
        }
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
                2 => {
                    state.push16(smt, &Bv16::Const(pc as u16));
                    call_stack.push(pc);
                    return dispatch_indirect_jump(
                        smt,
                        cfg,
                        state,
                        call_stack,
                        v,
                        &mut trace.trapped,
                        start_pc,
                    );
                }
                4 => {
                    return dispatch_indirect_jump(
                        smt,
                        cfg,
                        state,
                        call_stack,
                        v,
                        &mut trace.trapped,
                        start_pc,
                    );
                }
                6 => {
                    state.push16(smt, &v);
                }
                _ => return Err(format!("unsupported FF /{kind} at 0x{start_pc:04x}")),
            }
        }
        _ => {
            return Err(format!(
                "unimplemented 8086 opcode 0x{op:02x} at offset 0x{start_pc:04x}"
            ));
        }
    }

    Ok(StepOutcome::Next {
        pc,
        call_stack,
        state,
    })
}

type WorkKey = (Reverse<usize>, Vec<usize>, usize, usize, usize);

fn static_insn_edges(
    isa: Isa,
    cfg: &ExecConfig<'_>,
    start_pc: usize,
) -> Option<(Vec<usize>, Vec<usize>)> {
    let code = cfg.code;
    if start_pc >= code.len() {
        return None;
    }
    let mut pc = start_pc;
    let mut op_size_32 = false;
    let op = loop {
        let b = *code.get(pc)?;
        pc += 1;
        match b {
            0x26 | 0x2E | 0x36 | 0x3E | 0xF0 | 0xF2 | 0xF3 => continue,
            0x66 if isa >= Isa::I386 => {
                op_size_32 = true;
                continue;
            }
            _ => break b,
        }
    };
    let imm_w = if op_size_32 { 4 } else { 2 };
    let skip_modrm = |pc: &mut usize| -> Option<u8> {
        let modrm = *code.get(*pc)?;
        *pc += 1;
        let md = (modrm >> 6) & 3;
        let reg = (modrm >> 3) & 7;
        let rm = modrm & 7;
        match md {
            0 if rm == 6 => *pc = pc.checked_add(2)?,
            1 => *pc = pc.checked_add(1)?,
            2 => *pc = pc.checked_add(2)?,
            _ => {}
        }
        if *pc > code.len() { None } else { Some(reg) }
    };

    match op {
        0x70..=0x7F | 0xE0..=0xE3 => {
            let disp = (*code.get(pc)? as i8) as i16 as u16;
            pc += 1;
            let target = (pc as u16).wrapping_add(disp) as usize;
            Some((vec![pc, target], Vec::new()))
        }
        0xEB => {
            let disp = (*code.get(pc)? as i8) as i16 as u16;
            pc += 1;
            let target = (pc as u16).wrapping_add(disp) as usize;
            Some((vec![target], Vec::new()))
        }
        0xE9 => {
            let lo = *code.get(pc)?;
            let hi = *code.get(pc + 1)?;
            pc += 2;
            let disp = u16::from_le_bytes([lo, hi]);
            let target = (pc as u16).wrapping_add(disp) as usize;
            Some((vec![target], Vec::new()))
        }
        0xE8 => {
            let lo = *code.get(pc)?;
            let hi = *code.get(pc + 1)?;
            pc += 2;
            let disp = u16::from_le_bytes([lo, hi]);
            let callee = (pc as u16).wrapping_add(disp) as usize;
            Some((vec![pc], vec![callee]))
        }
        0x9A => {
            let reloc_pos = pc;
            let off = u16::from_le_bytes([*code.get(pc)?, *code.get(pc + 1)?]);
            let seg = u16::from_le_bytes([*code.get(pc + 2)?, *code.get(pc + 3)?]);
            pc += 4;
            if let Some(sym) = cfg.far_calls.get(&reloc_pos)
                && is_diverging_abort_symbol(sym)
            {
                return Some((Vec::new(), Vec::new()));
            }
            if seg == cfg.code_seg && (off as usize) < code.len() {
                Some((vec![pc], vec![off as usize]))
            } else {
                Some((vec![pc], Vec::new()))
            }
        }
        0xEA => {
            let off = u16::from_le_bytes([*code.get(pc)?, *code.get(pc + 1)?]);
            let seg = u16::from_le_bytes([*code.get(pc + 2)?, *code.get(pc + 3)?]);
            if seg == cfg.code_seg && (off as usize) < code.len() {
                Some((vec![off as usize], Vec::new()))
            } else {
                Some((Vec::new(), Vec::new()))
            }
        }
        0xC2 | 0xCA => Some((Vec::new(), Vec::new())),
        0xC3 | 0xCB | 0xCF | 0xF4 => Some((Vec::new(), Vec::new())),
        0xFF => {
            let reg = skip_modrm(&mut pc)?;
            let ind: Vec<usize> = cfg
                .known_indirect_targets
                .iter()
                .map(|&t| t as usize)
                .collect();
            match reg {
                2 => Some((vec![pc], ind)),
                4 => Some((ind, Vec::new())),
                _ => Some((vec![pc], Vec::new())),
            }
        }
        0x00..=0x3B if (op & 7) <= 3 => {
            skip_modrm(&mut pc)?;
            Some((vec![pc], Vec::new()))
        }
        0x04..=0x3D if (op & 7) == 4 => Some((vec![pc + 1], Vec::new())),
        0x04..=0x3D if (op & 7) == 5 => Some((vec![pc + imm_w], Vec::new())),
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
        | 0xCC
        | 0xCE
        | 0xD7
        | 0xEC..=0xEF
        | 0xF5
        | 0xF8..=0xFD => Some((vec![pc], Vec::new())),
        0xA8 | 0xB0..=0xB7 | 0xCD | 0xD4 | 0xD5 | 0xE4..=0xE7 => Some((vec![pc + 1], Vec::new())),
        0x80 | 0x82 | 0x83 | 0xC6 => {
            skip_modrm(&mut pc)?;
            Some((vec![pc + 1], Vec::new()))
        }
        0x0F if isa >= Isa::I386 => {
            let sub = *code.get(pc)?;
            pc += 1;
            match sub {
                0x80..=0x8F => {
                    let lo = *code.get(pc)?;
                    let hi = *code.get(pc + 1)?;
                    pc += 2;
                    let disp = u16::from_le_bytes([lo, hi]);
                    let target = (pc as u16).wrapping_add(disp) as usize;
                    Some((vec![pc, target], Vec::new()))
                }
                0x90..=0x9F | 0xA5 | 0xAD | 0xAF | 0xB6 | 0xB7 | 0xBE | 0xBF => {
                    skip_modrm(&mut pc)?;
                    Some((vec![pc], Vec::new()))
                }
                0xA4 | 0xAC => {
                    skip_modrm(&mut pc)?;
                    Some((vec![pc + 1], Vec::new()))
                }
                _ => None,
            }
        }
        0x69 if isa >= Isa::I186 => {
            skip_modrm(&mut pc)?;
            Some((vec![pc + imm_w], Vec::new()))
        }
        0x68 if isa >= Isa::I186 => Some((vec![pc + imm_w], Vec::new())),
        0x6A if isa >= Isa::I186 => Some((vec![pc + 1], Vec::new())),
        0x6B if isa >= Isa::I186 => {
            skip_modrm(&mut pc)?;
            Some((vec![pc + 1], Vec::new()))
        }
        0xC0 | 0xC1 if isa >= Isa::I186 => {
            skip_modrm(&mut pc)?;
            Some((vec![pc + 1], Vec::new()))
        }
        0xC8 if isa >= Isa::I186 => Some((vec![pc + 3], Vec::new())),
        0xC9 if isa >= Isa::I186 => Some((vec![pc], Vec::new())),
        0x81 | 0xC7 => {
            skip_modrm(&mut pc)?;
            Some((vec![pc + imm_w], Vec::new()))
        }
        0x84..=0x8F | 0xC4 | 0xC5 | 0xD0..=0xD3 | 0xD8..=0xDF | 0xFE => {
            skip_modrm(&mut pc)?;
            Some((vec![pc], Vec::new()))
        }
        0xA0..=0xA3 => Some((vec![pc + 2], Vec::new())),
        0xA9 | 0xB8..=0xBF => Some((vec![pc + imm_w], Vec::new())),
        0xF6 => {
            let reg = skip_modrm(&mut pc)?;
            Some((vec![if reg <= 1 { pc + 1 } else { pc }], Vec::new()))
        }
        0xF7 => {
            let reg = skip_modrm(&mut pc)?;
            Some((vec![if reg <= 1 { pc + imm_w } else { pc }], Vec::new()))
        }
        _ => None,
    }
}

/// Compute static Reverse Post-Order (`rpo_rank`) and DFS grey-ancestor `true_backedges`
/// across `cfg.entry_pc` and all reachable intra-segment callees / indirect trampolines.
///
/// Guarantees that out-of-line forward basic blocks (`to_pc < from_pc` in raw byte layout)
/// merge cleanly at diamond join points BEFORE the join block executes, and ONLY genuine
/// CFG loop backedges advance `epoch`!
fn compute_cfg_rpo(
    isa: Isa,
    cfg: &ExecConfig<'_>,
) -> (BTreeMap<usize, usize>, BTreeSet<(usize, usize)>) {
    let mut color: BTreeMap<usize, u8> = BTreeMap::new();
    let mut postorder: Vec<usize> = Vec::new();
    let mut true_backedges: BTreeSet<(usize, usize)> = BTreeSet::new();
    let mut roots: Vec<usize> = vec![cfg.entry_pc];
    for &t in &cfg.known_indirect_targets {
        roots.push(t as usize);
    }

    let mut root_idx = 0usize;
    while root_idx < roots.len() {
        let root = roots[root_idx];
        root_idx += 1;
        if root >= cfg.code.len() || cfg.abort_pcs.contains(&root) || color.contains_key(&root) {
            continue;
        }
        let mut stack: Vec<(usize, Vec<usize>, usize)> = Vec::new();
        color.insert(root, 1);
        let (succs0, callees0) = static_insn_edges(isa, cfg, root).unwrap_or_default();
        for c in callees0 {
            roots.push(c);
        }
        stack.push((root, succs0, 0));

        while let Some((u, succs, idx)) = stack.last_mut() {
            let u_pc = *u;
            if *idx < succs.len() {
                let v = succs[*idx];
                *idx += 1;
                if v >= cfg.code.len() || cfg.abort_pcs.contains(&v) {
                    continue;
                }
                match color.get(&v) {
                    Some(&1) => {
                        true_backedges.insert((u_pc, v));
                    }
                    Some(_) => {}
                    None => {
                        color.insert(v, 1);
                        let (v_succs, v_callees) =
                            static_insn_edges(isa, cfg, v).unwrap_or_default();
                        for c in v_callees {
                            roots.push(c);
                        }
                        stack.push((v, v_succs, 0));
                    }
                }
            } else {
                color.insert(u_pc, 2);
                postorder.push(u_pc);
                stack.pop();
            }
        }
    }

    let mut rpo_rank = BTreeMap::new();
    for (rank, &pc) in postorder.iter().rev().enumerate() {
        rpo_rank.insert(pc, rank);
    }
    (rpo_rank, true_backedges)
}

/// Symbolically execute an 8086 routine from `cfg.entry_pc` using call-stack-, loop-epoch-, and
/// static-RPO-aware path merging until every execution path reaches top-level `RETF`/`RET` or aborts.
pub fn execute_function(
    smt: &mut SmtBuilder,
    cfg: &ExecConfig<'_>,
    initial: CpuState,
) -> Result<ExecSummary, String> {
    let isa = Isa::try_from(cfg.cpu_tier)?;
    let (rpo_rank, true_backedges) = compute_cfg_rpo(isa, cfg);
    let rpo_of = |pc: usize| -> usize { rpo_rank.get(&pc).copied().unwrap_or(0x4000_0000 + pc) };
    let mut pending: BTreeMap<WorkKey, CpuState> = BTreeMap::new();
    pending.insert(
        (
            Reverse(0),
            Vec::new(),
            0,
            rpo_of(cfg.entry_pc),
            cfg.entry_pc,
        ),
        initial,
    );

    let mut returned: Option<CpuState> = None;
    let mut ret_addr_popped: Option<(Bv16, Bv16)> = None;
    let mut aborted = SymBool::Const(false);
    let mut unroll_overflow = SymBool::Const(false);
    let mut trace = StepTrace {
        trapped: SymBool::Const(false),
        mul16_log: Vec::new(),
        x87_wait_on_absent_hw: SymBool::Const(false),
        x87_unmasked_exception_possible: SymBool::Const(false),
        x87_insns_executed: 0,
    };
    let mut saw_symbolic_addr = false;
    let mut backedge_counts: BTreeMap<(Vec<usize>, usize, usize), usize> = BTreeMap::new();
    let mut steps_executed = 0usize;

    let mut enqueue = |smt: &mut SmtBuilder,
                       map: &mut BTreeMap<WorkKey, CpuState>,
                       from_stack: &[usize],
                       from_epoch: usize,
                       from_pc: usize,
                       to_stack: Vec<usize>,
                       to_pc: usize,
                       st: CpuState| {
        let is_backedge =
            from_stack == to_stack.as_slice() && true_backedges.contains(&(from_pc, to_pc));
        if let Some(limit) = cfg.max_backedge_visits
            && is_backedge
        {
            let cnt = backedge_counts
                .entry((to_stack.clone(), from_pc, to_pc))
                .or_insert(0);
            if *cnt >= limit {
                unroll_overflow = bool_or(smt, &unroll_overflow, &st.path_cond);
                return;
            }
            *cnt += 1;
        }
        let to_epoch = if is_backedge {
            from_epoch + 1
        } else if to_stack.len() != from_stack.len() {
            0
        } else {
            from_epoch
        };
        let key = (
            Reverse(to_stack.len()),
            to_stack,
            to_epoch,
            rpo_of(to_pc),
            to_pc,
        );
        if let Some(existing) = map.remove(&key) {
            let merged = merge_states(smt, existing, st);
            map.insert(key, merged);
        } else {
            map.insert(key, st);
        }
    };

    while let Some(first_key) = pending.keys().next().cloned() {
        let state = pending.remove(&first_key).unwrap();
        saw_symbolic_addr |= state.mem.saw_symbolic_addr;
        let (_, call_stack, epoch, _, pc) = first_key;
        if cfg.abort_pcs.contains(&pc) {
            aborted = bool_or(smt, &aborted, &state.path_cond);
            continue;
        }
        steps_executed += 1;
        if steps_executed > cfg.max_steps {
            return Err(format!(
                "symbolic execution exceeded max_steps ({}) at pc=0x{pc:04x}",
                cfg.max_steps
            ));
        }

        match step_one(isa, smt, cfg, state, call_stack.clone(), pc, &mut trace)? {
            StepOutcome::Next {
                pc: next_pc,
                call_stack: next_stack,
                state: next_state,
            } => {
                enqueue(
                    smt,
                    &mut pending,
                    &call_stack,
                    epoch,
                    pc,
                    next_stack,
                    next_pc,
                    next_state,
                );
            }
            StepOutcome::Branches(targets) => {
                for (t_pc, t_stack, t_state) in targets {
                    if let Some(prune_solver) = cfg.prune_infeasible_branches
                        && let SymBool::Sym(ref c) = t_state.path_cond
                    {
                        let check_smt = format!("{}(assert {c})\n", smt.as_str());
                        if is_unsat_quiet(&check_smt, prune_solver, 5_000)? {
                            continue;
                        }
                    }
                    enqueue(
                        smt,
                        &mut pending,
                        &call_stack,
                        epoch,
                        pc,
                        t_stack,
                        t_pc,
                        t_state,
                    );
                }
            }
            StepOutcome::Returned {
                state: st,
                popped_addr,
            } => {
                saw_symbolic_addr |= st.mem.saw_symbolic_addr;
                if let Some((ip, cs)) = popped_addr {
                    ret_addr_popped = match ret_addr_popped {
                        None => Some((ip, cs)),
                        Some((prev_ip, prev_cs)) => {
                            let pick_cur = st.path_cond.clone();
                            Some((
                                bv16_ite(smt, &pick_cur, &ip, &prev_ip),
                                bv16_ite(smt, &pick_cur, &cs, &prev_cs),
                            ))
                        }
                    };
                }
                returned = match returned {
                    None => Some(st),
                    Some(prev) => Some(merge_states(smt, st, prev)),
                };
            }
            StepOutcome::Aborted(cond) => {
                aborted = bool_or(smt, &aborted, &cond);
            }
        }
    }

    Ok(ExecSummary {
        returned,
        ret_addr_popped,
        aborted,
        trapped: trace.trapped,
        unroll_overflow,
        x87_wait_on_absent_hw: trace.x87_wait_on_absent_hw,
        x87_unmasked_exception_possible: trace.x87_unmasked_exception_possible,
        x87_insns_executed: trace.x87_insns_executed,
        mul16_log: trace.mul16_log,
        saw_symbolic_addr,
        steps_executed,
    })
}

/// Pure-8086 (+ optional 8087 `ESC`) opcode whitelist audit: decodes an entire instruction
/// stream from `0..code.len()` and rejects any 186/286/386+ opcodes or prefixes.
pub fn audit_pure_8086_stream(code: &[u8]) -> Result<usize, String> {
    audit_8086_stream_inner(code, true)
}

/// Bare-8086 (strictly NO 8087 `0x9B` `FWAIT` or `0xD8..=0xDF` `ESC`) opcode whitelist audit,
/// used to verify `--no-x87` (`RUST16_X87=0`) and standalone firmware builds.
pub fn audit_bare_8086_no_x87_stream(code: &[u8]) -> Result<usize, String> {
    audit_8086_stream_inner(code, false)
}

fn audit_8086_stream_inner(code: &[u8], allow_8087_esc: bool) -> Result<usize, String> {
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
            0x9B | 0xD8..=0xDF if !allow_8087_esc => {
                return Err(format!(
                    "8087 FPU opcode 0x{op:02x} at 0x{start:04x} forbidden in --no-x87 mode"
                ));
            }
            _ => {}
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
            0x84..=0x8F | 0xC4 | 0xC5 | 0xD0..=0xD3 | 0xD8..=0xDF | 0xFE | 0xFF => {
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
        count += 1;
    }
    Ok(count)
}
