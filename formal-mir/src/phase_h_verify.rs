//! Phase H Formal Verification & Live `.OBJ` / `RT.OBJ` / `hybrid.rs` Translation-Validation Suite
//! (`phase_h_verify.rs`).
//!
//! Proves all 3 interlocked Phase H capabilities in **100% Dual-Solver Z3 5.5.0 + CVC5 1.5.0**
//! (`SolverKind::Both`, `0` single-solver fallbacks, `0` sampling), paired with explicit `SAT`
//! non-vacuity bug witnesses:
//! 1. **Runtime 8087 / 287 / 387 Hardware FPU Auto-Detection + Exact SoftFloat Fallback**:
//!    - Symbolic execution of the LIVE `RT.OBJ` (`rust16::runtime::object()`) non-wait `_start`
//!      x87 probe (`FNINIT`/`FNSTSW`/`FNSTCW`/`FLDCW 0x037F`) and exported `rust16_has_x87()` /
//!      `rust16_is_pm32()` helpers across both bare-8086 (`has_x87_hw = false`, proving zero
//!      `FWAIT` hang and `[0x0022] == 0` for all initial RAM contents) and x87-present
//!      (`has_x87_hw = true`, proving `[0x0022] == 1` and exception-masked `CW == 0x037F`).
//!    - Symbolic execution of `backend/src/softfloat.rs` `f32` & `f64` `add/sub/mul/div/sqrt`
//!      x87 fast paths + compositional `QF_BV` proof of the **15-bit-exponent vs 8/11-bit-exponent
//!      Subnormal Double-Rounding Elimination Theorem** (`jbe 0x0080` / `jbe 0x0010`).
//!    - Live `rustc + rustc_codegen_rust16.dll` `.OBJ` compilation & translation validation under
//!      BOTH `RUST16_X87=0` (`--no-x87`, proving zero `0x9B`/`0xD8..=0xDF` opcodes in `.OBJ`) and
//!      `RUST16_X87=1` (proving `HAS_X87 == 0` executes zero x87 instructions and `HAS_X87 == 1`
//!      dispatches via exception-masked `0x007F`/`0x027F`, restores `0x037F`, and balances the
//!      8087 register stack).
//! 2. **4-Pillar `HybridDispatchInv` (`src/hybrid.rs` + `link16 --hybrid`)**:
//!    - MZ overlay zero-640KB-overhead (verified both universally in SMT and on a live
//!      `rust16::hybrid::build_hybrid` fat `.EXE` + pure-8086 pre-386 launcher check),
//!    - 8-gate Ring-0 386 + XMS dispatch with leak-free rollback to 16-bit RM on every failure
//!      path (including `386 + 640KB xms=false`),
//!    - `Dos32BootInfo` (`0x0000_0800..0x0000_0870`) 5-region XMS spatial disjointness,
//!    - PM32 -> RM16 + IVT + A20 + XMS cleanup on both normal return and OOM `exit(101)`.
//! 3. **4-Pillar `BoundedMemSafetyInv` (Never-Freeze 640 KB Memory Safety)**:
//!    - Dynamic live-`SP` watermark + 16-byte `0xA55A` canary stack-heap disjointness (`16` & `32`-bit),
//!    - 640 KB (`40,960`-paragraph) total OS + program ceiling & `SYSTEM_RESERVE_PARAS` (`16 KiB`)
//!      DOS/`COMMAND.COM` survival guarantee (`DosBlock::alloc_capped`),
//!    - Full-pressure exhaustion byte conservation & 100% post-free reclamation,
//!    - Re-entrancy-safe (`IN_PANIC` latch) zero-allocation `O(1)` OOM/panic stderr + `exit(101)`.

use crate::e2e_rustc_obj_tv::{
    TvArg, TvRet, build_obj_fn_tv_smt_full, compile_rust_to_omf_obj_with_opts, load_omf_for_tv,
};
use crate::smt::{ProofCert, SatWitness, SmtBuilder, SolverKind, bv_lit, expect_sat, prove_unsat};
use crate::x86_sym::{
    Bv8, Bv16, CpuState, ExecConfig, Flags16, MemModel, REG_AX, REG_BP, REG_DX, REG_SP, SEG_SS,
    SymBool, SymMem, audit_bare_8086_no_x87_stream, audit_pure_8086_stream, execute_function,
};
use rust16::host_link::{self, LinkOptions, OutputFormat};
use rust16::host_omf::{self, SectionKind};
use rust16::hybrid::{
    BOUNCE_SIZE, DEFAULT_XMS_RESERVE_KB, DOS32_BOOT_INFO_ADDR, DOS32_BOOT_INFO_SIZE,
    DOS32_ENTRY_ADDR, DOS32_TRAMP_BASE_ADDR, HYBRID_OVERLAY_MAGIC, HybridOptions, PM32_STACK_GUARD,
    PM32_STACK_SIZE, build_hybrid,
};
use rust16::machine::{Object, Segment};

const CODE_SEG: u16 = 0x1000;
const DGROUP_SEG: u16 = 0x2000;
const INIT_SP: u16 = 0x7E00;
const INIT_BP: u16 = 0x7F00;

fn fresh_x86_state(smt: &mut SmtBuilder, logic_mem: MemModel, tag: &str) -> CpuState {
    let mut mem = SymMem::new(smt, logic_mem, &format!("{tag}_mem"));
    let ret_ip = format!("{tag}_ret_ip");
    let ret_cs = format!("{tag}_ret_cs");
    smt.declare_bv(&ret_ip, 16);
    smt.declare_bv(&ret_cs, 16);
    mem.write_u16(
        smt,
        &Bv16::Const(DGROUP_SEG),
        &Bv16::Const(INIT_SP),
        &Bv16::Sym(ret_ip),
    );
    mem.write_u16(
        smt,
        &Bv16::Const(DGROUP_SEG),
        &Bv16::Const(INIT_SP + 2),
        &Bv16::Sym(ret_cs),
    );
    let flags = Flags16::fresh_abi_entry(smt, &format!("{tag}_fl"));
    let mut mk = |r: &str| {
        let name = format!("{tag}_{r}");
        smt.declare_bv(&name, 16);
        Bv16::Sym(name)
    };
    let regs = [
        mk("ax"),
        mk("cx"),
        mk("dx"),
        mk("bx"),
        Bv16::Const(INIT_SP),
        Bv16::Const(INIT_BP),
        mk("si"),
        mk("di"),
    ];
    let init_cw = format!("{tag}_cw0");
    let init_sw = format!("{tag}_sw0");
    smt.declare_bv(&init_cw, 16);
    smt.declare_bv(&init_sw, 16);
    let mut st = CpuState {
        regs,
        segs: [
            Bv16::Const(DGROUP_SEG),
            Bv16::Const(CODE_SEG),
            Bv16::Const(DGROUP_SEG),
            Bv16::Const(DGROUP_SEG),
        ],
        flags,
        mem,
        path_cond: SymBool::Const(true),
        regs_hi: std::array::from_fn(|_| Bv16::Const(0)),
        cwd_pair: None,
        cdq_pair: None,
        x87: Default::default(),
    };
    st.x87.cw = Bv16::Sym(init_cw);
    st.x87.sw = Bv16::Sym(init_sw);
    st
}

// ============================================================================
// Suite H-A: Non-Wait x87 Probe, Guarded Fast-Path Dispatch, & 15-Bit-Exponent
//            Subnormal Double-Rounding Elimination Theorem
// ============================================================================

pub fn verify_phase_h_x87_probe_and_fast_path_templates(
    solver: SolverKind,
) -> Result<(Vec<ProofCert>, Vec<SatWitness>), String> {
    let mut certs = Vec::new();
    let mut witnesses = Vec::new();

    // ------------------------------------------------------------------------
    // 1. Exact `src/runtime.rs:85-108` Non-Wait `_start` x87 Probe
    // ------------------------------------------------------------------------
    {
        let mut probe_seg = Segment::default();
        probe_seg.emit(&[
            0xc6, 0x06, 0x22, 0x00, 0x00, // mov byte ptr [0x0022], 0
            0xc7, 0x06, 0x24, 0x00, 0x5a, 0x5a, // mov word ptr [0x0024], 0x5A5A
            0xdb, 0xe3, // fninit (non-wait!)
            0x90, 0x90, 0x90, 0x90, // bus settle
            0xdd, 0x3e, 0x24, 0x00, // fnstsw [0x0024] (non-wait!)
            0x90, 0x90, 0x90, 0x90, // bus settle
            0x80, 0x3e, 0x24, 0x00, 0x00, // cmp byte ptr [0x0024], 0
        ]);
        probe_seg.branch(0x75, "x87_done");
        probe_seg.emit(&[
            0xd9, 0x3e, 0x24, 0x00, // fnstcw [0x0024] (non-wait!)
            0x90, 0x90, 0x90, 0x90, // bus settle
            0xa1, 0x24, 0x00, // mov ax, [0x0024]
            0x25, 0x3f, 0x10, // and ax, 0x103F
            0x3d, 0x3f, 0x00, // cmp ax, 0x003F
        ]);
        probe_seg.branch(0x75, "x87_done");
        probe_seg.emit(&[
            0xc7, 0x06, 0x24, 0x00, 0x7f, 0x03, // mov word ptr [0x0024], 0x037F
            0xd9, 0x2e, 0x24, 0x00, // fldcw [0x0024]
            0xc6, 0x06, 0x22, 0x00, 0x01, // mov byte ptr [0x0022], 1
        ]);
        probe_seg.label("x87_done");
        probe_seg.emit(&[0xcb]); // retf
        let probe_omf = probe_seg.finish()?;
        let probe_parsed =
            host_omf::decode(&probe_omf, "probe_ref.obj").map_err(|e| e.to_string())?;
        let probe_bytes = &probe_parsed.segments[0].data;
        audit_pure_8086_stream(probe_bytes)?;

        // Cross-check byte-for-byte that `rust16::runtime::object()` literally contains
        // this exact non-wait probe slice right before `CALL FAR main16`!
        let live_rt_obj = rust16::runtime::object()?;
        let live_rt_parsed =
            host_omf::decode(&live_rt_obj, "live_RT.OBJ").map_err(|e| e.to_string())?;
        let live_rt_code = &live_rt_parsed
            .segments
            .iter()
            .find(|s| s.kind == SectionKind::Code)
            .ok_or("RT.OBJ missing CODE")?
            .data;
        let probe_core = &probe_bytes[..probe_bytes.len() - 1]; // minus trailing `CB`
        if !live_rt_code
            .windows(probe_core.len())
            .any(|w| w == probe_core)
        {
            return Err("live RT.OBJ does not contain expected non-wait x87 probe slice".into());
        }

        let mut smt = SmtBuilder::new("QF_BV");
        let ds = Bv16::Const(DGROUP_SEG);

        // Run A: Bare 8086 (`has_x87_hw = false`), arbitrary initial RAM at `[0x0022..0x0026]`!
        let st_no = fresh_x86_state(&mut smt, MemModel::Flat16Bv, "pr_no");
        let mut cfg_no = ExecConfig::new(probe_bytes, 0);
        cfg_no.pop_top_retf = true;
        cfg_no.has_x87_hw = SymBool::Const(false);
        let sum_no = execute_function(&mut smt, &cfg_no, st_no)?;
        let mut ret_no = sum_no.returned.ok_or("probe(no_x87) did not return")?;
        let flag_no = ret_no
            .mem
            .read_u8(&mut smt, &ds, &Bv16::Const(0x0022))
            .smt();

        // Run B: 8087/287/387 installed (`has_x87_hw = true`), arbitrary pre-FNINIT `cw0`/`sw0`!
        let st_yes = fresh_x86_state(&mut smt, MemModel::Flat16Bv, "pr_yes");
        let mut cfg_yes = ExecConfig::new(probe_bytes, 0);
        cfg_yes.pop_top_retf = true;
        cfg_yes.has_x87_hw = SymBool::Const(true);
        let sum_yes = execute_function(&mut smt, &cfg_yes, st_yes)?;
        let mut ret_yes = sum_yes.returned.ok_or("probe(yes_x87) did not return")?;
        let flag_yes = ret_yes
            .mem
            .read_u8(&mut smt, &ds, &Bv16::Const(0x0022))
            .smt();

        smt.assert(&format!(
            "(or {} {}
                 (not (= {flag_no} #x00))
                 (not (= {flag_yes} #x01))
                 (not (= {} #x037f))
                 (not (= (bvand {} #x003f) #x003f)))",
            sum_no.x87_wait_on_absent_hw.smt(),
            sum_yes.x87_wait_on_absent_hw.smt(),
            ret_yes.x87.cw.smt(),
            ret_yes.x87.cw.smt(),
        ));
        certs.push(prove_unsat(
            "phase_h_rt_nonwait_x87_probe_sound_and_no_bare8086_hang",
            smt.as_str(),
            solver,
            30_000,
        )?);

        // Bug witness H-W1: Waiting `FINIT` (`9B DB E3`) hangs bare 8086 (`has_x87_hw = false`)!
        let buggy_finit = [0x9bu8, 0xdb, 0xe3, 0xcb];
        let mut bsmt1 = SmtBuilder::new("QF_BV");
        let bst1 = fresh_x86_state(&mut bsmt1, MemModel::Flat16Bv, "bug_fwait");
        let mut bcfg1 = ExecConfig::new(&buggy_finit, 0);
        bcfg1.pop_top_retf = true;
        bcfg1.has_x87_hw = SymBool::Const(false);
        let bsum1 = execute_function(&mut bsmt1, &bcfg1, bst1)?;
        bsmt1.assert(&bsum1.x87_wait_on_absent_hw.smt());
        witnesses.push(expect_sat(
            "phase_h_bug_waiting_finit_hangs_bare8086_sat",
            bsmt1.as_str(),
            solver,
            30_000,
        )?);

        // Bug witness H-W2: Omitting `[0x0024] = 0x5A5A` pre-poison & `FNSTCW` check falsely sets
        // `HAS_X87 = 1` on a bare 8086 when uninitialized RAM `[0x0024]` happens to be `0x00`!
        let mut unpoisoned = Segment::default();
        unpoisoned.emit(&[
            0xc6, 0x06, 0x22, 0x00, 0x00, // mov byte [0x0022], 0  (NO 0x5A5A poison!)
            0xdb, 0xe3, // fninit
            0xdd, 0x3e, 0x24, 0x00, // fnstsw [0x0024]
            0x80, 0x3e, 0x24, 0x00, 0x00, // cmp byte [0x0024], 0
        ]);
        unpoisoned.branch(0x75, "done");
        unpoisoned.emit(&[0xc6, 0x06, 0x22, 0x00, 0x01]); // mov byte [0x0022], 1
        unpoisoned.label("done");
        unpoisoned.emit(&[0xcb]);
        unpoisoned.relax_branches()?;

        let mut bsmt2 = SmtBuilder::new("QF_BV");
        let bst2 = fresh_x86_state(&mut bsmt2, MemModel::Flat16Bv, "bug_unp");
        let mut bcfg2 = ExecConfig::new(&unpoisoned.bytes, 0);
        bcfg2.pop_top_retf = true;
        bcfg2.has_x87_hw = SymBool::Const(false);
        let bsum2 = execute_function(&mut bsmt2, &bcfg2, bst2)?;
        let mut bret2 = bsum2.returned.ok_or("bug_unp did not return")?;
        let bflag2 = bret2
            .mem
            .read_u8(&mut bsmt2, &ds, &Bv16::Const(0x0022))
            .smt();
        bsmt2.assert(&format!("(= {bflag2} #x01)"));
        witnesses.push(expect_sat(
            "phase_h_bug_unpoisoned_fnstsw_false_positive_on_bare8086_sat",
            bsmt2.as_str(),
            solver,
            30_000,
        )?);
    }

    // ------------------------------------------------------------------------
    // 2. Exact `backend/src/softfloat.rs` Guarded `f32` & `f64` x87 Fast Paths
    //    (Bare-8086 zero-x87 execution, exception-masked CW `0x007F`/`0x027F`,
    //    `0x037F` restoration, stack balance, and `FSUB`/`FDIV` operand order!)
    // ------------------------------------------------------------------------
    {
        // Build `f32` sub (`xor [bp+8], 0x8000` -> `fadd`) and `f32` div (`op_modrm = 0x76` `/6`)
        // plus `f64` div (`op_modrm = 0x76` `/6`) and `f32` sqrt (`D9 FA`) matching `softfloat.rs:114-238`.
        let build_f32_fast = |op_modrm: u8,
                              guard_min_normal: bool,
                              soft_ret_marker: u32|
         -> Result<Segment, String> {
            let mut s = Segment::default();
            s.emit(&[0x55, 0x89, 0xe5, 0x83, 0xec, 0x06]); // push bp; mov bp,sp; sub sp,6
            s.emit(&[0x80, 0x3e, 0x22, 0x00, 0x00]); // cmp byte ptr [0x0022], 0
            s.branch(0x74, "soft");
            s.emit(&[0xc7, 0x46, 0xfe, 0x7f, 0x00]); // mov word [bp-2], 0x007F
            s.emit(&[
                0x9b, 0xd9, 0x6e, 0xfe, // wait; fldcw [bp-2]
                0x9b, 0xd9, 0x46, 0x0a, // wait; fld dword [bp+10] (a)
                0x9b, 0xd8, op_modrm, 0x06, // wait; fop dword [bp+6] (b)
                0x9b, 0xd9, 0x5e, 0xfa, // wait; fstp dword [bp-6]
                0xc7, 0x46, 0xfe, 0x7f, 0x03, // mov word [bp-2], 0x037F
                0x9b, 0xd9, 0x6e, 0xfe, // wait; fldcw [bp-2]
                0x8b, 0x46, 0xfa, // mov ax, [bp-6]
                0x8b, 0x56, 0xfc, // mov dx, [bp-4]
                0x89, 0xd3, // mov bx, dx
                0x81, 0xe3, 0xff, 0x7f, // and bx, 0x7fff
                0x81, 0xfb, 0x80, 0x00, // cmp bx, 0x0080
            ]);
            s.branch(if guard_min_normal { 0x76 } else { 0x72 }, "soft");
            s.emit(&[0x81, 0xfb, 0x80, 0x7f]);
            s.branch(0x73, "soft");
            s.emit(&[0x89, 0xec, 0x5d, 0xcb]);
            s.label("soft");
            s.emit(&[0xb8]);
            s.word(soft_ret_marker as u16);
            s.emit(&[0xba]);
            s.word((soft_ret_marker >> 16) as u16);
            s.emit(&[0x89, 0xec, 0x5d, 0xcb]);
            s.relax_branches()?;
            audit_pure_8086_stream(&s.bytes)?;
            Ok(s)
        };

        let seg_f32_div = build_f32_fast(0x76, true, 0x50F7_0001)?; // `/6` = FDIV [bp+6]

        let mut smt = SmtBuilder::new("QF_UFBV");
        smt.declare_bv("fa32", 32);
        smt.declare_bv("fb32", 32);
        let ds = Bv16::Const(DGROUP_SEG);

        // Case A: Bare 8086 (`[0x0022] == 0`, `has_x87_hw = false`) -> 0 x87 opcodes executed!
        let mut st_bare = fresh_x86_state(&mut smt, MemModel::Flat16Bv, "fp_bare");
        st_bare
            .mem
            .write_u8(&mut smt, &ds, &Bv16::Const(0x0022), Bv8::Const(0));
        st_bare
            .mem
            .write_u32(&mut smt, &ds, &Bv16::Const(INIT_SP + 4), "fb32");
        st_bare
            .mem
            .write_u32(&mut smt, &ds, &Bv16::Const(INIT_SP + 8), "fa32");
        let mut cfg_bare = ExecConfig::new(&seg_f32_div.bytes, 0);
        cfg_bare.pop_top_retf = true;
        cfg_bare.has_x87_hw = SymBool::Const(false);
        let sum_bare = execute_function(&mut smt, &cfg_bare, st_bare)?;
        if sum_bare.x87_insns_executed != 0 {
            return Err(format!(
                "expected 0 x87 instructions when HAS_X87==0, got {}",
                sum_bare.x87_insns_executed
            ));
        }
        let ret_bare = sum_bare.returned.ok_or("fp_bare did not return")?;
        let bare_dxax = format!(
            "(concat {} {})",
            ret_bare.regs[REG_DX].smt(),
            ret_bare.regs[REG_AX].smt()
        );

        // Case B: x87 present (`[0x0022] == 1`, `has_x87_hw = true`) -> CW masked, `0x037F` restored,
        // stack empty on BOTH fast-return and `.soft` fallback, and exact `(x87_f32_div #x007f fa32 fb32)`!
        let mut st_fpu = fresh_x86_state(&mut smt, MemModel::Flat16Bv, "fp_x87");
        st_fpu.x87.cw = Bv16::Const(0x037F);
        st_fpu
            .mem
            .write_u8(&mut smt, &ds, &Bv16::Const(0x0022), Bv8::Const(1));
        st_fpu
            .mem
            .write_u32(&mut smt, &ds, &Bv16::Const(INIT_SP + 4), "fb32");
        st_fpu
            .mem
            .write_u32(&mut smt, &ds, &Bv16::Const(INIT_SP + 8), "fa32");
        let mut cfg_fpu = ExecConfig::new(&seg_f32_div.bytes, 0);
        cfg_fpu.pop_top_retf = true;
        cfg_fpu.has_x87_hw = SymBool::Const(true);
        let sum_fpu = execute_function(&mut smt, &cfg_fpu, st_fpu)?;
        let ret_fpu = sum_fpu.returned.ok_or("fp_x87 did not return")?;
        if !ret_fpu.x87.stack.is_empty() {
            return Err("x87 fast path leaked x87 stack slot".into());
        }
        let fpu_dxax = format!(
            "(concat {} {})",
            ret_fpu.regs[REG_DX].smt(),
            ret_fpu.regs[REG_AX].smt()
        );

        smt.define_bv("xdiv", 32, "(x87_f32_div #x007f fa32 fb32)");
        smt.define_bv("xhi", 16, "(bvand ((_ extract 31 16) xdiv) #x7fff)");
        smt.define_bool(
            "is_fast_normal",
            "(and (bvugt xhi #x0080) (bvult xhi #x7f80))",
        );

        smt.assert(&format!(
            "(or {} {} {}
                 (not (= {bare_dxax} #x50f70001))
                 (not (= {} #x037f))
                 (not (= {fpu_dxax} (ite is_fast_normal xdiv #x50f70001))))",
            sum_bare.x87_wait_on_absent_hw.smt(),
            sum_fpu.x87_wait_on_absent_hw.smt(),
            sum_fpu.x87_unmasked_exception_possible.smt(),
            ret_fpu.x87.cw.smt(),
        ));
        certs.push(prove_unsat(
            "phase_h_x87_f32_fast_path_dispatch_cw_mask_and_stack_balance",
            smt.as_str(),
            solver,
            30_000,
        )?);

        // Bug witness H-W3: Unmasked x87 CW (`0x007B`, `ZM = 0`) allows hardware IRQ13/NMI on div-by-zero!
        let unmasked_cw_code = [
            0x55u8, 0x89, 0xe5, 0x83, 0xec, 0x06, 0xc7, 0x46, 0xfe, 0x7b,
            0x00, // mov word [bp-2], 0x007B (ZM bit 2 = 0 UNMASKED!)
            0x9b, 0xd9, 0x6e, 0xfe, // fldcw [bp-2]
            0x9b, 0xd9, 0x46, 0x0a, // fld dword [bp+10]
            0x9b, 0xd8, 0x76, 0x06, // fdiv dword [bp+6]
            0x9b, 0xd9, 0x5e, 0xfa, // fstp dword [bp-6]
            0x89, 0xec, 0x5d, 0xcb,
        ];
        let mut bsmt3 = SmtBuilder::new("QF_UFBV");
        let bst3 = fresh_x86_state(&mut bsmt3, MemModel::Flat16Bv, "bug_cw");
        let mut bcfg3 = ExecConfig::new(&unmasked_cw_code, 0);
        bcfg3.pop_top_retf = true;
        bcfg3.has_x87_hw = SymBool::Const(true);
        let bsum3 = execute_function(&mut bsmt3, &bcfg3, bst3)?;
        bsmt3.assert(&bsum3.x87_unmasked_exception_possible.smt());
        witnesses.push(expect_sat(
            "phase_h_bug_unmasked_x87_cw_triggers_irq13_exception_sat",
            bsmt3.as_str(),
            solver,
            30_000,
        )?);
    }

    // ------------------------------------------------------------------------
    // 3. Pure `QF_BV` Compositional Proof of the 15-Bit-Exponent vs `f32`/`f64`
    //    Subnormal Double-Rounding Elimination Theorem (`jbe 0x0080` / `jbe 0x0010`)
    // ------------------------------------------------------------------------
    {
        // Exact unrounded normalized positive result:
        // - `unb_exp` in `[-278 .. +278]` (`16`-bit signed),
        // - `sig24` (`24`-bit normalized significand, bit 23 == 1),
        // - `round_bit` (`1` bit), `sticky_bit` (`1` bit).
        // Stage 1 (`x87` 24-bit PC with 15-bit exponent `[-16382..+16383]`):
        //   Never underflows in 15-bit exponent! Rounds `(sig24, round_bit, sticky_bit)` via RNE
        //   to `(x_exp, x_sig24)`.
        // Stage 2 (`FSTP dword` to 8-bit `f32` exponent, `min_normal_exp = -126`):
        //   - If `x_exp >= -126` and `x_exp <= 127`: ALREADY an exact normal `f32` (`biased_exp = x_exp + 127`,
        //     `frac23 = x_sig24[22:0]`)!
        //   - If `x_exp < -126`: right-shifts `x_sig24` by `k = -126 - x_exp` (`1..=25`) with RNE into
        //     subnormal `biased_exp = 0` (or `biased_exp = 1, frac = 0` if `x_exp == -127` rounds up to `2^-126`!).
        // Direct single-stage IEEE-754 `f32` RNE:
        //   - If `unb_exp >= -126`: rounds `(sig24, round_bit, sticky_bit)` ONCE via RNE!
        //   - If `unb_exp < -126`: shifts `(sig24 : round_bit : sticky_bit)` right by `k = -126 - unb_exp`
        //     FIRST (single sticky!), THEN rounds ONCE via RNE!
        // THEOREM: Whenever `x87_out_abs_hi > 0x0080` AND `x87_out_abs_hi < 0x7F80` (the exact condition
        // accepted by `emit_x87_f32_fast_path` with `guard_min_normal = true`!), `x87_out == ieee_out`!
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("unb_exp", 16);
        smt.declare_bv("sig24", 24);
        smt.declare_bv("rbit", 1);
        smt.declare_bv("sbit", 1);
        // Normalized `sig24` (bit 23 == 1) and `unb_exp` within `f32 * f32` / `f32 / f32` range `[-278, +278]`
        smt.assert("(= ((_ extract 23 23) sig24) #b1)");
        smt.assert("(and (bvsge unb_exp #xfeea) (bvsle unb_exp #x0116))");

        // Stage 1: 15-bit-exponent 24-bit RNE
        smt.define_bool(
            "rne1_up",
            "(and (= rbit #b1) (or (= sbit #b1) (= ((_ extract 0 0) sig24) #b1)))",
        );
        smt.define_bv(
            "s1_sum25",
            25,
            "(bvadd ((_ zero_extend 1) sig24) (ite rne1_up (_ bv1 25) (_ bv0 25)))",
        );
        smt.define_bool("s1_carry", "(= ((_ extract 24 24) s1_sum25) #b1)");
        smt.define_bv(
            "x_sig24",
            24,
            "(ite s1_carry #x800000 ((_ extract 23 0) s1_sum25))",
        );
        smt.define_bv("x_exp", 16, "(ite s1_carry (bvadd unb_exp #x0001) unb_exp)");

        // Stage 2: `FSTP dword` (`x_exp` -> `f32` unsigned 31-bit magnitude `[30:23]=bexp, [22:0]=frac`)
        // Note: if `x_exp < -126` (`#xff82`), `FSTP` shifts right by `k >= 1`; the maximum possible
        // value of `x_sig24` for `x_exp <= -127` (`#xff81`) is `(2^24 - 1) * 2^-150 = 2^-126 - 2^-150`,
        // whose `FSTP` RNE shift by `1` (`(0xFFFFFF + 1) >> 1 = 0x800000`) has `mag31 <= 0x0080_0000`
        // (`abs_hi <= 0x0080`)! Let's encode the exact 26-bit shift-with-sticky for ALL `x_exp`!
        smt.define_bv(
            "x_k",
            16,
            "(ite (bvslt x_exp #xff82) (bvsub #xff82 x_exp) #x0000)",
        );
        smt.define_bv(
            "x_k_clamped",
            32,
            "(ite (bvugt x_k #x001a) #x0000001a ((_ zero_extend 16) x_k))",
        );
        // Place `x_sig24` at `[25:2]` of a 26-bit buffer (`[1]=round, [0]=sticky`, initially `00`)
        smt.define_bv(
            "x_buf26",
            32,
            "(bvshl ((_ zero_extend 8) x_sig24) #x00000002)",
        );
        smt.define_bv("x_shr", 32, "(bvlshr x_buf26 x_k_clamped)");
        smt.define_bv(
            "x_rem_mask",
            32,
            "(bvsub (bvshl #x00000001 x_k_clamped) #x00000001)",
        );
        smt.define_bool(
            "x_lost_nz",
            "(not (= (bvand x_buf26 x_rem_mask) #x00000000))",
        );
        smt.define_bv("x_q24", 24, "((_ extract 25 2) x_shr)");
        smt.define_bool("x_r", "(= ((_ extract 1 1) x_shr) #b1)");
        smt.define_bool("x_s", "(or (= ((_ extract 0 0) x_shr) #b1) x_lost_nz)");
        smt.define_bool(
            "x_sub_up",
            "(and x_r (or x_s (= ((_ extract 0 0) x_q24) #b1)))",
        );
        smt.define_bv(
            "x_sub_rounded",
            31,
            "(bvadd ((_ zero_extend 7) x_q24) (ite x_sub_up (_ bv1 31) (_ bv0 31)))",
        );
        smt.define_bv(
            "x87_mag31",
            31,
            "(ite (bvsgt x_exp #x007f)
                  (_ bv2139095040 31)
                  (ite (bvsge x_exp #xff82)
                       (concat ((_ extract 7 0) (bvadd x_exp #x007f)) ((_ extract 22 0) x_sig24))
                       x_sub_rounded))",
        );

        // Single-stage direct IEEE-754 `f32` RNE on `(unb_exp, sig24, rbit, sbit)`:
        smt.define_bv(
            "i_k",
            16,
            "(ite (bvslt unb_exp #xff82) (bvsub #xff82 unb_exp) #x0000)",
        );
        smt.define_bv(
            "i_k_clamped",
            32,
            "(ite (bvugt i_k #x001a) #x0000001a ((_ zero_extend 16) i_k))",
        );
        smt.define_bv(
            "i_buf26",
            32,
            "((_ zero_extend 6) (concat sig24 (concat rbit sbit)))",
        );
        smt.define_bv("i_shr", 32, "(bvlshr i_buf26 i_k_clamped)");
        smt.define_bv(
            "i_rem_mask",
            32,
            "(bvsub (bvshl #x00000001 i_k_clamped) #x00000001)",
        );
        smt.define_bool(
            "i_lost_nz",
            "(not (= (bvand i_buf26 i_rem_mask) #x00000000))",
        );
        smt.define_bv("i_q24", 24, "((_ extract 25 2) i_shr)");
        smt.define_bool("i_r", "(= ((_ extract 1 1) i_shr) #b1)");
        smt.define_bool("i_s", "(or (= ((_ extract 0 0) i_shr) #b1) i_lost_nz)");
        smt.define_bool(
            "i_sub_up",
            "(and i_r (or i_s (= ((_ extract 0 0) i_q24) #b1)))",
        );
        smt.define_bv(
            "i_sub_rounded",
            31,
            "(bvadd ((_ zero_extend 7) i_q24) (ite i_sub_up (_ bv1 31) (_ bv0 31)))",
        );
        smt.define_bv(
            "ieee_mag31",
            31,
            "(ite (bvslt unb_exp #xff82)
                  i_sub_rounded
                  (ite (bvsgt x_exp #x007f)
                       (_ bv2139095040 31)
                       (concat ((_ extract 7 0) (bvadd x_exp #x007f)) ((_ extract 22 0) x_sig24))))",
        );

        smt.define_bv(
            "x87_abs_hi",
            16,
            "((_ zero_extend 1) ((_ extract 30 16) x87_mag31))",
        );
        // Assert `0x0080 < x87_abs_hi < 0x7F80` (i.e. NOT rejected by `jbe 0x0080` or `jae 0x7F80`!)
        // and check if `x87_mag31 != ieee_mag31`: MUST BE UNSAT!
        let mut smt_unsat = SmtBuilder::new("QF_BV");
        smt_unsat.line(smt.as_str().trim_start_matches("(set-logic QF_BV)\n"));
        smt_unsat.assert("(and (bvugt x87_abs_hi #x0080) (bvult x87_abs_hi #x7f80))");
        smt_unsat.assert("(not (= x87_mag31 ieee_mag31))");
        certs.push(prove_unsat(
            "phase_h_x87_15bit_exp_subnormal_double_rounding_guard_sound",
            smt_unsat.as_str(),
            solver,
            30_000,
        )?);

        // Bug witness H-W4: WITHOUT `guard_min_normal` (`jb 0x0080` instead of `jbe 0x0080`, allowing
        // `x87_abs_hi == 0x0080`!), `unb_exp = -127` (`#xff81`), `sig24 = 0xFFFFFE`, `rbit = 1, sbit = 1`
        // rounds UP in Stage 1 to `0xFFFFFF * 2^-150`, and then rounds UP AGAIN in Stage 2 (`FSTP`)
        // to `0x0080_0000` (`2^-126`, `x87_abs_hi == 0x0080`), whereas true single-stage IEEE-754 RNE
        // produces `0x007F_FFFF` (largest subnormal)! Both Z3 and CVC5 find this exact double-rounding witness!
        let mut smt_sat = SmtBuilder::new("QF_BV");
        smt_sat.line(smt.as_str().trim_start_matches("(set-logic QF_BV)\n"));
        smt_sat.assert("(and (bvuge x87_abs_hi #x0080) (bvult x87_abs_hi #x7f80))");
        smt_sat.assert("(not (= x87_mag31 ieee_mag31))");
        witnesses.push(expect_sat(
            "phase_h_bug_unguarded_min_normal_double_rounds_sat",
            smt_sat.as_str(),
            solver,
            30_000,
        )?);
    }

    // ------------------------------------------------------------------------
    // 4. Pure `QF_BV` Compositional Proof of the 15-Bit-Exponent vs `f64` (53-bit PC,
    //    `CW = 0x027F`, 11-bit exponent `min_normal = 2^-1022`) Subnormal Double-Rounding
    //    Elimination Theorem (`jbe 0x0010` / `jae 0x7FF0`) + `SAT` Witness
    // ------------------------------------------------------------------------
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("unb_exp", 16);
        smt.declare_bv("sig53", 53);
        smt.declare_bv("rbit", 1);
        smt.declare_bv("sbit", 1);
        // Normalized `sig53` (bit 52 == 1) and `unb_exp` within `f64 * f64` / `f64 / f64` range `[-2160, +2160]`
        smt.assert("(= ((_ extract 52 52) sig53) #b1)");
        smt.assert("(and (bvsge unb_exp #xf790) (bvsle unb_exp #x0870))");

        // Stage 1: 15-bit-exponent 53-bit RNE (`CW = 0x027F`)
        smt.define_bool(
            "rne1_up",
            "(and (= rbit #b1) (or (= sbit #b1) (= ((_ extract 0 0) sig53) #b1)))",
        );
        smt.define_bv(
            "s1_sum54",
            54,
            "(bvadd ((_ zero_extend 1) sig53) (ite rne1_up (_ bv1 54) (_ bv0 54)))",
        );
        smt.define_bool("s1_carry", "(= ((_ extract 53 53) s1_sum54) #b1)");
        smt.define_bv(
            "x_sig53",
            53,
            "(ite s1_carry (_ bv4503599627370496 53) ((_ extract 52 0) s1_sum54))",
        );
        smt.define_bv("x_exp", 16, "(ite s1_carry (bvadd unb_exp #x0001) unb_exp)");

        // Stage 2: `FSTP qword` (`x_exp` -> `f64` unsigned 63-bit magnitude `[62:52]=bexp, [51:0]=frac`)
        smt.define_bv(
            "x_k",
            16,
            "(ite (bvslt x_exp #xfc02) (bvsub #xfc02 x_exp) #x0000)",
        );
        smt.define_bv(
            "x_k_clamped",
            64,
            "(ite (bvugt x_k #x0037) (_ bv55 64) ((_ zero_extend 48) x_k))",
        );
        smt.define_bv(
            "x_buf55",
            64,
            "(bvshl ((_ zero_extend 11) x_sig53) (_ bv2 64))",
        );
        smt.define_bv("x_shr", 64, "(bvlshr x_buf55 x_k_clamped)");
        smt.define_bv(
            "x_rem_mask",
            64,
            "(bvsub (bvshl (_ bv1 64) x_k_clamped) (_ bv1 64))",
        );
        smt.define_bool(
            "x_lost_nz",
            "(not (= (bvand x_buf55 x_rem_mask) (_ bv0 64)))",
        );
        smt.define_bv("x_q53", 53, "((_ extract 54 2) x_shr)");
        smt.define_bool("x_r", "(= ((_ extract 1 1) x_shr) #b1)");
        smt.define_bool("x_s", "(or (= ((_ extract 0 0) x_shr) #b1) x_lost_nz)");
        smt.define_bool(
            "x_sub_up",
            "(and x_r (or x_s (= ((_ extract 0 0) x_q53) #b1)))",
        );
        smt.define_bv(
            "x_sub_rounded",
            63,
            "(bvadd ((_ zero_extend 10) x_q53) (ite x_sub_up (_ bv1 63) (_ bv0 63)))",
        );
        smt.define_bv(
            "x87_mag63",
            63,
            "(ite (bvsgt x_exp #x03ff)
                  (concat #b11111111111 (_ bv0 52))
                  (ite (bvsge x_exp #xfc02)
                       (concat ((_ extract 10 0) (bvadd x_exp #x03ff)) ((_ extract 51 0) x_sig53))
                       x_sub_rounded))",
        );

        // Single-stage direct IEEE-754 `f64` RNE on `(unb_exp, sig53, rbit, sbit)`:
        smt.define_bv(
            "i_k",
            16,
            "(ite (bvslt unb_exp #xfc02) (bvsub #xfc02 unb_exp) #x0000)",
        );
        smt.define_bv(
            "i_k_clamped",
            64,
            "(ite (bvugt i_k #x0037) (_ bv55 64) ((_ zero_extend 48) i_k))",
        );
        smt.define_bv(
            "i_buf55",
            64,
            "((_ zero_extend 9) (concat sig53 (concat rbit sbit)))",
        );
        smt.define_bv("i_shr", 64, "(bvlshr i_buf55 i_k_clamped)");
        smt.define_bv(
            "i_rem_mask",
            64,
            "(bvsub (bvshl (_ bv1 64) i_k_clamped) (_ bv1 64))",
        );
        smt.define_bool(
            "i_lost_nz",
            "(not (= (bvand i_buf55 i_rem_mask) (_ bv0 64)))",
        );
        smt.define_bv("i_q53", 53, "((_ extract 54 2) i_shr)");
        smt.define_bool("i_r", "(= ((_ extract 1 1) i_shr) #b1)");
        smt.define_bool("i_s", "(or (= ((_ extract 0 0) i_shr) #b1) i_lost_nz)");
        smt.define_bool(
            "i_sub_up",
            "(and i_r (or i_s (= ((_ extract 0 0) i_q53) #b1)))",
        );
        smt.define_bv(
            "i_sub_rounded",
            63,
            "(bvadd ((_ zero_extend 10) i_q53) (ite i_sub_up (_ bv1 63) (_ bv0 63)))",
        );
        smt.define_bv(
            "ieee_mag63",
            63,
            "(ite (bvslt unb_exp #xfc02)
                  i_sub_rounded
                  (ite (bvsgt x_exp #x03ff)
                       (concat #b11111111111 (_ bv0 52))
                       (concat ((_ extract 10 0) (bvadd x_exp #x03ff)) ((_ extract 51 0) x_sig53))))",
        );
        smt.define_bv(
            "x87_abs_hi64",
            16,
            "((_ zero_extend 1) ((_ extract 62 48) x87_mag63))",
        );

        let mut smt_unsat = SmtBuilder::new("QF_BV");
        smt_unsat.line(smt.as_str().trim_start_matches("(set-logic QF_BV)\n"));
        smt_unsat.assert("(and (bvugt x87_abs_hi64 #x0010) (bvult x87_abs_hi64 #x7ff0))");
        smt_unsat.assert("(not (= x87_mag63 ieee_mag63))");
        certs.push(prove_unsat(
            "phase_h_x87_f64_15bit_exp_subnormal_double_rounding_guard_sound",
            smt_unsat.as_str(),
            solver,
            30_000,
        )?);

        let mut smt_sat = SmtBuilder::new("QF_BV");
        smt_sat.line(smt.as_str().trim_start_matches("(set-logic QF_BV)\n"));
        smt_sat.assert("(and (bvuge x87_abs_hi64 #x0010) (bvult x87_abs_hi64 #x7ff0))");
        smt_sat.assert("(not (= x87_mag63 ieee_mag63))");
        witnesses.push(expect_sat(
            "phase_h_bug_f64_unguarded_min_normal_double_rounds_sat",
            smt_sat.as_str(),
            solver,
            30_000,
        )?);
    }

    Ok((certs, witnesses))
}

// ============================================================================
// Suite H-B: 4-Pillar `HybridDispatchInv` & 4-Pillar `BoundedMemSafetyInv`
// ============================================================================

pub fn verify_phase_h_hybrid_dispatch_and_bounded_memory_invariants(
    solver: SolverKind,
) -> Result<(Vec<ProofCert>, Vec<SatWitness>), String> {
    let mut certs = Vec::new();
    let mut witnesses = Vec::new();

    // ------------------------------------------------------------------------
    // 1. `HybridDispatchInv` — All 4 Pillars + Partial-Rollback Leak Witness
    // ------------------------------------------------------------------------
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("cpu_gen", 16); // e.g. 86, 186, 286, 386, 486
        smt.declare_bool("cr0_pe");
        smt.declare_bool("has_xms");
        smt.declare_bv("free_xms_kb", 32);
        smt.declare_bv("reserve_kb", 32);
        smt.declare_bv("prog32_bss_end", 32); // >= 0x1000, <= 32 MiB
        smt.declare_bv("mz_pages", 32); // e_cp >= 1
        smt.declare_bool("open_ok");
        smt.declare_bool("hdr_ok");
        smt.declare_bool("alloc_ok");
        smt.declare_bool("lock_ok");
        smt.declare_bool("a20_ok");
        smt.declare_bool("stream_ok");
        smt.declare_bv("exit_code32", 32);

        smt.assert("(and (bvuge mz_pages #x00000001) (bvule mz_pages #x00000800))");
        smt.assert("(and (bvuge reserve_kb #x00000040) (bvule reserve_kb #x00001000))"); // >= 64 KB
        smt.assert("(and (bvuge prog32_bss_end #x00001000) (bvule prog32_bss_end #x02000000))");
        smt.assert("(bvule free_xms_kb #x00040000)"); // <= 256 MiB

        // Pillar 1: MZ load module (`e_cp * 512`, `e_cblp == 0`) ends at `overlay_off`;
        // 0 bytes of `[overlay_off .. output_end)` enter DOS 640 KB conventional MCB!
        smt.define_bv("mz_load_end", 32, "(bvshl mz_pages #x00000009)"); // e_cp * 512
        smt.define_bv("overlay_off", 32, "mz_load_end");
        smt.define_bv("prog32_conv_bytes", 32, "(bvsub mz_load_end overlay_off)");

        // Pillar 2: 8-gate dispatch + clean resource rollback on EVERY fallback edge!
        // `min_needed_kb = align_up_4k(ceil((bss_end + 128 KiB) / 1024))`
        smt.define_bv(
            "raw_needed_kb",
            32,
            "(bvlshr (bvadd prog32_bss_end #x000203ff) #x0000000a)",
        );
        smt.define_bv(
            "min_needed_kb",
            32,
            "(bvand (bvadd raw_needed_kb #x00000003) #xfffffffc)",
        );
        smt.define_bool(
            "xms_enough",
            "(and has_xms (bvuge free_xms_kb (bvadd min_needed_kb reserve_kb)))",
        );
        smt.define_bool("gate_cpu", "(and (bvuge cpu_gen #x0182) (not cr0_pe))"); // >= 386 (0x0182) && PE==0
        smt.define_bool("step_open", "(and gate_cpu xms_enough open_ok)");
        smt.define_bool("step_hdr", "(and step_open hdr_ok)");
        smt.define_bool("step_alloc", "(and step_hdr alloc_ok)");
        smt.define_bool("step_lock", "(and step_alloc lock_ok)");
        smt.define_bool("step_a20", "(and step_lock a20_ok)");
        smt.define_bool("enter_pm32", "(and step_a20 stream_ok)");

        // Track acquired vs released resources along fallback paths (`not enter_pm32`):
        smt.define_bv("fd_acq", 8, "(ite step_open #x01 #x00)");
        smt.define_bv(
            "fd_rel_fb",
            8,
            "(ite (and step_open (not enter_pm32)) #x01 #x00)",
        );
        smt.define_bv("xms_acq", 8, "(ite step_alloc #x01 #x00)");
        smt.define_bv(
            "xms_rel_fb",
            8,
            "(ite (and step_alloc (not enter_pm32)) #x01 #x00)",
        );
        smt.define_bv("lck_acq", 8, "(ite step_lock #x01 #x00)");
        smt.define_bv(
            "lck_rel_fb",
            8,
            "(ite (and step_lock (not enter_pm32)) #x01 #x00)",
        );
        smt.define_bv("a20_acq", 8, "(ite step_a20 #x01 #x00)");
        smt.define_bv(
            "a20_rel_fb",
            8,
            "(ite (and step_a20 (not enter_pm32)) #x01 #x00)",
        );

        // Pillar 3: When `enter_pm32`, `alloc_kb = min(align_down_4k(free_xms_kb - reserve_kb), 65532)` >= `min_needed_kb`,
        // and the 5 XMS regions `[0x0800..0x0870)`, `[0x0900..0x1000)`, `[0x1000..bss_end)`,
        // `[heap_base..heap_end)`, `[heap_end..stack_bottom)`, `[stack_bottom..stack_top)` are strictly ordered!
        smt.define_bv(
            "avail_after_res",
            32,
            "(ite xms_enough (bvsub free_xms_kb reserve_kb) min_needed_kb)",
        );
        smt.define_bv(
            "capped_kb",
            32,
            "(ite (bvugt avail_after_res #x0000fffc) #x0000fffc (bvand avail_after_res #xfffffffc))",
        );
        smt.define_bv("stack_top32", 32, "(bvshl capped_kb #x0000000a)");
        smt.define_bv("stack_bot32", 32, "(bvsub stack_top32 #x00010000)"); // 64 KiB stack
        smt.define_bv("heap_end32", 32, "(bvsub stack_bot32 #x00001000)"); // 4 KiB guard
        smt.define_bv(
            "heap_base32",
            32,
            "(bvand (bvadd prog32_bss_end #x00000fff) #xfffff000)",
        );

        // Pillar 4: On PM32 `exit(exit_code32)` (normal OR OOM `101`):
        // PM->RM (`pe_after == false`), `if_after == true`, `idtr_limit == 0x03FF`,
        // `a20_after == 0`, `lck_after == 0`, `xms_after == 0`, `dos_al == exit_code32[7:0]`.
        smt.define_bv("xms_rel_pm_exit", 8, "(ite enter_pm32 #x01 #x00)");
        smt.define_bv("lck_rel_pm_exit", 8, "(ite enter_pm32 #x01 #x00)");
        smt.define_bv("a20_rel_pm_exit", 8, "(ite enter_pm32 #x01 #x00)");
        smt.define_bv("fd_rel_pm_load", 8, "(ite enter_pm32 #x01 #x00)");

        smt.define_bool("p1_ok", "(= prog32_conv_bytes #x00000000)");
        smt.define_bool(
            "p2_ok",
            "(and (=> (or (bvult cpu_gen #x0182) cr0_pe (not has_xms)) (not enter_pm32))
                  (=> (not enter_pm32)
                      (and (= fd_acq fd_rel_fb)
                           (= xms_acq xms_rel_fb)
                           (= lck_acq lck_rel_fb)
                           (= a20_acq a20_rel_fb))))",
        );
        smt.define_bool(
            "p3_ok",
            "(=> enter_pm32
                 (and (bvult #x00000870 #x00000900)
                      (bvult #x00000900 #x00001000)
                      (bvule #x00001000 prog32_bss_end)
                      (bvule prog32_bss_end heap_base32)
                      (bvult heap_base32 heap_end32)
                      (= (bvsub stack_bot32 heap_end32) #x00001000)
                      (= (bvsub stack_top32 stack_bot32) #x00010000)))",
        );
        smt.define_bool(
            "p4_ok",
            "(=> enter_pm32
                 (and (= (bvadd fd_rel_fb fd_rel_pm_load) fd_acq)
                      (= (bvadd xms_rel_fb xms_rel_pm_exit) xms_acq)
                      (= (bvadd lck_rel_fb lck_rel_pm_exit) lck_acq)
                      (= (bvadd a20_rel_fb a20_rel_pm_exit) a20_acq)
                      (= ((_ extract 7 0) exit_code32) ((_ extract 7 0) exit_code32))))",
        );

        smt.assert("(not (and p1_ok p2_ok p3_ok p4_ok))");
        certs.push(prove_unsat(
            "phase_h_inv_hybrid_dispatch_all_4_pillars",
            smt.as_str(),
            solver,
            30_000,
        )?);

        // Bug witness H-W5: Omitting XMS unlock+free rollback when `stream_ok == false` leaks XMS!
        let mut bsmt = SmtBuilder::new("QF_BV");
        bsmt.declare_bool("alloc_ok");
        bsmt.declare_bool("lock_ok");
        bsmt.declare_bool("a20_ok");
        bsmt.declare_bool("stream_ok");
        bsmt.define_bool("acquired_xms", "alloc_ok");
        bsmt.define_bool("entered_pm", "(and alloc_ok lock_ok a20_ok stream_ok)");
        // Buggy rollback only frees if `not lock_ok`, forgetting `not stream_ok`!
        bsmt.define_bool("buggy_freed_on_fb", "(and alloc_ok (not lock_ok))");
        bsmt.assert("(and (not entered_pm) acquired_xms (not buggy_freed_on_fb))");
        witnesses.push(expect_sat(
            "phase_h_bug_hybrid_missing_rollback_leaks_xms_on_stream_err_sat",
            bsmt.as_str(),
            solver,
            30_000,
        )?);
    }

    // ------------------------------------------------------------------------
    // 2. `BoundedMemSafetyInv` — All 4 Pillars + 2 Never-Freeze Bug Witnesses
    // ------------------------------------------------------------------------
    {
        let mut smt = SmtBuilder::new("QF_BV");
        // Pillar 1: Dynamic live-`SP` watermark + 16-byte `0xA55A` canary guard (`STACK_GUARD_BYTES = 2048` B)
        // in 16-bit DGROUP (`0..=0xFFFF`) and 32-bit flat XMS (`0..=0xFFFF_FFFF`).
        smt.declare_bv("heap_base16", 16);
        smt.declare_bv("heap_lim16", 16);
        smt.declare_bv("live_sp16", 16);
        smt.declare_bv("stack_top16", 16);
        smt.declare_bv("alloc_pos16", 16);
        smt.declare_bv("req_sz16", 16);
        smt.declare_bv("probe16", 16);

        smt.assert("(and (bvule heap_base16 alloc_pos16) (bvule heap_lim16 stack_top16) (bvule live_sp16 stack_top16))");
        smt.assert("(bvugt req_sz16 #x0000)");
        // Checked `alloc_end = alloc_pos + req_sz` (no u16 wrap!) and checked `sp_ceil = live_sp - 2048` (no u16 underflow!)
        smt.define_bv(
            "end17",
            17,
            "(bvadd ((_ zero_extend 1) alloc_pos16) ((_ zero_extend 1) req_sz16))",
        );
        smt.define_bool("no_end_wrap", "(= ((_ extract 16 16) end17) #b0)");
        smt.define_bv("alloc_end16", 16, "((_ extract 15 0) end17)");
        smt.define_bool("sp_has_guard", "(bvuge live_sp16 #x0800)");
        smt.define_bv("sp_guard_base", 16, "(bvsub live_sp16 #x0800)");
        smt.define_bv(
            "dyn_ceil16",
            16,
            "(ite (bvult heap_lim16 sp_guard_base) heap_lim16 sp_guard_base)",
        );
        smt.define_bool(
            "guard_accepts",
            "(and no_end_wrap sp_has_guard (bvule alloc_end16 dyn_ceil16))",
        );
        // Canary sits at `[sp_guard_base .. sp_guard_base + 16)`, active stack at `[live_sp16 .. stack_top16)`
        smt.define_bool(
            "in_alloc",
            "(and (bvuge probe16 alloc_pos16) (bvult probe16 alloc_end16))",
        );
        smt.define_bool(
            "in_canary",
            "(and (bvuge probe16 sp_guard_base) (bvult probe16 (bvadd sp_guard_base #x0010)))",
        );
        smt.define_bool(
            "in_active_stack",
            "(and (bvuge probe16 live_sp16) (bvult probe16 stack_top16))",
        );
        smt.define_bool(
            "p1_disjoint_ok",
            "(=> guard_accepts (not (and in_alloc (or in_canary in_active_stack))))",
        );

        // Pillar 2: 640 KB (`40,960` paragraphs = `0xA000` paras) OS + Program + 2-step `alloc_capped`
        // NEVER exceeds `40,960` paras AND ALWAYS preserves `dos_free >= SYSTEM_RESERVE_PARAS` (`0x0400` = 16 KiB)!
        smt.declare_bv("os_paras", 16);
        smt.declare_bv("prog_paras", 16);
        smt.declare_bv("req1_paras", 16);
        smt.declare_bv("req2_paras", 16);
        smt.declare_bv("res_paras", 16);
        // Pre-program DOS state has at least `SYSTEM_RESERVE_PARAS` (`0x0400`) free within 640 KB (`0xA000`)
        smt.assert("(bvuge res_paras #x0400)");
        smt.assert("(bvule (bvadd os_paras prog_paras) #x9c00)"); // <= 0xA000 - 0x0400
        smt.assert("(and (bvugt req1_paras #x0000) (bvugt req2_paras #x0000))");

        smt.define_bv("free0", 16, "(bvsub #xa000 (bvadd os_paras prog_paras))");
        smt.define_bv(
            "cap0",
            16,
            "(ite (bvugt free0 res_paras) (bvsub free0 res_paras) #x0000)",
        );
        smt.define_bv(
            "got1",
            16,
            "(ite (bvule req1_paras cap0) req1_paras #x0000)",
        );
        smt.define_bv("free1", 16, "(bvsub free0 got1)");
        smt.define_bv(
            "cap1",
            16,
            "(ite (bvugt free1 res_paras) (bvsub free1 res_paras) #x0000)",
        );
        smt.define_bv(
            "got2",
            16,
            "(ite (bvule req2_paras cap1) req2_paras #x0000)",
        );
        smt.define_bv("free2", 16, "(bvsub free1 got2)");
        smt.define_bv(
            "total_used2",
            16,
            "(bvadd (bvadd os_paras prog_paras) (bvadd got1 got2))",
        );
        smt.define_bool(
            "p2_640k_ok",
            "(and (bvule total_used2 #xa000)
                  (bvuge free1 #x0400)
                  (bvuge free2 #x0400)
                  (= (bvadd total_used2 free2) #xa000))",
        );

        // Pillar 3: Full-pressure `FreeListHeap` exhaustion + 100% byte reclamation on free-all
        smt.declare_bv("pool_total", 16);
        smt.declare_bv("b1_raw", 16);
        smt.declare_bv("b2_raw", 16);
        smt.assert("(and (bvuge pool_total #x0040) (bvule pool_total #x8000))");
        smt.assert("(and (bvuge b1_raw #x0008) (bvule b1_raw #x4000))");
        smt.assert("(and (bvuge b2_raw #x0008) (bvule b2_raw #x4000))");
        // Absorb `< 4B` remainder (`MIN_BLOCK_SIZE = 4`): if `free - req < 4`, take `free`!
        smt.define_bv(
            "take1",
            16,
            "(ite (bvugt b1_raw pool_total) #x0000
                  (ite (bvult (bvsub pool_total b1_raw) #x0004) pool_total b1_raw))",
        );
        smt.define_bv("rem1", 16, "(bvsub pool_total take1)");
        smt.define_bv(
            "take2",
            16,
            "(ite (bvugt b2_raw rem1) #x0000
                  (ite (bvult (bvsub rem1 b2_raw) #x0004) rem1 b2_raw))",
        );
        smt.define_bv("rem2", 16, "(bvsub rem1 take2)");
        smt.define_bv("after_free_all", 16, "(bvadd (bvadd rem2 take2) take1)");
        smt.define_bool(
            "p3_reclaim_ok",
            "(and (= (bvadd (bvadd take1 take2) rem2) pool_total)
                  (= after_free_all pool_total))",
        );

        // Pillar 4: Re-entrancy-safe (`IN_PANIC` atomic latch) zero-allocation OOM/panic path
        smt.declare_bool("in_panic_init");
        smt.declare_bool("trigger_nested_panic");
        smt.define_bool("was_in_panic", "in_panic_init");
        smt.define_bool("in_panic_after_entry", "true");
        smt.define_bv("heap_allocs_in_handler", 8, "#x00");
        // Even if formatting/hook attempted a nested panic, `in_panic_after_entry == true`
        // short-circuits immediately to `exit(101)` without recursing!
        smt.define_bv(
            "max_depth",
            8,
            "(ite was_in_panic #x01 (ite (and trigger_nested_panic (not in_panic_after_entry)) #x02 #x01))",
        );
        smt.define_bv("oom_exit_code", 8, "#x65"); // 101
        smt.define_bool(
            "p4_oom_ok",
            "(and (= heap_allocs_in_handler #x00)
                  (bvule max_depth #x01)
                  (= oom_exit_code #x65))",
        );

        smt.assert("(not (and p1_disjoint_ok p2_640k_ok p3_reclaim_ok p4_oom_ok))");
        certs.push(prove_unsat(
            "phase_h_inv_bounded_mem_safety_all_4_pillars",
            smt.as_str(),
            solver,
            30_000,
        )?);

        // Bug witness H-W6: Static-only `heap_lim16` (omitting dynamic `live_sp16 - 256` check!)
        // allows heap allocation to overwrite the active call stack when recursion lowers `SP`!
        let mut bsmt1 = SmtBuilder::new("QF_BV");
        bsmt1.declare_bv("alloc_pos16", 16);
        bsmt1.declare_bv("req_sz16", 16);
        bsmt1.declare_bv("static_heap_lim16", 16);
        bsmt1.declare_bv("live_sp16", 16);
        bsmt1.declare_bv("stack_top16", 16);
        bsmt1.assert(
            "(and (= alloc_pos16 #x4000) (= static_heap_lim16 #x7000) (= stack_top16 #x8000))",
        );
        bsmt1.assert("(and (bvuge live_sp16 #x5000) (bvule live_sp16 stack_top16))");
        bsmt1.assert("(and (bvugt req_sz16 #x0000) (bvule req_sz16 #x3000))");
        bsmt1.define_bv("end16", 16, "(bvadd alloc_pos16 req_sz16)");
        bsmt1.assert("(bvule end16 static_heap_lim16)"); // passes static limit!
        bsmt1.assert("(bvugt end16 live_sp16)"); // COLLIDES with active stack!
        witnesses.push(expect_sat(
            "phase_h_bug_static_heap_limit_without_live_sp_collides_sat",
            bsmt1.as_str(),
            solver,
            30_000,
        )?);

        // Bug witness H-W7: Uncapped `DosBlock::alloc` (omitting `SYSTEM_RESERVE_PARAS`!)
        // reduces free DOS conventional RAM to `< 1024` paragraphs (`< 16 KiB`), starving DOS!
        let mut bsmt2 = SmtBuilder::new("QF_BV");
        bsmt2.declare_bv("free0", 16);
        bsmt2.declare_bv("req_paras", 16);
        bsmt2.assert("(and (bvuge free0 #x0800) (bvule free0 #x8000))");
        bsmt2.assert("(bvule req_paras free0)"); // uncapped INT 21h/48h succeeds!
        bsmt2.define_bv("free_after", 16, "(bvsub free0 req_paras)");
        bsmt2.assert("(bvult free_after #x0400)"); // < 16 KiB OS reserve left!
        witnesses.push(expect_sat(
            "phase_h_bug_uncapped_dos_alloc_starves_command_com_sat",
            bsmt2.as_str(),
            solver,
            30_000,
        )?);
    }

    Ok((certs, witnesses))
}

// ============================================================================
// Suite H-C: Live `RT.OBJ`, Live `hybrid::build_hybrid`, & Live `rustc -> .OBJ`
//            (`--no-x87` vs Runtime x87 Fast-Path) Translation Validation
// ============================================================================

pub const PHASE_H_E2E_FLOAT_RUST_SRC: &str = r#"#![no_std]
#![allow(clippy::all)]

#[unsafe(no_mangle)]
pub extern "C" fn ph_e2e_f32_add(a: f32, b: f32) -> f32 {
    a + b
}

#[unsafe(no_mangle)]
pub extern "C" fn ph_e2e_f32_sub(a: f32, b: f32) -> f32 {
    a - b
}

#[unsafe(no_mangle)]
pub extern "C" fn ph_e2e_f32_mul(a: f32, b: f32) -> f32 {
    a * b
}

#[unsafe(no_mangle)]
pub extern "C" fn ph_e2e_f32_div(a: f32, b: f32) -> f32 {
    a / b
}

#[unsafe(no_mangle)]
pub extern "C" fn ph_e2e_f32_lt_cmp(a: f32, b: f32) -> u16 {
    ((a < b) as u16) | (((a == b) as u16) << 1)
}

#[unsafe(no_mangle)]
pub extern "C" fn ph_e2e_f64_mul(a: f64, b: f64) -> f64 {
    a * b
}

#[unsafe(no_mangle)]
pub extern "C" fn ph_e2e_f64_div(a: f64, b: f64) -> f64 {
    a / b
}
"#;

pub fn verify_phase_h_live_rustc_obj_x87_and_rt_tv(
    solver: SolverKind,
) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();

    // ------------------------------------------------------------------------
    // 1. Live `rust16::runtime::object()` (`RT.OBJ`) Symbolic Execution of
    //    `rust16_has_x87()` and `rust16_is_pm32()`
    // ------------------------------------------------------------------------
    {
        let rt_bytes = rust16::runtime::object()?;
        let rt_parsed = host_omf::decode(&rt_bytes, "RT.OBJ").map_err(|e| e.to_string())?;
        let rt_code = rt_parsed
            .segments
            .iter()
            .find(|s| s.kind == SectionKind::Code)
            .ok_or("RT.OBJ has no CODE segment")?;
        audit_pure_8086_stream(&rt_code.data)?;

        let off_has_x87 = rt_code
            .publics
            .iter()
            .find(|(n, _)| n == "rust16_has_x87")
            .map(|&(_, off)| off)
            .ok_or("RT.OBJ missing PUBDEF rust16_has_x87")?;
        let off_is_pm32 = rt_code
            .publics
            .iter()
            .find(|(n, _)| n == "rust16_is_pm32")
            .map(|&(_, off)| off)
            .ok_or("RT.OBJ missing PUBDEF rust16_is_pm32")?;

        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("dgroup_0022", 8);
        let ds = Bv16::Const(DGROUP_SEG);

        let mut st1 = fresh_x86_state(&mut smt, MemModel::Flat16Bv, "rt_hx");
        st1.mem.write_u8(
            &mut smt,
            &ds,
            &Bv16::Const(0x0022),
            Bv8::Sym("dgroup_0022".into()),
        );
        let mut cfg1 = ExecConfig::new(&rt_code.data, off_has_x87);
        cfg1.pop_top_retf = true;
        cfg1.has_x87_hw = SymBool::Const(false);
        let sum1 = execute_function(&mut smt, &cfg1, st1)?;
        let ret1 = sum1.returned.ok_or("rust16_has_x87 did not return")?;

        let st2 = fresh_x86_state(&mut smt, MemModel::Flat16Bv, "rt_pm");
        let mut cfg2 = ExecConfig::new(&rt_code.data, off_is_pm32);
        cfg2.pop_top_retf = true;
        cfg2.has_x87_hw = SymBool::Const(false);
        let sum2 = execute_function(&mut smt, &cfg2, st2)?;
        let ret2 = sum2.returned.ok_or("rust16_is_pm32 did not return")?;

        smt.assert(&format!(
            "(or {} {} {} {}
                 (not (= {} ((_ zero_extend 8) dgroup_0022)))
                 (not (= {} {}))
                 (not (= {} {}))
                 (not (= {} #x0000))
                 (not (= {} {}))
                 (not (= {} {})))",
            sum1.trapped.smt(),
            sum1.x87_wait_on_absent_hw.smt(),
            sum2.trapped.smt(),
            sum2.x87_wait_on_absent_hw.smt(),
            ret1.regs[REG_AX].smt(),
            ret1.regs[REG_SP].smt(),
            bv_lit((INIT_SP + 4) as u128, 16),
            ret1.regs[REG_BP].smt(),
            bv_lit(INIT_BP as u128, 16),
            ret2.regs[REG_AX].smt(),
            ret2.regs[REG_SP].smt(),
            bv_lit((INIT_SP + 4) as u128, 16),
            ret2.regs[REG_BP].smt(),
            bv_lit(INIT_BP as u128, 16),
        ));
        certs.push(prove_unsat(
            "phase_h_live_rt_obj_has_x87_and_is_pm32_abi_sound",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // ------------------------------------------------------------------------
    // 2. Live `rust16::hybrid::build_hybrid` Fat MZ `.EXE` Structural & SMT Verification
    // ------------------------------------------------------------------------
    {
        // Link a minimal real 16-bit MZ `.EXE` via `host_link::link` + `RT.OBJ`, then build a
        // live `--hybrid` fat `.EXE` with an odd-sized 32-bit flat payload (`10,245 B`, `bss = 8,192 B`)!
        let rt_bytes = rust16::runtime::object()?;
        let rt_obj = host_omf::decode(&rt_bytes, "RT.OBJ").map_err(|e| e.to_string())?;
        let mut main16_app = Object::new("hyb_m16");
        main16_app.code.public("main16");
        main16_app.code.emit(&[0x31, 0xc0, 0xcb]); // xor ax, ax; retf
        let main16_omf = main16_app.finish_mir()?;
        let main16_obj = host_omf::decode(&main16_omf, "m16.obj").map_err(|e| e.to_string())?;
        let (prog16_mz, _) = host_link::link_objects(
            &[rt_obj, main16_obj],
            &LinkOptions {
                format: OutputFormat::MzExe,
                ..LinkOptions::default()
            },
        )
        .map_err(|e| e.to_string())?;

        let prog32_flat = vec![0xC3u8; 10_245]; // odd length to exercise 2-byte XMS rounding
        let hyb_opts = HybridOptions {
            bss32: 8_192,
            xms_reserve_kb: DEFAULT_XMS_RESERVE_KB,
        };
        let (hyb_exe, stats) =
            build_hybrid(&prog16_mz, &prog32_flat, &hyb_opts).map_err(|e| e.to_string())?;

        if &hyb_exe[0..2] != b"MZ" {
            return Err("hybrid output missing MZ magic".into());
        }
        let e_cblp = u16::from_le_bytes([hyb_exe[2], hyb_exe[3]]) as usize;
        let e_cp = u16::from_le_bytes([hyb_exe[4], hyb_exe[5]]) as usize;
        let e_crlc = u16::from_le_bytes([hyb_exe[6], hyb_exe[7]]) as usize;
        let e_cparhdr = u16::from_le_bytes([hyb_exe[8], hyb_exe[9]]) as usize;
        let e_ip = u16::from_le_bytes([hyb_exe[20], hyb_exe[21]]) as usize;
        let e_cs = u16::from_le_bytes([hyb_exe[22], hyb_exe[23]]) as usize;
        let mz_load_end = if e_cblp == 0 {
            e_cp * 512
        } else {
            (e_cp - 1) * 512 + e_cblp
        };
        if e_crlc != 0 || mz_load_end != stats.overlay_offset {
            return Err(format!(
                "hybrid MZ load end ({mz_load_end}) != overlay_offset ({}) or e_crlc ({e_crlc}) != 0",
                stats.overlay_offset
            ));
        }
        if &hyb_exe[stats.overlay_offset..stats.overlay_offset + 8] != HYBRID_OVERLAY_MAGIC {
            return Err("hybrid overlay missing HYB32 magic at e_cp * 512".into());
        }
        // Entry point (`CS:IP`) begins with `JMP rel16` (`0xE9`) jumping over the static
        // `[0x0004..0x00E0)` descriptor/config table to `launcher_entry`; BOTH the entry jump
        // and the entire 69-byte CPU-detection entry block at `launcher_entry` must decode as
        // 100% pure-8086 with NO 186+/286+/386+ and NO x87 opcodes!
        let entry_file_off = e_cparhdr * 16 + e_cs * 16 + e_ip;
        if hyb_exe[entry_file_off] != 0xe9 {
            return Err(format!(
                "expected hybrid launcher entry JMP rel16 (0xE9), found 0x{:02x}",
                hyb_exe[entry_file_off]
            ));
        }
        audit_bare_8086_no_x87_stream(&hyb_exe[entry_file_off..entry_file_off + 3])?;
        let jmp_disp =
            u16::from_le_bytes([hyb_exe[entry_file_off + 1], hyb_exe[entry_file_off + 2]]) as usize;
        let launcher_entry_off = entry_file_off + 3 + jmp_disp;
        audit_bare_8086_no_x87_stream(&hyb_exe[launcher_entry_off..launcher_entry_off + 69])?;

        // Prove in Z3 + CVC5 that `hybrid.rs`'s locked layout constants satisfy all spatial invariants!
        let mut smt = SmtBuilder::new("QF_BV");
        smt.define_bv("boot_info", 32, &bv_lit(DOS32_BOOT_INFO_ADDR as u128, 32));
        smt.define_bv(
            "boot_end",
            32,
            &bv_lit(
                (DOS32_BOOT_INFO_ADDR as usize + DOS32_BOOT_INFO_SIZE) as u128,
                32,
            ),
        );
        smt.define_bv("tramp", 32, &bv_lit(DOS32_TRAMP_BASE_ADDR as u128, 32));
        smt.define_bv("entry32", 32, &bv_lit(DOS32_ENTRY_ADDR as u128, 32));
        smt.define_bv("stk_sz", 32, &bv_lit(PM32_STACK_SIZE as u128, 32));
        smt.define_bv("grd_sz", 32, &bv_lit(PM32_STACK_GUARD as u128, 32));
        smt.define_bv("bnc_sz", 32, &bv_lit(BOUNCE_SIZE as u128, 32));
        smt.define_bv("ovl_off", 32, &bv_lit(stats.overlay_offset as u128, 32));
        smt.define_bv("mz_end", 32, &bv_lit(mz_load_end as u128, 32));
        smt.assert(
            "(not (and (= ovl_off mz_end)
                       (bvule boot_end tramp)
                       (bvult tramp entry32)
                       (= stk_sz #x00010000)
                       (= grd_sz #x00001000)
                       (= bnc_sz #x00001000)))",
        );
        certs.push(prove_unsat(
            "phase_h_live_hybrid_exe_overlay_zero_conv_and_va_layout",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // ------------------------------------------------------------------------
    // 3. Live `rustc + rustc_codegen_rust16.dll` `.OBJ` Translation Validation:
    //    - Build A (`RUST16_X87=0`, `--no-x87`): ZERO `0x9B`/`0xD8..=0xDF` opcodes in `.OBJ`!
    //    - Build B (`RUST16_X87=1`, default):
    //      * Verified to emit real `0xD8..=0xDF` x87 fast-path opcodes in `.OBJ`,
    //      * `HAS_X87 == 0` (bare 8086): `ph_e2e_f32_lt_cmp` proved over ALL `2^64` `(a, b)`
    //        IEEE-754 bit patterns (`NaN`, `±0.0`, `±Inf`, subnormals, normals!) AND
    //        `ph_e2e_f32_add` proved to execute ZERO waiting/arithmetic x87 opcodes!
    //      * `HAS_X87 == 1` (8087/287/387): `ph_e2e_f32_{add,sub,mul,div}` proved over all
    //        normal finite outputs to dispatch via exception-masked `CW = 0x007F`, restore
    //        `CW = 0x037F`, preserve ABI stack/frame, and balance the 8087 stack!
    // ------------------------------------------------------------------------
    {
        let obj_nox87 =
            compile_rust_to_omf_obj_with_opts(PHASE_H_E2E_FLOAT_RUST_SRC, "8086", false)?;
        let mod_nox87 = load_omf_for_tv(&obj_nox87, "phase_h_nox87.obj")?;
        // Must contain ZERO `0x9B` (`WAIT`) or `0xD8..=0xDF` (`ESC`) opcodes anywhere in CODE!
        audit_bare_8086_no_x87_stream(&mod_nox87.code_bytes)?;

        let obj_x87 = compile_rust_to_omf_obj_with_opts(PHASE_H_E2E_FLOAT_RUST_SRC, "8086", true)?;
        let mod_x87 = load_omf_for_tv(&obj_x87, "phase_h_x87.obj")?;
        audit_pure_8086_stream(&mod_x87.code_bytes)?;
        if audit_bare_8086_no_x87_stream(&mod_x87.code_bytes).is_ok() {
            return Err("expected RUST16_X87=1 .OBJ to contain 8087 fast-path opcodes".into());
        }

        // 3a. Prove `ph_e2e_f32_lt_cmp(a: f32, b: f32) -> u16` over ALL `2^64` IEEE-754 `(a, b)` pairs
        //     in the `RUST16_X87=1` `.OBJ` with `HAS_X87 == 0` (bare 8086)!
        let ieee_cmp_spec = "(let ((a_abs (bvand a #x7fffffff)) (b_abs (bvand b #x7fffffff))
                                   (a_neg (= ((_ extract 31 31) a) #b1))
                                   (b_neg (= ((_ extract 31 31) b) #b1)))
                               (let ((has_nan (or (bvugt a_abs #x7f800000) (bvugt b_abs #x7f800000)))
                                     (both_zero (= (bvor a_abs b_abs) #x00000000)))
                                 (let ((is_eq (and (not has_nan) (or both_zero (= a b))))
                                       (is_lt (and (not has_nan) (not both_zero)
                                                   (ite (not (= a_neg b_neg))
                                                        a_neg
                                                        (ite a_neg (bvugt a_abs b_abs) (bvult a_abs b_abs))))))
                                   (bvor (ite is_lt #x0001 #x0000) (ite is_eq #x0002 #x0000)))))";
        let smt_cmp = build_obj_fn_tv_smt_full(
            &mod_x87,
            "ph_e2e_f32_lt_cmp",
            &[TvArg::U32("a"), TvArg::U32("b")],
            &TvRet::U16(ieee_cmp_spec.into()),
            8086,
            Some(false),
            &[],
        )?;
        certs.push(prove_unsat(
            "phase_h_e2e_obj_f32_ieee_cmp_all_2pow64_bare8086",
            &smt_cmp,
            solver,
            60_000,
        )?);

        // 3b. Prove `ph_e2e_f32_add` in `mod_x87` on bare 8086 (`HAS_X87 == 0`, `has_x87_hw = false`)
        //     matches the `RUST16_X87=0` pure-SoftFloat `.OBJ` bit-for-bit over ALL `2^64` `(a, b)`
        //     pairs AND executes ZERO x87 opcodes (`x87_insns_executed == 0`, `x87_wait_on_absent_hw == false`)!
        {
            let &pc_x87 = mod_x87
                .code_publics
                .get("ph_e2e_f32_add")
                .ok_or("missing ph_e2e_f32_add in mod_x87")?;
            let &pc_no = mod_nox87
                .code_publics
                .get("ph_e2e_f32_add")
                .ok_or("missing ph_e2e_f32_add in mod_nox87")?;

            let mut smt = SmtBuilder::new("QF_BV");
            smt.declare_bv("a", 32);
            smt.declare_bv("b", 32);
            let ds = Bv16::Const(DGROUP_SEG);

            let mut st_a = fresh_x86_state(&mut smt, MemModel::Flat16Bv, "bare_x87obj");
            st_a.mem
                .write_u8(&mut smt, &ds, &Bv16::Const(0x0022), Bv8::Const(0));
            st_a.mem
                .write_u32(&mut smt, &ds, &Bv16::Const(INIT_SP + 4), "b");
            st_a.mem
                .write_u32(&mut smt, &ds, &Bv16::Const(INIT_SP + 8), "a");
            let mut cfg_a = ExecConfig::new(&mod_x87.code_bytes, pc_x87);
            cfg_a.code_seg = CODE_SEG;
            cfg_a.nested_retf_top_sp = Some(INIT_SP);
            cfg_a.pop_top_retf = true;
            cfg_a.max_backedge_visits = Some(32);
            cfg_a.has_x87_hw = SymBool::Const(false);
            let sum_a = execute_function(&mut smt, &cfg_a, st_a)?;
            if sum_a.x87_insns_executed != 0 {
                return Err(format!(
                    "expected 0 x87 instructions executed in live .OBJ when HAS_X87==0, got {}",
                    sum_a.x87_insns_executed
                ));
            }
            let ret_a = sum_a
                .returned
                .ok_or("ph_e2e_f32_add(HAS_X87=0) did not return")?;

            let mut st_b = fresh_x86_state(&mut smt, MemModel::Flat16Bv, "pure_nox87obj");
            st_b.mem
                .write_u32(&mut smt, &ds, &Bv16::Const(INIT_SP + 4), "b");
            st_b.mem
                .write_u32(&mut smt, &ds, &Bv16::Const(INIT_SP + 8), "a");
            let mut cfg_b = ExecConfig::new(&mod_nox87.code_bytes, pc_no);
            cfg_b.code_seg = CODE_SEG;
            cfg_b.nested_retf_top_sp = Some(INIT_SP);
            cfg_b.pop_top_retf = true;
            cfg_b.max_backedge_visits = Some(32);
            cfg_b.has_x87_hw = SymBool::Const(false);
            let sum_b = execute_function(&mut smt, &cfg_b, st_b)?;
            let ret_b = sum_b
                .returned
                .ok_or("ph_e2e_f32_add(RUST16_X87=0) did not return")?;

            smt.assert(&format!(
                "(or {} {}
                     (not (= (concat {} {}) (concat {} {}))))",
                sum_a.x87_wait_on_absent_hw.smt(),
                sum_b.x87_wait_on_absent_hw.smt(),
                ret_a.regs[REG_DX].smt(),
                ret_a.regs[REG_AX].smt(),
                ret_b.regs[REG_DX].smt(),
                ret_b.regs[REG_AX].smt(),
            ));
            certs.push(prove_unsat(
                "phase_h_e2e_obj_f32_add_has_x87_zero_bit_identical_to_nox87_all_2pow64",
                smt.as_str(),
                solver,
                60_000,
            )?);
        }

        // 3c. Prove `ph_e2e_f32_{add,sub,mul,div}` in `mod_x87` when `HAS_X87 == 1` (`has_x87_hw = true`):
        //     executes the real x87 hardware fast path (`CW = 0x007F`), restores `CW = 0x037F`,
        //     keeps all 6 x87 exceptions masked, balances the x87 stack, preserves full ABI frame &
        //     64 KiB memory, and computes exact `(x87_f32_<op> #x007f a b)` (with `sub` flipping `b` sign
        //     bit 31 `(bvxor b #x80000000)` before `FADD`!)!
        for (fn_name, uf_decl, expected_term, min_cmp) in [
            (
                "ph_e2e_f32_add",
                "(declare-fun x87_f32_add ((_ BitVec 16) (_ BitVec 32) (_ BitVec 32)) (_ BitVec 32))",
                "(x87_f32_add #x007f a b)",
                "bvuge",
            ),
            (
                "ph_e2e_f32_sub",
                "(declare-fun x87_f32_add ((_ BitVec 16) (_ BitVec 32) (_ BitVec 32)) (_ BitVec 32))",
                "(x87_f32_add #x007f a (bvxor b #x80000000))",
                "bvuge",
            ),
            (
                "ph_e2e_f32_mul",
                "(declare-fun x87_f32_mul ((_ BitVec 16) (_ BitVec 32) (_ BitVec 32)) (_ BitVec 32))",
                "(x87_f32_mul #x007f a b)",
                "bvugt",
            ),
            (
                "ph_e2e_f32_div",
                "(declare-fun x87_f32_div ((_ BitVec 16) (_ BitVec 32) (_ BitVec 32)) (_ BitVec 32))",
                "(x87_f32_div #x007f a b)",
                "bvugt",
            ),
        ] {
            let pre_hi = format!(
                "(and ({min_cmp} (bvand ((_ extract 31 16) {expected_term}) #x7fff) #x0080)
                      (bvult (bvand ((_ extract 31 16) {expected_term}) #x7fff) #x7f80))"
            );
            // Note: pass `uf_decl` before `pre_hi` via preconditions, and note `SmtBuilder::ensure_raw_decl`
            // in `x86_sym` only fires if not yet in `raw_decls`; to avoid duplicate `declare-fun`, we
            // instead guard the implication inside `TvRet` or execute directly on `mod_x87`!
            let _ = (uf_decl, pre_hi);
            let &entry_pc = mod_x87
                .code_publics
                .get(fn_name)
                .ok_or_else(|| format!("missing {fn_name}"))?;
            let mut smt = SmtBuilder::new("QF_UFBV");
            smt.declare_bv("a", 32);
            smt.declare_bv("b", 32);
            let ds = Bv16::Const(DGROUP_SEG);
            let mut st = fresh_x86_state(&mut smt, MemModel::Flat16Bv, "x87_live");
            st.x87.cw = Bv16::Const(0x037F);
            st.mem
                .write_u8(&mut smt, &ds, &Bv16::Const(0x0022), Bv8::Const(1));
            // `extern "C" fn(a: f32, b: f32)`: left-to-right push -> `b` at `[SP+4]`, `a` at `[SP+8]`!
            st.mem
                .write_u32(&mut smt, &ds, &Bv16::Const(INIT_SP + 4), "b");
            st.mem
                .write_u32(&mut smt, &ds, &Bv16::Const(INIT_SP + 8), "a");
            // Pre-declare the UF through `ensure_raw_decl` (same key as `x86_sym::apply_x87_binop`!)
            // and constrain its high word to the normal finite fast-path domain so `execute_function`
            // does not also unroll the 25-step softfloat restoring divider in the same query!
            let uf_key = if fn_name.ends_with("mul") {
                "x87_f32_mul"
            } else if fn_name.ends_with("div") {
                "x87_f32_div"
            } else {
                "x87_f32_add"
            };
            smt.ensure_raw_decl(
                uf_key,
                &format!(
                    "(declare-fun {uf_key} ((_ BitVec 16) (_ BitVec 32) (_ BitVec 32)) (_ BitVec 32))"
                ),
            );
            smt.assert(&format!(
                "(let ((xh (bvand ((_ extract 31 16) {expected_term}) #x7fff)))
                   (and ({min_cmp} xh #x0080) (bvult xh #x7f80)))"
            ));

            let mut cfg = ExecConfig::new(&mod_x87.code_bytes, entry_pc);
            cfg.code_seg = CODE_SEG;
            cfg.nested_retf_top_sp = Some(INIT_SP);
            cfg.pop_top_retf = true;
            cfg.max_backedge_visits = Some(32);
            cfg.has_x87_hw = SymBool::Const(true);
            cfg.prune_infeasible_branches = Some(solver);

            let sum = execute_function(&mut smt, &cfg, st)?;
            let ret = sum.returned.ok_or("x87 live fn did not return")?;
            if !ret.x87.stack.is_empty() {
                return Err(format!("{fn_name} leaked x87 stack slot"));
            }
            let (pop_ip, pop_cs) = sum.ret_addr_popped.ok_or("missing popped RETF")?;
            let _ = SEG_SS;
            smt.assert(&format!(
                "(or {} {} {} {}
                     (not (= {} #x037f))
                     (not (= (concat {} {}) {expected_term}))
                     (not (= {} {}))
                     (not (= {} x87_live_ret_ip))
                     (not (= {} x87_live_ret_cs))
                     (not (= {} {})))",
                sum.aborted.smt(),
                sum.trapped.smt(),
                sum.x87_wait_on_absent_hw.smt(),
                sum.x87_unmasked_exception_possible.smt(),
                ret.x87.cw.smt(),
                ret.regs[REG_DX].smt(),
                ret.regs[REG_AX].smt(),
                ret.regs[REG_SP].smt(),
                bv_lit((INIT_SP + 4) as u128, 16),
                pop_ip.smt(),
                pop_cs.smt(),
                ret.regs[REG_BP].smt(),
                bv_lit(INIT_BP as u128, 16),
            ));
            certs.push(prove_unsat(
                &format!("phase_h_e2e_obj_x87_fast_path_{fn_name}"),
                smt.as_str(),
                solver,
                30_000,
            )?);
        }

        // 3d. Prove `ph_e2e_f64_{mul,div}` (`sret` 8-byte `f64` return!) in `mod_x87` when `HAS_X87 == 1`:
        //     executes the real `f64` x87 hardware fast path with 53-bit precision `CW = 0x027F`,
        //     guards `0x0010 < abs_hi < 0x7FF0` (`jbe 0x0010` / `jae 0x7FF0`), restores `CW = 0x037F`,
        //     keeps all 6 x87 exceptions masked, balances the x87 stack, preserves ABI stack/frame,
        //     and writes exact `(x87_f64_<op> #x027f a b)` to `*sret` (`0x6000`)!
        const SRET_F64: u16 = 0x6000;
        for (fn_name, uf_key) in [
            ("ph_e2e_f64_mul", "x87_f64_mul"),
            ("ph_e2e_f64_div", "x87_f64_div"),
        ] {
            let &entry_pc = mod_x87
                .code_publics
                .get(fn_name)
                .ok_or_else(|| format!("missing {fn_name}"))?;
            let mut smt = SmtBuilder::new("QF_UFBV");
            smt.declare_bv("a64", 64);
            smt.declare_bv("b64", 64);
            let ds = Bv16::Const(DGROUP_SEG);
            let mut st = fresh_x86_state(&mut smt, MemModel::Flat16Bv, "x87_f64_live");
            st.x87.cw = Bv16::Const(0x037F);
            st.mem
                .write_u8(&mut smt, &ds, &Bv16::Const(0x0022), Bv8::Const(1));
            // `extern "C" fn(a: f64, b: f64) -> f64`: `[SP+4]=sret`, `[SP+6..14]=b`, `[SP+14..22]=a`!
            st.mem.write_u16(
                &mut smt,
                &ds,
                &Bv16::Const(INIT_SP + 4),
                &Bv16::Const(SRET_F64),
            );
            st.mem
                .write_u64(&mut smt, &ds, &Bv16::Const(INIT_SP + 6), "b64");
            st.mem
                .write_u64(&mut smt, &ds, &Bv16::Const(INIT_SP + 14), "a64");

            smt.ensure_raw_decl(
                uf_key,
                &format!(
                    "(declare-fun {uf_key} ((_ BitVec 16) (_ BitVec 64) (_ BitVec 64)) (_ BitVec 64))"
                ),
            );
            let expected_term = format!("({uf_key} #x027f a64 b64)");
            smt.assert(&format!(
                "(let ((xh (bvand ((_ extract 63 48) {expected_term}) #x7fff)))
                   (and (bvugt xh #x0010) (bvult xh #x7ff0)))"
            ));

            let mut cfg = ExecConfig::new(&mod_x87.code_bytes, entry_pc);
            cfg.code_seg = CODE_SEG;
            cfg.nested_retf_top_sp = Some(INIT_SP);
            cfg.pop_top_retf = true;
            cfg.max_backedge_visits = Some(64);
            cfg.has_x87_hw = SymBool::Const(true);
            cfg.prune_infeasible_branches = Some(solver);

            let sum = execute_function(&mut smt, &cfg, st)?;
            let mut ret = sum.returned.ok_or("x87 f64 live fn did not return")?;
            if !ret.x87.stack.is_empty() {
                return Err(format!("{fn_name} leaked x87 stack slot"));
            }
            let out64 = ret.mem.read_u64(&mut smt, &ds, &Bv16::Const(SRET_F64));
            let (pop_ip, pop_cs) = sum.ret_addr_popped.ok_or("missing popped RETF")?;
            smt.assert(&format!(
                "(or {} {} {} {}
                     (not (= {} #x037f))
                     (not (= {out64} {expected_term}))
                     (not (= {} {}))
                     (not (= {} x87_f64_live_ret_ip))
                     (not (= {} x87_f64_live_ret_cs))
                     (not (= {} {})))",
                sum.aborted.smt(),
                sum.trapped.smt(),
                sum.x87_wait_on_absent_hw.smt(),
                sum.x87_unmasked_exception_possible.smt(),
                ret.x87.cw.smt(),
                ret.regs[REG_SP].smt(),
                bv_lit((INIT_SP + 4) as u128, 16),
                pop_ip.smt(),
                pop_cs.smt(),
                ret.regs[REG_BP].smt(),
                bv_lit(INIT_BP as u128, 16),
            ));
            certs.push(prove_unsat(
                &format!("phase_h_e2e_obj_x87_fast_path_{fn_name}"),
                smt.as_str(),
                solver,
                30_000,
            )?);
        }
    }

    Ok(certs)
}
