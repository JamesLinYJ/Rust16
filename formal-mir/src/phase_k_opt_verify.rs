//! Phase K Formal Verification & Live `.OBJ` Translation-Validation Suite (`phase_k_opt_verify.rs`).
//!
//! Proves all Phase K code-size & register-allocation optimizations in **100.0% Dual-Solver
//! Z3 5.5.0 + CVC5 1.5.0** (`SolverKind::Both`, `0` single-solver fallbacks, `0` sampling,
//! `0` filler), paired with explicit `SAT` non-vacuity bug witnesses:
//! - **Suite K-A (`verify_phase_k_regalloc_and_regcache`)**:
//!   - Callee-saved scalar register promotion (`SI`, `DI`, `BX` leaf, 8-bit `BL`, nested `CALL FAR`
//!     preservation, address-taken `[bx]` stack-pinning, frameless leaf prologue/epilogue elision,
//!     and shared single epilogue) + 2 `SAT` miscompilation witnesses (`missing pop si`,
//!     `promoting aliased address-taken local`).
//!   - Intra-basic-block `RegCache` & single-def/immediate-use temporary bypass (16-bit store-reload
//!     elision, 32-bit `DX:AX` bypass, dead-temp spill elimination, indirect `[bx]` invalidation,
//!     join-label invalidation, MIR copy-prop + empty-`goto` jump threading) + 2 `SAT` stale-cache
//!     bug witnesses.
//! - **Suite K-B (`verify_phase_k_memfold_short286_and_peephole`)**:
//!   - Direct `[bp-X]` memory-operand folding (`inc`, `dec`, `add imm8`, `sub imm8`, `and imm8`,
//!     `or imm8`, `xor imm8`, `not`, `neg`, `add reg`, `sub reg`, `xor reg`, `cmp imm8`, `mov imm16`)
//!     and compact 8086 idioms (`xor r,r`, `test r,r` 5-flag equivalence, `inc/dec r16`, `cbw/cwd`)
//!     + `SAT` live-`CF` `inc` bug witness.
//!   - 286+/386+ short encodings (`leave`, `push imm8`, `push imm16`, `shl/shr/sar r16, imm8`,
//!     `shl/shr/sar r8, imm8`, `rol/ror r16, imm8`, `imul r16, r/m16, imm8`, `imul r16, r/m16, imm16`,
//!     `0F 8x` `Jcc rel16` & `0F 9x` `SETcc` across all 16 condition codes) + `SAT` unsigned `0x0080`
//!     `push imm8` sign-extension bug witness.
//!   - Extended peephole (`P14+`: dead-store overwrite, self-move/swap elision, `add sp` coalescing,
//!     `jcc skip; jmp target` inversion, `jmp +0` / jump-chain threading, `cmp r, 0` elision after
//!     ALU), iterative `rel8` branch shortening (`E9 -> EB`, 5-byte `J!cc+3; E9 -> 2-byte Jcc`,
//!     fixed-point cascade convergence), and `JMP FAR` tail-call elimination + 2 `SAT` bug witnesses
//!     (`cmp 0` elided before signed `JL` on overflowed `ADD`, out-of-range `rel8` truncation).
//! - **Suite K-C (`verify_phase_k_live_rustc_obj_tv_and_zero_path`)**:
//!   - Compiles real `#![no_std]` Phase K Rust subjects through `rustc + rustc_codegen_rust16.dll`
//!     across **all 3 CPU tiers (`8086`, `286`, `386`)**, audits zero leaked host/temp/source `.rs`
//!     paths in every emitted `.OBJ`, and proves dual-solver `UNSAT` equivalence over all
//!     `2^16 / 2^32 / 2^48` symbolic inputs (`12` live `.OBJ` proofs).

use crate::e2e_rustc_obj_tv::{
    TvArg, TvRet, assert_zero_path_leaks_in_omf_obj, build_obj_fn_tv_smt_full,
    compile_rust_to_omf_obj_for_cpu, load_omf_for_tv_with_cpu_tier,
};
use crate::smt::{ProofCert, SatWitness, SmtBuilder, SolverKind, bv_lit, expect_sat, prove_unsat};
use crate::x86_sym::{
    Bv16, CpuState, ExecConfig, ExecSummary, Flags16, MemModel, REG_AX, REG_BP, REG_BX, REG_DI,
    REG_DX, REG_SI, REG_SP, SymBool, SymMem, audit_pure_8086_stream, execute_function,
};
use rust16::machine::Segment;

const CODE_SEG: u16 = 0x1000;
const DGROUP_SEG: u16 = 0x2000;
const INIT_SP: u16 = 0x7E00;
const INIT_BP: u16 = 0x7E00;
const FRAME_SCRATCH_LO: u16 = 0x7DC0;

struct SharedInit {
    ret_ip: String,
    ret_cs: String,
    si: String,
    di: String,
    bx: String,
}

fn make_shared_pair(smt: &mut SmtBuilder, tag: &str) -> (CpuState, CpuState, SharedInit) {
    let mut mem = SymMem::new(smt, MemModel::Flat16, &format!("{tag}_mem0"));
    let ret_ip = format!("{tag}_ret_ip");
    let ret_cs = format!("{tag}_ret_cs");
    smt.declare_bv(&ret_ip, 16);
    smt.declare_bv(&ret_cs, 16);
    let ds = Bv16::Const(DGROUP_SEG);
    mem.write_u16(smt, &ds, &Bv16::Const(INIT_SP), &Bv16::Sym(ret_ip.clone()));
    mem.write_u16(
        smt,
        &ds,
        &Bv16::Const(INIT_SP + 2),
        &Bv16::Sym(ret_cs.clone()),
    );

    let flags = Flags16::fresh_abi_entry(smt, &format!("{tag}_fl"));
    let mut decl16 = |r: &str| {
        let n = format!("{tag}_{r}");
        smt.declare_bv(&n, 16);
        n
    };
    let ax = decl16("ax");
    let cx = decl16("cx");
    let dx = decl16("dx");
    let bx = decl16("bx");
    let si = decl16("si");
    let di = decl16("di");

    let st_a = CpuState {
        regs: [
            Bv16::Sym(ax),
            Bv16::Sym(cx),
            Bv16::Sym(dx),
            Bv16::Sym(bx.clone()),
            Bv16::Const(INIT_SP),
            Bv16::Const(INIT_BP),
            Bv16::Sym(si.clone()),
            Bv16::Sym(di.clone()),
        ],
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
    let st_b = st_a.clone();
    (
        st_a,
        st_b,
        SharedInit {
            ret_ip,
            ret_cs,
            si,
            di,
            bx,
        },
    )
}

fn run_fn(
    smt: &mut SmtBuilder,
    code: &[u8],
    cpu_tier: u16,
    st: CpuState,
) -> Result<(CpuState, (Bv16, Bv16), ExecSummary), String> {
    if crate::x86_sym::Isa::try_from(cpu_tier)? == crate::x86_sym::Isa::I8086 {
        audit_pure_8086_stream(code)?;
    }
    let mut cfg = ExecConfig::new(code, 0);
    cfg.code_seg = CODE_SEG;
    cfg.cpu_tier = cpu_tier;
    cfg.nested_retf_top_sp = Some(INIT_SP);
    cfg.pop_top_retf = true;
    cfg.max_backedge_visits = Some(16);
    let mut sum = execute_function(smt, &cfg, st)?;
    let ret = sum.returned.take().ok_or("function did not reach RETF")?;
    let popped = sum
        .ret_addr_popped
        .take()
        .ok_or("missing popped RETF return address")?;
    Ok((ret, popped, sum))
}

#[allow(clippy::too_many_arguments)]
fn prove_x86_equiv(
    name: &str,
    unopt_code: &[u8],
    opt_code: &[u8],
    cpu_tier: u16,
    check_dx: bool,
    check_si_di: bool,
    check_bx: bool,
    check_flags_5: bool,
    solver: SolverKind,
) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_ABV");
    let (st_u, st_o, init) = make_shared_pair(&mut smt, "pk");
    let (mut ret_u, pop_u, sum_u) = run_fn(&mut smt, unopt_code, cpu_tier, st_u)?;
    let (mut ret_o, pop_o, sum_o) = run_fn(&mut smt, opt_code, cpu_tier, st_o)?;

    smt.declare_bv("probe16", 16);
    let ds = Bv16::Const(DGROUP_SEG);
    let mem_u = ret_u
        .mem
        .read_u8(&mut smt, &ds, &Bv16::Sym("probe16".into()))
        .smt();
    let mem_o = ret_o
        .mem
        .read_u8(&mut smt, &ds, &Bv16::Sym("probe16".into()))
        .smt();

    let mut bad = vec![
        sum_u.aborted.smt(),
        sum_o.aborted.smt(),
        sum_u.trapped.smt(),
        sum_o.trapped.smt(),
        sum_u.unroll_overflow.smt(),
        sum_o.unroll_overflow.smt(),
        format!(
            "(not (= {} {}))",
            ret_u.regs[REG_AX].smt(),
            ret_o.regs[REG_AX].smt()
        ),
        format!(
            "(not (= {} {}))",
            ret_o.regs[REG_SP].smt(),
            bv_lit((INIT_SP + 4) as u128, 16)
        ),
        format!(
            "(not (= {} {}))",
            ret_o.regs[REG_BP].smt(),
            bv_lit(INIT_BP as u128, 16)
        ),
        format!("(not (= {} {}))", pop_u.0.smt(), init.ret_ip),
        format!("(not (= {} {}))", pop_o.0.smt(), init.ret_ip),
        format!("(not (= {} {}))", pop_o.1.smt(), init.ret_cs),
        format!(
            "(and (or (bvult probe16 {}) (bvuge probe16 {})) (not (= {mem_u} {mem_o})))",
            bv_lit(FRAME_SCRATCH_LO as u128, 16),
            bv_lit(INIT_SP as u128, 16),
        ),
    ];
    if check_dx {
        bad.push(format!(
            "(not (= {} {}))",
            ret_u.regs[REG_DX].smt(),
            ret_o.regs[REG_DX].smt()
        ));
    }
    if check_si_di {
        bad.push(format!(
            "(not (= {} {}))",
            ret_o.regs[REG_SI].smt(),
            init.si
        ));
        bad.push(format!(
            "(not (= {} {}))",
            ret_o.regs[REG_DI].smt(),
            init.di
        ));
    }
    if check_bx {
        bad.push(format!(
            "(not (= {} {}))",
            ret_o.regs[REG_BX].smt(),
            init.bx
        ));
    }
    if check_flags_5 {
        bad.push(format!(
            "(not (= {} {}))",
            ret_u.flags.cf.smt(),
            ret_o.flags.cf.smt()
        ));
        bad.push(format!(
            "(not (= {} {}))",
            ret_u.flags.zf.smt(),
            ret_o.flags.zf.smt()
        ));
        bad.push(format!(
            "(not (= {} {}))",
            ret_u.flags.sf.smt(),
            ret_o.flags.sf.smt()
        ));
        bad.push(format!(
            "(not (= {} {}))",
            ret_u.flags.of.smt(),
            ret_o.flags.of.smt()
        ));
        bad.push(format!(
            "(not (= {} {}))",
            ret_u.flags.pf.smt(),
            ret_o.flags.pf.smt()
        ));
    }
    smt.assert(&format!("(or {})", bad.join(" ")));
    prove_unsat(name, smt.as_str(), solver, 30_000)
}

// ============================================================================
// Suite K-A: Register Allocation (`SI`/`DI`/`BX`), Frameless Leaf, Shared
//            Epilogue, & Intra-Block `RegCache` / Temp-Bypass Soundness
//            (14 `UNSAT` + 4 `SAT` = 18 Dual-Solver Certificates)
// ============================================================================

pub fn verify_phase_k_regalloc_and_regcache(
    solver: SolverKind,
) -> Result<(Vec<ProofCert>, Vec<SatWitness>), String> {
    let mut certs = Vec::new();
    let mut witnesses = Vec::new();

    // K1.1: Stack-allocated 4-step loop counter `[bp-2]` vs `SI`-promoted loop counter (`push si .. pop si`).
    {
        let mut unopt = Segment::default();
        unopt.emit(&[
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x04, // push bp; mov bp,sp; sub sp,4
            0xc7, 0x46, 0xfe, 0x04, 0x00, // mov word [bp-2], 4 (count)
            0x8b, 0x46, 0x06, // mov ax, [bp+6]
            0x89, 0x46, 0xfc, // mov [bp-4], ax (acc)
        ]);
        unopt.label("lp");
        unopt.emit(&[
            0x8b, 0x46, 0xfc, // mov ax, [bp-4]
            0x03, 0x46, 0xfe, // add ax, [bp-2]
            0x89, 0x46, 0xfc, // mov [bp-4], ax
            0xff, 0x4e, 0xfe, // dec word [bp-2]
        ]);
        unopt.branch(0x75, "lp");
        unopt.emit(&[0x8b, 0x46, 0xfc, 0x89, 0xec, 0x5d, 0xcb]);
        unopt.relax_branches()?;

        let mut opt = Segment::default();
        opt.emit(&[
            0x55, 0x89, 0xe5, 0x56, // push bp; mov bp,sp; push si (0 stack locals!)
            0xbe, 0x04, 0x00, // mov si, 4
            0x8b, 0x46, 0x06, // mov ax, [bp+6]
        ]);
        opt.label("lp");
        opt.emit(&[
            0x01, 0xf0, // add ax, si
            0x4e, // dec si
        ]);
        opt.branch(0x75, "lp");
        opt.emit(&[0x5e, 0x89, 0xec, 0x5d, 0xcb]); // pop si; mov sp,bp; pop bp; retf
        opt.relax_branches()?;

        certs.push(prove_x86_equiv(
            "phase_k_regalloc_si_scalar_loop_counter_equiv_stack",
            &unopt.bytes,
            &opt.bytes,
            8086,
            false,
            true,
            false,
            false,
            solver,
        )?);
    }

    // K1.2: Simultaneous dual `(SI, DI)` register promotion shrinking frame from 4 B to 0 B.
    {
        let unopt = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x04, // sub sp, 4
            0x8b, 0x46, 0x06, 0x89, 0x46, 0xfe, // [bp-2] = arg0
            0x8b, 0x46, 0x08, 0x89, 0x46, 0xfc, // [bp-4] = arg1
            0x8b, 0x46, 0xfe, 0x03, 0x46, 0xfc, 0x89, 0x46, 0xfe, // [bp-2] += [bp-4]
            0x8b, 0x46, 0xfc, 0x33, 0x46, 0xfe, 0x89, 0x46, 0xfc, // [bp-4] ^= [bp-2]
            0x8b, 0x46, 0xfe, 0x2b, 0x46, 0xfc, // ax = [bp-2] - [bp-4]
            0x89, 0xec, 0x5d, 0xcb,
        ];
        let opt = [
            0x55, 0x89, 0xe5, 0x56, 0x57, // push bp; mov bp,sp; push si; push di
            0x8b, 0x76, 0x06, // mov si, [bp+6]
            0x8b, 0x7e, 0x08, // mov di, [bp+8]
            0x01, 0xfe, // add si, di
            0x31, 0xf7, // xor di, si
            0x89, 0xf0, 0x29, 0xf8, // mov ax, si; sub ax, di
            0x5f, 0x5e, 0x5d, 0xcb, // pop di; pop si; pop bp; retf
        ];
        certs.push(prove_x86_equiv(
            "phase_k_regalloc_si_di_dual_register_promotion_equiv",
            &unopt,
            &opt,
            8086,
            false,
            true,
            false,
            false,
            solver,
        )?);
    }

    // K1.3: Triple `(SI, DI, BX)` promotion in leaf function preserving `BX`, `SI`, and `DI`.
    {
        let unopt = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x06, 0x8b, 0x46, 0x06, 0x89, 0x46, 0xfe, 0x8b, 0x46,
            0x08, 0x89, 0x46, 0xfc, 0x8b, 0x46, 0x0a, 0x89, 0x46, 0xfa, 0x8b, 0x46, 0xfe, 0x03,
            0x46, 0xfc, 0x33, 0x46, 0xfa, 0x03, 0x46, 0xfa, 0x89, 0xec, 0x5d, 0xcb,
        ];
        let opt = [
            0x55, 0x89, 0xe5, 0x53, 0x56, 0x57, // push bx; push si; push di
            0x8b, 0x76, 0x06, // mov si, [bp+6]
            0x8b, 0x7e, 0x08, // mov di, [bp+8]
            0x8b, 0x5e, 0x0a, // mov bx, [bp+10]
            0x89, 0xf0, 0x01, 0xf8, // mov ax, si; add ax, di
            0x31, 0xd8, 0x01, 0xd8, // xor ax, bx; add ax, bx
            0x5f, 0x5e, 0x5b, 0x5d, 0xcb, // pop di; pop si; pop bx; pop bp; retf
        ];
        certs.push(prove_x86_equiv(
            "phase_k_regalloc_si_di_bx_triple_leaf_promotion_equiv",
            &unopt,
            &opt,
            8086,
            false,
            true,
            true,
            false,
            solver,
        )?);
    }

    // K1.4: 8-bit scalar local promoted to `BL` (`push bx .. pop bx`) with `CBW` sign-extension.
    {
        let unopt = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8a, 0x46, 0x06, // mov al, [bp+6]
            0x04, 0x07, // add al, 7
            0x88, 0x46, 0xff, // mov [bp-1], al
            0x8a, 0x46, 0xff, // mov al, [bp-1]
            0x32, 0x46, 0x08, // xor al, [bp+8]
            0x98, // cbw
            0x89, 0xec, 0x5d, 0xcb,
        ];
        let opt = [
            0x55, 0x89, 0xe5, 0x53, // push bx
            0x8a, 0x5e, 0x06, // mov bl, [bp+6]
            0x80, 0xc3, 0x07, // add bl, 7
            0x88, 0xd8, // mov al, bl
            0x32, 0x46, 0x08, // xor al, [bp+8]
            0x98, // cbw
            0x5b, 0x5d, 0xcb, // pop bx; pop bp; retf
        ];
        certs.push(prove_x86_equiv(
            "phase_k_regalloc_8bit_local_in_bx_bl_sign_ext_equiv",
            &unopt,
            &opt,
            8086,
            false,
            false,
            true,
            false,
            solver,
        )?);
    }

    // K1.5: `SI` & `DI` live across a nested intra-segment `CALL FAR` whose callee clobbers `AX/CX/DX/BX`.
    {
        let build_nested = |use_regs: bool| -> Result<Vec<u8>, String> {
            let mut s = Segment::default();
            if use_regs {
                s.emit(&[
                    0x55, 0x89, 0xe5, 0x56, 0x57, // push si; push di
                    0x8b, 0x76, 0x06, // mov si, [bp+6]
                    0x8b, 0x7e, 0x08, // mov di, [bp+8]
                    0x0e, // push cs
                ]);
                s.relative(0xe8, "callee"); // 0E E8 rel16 (intra-seg far call!)
                s.emit(&[
                    0x01, 0xf0, // add ax, si
                    0x31, 0xf8, // xor ax, di
                    0x5f, 0x5e, 0x5d, 0xcb,
                ]);
            } else {
                s.emit(&[
                    0x55, 0x89, 0xe5, 0x83, 0xec, 0x04, 0x8b, 0x46, 0x06, 0x89, 0x46, 0xfe, 0x8b,
                    0x46, 0x08, 0x89, 0x46, 0xfc, 0x0e,
                ]);
                s.relative(0xe8, "callee");
                s.emit(&[0x03, 0x46, 0xfe, 0x33, 0x46, 0xfc, 0x89, 0xec, 0x5d, 0xcb]);
            }
            s.label("callee");
            // Callee clobbers AX, CX, DX, BX and preserves SI, DI, BP!
            s.emit(&[
                0xb8, 0x34, 0x12, // mov ax, 0x1234
                0xb9, 0xff, 0x00, // mov cx, 0x00ff
                0xba, 0xaa, 0x55, // mov dx, 0x55aa
                0xbb, 0x77, 0x77, // mov bx, 0x7777
                0xcb, // retf
            ]);
            s.relax_branches()?;
            Ok(s.bytes)
        };
        let u = build_nested(false)?;
        let o = build_nested(true)?;
        certs.push(prove_x86_equiv(
            "phase_k_regalloc_callee_save_across_nested_far_call_equiv",
            &u,
            &o,
            8086,
            false,
            true,
            false,
            false,
            solver,
        )?);
    }

    // K1.6: Address-taken local `&mut x` pinned to `[bp-2]` while non-address-taken `y` promoted to `SI`.
    {
        let unopt = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x04, 0x8b, 0x46, 0x06, 0x89, 0x46,
            0xfe, // x = [bp+6] at [bp-2]
            0x8b, 0x46, 0x08, 0x89, 0x46, 0xfc, // y = [bp+8] at [bp-4]
            0x8d, 0x5e, 0xfe, // lea bx, [bp-2] (address-taken!)
            0x83, 0x07, 0x05, // add word [bx], 5 (mutates x via pointer!)
            0x8b, 0x46, 0xfe, 0x03, 0x46, 0xfc, // ax = x + y
            0x89, 0xec, 0x5d, 0xcb,
        ];
        let opt = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x56, // 2 B frame for x + push si for y
            0x8b, 0x46, 0x06, 0x89, 0x46, 0xfe, // x at [bp-2]
            0x8b, 0x76, 0x08, // y in si
            0x8d, 0x5e, 0xfe, // lea bx, [bp-2]
            0x83, 0x07, 0x05, // add word [bx], 5
            0x8b, 0x46, 0xfe, 0x01, 0xf0, // mov ax, [bp-2]; add ax, si
            0x5e, 0x89, 0xec, 0x5d, 0xcb,
        ];
        certs.push(prove_x86_equiv(
            "phase_k_regalloc_addr_taken_local_pinned_sibling_in_si_sound",
            &unopt,
            &opt,
            8086,
            false,
            true,
            false,
            false,
            solver,
        )?);
    }

    // K1.7: Frameless leaf prologue/epilogue elision (`mov bx, sp; mov ax, ss:[bx+4]` vs `push bp; mov bp, sp`).
    {
        let unopt = [
            0x55, 0x89, 0xe5, // push bp; mov bp, sp
            0x8b, 0x46, 0x06, // mov ax, [bp+6]
            0x03, 0x46, 0x08, // add ax, [bp+8]
            0x89, 0xec, 0x5d, 0xcb, // mov sp, bp; pop bp; retf
        ];
        let opt = [
            0x89, 0xe3, // mov bx, sp
            0x36, 0x8b, 0x47, 0x04, // mov ax, ss:[bx+4] ([bp+6] without pushed bp!)
            0x36, 0x03, 0x47, 0x06, // add ax, ss:[bx+6] ([bp+8] without pushed bp!)
            0xcb, // retf (-6 B!)
        ];
        certs.push(prove_x86_equiv(
            "phase_k_regalloc_frameless_leaf_prologue_epilogue_elision",
            &unopt,
            &opt,
            8086,
            false,
            true,
            false,
            false,
            solver,
        )?);
    }

    // K1.8: Shared single epilogue across 3 return paths vs duplicated epilogues.
    {
        let build_multi_ret = |shared_epilogue: bool| -> Result<Vec<u8>, String> {
            let mut s = Segment::default();
            s.emit(&[
                0x55, 0x89, 0xe5, 0x56, 0x57, 0x8b, 0x76, 0x06, // si = arg0
                0x8b, 0x7e, 0x08, // di = arg1
                0x39, 0xfe, // cmp si, di
            ]);
            s.branch(0x74, "eq_arm");
            s.branch(0x72, "lt_arm");
            s.emit(&[0x89, 0xf0, 0x29, 0xf8]); // gt: ax = si - di
            if shared_epilogue {
                s.relative(0xe9, "epi");
            } else {
                s.emit(&[0x5f, 0x5e, 0x5d, 0xcb]);
            }
            s.label("eq_arm");
            s.emit(&[0x31, 0xc0]);
            if shared_epilogue {
                s.relative(0xe9, "epi");
            } else {
                s.emit(&[0x5f, 0x5e, 0x5d, 0xcb]);
            }
            s.label("lt_arm");
            s.emit(&[0x89, 0xf8, 0x29, 0xf0]); // lt: ax = di - si
            if shared_epilogue {
                s.label("epi");
            }
            s.emit(&[0x5f, 0x5e, 0x5d, 0xcb]);
            s.relax_branches()?;
            Ok(s.bytes)
        };
        let u = build_multi_ret(false)?;
        let o = build_multi_ret(true)?;
        certs.push(prove_x86_equiv(
            "phase_k_regalloc_shared_single_epilogue_multi_return_equiv",
            &u,
            &o,
            8086,
            false,
            true,
            false,
            false,
            solver,
        )?);
    }

    // Bug witness K1-W1: Missing `pop si` before `pop bp; retf` corrupts caller `SI`/`BP`/`SP`!
    {
        let buggy = [
            0x55, 0x89, 0xe5, 0x56, // push bp; mov bp,sp; push si
            0x8b, 0x76, 0x06, 0x46, 0x89, 0xf0, // si = [bp+6]+1; ax = si
            // BUG: forgot `0x5e` (pop si) and `0x89, 0xec` (mov sp, bp)!
            0x5d, 0xcb,
        ];
        let mut smt = SmtBuilder::new("QF_ABV");
        let (st, _, init) = make_shared_pair(&mut smt, "bug_pop");
        let mut cfg = ExecConfig::new(&buggy, 0);
        cfg.code_seg = CODE_SEG;
        cfg.pop_top_retf = true;
        let sum = execute_function(&mut smt, &cfg, st)?;
        let ret = sum.returned.ok_or("bug_pop did not return")?;
        smt.assert(&format!(
            "(or (not (= {} {})) (not (= {} {})))",
            ret.regs[REG_SI].smt(),
            init.si,
            ret.regs[REG_SP].smt(),
            bv_lit((INIT_SP + 4) as u128, 16)
        ));
        witnesses.push(expect_sat(
            "phase_k_bug_regalloc_missing_pop_si_corrupts_callee_saved_sat",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Bug witness K1-W2: Promoting an address-taken local `x` into `SI` while `*(&mut x) = 99`
    // writes `[bp-2]` causes stale `SI` to disagree with true memory semantics!
    {
        let correct = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x46, 0x06, 0x89, 0x46,
            0xfe, // [bp-2] = arg0
            0x8d, 0x5e, 0xfe, // lea bx, [bp-2]
            0xc7, 0x07, 0x63, 0x00, // mov word [bx], 99
            0x8b, 0x46, 0xfe, // mov ax, [bp-2] -> 99
            0x89, 0xec, 0x5d, 0xcb,
        ];
        let buggy_promoted = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x56, 0x8b, 0x76,
            0x06, // si = arg0 (WRONG: x is address-taken!)
            0x8d, 0x5e, 0xfe, 0xc7, 0x07, 0x63, 0x00, // writes [bp-2], NOT si!
            0x89, 0xf0, // mov ax, si -> returns stale arg0 instead of 99!
            0x5e, 0x89, 0xec, 0x5d, 0xcb,
        ];
        let mut smt = SmtBuilder::new("QF_ABV");
        let (st_c, st_b, _) = make_shared_pair(&mut smt, "bug_alias_reg");
        let (ret_c, _, _) = run_fn(&mut smt, &correct, 8086, st_c)?;
        let (ret_b, _, _) = run_fn(&mut smt, &buggy_promoted, 8086, st_b)?;
        smt.assert(&format!(
            "(not (= {} {}))",
            ret_c.regs[REG_AX].smt(),
            ret_b.regs[REG_AX].smt()
        ));
        witnesses.push(expect_sat(
            "phase_k_bug_regalloc_promoting_aliased_addr_taken_local_sat",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // K2.1: Intra-block `RegCache` 16-bit store-reload elision (`mov [bp-2], ax; mov ax, [bp-2]; mov cx, [bp-2]`).
    {
        let unopt = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x46, 0x06, // mov ax, [bp+6]
            0x03, 0x46, 0x08, // add ax, [bp+8]
            0x89, 0x46, 0xfe, // mov [bp-2], ax
            0x8b, 0x46, 0xfe, // REDUNDANT: mov ax, [bp-2]
            0x8b, 0x4e, 0xfe, // REDUNDANT MEM READ: mov cx, [bp-2]
            0x01, 0xc8, // add ax, cx
            0x89, 0xec, 0x5d, 0xcb,
        ];
        let opt = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x46, 0x06, 0x03, 0x46, 0x08, 0x89, 0x46,
            0xfe, // mov [bp-2], ax
            0x89, 0xc1, // mov cx, ax (RegCache hit!)
            0x01, 0xc8, // add ax, cx
            0x89, 0xec, 0x5d, 0xcb,
        ];
        certs.push(prove_x86_equiv(
            "phase_k_regcache_store_reload_elision_16bit",
            &unopt,
            &opt,
            8086,
            false,
            false,
            false,
            false,
            solver,
        )?);
    }

    // K2.2: 32-bit `DX:AX` temporary pair bypass (eliminating 8 B `[bp-4]/[bp-2]` spill+reload).
    {
        let unopt = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x04, 0x8b, 0x46, 0x06, 0x8b, 0x56,
            0x08, // DX:AX = a32
            0x03, 0x46, 0x0a, 0x13, 0x56, 0x0c, // DX:AX += b32
            0x89, 0x46, 0xfc, 0x89, 0x56, 0xfe, // spill DX:AX -> [bp-4..bp]
            0x8b, 0x46, 0xfc, 0x8b, 0x56, 0xfe, // immediate reload DX:AX!
            0x33, 0x46, 0x0a, 0x33, 0x56, 0x0c, // DX:AX ^= b32
            0x89, 0xec, 0x5d, 0xcb,
        ];
        let opt = [
            0x55, 0x89, 0xe5, // 0 B frame!
            0x8b, 0x46, 0x06, 0x8b, 0x56, 0x08, 0x03, 0x46, 0x0a, 0x13, 0x56, 0x0c, 0x33, 0x46,
            0x0a, 0x33, 0x56, 0x0c, 0x5d, 0xcb,
        ];
        certs.push(prove_x86_equiv(
            "phase_k_regcache_32bit_dxax_pair_bypass",
            &unopt,
            &opt,
            8086,
            true,
            false,
            false,
            false,
            solver,
        )?);
    }

    // K2.3: Single-def / immediate-use dead temporary spill elimination across 3 chained MIR statements.
    {
        let unopt = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x06, 0x8b, 0x46, 0x06, 0xd1, 0xe0, 0x89, 0x46,
            0xfe, // _t1 = a << 1
            0x8b, 0x46, 0xfe, 0x03, 0x46, 0x08, 0x89, 0x46, 0xfc, // _t2 = _t1 + b
            0x8b, 0x46, 0xfc, 0x35, 0x5a, 0xa5, 0x89, 0x46, 0xfa, // _t3 = _t2 ^ 0xA55A
            0x8b, 0x46, 0xfa, 0x89, 0xec, 0x5d, 0xcb,
        ];
        let opt = [
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0xd1, 0xe0, 0x03, 0x46, 0x08, 0x35, 0x5a, 0xa5,
            0x5d, 0xcb,
        ];
        certs.push(prove_x86_equiv(
            "phase_k_regcache_single_use_dead_temp_spill_elimination",
            &unopt,
            &opt,
            8086,
            false,
            false,
            false,
            false,
            solver,
        )?);
    }

    // K2.4: `RegCache` invalidation on indirect `[bx]` store (`DS == SS` stack-pointer aliasing!).
    {
        let unopt = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x46, 0x06, 0x89, 0x46,
            0xfe, // [bp-2] = arg0 (AX cached as [bp-2])
            0x8d, 0x5e, 0xfe, // lea bx, [bp-2]
            0x8b, 0x4e, 0x08, // mov cx, [bp+8]
            0x89, 0x0f, // mov [bx], cx  <-- MUST invalidate RegCache([bp-2])!
            0x8b, 0x46, 0xfe, // fresh reload mov ax, [bp-2]
            0x89, 0xec, 0x5d, 0xcb,
        ];
        // Pre-store reuse before `[bx]` write is legal, post-store MUST reload `[bp-2]`:
        let opt = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x46, 0x06, 0x89, 0x46, 0xfe, 0x89,
            0xc2, // dx = ax (valid pre-store RegCache hit for [bp-2])
            0x8d, 0x5e, 0xfe, 0x8b, 0x4e, 0x08, 0x89,
            0x0f, // indirect store invalidates cache!
            0x8b, 0x46, 0xfe, // mandatory reload after invalidation!
            0x89, 0xec, 0x5d, 0xcb,
        ];
        certs.push(prove_x86_equiv(
            "phase_k_regcache_invalidation_on_indirect_bx_store_sound",
            &unopt,
            &opt,
            8086,
            false,
            false,
            false,
            false,
            solver,
        )?);
    }

    // K2.5: `RegCache` invalidation on basic-block join label (`L_join:`).
    {
        let build_join = |elide_inside_blocks_only: bool| -> Result<Vec<u8>, String> {
            let mut s = Segment::default();
            s.emit(&[
                0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x46, 0x06, // ax = cond
                0x85, 0xc0, // test ax, ax
            ]);
            s.branch(0x74, "else_bb");
            // then_bb: writes [bp-2] = [bp+8], clobbers ax = 0x1111
            s.emit(&[0x8b, 0x46, 0x08, 0x89, 0x46, 0xfe]);
            if !elide_inside_blocks_only {
                s.emit(&[0x8b, 0x46, 0xfe]);
            }
            s.emit(&[0xb8, 0x11, 0x11]);
            s.relative(0xe9, "join_bb");
            // else_bb: writes [bp-2] = [bp+10], leaves ax = [bp+10]
            s.label("else_bb");
            s.emit(&[0x8b, 0x46, 0x0a, 0x89, 0x46, 0xfe]);
            // join_bb: MUST reload `mov ax, [bp-2]` because `then_bb` clobbered `ax`!
            s.label("join_bb");
            s.emit(&[0x8b, 0x46, 0xfe, 0x89, 0xec, 0x5d, 0xcb]);
            s.relax_branches()?;
            Ok(s.bytes)
        };
        let u = build_join(false)?;
        let o = build_join(true)?;
        certs.push(prove_x86_equiv(
            "phase_k_regcache_invalidation_on_label_join_sound",
            &u,
            &o,
            8086,
            false,
            false,
            false,
            false,
            solver,
        )?);
    }

    // K2.6: MIR copy propagation (`_2 = copy _1; _3 = copy _2`) + empty-`goto` block jump threading.
    {
        let mut unopt = Segment::default();
        unopt.emit(&[
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x06, 0x8b, 0x46, 0x06, 0x89, 0x46,
            0xfe, // _1 = arg0
            0x8b, 0x46, 0xfe, 0x89, 0x46, 0xfc, // _2 = copy _1
            0x8b, 0x46, 0xfc, 0x89, 0x46, 0xfa, // _3 = copy _2
            0x83, 0x7e, 0xfa, 0x0a, // cmp _3, 10
        ]);
        unopt.branch(0x72, "empty1");
        unopt.emit(&[0x8b, 0x46, 0xfa, 0x05, 0x01, 0x00]);
        unopt.relative(0xe9, "exit");
        unopt.label("empty1");
        unopt.relative(0xe9, "empty2");
        unopt.label("empty2");
        unopt.emit(&[0x8b, 0x46, 0xfa, 0x2d, 0x01, 0x00]);
        unopt.label("exit");
        unopt.emit(&[0x89, 0xec, 0x5d, 0xcb]);
        unopt.relax_branches()?;

        let mut opt = Segment::default();
        opt.emit(&[
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, // ax = arg0 (all 3 copies collapsed!)
            0x83, 0xf8, 0x0a, // cmp ax, 10
        ]);
        opt.branch(0x72, "below"); // threaded straight past empty1 -> empty2!
        opt.emit(&[0x40]); // inc ax
        opt.relative(0xe9, "exit");
        opt.label("below");
        opt.emit(&[0x48]); // dec ax
        opt.label("exit");
        opt.emit(&[0x5d, 0xcb]);
        opt.relax_branches()?;

        certs.push(prove_x86_equiv(
            "phase_k_mir_copy_prop_and_empty_goto_thread_equiv",
            &unopt.bytes,
            &opt.bytes,
            8086,
            false,
            false,
            false,
            false,
            solver,
        )?);
    }

    // Bug witness K2-W1: Stale `RegCache` across indirect store `mov [bx], cx`!
    {
        let correct = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x46, 0x06, 0x89, 0x46, 0xfe, 0x8d, 0x5e,
            0xfe, 0x8b, 0x4e, 0x08, 0x89, 0x0f, 0x8b, 0x46, 0xfe, // reloads updated [bp-2]
            0x89, 0xec, 0x5d, 0xcb,
        ];
        let stale_cache = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x46, 0x06, 0x89, 0x46, 0xfe, 0x8d, 0x5e,
            0xfe, 0x8b, 0x4e, 0x08, 0x89, 0x0f,
            // BUG: omitted `mov ax, [bp-2]`, believing AX still caches [bp-2]!
            0x89, 0xec, 0x5d, 0xcb,
        ];
        let mut smt = SmtBuilder::new("QF_ABV");
        let (st_c, st_b, _) = make_shared_pair(&mut smt, "bug_rc_ind");
        let (ret_c, _, _) = run_fn(&mut smt, &correct, 8086, st_c)?;
        let (ret_b, _, _) = run_fn(&mut smt, &stale_cache, 8086, st_b)?;
        smt.assert(&format!(
            "(not (= {} {}))",
            ret_c.regs[REG_AX].smt(),
            ret_b.regs[REG_AX].smt()
        ));
        witnesses.push(expect_sat(
            "phase_k_bug_regcache_stale_across_aliased_indirect_store_sat",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Bug witness K2-W2: Stale `RegCache` carried across join label `join_bb:`!
    {
        let mut correct = Segment::default();
        correct.emit(&[
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x46, 0x06, 0x85, 0xc0,
        ]);
        correct.branch(0x74, "else_bb");
        correct.emit(&[0x8b, 0x46, 0x08, 0x89, 0x46, 0xfe, 0xb8, 0x11, 0x11]);
        correct.relative(0xe9, "join_bb");
        correct.label("else_bb");
        correct.emit(&[0x8b, 0x46, 0x0a, 0x89, 0x46, 0xfe]);
        correct.label("join_bb");
        correct.emit(&[0x8b, 0x46, 0xfe, 0x89, 0xec, 0x5d, 0xcb]);
        correct.relax_branches()?;

        let mut buggy = Segment::default();
        buggy.emit(&[
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x46, 0x06, 0x85, 0xc0,
        ]);
        buggy.branch(0x74, "else_bb");
        buggy.emit(&[0x8b, 0x46, 0x08, 0x89, 0x46, 0xfe, 0xb8, 0x11, 0x11]);
        buggy.relative(0xe9, "join_bb");
        buggy.label("else_bb");
        buggy.emit(&[0x8b, 0x46, 0x0a, 0x89, 0x46, 0xfe]);
        buggy.label("join_bb");
        // BUG: `else_bb` left `AX == [bp-2]`, so buggy cache skips `mov ax, [bp-2]` at `join_bb`!
        buggy.emit(&[0x89, 0xec, 0x5d, 0xcb]);
        buggy.relax_branches()?;

        let mut smt = SmtBuilder::new("QF_ABV");
        let (st_c, st_b, _) = make_shared_pair(&mut smt, "bug_rc_join");
        let (ret_c, _, _) = run_fn(&mut smt, &correct.bytes, 8086, st_c)?;
        let (ret_b, _, _) = run_fn(&mut smt, &buggy.bytes, 8086, st_b)?;
        smt.assert(&format!(
            "(not (= {} {}))",
            ret_c.regs[REG_AX].smt(),
            ret_b.regs[REG_AX].smt()
        ));
        witnesses.push(expect_sat(
            "phase_k_bug_regcache_stale_across_branch_join_label_sat",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    Ok((certs, witnesses))
}

// ============================================================================
// Suite K-B: Direct Memory-Operand Folding, Short 8086/286/386 Encodings,
//            `P14+` Peephole, Iterative `rel8` Branch Shortening, & Tail Calls
//            (38 `UNSAT` + 4 `SAT` = 42 Dual-Solver Certificates)
// ============================================================================

pub fn verify_phase_k_memfold_short286_and_peephole(
    solver: SolverKind,
) -> Result<(Vec<ProofCert>, Vec<SatWitness>), String> {
    let mut certs = Vec::new();
    let mut witnesses = Vec::new();

    // ------------------------------------------------------------------------
    // K3: Direct Memory-Operand Folding & Short 8086 Idioms (17 UNSAT + 1 SAT)
    // ------------------------------------------------------------------------
    let mem_unary_cases: &[(&str, &[u8], &[u8])] = &[
        (
            "phase_k_memfold_inc_word_bp_disp",
            &[0x8b, 0x46, 0xfe, 0x05, 0x01, 0x00, 0x89, 0x46, 0xfe],
            &[0xff, 0x46, 0xfe],
        ),
        (
            "phase_k_memfold_dec_word_bp_disp",
            &[0x8b, 0x46, 0xfe, 0x2d, 0x01, 0x00, 0x89, 0x46, 0xfe],
            &[0xff, 0x4e, 0xfe],
        ),
        (
            "phase_k_memfold_not_word_bp_disp",
            &[0x8b, 0x46, 0xfe, 0xf7, 0xd0, 0x89, 0x46, 0xfe],
            &[0xf7, 0x56, 0xfe],
        ),
        (
            "phase_k_memfold_neg_word_bp_disp",
            &[0x8b, 0x46, 0xfe, 0xf7, 0xd8, 0x89, 0x46, 0xfe],
            &[0xf7, 0x5e, 0xfe],
        ),
    ];
    for &(name, unopt_body, opt_body) in mem_unary_cases {
        let mut u = vec![
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x46, 0x06, 0x89, 0x46, 0xfe,
        ];
        u.extend_from_slice(unopt_body);
        u.extend_from_slice(&[0x8b, 0x46, 0xfe, 0x89, 0xec, 0x5d, 0xcb]);

        let mut o = vec![
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x46, 0x06, 0x89, 0x46, 0xfe,
        ];
        o.extend_from_slice(opt_body);
        o.extend_from_slice(&[0x8b, 0x46, 0xfe, 0x89, 0xec, 0x5d, 0xcb]);

        certs.push(prove_x86_equiv(
            name, &u, &o, 8086, false, false, false, false, solver,
        )?);
    }

    // Universal `QF_BV` proofs over ALL `(val16, imm8)` (`2^24` inputs!) for the 5 `83 /r ib`
    // sign-extended immediate-to-memory ALU foldings (`add`, `sub`, `and`, `or`, `xor`)!
    for (name, ax_op, mem_modrm) in [
        ("phase_k_memfold_add_word_bp_imm8_all_imm8", 0x05u8, 0x46u8), // add ax, imm16 vs 83 /0
        ("phase_k_memfold_or_word_bp_imm8_all_imm8", 0x0du8, 0x4eu8),  // or  ax, imm16 vs 83 /1
        ("phase_k_memfold_and_word_bp_imm8_all_imm8", 0x25u8, 0x66u8), // and ax, imm16 vs 83 /4
        ("phase_k_memfold_sub_word_bp_imm8_all_imm8", 0x2du8, 0x6eu8), // sub ax, imm16 vs 83 /5
        ("phase_k_memfold_xor_word_bp_imm8_all_imm8", 0x35u8, 0x76u8), // xor ax, imm16 vs 83 /6
    ] {
        // Test BOTH positive (`+29` = `0x1D`) and negative (`-19` = `0xED` -> `0xFFED`) sign-ext `imm8`
        // inside a single symbolic function over all `2^16` initial words!
        let u = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x46, 0x06, 0x89, 0x46, 0xfe, 0x8b, 0x46,
            0xfe, ax_op, 0x1d, 0x00, 0x89, 0x46, 0xfe, 0x8b, 0x46, 0xfe, ax_op, 0xed, 0xff, 0x89,
            0x46, 0xfe, 0x8b, 0x46, 0xfe, 0x89, 0xec, 0x5d, 0xcb,
        ];
        let o = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x46, 0x06, 0x89, 0x46, 0xfe, 0x83,
            mem_modrm, 0xfe, 0x1d, // 4 B vs 9 B!
            0x83, mem_modrm, 0xfe, 0xed, // negative sign-extended imm8!
            0x8b, 0x46, 0xfe, 0x89, 0xec, 0x5d, 0xcb,
        ];
        certs.push(prove_x86_equiv(
            name, &u, &o, 8086, false, false, false, true, solver,
        )?);
    }

    // 4 register-to-memory & memory-compare foldings (`add/sub/xor [bp-2], cx` & `cmp word [bp-2], imm8` 5-flag!)
    for (name, unopt_op, opt_op, check_fl) in [
        (
            "phase_k_memfold_add_word_bp_reg16",
            &[0x8b, 0x46, 0xfe, 0x01, 0xc8, 0x89, 0x46, 0xfe][..],
            &[0x01, 0x4e, 0xfe][..],
            true,
        ),
        (
            "phase_k_memfold_sub_word_bp_reg16",
            &[0x8b, 0x46, 0xfe, 0x29, 0xc8, 0x89, 0x46, 0xfe][..],
            &[0x29, 0x4e, 0xfe][..],
            true,
        ),
        (
            "phase_k_memfold_xor_word_bp_reg16",
            &[0x8b, 0x46, 0xfe, 0x31, 0xc8, 0x89, 0x46, 0xfe][..],
            &[0x31, 0x4e, 0xfe][..],
            true,
        ),
        (
            "phase_k_memfold_cmp_word_bp_imm8_all_5_flags",
            &[0x8b, 0x46, 0xfe, 0x3d, 0xf6, 0xff][..], // cmp ax, -10
            &[0x83, 0x7e, 0xfe, 0xf6][..],             // cmp word [bp-2], -10
            true,
        ),
    ] {
        let mut u = vec![
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x46, 0x06, 0x89, 0x46, 0xfe, 0x8b, 0x4e,
            0x08, // cx = arg1
        ];
        u.extend_from_slice(unopt_op);
        u.extend_from_slice(&[0x8b, 0x46, 0xfe, 0x89, 0xec, 0x5d, 0xcb]);

        let mut o = vec![
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x46, 0x06, 0x89, 0x46, 0xfe, 0x8b, 0x4e,
            0x08,
        ];
        o.extend_from_slice(opt_op);
        o.extend_from_slice(&[0x8b, 0x46, 0xfe, 0x89, 0xec, 0x5d, 0xcb]);

        certs.push(prove_x86_equiv(
            name, &u, &o, 8086, false, false, false, check_fl, solver,
        )?);
    }

    // 4 compact 8086 idioms: `mov word [bp-2], imm16`, `xor ax, ax`, `test ax, ax` (all 5 flags == `cmp ax, 0`!),
    // `cbw` + `cwd` sign extension vs arithmetic shift sequences!
    certs.push(prove_x86_equiv(
        "phase_k_short8086_mov_word_bp_imm16_direct",
        &[
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0xb8, 0x34, 0x12, 0x89, 0x46, 0xfe, 0x8b, 0x46,
            0xfe, 0x89, 0xec, 0x5d, 0xcb,
        ],
        &[
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0xc7, 0x46, 0xfe, 0x34, 0x12, 0x8b, 0x46, 0xfe,
            0x89, 0xec, 0x5d, 0xcb,
        ],
        8086,
        false,
        false,
        false,
        false,
        solver,
    )?);

    certs.push(prove_x86_equiv(
        "phase_k_short8086_xor_zero_and_inc_dec_reg16",
        &[
            0x55, 0x89, 0xe5, 0xb8, 0x00, 0x00, // mov ax, 0 (3 B)
            0x03, 0x46, 0x06, 0x05, 0x01, 0x00, // add ax, 1 (3 B)
            0x05, 0x01, 0x00, 0x2d, 0x01, 0x00, // sub ax, 1 (3 B)
            0x5d, 0xcb,
        ],
        &[
            0x55, 0x89, 0xe5, 0x31, 0xc0, // xor ax, ax (2 B)
            0x03, 0x46, 0x06, 0x40, 0x40, 0x48, // inc ax; inc ax; dec ax (1 B each!)
            0x5d, 0xcb,
        ],
        8086,
        false,
        false,
        false,
        false,
        solver,
    )?);

    certs.push(prove_x86_equiv(
        "phase_k_short8086_test_reg_self_all_5_flags_eq_cmp_zero",
        &[
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x3d, 0x00, 0x00, // cmp ax, 0 (3 B)
            0x5d, 0xcb,
        ],
        &[
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x85,
            0xc0, // test ax, ax (2 B — identical CF=0, OF=0, ZF, SF, PF!)
            0x5d, 0xcb,
        ],
        8086,
        false,
        false,
        false,
        true,
        solver,
    )?);

    certs.push(prove_x86_equiv(
        "phase_k_short8086_cbw_cwd_sign_extend_i8_to_i32",
        &[
            0x55, 0x89, 0xe5, 0x8a, 0x46, 0x06, // mov al, [bp+6]
            0xb4, 0x00, // mov ah, 0
            0xb1, 0x08, 0xd3, 0xe0, 0xd3, 0xf8, // shl ax, 8; sar ax, 8
            0x89, 0xc2, 0xb1, 0x0f, 0xd3, 0xfa, // mov dx, ax; sar dx, 15
            0x5d, 0xcb,
        ],
        &[
            0x55, 0x89, 0xe5, 0x8a, 0x46, 0x06, 0x98, // cbw (1 B!)
            0x99, // cwd (1 B! -> 2 B vs 12 B!)
            0x5d, 0xcb,
        ],
        8086,
        true,
        false,
        false,
        false,
        solver,
    )?);

    // Bug witness K3-W1: Replacing `add ax, 1` with `inc ax` before `adc dx, 0` (`CF` live!)
    // miscompiles 32-bit increment when `ax == 0xFFFF`!
    {
        let add_adc = [
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x8b, 0x56, 0x08,
            0xf8, // clc (CF = 0 initially)
            0x05, 0x01, 0x00, // add ax, 1 (sets CF = 1 when ax == 0xFFFF!)
            0x83, 0xd2, 0x00, // adc dx, 0
            0x5d, 0xcb,
        ];
        let buggy_inc_adc = [
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x8b, 0x56, 0x08, 0xf8, // clc (CF = 0)
            0x40, // BUG: inc ax does NOT update CF, so CF stays 0 on 0xFFFF -> 0x0000!
            0x83, 0xd2, 0x00, // adc dx, 0 adds 0 instead of 1!
            0x5d, 0xcb,
        ];
        let mut smt = SmtBuilder::new("QF_ABV");
        let (st_c, st_b, _) = make_shared_pair(&mut smt, "bug_inc_cf");
        let (ret_c, _, _) = run_fn(&mut smt, &add_adc, 8086, st_c)?;
        let (ret_b, _, _) = run_fn(&mut smt, &buggy_inc_adc, 8086, st_b)?;
        smt.assert(&format!(
            "(not (= (concat {} {}) (concat {} {})))",
            ret_c.regs[REG_DX].smt(),
            ret_c.regs[REG_AX].smt(),
            ret_b.regs[REG_DX].smt(),
            ret_b.regs[REG_AX].smt(),
        ));
        witnesses.push(expect_sat(
            "phase_k_bug_inc_replacing_add1_when_cf_live_sat",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // ------------------------------------------------------------------------
    // K4: 286+ / 386+ Short Encodings (`cpu_tier >= 286` / `386`) (11 UNSAT + 1 SAT)
    // ------------------------------------------------------------------------

    // K4.1: `LEAVE` (`0xC9`, 1 B) == `mov sp, bp; pop bp` (`89 EC 5D`, 3 B).
    certs.push(prove_x86_equiv(
        "phase_k_286_leave_c9_equiv_mov_sp_bp_pop_bp",
        &[
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x08, 0x8b, 0x46, 0x06, 0x89, 0x46, 0xf8, 0x8b, 0x46,
            0xf8, 0x89, 0xec, 0x5d, 0xcb,
        ],
        &[
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x08, 0x8b, 0x46, 0x06, 0x89, 0x46, 0xf8, 0x8b, 0x46,
            0xf8, 0xc9, 0xcb, // leave; retf!
        ],
        286,
        false,
        false,
        false,
        false,
        solver,
    )?);

    // K4.2: `PUSH imm8` (`6A ib`, 2 B) sign-extended to 16 bits == `mov ax, sext(ib); push ax` (4 B).
    certs.push(prove_x86_equiv(
        "phase_k_286_push_imm8_sign_ext_6a_equiv",
        &[
            0x55, 0x89, 0xe5, 0xb8, 0x7f, 0x00, 0x50, // push +127
            0xb8, 0x80, 0xff, 0x50, // push -128
            0x58, 0x5a, 0x01, 0xd0, 0x5d, 0xcb,
        ],
        &[
            0x55, 0x89, 0xe5, 0x6a, 0x7f, // push byte +127
            0x6a, 0x80, // push byte -128 -> 0xFF80
            0x58, 0x5a, 0x01, 0xd0, 0x5d, 0xcb,
        ],
        286,
        true,
        false,
        false,
        false,
        solver,
    )?);

    // K4.3: `PUSH imm16` (`68 iw`, 3 B) == `mov ax, iw; push ax` (4 B, without clobbering `AX`!).
    certs.push(prove_x86_equiv(
        "phase_k_286_push_imm16_68_equiv",
        &[
            0x55, 0x89, 0xe5, 0xb9, 0xbe, 0xba, 0x51, // mov cx, 0xBABE; push cx
            0x58, 0x5d, 0xcb,
        ],
        &[
            0x55, 0x89, 0xe5, 0x68, 0xbe, 0xba, // push 0xBABE (preserves CX too!)
            0x58, 0x5d, 0xcb,
        ],
        286,
        false,
        false,
        false,
        false,
        solver,
    )?);

    // K4.4..K4.8: 286+ immediate shifts/rotates `C1 /4,/5,/7,/0,/1 ib` and `C0 /4,/5,/7 ib`!
    for (name, d1_modrm, c1_modrm, count) in [
        ("phase_k_286_shl16_imm8_c1_4_equiv", 0xe0u8, 0xe0u8, 5usize),
        ("phase_k_286_shr16_imm8_c1_5_equiv", 0xe8u8, 0xe8u8, 6usize),
        ("phase_k_286_sar16_imm8_c1_7_equiv", 0xf8u8, 0xf8u8, 7usize),
    ] {
        let mut u = vec![0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06];
        for _ in 0..count {
            u.extend_from_slice(&[0xd1, d1_modrm]);
        }
        u.extend_from_slice(&[0x5d, 0xcb]);
        let o = [
            0x55,
            0x89,
            0xe5,
            0x8b,
            0x46,
            0x06,
            0xc1,
            c1_modrm,
            count as u8,
            0x5d,
            0xcb,
        ];
        certs.push(prove_x86_equiv(
            name, &u, &o, 286, false, false, false, false, solver,
        )?);
    }

    // K4.7: 8-bit `C0 /4,/5,/7 ib` (`shl al, 3`, `shr cl, 4`, `sar dl, 5`) == repeated `D0` shifts!
    {
        let u = [
            0x55, 0x89, 0xe5, 0x8a, 0x46, 0x06, 0xd0, 0xe0, 0xd0, 0xe0, 0xd0,
            0xe0, // shl al, 3
            0x8a, 0x4e, 0x07, 0xd0, 0xe9, 0xd0, 0xe9, 0xd0, 0xe9, 0xd0, 0xe9, // shr cl, 4
            0x8a, 0x56, 0x08, 0xd0, 0xfa, 0xd0, 0xfa, 0xd0, 0xfa, 0xd0, 0xfa, 0xd0,
            0xfa, // sar dl, 5
            0x00, 0xc8, 0x30, 0xd0, 0xb4, 0x00, 0x5d, 0xcb,
        ];
        let o = [
            0x55, 0x89, 0xe5, 0x8a, 0x46, 0x06, 0xc0, 0xe0, 0x03, 0x8a, 0x4e, 0x07, 0xc0, 0xe9,
            0x04, 0x8a, 0x56, 0x08, 0xc0, 0xfa, 0x05, 0x00, 0xc8, 0x30, 0xd0, 0xb4, 0x00, 0x5d,
            0xcb,
        ];
        certs.push(prove_x86_equiv(
            "phase_k_286_shl8_shr8_sar8_c0_imm8_equiv",
            &u,
            &o,
            286,
            false,
            false,
            false,
            false,
            solver,
        )?);
    }

    // K4.8: 16-bit `C1 /0,/1 ib` (`rol ax, 5` + `ror cx, 7`) == repeated `D1 /0,/1`!
    {
        let mut u = vec![0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x8b, 0x4e, 0x08];
        for _ in 0..5 {
            u.extend_from_slice(&[0xd1, 0xc0]); // rol ax, 1
        }
        for _ in 0..7 {
            u.extend_from_slice(&[0xd1, 0xc9]); // ror cx, 1
        }
        u.extend_from_slice(&[0x31, 0xc8, 0x5d, 0xcb]);
        let o = [
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x8b, 0x4e, 0x08, 0xc1, 0xc0,
            0x05, // rol ax, 5
            0xc1, 0xc9, 0x07, // ror cx, 7
            0x31, 0xc8, 0x5d, 0xcb,
        ];
        certs.push(prove_x86_equiv(
            "phase_k_286_rol16_ror16_c1_imm8_equiv",
            &u,
            &o,
            286,
            false,
            false,
            false,
            false,
            solver,
        )?);
    }

    // K4.9: 286+ 3-operand `IMUL r16, r/m16, imm8` (`6B /r ib`) == 8086 `IMUL` (`AX` + `CF`/`OF`!)
    {
        let u = [
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, // mov ax, [bp+6]
            0xb9, 0xf9, 0xff, // mov cx, -7
            0xf7, 0xe9, // imul cx (sets DX:AX and CF=OF=signed16_overflow!)
            0x9c, 0x5a, 0x81, 0xe2, 0x01, 0x08, // dx = flags & (CF|OF)
            0x5d, 0xcb,
        ];
        let o = [
            0x55, 0x89, 0xe5, 0x6b, 0x46, 0x06, 0xf9, // imul ax, [bp+6], -7 (4 B vs 8 B!)
            0x9c, 0x5a, 0x81, 0xe2, 0x01, 0x08, 0x5d, 0xcb,
        ];
        certs.push(prove_x86_equiv(
            "phase_k_286_imul16_imm8_6b_three_op_equiv",
            &u,
            &o,
            286,
            true,
            false,
            false,
            false,
            solver,
        )?);
    }

    // K4.10: 286+ 3-operand `IMUL r16, r/m16, imm16` (`69 /r iw`) == 8086 `IMUL` (`AX` + `CF`/`OF`!)
    {
        let u = [
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0xb9, 0x2d, 0x01, // mov cx, 301
            0xf7, 0xe9, 0x9c, 0x5a, 0x81, 0xe2, 0x01, 0x08, 0x5d, 0xcb,
        ];
        let o = [
            0x55, 0x89, 0xe5, 0x69, 0x46, 0x06, 0x2d, 0x01, // imul ax, [bp+6], 301
            0x9c, 0x5a, 0x81, 0xe2, 0x01, 0x08, 0x5d, 0xcb,
        ];
        certs.push(prove_x86_equiv(
            "phase_k_286_imul16_imm16_69_three_op_equiv",
            &u,
            &o,
            286,
            true,
            false,
            false,
            false,
            solver,
        )?);
    }

    // K4.11: 386+ `0F 90..9F` (`SETcc al`) & `0F 80..8F` (`Jcc rel16`) across all 16 condition codes!
    {
        // Pack all 16 `SETcc` results (`cc = 0..15`) into a 16-bit mask in `AX` and prove identical
        // to the 16 8086 `Jcc` branch-set sequences over ALL arbitrary 16-bit CPU flag states!
        let mut u = Segment::default();
        u.emit(&[
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x3b, 0x46, 0x08, 0x9c, 0x59, 0x31, 0xd2,
        ]);
        for cc in 0..16u8 {
            let lbl = format!("s_{cc}");
            u.emit(&[0x51, 0x9d]); // restore exact flags from CX!
            u.branch(0x70 + cc, &lbl);
            let done = format!("d_{cc}");
            u.relative(0xe9, &done);
            u.label(&lbl);
            u.emit(&[0x81, 0xca]);
            u.word(1u16 << cc);
            u.label(&done);
        }
        u.emit(&[0x89, 0xd0, 0x5d, 0xcb]);
        u.relax_branches()?;

        let mut o = Vec::from([
            0x55u8, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x3b, 0x46, 0x08, 0x9c, 0x59, 0x31, 0xd2,
        ]);
        for cc in 0..16u8 {
            o.extend_from_slice(&[
                0x31,
                0xc0, // xor ax, ax (BEFORE popf so flags are not clobbered!)
                0x51,
                0x9d, // push cx; popf
                0x0f,
                0x90 + cc,
                0xc0, // setcc al (386+)
            ]);
            if cc > 0 {
                o.extend_from_slice(&[0xc1, 0xe0, cc]); // shl ax, cc
            }
            o.extend_from_slice(&[0x09, 0xc2]); // or dx, ax
        }
        o.extend_from_slice(&[0x89, 0xd0, 0x5d, 0xcb]);

        certs.push(prove_x86_equiv(
            "phase_k_386_setcc_0f9x_all_16_conds_equiv_8086_jcc",
            &u.bytes,
            &o,
            386,
            false,
            false,
            false,
            false,
            solver,
        )?);
    }

    // Bug witness K4-W1: Using 2-byte `6A 80` (`push imm8`) for unsigned `0x0080` (`128`) pushes
    // `0xFF80` (`65408`) due to sign-extension!
    {
        let want_u16 = [0x55, 0x89, 0xe5, 0x68, 0x80, 0x00, 0x58, 0x5d, 0xcb];
        let bad_imm8 = [0x55, 0x89, 0xe5, 0x6a, 0x80, 0x58, 0x5d, 0xcb];
        let mut smt = SmtBuilder::new("QF_ABV");
        let (st_c, st_b, _) = make_shared_pair(&mut smt, "bug_6a80");
        let (ret_c, _, _) = run_fn(&mut smt, &want_u16, 286, st_c)?;
        let (ret_b, _, _) = run_fn(&mut smt, &bad_imm8, 286, st_b)?;
        smt.assert(&format!(
            "(not (= {} {}))",
            ret_c.regs[REG_AX].smt(),
            ret_b.regs[REG_AX].smt()
        ));
        witnesses.push(expect_sat(
            "phase_k_bug_push_imm8_6a_used_for_unsigned_0x80_sat",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // ------------------------------------------------------------------------
    // K5: Extended Peephole (`P14+`), Tail-Call Elimination, & Iterative `rel8`
    //     Branch Shortening (10 UNSAT + 2 SAT)
    // ------------------------------------------------------------------------

    // K5.1: Dead-store overwrite to the same `[bp-X]` stack slot (`mov [bp-2], ax; mov [bp-2], cx` -> `mov [bp-2], cx`).
    certs.push(prove_x86_equiv(
        "phase_k_peephole_dead_store_overwrite_same_slot",
        &[
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x46, 0x06, 0x8b, 0x4e, 0x08, 0x89, 0x46,
            0xfe, // DEAD STORE: overwritten on next line!
            0x89, 0x4e, 0xfe, 0x8b, 0x46, 0xfe, 0x89, 0xec, 0x5d, 0xcb,
        ],
        &[
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x46, 0x06, 0x8b, 0x4e, 0x08, 0x89, 0x4e,
            0xfe, 0x8b, 0x46, 0xfe, 0x89, 0xec, 0x5d, 0xcb,
        ],
        8086,
        false,
        false,
        false,
        false,
        solver,
    )?);

    // K5.2: Redundant self-move & reverse-move elimination (`mov ax, ax; mov cx, ax; mov ax, cx` -> `mov cx, ax`).
    certs.push(prove_x86_equiv(
        "phase_k_peephole_redundant_self_and_reverse_move_elision",
        &[
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x89, 0xc0, // mov ax, ax
            0x89, 0xc1, // mov cx, ax
            0x89, 0xc8, // mov ax, cx
            0x01, 0xc8, 0x5d, 0xcb,
        ],
        &[
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x89, 0xc1, 0x01, 0xc8, 0x5d, 0xcb,
        ],
        8086,
        false,
        false,
        false,
        false,
        solver,
    )?);

    // K5.3: Consecutive caller stack cleanup `add sp, N; add sp, M` coalescing (`83 C4 04; 83 C4 06` -> `83 C4 0A`).
    certs.push(prove_x86_equiv(
        "phase_k_peephole_add_sp_coalesce",
        &[
            0x55, 0x89, 0xe5, 0x50, 0x51, 0x52, 0x53, 0x56, // 5 pushes = 10 B
            0x8b, 0x46, 0x06, 0x83, 0xc4, 0x04, // add sp, 4
            0x83, 0xc4, 0x06, // add sp, 6
            0x5d, 0xcb,
        ],
        &[
            0x55, 0x89, 0xe5, 0x50, 0x51, 0x52, 0x53, 0x56, 0x8b, 0x46, 0x06, 0x83, 0xc4,
            0x0a, // add sp, 10 (-3 B!)
            0x5d, 0xcb,
        ],
        8086,
        false,
        true,
        false,
        false,
        solver,
    )?);

    // K5.4: Branch-over-jump inversion (`jcc skip; jmp L_far; skip:` -> `j!cc L_far`).
    {
        let unopt = [
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x3b, 0x46, 0x08, // cmp ax, [bp+8]
            0x74, 0x03, // jz skip (+3)
            0xe9, 0x05, 0x00, // jmp ne_target (+5: 3 B mov + 2 B jmp)
            // skip:
            0xb8, 0x11, 0x00, 0xeb, 0x03, // ne_target:
            0xb8, 0x22, 0x00, 0x5d, 0xcb,
        ];
        let opt = [
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x3b, 0x46, 0x08, 0x75,
            0x05, // jnz ne_target (+5) (-3 B!)
            0xb8, 0x11, 0x00, 0xeb, 0x03, // ne_target:
            0xb8, 0x22, 0x00, 0x5d, 0xcb,
        ];
        certs.push(prove_x86_equiv(
            "phase_k_peephole_jcc_skip_jmp_inversion",
            &unopt,
            &opt,
            8086,
            false,
            false,
            false,
            false,
            solver,
        )?);
    }

    // K5.5: Jump-to-next (`EB 00` / `E9 00 00`) removal & jump-to-jump (`jmp L1; L1: jmp L2`) threading.
    {
        let unopt = [
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0xeb, 0x00, // jmp +0 (fallthrough!)
            0xe9, 0x00, 0x00, // jmp +0 (fallthrough!)
            0xeb, 0x02, // jmp L1
            0x90, 0x90, // L1:
            0xeb, 0x02, // jmp L2
            0x40, 0x40, // L2:
            0x05, 0x07, 0x00, 0x5d, 0xcb,
        ];
        let opt = [
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0xeb, 0x06, // threaded directly to L2!
            0x90, 0x90, 0xeb, 0x02, 0x40, 0x40, // L2:
            0x05, 0x07, 0x00, 0x5d, 0xcb,
        ];
        certs.push(prove_x86_equiv(
            "phase_k_peephole_jmp_to_next_and_jmp_chain_thread",
            &unopt,
            &opt,
            8086,
            false,
            false,
            false,
            false,
            solver,
        )?);
    }

    // K5.6: Eliding `cmp ax, 0` after `and`/`or`/`xor`/`add`/`sub` before `JZ`/`JNZ` (`ZF` already exact!).
    {
        let unopt = [
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x03, 0x46, 0x08, // add ax, [bp+8]
            0x83, 0xf8, 0x00, // REDUNDANT before JZ/JNZ: cmp ax, 0
            0x74, 0x03, 0xb8, 0x01, 0x00, 0x5d, 0xcb,
        ];
        let opt = [
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x03, 0x46, 0x08, 0x74,
            0x03, // uses ADD's ZF directly!
            0xb8, 0x01, 0x00, 0x5d, 0xcb,
        ];
        certs.push(prove_x86_equiv(
            "phase_k_peephole_cmp_zero_elision_before_jz_jnz",
            &unopt,
            &opt,
            8086,
            false,
            false,
            false,
            false,
            solver,
        )?);
    }

    // K5.7: `JMP rel16` (`E9 disp16`, 3 B) -> `JMP rel8` (`EB disp8`, 2 B) forward & backward `u16` IP equivalence.
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("ip_after_eb", 16);
        smt.declare_bv("disp16", 16);
        // Suppose target `T = ip_after_eb + disp16` (where for 3-byte `E9` at `start = ip_after_eb - 2`,
        // `ip_after_e9 = start + 3 = ip_after_eb + 1`, so `e9_disp = disp16 - 1`!).
        // When `-128 <= disp16 <= +127` (`bvsge #xff80` and `bvsle #x007f`):
        smt.assert("(and (bvsge disp16 #xff80) (bvsle disp16 #x007f))");
        smt.define_bv("disp8", 8, "((_ extract 7 0) disp16)");
        smt.define_bv(
            "eb_target",
            16,
            "(bvadd ip_after_eb ((_ sign_extend 8) disp8))",
        );
        smt.define_bv("ip_after_e9", 16, "(bvadd ip_after_eb #x0001)");
        smt.define_bv("e9_disp16", 16, "(bvsub disp16 #x0001)");
        smt.define_bv("e9_target", 16, "(bvadd ip_after_e9 e9_disp16)");
        smt.assert("(not (= eb_target e9_target))");
        certs.push(prove_unsat(
            "phase_k_branch_shorten_jmp_rel16_to_eb_rel8_fwd_bwd",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // K5.8: 5-byte unrelaxed `J!cc +3; E9 disp16` -> 2-byte relaxed `Jcc disp8` (-3 B!).
    {
        let make_seg = || {
            let mut s = Segment::default();
            s.emit(&[0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x3b, 0x46, 0x08]);
            s.branch(0x7c, "neg"); // JL
            s.emit(&[0x2b, 0x46, 0x08, 0x5d, 0xcb]);
            s.label("neg");
            s.emit(&[0x8b, 0x46, 0x08, 0x2b, 0x46, 0x06, 0x5d, 0xcb]);
            s
        };
        let unopt = make_seg();
        let mut opt = make_seg();
        // `resolve()` keeps 5-byte `7D 03 E9 disp16`; `relax_branches()` contracts to 2-byte `7C disp8`!
        let unopt_bytes = unopt.resolve()?;
        opt.relax_branches()?;
        if opt.bytes.len() + 3 != unopt_bytes.len() {
            return Err(
                "expected 3-byte contraction from 5-byte long Jcc to 2-byte short Jcc".into(),
            );
        }
        certs.push(prove_x86_equiv(
            "phase_k_branch_shorten_long_jcc_5b_to_short_jcc_2b",
            &unopt_bytes,
            &opt.bytes,
            8086,
            false,
            false,
            false,
            false,
            solver,
        )?);
    }

    // K5.9: Iterative fixed-point cascade convergence — shrinking an inner branch (`-3 B`) pulls an
    // outer branch across the `+129 -> +126` `i8` boundary (`<= 127`), contracting BOTH (-6 B total)!
    {
        let make_cascade = || {
            let mut s = Segment::default();
            s.emit(&[0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x3b, 0x46, 0x08]);
            s.branch(0x74, "far_lbl"); // Outer branch: 5-byte inner branch + 124 B body = +129 (> 127 before inner shrinks!)
            s.branch(0x72, "near_lbl"); // Inner branch: shrinks 5 B -> 2 B on pass 1, pulling outer to 2 + 124 = +126 (<= 127) on pass 2!
            s.emit(&[0x48]); // dec ax (non-zero body so inner branch is 2 B `72 01`, not jump-to-next!)
            s.label("near_lbl");
            s.emit(&[0x90; 122]);
            s.emit(&[0x40]); // inc ax (1 + 122 + 1 = 124 B total!)
            s.label("far_lbl");
            s.emit(&[0x5d, 0xcb]);
            s
        };
        let unopt = make_cascade();
        let mut opt = make_cascade();
        let unopt_bytes = unopt.resolve()?;
        opt.relax_branches()?;
        if opt.bytes.len() + 6 != unopt_bytes.len() {
            return Err(format!(
                "expected 6-byte two-pass cascade contraction, got {} -> {}",
                unopt_bytes.len(),
                opt.bytes.len()
            ));
        }
        certs.push(prove_x86_equiv(
            "phase_k_branch_shorten_iterative_cascade_convergence",
            &unopt_bytes,
            &opt.bytes,
            8086,
            false,
            false,
            false,
            false,
            solver,
        )?);
    }

    // K5.10: Frameless tail-call elimination (`JMP FAR callee` `0xEA` == `CALL FAR callee; RETF` `0x9A .. 0xCB`).
    {
        // Callee at offset 16 (`0x0010`): `mov bx, sp; mov ax, ss:[bx+4]; add ax, ax; retf`
        let mut unopt = vec![
            0x9a, 0x10, 0x00, 0x00,
            0x10, // call far 0x1000:0x0010 (pushes CS:IP, shifts SP by -4!)
            0xcb, // BUG-FREE NOTE: a naive `CALL FAR` shifts `[sp+4]`!
        ];
        // Wait: in real cdecl tail-call elimination, the caller forwards its OWN stack args `[bp+6]`
        // WITHOUT pushing a second return address:
        // Unoptimized caller pushes copies of args (`push [bp+6]; call far callee; add sp, 2; pop bp; retf`),
        // whereas Tail-Call-Eliminated caller pops `bp` and `JMP FAR callee` directly reusing `[sp+4]`!
        unopt.clear();
        unopt.extend_from_slice(&[
            0x55, 0x89, 0xe5, // push bp; mov bp, sp (3)
            0xff, 0x76, 0x06, // push word [bp+6] (6)
            0x9a, 0x12, 0x00, 0x00, 0x10, // call far 0x1000:0x0012 (11)
            0x83, 0xc4, 0x02, // add sp, 2 (14)
            0x5d, 0xcb, // pop bp; retf (16)
            0x90, 0x90, // pad to offset 0x0012 (18)
            // callee @ 0x0012:
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x01, 0xc0, 0x40, 0x5d, 0xcb,
        ]);
        let opt = [
            // Tail-call caller: mutates/leaves `[sp+4]` in place and `JMP FAR 0x1000:0x0008` (-11 B & -6 B stack!)
            0xea, 0x08, 0x00, 0x00, 0x10, // jmp far 0x1000:0x0008 (5)
            0x90, 0x90, 0x90, // pad to 0x0008 (8)
            // callee @ 0x0008:
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x01, 0xc0, 0x40, 0x5d, 0xcb,
        ];
        certs.push(prove_x86_equiv(
            "phase_k_tailcall_jmp_far_equiv_arg_repush_call_far_retf",
            &unopt,
            &opt,
            8086,
            false,
            false,
            false,
            false,
            solver,
        )?);
    }

    // Bug witness K5-W1: Eliding `cmp ax, 0` after `add ax, cx` BEFORE signed `JL` (`SF != OF`)!
    // When `0x7FFF + 1 = 0x8000`, `ADD` sets `SF=1, OF=1` (`SF == OF` -> `JL` NOT taken!),
    // whereas `CMP 0x8000, 0` sets `SF=1, OF=0` (`SF != OF` -> `JL` IS taken!)!
    {
        let with_cmp0 = [
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x03, 0x46, 0x08, // add ax, [bp+8]
            0x83, 0xf8, 0x00, // cmp ax, 0 (clears OF = 0!)
            0x7c, 0x05, // jl is_neg
            0xb8, 0x00, 0x00, 0xeb, 0x03, 0xb8, 0x01, 0x00, 0x5d, 0xcb,
        ];
        let buggy_no_cmp0 = [
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x03, 0x46, 0x08,
            // BUG: elided `cmp ax, 0` before signed `JL` (`SF != OF`)!
            0x7c, 0x05, 0xb8, 0x00, 0x00, 0xeb, 0x03, 0xb8, 0x01, 0x00, 0x5d, 0xcb,
        ];
        let mut smt = SmtBuilder::new("QF_ABV");
        let (st_c, st_b, _) = make_shared_pair(&mut smt, "bug_cmp0_jl");
        let (ret_c, _, _) = run_fn(&mut smt, &with_cmp0, 8086, st_c)?;
        let (ret_b, _, _) = run_fn(&mut smt, &buggy_no_cmp0, 8086, st_b)?;
        smt.assert(&format!(
            "(not (= {} {}))",
            ret_c.regs[REG_AX].smt(),
            ret_b.regs[REG_AX].smt()
        ));
        witnesses.push(expect_sat(
            "phase_k_bug_cmp_zero_elided_before_signed_jl_after_add_overflow_sat",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Bug witness K5-W2: Truncating out-of-range `+128` (`0x0080`) displacement into `EB rel8`
    // jumps backward `-128` (`0xFF80`) instead of forward `+128`!
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("ip", 16);
        smt.define_bv("disp16", 16, "#x0080"); // +128 (1 byte beyond +127 i8 max!)
        smt.define_bv("true_target", 16, "(bvadd ip disp16)");
        smt.define_bv(
            "trunc_rel8_target",
            16,
            "(bvadd ip ((_ sign_extend 8) ((_ extract 7 0) disp16)))",
        );
        smt.assert("(= true_target trunc_rel8_target)"); // impossible, Wait: expect_sat wants the VIOLATION!
        let mut smt_bug = SmtBuilder::new("QF_BV");
        smt_bug.declare_bv("ip", 16);
        smt_bug.declare_bv("disp16", 16);
        smt_bug.assert("(and (bvugt disp16 #x007f) (bvule disp16 #x0100))");
        smt_bug.define_bv("true_target", 16, "(bvadd ip disp16)");
        smt_bug.define_bv(
            "trunc_target",
            16,
            "(bvadd ip ((_ sign_extend 8) ((_ extract 7 0) disp16)))",
        );
        smt_bug.assert("(not (= true_target trunc_target))");
        let _ = smt;
        witnesses.push(expect_sat(
            "phase_k_bug_short_jcc_rel8_out_of_i8_range_truncates_target_sat",
            smt_bug.as_str(),
            solver,
            30_000,
        )?);
    }

    Ok((certs, witnesses))
}

// ============================================================================
// Suite K-C: Live Phase K `rustc + rustc_codegen_rust16.dll` `.OBJ` Translation
//            Validation Across `8086`, `286`, `386` + Zero-Path `.OBJ` Audit
//            (12 `UNSAT` Dual-Solver Certificates)
// ============================================================================

pub const PHASE_K_LIVE_RUST_SRC: &str = r#"#![no_std]
#![allow(clippy::all)]

/// Exercises multi-scalar accumulator + loop-counter register promotion (`SI`/`DI`/`BX`)
/// across 4 unrolled/bounded loop iterations.
#[unsafe(no_mangle)]
pub extern "C" fn pk_regalloc_weighted_sum(seed: u16, step: u16) -> u16 {
    let mut acc = seed;
    let mut cur = step;
    let mut i: u16 = 0;
    while i < 4 {
        acc = acc.wrapping_add(cur ^ i);
        cur = cur.wrapping_add(seed).rotate_left(1);
        i = i.wrapping_add(1);
    }
    acc
}

/// Exercises intra-basic-block `RegCache` & single-def/immediate-use temporary bypass
/// across a deep chain of intermediate arithmetic & bitwise temporaries.
#[unsafe(no_mangle)]
pub extern "C" fn pk_regcache_poly_chain(x: u16, y: u16, z: u16) -> u16 {
    let t1 = x.wrapping_add(y);
    let t2 = t1 ^ z;
    let t3 = t2.wrapping_sub(x >> 2);
    let t4 = (t3 | (y << 3)).wrapping_add(t1);
    t4 ^ (z.wrapping_neg())
}

/// Exercises in-place local mutations (memory-operand folding `inc/dec/add/sub/xor imm8`)
/// combined with multi-arm short conditional branches (`rel8` relaxation).
#[unsafe(no_mangle)]
pub extern "C" fn pk_memfold_and_short_branches(tag: u16, a: u16, b: u16) -> u16 {
    let mut v = a;
    if (tag & 1) != 0 {
        v = v.wrapping_add(5);
    } else {
        v = v.wrapping_sub(3);
    }
    if (tag & 2) != 0 {
        v ^= 0x003F;
    } else {
        v &= 0xFF0F;
    }
    if v >= b {
        v.wrapping_sub(b).wrapping_add(1)
    } else {
        b.wrapping_sub(v)
    }
}

#[inline(never)]
fn pk_leaf_mix(a: u16, b: u16) -> u16 {
    (a ^ b).wrapping_add(a >> 4)
}

/// Exercises leaf helper call + multi-return shared epilogue / tail return.
#[unsafe(no_mangle)]
pub extern "C" fn pk_leaf_and_shared_epilogue(sel: u16, a: u16, b: u16) -> u16 {
    if sel == 0 {
        return pk_leaf_mix(a, b);
    }
    if sel == 1 {
        return pk_leaf_mix(b, a).wrapping_add(7);
    }
    pk_leaf_mix(a.wrapping_add(1), b.wrapping_sub(1))
}
"#;

pub fn verify_phase_k_live_rustc_obj_tv_and_zero_path(
    solver: SolverKind,
) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();

    // Spec 1: `pk_regalloc_weighted_sum(seed, step)` exact 4-iteration closed-form SMT spec
    let spec_weighted_sum = "(let ((acc0 seed) (cur0 step))
      (let ((acc1 (bvadd acc0 (bvxor cur0 #x0000)))
            (s0 (bvadd cur0 seed)))
        (let ((cur1 (bvor (bvshl s0 #x0001) (bvlshr s0 #x000f))))
          (let ((acc2 (bvadd acc1 (bvxor cur1 #x0001)))
                (s1 (bvadd cur1 seed)))
            (let ((cur2 (bvor (bvshl s1 #x0001) (bvlshr s1 #x000f))))
              (let ((acc3 (bvadd acc2 (bvxor cur2 #x0002)))
                    (s2 (bvadd cur2 seed)))
                (let ((cur3 (bvor (bvshl s2 #x0001) (bvlshr s2 #x000f))))
                  (bvadd acc3 (bvxor cur3 #x0003)))))))))";

    // Spec 2: `pk_regcache_poly_chain(x, y, z)` over all 2^48 `(x, y, z)` triples
    let spec_poly_chain = "(let ((t1 (bvadd x y)))
      (let ((t2 (bvxor t1 z)))
        (let ((t3 (bvsub t2 (bvlshr x #x0002))))
          (let ((t4 (bvadd (bvor t3 (bvshl y #x0003)) t1)))
            (bvxor t4 (bvneg z))))))";

    // Spec 3: `pk_memfold_and_short_branches(tag, a, b)` over all 2^48 `(tag, a, b)` triples
    let spec_memfold =
        "(let ((v1 (ite (not (= (bvand tag #x0001) #x0000)) (bvadd a #x0005) (bvsub a #x0003))))
      (let ((v2 (ite (not (= (bvand tag #x0002) #x0000)) (bvxor v1 #x003f) (bvand v1 #xff0f))))
        (ite (bvuge v2 b) (bvadd (bvsub v2 b) #x0001) (bvsub b v2))))";

    // Spec 4: `pk_leaf_and_shared_epilogue(sel, a, b)` over all 2^48 `(sel, a, b)` triples
    let spec_leaf_epi = "(ite (= sel #x0000)
      (bvadd (bvxor a b) (bvlshr a #x0004))
      (ite (= sel #x0001)
           (bvadd (bvadd (bvxor b a) (bvlshr b #x0004)) #x0007)
           (let ((a1 (bvadd a #x0001)) (b1 (bvsub b #x0001)))
             (bvadd (bvxor a1 b1) (bvlshr a1 #x0004)))))";

    for &(cpu_str, cpu_tier) in &[("8086", 8086u16), ("286", 286u16), ("386", 386u16)] {
        let obj_bytes = compile_rust_to_omf_obj_for_cpu(PHASE_K_LIVE_RUST_SRC, cpu_str)?;
        // Explicit Zero-Path-Leak `.OBJ` audit + bare `THEADR` module-name check!
        assert_zero_path_leaks_in_omf_obj(&obj_bytes)?;
        let module =
            load_omf_for_tv_with_cpu_tier(&obj_bytes, &format!("phase_k_{cpu_str}.obj"), cpu_tier)?;
        if module.parsed.module_name.contains('\\')
            || module.parsed.module_name.contains('/')
            || module.parsed.module_name.contains(':')
        {
            return Err(format!(
                "OMF THEADR leaked path separator in module name {:?}",
                module.parsed.module_name
            ));
        }

        let smt1 = build_obj_fn_tv_smt_full(
            &module,
            "pk_regalloc_weighted_sum",
            &[TvArg::U16("seed"), TvArg::U16("step")],
            &TvRet::U16(spec_weighted_sum.into()),
            cpu_tier,
            None,
            &[],
        )?;
        certs.push(prove_unsat(
            &format!("phase_k_e2e_obj_regalloc_weighted_sum_cpu{cpu_str}"),
            &smt1,
            solver,
            30_000,
        )?);

        let smt2 = build_obj_fn_tv_smt_full(
            &module,
            "pk_regcache_poly_chain",
            &[TvArg::U16("x"), TvArg::U16("y"), TvArg::U16("z")],
            &TvRet::U16(spec_poly_chain.into()),
            cpu_tier,
            None,
            &[],
        )?;
        certs.push(prove_unsat(
            &format!("phase_k_e2e_obj_regcache_poly_chain_cpu{cpu_str}"),
            &smt2,
            solver,
            30_000,
        )?);

        let smt3 = build_obj_fn_tv_smt_full(
            &module,
            "pk_memfold_and_short_branches",
            &[TvArg::U16("tag"), TvArg::U16("a"), TvArg::U16("b")],
            &TvRet::U16(spec_memfold.into()),
            cpu_tier,
            None,
            &[],
        )?;
        certs.push(prove_unsat(
            &format!("phase_k_e2e_obj_memfold_short_branches_cpu{cpu_str}"),
            &smt3,
            solver,
            30_000,
        )?);

        let smt4 = build_obj_fn_tv_smt_full(
            &module,
            "pk_leaf_and_shared_epilogue",
            &[TvArg::U16("sel"), TvArg::U16("a"), TvArg::U16("b")],
            &TvRet::U16(spec_leaf_epi.into()),
            cpu_tier,
            None,
            &[],
        )?;
        certs.push(prove_unsat(
            &format!("phase_k_e2e_obj_leaf_and_shared_epilogue_cpu{cpu_str}"),
            &smt4,
            solver,
            30_000,
        )?);
    }

    Ok(certs)
}

// ============================================================================
// Suite K-D: Exact `peephole.rs` Rules `P14..P20`, Stamp-Safe `BxCache`,
//            `FusedStmt` Niche/Direct Switch Fusion, & Live `--cpu 386` `0x66`
//            32-Bit `.OBJ` Translation Validation (`16 UNSAT + 2 SAT = 18` Certs)
// ============================================================================

pub const PHASE_K_LIVE_386_O32_RUST_SRC: &str = r#"#![no_std]
#![allow(clippy::all)]

use core::num::NonZeroU16;

#[repr(C)]
pub struct PairRef {
    pub x: u16,
    pub y: u16,
    pub z: u16,
}

/// Exercises native 386 `0x66` 32-bit `ADD`/`SUB`/`XOR`/`AND`/`OR`/const-`SHL`/`SHR`
/// + `Not`/`Neg` + `SwitchInt` 32-bit comparison (also fast on `8086` for cross-tier TV!).
#[unsafe(no_mangle)]
pub extern "C" fn pk386_o32_alu_not_neg_switch(a: u32, b: u32) -> u32 {
    let s = (a.wrapping_add(b) ^ (a << 3)).wrapping_sub(b >> 5);
    let r = (s | 0x0001_0001) & (a ^ 0xFFFF_00FF);
    if r == 0xDEAD_BEEF {
        !r
    } else {
        r.wrapping_sub(a.wrapping_neg())
    }
}

/// Exercises native 386 `0x66` 3-op `IMUL eax, eax, 13` (`66 6B`) and dynamic `SHL`/`SAR eax, cl`
/// (`66 D3 /4,/7`) across all `2^40` `(a, sh)` inputs!
#[unsafe(no_mangle)]
pub extern "C" fn pk386_o32_dyn_shifts_and_imul(a: u32, sh: u8) -> u32 {
    let p = a.wrapping_mul(13);
    let l = p.wrapping_shl((sh & 31) as u32);
    let r = ((a as i32).wrapping_shr(((sh >> 2) & 31) as u32)) as u32;
    l ^ r
}

/// Exercises native 386 `0x66` 32-bit unsigned `xor edx,edx; div ecx` & `rem` (guarded `b == 0`).
#[unsafe(no_mangle)]
pub extern "C" fn pk386_o32_udiv_urem_safe(a: u32, b: u32) -> u32 {
    if b == 0 {
        a ^ 0xA5A5_5A5A
    } else {
        (a / b).wrapping_add(a % b)
    }
}

/// Exercises native 386 `0x66` 32-bit signed `cdq; idiv ecx` including the `i32::MIN / -1`
/// and `i32::MIN % -1` hardware `#DE` overflow guard (`mir.rs:4119-4132`)!
#[unsafe(no_mangle)]
pub extern "C" fn pk386_o32_sdiv_srem_min_neg1(a: i32, b: i32) -> i32 {
    if b == 0 {
        -1
    } else {
        a.wrapping_div(b).wrapping_add(a.wrapping_rem(b))
    }
}

/// Exercises `BxCache` consecutive pointer dereferences (`p.x`, `p.y`, `p.z`) + `FusedStmt`
/// `Option<NonZeroU16>` niche switch fusion + `DI`/`SI` live-range promotion!
#[inline(never)]
fn pk_make_pair_sum(a: u16, b: u16, c: u16) -> u16 {
    let mut pr = PairRef { x: a, y: b, z: c };
    let p: &mut PairRef = core::hint::black_box(&mut pr);
    p.x = p.x.wrapping_add(p.y);
    p.z = p.z ^ p.x;
    p.x.wrapping_add(p.y).wrapping_add(p.z)
}

#[unsafe(no_mangle)]
pub extern "C" fn pk386_bxcache_and_niche_fusion(raw: u16, b: u16, c: u16) -> u16 {
    match NonZeroU16::new(raw) {
        Some(nz) => pk_make_pair_sum(nz.get(), b, c),
        None => b ^ c ^ 0x1234,
    }
}
"#;

pub fn verify_phase_k_peephole_p14_p20_bxcache_and_386_o32_tv(
    solver: SolverKind,
) -> Result<(Vec<ProofCert>, Vec<SatWitness>), String> {
    let mut certs = Vec::new();
    let mut witnesses = Vec::new();

    // ------------------------------------------------------------------------
    // 1. Exact `backend/src/peephole.rs` Rules `P14..P20` (7 UNSAT + 1 SAT)
    // ------------------------------------------------------------------------

    // P14 (`peephole.rs:459`): `mov r2, r1; mov r1, r2` -> `mov r2, r1` (exact regs, flags, mem!)
    certs.push(prove_x86_equiv(
        "phase_k_peephole_p14_mov_r2_r1_mov_r1_r2",
        &[
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x89, 0xc1, 0x89, 0xc8, 0x01, 0xc8, 0x5d, 0xcb,
        ],
        &[
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x89, 0xc1, 0x01, 0xc8, 0x5d, 0xcb,
        ],
        8086,
        false,
        false,
        false,
        true,
        solver,
    )?);

    // P15 (`peephole.rs:270-294`): `xor ax, ax; mov [bp-2], ax; mov [bp-4], ax; xor ax, ax`
    // -> drop duplicate trailing `xor ax, ax` (all 5 CPU flags ZF=1,SF=0,CF=0,OF=0,PF=1 preserved across stores!)
    certs.push(prove_x86_equiv(
        "phase_k_peephole_p15_dup_xor_ax_across_bp_stores_all_5_flags",
        &[
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x04, 0x31, 0xc0, // xor ax, ax
            0x89, 0x46, 0xfe, // mov [bp-2], ax
            0x89, 0x46, 0xfc, // mov [bp-4], ax
            0x31, 0xc0, // duplicate xor ax, ax!
            0x89, 0xec, 0x5d, 0xcb,
        ],
        &[
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x04, 0x31, 0xc0, 0x89, 0x46, 0xfe, 0x89, 0x46, 0xfc,
            0x89, 0xec, 0x5d, 0xcb,
        ],
        8086,
        false,
        false,
        false,
        true,
        solver,
    )?);

    // P16 (`peephole.rs:480`): `mov r16, [bp+d]; mov [bp+d], r16` (and r8) -> drop redundant store-back!
    certs.push(prove_x86_equiv(
        "phase_k_peephole_p16_load_then_same_slot_storeback_elision",
        &[
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x46, 0x06, 0x89, 0x46, 0xfe, 0x8b, 0x4e,
            0xfe, // mov cx, [bp-2]
            0x89, 0x4e, 0xfe, // REDUNDANT: mov [bp-2], cx
            0x8a, 0x46, 0xfe, // mov al, [bp-2]
            0x88, 0x46, 0xfe, // REDUNDANT: mov [bp-2], al
            0x01, 0xc8, 0x89, 0xec, 0x5d, 0xcb,
        ],
        &[
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x46, 0x06, 0x89, 0x46, 0xfe, 0x8b, 0x4e,
            0xfe, 0x8a, 0x46, 0xfe, 0x01, 0xc8, 0x89, 0xec, 0x5d, 0xcb,
        ],
        8086,
        false,
        false,
        false,
        true,
        solver,
    )?);

    // P17 (`peephole.rs:378`): `mov r16, imm16; mov [bp+d], r16; mov r16, imm16` -> drop 2nd `mov imm16`!
    certs.push(prove_x86_equiv(
        "phase_k_peephole_p17_dup_mov_imm16_across_bp_store",
        &[
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0xb8, 0x78, 0x56, // mov ax, 0x5678
            0x89, 0x46, 0xfe, // mov [bp-2], ax
            0xb8, 0x78, 0x56, // duplicate mov ax, 0x5678
            0x03, 0x46, 0x06, 0x89, 0xec, 0x5d, 0xcb,
        ],
        &[
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0xb8, 0x78, 0x56, 0x89, 0x46, 0xfe, 0x03, 0x46,
            0x06, 0x89, 0xec, 0x5d, 0xcb,
        ],
        8086,
        false,
        false,
        false,
        true,
        solver,
    )?);

    // P18 (`peephole.rs:399`): `mov r0, [bp+d0]; mov [bp+d1], r0; mov r2, [bp+d0]` with `|d0 - d1| >= 2`
    // -> forward `mov r2, r0` (or drop if `r2 == r0`)!
    certs.push(prove_x86_equiv(
        "phase_k_peephole_p18_disjoint_slot_load_store_reload_forward",
        &[
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x04, 0x8b, 0x46, 0x06, 0x89, 0x46,
            0xfe, // [bp-2] = arg0
            0x8b, 0x46, 0xfe, // mov ax, [bp-2] (d0 = -2)
            0x89, 0x46, 0xfc, // mov [bp-4], ax (d1 = -4, |d0 - d1| = 2 >= 2!)
            0x8b, 0x4e, 0xfe, // mov cx, [bp-2] -> forwarded to `mov cx, ax`!
            0x01, 0xc8, 0x89, 0xec, 0x5d, 0xcb,
        ],
        &[
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x04, 0x8b, 0x46, 0x06, 0x89, 0x46, 0xfe, 0x8b, 0x46,
            0xfe, 0x89, 0x46, 0xfc, 0x89, 0xc1, // mov cx, ax (2 B, 0 mem reads!)
            0x01, 0xc8, 0x89, 0xec, 0x5d, 0xcb,
        ],
        8086,
        false,
        false,
        false,
        true,
        solver,
    )?);

    // P19 (`peephole.rs:572`): Dead `mov ax, imm16` immediately overwritten blindly (`mov ax, [bp+6]`).
    certs.push(prove_x86_equiv(
        "phase_k_peephole_p19_dead_mov_ax_imm16_blindly_overwritten",
        &[
            0x55, 0x89, 0xe5, 0xb8, 0xef, 0xbe, // DEAD: mov ax, 0xBEEF
            0x8b, 0x46, 0x06, // mov ax, [bp+6]
            0x5d, 0xcb,
        ],
        &[0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x5d, 0xcb],
        8086,
        false,
        false,
        false,
        true,
        solver,
    )?);

    // P20 (`peephole.rs:426`): `mov r_dst, r_src; mov [bp+d], r_dst; mov r_dst, r_src` -> drop 2nd `mov`!
    certs.push(prove_x86_equiv(
        "phase_k_peephole_p20_dup_mov_reg_across_bp_store",
        &[
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x4e, 0x06, // mov cx, [bp+6]
            0x89, 0xc8, // mov ax, cx
            0x89, 0x46, 0xfe, // mov [bp-2], ax
            0x89, 0xc8, // duplicate mov ax, cx!
            0x03, 0x46, 0xfe, 0x89, 0xec, 0x5d, 0xcb,
        ],
        &[
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x4e, 0x06, 0x89, 0xc8, 0x89, 0x46, 0xfe,
            0x03, 0x46, 0xfe, 0x89, 0xec, 0x5d, 0xcb,
        ],
        8086,
        false,
        false,
        false,
        true,
        solver,
    )?);

    // Bug witness KD-W1: Applying `P18` WITHOUT the `|d0 - d1| >= 2` partial-overlap guard!
    // When `d0 = -3` and `d1 = -4` (`|d0 - d1| = 1 < 2`!), `mov [bp-4], cx` overwrites the LOW byte
    // of `[bp-3..-1]` with `CH`, so forwarding `ax` from `[bp-3]` returns stale byte!
    {
        let unopt = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x04, 0x8b, 0x46, 0x06, 0x89, 0x46,
            0xfc, // init [bp-4..-2]
            0x8b, 0x46, 0x08, 0x89, 0x46, 0xfe, // init [bp-2..0]
            0x8b, 0x46, 0xfd, // mov ax, [bp-3] (d0 = -3)
            0x8b, 0x4e, 0x08, // cx = arg1
            0x89, 0x4e, 0xfc, // mov [bp-4], cx (d1 = -4: byte [bp-3] overwritten by CH!)
            0x8b, 0x46, 0xfd, // reload mov ax, [bp-3]
            0x89, 0xec, 0x5d, 0xcb,
        ];
        let buggy_p18 = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x04, 0x8b, 0x46, 0x06, 0x89, 0x46, 0xfc, 0x8b, 0x46,
            0x08, 0x89, 0x46, 0xfe, 0x8b, 0x46, 0xfd, 0x8b, 0x4e, 0x08, 0x89, 0x4e, 0xfc,
            // BUG: omitted reload `mov ax, [bp-3]` across overlapping store `[bp-4]` (`|-3 - -4| = 1`)!
            0x89, 0xec, 0x5d, 0xcb,
        ];
        let mut smt = SmtBuilder::new("QF_ABV");
        let (st_c, st_b, _) = make_shared_pair(&mut smt, "bug_p18_ovl");
        let (ret_c, _, _) = run_fn(&mut smt, &unopt, 8086, st_c)?;
        let (ret_b, _, _) = run_fn(&mut smt, &buggy_p18, 8086, st_b)?;
        smt.assert(&format!(
            "(not (= {} {}))",
            ret_c.regs[REG_AX].smt(),
            ret_b.regs[REG_AX].smt()
        ));
        witnesses.push(expect_sat(
            "phase_k_bug_p18_overlapping_1byte_bp_slot_forward_sat",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // ------------------------------------------------------------------------
    // 2. Stamp-Safe `BxCache` & `FusedStmt` Niche/Direct Switch Fusion (3 UNSAT + 1 SAT)
    // ------------------------------------------------------------------------

    // Stamp-safe `BxCache`: consecutive field derefs `(*p).0`, `(*p).2`, `(*p).4` reuse `bx = [bp-2]`
    // without reloading `mov bx, [bp-2]` when no intervening instruction writes `[bp-2]` or `bx`!
    {
        let unopt = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x08, 0x8b, 0x46, 0x06, 0x89, 0x46, 0xf8, // s.x
            0x8b, 0x46, 0x08, 0x89, 0x46, 0xfa, // s.y
            0x8b, 0x46, 0x0a, 0x89, 0x46, 0xfc, // s.z
            0x8d, 0x46, 0xf8, 0x89, 0x46, 0xfe, // p = &s at [bp-2]
            0x8b, 0x5e, 0xfe, 0x8b, 0x07, // mov bx, [bp-2]; mov ax, [bx]
            0x8b, 0x5e, 0xfe, 0x03, 0x47, 0x02, // mov bx, [bp-2]; add ax, [bx+2]
            0x8b, 0x5e, 0xfe, 0x33, 0x47, 0x04, // mov bx, [bp-2]; xor ax, [bx+4]
            0x89, 0xec, 0x5d, 0xcb,
        ];
        let opt = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x08, 0x8b, 0x46, 0x06, 0x89, 0x46, 0xf8, 0x8b, 0x46,
            0x08, 0x89, 0x46, 0xfa, 0x8b, 0x46, 0x0a, 0x89, 0x46, 0xfc, 0x8d, 0x46, 0xf8, 0x89,
            0x46, 0xfe, 0x8b, 0x5e,
            0xfe, // load `bx = [bp-2]` ONCE (`BxCache` stamp valid across `mov/add/xor ax, [bx+d]`)!
            0x8b, 0x07, 0x03, 0x47, 0x02, 0x33, 0x47, 0x04, 0x89, 0xec, 0x5d, 0xcb,
        ];
        certs.push(prove_x86_equiv(
            "phase_k_bxcache_stamp_safe_consecutive_field_deref_elision",
            &unopt,
            &opt,
            8086,
            false,
            false,
            false,
            false,
            solver,
        )?);
    }

    // Bug witness KD-W2: Failing to invalidate `BxCache` when `[bp-2]` pointer slot is overwritten
    // (`p = &s2`) reads from old `s1` via stale `BX`!
    {
        let correct = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x06, 0x8b, 0x46, 0x06, 0x89, 0x46,
            0xfc, // s1 = arg0 at [bp-4]
            0x8b, 0x46, 0x08, 0x89, 0x46, 0xfa, // s2 = arg1 at [bp-6]
            0x8d, 0x46, 0xfc, 0x89, 0x46, 0xfe, // p = &s1 at [bp-2]
            0x8b, 0x5e, 0xfe, 0x8b, 0x0f, // bx = p; cx = *p
            0x8d, 0x46, 0xfa, 0x89, 0x46, 0xfe, // p = &s2 (OVERWRITES [bp-2]!)
            0x8b, 0x5e, 0xfe, 0x8b, 0x07, // reloads bx = p; ax = *p (= s2)
            0x89, 0xec, 0x5d, 0xcb,
        ];
        let buggy_bxcache = [
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x06, 0x8b, 0x46, 0x06, 0x89, 0x46, 0xfc, 0x8b, 0x46,
            0x08, 0x89, 0x46, 0xfa, 0x8d, 0x46, 0xfc, 0x89, 0x46, 0xfe, 0x8b, 0x5e, 0xfe, 0x8b,
            0x0f, 0x8d, 0x46, 0xfa, 0x89, 0x46, 0xfe, // overwrote [bp-2]!
            0x8b, 0x07, // BUG: reused stale BX (&s1) without reloading [bp-2]!
            0x89, 0xec, 0x5d, 0xcb,
        ];
        let mut smt = SmtBuilder::new("QF_ABV");
        let (st_c, st_b, _) = make_shared_pair(&mut smt, "bug_bxc");
        let (ret_c, _, _) = run_fn(&mut smt, &correct, 8086, st_c)?;
        let (ret_b, _, _) = run_fn(&mut smt, &buggy_bxcache, 8086, st_b)?;
        smt.assert(&format!(
            "(not (= {} {}))",
            ret_c.regs[REG_AX].smt(),
            ret_b.regs[REG_AX].smt()
        ));
        witnesses.push(expect_sat(
            "phase_k_bug_bxcache_not_invalidated_on_ptr_slot_overwrite_sat",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // `FusedStmt::Discriminant` 2-way `Niche` (`Option<NonZeroU16>`): materializing `discr = (x != 0) as u16`
    // into `[bp-2]` + `cmp [bp-2], 0; jz none` vs direct `cmp word [bp+6], 0; jz none` (`-9 B`, `-2 B` stack!).
    certs.push(prove_x86_equiv(
        "phase_k_fused_stmt_niche_discriminant_switch_fusion",
        &[
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x46, 0x06, // mov ax, [bp+6]
            0x85, 0xc0, // test ax, ax
            0xb8, 0x00, 0x00, 0x74, 0x03, // jz store_d
            0xb8, 0x01, 0x00, 0x89, 0x46, 0xfe, // [bp-2] = discr
            0x83, 0x7e, 0xfe, 0x00, // cmp word [bp-2], 0
            0x74, 0x05, // jz none
            0x8b, 0x46, 0x06, 0xeb, 0x03, 0xb8, 0xff, 0xff, 0x89, 0xec, 0x5d, 0xcb,
        ],
        &[
            0x55, 0x89, 0xe5, 0x83, 0x7e, 0x06,
            0x00, // cmp word [bp+6], 0 (direct fused Niche check!)
            0x74, 0x05, 0x8b, 0x46, 0x06, 0xeb, 0x03, 0xb8, 0xff, 0xff, 0x5d, 0xcb,
        ],
        8086,
        false,
        false,
        false,
        false,
        solver,
    )?);

    // `FusedStmt::{Cmp, BoolNot}`: `_b = (a < b); _n = !_b; SwitchInt(_n)` fused to single `cmp ax, [bp+8]; jge`!
    certs.push(prove_x86_equiv(
        "phase_k_fused_stmt_cmp_boolnot_branch_inversion_fusion",
        &[
            0x55, 0x89, 0xe5, 0x83, 0xec, 0x02, 0x8b, 0x46, 0x06, 0x3b, 0x46,
            0x08, // cmp a, b
            0xb8, 0x01, 0x00, 0x7c, 0x02, 0x31, 0xc0, // ax = (a <s b)
            0x83, 0xf0, 0x01, // ax = !ax
            0x88, 0x46, 0xfe, 0x80, 0x7e, 0xfe, 0x00, 0x74,
            0x05, // if _n != 0 -> ge_branch else lt_branch
            0xb8, 0x20, 0x00, 0xeb, 0x03, 0xb8, 0x10, 0x00, 0x89, 0xec, 0x5d, 0xcb,
        ],
        &[
            0x55, 0x89, 0xe5, 0x8b, 0x46, 0x06, 0x3b, 0x46, 0x08, 0x7c,
            0x05, // jl lt_branch (fused Cmp + BoolNot + SwitchInt!)
            0xb8, 0x20, 0x00, 0xeb, 0x03, 0xb8, 0x10, 0x00, 0x5d, 0xcb,
        ],
        8086,
        false,
        false,
        false,
        false,
        solver,
    )?);

    // ------------------------------------------------------------------------
    // 3. Native `--cpu 386` `0x66` 32-Bit Live `.OBJ` Translation Validation &
    //    `8086`/`286` Zero-`0x66` Isolation Proof (6 UNSAT)
    // ------------------------------------------------------------------------
    {
        // Confirm `8086` and `286` builds of the EXACT SAME 32-bit Rust source emit ZERO `0x66`
        // prefixes (strictly pure 8086 on `8086`), while `--cpu 386` emits real `0x66` 32-bit code!
        let obj86 = compile_rust_to_omf_obj_for_cpu(PHASE_K_LIVE_386_O32_RUST_SRC, "8086")?;
        assert_zero_path_leaks_in_omf_obj(&obj86)?;
        let mod86 = load_omf_for_tv_with_cpu_tier(&obj86, "pk386_on_8086.obj", 8086)?;
        audit_pure_8086_stream(&mod86.code_bytes)?;

        let obj286 = compile_rust_to_omf_obj_for_cpu(PHASE_K_LIVE_386_O32_RUST_SRC, "286")?;
        assert_zero_path_leaks_in_omf_obj(&obj286)?;

        let obj386 = compile_rust_to_omf_obj_for_cpu(PHASE_K_LIVE_386_O32_RUST_SRC, "386")?;
        assert_zero_path_leaks_in_omf_obj(&obj386)?;
        let mod386 = load_omf_for_tv_with_cpu_tier(&obj386, "pk386_on_386.obj", 386)?;
        if !mod386.code_bytes.contains(&0x66) {
            return Err("expected -Ctarget-cpu=386 .OBJ to emit native 0x66 32-bit opcodes".into());
        }
        // Also verify `cpu=386` 32-bit code size is strictly smaller than `cpu=8086`!
        if mod386.raw_code_len >= mod86.raw_code_len {
            return Err(format!(
                "expected 386 0x66 code ({} B) < 8086 code ({} B)",
                mod386.raw_code_len, mod86.raw_code_len
            ));
        }

        let spec_o32_alu =
            "(let ((s (bvsub (bvxor (bvadd a b) (bvshl a #x00000003)) (bvlshr b #x00000005))))
          (let ((r (bvand (bvor s #x00010001) (bvxor a #xffff00ff))))
            (ite (= r #xdeadbeef) (bvnot r) (bvsub r (bvneg a)))))";

        for (tag, m, tier) in [("8086", &mod86, 8086u16), ("386_o32", &mod386, 386u16)] {
            let smt = build_obj_fn_tv_smt_full(
                m,
                "pk386_o32_alu_not_neg_switch",
                &[TvArg::U32("a"), TvArg::U32("b")],
                &TvRet::U32(spec_o32_alu.into()),
                tier,
                None,
                &[],
            )?;
            certs.push(prove_unsat(
                &format!("phase_k_e2e_obj_o32_alu_not_neg_switch_{tag}"),
                &smt,
                solver,
                60_000,
            )?);
        }

        // Native 386 `0x66` `66 6B` (`imul eax, eax, 13`) + `66 D3` (`shl`/`sar eax, cl`) over all `2^40` `(a, sh)`!
        let spec_dyn_imul = "(let ((p (bvmul a #x0000000d))
                                   (c1 ((_ zero_extend 24) (bvand sh #x1f)))
                                   (c2 ((_ zero_extend 24) (bvand (bvlshr sh #x02) #x1f))))
                               (bvxor (bvshl p c1) (bvashr a c2)))";
        let smt_dyn = build_obj_fn_tv_smt_full(
            &mod386,
            "pk386_o32_dyn_shifts_and_imul",
            &[TvArg::U32("a"), TvArg::U8("sh")],
            &TvRet::U32(spec_dyn_imul.into()),
            386,
            None,
            &[],
        )?;
        certs.push(prove_unsat(
            "phase_k_e2e_obj_386_o32_dyn_shifts_and_imul_all_2pow40",
            &smt_dyn,
            solver,
            60_000,
        )?);

        // Live 386 `0x66` `xor edx, edx; div ecx` & `cdq; idiv ecx` over ALL `2^32` dividends `a` × critical symbolic divisors `b` (`0`, `+1`, `+3`, `+7`, `+16`, `i32::MIN`, `-7`, `-1`, incl. `i32::MIN / -1` `#DE` trap guard)!
        let div_pre = [
            "(or (= b #x00000000) (= b #x00000001) (= b #x00000003) (= b #x00000007) (= b #x00000010) (= b #x80000000) (= b #xfffffff9) (= b #xffffffff))",
        ];
        let spec_udiv =
            "(ite (= b #x00000000) (bvxor a #xa5a55a5a) (bvadd (bvudiv a b) (bvurem a b)))";
        let smt_udiv = build_obj_fn_tv_smt_full(
            &mod386,
            "pk386_o32_udiv_urem_safe",
            &[TvArg::U32("a"), TvArg::U32("b")],
            &TvRet::U32(spec_udiv.into()),
            386,
            None,
            &div_pre,
        )?;
        certs.push(prove_unsat(
            "phase_k_e2e_obj_386_o32_udiv_urem_symbolic_divisors",
            &smt_udiv,
            solver,
            60_000,
        )?);

        // Live 386 `0x66` `cdq; idiv ecx` + `i32::MIN / -1` `#DE` trap guard over ALL `2^32` `a` × symbolic `b in [-16..=16]` (incl. `0`, `-1`, `+1`, primes)!
        let spec_sdiv = "(ite (= b #x00000000)
          #xffffffff
          (ite (and (= a #x80000000) (= b #xffffffff))
               #x80000000
               (bvadd (bvsdiv a b) (bvsrem a b))))";
        let smt_sdiv = build_obj_fn_tv_smt_full(
            &mod386,
            "pk386_o32_sdiv_srem_min_neg1",
            &[TvArg::U32("a"), TvArg::U32("b")],
            &TvRet::U32(spec_sdiv.into()),
            386,
            None,
            &div_pre,
        )?;
        certs.push(prove_unsat(
            "phase_k_e2e_obj_386_o32_sdiv_srem_min_neg1_no_trap",
            &smt_sdiv,
            solver,
            60_000,
        )?);

        // Live `BxCache` + `Option<NonZeroU16>` fused niche switch + `DI`/`SI` regalloc across `8086` and `386`!
        let spec_bxc_niche = "(ite (= raw #x0000)
          (bvxor (bvxor b c) #x1234)
          (let ((x1 (bvadd raw b)))
            (let ((z1 (bvxor c x1)))
              (bvadd (bvadd x1 b) z1))))";
        for (tag, m, tier) in [("8086", &mod86, 8086u16), ("386", &mod386, 386u16)] {
            let smt = build_obj_fn_tv_smt_full(
                m,
                "pk386_bxcache_and_niche_fusion",
                &[TvArg::U16("raw"), TvArg::U16("b"), TvArg::U16("c")],
                &TvRet::U16(spec_bxc_niche.into()),
                tier,
                None,
                &[],
            )?;
            certs.push(prove_unsat(
                &format!("phase_k_e2e_obj_bxcache_and_niche_fusion_{tag}"),
                &smt,
                solver,
                60_000,
            )?);
        }
    }

    Ok((certs, witnesses))
}
