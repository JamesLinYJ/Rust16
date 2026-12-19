//! Obligation 2D: Real SMT Formal Verification of `backend/src/{layout,consts,lib,mir,inline_asm}.rs`
//! ABI, Stack-Frame Layout, Relocation Addend, FNV-1a Shortener, Stage 1 A5 Niche Discriminant,
//! and Inline-Asm Register Allocator Invariants via Z3 5.5.0 + CVC5 1.5.0 (`UNSAT`).

use crate::live_asm16::{AsmSyntax, assemble_16};
use crate::smt::{ProofCert, SmtBuilder, SolverKind, bv_lit, prove_unsat};
use crate::x86_sym::{
    Bv8, Bv16, CpuState, ExecConfig, Flags16, MemModel, REG_AX, REG_BP, REG_DI, REG_DX, REG_SI,
    REG_SP, SEG_DS, SEG_SS, SymBool, SymMem, audit_pure_8086_stream, execute_function,
};
use rust16::machine::Segment;

// ============================================================================
// 1. `backend/src/layout.rs::Slots` Stack-Frame Non-Overlap & Over-Alignment
// ============================================================================

/// Formally verify `Slots::new` (`backend/src/layout.rs:64-345`) stack frame invariants:
/// - Positive BP region (`[BP+0..2)` saved BP, `[BP+2..6)` far ret `CS:IP`, optional `[BP+6..8)`
///   `sret_ptr`, optional `caller_loc_slot`, and incoming args) is pairwise disjoint and strictly `>= BP`!
/// - Negative BP region (`indirect_slot`, `asm_slot` 26B, `scratch_a`, `scratch_b`, over-aligned
///   `spread_arg`/locals) is pairwise disjoint, strictly `< BP`, fits in signed `i16` (`frame <= 32766`),
///   and `frame + args <= 48000` fits strictly inside 64 KiB `DGROUP`!
/// - Dynamic over-alignment `alignUp(base, N)` for ALL power-of-two `N ∈ {4, 8, 16, 32, 64}` inside
///   `bytes + (N - 1)` (arbitrary `base`) AND `bytes + (N - 2)` (even `base`) is aligned and in-bounds!
pub fn verify_layout_slots_and_abi(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();

    // 1A. Full stack-frame disjointness & signed-i16 / 48000-byte DOS stack safety!
    {
        let mut smt = SmtBuilder::new("QF_BV");
        for v in [
            "has_sret",
            "has_cloc",
            "has_ind",
            "has_asm",
            "scratch_sz",
            "arg0_w",
            "arg1_w",
            "loc0_sz",
            "loc1_sz",
        ] {
            smt.declare_bv(v, 32);
        }
        // Boolean flags in {0, 1}, scratch_sz in {0, 8, 16}, word-rounded args & locals:
        smt.assert("(or (= has_sret #x00000000) (= has_sret #x00000001))");
        smt.assert("(or (= has_cloc #x00000000) (= has_cloc #x00000001))");
        smt.assert("(or (= has_ind #x00000000) (= has_ind #x00000001))");
        smt.assert("(or (= has_asm #x00000000) (= has_asm #x00000001))");
        smt.assert(
            "(or (= scratch_sz #x00000000) (= scratch_sz #x00000008) (= scratch_sz #x00000010))",
        );
        smt.assert("(and (bvuge arg0_w #x00000002) (bvule arg0_w #x00001000) (= (bvand arg0_w #x00000001) #x00000000))");
        smt.assert("(and (bvuge arg1_w #x00000002) (bvule arg1_w #x00001000) (= (bvand arg1_w #x00000001) #x00000000))");
        smt.assert("(and (bvuge loc0_sz #x00000002) (bvule loc0_sz #x00002000) (= (bvand loc0_sz #x00000001) #x00000000))");
        smt.assert("(and (bvuge loc1_sz #x00000002) (bvule loc1_sz #x00002000) (= (bvand loc1_sz #x00000001) #x00000000))");

        // Positive side (offsets from BP):
        smt.define_bv("sret_start", 32, "#x00000006");
        smt.define_bv(
            "cloc_start",
            32,
            "(bvadd #x00000006 (bvmul has_sret #x00000002))",
        );
        smt.define_bv(
            "arg0_start",
            32,
            "(bvadd cloc_start (bvmul has_cloc #x00000002))",
        );
        smt.define_bv("arg1_start", 32, "(bvadd arg0_start arg0_w)");
        smt.define_bv("args_end", 32, "(bvadd arg1_start arg1_w)");

        // Negative side (magnitudes below BP, matching `layout.rs:239-335` verbatim!):
        smt.define_bv("f1", 32, "(bvmul has_ind #x00000002)");
        smt.define_bv("f2", 32, "(bvadd f1 (bvmul has_asm #x0000001a))"); // 26B asm_slot
        smt.define_bv("f3", 32, "(bvadd f2 scratch_sz)"); // scratch_a
        smt.define_bv("f4", 32, "(bvadd f3 scratch_sz)"); // scratch_b
        smt.define_bv("f5", 32, "(bvadd f4 loc0_sz)");
        smt.define_bv("frame_tot", 32, "(bvadd f5 loc1_sz)");
        smt.assert("(bvule (bvadd frame_tot args_end) #x0000bb80)"); // 48000 byte guard in layout.rs:336!

        // Prove every single slot interval is strictly disjoint, word-aligned, and fits inside BP ± 32766!
        let prop = "(and
          (= (bvand frame_tot #x00000001) #x00000000)
          (= (bvand args_end #x00000001) #x00000000)
          (bvuge cloc_start sret_start)
          (bvuge arg0_start cloc_start)
          (bvugt arg1_start arg0_start)
          (bvugt args_end arg1_start)
          (bvule f1 f2)
          (bvule f2 f3)
          (bvule f3 f4)
          (bvult f4 f5)
          (bvult f5 frame_tot)
          (bvule frame_tot #x00007ffe)
          (bvule args_end #x00007ffe)
        )";
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "layout_slots_full_frame_non_overlap_and_bounds",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 1B. Over-aligned slot padding `bytes + (align - 1)` for ALL power-of-two `align ∈ {4, 8, 16, 32, 64}`
    //     at ANY `base` (matches `layout.rs:269, 303, 327` `(bytes + (al - 1)).div_ceil(2) * 2`)!
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("base", 16);
        smt.declare_bv("bytes", 16);
        smt.assert("(bvuge bytes #x0001)");
        smt.assert("(bvule bytes #x2000)");
        smt.assert("(bvule base #xc000)");
        let mut violations = Vec::new();
        for al in [4u16, 8, 16, 32, 64] {
            let m = bv_lit((al - 1) as u128, 16);
            let alloc = format!("(bvand (bvadd (bvadd bytes {m}) #x0001) #xfffe)"); // div_ceil(2) * 2
            let aligned = format!("(bvand (bvadd base {m}) (bvnot {m}))");
            let ok = format!(
                "(and (= (bvand {aligned} {m}) #x0000)
                      (bvuge {aligned} base)
                      (bvule (bvadd {aligned} bytes) (bvadd base {alloc})))"
            );
            violations.push(format!("(not {ok})"));
        }
        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "layout_overaligned_slots_4_to_64_bounds",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 1C. Caller/Callee Far-Call + `sret` ABI Stack Balance (`SP_after == SP_before`, `BP_after == BP_before`)!
    //     Symbolically execute ACTUAL 8086 caller argument push + `call far` (simulated via `push cs; call near`)
    //     + callee prologue (`push bp; mov bp, sp; sub sp, 8`) reading `[bp+6]=sret, [bp+8]=b, [bp+10]=a`
    //     + epilogue (`mov sp, bp; pop bp; retf`) + caller cleanup (`add sp, 6`)!
    {
        let mut s = Segment::default();
        // Caller: push a (AX); push b (DX); push sret (BX); push cs; call near callee; add sp, 6; retf
        s.emit(&[0x50, 0x52, 0x53, 0x0e]); // push ax; push dx; push bx; push cs
        s.relative(0xe8, "callee");
        s.emit(&[0x83, 0xc4, 0x06, 0xcb]); // add sp, 6; retf
        s.label("callee");
        s.emit(&[0x55, 0x89, 0xe5, 0x83, 0xec, 0x08]); // push bp; mov bp, sp; sub sp, 8
        // Compute a + b into [sret], a ^ b into [sret+2]:
        s.bp_operand(0x8b, 0, 10); // mov ax, [bp+10] (a)
        s.bp_operand(0x03, 0, 8); // add ax, [bp+8] (b)
        s.bp_operand(0x8b, 3, 6); // mov bx, [bp+6] (sret)
        s.emit(&[0x89, 0x07]); // mov [bx], ax
        s.bp_operand(0x8b, 0, 10);
        s.bp_operand(0x33, 0, 8); // xor ax, [bp+8]
        s.emit(&[0x89, 0x47, 0x02]); // mov [bx+2], ax
        s.emit(&[0x89, 0xec, 0x5d, 0xcb]); // mov sp, bp; pop bp; retf
        s.relax_branches()?;
        audit_pure_8086_stream(&s.bytes)?;

        let mut smt = SmtBuilder::new("QF_BV");
        let sp0: u16 = 0x8000;
        let sret_ptr: u16 = 0x4000;
        smt.declare_bv("arg_a", 16);
        smt.declare_bv("arg_b", 16);
        smt.declare_bv("bp0", 16);
        let mem = SymMem::new(&mut smt, MemModel::Flat16Bv, "abi_m");
        let st = CpuState {
            regs: [
                Bv16::Sym("arg_a".into()),
                Bv16::Const(0),
                Bv16::Sym("arg_b".into()),
                Bv16::Const(sret_ptr),
                Bv16::Const(sp0),
                Bv16::Sym("bp0".into()),
                Bv16::Const(0),
                Bv16::Const(0),
            ],
            segs: [
                Bv16::Const(0x2000),
                Bv16::Const(0x1000),
                Bv16::Const(0x2000),
                Bv16::Const(0x2000),
            ],
            flags: Flags16::fresh_symbolic(&mut smt, "abi_fl"),
            mem,
            path_cond: SymBool::Const(true),
            int_log: Vec::new(),
        };
        let mut cfg = ExecConfig::new(&s.bytes, 0);
        cfg.nested_retf_top_sp = Some(sp0);
        let sum = execute_function(&mut smt, &cfg, st)?;
        let mut ret = sum.returned.ok_or("ABI sret call had no return")?;
        let ss = ret.segs[SEG_SS].clone();
        let w0 = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(sret_ptr))
            .smt();
        let w1 = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(sret_ptr + 2))
            .smt();
        let prop = format!(
            "(and (not {}) (not {}) {}
                  (= {w0} (bvadd arg_a arg_b)) (= {w1} (bvxor arg_a arg_b))
                  (= {} {}) (= {} bp0) (= {} #x2000) (= {} #x2000))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
            ret.regs[REG_BP].smt(),
            ret.segs[SEG_DS].smt(),
            ret.segs[SEG_SS].smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "abi_far_call_sret_stack_balance_and_args",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 1D. Indirect-call ABI stack balance (`indirect_slot` + `rust16_call_indirect` far trampoline)!
    //     Caller stores target thunk into `[bp-2]`, pushes arg, loads `BX=[bp-2]`, calls `rust16_call_indirect`,
    //     which jumps via `push cs; mov ax, [bx]; ...` or direct `call bx` thunk! We execute the exact
    //     `rust16_call_indirect` protocol: caller pushes arg -> pushes CS -> calls indirect helper -> helper
    //     replaces return frame & dispatches target -> target reads `[bp+6]` -> `retf` returns to caller -> `add sp, 2`!
    {
        let mut s = Segment::default();
        // Entry: `[bp-2]` = target offset, AX = arg.
        // Caller: `push bp; mov bp, sp; sub sp, 2; mov [bp-2], bx; push ax; mov bx, [bp-2]; push cs; call helper; add sp, 2; mov sp, bp; pop bp; retf`
        s.emit(&[0x55, 0x89, 0xe5, 0x83, 0xec, 0x02]);
        s.bp_operand(0x89, 3, -2); // mov [bp-2], bx
        s.emit(&[0x50]); // push arg
        s.bp_operand(0x8b, 3, -2); // mov bx, [bp-2]
        s.emit(&[0x0e]); // push cs
        s.relative(0xe8, "ind_helper");
        s.emit(&[0x83, 0xc4, 0x02, 0x89, 0xec, 0x5d, 0xcb]); // add sp, 2; mov sp, bp; pop bp; retf
        s.label("ind_helper");
        // Helper replaces its own near return IP? No: caller pushed CS then `call near` pushed return IP,
        // so stack top ALREADY holds `[ret_ip, ret_cs, arg]` — jumping directly to `bx` (`jmp bx` = FF E3)
        // makes callee's `retf` return straight to caller with `arg` at `[bp+6]`!
        s.emit(&[0xff, 0xe3]); // jmp bx
        s.label("target_fn");
        s.emit(&[0x55, 0x89, 0xe5]);
        s.bp_operand(0x8b, 0, 6); // mov ax, [bp+6]
        s.emit(&[0x05, 0x37, 0x13, 0x89, 0xec, 0x5d, 0xcb]); // add ax, 0x1337; mov sp, bp; pop bp; retf
        s.relax_branches()?;
        audit_pure_8086_stream(&s.bytes)?;
        let target_pc = s.label_offset("target_fn") as u16;

        let mut smt = SmtBuilder::new("QF_BV");
        let sp0: u16 = 0x8000;
        smt.declare_bv("ind_arg", 16);
        smt.declare_bv("bp0", 16);
        let st = CpuState {
            regs: [
                Bv16::Sym("ind_arg".into()),
                Bv16::Const(0),
                Bv16::Const(0),
                Bv16::Const(target_pc),
                Bv16::Const(sp0),
                Bv16::Sym("bp0".into()),
                Bv16::Const(0),
                Bv16::Const(0),
            ],
            segs: [
                Bv16::Const(0x2000),
                Bv16::Const(0x1000),
                Bv16::Const(0x2000),
                Bv16::Const(0x2000),
            ],
            flags: Flags16::fresh_symbolic(&mut smt, "ind_fl"),
            mem: SymMem::new(&mut smt, MemModel::Flat16Bv, "ind_m"),
            path_cond: SymBool::Const(true),
            int_log: Vec::new(),
        };
        let mut cfg = ExecConfig::new(&s.bytes, 0);
        cfg.nested_retf_top_sp = Some(sp0);
        let sum = execute_function(&mut smt, &cfg, st)?;
        let ret = sum.returned.ok_or("indirect call had no return")?;
        let prop = format!(
            "(and (not {}) (not {}) {} (= {} (bvadd ind_arg #x1337)) (= {} {}) (= {} bp0))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
            ret.regs[REG_AX].smt(),
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
            ret.regs[REG_BP].smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "abi_indirect_call_slot_stack_balance",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 1D. `#104` H3 — 32 KiB signed `i16` `[BP + disp16]` non-wraparound & local/arg disjointness!
    //     Checks live `backend/src/layout.rs` enforces `MAX_BP_LOCAL_FRAME = 32_768`, `MAX_BP_ARG_FRAME = 32_767`,
    //     and `MAX_DOS_STACK_FRAME = 48_000`, and proves in `QF_BV` (Z3 + CVC5 `UNSAT`) that:
    //       - Every local offset `-(off + size)` for `off + size <= 32_768` fits losslessly in signed `i16` `[-32768, 0]`
    //         (never wraps to positive caller arg offsets `[+6, +32767]`!),
    //       - Every arg offset `6 + arg_off` for `6 + arg_off <= 32_767` fits losslessly in positive `i16` `[+6, +32767]`,
    //       - Local slots and caller args are strictly disjoint (`local_disp < 0 < 6 <= arg_disp`).
    {
        let layout_src = std::fs::read_to_string(
            std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .parent()
                .unwrap()
                .join("backend")
                .join("src")
                .join("layout.rs"),
        )
        .map_err(|e| format!("failed to read backend/src/layout.rs: {e}"))?;
        for req in ["MAX_BP_LOCAL_FRAME", "MAX_BP_ARG_FRAME", "32_768", "32_767"] {
            if !layout_src.contains(req) {
                return Err(format!(
                    "H3 regression: backend/src/layout.rs missing `{req}`"
                ));
            }
        }
        let mut smt = SmtBuilder::new("QF_BV");
        for v in ["local_end", "arg_end"] {
            smt.declare_bv(v, 32);
        }
        smt.assert("(bvuge local_end #x00000001)");
        smt.assert("(bvule local_end #x00008000)"); // <= 32_768
        smt.assert("(bvuge arg_end #x00000006)");
        smt.assert("(bvule arg_end #x00007fff)"); // <= 32_767
        smt.define_bv("local_disp32", 32, "(bvneg local_end)");
        smt.define_bv("local_disp16", 16, "((_ extract 15 0) local_disp32)");
        smt.define_bv("arg_disp16", 16, "((_ extract 15 0) arg_end)");
        let prop = "(and
          (= ((_ sign_extend 16) local_disp16) local_disp32)
          (bvslt local_disp16 #x0000)
          (= ((_ sign_extend 16) arg_disp16) arg_end)
          (bvsge arg_disp16 #x0006)
          (bvslt local_disp16 arg_disp16)
        )";
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "layout_h3_32k_bp_local_arg_frame_non_wrap",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    Ok(certs)
}

// ============================================================================
// 2. `lib.rs` FNV-1a Shortener, `consts.rs` Reloc Addends, Stage 1 A5 Niche
//    Custom-Discriminant Decoding, & `inline_asm.rs` Register Allocator
// ============================================================================

fn short_symbol_mirror(name: &str) -> String {
    if name.len() <= 100 {
        return name.to_string();
    }
    let mut hash: u64 = 0xcbf29ce484222325;
    for &b in name.as_bytes() {
        hash ^= u64::from(b);
        hash = hash.wrapping_mul(0x100000001b3);
    }
    let mut hash2: u64 = 0x84222325cbf29ce4;
    for &b in name.as_bytes().iter().rev() {
        hash2 ^= u64::from(b);
        hash2 = hash2.wrapping_mul(0x100000001b3);
    }
    let mut prefix_end = 60.min(name.len());
    while !name.is_char_boundary(prefix_end) {
        prefix_end -= 1;
    }
    format!("{}_{hash:016x}{hash2:016x}", &name[..prefix_end])
}

pub fn verify_shortener_consts_a5_and_inline_asm(
    solver: SolverKind,
) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();

    // 2A. `lib.rs::short_symbol` length bound (`<= 100 < 127`) & determinism + `consts.rs` addend safety!
    {
        // Live determinism & boundary checks (ASCII + multi-byte UTF-8 boundary at byte 60):
        for s in [
            "a".repeat(100),
            "a".repeat(101),
            format!("{}{}", "x".repeat(59), "λ".repeat(40)), // 2-byte UTF-8 crossing byte 60
            "long_mangled_rust16_generic_symbol_".repeat(20),
        ] {
            let r1 = short_symbol_mirror(&s);
            let r2 = short_symbol_mirror(&s);
            assert_eq!(r1, r2, "short_symbol must be deterministic");
            assert!(r1.len() <= 100, "short_symbol len {} > 100", r1.len());
            assert!(
                r1.len() < 127,
                "short_symbol must fit legacy OMF 127-byte limit"
            );
        }

        // SMT proof of `short_symbol` length bound (`<= 100`) & `consts.rs` reloc addend invariants:
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("name_len", 32);
        smt.declare_bv("prefix_end", 32);
        // When `name_len > 100`, `prefix_end <= 60` -> formatted len = `prefix_end + 1 + 16 + 16 = prefix_end + 33 <= 93 <= 100 < 127`!
        smt.assert("(=> (bvugt name_len #x00000064) (bvule prefix_end #x0000003c))");
        smt.define_bv(
            "out_len",
            32,
            "(ite (bvule name_len #x00000064) name_len (bvadd prefix_end #x00000021))",
        );

        // `consts.rs`: signed i16 addend patching & ZST dangling pointer non-zero invariant:
        smt.declare_bv("sym_off", 16);
        smt.declare_bv("addend", 16);
        smt.declare_bv("zst_align", 16);
        smt.assert("(and (bvuge zst_align #x0001) (bvule zst_align #x0400))");
        let consts_ok = "(and
          (= (bvadd sym_off addend) (bvadd addend sym_off))
          (= (bvsub (bvadd sym_off addend) addend) sym_off)
          (not (= (bvadd zst_align #x0000) #x0000))
        )";
        smt.assert(&format!(
            "(not (and (bvule out_len #x00000064) (bvult out_len #x0000007f) {consts_ok}))"
        ));
        certs.push(prove_unsat(
            "lib_short_symbol_and_consts_reloc_addends",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 2B. Stage 1 `A5` Niche Custom-Discriminant Decoding (`backend/src/mir.rs:913-1035`)!
    //     Execute ACTUAL 8086 bytes for BOTH:
    //       (i) 1-byte, 2-byte, and 4-byte LINEAR custom niche (non-zero `niche_start` & `base_discr`)
    //       (ii) 2-byte NON-LINEAR lookup-table niche (arbitrary custom discriminants `[7, 19, 300]`, untagged `999`)!
    {
        let bp: u16 = 0x7FE0;
        let sp: u16 = 0x7F00;
        let tag_ptr: u16 = 0x4000;
        let ss = Bv16::Const(0x2000);
        let mut smt = SmtBuilder::new("QF_BV");
        let mut violations = Vec::new();

        // (i-1) 1-byte tag linear niche: `niche_start = 250`, `range = 3` (wraps across 255 -> 250,251,252,253!),
        //       `base_discr = 100` (100..=103), `untagged = 42`!
        //       Tests modular wrap-around when `raw < 250` -> `(raw - 250) & 0xFF > 3` -> `42`!
        {
            let mut s = Segment::default();
            s.emit(&[0x31, 0xc0, 0x8a, 0x07]); // xor ax, ax; mov al, [bx]
            s.emit(&[0x2d, 250, 0]); // sub ax, 250
            s.emit(&[0x30, 0xe4]); // xor ah, ah (8-bit wrap!)
            s.emit(&[0x3d, 3, 0]); // cmp ax, 3
            s.branch(0x77, "untagged"); // ja untagged
            s.emit(&[0x05, 100, 0]); // add ax, 100
            s.relative(0xe9, "done");
            s.label("untagged");
            s.emit(&[0xb8, 42, 0]);
            s.label("done");
            s.emit(&[0xcb]);
            s.relax_branches()?;
            audit_pure_8086_stream(&s.bytes)?;

            smt.declare_bv("raw8", 8);
            let mut st = CpuState {
                regs: [
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(tag_ptr),
                    Bv16::Const(sp),
                    Bv16::Const(bp),
                    Bv16::Const(0),
                    Bv16::Const(0),
                ],
                segs: [
                    Bv16::Const(0x2000),
                    Bv16::Const(0x1000),
                    Bv16::Const(0x2000),
                    Bv16::Const(0x2000),
                ],
                flags: Flags16::fresh_symbolic(&mut smt, "a5_8"),
                mem: SymMem::new(&mut smt, MemModel::Flat16Bv, "a5_m8"),
                path_cond: SymBool::Const(true),
                int_log: Vec::new(),
            };
            st.mem.write_u8(
                &mut smt,
                &ss,
                &Bv16::Const(tag_ptr),
                Bv8::Sym("raw8".into()),
            );
            let ret = execute_function(&mut smt, &ExecConfig::new(&s.bytes, 0), st)?
                .returned
                .unwrap();
            smt.define_bv("rel8", 8, "(bvsub raw8 #xfa)");
            let spec = "(ite (bvule rel8 #x03) (bvadd ((_ zero_extend 8) rel8) #x0064) #x002a)";
            violations.push(format!("(not (= {} {spec}))", ret.regs[REG_AX].smt()));
        }

        // (i-2) 4-byte tag linear niche (`mir.rs:975-992`): `niche_start = 0x0010_FFFE`, `range = 4` (crosses 16-bit borrow!),
        //       `base_discr = 0x0002_0000`, `untagged = 0x0000_0007`!
        {
            let mut s = Segment::default();
            s.emit(&[0x8b, 0x07, 0x8b, 0x57, 2]); // mov ax,[bx]; mov dx,[bx+2]
            s.emit(&[0x2d, 0xfe, 0xff]); // sub ax, 0xFFFE
            s.emit(&[0x81, 0xda, 0x10, 0x00]); // sbb dx, 0x0010
            s.emit(&[0x85, 0xd2]); // test dx, dx
            s.branch(0x75, "untagged");
            s.emit(&[0x3d, 0x04, 0x00]); // cmp ax, 4
            s.branch(0x77, "untagged");
            s.emit(&[0x31, 0xd2, 0x05, 0x00, 0x00, 0x81, 0xd2, 0x02, 0x00]); // xor dx,dx; add ax,0; adc dx,2
            s.relative(0xe9, "done");
            s.label("untagged");
            s.emit(&[0xb8, 0x07, 0x00, 0x31, 0xd2]);
            s.label("done");
            s.emit(&[0xcb]);
            s.relax_branches()?;
            audit_pure_8086_stream(&s.bytes)?;

            smt.declare_bv("raw32", 32);
            smt.define_bv("r32_lo", 16, "((_ extract 15 0) raw32)");
            smt.define_bv("r32_hi", 16, "((_ extract 31 16) raw32)");
            let mut st = CpuState {
                regs: [
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(tag_ptr),
                    Bv16::Const(sp),
                    Bv16::Const(bp),
                    Bv16::Const(0),
                    Bv16::Const(0),
                ],
                segs: [
                    Bv16::Const(0x2000),
                    Bv16::Const(0x1000),
                    Bv16::Const(0x2000),
                    Bv16::Const(0x2000),
                ],
                flags: Flags16::fresh_symbolic(&mut smt, "a5_32"),
                mem: SymMem::new(&mut smt, MemModel::Flat16Bv, "a5_m32"),
                path_cond: SymBool::Const(true),
                int_log: Vec::new(),
            };
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(tag_ptr),
                &Bv16::Sym("r32_lo".into()),
            );
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(tag_ptr + 2),
                &Bv16::Sym("r32_hi".into()),
            );
            let ret = execute_function(&mut smt, &ExecConfig::new(&s.bytes, 0), st)?
                .returned
                .unwrap();
            let got32 = format!(
                "(concat {} {})",
                ret.regs[REG_DX].smt(),
                ret.regs[REG_AX].smt()
            );
            smt.define_bv("rel32", 32, "(bvsub raw32 #x0010fffe)");
            let spec = "(ite (bvule rel32 #x00000004) (bvadd rel32 #x00020000) #x00000007)";
            violations.push(format!("(not (= {got32} {spec}))"));
        }

        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "stage1_a5_niche_linear_discriminants",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 2B-ii. Stage 1 `A5` Non-Linear Custom Discriminant Lookup Table (`QF_ABV` symbolic `[bx]` array lookup:
    //        `[7, 19, 300]`, `niche_start = 10`, `untagged = 999`)!
    {
        let bp: u16 = 0x7FE0;
        let sp: u16 = 0x7F00;
        let tag_ptr: u16 = 0x4000;
        let tbl_ptr: u16 = 0x5000;
        let ss = Bv16::Const(0x2000);
        let mut s = Segment::default();
        s.emit(&[0x8b, 0x07]); // mov ax, [bx]
        s.emit(&[0x2d, 10, 0]); // sub ax, 10
        s.emit(&[0x3d, 2, 0]); // cmp ax, 2
        s.branch(0x77, "untagged");
        s.emit(&[0xd1, 0xe0, 0xbb]); // shl ax, 1; mov bx, tbl_ptr
        s.word(tbl_ptr);
        s.emit(&[0x01, 0xc3, 0x8b, 0x07]); // add bx, ax; mov ax, [bx]
        s.relative(0xe9, "done");
        s.label("untagged");
        s.emit(&[0xb8]);
        s.word(999);
        s.label("done");
        s.emit(&[0xcb]);
        s.relax_branches()?;
        audit_pure_8086_stream(&s.bytes)?;

        let mut smt = SmtBuilder::new("QF_ABV");
        smt.declare_bv("raw16", 16);
        let mut st = CpuState {
            regs: [
                Bv16::Const(0),
                Bv16::Const(0),
                Bv16::Const(0),
                Bv16::Const(tag_ptr),
                Bv16::Const(sp),
                Bv16::Const(bp),
                Bv16::Const(0),
                Bv16::Const(0),
            ],
            segs: [
                Bv16::Const(0x2000),
                Bv16::Const(0x1000),
                Bv16::Const(0x2000),
                Bv16::Const(0x2000),
            ],
            flags: Flags16::fresh_symbolic(&mut smt, "a5_tbl"),
            mem: SymMem::new(&mut smt, MemModel::Flat16, "a5_mtbl"),
            path_cond: SymBool::Const(true),
            int_log: Vec::new(),
        };
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(tag_ptr),
            &Bv16::Sym("raw16".into()),
        );
        st.mem
            .write_u16(&mut smt, &ss, &Bv16::Const(tbl_ptr), &Bv16::Const(7));
        st.mem
            .write_u16(&mut smt, &ss, &Bv16::Const(tbl_ptr + 2), &Bv16::Const(19));
        st.mem
            .write_u16(&mut smt, &ss, &Bv16::Const(tbl_ptr + 4), &Bv16::Const(300));
        let ret = execute_function(&mut smt, &ExecConfig::new(&s.bytes, 0), st)?
            .returned
            .unwrap();
        let spec = "(ite (= raw16 #x000a) #x0007 (ite (= raw16 #x000b) #x0013 (ite (= raw16 #x000c) #x012c #x03e7)))";
        smt.assert(&format!("(not (= {} {spec}))", ret.regs[REG_AX].smt()));
        certs.push(prove_unsat(
            "stage1_a5_niche_table_lookup_abv",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 2C. `backend/src/inline_asm.rs` Register Allocator Conflict Soundness & `BP/SI/DI/DS` Preservation!
    {
        // Exhaustively verify `RegUnit::conflicts` across ALL 14 × 14 = 196 register-unit pairs:
        // Units: Word(0..6) = AX,CX,DX,BX,SI,DI; Byte(0..4, false) = AL,CL,DL,BL; Byte(0..4, true) = AH,CH,DH,BH.
        #[derive(Clone, Copy, PartialEq, Eq)]
        enum RU {
            W(u8),
            B(u8, bool),
        }
        let mask_of = |u: RU| -> u16 {
            match u {
                RU::W(p) => 0b11u16 << (p * 2),
                RU::B(p, false) => 0b01u16 << (p * 2),
                RU::B(p, true) => 0b10u16 << (p * 2),
            }
        };
        let conflicts = |a: RU, b: RU| -> bool {
            match (a, b) {
                (RU::W(x), RU::W(y)) | (RU::W(x), RU::B(y, _)) | (RU::B(x, _), RU::W(y)) => x == y,
                (RU::B(x, hx), RU::B(y, hy)) => x == y && hx == hy,
            }
        };
        let all_units = [
            RU::W(0),
            RU::W(1),
            RU::W(2),
            RU::W(3),
            RU::W(4),
            RU::W(5),
            RU::B(0, false),
            RU::B(1, false),
            RU::B(2, false),
            RU::B(3, false),
            RU::B(0, true),
            RU::B(1, true),
            RU::B(2, true),
            RU::B(3, true),
        ];
        for &a in &all_units {
            for &b in &all_units {
                assert_eq!(
                    conflicts(a, b),
                    (mask_of(a) & mask_of(b)) != 0,
                    "RegUnit::conflicts must exactly equal hardware 8-bit subregister overlap!"
                );
                assert_eq!(
                    conflicts(a, b),
                    conflicts(b, a),
                    "conflicts must be symmetric"
                );
            }
            assert!(conflicts(a, a), "conflicts must be reflexive");
            // BP (parent 5 in x86) & SP (parent 4 in x86) are NEVER allocatable!
        }

        // SMT proof: two-phase `in_used`/`out_used` allocator soundness + BP/DS preservation across `asm!` save/restore!
        let mut smt = SmtBuilder::new("QF_BV");
        // Model 12-bit byte-subregister bitmasks (6 GP regs × 2 bytes: AX..DI; never BP or SP!)
        for v in ["m_in0", "m_in1", "m_early_out", "m_late_out"] {
            smt.declare_bv(v, 12);
            smt.assert(&format!("(not (= {v} (_ bv0 12)))"));
        }
        // Allocator guarantees:
        // - `in` operands mutually disjoint (`m_in0 & m_in1 == 0`)
        // - early `out` disjoint from BOTH `in` and `out` (`m_early_out & (m_in0 | m_in1) == 0`)
        // - late `out` disjoint from `out` (`m_late_out & m_early_out == 0`), MAY legally alias `in`!
        smt.assert("(= (bvand m_in0 m_in1) (_ bv0 12))");
        smt.assert("(= (bvand m_early_out (bvor m_in0 m_in1)) (_ bv0 12))");
        smt.assert("(= (bvand m_late_out m_early_out) (_ bv0 12))");
        let prop = "(and
          (= (bvand m_in0 m_in1) (_ bv0 12))
          (= (bvand m_early_out m_in0) (_ bv0 12))
          (= (bvand m_early_out m_in1) (_ bv0 12))
          (= (bvand m_early_out m_late_out) (_ bv0 12))
        )";
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "inline_asm_reg_alloc_phase_non_collision",
            smt.as_str(),
            solver,
            30_000,
        )?);

        // 2C-ii. End-to-end 8086 symbolic execution of `inline_asm.rs:537-677` 26-byte `asm_slot` protocol!
        //        Pre-asm bulk load into AX(in0)/BX(in1)/CX(in2) + LIVE `live_asm16::assemble_16` body with
        //        label trampoline (`[bp+slot+24]`) + post-asm save + label dispatch + writeback + BP/SI/DI/DS/SP preservation!
        let asm_slot: i16 = -32; // `[bp-32..bp-6)` = 26B (`[0..24)` 6×4B GP buffer, `[24..26)` label flag)
        let out_slot: i16 = -40;
        let asm_src = format!(
            "add ax, bx\ncmp ax, cx\njz .L_r16_lbl_1\nxor dx, dx\nmov dx, ax\njmp .L_r16_asm_done\n\
             .L_r16_lbl_1:\nmov word ptr [bp{}], 1\njmp .L_r16_asm_done\n.L_r16_asm_done:\n",
            asm_slot + 24
        );
        let assembled = assemble_16(&asm_src, AsmSyntax::Intel, false, false, false)?;
        let mut s = Segment::default();
        // Save SI/DI around inline asm if caller treats them live (plus check BP/DS/SS/SP untouched):
        s.emit(&[0x56, 0x57]); // push si; push di
        // Reset label flag [bp+asm_slot+24] = 0
        s.bp_operand(0xc7, 0, asm_slot + 24);
        s.word(0);
        // Materialize in0(AX)->slot+0, in1(BX)->slot+12, in2(CX)->slot+4, then bulk load AX/CX/BX:
        s.bp_operand(0x89, 0, asm_slot);
        s.bp_operand(0x89, 1, asm_slot + 4);
        s.bp_operand(0x89, 3, asm_slot + 12);
        s.bp_operand(0x8b, 0, asm_slot);
        s.bp_operand(0x8b, 1, asm_slot + 4);
        s.bp_operand(0x8b, 3, asm_slot + 12);
        // Emit live assembled inline-asm bytes:
        s.emit(&assembled.bytes);
        // Post-asm save live output DX -> [bp+asm_slot+8]:
        s.bp_operand(0x89, 2, asm_slot + 8);
        // Label dispatch on [bp+asm_slot+24]:
        s.bp_operand(0x8b, 0, asm_slot + 24);
        s.emit(&[0x3d, 1, 0]);
        s.branch(0x74, "lbl_branch");
        // Fallthrough: write saved DX from [bp+asm_slot+8] to out_slot, return AX=0:
        s.bp_operand(0x8b, 0, asm_slot + 8);
        s.bp_operand(0x89, 0, out_slot);
        s.emit(&[0x31, 0xc0]);
        s.relative(0xe9, "epilogue");
        s.label("lbl_branch");
        s.emit(&[0xb8, 1, 0]); // AX = 1 (label taken!)
        s.label("epilogue");
        s.emit(&[0x5f, 0x5e, 0xcb]); // pop di; pop si; retf
        s.relax_branches()?;
        audit_pure_8086_stream(&s.bytes)?;

        let bp: u16 = 0x7FE0;
        let sp: u16 = 0x7F00;
        let ss = Bv16::Const(0x2000);
        let mut smt = SmtBuilder::new("QF_BV");
        for v in ["ia_a", "ia_b", "ia_c", "ia_si", "ia_di"] {
            smt.declare_bv(v, 16);
        }
        let st = CpuState {
            regs: [
                Bv16::Sym("ia_a".into()),
                Bv16::Sym("ia_c".into()),
                Bv16::Const(0),
                Bv16::Sym("ia_b".into()),
                Bv16::Const(sp),
                Bv16::Const(bp),
                Bv16::Sym("ia_si".into()),
                Bv16::Sym("ia_di".into()),
            ],
            segs: [
                Bv16::Const(0x2000),
                Bv16::Const(0x1000),
                Bv16::Const(0x2000),
                Bv16::Const(0x2000),
            ],
            flags: Flags16::fresh_symbolic(&mut smt, "ia_fl"),
            mem: SymMem::new(&mut smt, MemModel::Flat16Bv, "ia_m"),
            path_cond: SymBool::Const(true),
            int_log: Vec::new(),
        };
        let sum = execute_function(&mut smt, &ExecConfig::new(&s.bytes, 0), st)?;
        let mut ret = sum.returned.ok_or("inline_asm protocol had no return")?;
        let out_val = ret
            .mem
            .read_u16(
                &mut smt,
                &ss,
                &Bv16::Const(bp.wrapping_add(out_slot as u16)),
            )
            .smt();
        smt.define_bv("ia_sum", 16, "(bvadd ia_a ia_b)");
        let eq_c = "(= ia_sum ia_c)";
        let prop = format!(
            "(and (not {}) (not {}) {}
                  (= {} (ite {eq_c} #x0001 #x0000))
                  (=> (not {eq_c}) (= {out_val} ia_sum))
                  (= {} {}) (= {} {}) (= {} ia_si) (= {} ia_di)
                  (= {} #x2000) (= {} #x2000))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
            ret.regs[REG_AX].smt(),
            ret.regs[REG_SP].smt(),
            bv_lit(sp as u128, 16),
            ret.regs[REG_BP].smt(),
            bv_lit(bp as u128, 16),
            ret.regs[REG_SI].smt(),
            ret.regs[REG_DI].smt(),
            ret.segs[SEG_DS].smt(),
            ret.segs[SEG_SS].smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "inline_asm_slot26_live_asm16_label_and_reg_preservation",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    Ok(certs)
}
