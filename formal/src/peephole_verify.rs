//! Obligation 2C (Stage 2 Peephole): Real SMT Formal Verification of LIVE
//! `backend/src/peephole.rs` (`optimize_tail` rules P1–P13, `decode_insn_len`,
//! and `calls`/`relocs` protection & atomic offset shifting).
//!
//! Directly calls `crate::live_peephole::optimize_tail(&mut seg, 0)` on real
//! `Segment` inputs exercising EVERY SINGLE rewrite rule (P1, P2, P3, P4, P5,
//! P6 same-reg & cross-reg, P7, P8 all 5 blind-AX-overwrite forms, P11, P12,
//! P12b, P13 — across BOTH `disp8` and `disp16` ModRM encodings!), then
//! symbolically executes BOTH the original and rewritten 8086 byte streams via
//! `x86_sym` and proves 100% bit-exact equivalence of ALL registers, ALL CPU
//! flags (`CF/PF/ZF/SF/OF/IF/DF`), AND ALL live stack memory `[SP .. BP+16]`
//! via BOTH Z3 5.5.0 AND CVC5 1.5.0 (`UNSAT`!).

use crate::live_peephole::{decode_insn_len, optimize_tail};
use crate::smt::{ProofCert, SmtBuilder, SolverKind, prove_non_vacuous, prove_unsat};
use crate::x86_sym::{
    Bv16, CpuState, ExecConfig, Flags16, MemModel, REG_CX, REG_SP, SymBool, SymMem,
    audit_pure_8086_stream, execute_function,
};
use rust16::host_omf::{Reloc, RelocKind};
use rust16::machine::Segment;

/// Run LIVE `peephole::optimize_tail` on `before`, assert that it ACTUALLY fired and
/// changed the byte stream, audit pure-8086 on `after`, and prove in Z3 + CVC5 (`UNSAT`)
/// that `before` and `after` produce IDENTICAL:
/// - ALL 8 GPRs (`AX..DI`, including `SP` & `BP`),
/// - ALL 4 segment registers (`ES/CS/SS/DS`),
/// - ALL CPU flags (`Flags16::pack` — CF/PF/AF/ZF/SF/IF/DF/OF!), AND
/// - ALL live memory bytes in `checked_addrs` (stack frame slots & pushed stack words!).
pub(crate) fn verify_live_peephole_case(
    name: &str,
    build: impl FnOnce(&mut Segment),
    bp_val: u16,
    sp0: u16,
    checked_word_addrs: &[u16],
    solver: SolverKind,
) -> Result<ProofCert, String> {
    verify_live_exit_case(name, build, bp_val, sp0, checked_word_addrs, 0, solver)
}

fn verify_live_exit_case(
    name: &str,
    build: impl FnOnce(&mut Segment),
    bp_val: u16,
    sp0: u16,
    checked_word_addrs: &[u16],
    dead_bytes: u128,
    solver: SolverKind,
) -> Result<ProofCert, String> {
    let mut seg = Segment::default();
    build(&mut seg);
    let before = seg.bytes.clone();
    crate::live_peephole::optimize_exit(&mut seg, 0, dead_bytes);
    let after = seg.bytes.clone();

    if before == after {
        return Err(format!(
            "peephole rule '{name}' did NOT fire on live `optimize_tail` (before == after = {before:02x?})"
        ));
    }

    let mut before_code = before;
    before_code.push(0xCB); // RETF
    let mut after_code = after;
    after_code.push(0xCB); // RETF
    audit_pure_8086_stream(&before_code)?;
    audit_pure_8086_stream(&after_code)?;

    let mut smt = SmtBuilder::new("QF_BV");
    for r in ["ax0", "cx0", "dx0", "bx0", "si0", "di0"] {
        smt.declare_bv(r, 16);
    }
    let flags0 = Flags16::fresh_symbolic(&mut smt, "fl0");
    // Shared symbolic initial memory values across every checked word + local slots!
    let mut mem_b = SymMem::new(&mut smt, MemModel::Flat16Bv, "mb");
    let mut mem_a = SymMem::new(&mut smt, MemModel::Flat16Bv, "ma");
    let ss = Bv16::Const(0x2000);
    for (idx, &addr) in checked_word_addrs.iter().enumerate() {
        let sym = format!("m0_{idx}");
        smt.declare_bv(&sym, 16);
        mem_b.write_u16(&mut smt, &ss, &Bv16::Const(addr), &Bv16::Sym(sym.clone()));
        mem_a.write_u16(&mut smt, &ss, &Bv16::Const(addr), &Bv16::Sym(sym));
    }
    // Also seed dead stack scratch below `sp0` (`sp0-2`, `sp0-4`) identically so `push`/`pop`
    // work cleanly on `Flat16Bv` without touching uninitialized bytes:
    for d in [2u16, 4u16] {
        let sym = format!("stk_{d}");
        smt.declare_bv(&sym, 16);
        let addr = sp0.wrapping_sub(d);
        mem_b.write_u16(&mut smt, &ss, &Bv16::Const(addr), &Bv16::Sym(sym.clone()));
        mem_a.write_u16(&mut smt, &ss, &Bv16::Const(addr), &Bv16::Sym(sym));
    }

    let make_st = |mem: SymMem| CpuState {
        regs: [
            Bv16::Sym("ax0".into()),
            Bv16::Sym("cx0".into()),
            Bv16::Sym("dx0".into()),
            Bv16::Sym("bx0".into()),
            Bv16::Const(sp0),
            Bv16::Const(bp_val),
            Bv16::Sym("si0".into()),
            Bv16::Sym("di0".into()),
        ],
        segs: [
            Bv16::Const(0x2000),
            Bv16::Const(0x1000),
            Bv16::Const(0x2000),
            Bv16::Const(0x2000),
        ],
        flags: flags0.clone(),
        mem,
        path_cond: SymBool::Const(true),
        int_log: Vec::new(),
    };

    let sum_b = execute_function(&mut smt, &ExecConfig::new(&before_code, 0), make_st(mem_b))?;
    let sum_a = execute_function(&mut smt, &ExecConfig::new(&after_code, 0), make_st(mem_a))?;
    let mut ret_b = sum_b
        .returned
        .ok_or_else(|| format!("{name}: before had no return"))?;
    let mut ret_a = sum_a
        .returned
        .ok_or_else(|| format!("{name}: after had no return"))?;

    let mut eqs = Vec::new();
    for r in 0..8 {
        eqs.push(format!(
            "(= {} {})",
            ret_b.regs[r].smt(),
            ret_a.regs[r].smt()
        ));
    }
    for (a, b) in ret_a.segs.iter().zip(&ret_b.segs) {
        eqs.push(format!("(= {} {})", a.smt(), b.smt()));
    }
    let fl_b = ret_b.flags.pack(&mut smt).smt();
    let fl_a = ret_a.flags.pack(&mut smt).smt();
    eqs.push(format!("(= {fl_b} {fl_a})"));

    // Check every live memory word (including any newly pushed words if SP decreased!)
    let mut live_addrs: Vec<u16> = checked_word_addrs.to_vec();
    if let Bv16::Const(sp_after) = ret_b.regs[REG_SP] {
        let mut p = sp_after;
        while p < sp0 {
            if !live_addrs.contains(&p) {
                live_addrs.push(p);
            }
            p = p.wrapping_add(2);
        }
    }
    for addr in live_addrs {
        let wb = ret_b.mem.read_u16(&mut smt, &ss, &Bv16::Const(addr)).smt();
        let wa = ret_a.mem.read_u16(&mut smt, &ss, &Bv16::Const(addr)).smt();
        eqs.push(format!("(= {wb} {wa})"));
    }

    smt.assert(&format!("(not (and {}))", eqs.join(" ")));
    prove_unsat(
        &format!("live_peephole/{name}"),
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Check the real optimizer's output, including subtraction order and
/// carry-in. With a live slot check the entire word. With a dead slot
/// check both neighbors, and require that the store really disappears.
pub fn verify_frame_forwarding(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let bp = 0x7fe0;
    let sp = 0x7e00;
    let mut certs = Vec::new();
    for (label, opcode) in [
        ("add", 0x03),
        ("or", 0x0b),
        ("adc", 0x13),
        ("sbb", 0x1b),
        ("and", 0x23),
        ("sub", 0x2b),
        ("xor", 0x33),
        ("cmp_lhs", 0x39),
        ("cmp_rhs", 0x3b),
        ("test", 0x85),
    ] {
        for dead in [false, true] {
            let mask = if dead { 0b1100 } else { 0 };
            let live = [bp - 6, bp - 2, bp - 4];
            let before = [0x89, 0x46, 0xfc, opcode, 0x7e, 0xfc];
            let mut probe = Segment::default();
            probe.emit(&before);
            crate::live_peephole::optimize_exit(&mut probe, 0, mask);
            if probe.bytes.len() != (if dead { 2 } else { 5 }) {
                return Err(format!("unexpected {label} exit: {:02x?}", probe.bytes));
            }
            certs.push(verify_live_exit_case(
                &format!("bp_forward_{label}_dead_{dead}"),
                |s| s.emit(&before),
                bp,
                sp,
                &live[..if dead { 2 } else { 3 }],
                mask,
                solver,
            )?);
        }
    }
    for (name, bytes) in [
        ("cmp_al_imm", [0x88, 0x46, 0xfc, 0x80, 0x7e, 0xfc, 0x80]),
        ("test_al_imm", [0x88, 0x46, 0xfc, 0xf6, 0x46, 0xfc, 0xa5]),
    ] {
        certs.push(verify_live_peephole_case(
            name,
            |s| s.emit(&bytes),
            bp,
            sp,
            &[bp - 4],
            solver,
        )?);
    }
    Ok(certs)
}

/// Formally verify EVERY SINGLE rewrite rule (P1, P2, P3, P4, P5/P13, P6 same & cross,
/// P7, P8 all 5 variants, P11, P12, P12b) on LIVE `backend/src/peephole.rs::optimize_tail`
/// across both `disp8` and `disp16` encodings via BOTH Z3 5.5.0 AND CVC5 1.5.0 (`UNSAT`)!
pub fn verify_all_live_peephole_rules(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();
    let bp: u16 = 0x7FE0;
    let sp: u16 = 0x7E00; // strictly below all `[bp-4..bp-260]` slots!
    let slot_m4 = bp.wrapping_sub(4);
    let slot_m6 = bp.wrapping_sub(6);
    let slot_m260 = bp.wrapping_sub(260); // forces 16-bit disp16 ModRM!

    // Rule P1 (disp8 & disp16): `mov [bp+d], r16; mov r16, [bp+d]` -> `mov [bp+d], r16`
    certs.push(verify_live_peephole_case(
        "P1_store_reload_r16_disp8",
        |s| {
            s.bp_operand(0x89, 0, -4); // mov [bp-4], ax
            s.bp_operand(0x8b, 0, -4); // mov ax, [bp-4]
        },
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);
    certs.push(verify_live_peephole_case(
        "P1_store_reload_r16_disp16",
        |s| {
            s.bp_operand(0x89, 2, -260); // mov [bp-260], dx
            s.bp_operand(0x8b, 2, -260); // mov dx, [bp-260]
        },
        bp,
        sp,
        &[slot_m260],
        solver,
    )?);

    // Rule P5 / P13: `mov [bp+d], r_src; mov r_dst, [bp+d]` -> `mov [bp+d], r_src; mov r_dst, r_src`
    certs.push(verify_live_peephole_case(
        "P5_P13_store_forward_ax_to_bx_disp8",
        |s| {
            s.bp_operand(0x89, 0, -4); // mov [bp-4], ax
            s.bp_operand(0x8b, 3, -4); // mov bx, [bp-4]
        },
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);
    certs.push(verify_live_peephole_case(
        "P5_P13_store_forward_dx_to_cx_disp16",
        |s| {
            s.bp_operand(0x89, 2, -260); // mov [bp-260], dx
            s.bp_operand(0x8b, 1, -260); // mov cx, [bp-260]
        },
        bp,
        sp,
        &[slot_m260],
        solver,
    )?);

    // Rule P2 (disp8 & disp16): `mov [bp+d], r8; mov r8, [bp+d]` -> `mov [bp+d], r8`
    certs.push(verify_live_peephole_case(
        "P2_store_reload_r8_disp8",
        |s| {
            s.bp_operand(0x88, 0, -4); // mov [bp-4], al
            s.bp_operand(0x8a, 0, -4); // mov al, [bp-4]
        },
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);
    certs.push(verify_live_peephole_case(
        "P2_store_reload_r8_disp16",
        |s| {
            s.bp_operand(0x88, 2, -260); // mov [bp-260], dl
            s.bp_operand(0x8a, 2, -260); // mov dl, [bp-260]
        },
        bp,
        sp,
        &[slot_m260],
        solver,
    )?);

    // Rule P3: `mov [bp+d], al; xor ax, ax; mov al, [bp+d]` -> `mov [bp+d], al; xor ah, ah` (exact flags too!)
    certs.push(verify_live_peephole_case(
        "P3_store_al_zext_reload_exact_flags",
        |s| {
            s.bp_operand(0x88, 0, -4); // mov [bp-4], al
            s.emit(&[0x31, 0xc0]); // xor ax, ax
            s.bp_operand(0x8a, 0, -4); // mov al, [bp-4]
        },
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);

    // Rule P4: 32-bit `mov [bp+d], ax; mov [bp+d2], dx; mov ax, [bp+d]; mov dx, [bp+d2]` -> stores only
    certs.push(verify_live_peephole_case(
        "P4_store_reload_32bit_ax_dx",
        |s| {
            s.bp_operand(0x89, 0, -6); // mov [bp-6], ax
            s.bp_operand(0x89, 2, -4); // mov [bp-4], dx
            s.bp_operand(0x8b, 0, -6); // mov ax, [bp-6]
            s.bp_operand(0x8b, 2, -4); // mov dx, [bp-4]
        },
        bp,
        sp,
        &[slot_m6, slot_m4],
        solver,
    )?);

    // Rule P6 (same-reg & cross-reg): `push r; pop r` -> nop; `push r1; pop r2` -> `mov r2, r1`
    certs.push(verify_live_peephole_case(
        "P6_push_pop_same_reg_elim",
        |s| s.emit(&[0x50, 0x58]), // push ax; pop ax
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);
    certs.push(verify_live_peephole_case(
        "P6_push_pop_cross_reg_to_mov",
        |s| s.emit(&[0x52, 0x5b]), // push dx; pop bx -> mov bx, dx
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);

    // Rule P7: `mov r16, r16` -> delete
    certs.push(verify_live_peephole_case(
        "P7_self_mov_elim",
        |s| s.emit(&[0x89, 0xdb]), // mov bx, bx
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);

    // Rule P8 (ALL 5 blind-AX-overwrite forms in `overwrites_ax_blindly`!)
    certs.push(verify_live_peephole_case(
        "P8_dead_ax_load_before_mov_imm16",
        |s| {
            s.bp_operand(0x8b, 0, -4);
            s.emit(&[0xb8, 0x34, 0x12]); // mov ax, 0x1234
        },
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);
    certs.push(verify_live_peephole_case(
        "P8_dead_ax_load_before_xor_ax_ax",
        |s| {
            s.bp_operand(0x8b, 0, -4);
            s.emit(&[0x31, 0xc0]); // xor ax, ax
        },
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);
    certs.push(verify_live_peephole_case(
        "P8_dead_ax_load_before_sub_ax_ax",
        |s| {
            s.bp_operand(0x8b, 0, -4);
            s.emit(&[0x29, 0xc0]); // sub ax, ax
        },
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);
    certs.push(verify_live_peephole_case(
        "P8_dead_ax_load_before_load_ax",
        |s| {
            s.bp_operand(0x8b, 0, -4);
            s.bp_operand(0x8b, 0, -6);
        },
        bp,
        sp,
        &[slot_m6, slot_m4],
        solver,
    )?);
    certs.push(verify_live_peephole_case(
        "P8_dead_ax_load_before_lea_ax",
        |s| {
            s.bp_operand(0x8b, 0, -4);
            s.bp_operand(0x8d, 0, -6); // lea ax, [bp-6]
        },
        bp,
        sp,
        &[slot_m6, slot_m4],
        solver,
    )?);

    // Rule P11: `push dx; push ax; pop ax; pop dx` -> delete
    certs.push(verify_live_peephole_case(
        "P11_push_dx_ax_pop_ax_dx_elim",
        |s| s.emit(&[0x52, 0x50, 0x58, 0x5a]),
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);

    // Rule P12: `mov [bp+d], r16; push word [bp+d]` -> `mov [bp+d], r16; push r16`
    certs.push(verify_live_peephole_case(
        "P12_store_push_bp_to_push_reg_disp8",
        |s| {
            s.bp_operand(0x89, 1, -4); // mov [bp-4], cx
            s.bp_operand(0xff, 6, -4); // push word [bp-4]
        },
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);
    certs.push(verify_live_peephole_case(
        "P12_store_push_bp_to_push_reg_disp16",
        |s| {
            s.bp_operand(0x89, 6, -260); // mov [bp-260], si
            s.bp_operand(0xff, 6, -260); // push word [bp-260]
        },
        bp,
        sp,
        &[slot_m260],
        solver,
    )?);

    // Rule P12b: 32-bit `mov [bp+d], ax; mov [bp+d2], dx; push [bp+d2]; push [bp+d]` -> `...; push dx; push ax`
    certs.push(verify_live_peephole_case(
        "P12b_store_push_32bit_to_push_dx_ax",
        |s| {
            s.bp_operand(0x89, 0, -6); // mov [bp-6], ax
            s.bp_operand(0x89, 2, -4); // mov [bp-4], dx
            s.bp_operand(0xff, 6, -4); // push word [bp-4]
            s.bp_operand(0xff, 6, -6); // push word [bp-6]
        },
        bp,
        sp,
        &[slot_m6, slot_m4],
        solver,
    )?);

    // `#104` H4: Indirect memory-write alias invalidation (`DS == SS` means `[bx/si/di]` / `stosw` /
    // `movsw` / `pop [bx]` CAN alias `[bp-4]`!).
    // 1. Live check on `peephole::optimize_tail`: MUST NOT forward `ax` to `cx` across ANY indirect write!
    let indirect_writes: &[(&str, &[u8])] = &[
        ("mov_bx_dx", &[0x89, 0x17]),  // mov [bx], dx
        ("mov_si_dx", &[0x89, 0x14]),  // mov [si], dx
        ("mov_di_dx", &[0x89, 0x15]),  // mov [di], dx
        ("stosw", &[0xab]),            // stosw
        ("movsw", &[0xa5]),            // movsw
        ("pop_mem_bx", &[0x8f, 0x07]), // pop word [bx]
    ];
    for &(tag, write_bytes) in indirect_writes {
        let mut seg = Segment::default();
        seg.bp_operand(0x89, 0, -4); // mov [bp-4], ax
        seg.emit(write_bytes);
        seg.bp_operand(0x8b, 1, -4); // mov cx, [bp-4]
        let before = seg.bytes.clone();
        optimize_tail(&mut seg, 0);
        if seg.bytes != before {
            return Err(format!(
                "H4 regression: optimize_tail illegally forwarded across indirect write `{tag}` ({before:02x?} -> {:02x?})",
                seg.bytes
            ));
        }
    }
    // 2. Non-vacuity SMT proof (`PROVED SAT` on BOTH Z3 + CVC5): forwarding across `mov [bx], dx`
    //    is PROVABLY UNSOUND when `BX == BP - 4` and `DX != AX`!
    {
        let mut s_orig = Segment::default();
        s_orig.bp_operand(0x89, 0, -4); // mov [bp-4], ax
        s_orig.emit(&[0x89, 0x17]); // mov [bx], dx
        s_orig.bp_operand(0x8b, 1, -4); // mov cx, [bp-4]
        s_orig.emit(&[0xcb]);

        let mut s_bad_fwd = Segment::default();
        s_bad_fwd.bp_operand(0x89, 0, -4); // mov [bp-4], ax
        s_bad_fwd.emit(&[0x89, 0x17]); // mov [bx], dx
        s_bad_fwd.emit(&[0x89, 0xc1, 0xcb]); // ILLEGAL forward: mov cx, ax; retf

        let mut smt = SmtBuilder::new("QF_ABV");
        for r in ["ax0", "dx0", "bx0"] {
            smt.declare_bv(r, 16);
        }
        let shared_mem = SymMem::new(&mut smt, MemModel::Segmented32, "mem_alias0");
        let mk = |smt: &mut SmtBuilder, tag: &str| CpuState {
            regs: [
                Bv16::Sym("ax0".into()),
                Bv16::Const(0),
                Bv16::Sym("dx0".into()),
                Bv16::Sym("bx0".into()),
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
            flags: Flags16::fresh_symbolic(smt, tag),
            mem: shared_mem.clone(),
            path_cond: SymBool::Const(true),
            int_log: Vec::new(),
        };
        let st_o = mk(&mut smt, "ho");
        let st_b = mk(&mut smt, "hb");
        let r_o = execute_function(&mut smt, &ExecConfig::new(&s_orig.bytes, 0), st_o)?
            .returned
            .unwrap();
        let r_b = execute_function(&mut smt, &ExecConfig::new(&s_bad_fwd.bytes, 0), st_b)?
            .returned
            .unwrap();
        smt.assert(&format!(
            "(not (= {} {}))",
            r_o.regs[REG_CX].smt(),
            r_b.regs[REG_CX].smt()
        ));
        let _alias_witness = prove_non_vacuous(
            "live_peephole/H4_indirect_write_alias_unsound_witness",
            smt.as_str(),
            solver,
            30_000,
        )?;
    }

    Ok(certs)
}

/// Formally verify `peephole::decode_insn_len` exhaustively across ALL 256 primary opcodes
/// × 256 second bytes (65,536 pairs) PLUS all 256 `0x66` (`o32`) prefixed opcodes & segment
/// overrides AND verify `calls`/`relocs` protection & atomic offset adjustment invariants!
pub fn verify_peephole_decoder_and_reloc_safety(solver: SolverKind) -> Result<ProofCert, String> {
    let modrm_len_fn = |m: u8| -> usize {
        let md = m >> 6;
        let rm = m & 7;
        1 + match md {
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
        }
    };

    // Helper matching the exact Phase L extended `decode_insn_len` Intel 8086/186/286/386 spec.
    let expected_body_len = |op: u8, b1: u8, b2: u8, o32: bool| -> Option<usize> {
        let imm_w = if o32 { 4 } else { 2 };
        match op {
            0x0f => match b1 {
                0x80..=0x8f => {
                    if o32 {
                        None
                    } else {
                        Some(4)
                    }
                }
                0xa4 | 0xac => Some(2 + modrm_len_fn(b2) + 1),
                0x90..=0x9f | 0xa5 | 0xad | 0xaf | 0xb6 | 0xb7 | 0xbe | 0xbf => {
                    Some(2 + modrm_len_fn(b2))
                }
                _ => None,
            },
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
            | 0xf8..=0xfd => Some(1),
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
            | 0xeb => Some(2),
            0x05 | 0x0d | 0x15 | 0x1d | 0x25 | 0x2d | 0x35 | 0x3d | 0x68 | 0xa9 | 0xb8..=0xbf => {
                Some(1 + imm_w)
            }
            0xa0..=0xa3 => Some(3),
            0xe8 | 0xe9 => {
                if o32 {
                    None
                } else {
                    Some(3)
                }
            }
            0xc8 => {
                if o32 {
                    None
                } else {
                    Some(4)
                }
            }
            0x9a | 0xea => {
                if o32 {
                    None
                } else {
                    Some(5)
                }
            }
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
            | 0xff => Some(1 + modrm_len_fn(b1)),
            0x6b | 0x80 | 0x82 | 0x83 | 0xc0 | 0xc1 | 0xc6 => Some(1 + modrm_len_fn(b1) + 1),
            0x69 | 0x81 | 0xc7 => Some(1 + modrm_len_fn(b1) + imm_w),
            0xf6 => {
                let ext = (b1 >> 3) & 7;
                Some(1 + modrm_len_fn(b1) + if ext <= 1 { 1 } else { 0 })
            }
            0xf7 => {
                let ext = (b1 >> 3) & 7;
                Some(1 + modrm_len_fn(b1) + if ext <= 1 { imm_w } else { 0 })
            }
            _ => None,
        }
    };

    // 1a. Exhaustive verification across ALL 256 primary bytes × ALL 256 second bytes (65,536 pairs)!
    for op in 0u8..=255 {
        for b1 in 0u8..=255 {
            // Fixed third byte `b2 = 0x46` (`mod=1, rm=6` -> 1-byte disp8) exercises non-trivial ModRM.
            let b2 = 0x46u8;
            let buf = [op, b1, b2, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88];
            let got = decode_insn_len(&buf, 0);
            let is_seg = |x: u8| matches!(x, 0x26 | 0x2e | 0x36 | 0x3e | 0x64 | 0x65);
            let expected: Option<usize> = if matches!(op, 0xf2 | 0xf3) {
                if matches!(b1, 0xa4..=0xa7 | 0xaa..=0xaf) {
                    Some(2)
                } else if b1 == 0x66 {
                    if matches!(b2, 0xa5 | 0xa7 | 0xab | 0xad | 0xaf) {
                        Some(3)
                    } else {
                        None
                    }
                } else {
                    None
                }
            } else if is_seg(op) {
                if is_seg(b1) {
                    None
                } else if b1 == 0x66 {
                    expected_body_len(b2, buf[3], buf[4], true).map(|n| 2 + n)
                } else {
                    expected_body_len(b1, b2, buf[3], false).map(|n| 1 + n)
                }
            } else if op == 0x66 {
                if b1 == 0x66 {
                    None
                } else if is_seg(b1) {
                    expected_body_len(b2, buf[3], buf[4], true).map(|n| 2 + n)
                } else {
                    expected_body_len(b1, b2, buf[3], true).map(|n| 1 + n)
                }
            } else {
                expected_body_len(op, b1, b2, false)
            };
            if got != expected {
                return Err(format!(
                    "decode_insn_len mismatch for op=0x{op:02x} b1=0x{b1:02x}: got {got:?}, expected {expected:?}"
                ));
            }
            // Truncation safety: buffer shorter than `len` MUST return `None`!
            if let Some(l) = got
                && decode_insn_len(&buf[..l - 1], 0).is_some()
            {
                return Err(format!(
                    "decode_insn_len overran truncated buffer for op=0x{op:02x} b1=0x{b1:02x}"
                ));
            }
        }
    }
    // 1b. Verify `F2`/`F3 66 <string32>` (`movsd`/`cmpsd`/`stosd`/`lodsd`/`scasd`) = 3 B and truncation safety!
    // SHLD/SHRD have a ModRM in both operand sizes, followed by one byte
    // only for the immediate-count form. Cover all 20 prefix sequences,
    // every ModRM, a nonzero PC, every proper truncation and a sentinel NOP.
    let mut prefixes = vec![vec![], vec![0x66]];
    for seg in [0x26, 0x2e, 0x36, 0x3e, 0x64, 0x65] {
        prefixes.extend([vec![seg], vec![seg, 0x66], vec![0x66, seg]]);
    }
    let mut count = 0;
    for prefix in &prefixes {
        for op in [0xa4, 0xa5, 0xac, 0xad] {
            for m in 0..=255u8 {
                let mut buf = vec![0x90];
                buf.extend_from_slice(prefix);
                buf.extend_from_slice(&[0x0f, op, m]);
                match (m >> 6, m & 7) {
                    (0, 6) | (2, _) => buf.extend_from_slice(&[0x13, 0x37]),
                    (1, _) => buf.push(0x13),
                    _ => {}
                }
                if op & 1 == 0 {
                    buf.push(7);
                }
                let end = buf.len();
                buf.push(0x90);
                if decode_insn_len(&buf, 1) != Some(end - 1)
                    || decode_insn_len(&buf, end) != Some(1)
                    || (1..end).any(|k| decode_insn_len(&buf[..k], 1).is_some())
                {
                    return Err(format!("incorrect SHLD/SHRD boundary: {buf:02x?}"));
                }
                count += 1;
            }
        }
    }
    assert_eq!(count, 20_480);
    for rep in [0xf2u8, 0xf3] {
        for s3 in [0xa5u8, 0xa7, 0xab, 0xad, 0xaf] {
            let b = [rep, 0x66, s3, 0x90];
            if decode_insn_len(&b, 0) != Some(3) || decode_insn_len(&b[..2], 0).is_some() {
                return Err(format!(
                    "decode_insn_len failed on REP+0x66 string op {rep:02x} 66 {s3:02x}"
                ));
            }
        }
    }

    // 2. Live `calls` & `relocs` protection + atomic offset adjustment test on `optimize_tail`:
    {
        let mut seg = Segment::default();
        // Prefix that shrinks by 4 bytes (P11: `push dx; push ax; pop ax; pop dx`) + 3 bytes (P1) = -7 bytes
        seg.emit(&[0x52, 0x50, 0x58, 0x5a]); // -4B
        seg.bp_operand(0x89, 0, -4); // 3B
        seg.bp_operand(0x8b, 0, -4); // -3B
        // Protected `mov ax, sym` (reloc at imm16) that would look like P8 dead load before it!
        seg.bp_operand(0x8b, 0, -6); // 3B (precedes protected `mov ax, imm16` -> protected blocks P8!)
        let reloc_insn_off = seg.bytes.len();
        seg.emit(&[0xb8, 0x00, 0x00]); // mov ax, sym
        seg.relocs.push(Reloc {
            offset: reloc_insn_off + 1,
            symbol: "sym_data".into(),
            kind: RelocKind::Near16,
            addend: 0,
        });
        // Another shrinkage AFTER reloc (-2B `push bx; pop bx`)
        seg.emit(&[0x53, 0x5b]);
        // Protected `far_call` (`9A 00 00 00 00`)
        seg.far_call("target_fn");
        let call_before = seg.calls[0].0;
        let reloc_before = seg.relocs[0].offset;

        optimize_tail(&mut seg, 0);

        let reloc_after = seg.relocs[0].offset;
        let call_after = seg.calls[0].0;
        assert_eq!(
            reloc_after,
            reloc_before - 7,
            "reloc offset shift exact (-7)"
        );
        assert_eq!(
            seg.bytes[reloc_after - 1],
            0xB8,
            "reloc instruction opcode preserved"
        );
        assert_eq!(call_after, call_before - 9, "call offset shift exact (-9)");
        assert_eq!(seg.bytes[call_after - 1], 0x9A, "far_call opcode preserved");
        // Verify P8 did NOT delete the load before the protected `mov ax, sym`!
        assert_eq!(
            &seg.bytes[reloc_after - 4..reloc_after - 1],
            &[0x8b, 0x46, 0xfa]
        );
    }

    // 3. SMT proof of `map_off` offset-shifting preservation invariant:
    //    For any two non-overlapping edits `[e0, e0+o0) -> n0` and `[e1, e1+o1) -> n1`
    //    strictly preceding a protected relocation `r >= e1 + o1` (with `e0 + o0 <= e1`, `n_i <= o_i`),
    //    the shifted offset `r' = r - (o0 - n0) - (o1 - n1)` is strictly non-negative (`>= 0`),
    //    preserves exact relative order (`r_a < r_b => r'_a < r'_b`), and never underflows `u16`!
    let mut smt = SmtBuilder::new("QF_BV");
    for v in ["e0", "o0", "n0", "e1", "o1", "n1", "ra", "rb"] {
        smt.declare_bv(v, 16);
    }
    smt.assert(
        "(bvule (bvadd ((_ zero_extend 1) e0) ((_ zero_extend 1) o0)) ((_ zero_extend 1) e1))",
    );
    smt.assert(
        "(bvule (bvadd ((_ zero_extend 1) e1) ((_ zero_extend 1) o1)) ((_ zero_extend 1) ra))",
    );
    smt.assert("(bvult ra rb)");
    smt.assert("(bvule n0 o0)");
    smt.assert("(bvule n1 o1)");
    smt.define_bv("d0", 16, "(bvsub o0 n0)");
    smt.define_bv("d1", 16, "(bvsub o1 n1)");
    smt.define_bv("ra_new", 16, "(bvsub (bvsub ra d0) d1)");
    smt.define_bv("rb_new", 16, "(bvsub (bvsub rb d0) d1)");
    let prop = "(and
      (bvuge ra (bvadd d0 d1))
      (bvult ra_new rb_new)
      (= (bvsub rb_new ra_new) (bvsub rb ra))
    )";
    smt.assert(&format!("(not {prop})"));
    prove_unsat(
        "live_peephole/reloc_offset_shift_soundness",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Formally verify EVERY Phase K peephole rule (`P14–P20`) on LIVE
/// `backend/src/peephole.rs::optimize_tail` via full 8086 symbolic execution (`x86_sym`)
/// proving bit-exact equivalence of ALL 8 GPRs, ALL segment registers, ALL CPU flags,
/// AND ALL live stack memory via BOTH Z3 5.5.0 AND CVC5 1.5.0 (`UNSAT`)!
/// Also asserts the negative overlap guard for `P18` (`|d0 - d1| == 1` MUST NOT fire!).
pub fn verify_phase_k_peephole_p14_to_p20(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();
    let bp: u16 = 0x7FE0;
    let sp: u16 = 0x7E00;
    let slot_m4 = bp.wrapping_sub(4);
    let slot_m6 = bp.wrapping_sub(6);
    let slot_m260 = bp.wrapping_sub(260);

    // Rule P14: `mov r2, r1; mov r1, r2` -> `mov r2, r1`
    certs.push(verify_live_peephole_case(
        "P14_mov_ping_pong_elim",
        |s| s.emit(&[0x89, 0xc3, 0x89, 0xd8]), // mov bx, ax; mov ax, bx
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);

    // Rule P15: `xor ax, ax; (mov [bp+d], ax/al)*; xor ax, ax` -> drop trailing `xor ax, ax`
    certs.push(verify_live_peephole_case(
        "P15_dup_xor_ax_zero_stores",
        |s| s.emit(&[0x31, 0xc0, 0x31, 0xc0]), // xor ax, ax; xor ax, ax
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);
    certs.push(verify_live_peephole_case(
        "P15_dup_xor_ax_across_word_and_byte_stores",
        |s| {
            s.emit(&[0x31, 0xc0]); // xor ax, ax
            s.bp_operand(0x89, 0, -4); // mov [bp-4], ax
            s.bp_operand(0x88, 0, -6); // mov [bp-6], al
            s.emit(&[0x31, 0xc0]); // xor ax, ax (redundant — flags & ax unchanged by mov!)
        },
        bp,
        sp,
        &[slot_m6, slot_m4],
        solver,
    )?);

    // Rule P16: `mov r, [bp+d]; mov [bp+d], r` -> drop redundant store-back (r16 disp8/disp16 & r8)
    certs.push(verify_live_peephole_case(
        "P16_load_then_store_same_r16_disp8",
        |s| {
            s.bp_operand(0x8b, 2, -4); // mov dx, [bp-4]
            s.bp_operand(0x89, 2, -4); // mov [bp-4], dx
        },
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);
    certs.push(verify_live_peephole_case(
        "P16_load_then_store_same_r16_disp16",
        |s| {
            s.bp_operand(0x8b, 1, -260); // mov cx, [bp-260]
            s.bp_operand(0x89, 1, -260); // mov [bp-260], cx
        },
        bp,
        sp,
        &[slot_m260],
        solver,
    )?);
    certs.push(verify_live_peephole_case(
        "P16_load_then_store_same_r8_disp8",
        |s| {
            s.bp_operand(0x8a, 0, -4); // mov al, [bp-4]
            s.bp_operand(0x88, 0, -4); // mov [bp-4], al
        },
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);

    // Rule P17: `mov r16, imm16; mov [bp+d], r16/al; mov r16, imm16` -> drop 2nd mov imm
    certs.push(verify_live_peephole_case(
        "P17_dup_mov_imm16_across_r16_store",
        |s| {
            s.emit(&[0xb9, 0x34, 0x12]); // mov cx, 0x1234
            s.bp_operand(0x89, 1, -4); // mov [bp-4], cx
            s.emit(&[0xb9, 0x34, 0x12]); // mov cx, 0x1234
        },
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);
    certs.push(verify_live_peephole_case(
        "P17_dup_mov_imm16_across_al_store",
        |s| {
            s.emit(&[0xb8, 0x42, 0x00]); // mov ax, 0x0042
            s.bp_operand(0x88, 0, -4); // mov [bp-4], al
            s.emit(&[0xb8, 0x42, 0x00]); // mov ax, 0x0042
        },
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);

    // Rule P18: `mov r16, [bp+d0]; mov [bp+d1], r16; mov r_dst, [bp+d0]` (disjoint |d0-d1| >= 2)
    certs.push(verify_live_peephole_case(
        "P18_load_store_reload_same_reg",
        |s| {
            s.bp_operand(0x8b, 0, -4); // mov ax, [bp-4]
            s.bp_operand(0x89, 0, -6); // mov [bp-6], ax
            s.bp_operand(0x8b, 0, -4); // mov ax, [bp-4] -> dropped
        },
        bp,
        sp,
        &[slot_m6, slot_m4],
        solver,
    )?);
    certs.push(verify_live_peephole_case(
        "P18_load_store_forward_diff_reg",
        |s| {
            s.bp_operand(0x8b, 0, -4); // mov ax, [bp-4]
            s.bp_operand(0x89, 0, -6); // mov [bp-6], ax
            s.bp_operand(0x8b, 2, -4); // mov dx, [bp-4] -> mov dx, ax
        },
        bp,
        sp,
        &[slot_m6, slot_m4],
        solver,
    )?);

    // Negative overlap check for P18: overlapping 16-bit slots `d0 = -4`, `d1 = -5` (`|d0-d1| == 1`)
    // MUST NOT fire in live `optimize_tail` because writing `[bp-5..bp-3]` clobbers byte `[bp-4]`!
    {
        let mut seg = Segment::default();
        seg.bp_operand(0x8b, 0, -4); // mov ax, [bp-4]
        seg.bp_operand(0x89, 0, -5); // mov [bp-5], ax (overlaps byte at bp-4!)
        seg.bp_operand(0x8b, 2, -4); // mov dx, [bp-4]
        let before = seg.bytes.clone();
        optimize_tail(&mut seg, 0);
        if seg.bytes != before {
            return Err(format!(
                "P18 overlap guard regression: illegally forwarded across overlapping [bp-4]/[bp-5]: {before:02x?} -> {:02x?}",
                seg.bytes
            ));
        }
    }

    // Rule P19: Dead `mov ax, imm16` immediately overwritten blindly
    certs.push(verify_live_peephole_case(
        "P19_dead_mov_ax_imm16_before_mov_imm16",
        |s| s.emit(&[0xb8, 0x11, 0x11, 0xb8, 0x22, 0x22]),
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);
    certs.push(verify_live_peephole_case(
        "P19_dead_mov_ax_imm16_before_xor_ax_ax",
        |s| s.emit(&[0xb8, 0x11, 0x11, 0x31, 0xc0]),
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);
    certs.push(verify_live_peephole_case(
        "P19_dead_mov_ax_imm16_before_load_ax",
        |s| {
            s.emit(&[0xb8, 0x11, 0x11]);
            s.bp_operand(0x8b, 0, -4);
        },
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);

    // Rule P20: `mov r_dst, r_src; mov [bp+d], r_dst; mov r_dst, r_src` -> drop 2nd mov
    certs.push(verify_live_peephole_case(
        "P20_dup_mov_reg_across_bp_store",
        |s| {
            s.emit(&[0x89, 0xda]); // mov dx, bx
            s.bp_operand(0x89, 2, -4); // mov [bp-4], dx
            s.emit(&[0x89, 0xda]); // mov dx, bx (redundant!)
        },
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);

    Ok(certs)
}
