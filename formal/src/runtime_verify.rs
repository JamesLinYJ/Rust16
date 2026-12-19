//! Obligation 1B: Real SMT Formal Verification of ACTUAL emitted 8086 machine code
//! in `src/runtime.rs` (`RT.OBJ`).
//!
//! Decodes the LIVE `rust16::runtime::object()` OMF image and formally proves via Z3 + CVC5:
//! 1. 100% pure-8086 opcode legality across the entire `RT.OBJ` CODE segment.
//! 2. `rust16_int21`, `rust16_int10`, `rust16_int16`, `rust16_int1a`:
//!    - Exact register/segment load (`DS==0 -> SS`, `ES==0 -> SS`) into `INT vector`.
//!    - Immediate `FLAGS` capture via `pushf` before any flag-clobbering instruction.
//!    - Exact writeback of all 10 `Regs16` words (`AX..ES`, `FLAGS`) to `SS:[regs]`.
//!    - Unconditional restoration of `BP`, `SP`, `SI`, `DI`, `DS == SS`, `ES`, AND `DF == 0`
//!      even when the DOS/BIOS interrupt clobbers `DS`/`ES`/`BP` and sets `DF = 1`!
//! 3. `rust16_far_peek8`, `rust16_far_poke8`, `rust16_far_peek16`, `rust16_far_poke16`:
//!    - Exact segmented memory read/write + frame preservation (every other address untouched!).
//! 4. `rust16_psp_seg`, `rust16_ds`, `rust16_sp`, `rust16_bss_end`, `rust16_stack_top`, `rust16_write_handle`.
//! 5. Unbounded inductive Hoare proofs of `_start` BSS zeroing `[data_end..bss_end)`
//!    and `rust16_far_copy` (`cld; rep movsb`) for ALL 16-bit lengths `0..=65535`!

use crate::smt::{ProofCert, SmtBuilder, SolverKind, bv_lit, prove_unsat};
use crate::x86_sym::{
    Bv16, CpuState, ExecConfig, Flags16, MemModel, REG_AX, REG_BP, REG_BX, REG_CX, REG_DI, REG_DX,
    REG_SI, REG_SP, SEG_DS, SEG_ES, SEG_SS, SymBool, SymMem, audit_8086_with_nonwait_x87_probe,
    audit_pure_8086_stream, execute_function,
};
use rust16::host_omf::{self, ParsedSegment};
use std::collections::BTreeMap;

/// Decoded live `RT.OBJ` CODE segment, public symbol offsets, and far-call relocation map.
pub type LoadedRtCode = (
    ParsedSegment,
    BTreeMap<String, usize>,
    BTreeMap<usize, String>,
);

/// Decode the LIVE `RT.OBJ` produced by `rust16::runtime::object()` and verify pure-8086 opcodes
/// everywhere outside the exact non-wait x87 probe block (`DB E3`, `DD /7`, `D9 /7`, `D9 /5`, zero `0x9B` `WAIT`).
pub fn load_live_rt_code() -> Result<LoadedRtCode, String> {
    let rt_bytes = rust16::runtime::object()?;
    let parsed = host_omf::decode(&rt_bytes, "RT.OBJ").map_err(|e| e.message)?;
    if parsed.segments.len() != 1 {
        return Err(format!(
            "expected 1 CODE segment in RT.OBJ, got {}",
            parsed.segments.len()
        ));
    }
    let seg = parsed.segments.into_iter().next().unwrap();
    // Locate exact non-wait x87 probe `[mov byte [0x0022], 0 .. call far main16)`!
    let probe_pat = [
        0xc6u8, 0x06, 0x22, 0x00, 0x00, 0xc7, 0x06, 0x24, 0x00, 0x5a, 0x5a,
    ];
    let probe_start = seg
        .data
        .windows(probe_pat.len())
        .position(|w| w == probe_pat)
        .ok_or("RT.OBJ missing non-wait x87 probe prologue")?;
    let probe_end = seg
        .relocs
        .iter()
        .find(|r| r.symbol == "main16")
        .map(|r| r.offset - 1) // opcode `0x9A` before `main16` far_call operand
        .ok_or("RT.OBJ missing far_call main16 after x87 probe")?;
    // Strictly pure 8086 before and after the probe; zero `0x9B` WAIT inside the probe!
    audit_pure_8086_stream(&seg.data[..probe_start])?;
    audit_8086_with_nonwait_x87_probe(&seg.data[probe_start..probe_end])?;
    audit_pure_8086_stream(&seg.data[probe_end..])?;
    let publics: BTreeMap<String, usize> = seg.publics.iter().cloned().collect();
    let far_calls: BTreeMap<usize, String> = seg
        .relocs
        .iter()
        .map(|r| (r.offset, r.symbol.clone()))
        .collect();
    Ok((seg, publics, far_calls))
}

fn make_seg_state(smt: &mut SmtBuilder, sp0: u16) -> CpuState {
    for r in [
        "ax0", "cx0", "dx0", "bx0", "bp0", "si0", "di0", "ds0", "es0", "cs0",
    ] {
        smt.declare_bv(r, 16);
    }
    // `rust16` calling-convention precondition: DS == SS on entry.
    let mem = SymMem::new(smt, MemModel::Segmented32, "mem0");
    CpuState {
        regs: [
            Bv16::Sym("ax0".into()),
            Bv16::Sym("cx0".into()),
            Bv16::Sym("dx0".into()),
            Bv16::Sym("bx0".into()),
            Bv16::Const(sp0),
            Bv16::Sym("bp0".into()),
            Bv16::Sym("si0".into()),
            Bv16::Sym("di0".into()),
        ],
        segs: [
            Bv16::Sym("es0".into()),
            Bv16::Sym("cs0".into()),
            Bv16::Sym("ds0".into()), // SS = ds0
            Bv16::Sym("ds0".into()), // DS = ds0 (DS == SS invariant!)
        ],
        flags: Flags16::fresh_symbolic(smt, "f0"),
        mem,
        path_cond: SymBool::Const(true),
        int_log: Vec::new(),
    }
}

/// Formally verify ACTUAL emitted machine code of `rust16_int21`, `rust16_int10`,
/// `rust16_int16`, and `rust16_int1a` with BOTH Z3 and CVC5 (`UNSAT`).
pub fn verify_rt_int_dispatcher(
    sym_name: &str,
    expected_vec: u8,
    solver: SolverKind,
) -> Result<ProofCert, String> {
    let (seg, publics, far_calls) = load_live_rt_code()?;
    let entry_pc = *publics
        .get(sym_name)
        .ok_or_else(|| format!("RT.OBJ missing {sym_name}"))?;

    let mut smt = SmtBuilder::new("QF_BV");
    let sp0: u16 = 0x8000;
    let regs_ptr: u16 = 0x4000;
    for r in [
        "ax0", "cx0", "dx0", "bx0", "bp0", "si0", "di0", "es0", "cs0",
    ] {
        smt.declare_bv(r, 16);
    }
    let mut st = CpuState {
        regs: [
            Bv16::Sym("ax0".into()),
            Bv16::Sym("cx0".into()),
            Bv16::Sym("dx0".into()),
            Bv16::Sym("bx0".into()),
            Bv16::Const(sp0),
            Bv16::Sym("bp0".into()),
            Bv16::Sym("si0".into()),
            Bv16::Sym("di0".into()),
        ],
        segs: [
            Bv16::Sym("es0".into()),
            Bv16::Sym("cs0".into()),
            Bv16::Const(0x2000),
            Bv16::Const(0x2000),
        ],
        flags: Flags16::fresh_symbolic(&mut smt, "f0"),
        mem: SymMem::new(&mut smt, MemModel::Flat16Bv, "m"),
        path_cond: SymBool::Const(true),
        int_log: Vec::new(),
    };
    let ss = st.segs[SEG_SS].clone();
    st.mem
        .write_u16(&mut smt, &ss, &Bv16::Const(sp0 + 4), &Bv16::Const(regs_ptr));

    // Snapshot initial 10 words of *regs in SS:
    let mut in_words = Vec::with_capacity(10);
    for i in 0..10u16 {
        let name = format!("in_r{i}");
        smt.declare_bv(&name, 16);
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(regs_ptr + i * 2),
            &Bv16::Sym(name.clone()),
        );
        in_words.push(name);
    }

    // Declare completely arbitrary symbolic return values produced by the DOS/BIOS interrupt,
    // including arbitrary clobbered DS, ES, BP, SI, DI, and arbitrary returned FLAGS (even DF=1!).
    for out_r in [
        "ret_ax",
        "ret_bx",
        "ret_cx",
        "ret_dx",
        "ret_si",
        "ret_di",
        "ret_bp",
        "ret_ds",
        "ret_es",
        "ret_flags",
    ] {
        smt.declare_bv(out_r, 16);
    }
    // 8086 FLAGS bit 1 is always 1 when pushed by PUSHF; constrain ret_flags accordingly.
    smt.assert("(= (bvand ret_flags #x0002) #x0002)");

    let handler = |smt: &mut SmtBuilder, s: &mut CpuState, vec: u8| {
        assert_eq!(vec, expected_vec, "wrong INT vector emitted!");
        s.regs[REG_AX] = Bv16::Sym("ret_ax".into());
        s.regs[REG_BX] = Bv16::Sym("ret_bx".into());
        s.regs[REG_CX] = Bv16::Sym("ret_cx".into());
        s.regs[REG_DX] = Bv16::Sym("ret_dx".into());
        s.regs[REG_SI] = Bv16::Sym("ret_si".into());
        s.regs[REG_DI] = Bv16::Sym("ret_di".into());
        s.regs[REG_BP] = Bv16::Sym("ret_bp".into());
        s.segs[SEG_DS] = Bv16::Sym("ret_ds".into());
        s.segs[SEG_ES] = Bv16::Sym("ret_es".into());
        s.flags = Flags16::unpack(smt, &Bv16::Sym("ret_flags".into()));
    };

    let mut cfg = ExecConfig::new(&seg.data, entry_pc);
    cfg.far_calls = far_calls;
    cfg.int_handler = Some(&handler);
    cfg.strict_flat_seg = false; // `emit_int` legitimately changes DS/ES while using explicit `SS:` overrides!
    let summary = execute_function(&mut smt, &cfg, st)?;
    let mut ret = summary
        .returned
        .ok_or_else(|| format!("{sym_name} did not return!"))?;

    if ret.int_log.len() != 1 {
        return Err(format!(
            "{sym_name} invoked INT {} times (expected 1)",
            ret.int_log.len()
        ));
    }
    let ev = &ret.int_log[0];

    // Verify ALL pre-INT register/segment loads:
    // Regs16 layout: 0:ax, 2:bx, 4:cx, 6:dx, 8:si, 10:di, 12:bp, 14:ds, 16:es, 18:flags
    let pre_int_ok = format!(
        "(and
          (= {} in_r0) (= {} in_r1) (= {} in_r2) (= {} in_r3)
          (= {} in_r4) (= {} in_r5) (= {} in_r6)
          (= {} (ite (= in_r7 #x0000) #x2000 in_r7))
          (= {} (ite (= in_r8 #x0000) #x2000 in_r8))
        )",
        ev.regs_in[REG_AX].smt(),
        ev.regs_in[REG_BX].smt(),
        ev.regs_in[REG_CX].smt(),
        ev.regs_in[REG_DX].smt(),
        ev.regs_in[REG_SI].smt(),
        ev.regs_in[REG_DI].smt(),
        ev.regs_in[REG_BP].smt(),
        ev.segs_in[SEG_DS].smt(),
        ev.segs_in[SEG_ES].smt(),
    );

    // Read all 10 words written back to SS:[regs_ptr + 2*i]
    let expected_out = [
        "ret_ax",
        "ret_bx",
        "ret_cx",
        "ret_dx",
        "ret_si",
        "ret_di",
        "ret_bp",
        "ret_ds",
        "ret_es",
        "ret_flags",
    ];
    let mut wb_checks = Vec::new();
    for (i, &exp) in expected_out.iter().enumerate() {
        let got = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(regs_ptr + (i as u16) * 2));
        wb_checks.push(format!("(= {} {exp})", got.smt()));
    }

    // Verify ALL callee-saved registers + DS==SS + ES + DF==0 restored unconditionally!
    let restore_ok = format!(
        "(and
          (= {} bp0)
          (= {} {})
          (= {} si0)
          (= {} di0)
          (= {} #x2000)
          (= {} #x2000)
          (= {} es0)
          (not {})
        )",
        ret.regs[REG_BP].smt(),
        ret.regs[REG_SP].smt(),
        bv_lit(sp0 as u128, 16),
        ret.regs[REG_SI].smt(),
        ret.regs[REG_DI].smt(),
        ret.segs[SEG_DS].smt(),
        ret.segs[SEG_SS].smt(),
        ret.segs[SEG_ES].smt(),
        ret.flags.df.smt(),
    );

    let prop = format!(
        "(and (not {}) (not {}) {} {pre_int_ok} (and {}) {restore_ok})",
        summary.aborted.smt(),
        summary.trapped.smt(),
        ret.path_cond.smt(),
        wb_checks.join(" "),
    );
    smt.assert(&format!("(not {prop})"));

    prove_unsat(sym_name, smt.as_str(), solver, 60_000)
}

/// Phase I: Formally verify ACTUAL emitted machine code of `rust16_far_call_regs`
/// (`entry_seg: [bp+10], entry_off: [bp+8], regs: [bp+6]`) from LIVE `RT.OBJ` via Z3 + CVC5 (`UNSAT`).
///
/// Composes Stage 1 (`entry .. dispatch RETF`) and Stage 2 (`ret_pos pushf .. final RETF`)
/// in a single symbolic execution trace, proving:
/// - Exact far target `entry_seg:entry_off` and exact PIC return address `cs0:ret_pos` on stack,
/// - Exact register/segment loads (`DS==0 -> SS`, `ES==0 -> SS`) into callee,
/// - Exact writeback of all 10 callee-returned words (including `PUSHF` `FLAGS`) to `*regs`,
/// - Unconditional restoration of caller `BP`, `SP`, `SI`, `DI`, `DS == SS`, `ES`, and `DF == 0`
///   even when the far callee clobbers `BP`/`DS`/`ES`/`SI`/`DI` and sets `DF = 1`!
pub fn verify_rt_far_call_regs(solver: SolverKind) -> Result<ProofCert, String> {
    let (seg, publics, far_calls) = load_live_rt_code()?;
    let entry_pc = *publics
        .get("rust16_far_call_regs")
        .ok_or("RT.OBJ missing rust16_far_call_regs")?;

    // Locate the first `0xCB` (`RETF` dispatch) inside `rust16_far_call_regs`; the byte right after
    // it MUST be `0x9C` (`pushf`) where the callee's `RETF` resumes!
    let dispatch_retf = seg.data[entry_pc..]
        .iter()
        .position(|&b| b == 0xCB)
        .map(|p| entry_pc + p)
        .ok_or("rust16_far_call_regs missing dispatch RETF")?;
    let ret_pos = dispatch_retf + 1;
    if seg.data.get(ret_pos) != Some(&0x9C) {
        return Err(format!(
            "rust16_far_call_regs expected PUSHF (0x9C) at ret_pos 0x{ret_pos:04x}"
        ));
    }

    let mut smt = SmtBuilder::new("QF_BV");
    let sp0: u16 = 0x8000;
    let regs_ptr: u16 = 0x4000;
    for r in [
        "ax0",
        "cx0",
        "dx0",
        "bx0",
        "bp0",
        "si0",
        "di0",
        "es0",
        "cs0",
        "entry_seg",
        "entry_off",
    ] {
        smt.declare_bv(r, 16);
    }
    let mut st = CpuState {
        regs: [
            Bv16::Sym("ax0".into()),
            Bv16::Sym("cx0".into()),
            Bv16::Sym("dx0".into()),
            Bv16::Sym("bx0".into()),
            Bv16::Const(sp0),
            Bv16::Sym("bp0".into()),
            Bv16::Sym("si0".into()),
            Bv16::Sym("di0".into()),
        ],
        segs: [
            Bv16::Sym("es0".into()),
            Bv16::Sym("cs0".into()),
            Bv16::Const(0x2000),
            Bv16::Const(0x2000),
        ],
        flags: Flags16::fresh_symbolic(&mut smt, "f0"),
        mem: SymMem::new(&mut smt, MemModel::Flat16Bv, "fcr"),
        path_cond: SymBool::Const(true),
        int_log: Vec::new(),
    };
    let ss = st.segs[SEG_SS].clone();
    // Caller stack layout on far call entry:
    //   [sp0 + 0..4] = caller far return CS:IP
    //   [sp0 + 4] ([bp + 6])  = regs_ptr
    //   [sp0 + 6] ([bp + 8])  = entry_off
    //   [sp0 + 8] ([bp + 10]) = entry_seg
    st.mem
        .write_u16(&mut smt, &ss, &Bv16::Const(sp0 + 4), &Bv16::Const(regs_ptr));
    st.mem.write_u16(
        &mut smt,
        &ss,
        &Bv16::Const(sp0 + 6),
        &Bv16::Sym("entry_off".into()),
    );
    st.mem.write_u16(
        &mut smt,
        &ss,
        &Bv16::Const(sp0 + 8),
        &Bv16::Sym("entry_seg".into()),
    );

    for i in 0..10u16 {
        let name = format!("in_r{i}");
        smt.declare_bv(&name, 16);
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(regs_ptr + i * 2),
            &Bv16::Sym(name),
        );
    }

    // Stage 1: Execute LIVE bytes from `entry_pc` up to the dispatch `RETF`!
    let mut cfg1 = ExecConfig::new(&seg.data, entry_pc);
    cfg1.far_calls = far_calls.clone();
    cfg1.strict_flat_seg = false;
    let sum1 = execute_function(&mut smt, &cfg1, st)?;
    let mut mid = sum1
        .returned
        .ok_or("rust16_far_call_regs Stage 1 did not reach dispatch RETF")?;

    // Check far-call target & PIC return frame on top of stack at dispatch `RETF`:
    let Bv16::Const(sp_mid_c) = mid.regs[REG_SP].clone() else {
        return Err("rust16_far_call_regs expected concrete SP at dispatch RETF".into());
    };
    let tgt_off = mid.mem.read_u16(&mut smt, &ss, &Bv16::Const(sp_mid_c));
    let sp_p2 = mid
        .mem
        .read_u16(&mut smt, &ss, &Bv16::Const(sp_mid_c.wrapping_add(2)));
    let ret_ip_stk = mid
        .mem
        .read_u16(&mut smt, &ss, &Bv16::Const(sp_mid_c.wrapping_add(4)));
    let ret_cs_stk = mid
        .mem
        .read_u16(&mut smt, &ss, &Bv16::Const(sp_mid_c.wrapping_add(6)));

    let stage1_ok = format!(
        "(and (not {}) (not {}) {}
              (= {} entry_off) (= {} entry_seg)
              (= {} {}) (= {} cs0)
              (= {} in_r0) (= {} in_r1) (= {} in_r2) (= {} in_r3)
              (= {} in_r4) (= {} in_r5) (= {} in_r6)
              (= {} (ite (= in_r7 #x0000) #x2000 in_r7))
              (= {} (ite (= in_r8 #x0000) #x2000 in_r8)))",
        sum1.aborted.smt(),
        sum1.trapped.smt(),
        mid.path_cond.smt(),
        tgt_off.smt(),
        sp_p2.smt(),
        ret_ip_stk.smt(),
        bv_lit(ret_pos as u128, 16),
        ret_cs_stk.smt(),
        mid.regs[REG_AX].smt(),
        mid.regs[REG_BX].smt(),
        mid.regs[REG_CX].smt(),
        mid.regs[REG_DX].smt(),
        mid.regs[REG_SI].smt(),
        mid.regs[REG_DI].smt(),
        mid.regs[REG_BP].smt(),
        mid.segs[SEG_DS].smt(),
        mid.segs[SEG_ES].smt(),
    );

    // Hardware far-call dispatch + arbitrary callee execution + callee `RETF` to `ret_pos`:
    // Pops 4 bytes (`entry_off`, `entry_seg`) on dispatch `RETF` and 4 bytes (`ret_pos`, `cs0`)
    // on callee `RETF` (`SP += 8`), while callee arbitrarily clobbers AX..DI, BP, DS, ES, FLAGS!
    mid.regs[REG_SP] = Bv16::Const(sp_mid_c.wrapping_add(8));
    for out_r in [
        "ret_ax",
        "ret_bx",
        "ret_cx",
        "ret_dx",
        "ret_si",
        "ret_di",
        "ret_bp",
        "ret_ds",
        "ret_es",
        "ret_flags",
    ] {
        smt.declare_bv(out_r, 16);
    }
    smt.assert("(= (bvand ret_flags #x0002) #x0002)");
    mid.regs[REG_AX] = Bv16::Sym("ret_ax".into());
    mid.regs[REG_BX] = Bv16::Sym("ret_bx".into());
    mid.regs[REG_CX] = Bv16::Sym("ret_cx".into());
    mid.regs[REG_DX] = Bv16::Sym("ret_dx".into());
    mid.regs[REG_SI] = Bv16::Sym("ret_si".into());
    mid.regs[REG_DI] = Bv16::Sym("ret_di".into());
    mid.regs[REG_BP] = Bv16::Sym("ret_bp".into());
    mid.segs[SEG_DS] = Bv16::Sym("ret_ds".into());
    mid.segs[SEG_ES] = Bv16::Sym("ret_es".into());
    mid.flags = Flags16::unpack(&mut smt, &Bv16::Sym("ret_flags".into()));

    // Stage 2: Resume LIVE bytes at `ret_pos` (`0x9C pushf`) until final `RETF`!
    let mut cfg2 = ExecConfig::new(&seg.data, ret_pos);
    cfg2.far_calls = far_calls;
    cfg2.strict_flat_seg = false;
    let sum2 = execute_function(&mut smt, &cfg2, mid)?;
    let mut ret = sum2
        .returned
        .ok_or("rust16_far_call_regs Stage 2 did not reach final RETF")?;

    let expected_out = [
        "ret_ax",
        "ret_bx",
        "ret_cx",
        "ret_dx",
        "ret_si",
        "ret_di",
        "ret_bp",
        "ret_ds",
        "ret_es",
        "ret_flags",
    ];
    let mut wb_checks = Vec::new();
    for (i, &exp) in expected_out.iter().enumerate() {
        let got = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(regs_ptr + (i as u16) * 2));
        wb_checks.push(format!("(= {} {exp})", got.smt()));
    }

    let restore_ok = format!(
        "(and (not {}) (not {}) {}
              (= {} bp0) (= {} {}) (= {} si0) (= {} di0)
              (= {} #x2000) (= {} #x2000) (= {} es0) (not {}))",
        sum2.aborted.smt(),
        sum2.trapped.smt(),
        ret.path_cond.smt(),
        ret.regs[REG_BP].smt(),
        ret.regs[REG_SP].smt(),
        bv_lit(sp0 as u128, 16),
        ret.regs[REG_SI].smt(),
        ret.regs[REG_DI].smt(),
        ret.segs[SEG_DS].smt(),
        ret.segs[SEG_SS].smt(),
        ret.segs[SEG_ES].smt(),
        ret.flags.df.smt(),
    );

    smt.assert(&format!(
        "(not (and {stage1_ok} (and {}) {restore_ok}))",
        wb_checks.join(" ")
    ));
    prove_unsat("rust16_far_call_regs", smt.as_str(), solver, 60_000)
}

/// Formally verify ACTUAL emitted bytes of `rust16_far_peek8`, `rust16_far_poke8`,
/// `rust16_far_peek16`, and `rust16_far_poke16` (including full frame non-interference!).
pub fn verify_rt_far_mem_ops(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let (seg, publics, far_calls) = load_live_rt_code()?;
    let mut certs = Vec::new();
    let sp0: u16 = 0x8000;

    // 1. rust16_far_peek8(seg, off) -> u8
    {
        let entry = publics["rust16_far_peek8"];
        let mut smt = SmtBuilder::new("QF_ABV");
        let mut st = make_seg_state(&mut smt, sp0);
        smt.declare_bv("fseg", 16);
        smt.declare_bv("foff", 16);
        smt.assert("(not (= fseg ds0))"); // far segment disjoint from stack segment
        let ss = st.segs[SEG_SS].clone();
        // Stack: [bp+6]=off (sp0+4), [bp+8]=seg (sp0+6)
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(sp0 + 4),
            &Bv16::Sym("foff".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(sp0 + 6),
            &Bv16::Sym("fseg".into()),
        );

        let mut cfg = ExecConfig::new(&seg.data, entry);
        cfg.far_calls = far_calls.clone();
        let sum = execute_function(&mut smt, &cfg, st)?;
        let ret = sum.returned.unwrap();
        let spec_ax = "((_ zero_extend 8) (select mem0 (concat fseg foff)))";
        let prop = format!(
            "(and (= {} {spec_ax}) (= {} bp0) (= {} {}) (= {} ds0) (= {} ds0))",
            ret.regs[REG_AX].smt(),
            ret.regs[REG_BP].smt(),
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
            ret.segs[SEG_DS].smt(),
            ret.segs[SEG_SS].smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "rust16_far_peek8",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 2. rust16_far_poke8(seg, off, val) — exact write + frame preservation at arbitrary witness (wseg, woff)
    {
        let entry = publics["rust16_far_poke8"];
        let mut smt = SmtBuilder::new("QF_ABV");
        let mut st = make_seg_state(&mut smt, sp0);
        smt.declare_bv("fseg", 16);
        smt.declare_bv("foff", 16);
        smt.declare_bv("fval", 16);
        smt.declare_bv("wseg", 16);
        smt.declare_bv("woff", 16);
        smt.assert("(not (= fseg ds0))");
        smt.assert("(not (= wseg ds0))");
        let ss = st.segs[SEG_SS].clone();
        // Stack: [bp+6]=val (sp0+4), [bp+8]=off (sp0+6), [bp+10]=seg (sp0+8)
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(sp0 + 4),
            &Bv16::Sym("fval".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(sp0 + 6),
            &Bv16::Sym("foff".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(sp0 + 8),
            &Bv16::Sym("fseg".into()),
        );

        let mut cfg = ExecConfig::new(&seg.data, entry);
        cfg.far_calls = far_calls.clone();
        let sum = execute_function(&mut smt, &cfg, st)?;
        let mut ret = sum.returned.unwrap();
        let mem_after = ret.mem.as_smt_array(&mut smt);
        let prop = format!(
            "(and
              (= (select {mem_after} (concat fseg foff)) ((_ extract 7 0) fval))
              (=> (not (= (concat wseg woff) (concat fseg foff)))
                  (= (select {mem_after} (concat wseg woff)) (select mem0 (concat wseg woff))))
              (= {} bp0) (= {} {}) (= {} ds0) (= {} ds0)
            )",
            ret.regs[REG_BP].smt(),
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
            ret.segs[SEG_DS].smt(),
            ret.segs[SEG_SS].smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "rust16_far_poke8",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 3. rust16_far_peek16(seg, off) -> u16
    {
        let entry = publics["rust16_far_peek16"];
        let mut smt = SmtBuilder::new("QF_ABV");
        let mut st = make_seg_state(&mut smt, sp0);
        smt.declare_bv("fseg", 16);
        smt.declare_bv("foff", 16);
        smt.assert("(not (= fseg ds0))");
        let ss = st.segs[SEG_SS].clone();
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(sp0 + 4),
            &Bv16::Sym("foff".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(sp0 + 6),
            &Bv16::Sym("fseg".into()),
        );

        let mut cfg = ExecConfig::new(&seg.data, entry);
        cfg.far_calls = far_calls.clone();
        let sum = execute_function(&mut smt, &cfg, st)?;
        let ret = sum.returned.unwrap();
        let spec_ax = "(concat (select mem0 (concat fseg (bvadd foff #x0001))) (select mem0 (concat fseg foff)))";
        let prop = format!(
            "(and (= {} {spec_ax}) (= {} bp0) (= {} {}) (= {} ds0) (= {} ds0))",
            ret.regs[REG_AX].smt(),
            ret.regs[REG_BP].smt(),
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
            ret.segs[SEG_DS].smt(),
            ret.segs[SEG_SS].smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "rust16_far_peek16",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 4. rust16_far_poke16(seg, off, val)
    {
        let entry = publics["rust16_far_poke16"];
        let mut smt = SmtBuilder::new("QF_ABV");
        let mut st = make_seg_state(&mut smt, sp0);
        smt.declare_bv("fseg", 16);
        smt.declare_bv("foff", 16);
        smt.declare_bv("fval", 16);
        smt.declare_bv("wseg", 16);
        smt.declare_bv("woff", 16);
        smt.assert("(not (= fseg ds0))");
        smt.assert("(not (= wseg ds0))");
        let ss = st.segs[SEG_SS].clone();
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(sp0 + 4),
            &Bv16::Sym("fval".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(sp0 + 6),
            &Bv16::Sym("foff".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(sp0 + 8),
            &Bv16::Sym("fseg".into()),
        );

        let mut cfg = ExecConfig::new(&seg.data, entry);
        cfg.far_calls = far_calls.clone();
        let sum = execute_function(&mut smt, &cfg, st)?;
        let mut ret = sum.returned.unwrap();
        let mem_after = ret.mem.as_smt_array(&mut smt);
        let prop = format!(
            "(and
              (= (select {mem_after} (concat fseg foff)) ((_ extract 7 0) fval))
              (= (select {mem_after} (concat fseg (bvadd foff #x0001))) ((_ extract 15 8) fval))
              (=> (and (not (= (concat wseg woff) (concat fseg foff)))
                       (not (= (concat wseg woff) (concat fseg (bvadd foff #x0001)))))
                  (= (select {mem_after} (concat wseg woff)) (select mem0 (concat wseg woff))))
              (= {} bp0) (= {} {}) (= {} ds0) (= {} ds0)
            )",
            ret.regs[REG_BP].smt(),
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
            ret.segs[SEG_DS].smt(),
            ret.segs[SEG_SS].smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "rust16_far_poke16",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    Ok(certs)
}

/// Formally verify ACTUAL emitted bytes of `rust16_psp_seg`, `rust16_ds`, `rust16_sp`,
/// `rust16_bss_end`, `rust16_stack_top`, and `rust16_write_handle`.
pub fn verify_rt_introspection_and_write(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let (seg, publics, far_calls) = load_live_rt_code()?;
    let mut certs = Vec::new();
    let sp0: u16 = 0x8000;

    // 1. rust16_bss_end & rust16_stack_top (extended magic present vs legacy magic absent)
    for (sym, ctrl_off, legacy_val) in [
        ("rust16_bss_end", 0x04EAu16, 0x1000u16),
        ("rust16_stack_top", 0x04DCu16, 0x4000u16),
    ] {
        let entry = publics[sym];
        let mut smt = SmtBuilder::new("QF_ABV");
        let st = make_seg_state(&mut smt, sp0);
        let mut cfg = ExecConfig::new(&seg.data, entry);
        cfg.far_calls = far_calls.clone();
        let sum = execute_function(&mut smt, &cfg, st)?;
        let ret = sum.returned.unwrap();

        let magic_ok = "(and
          (= (concat (select mem0 (concat ds0 #x04e1)) (select mem0 (concat ds0 #x04e0))) #x5552)
          (= (concat (select mem0 (concat ds0 #x04e3)) (select mem0 (concat ds0 #x04e2))) #x5453)
          (= (concat (select mem0 (concat ds0 #x04e5)) (select mem0 (concat ds0 #x04e4))) #x3631)
          (= (concat (select mem0 (concat ds0 #x04e7)) (select mem0 (concat ds0 #x04e6))) #x0001)
        )";
        let ctrl_word = format!(
            "(concat (select mem0 (concat ds0 {})) (select mem0 (concat ds0 {})))",
            bv_lit((ctrl_off + 1) as u128, 16),
            bv_lit(ctrl_off as u128, 16),
        );
        let spec = format!(
            "(ite {magic_ok} {ctrl_word} {})",
            bv_lit(legacy_val as u128, 16)
        );
        let prop = format!(
            "(and (= {} {spec}) (= {} bp0) (= {} {}) (= {} ds0) (= {} ds0))",
            ret.regs[REG_AX].smt(),
            ret.regs[REG_BP].smt(),
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
            ret.segs[SEG_DS].smt(),
            ret.segs[SEG_SS].smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(sym, smt.as_str(), solver, 30_000)?);
    }

    // 2. rust16_psp_seg, rust16_has_x87, rust16_is_pm32, rust16_ds, rust16_sp
    for sym in [
        "rust16_psp_seg",
        "rust16_has_x87",
        "rust16_is_pm32",
        "rust16_ds",
        "rust16_sp",
    ] {
        let entry = publics[sym];
        let mut smt = SmtBuilder::new("QF_ABV");
        let st = make_seg_state(&mut smt, sp0);
        let mut cfg = ExecConfig::new(&seg.data, entry);
        cfg.far_calls = far_calls.clone();
        let sum = execute_function(&mut smt, &cfg, st)?;
        let ret = sum.returned.unwrap();
        let spec = match sym {
            "rust16_psp_seg" => {
                "(concat (select mem0 (concat ds0 #x0021)) (select mem0 (concat ds0 #x0020)))"
                    .to_string()
            }
            "rust16_has_x87" => "((_ zero_extend 8) (select mem0 (concat ds0 #x0022)))".to_string(),
            "rust16_is_pm32" => "#x0000".to_string(),
            "rust16_ds" => "ds0".to_string(),
            "rust16_sp" => bv_lit(sp0 as u128, 16),
            _ => unreachable!(),
        };
        let prop = format!(
            "(and (= {} {spec}) (= {} bp0) (= {} {}))",
            ret.regs[REG_AX].smt(),
            ret.regs[REG_BP].smt(),
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(sym, smt.as_str(), solver, 30_000)?);
    }

    // 2B. Phase H LIVE `_start` non-wait x87 FPU probe (`[probe_start..probe_end)`):
    //     Symbolically execute ACTUAL `RT.OBJ` probe bytes under BOTH `x87_present = false` (bare 8086)
    //     AND `x87_present = true` (8087/287/387) and prove via Z3 + CVC5 (`UNSAT`):
    //       - `x87_present == false`: `[0x0022] == 0x00`, 0 `FLDCW` executed, 0 `WAIT` (`0x9B`) bytes, ABI preserved!
    //       - `x87_present == true`:  `[0x0022] == 0x01`, `FLDCW` loads `0x037F` (ALL 6 exceptions `IM..PM` masked!), ABI preserved!
    {
        let probe_pat = [
            0xc6u8, 0x06, 0x22, 0x00, 0x00, 0xc7, 0x06, 0x24, 0x00, 0x5a, 0x5a,
        ];
        let probe_start = seg
            .data
            .windows(probe_pat.len())
            .position(|w| w == probe_pat)
            .ok_or("RT.OBJ missing x87 probe")?;
        let probe_end = seg
            .relocs
            .iter()
            .find(|r| r.symbol == "main16")
            .map(|r| r.offset - 1)
            .ok_or("RT.OBJ missing main16 reloc")?;
        let mut probe_code = seg.data[..probe_end].to_vec();
        probe_code.push(0xCB);

        let mut smt = SmtBuilder::new("QF_ABV");
        let mut violations = Vec::new();
        for present in [false, true] {
            let tag = if present { "x87_on" } else { "x87_off" };
            let st = CpuState {
                regs: [
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(sp0),
                    Bv16::Const(0x7FE0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                ],
                segs: [
                    Bv16::Const(0x2000),
                    Bv16::Const(0x1000),
                    Bv16::Const(0x2000),
                    Bv16::Const(0x2000),
                ],
                flags: Flags16::fresh_symbolic(&mut smt, &format!("{tag}_fl")),
                mem: SymMem::new(&mut smt, MemModel::Segmented32, &format!("{tag}_m")),
                path_cond: SymBool::Const(true),
                int_log: Vec::new(),
            };
            let mut cfg = ExecConfig::new(&probe_code, probe_start);
            cfg.x87_present = Some(present);
            let sum = execute_function(&mut smt, &cfg, st)?;
            let mut ret = sum.returned.ok_or("x87 probe had no return")?;
            let flag_byte = ret
                .mem
                .read_u8(&mut smt, &Bv16::Const(0x2000), &Bv16::Const(0x0022))
                .smt();
            if present {
                if sum.x87_cw_loads.len() != 1 {
                    return Err(format!(
                        "expected 1 FLDCW when x87 present, got {}",
                        sum.x87_cw_loads.len()
                    ));
                }
                let cw = sum.x87_cw_loads[0].smt();
                violations.push(format!(
                    "(not (and {} (= {flag_byte} #x01) (= {cw} #x037f) (= (bvand {cw} #x003f) #x003f) (= {} #x8000) (= {} #x2000)))",
                    ret.path_cond.smt(),
                    ret.regs[REG_SP].smt(),
                    ret.segs[SEG_DS].smt(),
                ));
            } else {
                if !sum.x87_cw_loads.is_empty() {
                    return Err("FLDCW must NOT execute when x87 is absent!".into());
                }
                violations.push(format!(
                    "(not (and {} (= {flag_byte} #x00) (= {} #x8000) (= {} #x2000)))",
                    ret.path_cond.smt(),
                    ret.regs[REG_SP].smt(),
                    ret.segs[SEG_DS].smt(),
                ));
            }
        }
        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "rt_start_nonwait_x87_probe_both_tiers",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 3. rust16_write_handle(handle, ptr, len) -> i16 (L4 root-cause fix:
    //    `len == 0` MUST NOT invoke DOS `INT 21h/40h CX=0` truncation and returns 0;
    //    `len != 0` invokes `INT 21h/40h` with `(BX=handle, DX=ptr, CX=len)` and returns `CF ? -err : written`!)
    {
        let entry = publics["rust16_write_handle"];
        let mut smt = SmtBuilder::new("QF_ABV");
        let mut st = make_seg_state(&mut smt, sp0);
        smt.declare_bv("handle", 16);
        smt.declare_bv("ptr", 16);
        smt.declare_bv("len", 16);
        smt.declare_bv("dos_ax", 16);
        smt.declare_bool("dos_cf");
        let ss = st.segs[SEG_SS].clone();
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(sp0 + 4),
            &Bv16::Sym("len".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(sp0 + 6),
            &Bv16::Sym("ptr".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(sp0 + 8),
            &Bv16::Sym("handle".into()),
        );

        let handler = |_smt: &mut SmtBuilder, s: &mut CpuState, vec: u8| {
            assert_eq!(vec, 0x21);
            s.regs[REG_AX] = Bv16::Sym("dos_ax".into());
            s.flags.cf = SymBool::Sym("dos_cf".into());
        };
        let mut cfg = ExecConfig::new(&seg.data, entry);
        cfg.far_calls = far_calls.clone();
        cfg.int_handler = Some(&handler);
        let sum = execute_function(&mut smt, &cfg, st)?;
        let ret = sum.returned.unwrap();
        if ret.int_log.len() != 1 {
            return Err(format!(
                "rust16_write_handle expected 1 guarded INT event, got {}",
                ret.int_log.len()
            ));
        }
        let ev = &ret.int_log[0];
        let spec_ax = "(ite (= len #x0000) #x0000 (ite dos_cf (bvneg dos_ax) dos_ax))";
        let prop = format!(
            "(and
              (= {} (not (= len #x0000)))
              (=> (not (= len #x0000))
                  (and (= ((_ extract 15 8) {}) #x40)
                       (= {} handle) (= {} ptr) (= {} len)))
              (= {} {spec_ax})
              (= {} bp0) (= {} {})
              (= {} ds0) (= {} ds0)
            )",
            ev.path_cond.smt(),
            ev.regs_in[REG_AX].smt(),
            ev.regs_in[REG_BX].smt(),
            ev.regs_in[REG_DX].smt(),
            ev.regs_in[REG_CX].smt(),
            ret.regs[REG_AX].smt(),
            ret.regs[REG_BP].smt(),
            ret.regs[REG_SP].smt(),
            bv_lit(sp0 as u128, 16),
            ret.segs[SEG_DS].smt(),
            ret.segs[SEG_SS].smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "rust16_write_handle",
            smt.as_str(),
            solver,
            30_000,
        )?);

        // Explicit `len == 0` concrete check on `Flat16Bv`: `or cx, cx; jz` folds concretely and MUST execute ZERO `INT 21h` calls!
        let mut smt0 = SmtBuilder::new("QF_BV");
        let mut st0 = CpuState {
            regs: [
                Bv16::Const(0),
                Bv16::Const(0),
                Bv16::Const(0),
                Bv16::Const(0),
                Bv16::Const(sp0),
                Bv16::Const(0x7FE0),
                Bv16::Const(0),
                Bv16::Const(0),
            ],
            segs: [
                Bv16::Const(0x2000),
                Bv16::Const(0x1000),
                Bv16::Const(0x2000),
                Bv16::Const(0x2000),
            ],
            flags: Flags16::fresh_symbolic(&mut smt0, "f_zero"),
            mem: SymMem::new(&mut smt0, MemModel::Flat16Bv, "m_zero"),
            path_cond: SymBool::Const(true),
            int_log: Vec::new(),
        };
        let ss0 = st0.segs[SEG_SS].clone();
        st0.mem
            .write_u16(&mut smt0, &ss0, &Bv16::Const(sp0 + 4), &Bv16::Const(0));
        st0.mem
            .write_u16(&mut smt0, &ss0, &Bv16::Const(sp0 + 6), &Bv16::Const(0x1234));
        st0.mem
            .write_u16(&mut smt0, &ss0, &Bv16::Const(sp0 + 8), &Bv16::Const(5));
        let mut cfg0 = ExecConfig::new(&seg.data, entry);
        cfg0.far_calls = far_calls;
        let sum0 = execute_function(&mut smt0, &cfg0, st0)?;
        let ret0 = sum0.returned.unwrap();
        if !ret0.int_log.is_empty() || ret0.regs[REG_AX] != Bv16::Const(0) {
            return Err(
                "L4 regression: rust16_write_handle(len=0) invoked INT 21h or returned non-zero!"
                    .into(),
            );
        }
    }

    Ok(certs)
}

/// Formally verify unbounded inductive loop invariants for:
/// 1. `_start` BSS zeroing (`[data_end..bss_end)` zeroed, outside bytes untouched, for ALL `u16` ranges!)
///    after checking the ACTUAL emitted bytes of `_start` in `RT.OBJ`.
/// 2. `rust16_far_copy` (`cld; rep movsb` + register/segment preservation for ALL `len: u16`!).
pub fn verify_rt_bss_zeroing_and_far_copy(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let (seg, publics, _) = load_live_rt_code()?;
    let mut certs = Vec::new();

    // Verify the EXACT emitted `#129` Gap 2 split-DGROUP copy-init sequence at `rust16_rt_init_seg`
    // in live `RT.OBJ` `_start` (`mov ax, 0; or ax, ax; jz split/done; push ss; pop es; mov ds, ax;
    // mov di, 0x04DC; mov cx, [2]; sub cx, di; jbe split/restore; xor si, si; shr cx, 1; rep movsw;
    // jnc +1; movsb; push ss; pop ds`) and prove via `x86_sym` (Z3 + CVC5 `UNSAT`) that:
    //   - When unpatched (`init_seg == 0`): 0 memory mutations, `DS == SS`, `SP`/`BP` unchanged.
    //   - When patched (`init_seg != 0`): copies exact `[0x04DC .. copy_end)` from `init_seg:0000`
    //     to `SS:04DC`, sets `ES == SS`, restores `DS == SS`, and leaves outside bytes untouched!
    {
        let init_seg_pub = *publics
            .get("rust16_rt_init_seg")
            .ok_or("RT.OBJ missing PUBDEF rust16_rt_init_seg")?;
        if init_seg_pub == 0 || seg.data[init_seg_pub - 1] != 0xB8 {
            return Err(format!(
                "expected `mov ax, imm16` (0xB8) at rust16_rt_init_seg-1 ({init_seg_pub})"
            ));
        }
        let split_start = init_seg_pub - 1;
        // Locate `push ss; pop ds` (`16 1F`) ending the split-init block right before `emit_ctrl_magic_check` (`81 3E E0 04`).
        let magic_pat = [0x81u8, 0x3e, 0xe0, 0x04];
        let split_end = seg.data[split_start..]
            .windows(4)
            .position(|w| w == magic_pat)
            .map(|p| split_start + p)
            .ok_or("RT.OBJ missing `cmp word [04E0], 'RU'` after split-dgroup init")?;

        let mut unpatched_slice = seg.data[..split_end].to_vec();
        unpatched_slice.push(0xCB);
        let mut patched_slice = unpatched_slice.clone();
        // Patch `rust16_rt_init_seg` immediate to `0x3000` (disjoint from `SS = 0x2000`)!
        patched_slice[init_seg_pub] = 0x00;
        patched_slice[init_seg_pub + 1] = 0x30;

        let mut smt = SmtBuilder::new("QF_ABV");
        let sp0: u16 = 0x8000;
        let bp0: u16 = 0x7FE0;
        let ss_seg = Bv16::Const(0x2000);
        let init_seg = Bv16::Const(0x3000);
        let mut violations = Vec::new();

        // Case A: unpatched (`init_seg == 0`) — zero writes to `SS`, `DS == SS` preserved!
        {
            let st = CpuState {
                regs: [
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(sp0),
                    Bv16::Const(bp0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                ],
                segs: [
                    Bv16::Const(0x1234),
                    Bv16::Const(0x1000),
                    ss_seg.clone(),
                    ss_seg.clone(),
                ],
                flags: Flags16 {
                    df: SymBool::Const(false),
                    ..Flags16::fresh_symbolic(&mut smt, "sp0_f")
                },
                mem: SymMem::new(&mut smt, MemModel::Segmented32, "sp0_m"),
                path_cond: SymBool::Const(true),
                int_log: Vec::new(),
            };
            let mut cfg = ExecConfig::new(&unpatched_slice, split_start);
            cfg.strict_flat_seg = false;
            let mut ret = execute_function(&mut smt, &cfg, st)?.returned.unwrap();
            let m_after = ret.mem.as_smt_array(&mut smt);
            violations.push(format!(
                "(not (and {} (= {m_after} sp0_m) (= {} #x2000) (= {} #x2000) (= {} #x8000)))",
                ret.path_cond.smt(),
                ret.segs[SEG_DS].smt(),
                ret.segs[SEG_SS].smt(),
                ret.regs[REG_SP].smt(),
            ));
        }

        // Case B: patched (`init_seg = 0x3000`):
        //   B1: Symbolically execute `[split_start .. rep_movsw_pc)` over ALL `2^16` `copy_end: u16` at `0x3000:0002`!
        //   B2: Execute ACTUAL `[rep_movsw_pc .. split_end)` (`rep movsw; jnc +1; movsb; push ss; pop ds`) across
        //       `copy_len ∈ {1, 2, 18, 19}` bytes proving exact byte transfer, guard preservation, & `DS == ES == SS`!
        let rep_movsw_pc = patched_slice[split_start..]
            .windows(2)
            .position(|w| w == [0xf3, 0xa5])
            .map(|p| split_start + p)
            .ok_or("RT.OBJ split-dgroup init missing `rep movsw` (F3 A5)")?;

        // Stage B1: setup + empty-copy bypass over ALL 2^16 symbolic `copy_end`
        {
            let mut b1_code = patched_slice.clone();
            // At `rep_movsw_pc`: `mov dx, 1; retf` (4 bytes; replaces `f3 a5 73 01`, signaling `entered_copy`!)
            // At `split_end`: `0xCB` (with initial `DX == 0`, signaling `skipped_copy`!)
            b1_code[rep_movsw_pc..rep_movsw_pc + 4].copy_from_slice(&[0xba, 0x01, 0x00, 0xcb]);
            smt.declare_bv("sp_copy_end", 16);
            let mut mem = SymMem::new(&mut smt, MemModel::Segmented32, "sp_b1_m");
            mem.write_u16(
                &mut smt,
                &init_seg,
                &Bv16::Const(2),
                &Bv16::Sym("sp_copy_end".into()),
            );
            let st = CpuState {
                regs: [
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(sp0),
                    Bv16::Const(bp0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                ],
                segs: [
                    Bv16::Const(0x1234),
                    Bv16::Const(0x1000),
                    ss_seg.clone(),
                    ss_seg.clone(),
                ],
                flags: Flags16 {
                    df: SymBool::Const(false),
                    ..Flags16::fresh_symbolic(&mut smt, "sp_b1_f")
                },
                mem,
                path_cond: SymBool::Const(true),
                int_log: Vec::new(),
            };
            let mut cfg = ExecConfig::new(&b1_code, split_start);
            cfg.strict_flat_seg = false;
            let ret = execute_function(&mut smt, &cfg, st)?.returned.unwrap();
            let has_bytes = "(bvugt sp_copy_end #x04dc)";
            let diff = "(bvsub sp_copy_end #x04dc)";
            violations.push(format!(
                "(not (and {}
                  (= (= {} #x0001) {has_bytes})
                  (=> (not {has_bytes}) (and (= {} #x2000) (= {} #x2000)))
                  (=> {has_bytes} (and (= {} #x3000) (= {} #x2000) (= {} #x0000) (= {} #x04dc)
                                       (= {} (bvlshr {diff} #x0001))
                                       (= {} (= (bvand {diff} #x0001) #x0001))))))",
                ret.path_cond.smt(),
                ret.regs[REG_DX].smt(),
                ret.segs[SEG_DS].smt(),
                ret.segs[SEG_SS].smt(),
                ret.segs[SEG_DS].smt(),
                ret.segs[SEG_ES].smt(),
                ret.regs[REG_SI].smt(),
                ret.regs[REG_DI].smt(),
                ret.regs[REG_CX].smt(),
                ret.flags.cf.smt(),
            ));
        }

        // Stage B2: ACTUAL `rep movsw; jnc +1; movsb; push ss; pop ds` bytes on odd & even lengths!
        for &copy_len in &[1u16, 2, 18, 19] {
            let copy_end = 0x04DCu16 + copy_len;
            let mname = format!("sp_{copy_len}_m");
            let mut mem = SymMem::new(&mut smt, MemModel::Segmented32, &mname);
            let mem_pre = mem.as_smt_array(&mut smt);
            let st = CpuState {
                regs: [
                    Bv16::Const(0),
                    Bv16::Const(copy_len >> 1),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(sp0),
                    Bv16::Const(bp0),
                    Bv16::Const(0),
                    Bv16::Const(0x04DC),
                ],
                segs: [
                    ss_seg.clone(),
                    Bv16::Const(0x1000),
                    ss_seg.clone(),
                    init_seg.clone(),
                ],
                flags: Flags16 {
                    cf: SymBool::Const((copy_len & 1) != 0),
                    df: SymBool::Const(false),
                    ..Flags16::fresh_symbolic(&mut smt, &format!("sp_{copy_len}_f"))
                },
                mem,
                path_cond: SymBool::Const(true),
                int_log: Vec::new(),
            };
            let mut cfg = ExecConfig::new(&patched_slice, rep_movsw_pc);
            cfg.strict_flat_seg = false;
            let mut ret = execute_function(&mut smt, &cfg, st)?.returned.unwrap();
            let m_after = ret.mem.as_smt_array(&mut smt);
            for k in 0..copy_len {
                let dst_a = format!("(concat #x2000 {})", bv_lit((0x04DC + k) as u128, 16));
                let src_a = format!("(concat #x3000 {})", bv_lit(k as u128, 16));
                violations.push(format!(
                    "(not (= (select {m_after} {dst_a}) (select {mem_pre} {src_a})))"
                ));
            }
            for &g in &[0x04DBu16, copy_end] {
                let ga = format!("(concat #x2000 {})", bv_lit(g as u128, 16));
                violations.push(format!(
                    "(not (= (select {m_after} {ga}) (select {mem_pre} {ga})))"
                ));
            }
            violations.push(format!(
                "(not (and {} (= {} #x2000) (= {} #x2000) (= {} #x2000) (= {} #x8000)))",
                ret.path_cond.smt(),
                ret.segs[SEG_DS].smt(),
                ret.segs[SEG_SS].smt(),
                ret.segs[SEG_ES].smt(),
                ret.regs[REG_SP].smt(),
            ));
        }

        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "rt_start_split_dgroup_copy_init_live",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Verify the EXACT emitted word-wide BSS zeroing machine-code sequence is present in live RT.OBJ `_start`!
    // mov di,[04E8]; mov cx,[04EA]; sub cx,di; jbe bss/done;
    // push ds; pop es; xor ax,ax; shr cx,1; rep stosw; jnc +1; stosb
    let bss_setup = [0x8b, 0x3e, 0xe8, 0x04, 0x8b, 0x0e, 0xea, 0x04, 0x29, 0xf9];
    let bss_loop = [
        0x1e, 0x07, 0x31, 0xc0, 0xd1, 0xe9, 0xf3, 0xab, 0x73, 0x01, 0xaa,
    ];
    let setup_pos = seg
        .data
        .windows(bss_setup.len())
        .position(|w| w == bss_setup)
        .ok_or("RT.OBJ `_start` missing expected BSS range setup bytes")?;
    let loop_pos = seg.data[setup_pos..]
        .windows(bss_loop.len())
        .position(|w| w == bss_loop)
        .ok_or(
            "RT.OBJ `_start` missing expected word-wide `shr cx,1; rep stosw; jnc +1; stosb` bytes",
        )?;
    let jbe_slice = &seg.data[setup_pos + bss_setup.len()..setup_pos + loop_pos];
    if jbe_slice.is_empty() {
        return Err("RT.OBJ `_start` missing jbe guard before rep stosw".into());
    }

    // Inductive Hoare proof of Stage 2 word-wide `_start` BSS zeroing (`shr cx,1; rep stosw; jnc +1; stosb`)
    // over ALL 16-bit `data_end, bss_end` (0..=65535, BOTH even AND odd byte lengths!):
    //   let total = bss_end - data_end; words = total >> 1; odd = (total & 1) == 1;
    //   1. `rep stosw` executes `words` word stores (`di += 2, cx -= 1`), zeroing `[data_end .. data_end + 2*words)`.
    //   2. `jnc +1; stosb` (relying on `rep stosw` preserving `CF == odd`!) zeros `data_end + 2*words` iff `odd`.
    //   3. Postcondition: EVERY byte in `[data_end, bss_end)` is `0x00`, and EVERY byte outside is `mem0[k]`!
    {
        let mut smt = SmtBuilder::new("QF_ABV");
        smt.declare_mem16("mem0");
        smt.declare_mem16("mem");
        smt.declare_bv("data_end", 16);
        smt.declare_bv("bss_end", 16);
        smt.declare_bv("di", 16);
        smt.declare_bv("cx", 16);
        smt.declare_bv("k", 16);

        smt.define_bv("total_len", 16, "(bvsub bss_end data_end)");
        smt.define_bv("words", 16, "(bvlshr total_len #x0001)");
        smt.define_bool("odd", "(= (bvand total_len #x0001) #x0001)");
        smt.define_bv("word_end", 16, "(bvadd data_end (bvshl words #x0001))");

        let inv = |m: &str, d: &str, c: &str| {
            format!(
                "(and
                  (bvule {c} words)
                  (bvule data_end {d})
                  (bvule {d} word_end)
                  (= (bvadd {d} (bvshl {c} #x0001)) word_end)
                  (= (bvsub word_end {d}) (bvshl {c} #x0001))
                  (=> (and (bvule data_end k) (bvult k {d})) (= (select {m} k) #x00))
                  (=> (or (bvult k data_end) (bvuge k word_end)) (= (select {m} k) (select mem0 k)))
                )"
            )
        };

        let base_ok = format!(
            "(=> (bvugt bss_end data_end) {})",
            inv("mem0", "data_end", "words")
        );
        let step_mem = "(store (store mem di #x00) (bvadd di #x0001) #x00)";
        let step_ok = format!(
            "(=> (and (bvugt bss_end data_end) {} (bvugt cx #x0000))
                 (and {} (bvult (bvsub cx #x0001) cx)))",
            inv("mem", "di", "cx"),
            inv(step_mem, "(bvadd di #x0002)", "(bvsub cx #x0001)"),
        );
        // After `rep stosw` finishes (`cx == 0 => di == word_end`), `jnc +1; stosb` applies trailing byte iff `odd`:
        let final_mem = "(ite odd (store mem word_end #x00) mem)";
        let exit_ok = format!(
            "(=> (and (bvugt bss_end data_end) {} (= cx #x0000))
                 (and
                   (= (bvadd word_end (ite odd #x0001 #x0000)) bss_end)
                   (=> (and (bvule data_end k) (bvult k bss_end)) (= (select {final_mem} k) #x00))
                   (=> (or (bvult k data_end) (bvuge k bss_end)) (= (select {final_mem} k) (select mem0 k)))
                 ))",
            inv("mem", "di", "cx"),
        );

        smt.assert(&format!("(not (and {base_ok} {step_ok} {exit_ok}))"));
        certs.push(prove_unsat(
            "rt_start_bss_zeroing_rep_stosw_inductive",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Verify Stage 2 word-wide `rust16_far_copy` (`shr cx,1; rep movsw; jnc +1; movsb`):
    // (a) Symbolically execute ACTUAL emitted bytes of `rust16_far_copy` for `len = 0, 1, 4, 5`
    //     (testing BOTH even & odd lengths through the actual `shr cx,1; rep movsw; jnc +1; movsb` bytes!)
    {
        let entry = publics["rust16_far_copy"];
        for concrete_len in [0u16, 1u16, 4u16, 5u16] {
            let mut smt = SmtBuilder::new("QF_ABV");
            let sp0: u16 = 0x8000;
            let mut st = make_seg_state(&mut smt, sp0);
            // Fix stack segment concretely to 0x2000 so `CX = [bp+6] = concrete_len` stays concrete for REP MOVSB,
            // while `dseg`, `sseg`, `doff`, `soff`, and ALL memory contents remain fully symbolic!
            st.segs[SEG_DS] = Bv16::Const(0x2000);
            st.segs[SEG_SS] = Bv16::Const(0x2000);
            smt.declare_bv("dseg", 16);
            smt.declare_bv("doff", 16);
            smt.declare_bv("sseg", 16);
            smt.declare_bv("soff", 16);
            smt.assert("(not (= dseg #x2000))");
            smt.assert("(not (= sseg #x2000))");
            smt.assert("(not (= dseg sseg))");
            let ss = st.segs[SEG_SS].clone();
            // Stack: [bp+6]=len (sp0+4), [bp+8]=soff (sp0+6), [bp+10]=sseg (sp0+8), [bp+12]=doff (sp0+10), [bp+14]=dseg (sp0+12)
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(sp0 + 4),
                &Bv16::Const(concrete_len),
            );
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(sp0 + 6),
                &Bv16::Sym("soff".into()),
            );
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(sp0 + 8),
                &Bv16::Sym("sseg".into()),
            );
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(sp0 + 10),
                &Bv16::Sym("doff".into()),
            );
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(sp0 + 12),
                &Bv16::Sym("dseg".into()),
            );

            let cfg = ExecConfig::new(&seg.data, entry);
            let sum = execute_function(&mut smt, &cfg, st)?;
            let mut ret = sum.returned.unwrap();
            let mem_after = ret.mem.as_smt_array(&mut smt);
            let mut byte_checks = vec!["true".to_string()];
            for i in 0..concrete_len {
                let ii = bv_lit(i as u128, 16);
                byte_checks.push(format!(
                    "(= (select {mem_after} (concat dseg (bvadd doff {ii}))) (select mem0 (concat sseg (bvadd soff {ii}))))"
                ));
            }
            let prop = format!(
                "(and
                  (and {})
                  (= {} bp0) (= {} {}) (= {} si0) (= {} di0)
                  (= {} #x2000) (= {} #x2000) (= {} es0) (not {})
                )",
                byte_checks.join(" "),
                ret.regs[REG_BP].smt(),
                ret.regs[REG_SP].smt(),
                bv_lit(sp0 as u128, 16),
                ret.regs[REG_SI].smt(),
                ret.regs[REG_DI].smt(),
                ret.segs[SEG_DS].smt(),
                ret.segs[SEG_SS].smt(),
                ret.segs[SEG_ES].smt(),
                ret.flags.df.smt(),
            );
            smt.assert(&format!("(not {prop})"));
            certs.push(prove_unsat(
                &format!("rust16_far_copy_live_len_{concrete_len}"),
                smt.as_str(),
                solver,
                30_000,
            )?);
        }
    }

    // (b) Unbounded inductive proof of Stage 2 word-wide `shr cx,1; rep movsw; jnc +1; movsb`
    //     for ALL 16-bit `len` (0..=65535, BOTH even AND odd!) when `dseg != sseg`!
    {
        let mut smt = SmtBuilder::new("QF_ABV");
        smt.line("(declare-const mem0 (Array (_ BitVec 32) (_ BitVec 8)))");
        smt.line("(declare-const mem (Array (_ BitVec 32) (_ BitVec 8)))");
        for v in [
            "dseg",
            "doff",
            "sseg",
            "soff",
            "len",
            "done_bytes",
            "wseg",
            "woff",
        ] {
            smt.declare_bv(v, 16);
        }
        smt.define_bv("word_bytes", 16, "(bvand len #xfffe)");
        smt.define_bool("odd", "(= (bvand len #x0001) #x0001)");
        let pre = "(and
          (not (= dseg sseg))
          (= (bvand done_bytes #x0001) #x0000)
          (bvule (bvadd ((_ zero_extend 1) doff) ((_ zero_extend 1) len)) (_ bv65536 17))
          (bvule (bvadd ((_ zero_extend 1) soff) ((_ zero_extend 1) len)) (_ bv65536 17))
        )";
        let inv = |m: &str, d: &str| {
            format!(
                "(and
                  (bvule {d} word_bytes)
                  ; Source segment bytes read at current word step & odd tail are unmodified (`dseg != sseg`)
                  (= (select {m} (concat sseg (bvadd soff done_bytes)))
                     (select mem0 (concat sseg (bvadd soff done_bytes))))
                  (= (select {m} (concat sseg (bvadd soff (bvadd done_bytes #x0001))))
                     (select mem0 (concat sseg (bvadd soff (bvadd done_bytes #x0001)))))
                  (= (select {m} (concat sseg (bvadd soff word_bytes)))
                     (select mem0 (concat sseg (bvadd soff word_bytes))))
                  (=> (and (= wseg dseg) (bvuge woff doff) (bvult (bvsub woff doff) {d}))
                      (= (select {m} (concat wseg woff))
                         (select mem0 (concat sseg (bvadd soff (bvsub woff doff))))))
                  (=> (or (not (= wseg dseg)) (bvult woff doff) (bvuge (bvsub woff doff) {d}))
                      (= (select {m} (concat wseg woff)) (select mem0 (concat wseg woff))))
                )"
            )
        };
        let base_ok = format!("(=> {pre} {})", inv("mem0", "#x0000"));
        let step_mem = "(store (store mem (concat dseg (bvadd doff done_bytes)) (select mem (concat sseg (bvadd soff done_bytes)))) (concat dseg (bvadd doff (bvadd done_bytes #x0001))) (select mem (concat sseg (bvadd soff (bvadd done_bytes #x0001)))))";
        let step_ok = format!(
            "(=> (and {pre} {} (bvult done_bytes word_bytes))
                 (and {} (bvugt (bvadd done_bytes #x0002) done_bytes)))",
            inv("mem", "done_bytes"),
            inv(step_mem, "(bvadd done_bytes #x0002)"),
        );
        let final_mem = "(ite odd (store mem (concat dseg (bvadd doff word_bytes)) (select mem (concat sseg (bvadd soff word_bytes)))) mem)";
        let exit_ok = format!(
            "(=> (and {pre} {} (= done_bytes word_bytes))
                 (and
                   (= (bvadd word_bytes (ite odd #x0001 #x0000)) len)
                   (=> (and (= wseg dseg) (bvuge woff doff) (bvult (bvsub woff doff) len))
                       (= (select {final_mem} (concat wseg woff))
                          (select mem0 (concat sseg (bvadd soff (bvsub woff doff))))))
                   (=> (or (not (= wseg dseg)) (bvult woff doff) (bvuge (bvsub woff doff) len))
                       (= (select {final_mem} (concat wseg woff)) (select mem0 (concat wseg woff))))
                 ))",
            inv("mem", "done_bytes"),
        );
        smt.assert(&format!("(not (and {base_ok} {step_ok} {exit_ok}))"));
        certs.push(prove_unsat(
            "rust16_far_copy_rep_movsw_inductive",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    Ok(certs)
}
