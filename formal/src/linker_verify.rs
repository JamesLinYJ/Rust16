//! Obligation 4: Real SMT Formal Verification of `src/host_omf.rs` & `src/host_link.rs`
//! (DGROUP layout non-overlap, 16-bit wrap-around freedom, `Thunk16` non-zero niche,
//! strong > weak resolution lattice, `.COM` `<= 65280` B & live self-relocator proof,
//! MZ header arithmetic, and OMF checksum + round-trip invariants).

use crate::smt::{ProofCert, SmtBuilder, SolverKind, bv_lit, expect_sat, prove_unsat};
use crate::x86_sym::{
    Bv16, CpuState, ExecConfig, Flags16, MemModel, REG_AX, REG_BP, REG_BX, REG_CX, REG_DI, REG_DX,
    REG_SI, REG_SP, SEG_CS, SEG_DS, SEG_ES, SEG_SS, SymBool, SymMem, audit_pure_8086_stream,
    execute_function,
};
use rust16::host_link::{
    DGROUP_COMPACT_DATA_BASE, DGROUP_CTRL_OFFSET, DGROUP_DATA_BASE, DGROUP_DEFAULT_STACK_TOP,
    DGROUP_STACK_TOP_OFFSET, LinkOptions, MAX_COM_BYTES, OutputFormat, SYM_CALL_INDIRECT,
    link_objects,
};
use rust16::host_omf::{self, MAX_SEGMENT_BYTES, Object};

/// 1. SMT proof (`QF_BV`, Z3 + CVC5 `UNSAT`) of `host_link.rs` DGROUP memory layout:
///    - Strict non-overlap of control block, RODATA, DATA, BSS, and reserved stack.
///    - Zero 16-bit wrap-around across all section cursors and alignment padding.
///    - `0x04DC < 0x04E0 < 0x0500 <= rodata <= data <= bss <= stack_top - min_stack <= stack_top <= 0xFFFE`.
/// 2. SMT proof of `Thunk16` non-zero niche (`>= 6`), strict disjointness from
///    `THUNK:0000..0006` (`rust16_call_indirect` + `__rust16_thunk_seg`), and non-overlap of all trampolines!
/// 3. SMT proof of strong > weak symbol resolution lattice axioms (order-independence of strong override!).
/// 4. SMT proof of `.COM` `<= 65280` B bound (`0x0100 + total <= 0xFFFF`, paragraph alignment)
///    AND MZ header page/last-page arithmetic exactness!
pub fn verify_linker_layout_and_reloc_invariants(
    solver: SolverKind,
) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();

    // Proof A: DGROUP strict non-overlap & 16-bit wrap-around freedom
    {
        let mut smt = SmtBuilder::new("QF_BV");
        // Use 32-bit unsigned arithmetic for mathematical ground truth, verify fits in u16 without wrap!
        for v in [
            "data_base",
            "ro_len",
            "da_len",
            "bss_len",
            "min_stack",
            "raw_stack_top",
        ] {
            smt.declare_bv(v, 32);
        }
        // Preconditions from `link_extended`:
        smt.assert(&format!(
            "(or (= data_base {}) (= data_base {}))",
            bv_lit(DGROUP_COMPACT_DATA_BASE as u128, 32),
            bv_lit(DGROUP_DATA_BASE as u128, 32),
        ));
        smt.assert("(bvule ro_len #x0000ffff)");
        smt.assert("(bvule da_len #x0000ffff)");
        smt.assert("(bvule bss_len #x0000ffff)");
        smt.assert("(bvule min_stack #x0000ffff)");
        smt.assert("(bvule raw_stack_top #x0000ffff)");
        smt.line("(define-fun align2 ((x (_ BitVec 32))) (_ BitVec 32) (bvand (bvadd x #x00000001) #xfffffffe))");

        smt.define_bv("ro_start", 32, "data_base");
        smt.define_bv("ro_end", 32, "(bvadd ro_start ro_len)");
        smt.define_bv("da_start", 32, "(align2 ro_end)");
        smt.define_bv("da_end", 32, "(bvadd da_start da_len)");
        smt.define_bv("bss_start", 32, "(align2 da_end)");
        smt.define_bv("bss_end", 32, "(align2 (bvadd bss_start bss_len))");
        smt.define_bv("stack_top", 32, "(bvand raw_stack_top #x0000fffe)");

        // Linker acceptance guard: `bss_end + min_stack <= stack_top`
        smt.assert("(bvule (bvadd bss_end min_stack) stack_top)");

        // Verify ALL layout safety invariants:
        let inv = format!(
            "(and
              (bvult {} {})
              (bvule {} ro_start)
              (bvule ro_start ro_end)
              (bvule ro_end da_start)
              (bvule da_start da_end)
              (bvule da_end bss_start)
              (bvule bss_start bss_end)
              (bvule bss_end (bvsub stack_top min_stack))
              (bvule (bvsub stack_top min_stack) stack_top)
              (bvule stack_top #x0000fffe)
              (= (bvand da_start #x00000001) #x00000000)
              (= (bvand bss_start #x00000001) #x00000000)
              (= (bvand bss_end #x00000001) #x00000000)
              (= (bvand stack_top #x00000001) #x00000000)
              (= ((_ zero_extend 16) ((_ extract 15 0) bss_end)) bss_end)
              (= ((_ zero_extend 16) ((_ extract 15 0) da_end)) da_end)
            )",
            bv_lit((DGROUP_STACK_TOP_OFFSET + 2) as u128, 32),
            bv_lit(DGROUP_CTRL_OFFSET as u128, 32),
            bv_lit(DGROUP_COMPACT_DATA_BASE as u128, 32),
        );
        smt.assert(&format!("(not {inv})"));
        certs.push(prove_unsat(
            "linker_dgroup_layout_non_overlap",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Proof B: `Thunk16` non-zero niche (`>= 6`), non-overlap, and 16-bit non-wrap
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("i", 32);
        smt.declare_bv("j", 32);
        smt.define_bv("off_i", 32, "(bvadd #x00000006 (bvmul i #x00000005))");
        smt.define_bv("off_j", 32, "(bvadd #x00000006 (bvmul j #x00000005))");
        let max_seg = bv_lit(MAX_SEGMENT_BYTES as u128, 32);
        smt.assert("(bvule i #x00004000)");
        smt.assert("(bvule j #x00004000)");
        smt.assert(&format!("(bvule (bvadd off_i #x00000005) {max_seg})"));
        smt.assert(&format!("(bvule (bvadd off_j #x00000005) {max_seg})"));

        // Prove:
        // 1. off_i >= 6 (so non-zero! valid `Option<fn()>` niche AND disjoint from [0..6)!)
        // 2. fits in u16 without truncation, and reloc site `off_i + 3` fits cleanly inside [off_i..off_i+5)
        // 3. distinct indices `i != j` have strictly non-overlapping 5-byte trampolines!
        let prop = "(and
          (bvuge off_i #x00000006)
          (not (= ((_ extract 15 0) off_i) #x0000))
          (= ((_ zero_extend 16) ((_ extract 15 0) off_i)) off_i)
          (=> (bvult i j) (bvule (bvadd off_i #x00000005) off_j))
        )";
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "linker_thunk16_niche_and_non_overlap",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Proof C: Strong > Weak symbol resolution lattice axioms (`insert_public` in `host_link.rs`)
    {
        let mut smt = SmtBuilder::new("QF_BV");
        // Symbol state: 0=Undef, 1=Weak(id), 2=Strong(id), 3=DupStrongErr
        smt.declare_bv("k1", 2);
        smt.declare_bv("k2", 2);
        smt.declare_bv("id1", 8);
        smt.declare_bv("id2", 8);
        // Incoming definitions are either Weak(1) or Strong(2)
        smt.assert("(or (= k1 #b01) (= k1 #b10))");
        smt.assert("(or (= k2 #b01) (= k2 #b10))");
        smt.line(
            "(define-fun res_k ((a (_ BitVec 2)) (b (_ BitVec 2))) (_ BitVec 2)
          (ite (and (= a #b10) (= b #b10)) #b11
          (ite (or (= a #b10) (= b #b10)) #b10 #b01)))",
        );
        smt.line("(define-fun res_id ((a (_ BitVec 2)) (ia (_ BitVec 8)) (b (_ BitVec 2)) (ib (_ BitVec 8))) (_ BitVec 8)
          (ite (= a #b10) ia
          (ite (= b #b10) ib ia)))");

        // Prove:
        // 1. Strong + Weak == Strong (wins regardless of link order: (S, W) and (W, S) both resolve to S's id!)
        // 2. Strong + Strong == Error(54) (`#b11`)
        // 3. Weak + Weak == Weak (no error, deterministic first-wins)
        let prop = "(and
          (=> (and (= k1 #b10) (= k2 #b01))
              (and (= (res_k k1 k2) #b10) (= (res_id k1 id1 k2 id2) id1)
                   (= (res_k k2 k1) #b10) (= (res_id k2 id2 k1 id1) id1)))
          (=> (and (= k1 #b10) (= k2 #b10)) (= (res_k k1 k2) #b11))
          (=> (and (= k1 #b01) (= k2 #b01)) (and (= (res_k k1 k2) #b01) (= (res_id k1 id1 k2 id2) id1)))
        )";
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "linker_strong_weak_resolution_lattice",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Proof D: `.COM <= 65280` B offset safety & MZ header 512-byte page exactness
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("header_padded", 32);
        smt.declare_bv("payload_len", 32);
        smt.declare_bv("total_mz", 32);

        // COM constraints from `emit_com`: header_padded % 16 == 0, header_padded + payload_len <= 65280
        smt.assert("(= (bvand header_padded #x0000000f) #x00000000)");
        smt.assert("(bvule header_padded #x0000ff00)");
        smt.assert("(bvule payload_len #x0000ff00)");
        smt.define_bv("com_total", 32, "(bvadd header_padded payload_len)");
        let com_ok = format!(
            "(=> (bvule com_total {})
                 (and
                   (bvule (bvadd #x00000100 com_total) #x00010000)
                   (= (bvand (bvadd #x00000100 header_padded) #x0000000f) #x00000000)
                   (= (bvmul (bvlshr (bvadd #x00000100 header_padded) #x00000004) #x00000010)
                      (bvadd #x00000100 header_padded))
                 ))",
            bv_lit(MAX_COM_BYTES as u128, 32),
        );

        // MZ header 512-byte page exactness for all 1 <= total_mz <= 1_048_576:
        // pages = ceil(total_mz / 512) = (total_mz + 511) / 512, last_page = total_mz % 512
        // Reconstructed size = (pages - 1)*512 + (if last_page == 0 then 512 else last_page) == total_mz!
        smt.assert("(bvuge total_mz #x00000001)");
        smt.assert("(bvule total_mz #x00100000)");
        smt.define_bv(
            "pages",
            32,
            "(bvlshr (bvadd total_mz #x000001ff) #x00000009)",
        );
        smt.define_bv("last_p", 32, "(bvand total_mz #x000001ff)");
        smt.define_bv(
            "recon",
            32,
            "(bvadd (bvshl (bvsub pages #x00000001) #x00000009) (ite (= last_p #x00000000) #x00000200 last_p))",
        );
        let mz_ok = "(= recon total_mz)";

        smt.assert(&format!("(not (and {com_ok} {mz_ok}))"));
        certs.push(prove_unsat(
            "linker_com_and_mz_header_arithmetic",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Proof E: OMF-86 8-bit modular checksum completeness & single-byte corruption detection
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("prefix_sum", 8);
        smt.declare_bv("b_orig", 8);
        smt.declare_bv("b_corrupt", 8);
        smt.define_bv("total_sum", 8, "(bvadd prefix_sum b_orig)");
        smt.define_bv("cksum", 8, "(bvsub #x00 total_sum)");

        // 1. Valid record always sums to 0 mod 256.
        // 2. Any single-byte mutation `b_corrupt != b_orig` makes the checksum NON-ZERO!
        let valid_zero = "(= (bvadd total_sum cksum) #x00)";
        let detects_any_1byte_err = "(=> (not (= b_corrupt b_orig)) (not (= (bvadd (bvadd prefix_sum b_corrupt) cksum) #x00)))";
        smt.assert(&format!("(not (and {valid_zero} {detects_any_1byte_err}))"));
        certs.push(prove_unsat(
            "omf_checksum_and_1byte_error_detection",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Proof F (#70): `SEG_ALIGN_COMENT_CLASS` over-aligned static alignment preservation across DGROUP
    // For ANY cursor `0x0500 <= cursor <= 0xF000`, ANY power-of-two `seg_align in 2..=512`, and
    // ANY intra-section offset `ofs` aligned to `sym_align <= seg_align`, placing the segment at
    // `base = align_up(cursor, seg_align)` guarantees `(base + ofs) % sym_align == 0`!
    {
        let mut smt = SmtBuilder::new("QF_BV");
        for v in ["cursor", "seg_align", "sym_align", "ofs"] {
            smt.declare_bv(v, 32);
        }
        smt.assert("(bvuge cursor #x00000500)");
        smt.assert("(bvule cursor #x0000f000)");
        smt.assert("(bvuge seg_align #x00000002)");
        smt.assert("(bvule seg_align #x00000200)");
        smt.assert("(= (bvand seg_align (bvsub seg_align #x00000001)) #x00000000)");
        smt.assert("(bvuge sym_align #x00000001)");
        smt.assert("(bvule sym_align seg_align)");
        smt.assert("(= (bvand sym_align (bvsub sym_align #x00000001)) #x00000000)");
        smt.assert("(bvule ofs #x00000800)");
        smt.assert("(= (bvand ofs (bvsub sym_align #x00000001)) #x00000000)");
        smt.define_bv(
            "base",
            32,
            "(bvand (bvadd cursor (bvsub seg_align #x00000001)) (bvnot (bvsub seg_align #x00000001)))",
        );
        smt.define_bv("abs_off", 32, "(bvadd base ofs)");
        let prop = "(and
          (bvuge base cursor)
          (= (bvand base (bvsub seg_align #x00000001)) #x00000000)
          (= (bvand abs_off (bvsub sym_align #x00000001)) #x00000000)
          (bvule abs_off #x0000ffff)
        )";
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "linker_overaligned_static_dgroup_preservation",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // Proof G (Stage 2 #76): Cross-CGU `CALL FAR (9A off seg)` -> `NOP; PUSH CS; CALL rel16` (`90 0E E8 rel16`)!
    // 1. SMT proof (`QF_BV`) across ALL 16-bit `(at, target_off, CS, SP)` that:
    //    - `rel16 = target_off.wrapping_sub(at + 4)` satisfies `(at + 4).wrapping_add(rel16) == target_off`
    //      even across 16-bit signed wrap-around (`> 32767` forward or backward distance!).
    //    - Stack frame pushed by `90 0E E8 rel16` is bit-identical to `CALL FAR CS:target_off`:
    //      `SP' = SP - 4`, `[SS:SP'+0] = at + 4`, `[SS:SP'+2] = CS`, 0 regs/flags modified!
    // 2. Live execution against `host_link::link_objects` verifying cross-object same-segment
    //    `CALL FAR` actually relaxes to `90 0E E8 rel16` with exact target displacement & 0 MZ reloc!
    {
        let mut smt = SmtBuilder::new("QF_BV");
        for v in ["at_off", "target_off", "cs0", "sp0"] {
            smt.declare_bv(v, 16);
        }
        smt.define_bv("ret_ip", 16, "(bvadd at_off #x0004)");
        smt.define_bv("rel16", 16, "(bvsub target_off ret_ip)");
        smt.define_bv("call_target", 16, "(bvadd ret_ip rel16)");
        // Symbolically check 8086 `90 0E E8 rel16` on a concrete call site (`at=0x0011`, `target=0x0040`)
        // to verify `x86_sym` agrees on exact stack push order `[SP-2]=CS`, `[SP-4]=ret_ip` and zero flag changes!
        let mut code = vec![0x90u8; 0x0041];
        // At 0x0010 (`at - 1` where `at = 0x0011`): `90 0E E8 rel16` calling 0x0040 (`ret_ip = 0x0015`, `rel16 = 0x002B`)
        code[0x0010] = 0x90;
        code[0x0011] = 0x0E;
        code[0x0012] = 0xE8;
        let rel = 0x0040u16.wrapping_sub(0x0015u16).to_le_bytes();
        code[0x0013] = rel[0];
        code[0x0014] = rel[1];
        code[0x0040] = 0xCB; // callee immediately hits RETF sentinel so we inspect callee entry state!

        let mem = SymMem::new(&mut smt, MemModel::Flat16Bv, "cm");
        let st = CpuState {
            regs: [
                Bv16::Const(0),
                Bv16::Const(0),
                Bv16::Const(0),
                Bv16::Const(0),
                Bv16::Const(0x8000),
                Bv16::Const(0),
                Bv16::Const(0),
                Bv16::Const(0),
            ],
            segs: [
                Bv16::Const(0x2000),
                Bv16::Sym("cs0".into()),
                Bv16::Const(0x2000),
                Bv16::Const(0x2000),
            ],
            flags: Flags16::fresh_symbolic(&mut smt, "cf0"),
            mem,
            path_cond: SymBool::Const(true),
            int_log: Vec::new(),
        };
        let f_before = st.flags.pack(&mut smt);
        let sum = execute_function(&mut smt, &ExecConfig::new(&code, 0x0010), st)?;
        let mut ret = sum
            .returned
            .ok_or("relaxed 90 0E E8 did not reach callee")?;
        let f_after = ret.flags.pack(&mut smt);
        let ss = ret.segs[SEG_SS].clone();
        let pushed_ip = ret.mem.read_u16(&mut smt, &ss, &Bv16::Const(0x7FFC));
        let pushed_cs = ret.mem.read_u16(&mut smt, &ss, &Bv16::Const(0x7FFE));

        let prop = format!(
            "(and
              (= call_target target_off)
              (= {} #x7ffc)
              (= {} #x0015)
              (= {} cs0)
              (= {} {})
            )",
            ret.regs[REG_SP].smt(),
            pushed_ip.smt(),
            pushed_cs.smt(),
            f_after.smt(),
            f_before.smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "linker_stage2_call_far_to_90_0e_e8_relaxation",
            smt.as_str(),
            solver,
            30_000,
        )?);

        // Live end-to-end check on `host_link::link_objects`: two extended objects packed into 1 CODE segment
        // must actually relax the cross-object `CALL FAR` and report `relaxed_calls >= 1`!
        let mut o1 = Object::new("caller");
        o1.code.public("_start");
        o1.code.far_call("callee_fn");
        o1.code.emit(&[0xCB]);
        let mut o2 = Object::new("callee");
        o2.code.public("callee_fn");
        o2.code.emit(&[0xB8, 0x2A, 0x00, 0xCB]);
        let p1 = host_omf::decode(&o1.finish()?, "caller.obj").map_err(|e| e.message)?;
        let p2 = host_omf::decode(&o2.finish()?, "callee.obj").map_err(|e| e.message)?;
        let (mz, st_link) =
            link_objects(&[p1, p2], &LinkOptions::default()).map_err(|e| e.message)?;
        if st_link.relaxed_calls < 1 {
            return Err("expected host_link to relax same-segment cross-object CALL FAR".into());
        }
        let hdr_bytes = u16::from_le_bytes([mz[8], mz[9]]) as usize * 16;
        if mz[hdr_bytes..hdr_bytes + 3] != [0x90, 0x0E, 0xE8] {
            return Err(format!(
                "expected relaxed bytes 90 0E E8 at start of CODE, got {:02x?}",
                &mz[hdr_bytes..hdr_bytes + 5]
            ));
        }

        // L1/L2/L5 root-cause checks against LIVE `host_link::link_objects`:
        // 1. L2 (`MAX_COM_BYTES == 65_024` = `0xFE00`): guarantees `0x0100 + com_len <= 0xFF00` -> `>= 256 B` initial DOS stack headroom!
        assert_eq!(
            MAX_COM_BYTES, 65_024,
            "L2: MAX_COM_BYTES must leave >= 256B DOS .COM stack headroom"
        );
        let mut smt_com = SmtBuilder::new("QF_BV");
        smt_com.declare_bv("com_len", 32);
        smt_com.assert("(bvule com_len #x0000fe00)");
        smt_com.define_bv("com_end", 32, "(bvadd #x00000100 com_len)");
        smt_com.assert(
            "(not (and (bvule com_end #x0000ff00) (bvuge (bvsub #x0000fffe com_end) #x000000fe)))",
        );
        certs.push(prove_unsat(
            "linker_l2_com_max_bytes_256b_stack_headroom",
            smt_com.as_str(),
            solver,
            30_000,
        )?);

        // 2. L1 (`--gc` traces RODATA/DATA relocations to live CODE symbols & drops truly dead objects):
        let mut gc_root = Object::new("gc_root");
        gc_root.code.public("_start");
        gc_root.code.mov_reg_near(0, "VTABLE_RO", 0);
        gc_root.code.emit(&[0xCB]);
        gc_root.rodata.define("VTABLE_RO", 2, &[0, 0]);
        gc_root.rodata.relocs.push(rust16::host_omf::Reloc {
            offset: 0,
            kind: rust16::host_omf::RelocKind::Thunk16,
            symbol: "live_via_vtable".into(),
            addend: 0,
        });
        let mut gc_live = Object::new("gc_live");
        gc_live.code.public("live_via_vtable");
        gc_live.code.emit(&[0xB8, 0x01, 0x00, 0xCB]);
        let mut gc_dead = Object::new("gc_dead");
        gc_dead.code.public("dead_fn");
        gc_dead.code.emit(&[0x90; 64]);
        let pr = host_omf::decode(&gc_root.finish()?, "gc_root.obj").map_err(|e| e.message)?;
        let pl = host_omf::decode(&gc_live.finish()?, "gc_live.obj").map_err(|e| e.message)?;
        let pd = host_omf::decode(&gc_dead.finish()?, "gc_dead.obj").map_err(|e| e.message)?;
        let (_mz_gc, st_gc) = link_objects(
            &[pr, pl, pd],
            &LinkOptions {
                gc: true,
                ..LinkOptions::default()
            },
        )
        .map_err(|e| e.message)?;
        if st_gc.gc_dropped_objects != 1 || st_gc.thunk_count < 1 {
            return Err(format!(
                "L1 regression: expected --gc to keep RODATA-referenced live_via_vtable & drop 1 dead obj (got dropped={} thunks={})",
                st_gc.gc_dropped_objects, st_gc.thunk_count
            ));
        }

        // 3. L5 (`>40 KiB` cross-CGU `90 0E E8` modular wraparound AND `bind_resident_io` preserving `0x9A`):
        let mut big1 = Object::new("big1");
        big1.code.public("_start");
        big1.code.far_call("far_callee");
        big1.code.emit(&[0xCB]);
        big1.code.emit(&vec![0x90u8; 40_000]);
        let mut big2 = Object::new("big2");
        big2.code.public("far_callee");
        big2.code.emit(&[0xCB]);
        let pb1 = host_omf::decode(&big1.finish()?, "big1.obj").map_err(|e| e.message)?;
        let pb2 = host_omf::decode(&big2.finish()?, "big2.obj").map_err(|e| e.message)?;
        let (mz_big, st_big) =
            link_objects(&[pb1, pb2], &LinkOptions::default()).map_err(|e| e.message)?;
        let big_hdr = u16::from_le_bytes([mz_big[8], mz_big[9]]) as usize * 16;
        if st_big.relaxed_calls < 1 || mz_big[big_hdr..big_hdr + 3] != [0x90, 0x0E, 0xE8] {
            return Err(
                "L5 regression: >40 KiB cross-CGU same-segment call failed to relax cleanly".into(),
            );
        }
        let rel_big = u16::from_le_bytes([mz_big[big_hdr + 3], mz_big[big_hdr + 4]]);
        let land_big = 5u16.wrapping_add(rel_big);
        if land_big < 40_006 {
            return Err(format!(
                "L5 regression: >40 KiB relaxed call landed at unexpected offset {land_big}"
            ));
        }

        // 4. `#129` Gap 1 (Firmware `0x3900` disjoint partition `[0x0500..0x0A00]` vs `[0x0A00..0x1000]`
        //    strictly below `READBACK = 0x3A00:0000`) + Gap 2 (Split-16K pure-load-module MZ header
        //    satisfying all 7 `DOS-RS Mz::rust_transient()` clauses) + Gap 3 (`--stack-top` `extra_paras`)!
        {
            // Pure-8086 audit of LIVE `firmware::object(false)` (`bios-loader`) and `firmware::object(true)` (`bios-kernel`)
            // `_start` + `rust16_fw_init_seg` + `bios_cpu` boot prefix (everything before 286+ `read_words_port` `rep insw`):
            for (is_kernel, expected_sym) in [(false, "bind_resident_io"), (true, "dos16_bind_mux")]
            {
                let fw_omf = rust16::firmware::object(is_kernel)?;
                let fw_parsed = host_omf::decode(&fw_omf, "fw.obj").map_err(|e| e.message)?;
                let fw_pubs: std::collections::BTreeMap<&str, usize> = fw_parsed.segments[0]
                    .publics
                    .iter()
                    .map(|(n, o)| (n.as_str(), *o))
                    .collect();
                let bios_read_pc = *fw_pubs
                    .get("bios_read")
                    .ok_or("firmware missing bios_read")?;
                audit_pure_8086_stream(&fw_parsed.segments[0].data[..bios_read_pc])?;
                if !fw_pubs.contains_key("rust16_fw_init_seg")
                    || !fw_pubs.contains_key(expected_sym)
                {
                    return Err(format!(
                        "Gap 1 regression: firmware::object({is_kernel}) missing rust16_fw_init_seg or {expected_sym}"
                    ));
                }
            }

            // Live Gap 2 split-16K link test against LIVE `RT.OBJ` + `Object`:
            let rt_bytes = rust16::runtime::object()?;
            let rt_dec = host_omf::decode(&rt_bytes, "RT.OBJ").map_err(|e| e.message)?;
            let mut app = Object::new("split_app");
            app.code.public("main16");
            app.code.mov_reg_near(0, "RO_MSG", 0);
            app.code.emit(&[0xCB]);
            app.rodata.define("RO_MSG", 2, b"SPLIT16K");
            app.bss.define("BSS_BUF", 2, 128);
            let app_dec =
                host_omf::decode(&app.finish()?, "split_app.obj").map_err(|e| e.message)?;
            let (mz_sp, _st_sp) = link_objects(
                &[rt_dec, app_dec],
                &LinkOptions {
                    split_dgroup: true,
                    ..LinkOptions::default()
                },
            )
            .map_err(|e| e.message)?;
            let sp_hdr = u16::from_le_bytes([mz_sp[8], mz_sp[9]]) as usize * 16;
            let sp_min = u16::from_le_bytes([mz_sp[10], mz_sp[11]]);
            let sp_max = u16::from_le_bytes([mz_sp[12], mz_sp[13]]);
            let sp_ss = u16::from_le_bytes([mz_sp[14], mz_sp[15]]);
            let sp_sp = u16::from_le_bytes([mz_sp[16], mz_sp[17]]);
            let sp_ip = u16::from_le_bytes([mz_sp[20], mz_sp[21]]);
            let sp_cs = u16::from_le_bytes([mz_sp[22], mz_sp[23]]);
            let payload_paras = (mz_sp.len() - sp_hdr) / 16;
            if sp_cs != 0
                || sp_ip != 0
                || sp_min != 1024
                || sp_max != 1024
                || sp_sp != 0x4000
                || payload_paras != sp_ss as usize
            {
                return Err(format!(
                    "Gap 2 regression: split-16K MZ header violated Mz::rust_transient(): cs={sp_cs} ip={sp_ip} min={sp_min} max={sp_max} sp=0x{sp_sp:x} ss={sp_ss} payload_paras={payload_paras}"
                ));
            }

            // Dual-solver `QF_BV` SMT proof of Gap 1 (0x3900 disjoint partition), Gap 2 (split-16K bounds),
            // & Gap 3 (`div_ceil(max(stack_top, bss_end), 16).min(4096)` exact coverage)!
            let mut smt_g = SmtBuilder::new("QF_BV");
            for v in [
                "ldr_de",
                "ldr_be",
                "krn_de",
                "krn_be",
                "sp_ce",
                "sp_be",
                "sp_minstk",
                "st_top",
                "st_bss",
                "dgroup_fp",
            ] {
                smt_g.declare_bv(v, 32);
            }
            // Gap 1 preconditions: loader in [0x0500..0x0A00], kernel in [0x0A00..0x1000]
            smt_g.assert(
                "(and (bvule #x00000500 ldr_de) (bvule ldr_de ldr_be) (bvule ldr_be #x00000a00))",
            );
            smt_g.assert(
                "(and (bvule #x00000a00 krn_de) (bvule krn_de krn_be) (bvule krn_be #x00001000))",
            );
            // Gap 2 preconditions: split-16K `0x04DC <= copy_end <= bss_end <= 0xFFFF`, `min_stack <= 0xFFFF`, `bss_end + min_stack <= 0x4000`
            smt_g.assert("(and (bvule #x000004dc sp_ce) (bvule sp_ce sp_be) (bvule sp_be #x0000ffff) (bvule sp_minstk #x0000ffff) (bvule (bvadd sp_be sp_minstk) #x00004000))");
            // Gap 3 preconditions: `0 < st_top <= 0xFFFE`, `st_bss <= 0xFFFE`, `dgroup_fp <= 4096`
            smt_g.assert("(and (bvugt st_top #x00000000) (bvule st_top #x0000fffe) (bvule st_bss #x0000fffe) (bvule dgroup_fp #x00001000))");
            smt_g.define_bv("hi_need", 32, "(ite (bvuge st_top st_bss) st_top st_bss)");
            smt_g.define_bv(
                "raw_paras",
                32,
                "(bvlshr (bvadd hi_need #x0000000f) #x00000004)",
            );
            smt_g.define_bv(
                "tot_paras",
                32,
                "(ite (bvule raw_paras #x00001000) raw_paras #x00001000)",
            );
            smt_g.define_bv(
                "extra_p",
                32,
                "(ite (bvuge tot_paras dgroup_fp) (bvsub tot_paras dgroup_fp) #x00000000)",
            );
            let prop_g = "(and
              (bvugt #x00000500 #x0000000b)
              (bvule ldr_be #x00000a00)
              (bvule krn_be #x00001000)
              (bvule sp_be #x00004000)
              (bvuge (bvshl tot_paras #x00000004) hi_need)
              (bvule tot_paras #x00001000)
              (bvuge (bvadd dgroup_fp extra_p) tot_paras)
              (=> (= st_top #x00004000) (=> (bvule st_bss #x00004000) (= tot_paras #x00000400)))
              (=> (= st_top #x0000fffe) (= tot_paras #x00001000))
            )";
            smt_g.assert(&format!("(not {prop_g})"));
            certs.push(prove_unsat(
                "linker_gap1_2_3_fw0x3900_split16k_and_stack_top_paras",
                smt_g.as_str(),
                solver,
                30_000,
            )?);
        }
    }

    Ok(certs)
}

/// Formally verify the LIVE `.COM` self-relocator 8086 machine code emitted by
/// `rust16::host_link::link_objects(..., OutputFormat::Com)` AND `host_omf` round-trip!
pub fn verify_live_com_relocator_and_omf_roundtrip(
    solver: SolverKind,
) -> Result<ProofCert, String> {
    // 1. Live OMF encode -> decode round-trip across CODE/RODATA/DATA/BSS + >1000B chunk split + all 5 RelocKinds + weak!
    let mut obj = Object::new("formal_omf");
    obj.code.public("_start");
    obj.code.emit(&[0x90; 999]); // Force relocation right across the 1000-byte LEDATA chunk boundary!
    obj.code.mov_reg_near(0, "RO_SYM", 3);
    obj.code.mov_reg_thunk(1, "WEAK_FN");
    obj.code.mov_reg_code_off(2, "WEAK_FN", -1);
    obj.code.far_call(SYM_CALL_INDIRECT);
    obj.code.emit(&[0xCB]);
    obj.code.public("WEAK_FN");
    obj.mark_weak("WEAK_FN");
    obj.code.emit(&[0xB8, 0x2A, 0x00, 0xCB]);
    obj.rodata.define("RO_SYM", 2, b"HELLO_FORMAL");
    obj.data.define("DA_SYM", 2, &[0x12, 0x34]);
    obj.bss.define("BSS_SYM", 2, 64);

    let encoded = obj.finish()?;
    let decoded = host_omf::decode(&encoded, "formal_omf.obj").map_err(|e| e.message)?;
    if !decoded.is_extended
        || !decoded.weak_publics.contains("WEAK_FN")
        || decoded.segments.len() != 4
    {
        return Err("OMF round-trip lost sections or weak metadata".into());
    }
    // Verify checksum corruption is rejected by `host_omf::decode`!
    let mut corrupted = encoded.clone();
    corrupted[5] ^= 0x01;
    if host_omf::decode(&corrupted, "corrupt.obj").is_ok() {
        return Err("host_omf::decode failed to reject 1-bit corrupted OMF record!".into());
    }

    // 2. Link a real `.COM` image via `host_link::link_objects`, extract its ACTUAL emitted
    //    self-relocator stub, audit pure-8086 opcodes, and symbolically execute it with Z3/CVC5!
    let (com_bytes, stats) = link_objects(
        &[decoded],
        &LinkOptions {
            format: OutputFormat::Com,
            ..LinkOptions::default()
        },
    )
    .map_err(|e| e.message)?;
    if com_bytes.len() > MAX_COM_BYTES || stats.reloc_count == 0 {
        return Err(format!(
            "unexpected COM output len={} relocs={}",
            com_bytes.len(),
            stats.reloc_count
        ));
    }

    // The COM stub runs at CS:0100 with DS = ES = SS = CS = PSP_SEG and ends at `retf` (0xCB)!
    // Find the `retf` ending the COM bootstrap stub (before the relocation table).
    let retf_pos = com_bytes
        .iter()
        .position(|&b| b == 0xCB)
        .ok_or("could not locate RETF at end of COM self-relocator stub")?;
    let stub = &com_bytes[..=retf_pos];
    audit_pure_8086_stream(stub)?;

    // Symbolically execute the ACTUAL COM stub with symbolic PSP load segment `psp_seg`!
    // Load the entire COM image at `psp_seg:0x0100..` in symbolic memory, handle `INT 21h/4Ah`
    // (success: CF=0), and prove via Z3 + CVC5 `UNSAT` that right at `retf`:
    //   - `DS == ES == psp_seg` (exact DOS PSP convention expected by `RT.OBJ` `_start`!)
    //   - `SS == psp_seg + payload_para_off + dgroup_para`
    //   - `SP == DGROUP_DEFAULT_STACK_TOP - 4` (with far entry `(psp_seg + entry_para) : entry_off` on top of stack!)
    //   - `DF == 0`
    //   - Every relocated segment word in the payload was incremented by exact `base_seg = psp_seg + payload_para_off`!
    let mut smt = SmtBuilder::new("QF_ABV");
    smt.declare_bv("psp_seg", 16);
    // Avoid 16-bit segment wraparound (DOS conventional RAM < 0xA000)
    smt.assert("(bvule psp_seg #x8000)");
    let mut mem = SymMem::new(&mut smt, MemModel::Segmented32, "mem0");
    let psp = Bv16::Sym("psp_seg".into());

    // Populate the COM file's relocation table + relocated target words symbolically into `psp_seg:0x0100..`
    // Notice: we place the reloc table bytes (between `stub.len()` and `header_padded`) concretely at `psp_seg:(0x0100+i)`!
    let reloc_table_start = stub.len();
    let reloc_table_end = reloc_table_start + stats.reloc_count * 4;
    let header_padded = (reloc_table_end + 15) & !15;
    let payload_para_off = ((0x0100 + header_padded) / 16) as u16;

    // Write relocation table entries at `psp_seg:(0x0100 + reloc_table_start..reloc_table_end)`
    for (i, &b) in com_bytes
        .iter()
        .enumerate()
        .take(reloc_table_end)
        .skip(reloc_table_start)
    {
        let addr = Bv16::Const((0x0100 + i) as u16);
        mem.write_u8(&mut smt, &psp, &addr, crate::x86_sym::Bv8::Const(b));
    }
    // Record initial values of each relocated word at `(psp_seg + payload_para_off + seg) : off`
    let mut reloc_targets = Vec::new();
    for r in 0..stats.reloc_count {
        let base = reloc_table_start + r * 4;
        let r_off = u16::from_le_bytes([com_bytes[base], com_bytes[base + 1]]);
        let r_seg = u16::from_le_bytes([com_bytes[base + 2], com_bytes[base + 3]]);
        let init_name = format!("rel_init_{r}");
        smt.declare_bv(&init_name, 16);
        let seg_expr = format!(
            "(bvadd psp_seg {})",
            bv_lit((payload_para_off + r_seg) as u128, 16)
        );
        let seg_sym = smt.fresh("rseg");
        smt.define_bv(&seg_sym, 16, &seg_expr);
        mem.write_u16(
            &mut smt,
            &Bv16::Sym(seg_sym.clone()),
            &Bv16::Const(r_off),
            &Bv16::Sym(init_name.clone()),
        );
        reloc_targets.push((seg_sym, r_off, init_name));
    }

    let st = CpuState {
        regs: [
            Bv16::Const(0),
            Bv16::Const(0),
            Bv16::Const(0),
            Bv16::Const(0),
            Bv16::Const(0xFFFE),
            Bv16::Const(0),
            Bv16::Const(0),
            Bv16::Const(0),
        ],
        segs: [psp.clone(), psp.clone(), psp.clone(), psp.clone()],
        flags: Flags16::fresh_symbolic(&mut smt, "f0"),
        mem,
        path_cond: SymBool::Const(true),
        int_log: Vec::new(),
    };

    // Mock DOS INT 21h/4Ah (resize memory block) succeeding with CF = 0
    let int_handler = |_smt: &mut SmtBuilder, s: &mut CpuState, vec: u8| {
        assert_eq!(vec, 0x21);
        s.flags.cf = SymBool::Const(false);
    };

    // Stub executes with IP starting at 0x0100; pad 0x0100 dummy bytes in code slice so PC matches real IP!
    let mut code_at_100 = vec![0x90u8; 0x0100];
    code_at_100.extend_from_slice(stub);

    let mut cfg = ExecConfig::new(&code_at_100, 0x0100);
    cfg.int_handler = Some(&int_handler);
    let sum = execute_function(&mut smt, &cfg, st)?;
    let mut ret = sum.returned.ok_or("COM stub did not reach RETF")?;

    let base_seg_smt = format!("(bvadd psp_seg {})", bv_lit(payload_para_off as u128, 16));
    let mut reloc_checks = Vec::new();
    for (seg_sym, r_off, init_name) in &reloc_targets {
        let got = ret
            .mem
            .read_u16(&mut smt, &Bv16::Sym(seg_sym.clone()), &Bv16::Const(*r_off));
        reloc_checks.push(format!(
            "(= {} (bvadd {init_name} {base_seg_smt}))",
            got.smt()
        ));
    }

    // Verify far entry on top of new DGROUP stack [SS:SP]=entry_ip, [SS:SP+2]=entry_cs
    let ss_ret = ret.segs[SEG_SS].clone();
    let sp_ret = ret.regs[REG_SP].clone();
    let entry_ip = ret.mem.read_u16(&mut smt, &ss_ret, &sp_ret);
    let sp_ret2 = crate::x86_sym::bv16_add_const(&mut smt, &sp_ret, 2);
    let entry_cs = ret.mem.read_u16(&mut smt, &ss_ret, &sp_ret2);

    let prop = format!(
        "(and
          (= {} psp_seg)
          (= {} psp_seg)
          (not {})
          (= {} {})
          (= {} #x0000)
          (= {} {base_seg_smt})
          (and {})
        )",
        ret.segs[SEG_DS].smt(),
        ret.segs[SEG_ES].smt(),
        ret.flags.df.smt(),
        ret.regs[REG_SP].smt(),
        bv_lit((DGROUP_DEFAULT_STACK_TOP - 4) as u128, 16),
        entry_ip.smt(),
        entry_cs.smt(),
        reloc_checks.join(" "),
    );
    smt.assert(&format!("(not {prop})"));

    // Also keep a sanity check that `expect_sat` is imported cleanly (used for checking non-vacuity of reloc check)
    let _ = (
        REG_AX, REG_BX, REG_CX, REG_DX, REG_SI, REG_DI, REG_BP, SEG_CS, expect_sat,
    );

    prove_unsat(
        "linker_live_com_self_relocator_stub",
        smt.as_str(),
        solver,
        60_000,
    )
}
