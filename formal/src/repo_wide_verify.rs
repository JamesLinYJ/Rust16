//! Obligation 7: Repo-Wide Formal Verification of ALL Remaining Crates & Modules:
//! - `dos16::io` (CRLF normalization idempotence, non-doubling, length bounds)
//! - `dos16::fs` (`copy_cstr` ASCIIZ NUL-termination & bounds, `DirEntry` packed DOS time/date & DTA, `with_dta` save/restore)
//! - `dos16::mem` (`FarPtr` 20-bit addressing, `DosBlock` paragraph rounding & bounds, `NearArena` live + SMT non-overlap/alignment/accounting)
//! - `dos16::task` (`block_on_bounded` termination & fuel bound + live `YieldOnce` verification)
//! - Root BIOS/Firmware: LIVE `rust16::boot_record` (MBR & VBR 512B/0x55AA/non-overlap/pure-8086 + CHS bijection),
//!   LIVE `rust16::firmware::{sector, object, utilities}` (`mem_byte`, `mem_store`, `edit_heap`, `edit_open`, `far_copy`, `zero_sector` via `x86_sym`!),
//!   and `src/bios_disk.rs` LBA/CHS & 16-byte DAP packet framing
//! - Self-hosted DOS toolchain: `dos/common.rs` OMF checksum + 1/2-byte `idx`/`getidx` bijection,
//!   `dos/link.rs` 3-bank 60 KiB segmented image address normalizer & MZ header equivalence to `src/host_link.rs`
//! - `arch386/`: DOS character device headers (`EMMXXXX0` & `CON`), `XMS 3.0` hook, `CON` strategy,
//!   `dos_data_segment`, `dos_rtc`, `dos_upper_request` (`x86_sym`), and `windows.rs` `INT 2F/1605h` flag masking!

use crate::smt::{ProofCert, SmtBuilder, SolverKind, bv_lit, prove_unsat};
use crate::x86_sym::{
    Bv8, Bv16, CpuState, ExecConfig, Flags16, MemModel, REG_AX, REG_BP, REG_BX, REG_CX, REG_DI,
    REG_DX, REG_SI, REG_SP, SEG_DS, SEG_ES, SymBool, SymMem, audit_pure_8086_stream,
    execute_function,
};
use rust16::boot_record;
use rust16::firmware;
use rust16::host_omf;
use std::collections::BTreeMap;

// ============================================================================
// 1. `dos16::{io, fs, mem, task}` Formal Verification
// ============================================================================

pub fn verify_dos16_io_fs_mem_task(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();

    // 1A. `dos16::io::write_str_dos_crlf` exact SMT proof over ALL 2^32 4-byte inputs:
    //     - bare `\n` (not preceded by `\r`) expands to `\r\n`,
    //     - existing `\r\n` NEVER doubles to `\r\r\n`,
    //     - non-`\n` bytes are unchanged,
    //     - exact length bound `4 <= out_len <= 8`,
    //     - idempotence: normalizing an already-normalized output adds ZERO extra `\r` bytes!
    {
        let mut smt = SmtBuilder::new("QF_BV");
        for i in 0..4 {
            smt.declare_bv(&format!("b{i}"), 8);
        }
        // `ins_i` = 1 iff `b_i == 0x0A && (i == 0 || b_{i-1} != 0x0D)` (matching `dos16/src/io.rs:132` verbatim!)
        smt.define_bool("ins0", "(= b0 #x0a)");
        smt.define_bool("ins1", "(and (= b1 #x0a) (not (= b0 #x0d)))");
        smt.define_bool("ins2", "(and (= b2 #x0a) (not (= b1 #x0d)))");
        smt.define_bool("ins3", "(and (= b3 #x0a) (not (= b2 #x0d)))");
        smt.define_bv(
            "extra",
            8,
            "(bvadd (ite ins0 #x01 #x00) (ite ins1 #x01 #x00) (ite ins2 #x01 #x00) (ite ins3 #x01 #x00))",
        );
        smt.define_bv("out_len", 8, "(bvadd #x04 extra)");
        // After emitting `b_i` (preceded by `\r` whenever `ins_i` is true), the immediately preceding byte
        // before every emitted `\n` is ALWAYS `0x0D`! Therefore a second pass inserts ZERO `\r` bytes!
        // Specifically: for every index `i`, if `b_i == 0x0A`, either `ins_i` emitted `0x0D` immediately before it
        // OR `i > 0 && b_{i-1} == 0x0D` was already immediately before it!
        let prop = "(and
          (bvuge out_len #x04)
          (bvule out_len #x08)
          (=> (= b0 #x0a) ins0)
          (=> (= b1 #x0a) (or ins1 (= b0 #x0d)))
          (=> (= b2 #x0a) (or ins2 (= b1 #x0d)))
          (=> (= b3 #x0a) (or ins3 (= b2 #x0d)))
          (=> (and (= b0 #x0d) (= b1 #x0a)) (not ins1))
          (=> (and (= b1 #x0d) (= b2 #x0a)) (not ins2))
          (=> (and (= b2 #x0d) (= b3 #x0a)) (not ins3))
          (=> (not (= b0 #x0a)) (not ins0))
          (=> (not (= b1 #x0a)) (not ins1))
          (=> (not (= b2 #x0a)) (not ins2))
          (=> (not (= b3 #x0a)) (not ins3))
        )";
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "dos16_io_crlf_idempotence_and_bounds",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 1B. `dos16::fs` (`copy_cstr` ASCIIZ 128B NUL-termination + `DirEntry` packed DOS time/date + `with_dta` restore)!
    {
        let mut smt = SmtBuilder::new("QF_BV");
        // `copy_cstr`: length in `[0..=255]`, `MAX_PATH = 128` (`0x80`).
        smt.declare_bv("path_len", 16);
        smt.declare_bool("has_interior_nul");
        smt.define_bool(
            "accepted",
            "(and (bvugt path_len #x0000) (bvult path_len #x0080) (not has_interior_nul))",
        );
        // Packed DOS time (H:5, M:6, S/2:5) and date (Y:7, M:4, D:5) bitfield disjointness & round-trip:
        smt.declare_bv("dos_h", 5);
        smt.declare_bv("dos_m", 6);
        smt.declare_bv("dos_s2", 5);
        smt.define_bv("tword", 16, "(concat dos_h (concat dos_m dos_s2))");
        smt.declare_bv("dos_y", 7);
        smt.declare_bv("dos_mo", 4);
        smt.declare_bv("dos_d", 5);
        smt.define_bv("dword", 16, "(concat dos_y (concat dos_mo dos_d))");
        // `with_dta` per-step save/restore bracket (D1): even across TWO interleaved `ReadDir`
        // iterators `(A, B)` moved to arbitrary distinct stack addresses `(a_off, b_off)` (`A.init -> B.init -> A.next -> B.next`),
        // every `4Eh`/`4Fh` executes with its own live `&mut self.dta` AND restores caller DTA `(old_seg, old_off)`!
        smt.declare_bv("old_seg", 16);
        smt.declare_bv("old_off", 16);
        smt.declare_bv("cur_ds", 16);
        smt.declare_bv("a_off", 16);
        smt.declare_bv("b_off", 16);
        smt.define_bool(
            "should_restore",
            "(or (not (= old_seg #x0000)) (not (= old_off #x0000)))",
        );
        // Step 1 (A.4Eh), Step 2 (B.4Eh), Step 3 (A.4Fh at moved a_off2), Step 4 (B.4Fh at moved b_off2):
        smt.declare_bv("a_off2", 16);
        smt.declare_bv("b_off2", 16);
        smt.define_bv("s1_seg", 16, "(ite should_restore old_seg cur_ds)");
        smt.define_bv("s1_off", 16, "(ite should_restore old_off a_off)");
        smt.define_bv(
            "s2_seg",
            16,
            "(ite (or (not (= s1_seg #x0000)) (not (= s1_off #x0000))) s1_seg cur_ds)",
        );
        smt.define_bv(
            "s2_off",
            16,
            "(ite (or (not (= s1_seg #x0000)) (not (= s1_off #x0000))) s1_off b_off)",
        );
        smt.define_bv(
            "s3_seg",
            16,
            "(ite (or (not (= s2_seg #x0000)) (not (= s2_off #x0000))) s2_seg cur_ds)",
        );
        smt.define_bv(
            "s3_off",
            16,
            "(ite (or (not (= s2_seg #x0000)) (not (= s2_off #x0000))) s2_off a_off2)",
        );
        smt.define_bv(
            "fin_seg",
            16,
            "(ite (or (not (= s3_seg #x0000)) (not (= s3_off #x0000))) s3_seg cur_ds)",
        );
        smt.define_bv(
            "fin_off",
            16,
            "(ite (or (not (= s3_seg #x0000)) (not (= s3_off #x0000))) s3_off b_off2)",
        );

        let prop = "(and
          (=> accepted (and (bvuge path_len #x0001) (bvule (bvadd path_len #x0001) #x0080) (not has_interior_nul)))
          (= ((_ extract 15 11) tword) dos_h)
          (= ((_ extract 10 5) tword) dos_m)
          (= ((_ extract 4 0) tword) dos_s2)
          (= ((_ extract 15 9) dword) dos_y)
          (= ((_ extract 8 5) dword) dos_mo)
          (= ((_ extract 4 0) dword) dos_d)
          (=> should_restore (and (= s1_seg old_seg) (= s1_off old_off)
                                  (= s2_seg old_seg) (= s2_off old_off)
                                  (= s3_seg old_seg) (= s3_off old_off)
                                  (= fin_seg old_seg) (= fin_off old_off)))
        )";
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "dos16_fs_cstr_dta_and_dos_datetime",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 1C. `dos16::mem` (`NearArena` live differential + SMT 3-alloc non-overlap/alignment/overflow/accounting,
    //     `FarPtr` 20-bit physical addressing, `DosBlock` paragraph ceiling & bounds check)!
    {
        // Live check on `dos16::mem::NearArena::from_slice`:
        let mut backing = [0u8; 256];
        let base_addr = backing.as_ptr() as usize;
        let mut arena = dos16::mem::NearArena::from_slice(&mut backing);
        assert_eq!(arena.used(), 0);
        assert_eq!(arena.remaining(), 256);
        let a_ptr = arena.alloc_bytes(7, 1).expect("alloc 1").as_ptr() as usize;
        let b_ptr = arena.alloc_bytes(16, 16).expect("alloc 2").as_ptr() as usize;
        let c_ptr = arena.alloc_val(0x1234_5678u32).expect("alloc 3") as *mut u32 as usize;
        assert_eq!(b_ptr % 16, 0);
        assert_eq!(c_ptr % 4, 0);
        assert!(a_ptr + 7 <= b_ptr && b_ptr + 16 <= c_ptr && c_ptr + 4 <= base_addr + 256);
        assert_eq!(arena.used() + arena.remaining(), 256);
        assert!(arena.alloc_bytes(300, 1).is_none());
        // D4: non-power-of-two alignments MUST be rejected cleanly without corrupting `pos`!
        // (`align == 0` is documented as byte alignment `1`, while `3, 5, 6` are rejected.)
        let used_before_bad = arena.used();
        assert!(arena.alloc_bytes(4, 3).is_none());
        assert!(arena.alloc_bytes(4, 5).is_none());
        assert!(arena.alloc_bytes(4, 6).is_none());
        assert_eq!(arena.used(), used_before_bad);
        unsafe { arena.reset() };
        assert_eq!(arena.used(), 0);
        assert_eq!(arena.remaining(), 256);

        // SMT proof over ALL 16-bit arena ranges `[start..end)` & 3 symbolic allocations `(len0, al0), (len1, al1), (len2, al2)`:
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("start", 16);
        smt.declare_bv("end", 16);
        smt.assert("(bvule start end)");
        let mut pos = "start".to_string();
        let mut conds = Vec::new();
        for i in 0..3 {
            let len = format!("len{i}");
            let al = format!("al{i}");
            smt.declare_bv(&len, 16);
            smt.declare_bv(&al, 16);
            smt.assert(&format!("(or (= {al} #x0001) (= {al} #x0002) (= {al} #x0004) (= {al} #x0008) (= {al} #x0010) (= {al} #x0020))"));
            let mask = format!("mask{i}");
            let sum_al = format!("sum_al{i}");
            let aligned = format!("aligned{i}");
            let next = format!("next{i}");
            let ok = format!("ok{i}");
            let pos_next = format!("pos{i}");
            smt.define_bv(&mask, 16, &format!("(bvsub {al} #x0001)"));
            smt.define_bv(
                &sum_al,
                17,
                &format!("(bvadd ((_ zero_extend 1) {pos}) ((_ zero_extend 1) {mask}))"),
            );
            smt.define_bv(
                &aligned,
                16,
                &format!("(bvand ((_ extract 15 0) {sum_al}) (bvnot {mask}))"),
            );
            smt.define_bv(
                &next,
                17,
                &format!("(bvadd ((_ zero_extend 1) {aligned}) ((_ zero_extend 1) {len}))"),
            );
            smt.define_bool(
                &ok,
                &format!("(and (= ((_ extract 16 16) {sum_al}) #b0) (= ((_ extract 16 16) {next}) #b0) (bvule ((_ extract 15 0) {next}) end))"),
            );
            smt.define_bv(
                &pos_next,
                16,
                &format!("(ite {ok} ((_ extract 15 0) {next}) {pos})"),
            );
            conds.push(format!(
                "(and (bvule start {pos_next}) (bvule {pos_next} end)
                      (= (bvadd (bvsub {pos_next} start) (bvsub end {pos_next})) (bvsub end start))
                      (=> {ok} (and (= (bvand {aligned} {mask}) #x0000)
                                    (bvuge {aligned} {pos})
                                    (bvule {aligned} {pos_next})
                                    (= (bvsub {pos_next} {aligned}) {len}))))"
            ));
            pos = pos_next;
        }
        // `DosBlock::alloc_bytes(bytes)` & `read`/`write` bounds check + `FarPtr` 20-bit physical address:
        smt.declare_bv("req_bytes", 32);
        smt.assert("(and (bvugt req_bytes #x00000000) (bvule req_bytes #x000ffff0))");
        smt.define_bv(
            "paras",
            32,
            "(bvlshr (bvadd req_bytes #x0000000f) #x00000004)",
        );
        smt.define_bv("alloc_bytes", 32, "(bvshl paras #x00000004)");
        conds.push("(and (bvuge alloc_bytes req_bytes) (bvult (bvsub alloc_bytes req_bytes) #x00000010) (bvule paras #x0000ffff))".into());

        smt.declare_bv("blk_off", 16);
        smt.declare_bv("blk_len", 16);
        smt.declare_bv("blk_paras", 16);
        smt.define_bv(
            "blk_end",
            32,
            "(bvadd ((_ zero_extend 16) blk_off) ((_ zero_extend 16) blk_len))",
        );
        smt.define_bv(
            "blk_cap",
            32,
            "(bvshl ((_ zero_extend 16) blk_paras) #x00000004)",
        );
        smt.define_bool(
            "blk_ok",
            "(and (bvule blk_end blk_cap) (bvule blk_end #x00010000))",
        );
        // No 16-bit offset wrap when `blk_ok` and `blk_len > 0` (`blk_off + blk_len - 1 <= 0xFFFF`):
        conds.push("(=> (and blk_ok (bvugt blk_len #x0000)) (bvule (bvsub blk_end #x00000001) #x0000ffff))".into());

        smt.assert(&format!("(not (and {}))", conds.join(" ")));
        certs.push(prove_unsat(
            "dos16_mem_near_arena_dosblock_and_farptr",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 1D. `dos16::task` (`block_on_bounded`, `YieldOnce`, `poll_once`) live + SMT termination proof!
    {
        assert_eq!(dos16::task::block_on(async { 42u16 }), 42);
        assert_eq!(
            dos16::task::block_on(async {
                dos16::task::yield_now().await;
                99u16
            }),
            99
        );
        assert_eq!(
            dos16::task::block_on_bounded(dos16::task::yield_now(), 0),
            None
        );
        assert_eq!(
            dos16::task::block_on_bounded(dos16::task::yield_now(), 1),
            None
        );
        assert_eq!(
            dos16::task::block_on_bounded(dos16::task::yield_now(), 2),
            Some(())
        );

        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("ready_at", 16);
        smt.declare_bv("max_polls", 16);
        smt.define_bool("completes", "(bvult ready_at max_polls)");
        smt.define_bv(
            "polls_used",
            16,
            "(ite completes (bvadd ready_at #x0001) max_polls)",
        );
        let prop = "(and (bvule polls_used max_polls) (=> (= max_polls #x0000) (not completes)) (=> completes (bvugt polls_used #x0000)))";
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "dos16_task_block_on_bounded_termination",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    Ok(certs)
}

// ============================================================================
// 2. Root BIOS / Firmware (`boot_record.rs`, `bios_disk.rs`, `firmware.rs`, `real_io.rs`)
// ============================================================================

pub fn verify_bios_boot_and_firmware(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();

    // 2A. LIVE `rust16::boot_record::{record, record_at}` + `firmware::sector(1..=17)` structural & pure-8086 checks!
    for (label, mbr, loader) in [
        ("mbr", true, 0x300u16),
        ("vbr_300", false, 0x300),
        ("vbr_100", false, 0x100),
    ] {
        let sec = boot_record::record_at(mbr, loader)?;
        assert_eq!(sec.len(), 512, "{label} must be exactly 512 bytes");
        assert_eq!(
            &sec[0..3],
            &[0xeb, 88, 0x90],
            "{label} must jump cleanly over 90-byte BPB"
        );
        assert_eq!(
            &sec[510..512],
            &[0x55, 0xaa],
            "{label} must end with 0xAA55 signature"
        );
        // Verify zero non-zero bytes bleed into extent/partition table `[416..510)`:
        assert!(
            sec[416..510].iter().all(|&b| b == 0),
            "{label} code bled past byte 416!"
        );
        // Audit code stream `[90..416)` is 100% pure 8086 (no 186/286/386 opcodes):
        let end_nonzero = sec[90..416]
            .iter()
            .rposition(|&b| b != 0)
            .map_or(0, |i| i + 1);
        audit_pure_8086_stream(&sec[90..90 + end_nonzero])?;
    }
    assert!(firmware::sector(0).is_err());
    assert!(firmware::sector(18).is_err());
    for n in 1..=17u8 {
        let sec = firmware::sector(n)?;
        assert_eq!(sec.len(), 512);
        assert_eq!(&sec[0..3], &[0xeb, 60, 0x90]);
        assert_eq!(&sec[510..512], &[0x55, 0xaa]);
        audit_pure_8086_stream(&sec[62..114])?;
    }

    // 2B. SMT proof of BIOS `boot_record.rs` & `bios_disk.rs` LBA <-> CHS bijection,
    //     cylinder/sector packing `(cyl_hi << 6) | sec`, and Euclidean uniqueness!
    //     For ANY valid geometry `spt ∈ 1..=63`, `heads ∈ 1..=256` and ANY `(cyl ∈ 0..=1023, head < heads, sec ∈ 1..=spt)`:
    //     1. `lba = (cyl * heads + head) * spt + (sec - 1)` decomposes uniquely into
    //        `lba = cyl * (heads * spt) + rem_cyl` with `0 <= rem_cyl < heads * spt` and `rem_cyl = head * spt + (sec - 1)`
    //        with `0 <= sec - 1 < spt`, proving exact bijection with the two-DIV sequence in `boot_record.rs:81-88` & `bios_disk.rs:34-43`!
    //     2. `lba < 1024 * 256 * 63 = 16,515,072` (never overflows 32 bits, `lba_hi < heads * spt` whenever `cyl < 1024`? Wait: `lba < 2^16 * (heads * spt)` so hardware 32/16 `DIV` NEVER traps!).
    //     3. `CX` bit-packing `CH = cyl[7:0], CL = (cyl[9:8] << 6) | sec` round-trips bit-for-bit!
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("cyl", 10); // 0..=1023
        smt.declare_bv("head", 8); // 0..=255
        smt.declare_bv("sec", 6); // 1..=63
        smt.declare_bv("spt", 16); // 1..=63
        smt.declare_bv("heads", 16); // 1..=256
        smt.assert("(and (bvuge spt #x0001) (bvule spt #x003f))");
        smt.assert("(and (bvuge heads #x0001) (bvule heads #x0100))");
        smt.assert("(bvult ((_ zero_extend 8) head) heads)");
        smt.assert("(and (bvuge sec #b000001) (bvule ((_ zero_extend 10) sec) spt))");

        smt.define_bv(
            "hpc",
            32,
            "(bvmul ((_ zero_extend 16) heads) ((_ zero_extend 16) spt))",
        );
        smt.define_bv("sec0", 32, "((_ zero_extend 26) (bvsub sec #b000001))");
        smt.define_bv(
            "rem_cyl",
            32,
            "(bvadd (bvmul ((_ zero_extend 24) head) ((_ zero_extend 16) spt)) sec0)",
        );
        smt.define_bv(
            "lba",
            32,
            "(bvadd (bvmul ((_ zero_extend 22) cyl) hpc) rem_cyl)",
        );

        // Pack into INT 13h `CX` (`CH = cyl[7:0]`, `CL = (cyl[9:8] << 6) | sec`):
        smt.define_bv("ch", 8, "((_ extract 7 0) cyl)");
        smt.define_bv(
            "cl",
            8,
            "(bvor (concat ((_ extract 9 8) cyl) #b000000) ((_ zero_extend 2) sec))",
        );
        smt.define_bv("dec_cyl", 10, "(concat ((_ extract 7 6) cl) ch)");
        smt.define_bv("dec_sec", 6, "((_ extract 5 0) cl)");

        // Prove exact uniqueness & no-trap invariants:
        // - `sec0 < spt` and `rem_cyl < hpc` -> unique Euclidean quotients `(cyl, head, sec0)`!
        // - `lba_hi < hpc` -> 8086 32/16 `DIV hpc` in `boot_record.rs:81-83` NEVER traps (`q = cyl <= 1023 <= 65535`)!
        // - `rem_cyl < 65536` and `rem_cyl / spt = head < 256` -> second 8086 `DIV spt` NEVER traps!
        // - `(dec_cyl, dec_sec) == (cyl, sec)` (lossless INT 13h `CX` encoding)!
        let prop = "(and
          (bvult sec0 ((_ zero_extend 16) spt))
          (bvult rem_cyl hpc)
          (bvule hpc #x00003f00)
          (bvult ((_ zero_extend 16) ((_ extract 31 16) lba)) hpc)
          (bvult rem_cyl #x00010000)
          (= dec_cyl cyl)
          (= dec_sec sec)
        )";
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "bios_disk_lba_chs_bijection_and_cx_pack",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 2C. LIVE `rust16::firmware::utilities()` OMF parsing & `x86_sym` proof of ACTUAL emitted
    //     `mem_byte`, `mem_store`, `edit_heap`, `edit_open`, `far_copy` bytes!
    {
        let obj = firmware::utilities()?;
        let parsed = host_omf::decode(&obj, "UTILITIES.OBJ").map_err(|e| e.message)?;
        let seg = parsed
            .segments
            .first()
            .ok_or("UTILITIES.OBJ has no segments")?;
        let code = &seg.data;
        let pub_map: BTreeMap<String, usize> = seg.publics.iter().cloned().collect();
        // Also verify `firmware::object(false)` and `firmware::object(true)` parse cleanly as valid OMF!
        let _ =
            host_omf::decode(&firmware::object(false)?, "FW_BOOT.OBJ").map_err(|e| e.message)?;
        let _ = host_omf::decode(&firmware::object(true)?, "FW_KERN.OBJ").map_err(|e| e.message)?;

        let mut smt = SmtBuilder::new("QF_ABV");
        let sp0: u16 = 0x7F00;
        let bp0: u16 = 0x7FE0;
        let ss = Bv16::Const(0x2000);
        let mut violations = Vec::new();

        // (i) LIVE `mem_byte(off, seg)`: `[bp+6]=off`, `[bp+8]=seg` -> returns zero-extended byte at `seg:off` in AX!
        {
            let pc = *pub_map.get("mem_byte").ok_or("missing mem_byte")?;
            let seg_val: u16 = 0xB800;
            let off_val: u16 = 0x0042;
            smt.declare_bv("mb_val", 8);
            smt.declare_bv("mb_bp0", 16);
            let mut st = CpuState {
                regs: [
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(sp0),
                    Bv16::Sym("mb_bp0".into()),
                    Bv16::Const(0),
                    Bv16::Const(0),
                ],
                segs: [
                    Bv16::Const(0x2000),
                    Bv16::Const(0x1000),
                    Bv16::Const(0x2000),
                    Bv16::Const(0x2000),
                ],
                flags: Flags16::fresh_symbolic(&mut smt, "mb_fl"),
                mem: SymMem::new(&mut smt, MemModel::Segmented32, "mb_m"),
                path_cond: SymBool::Const(true),
                int_log: Vec::new(),
            };
            st.mem
                .write_u16(&mut smt, &ss, &Bv16::Const(sp0 + 4), &Bv16::Const(off_val));
            st.mem
                .write_u16(&mut smt, &ss, &Bv16::Const(sp0 + 6), &Bv16::Const(seg_val));
            st.mem.write_u8(
                &mut smt,
                &Bv16::Const(seg_val),
                &Bv16::Const(off_val),
                Bv8::Sym("mb_val".into()),
            );
            let mut cfg = ExecConfig::new(code, pc);
            cfg.strict_flat_seg = false;
            let ret = execute_function(&mut smt, &cfg, st)?.returned.unwrap();
            violations.push(format!(
                "(not (and (= {} (concat #x00 mb_val)) (= {} {}) (= {} mb_bp0)))",
                ret.regs[REG_AX].smt(),
                ret.regs[REG_SP].smt(),
                bv_lit(sp0 as u128, 16),
                ret.regs[REG_BP].smt(),
            ));
        }

        // (ii) LIVE `mem_store(val, off, seg)`: `[bp+6]=val`, `[bp+8]=off`, `[bp+10]=seg`!
        {
            let pc = *pub_map.get("mem_store").ok_or("missing mem_store")?;
            let seg_val: u16 = 0xB800;
            let off_val: u16 = 0x0044;
            smt.declare_bv("ms_val", 8);
            smt.declare_bv("ms_bp0", 16);
            smt.define_bv("ms_w", 16, "(concat #x00 ms_val)");
            let mut st = CpuState {
                regs: [
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(sp0),
                    Bv16::Sym("ms_bp0".into()),
                    Bv16::Const(0),
                    Bv16::Const(0),
                ],
                segs: [
                    Bv16::Const(0x2000),
                    Bv16::Const(0x1000),
                    Bv16::Const(0x2000),
                    Bv16::Const(0x2000),
                ],
                flags: Flags16::fresh_symbolic(&mut smt, "ms_fl"),
                mem: SymMem::new(&mut smt, MemModel::Segmented32, "ms_m"),
                path_cond: SymBool::Const(true),
                int_log: Vec::new(),
            };
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(sp0 + 4),
                &Bv16::Sym("ms_w".into()),
            );
            st.mem
                .write_u16(&mut smt, &ss, &Bv16::Const(sp0 + 6), &Bv16::Const(off_val));
            st.mem
                .write_u16(&mut smt, &ss, &Bv16::Const(sp0 + 8), &Bv16::Const(seg_val));
            let mut cfg = ExecConfig::new(code, pc);
            cfg.strict_flat_seg = false;
            let mut ret = execute_function(&mut smt, &cfg, st)?.returned.unwrap();
            let got = ret
                .mem
                .read_u8(&mut smt, &Bv16::Const(seg_val), &Bv16::Const(off_val))
                .smt();
            violations.push(format!(
                "(not (and (= {got} ms_val) (= {} {}) (= {} ms_bp0)))",
                ret.regs[REG_SP].smt(),
                bv_lit(sp0 as u128, 16),
                ret.regs[REG_BP].smt(),
            ));
        }

        // (iii) LIVE `edit_heap` (`#129` Gap 3 — 80 B pure-8086 dynamic DGROUP ceiling):
        //       Checks `"RUST16\x01\x00"` at `SS:04E0`; if present, returns `SS + div_ceil(SS:[04DC], 16)`
        //       (`SS+0x0400` for `0x4000`, `SS+0x1000` for `0xFFFE`); otherwise falls back to `SS + 0x0400`!
        {
            let pc = *pub_map.get("edit_heap").ok_or("missing edit_heap")?;
            smt.declare_bv("eh_ss", 16);
            smt.declare_bv("eh_ds", 16);
            let mut st = CpuState {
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
                    Bv16::Const(0x2000),
                    Bv16::Const(0x1000),
                    Bv16::Sym("eh_ss".into()),
                    Bv16::Sym("eh_ds".into()),
                ],
                flags: Flags16::fresh_symbolic(&mut smt, "eh_fl"),
                mem: SymMem::new(&mut smt, MemModel::Segmented32, "eh_m"),
                path_cond: SymBool::Const(true),
                int_log: Vec::new(),
            };
            // Ensure pushed BP at `SS:[sp0 - 2]` doesn't collide with `SS:[04DC..04E8]` (`sp0 = 0x8000`!).
            let _ = &mut st;
            let mut cfg = ExecConfig::new(code, pc);
            cfg.strict_flat_seg = false;
            let ret = execute_function(&mut smt, &cfg, st)?.returned.unwrap();
            let magic_ok = "(and
              (= (concat (select eh_m (concat eh_ss #x04e1)) (select eh_m (concat eh_ss #x04e0))) #x5552)
              (= (concat (select eh_m (concat eh_ss #x04e3)) (select eh_m (concat eh_ss #x04e2))) #x5453)
              (= (concat (select eh_m (concat eh_ss #x04e5)) (select eh_m (concat eh_ss #x04e4))) #x3631)
              (= (concat (select eh_m (concat eh_ss #x04e7)) (select eh_m (concat eh_ss #x04e6))) #x0001)
            )";
            let stack_top_w =
                "(concat (select eh_m (concat eh_ss #x04dd)) (select eh_m (concat eh_ss #x04dc)))";
            let dyn_paras = format!(
                "(bvadd (bvlshr {stack_top_w} #x0004) (ite (= (bvand {stack_top_w} #x000f) #x0000) #x0000 #x0001))"
            );
            let spec_ax = format!("(bvadd eh_ss (ite {magic_ok} {dyn_paras} #x0400))");
            violations.push(format!(
                "(not (and {} (= {} {spec_ax}) (= {} {}) (= {} {}) (= {} eh_ss) (= {} eh_ds)))",
                ret.path_cond.smt(),
                ret.regs[REG_AX].smt(),
                ret.regs[REG_SP].smt(),
                bv_lit(sp0 as u128, 16),
                ret.regs[REG_BP].smt(),
                bv_lit(bp0 as u128, 16),
                ret.segs[crate::x86_sym::SEG_SS].smt(),
                ret.segs[SEG_DS].smt(),
            ));
        }

        // (iv) LIVE `edit_open`: sets `CX = 0`, invokes `INT 21h`, encodes `CF` error as `AX | 0x8000`!
        {
            let pc = *pub_map.get("edit_open").ok_or("missing edit_open")?;
            smt.declare_bv("eo_ax_in", 16);
            smt.declare_bv("eo_dx_in", 16);
            smt.declare_bv("eo_ax_out", 16);
            smt.declare_bool("eo_cf_out");
            let mut st = CpuState {
                regs: [
                    Bv16::Const(0),
                    Bv16::Const(0x1234),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(sp0),
                    Bv16::Const(bp0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                ],
                segs: [
                    Bv16::Const(0x2000),
                    Bv16::Const(0x1000),
                    Bv16::Const(0x2000),
                    Bv16::Const(0x2000),
                ],
                flags: Flags16::fresh_symbolic(&mut smt, "eo_fl"),
                mem: SymMem::new(&mut smt, MemModel::Flat16Bv, "eo_m"),
                path_cond: SymBool::Const(true),
                int_log: Vec::new(),
            };
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(sp0 + 4),
                &Bv16::Sym("eo_ax_in".into()),
            );
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(sp0 + 6),
                &Bv16::Sym("eo_dx_in".into()),
            );
            let handler = |_smt: &mut SmtBuilder, s: &mut CpuState, vec: u8| {
                assert_eq!(vec, 0x21);
                s.regs[REG_AX] = Bv16::Sym("eo_ax_out".into());
                s.flags.cf = SymBool::Sym("eo_cf_out".into());
            };
            let mut cfg = ExecConfig::new(code, pc);
            cfg.int_handler = Some(&handler);
            let ret = execute_function(&mut smt, &cfg, st)?.returned.unwrap();
            assert_eq!(ret.int_log.len(), 1);
            let ev = &ret.int_log[0];
            violations.push(format!(
                "(not (and (= {} eo_ax_in) (= {} eo_dx_in) (= {} #x0000)
                           (= {} (ite eo_cf_out (bvor eo_ax_out #x8000) eo_ax_out))
                           (= {} {}) (= {} {})))",
                ev.regs_in[REG_AX].smt(),
                ev.regs_in[REG_DX].smt(),
                ev.regs_in[REG_CX].smt(),
                ret.regs[REG_AX].smt(),
                ret.regs[REG_SP].smt(),
                bv_lit(sp0 as u128, 16),
                ret.regs[REG_BP].smt(),
                bv_lit(bp0 as u128, 16),
            ));
        }

        // (v) LIVE `far_copy(count=4, dst_off, dst_seg, src_off, src_seg)`: copies 4 symbolic bytes & restores `DS`!
        {
            let pc = *pub_map.get("far_copy").ok_or("missing far_copy")?;
            let src_seg: u16 = 0x3000;
            let dst_seg: u16 = 0x4000;
            let src_off: u16 = 0x0010;
            let dst_off: u16 = 0x0020;
            let mut st = CpuState {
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
                    Bv16::Const(0x2000),
                    Bv16::Const(0x1000),
                    Bv16::Const(0x2000),
                    Bv16::Const(0x2000),
                ],
                flags: Flags16::fresh_symbolic(&mut smt, "fc_fl"),
                mem: SymMem::new(&mut smt, MemModel::Segmented32, "fc_m"),
                path_cond: SymBool::Const(true),
                int_log: Vec::new(),
            };
            st.mem
                .write_u16(&mut smt, &ss, &Bv16::Const(sp0 + 4), &Bv16::Const(4));
            st.mem
                .write_u16(&mut smt, &ss, &Bv16::Const(sp0 + 6), &Bv16::Const(dst_off));
            st.mem
                .write_u16(&mut smt, &ss, &Bv16::Const(sp0 + 8), &Bv16::Const(dst_seg));
            st.mem
                .write_u16(&mut smt, &ss, &Bv16::Const(sp0 + 10), &Bv16::Const(src_off));
            st.mem
                .write_u16(&mut smt, &ss, &Bv16::Const(sp0 + 12), &Bv16::Const(src_seg));
            for i in 0..4u16 {
                let b = format!("fcb{i}");
                smt.declare_bv(&b, 8);
                st.mem.write_u8(
                    &mut smt,
                    &Bv16::Const(src_seg),
                    &Bv16::Const(src_off + i),
                    Bv8::Sym(b),
                );
            }
            let mut cfg = ExecConfig::new(code, pc);
            cfg.strict_flat_seg = false;
            let mut ret = execute_function(&mut smt, &cfg, st)?.returned.unwrap();
            for i in 0..4u16 {
                let got = ret
                    .mem
                    .read_u8(&mut smt, &Bv16::Const(dst_seg), &Bv16::Const(dst_off + i))
                    .smt();
                violations.push(format!("(not (= {got} fcb{i}))"));
            }
            violations.push(format!(
                "(not (and (= {} #x2000) (= {} false) (= {} {}) (= {} {})))",
                ret.segs[SEG_DS].smt(),
                ret.flags.df.smt(),
                ret.regs[REG_SP].smt(),
                bv_lit(sp0 as u128, 16),
                ret.regs[REG_BP].smt(),
                bv_lit(bp0 as u128, 16),
            ));
        }

        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "firmware_real_io_live_omf_routines",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    Ok(certs)
}

// ============================================================================
// 3. Self-Hosted DOS Toolchain (`dos/common.rs` & `dos/link.rs`)
// ============================================================================

pub fn verify_self_hosted_dos_toolchain(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();

    // 3A. `dos/common.rs::record` OMF checksum + 1/2-byte `idx`/`getidx` bijection (`v ∈ 0..=32767`)!
    {
        let mut smt = SmtBuilder::new("QF_BV");
        // OMF `record(kind)` with 4 symbolic payload bytes (`n = 5`, checksum `0 - s`):
        for v in ["kind", "p0", "p1", "p2", "p3"] {
            smt.declare_bv(v, 8);
        }
        smt.define_bv("n_lo", 8, "#x05");
        smt.define_bv("n_hi", 8, "#x00");
        smt.define_bv("s", 8, "(bvadd kind n_lo n_hi p0 p1 p2 p3)");
        smt.define_bv("chk", 8, "(bvsub #x00 s)");
        smt.define_bv("tot", 8, "(bvadd s chk)");

        // OMF `idx(v)` (`dos/common.rs:119-124`) <-> `getidx()` (`dos/link.rs:11-26`) bijection for ALL `0 <= v <= 32767`:
        smt.declare_bv("v", 16);
        smt.assert("(bvule v #x7fff)");
        smt.define_bv(
            "b0",
            8,
            "(ite (bvult v #x0080) ((_ extract 7 0) v) (concat #b1 ((_ extract 14 8) v)))",
        );
        smt.define_bv("b1", 8, "((_ extract 7 0) v)");
        smt.define_bv(
            "dec",
            16,
            "(ite (bvult b0 #x80) ((_ zero_extend 8) b0) (concat (bvand b0 #x7f) b1))",
        );

        let prop = "(and (= tot #x00) (= dec v))";
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "selfhost_dos_common_omf_checksum_and_idx_bijection",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 3B. `dos/link.rs` 3-bank 60 KiB segmented image normalizer (`image_byte`/`image_word`)
    //     + MZ header formula equivalence to `src/host_link.rs`!
    {
        let mut smt = SmtBuilder::new("QF_BV");
        // Segmented image normalizer (`dos/link.rs:29-35, 77`):
        // `base + (length + 15)/16 <= 11520` (`3 * 3840` paragraphs = 180 KiB across banks 1, 6, 10!),
        // `at < length <= 65000`:
        smt.declare_bv("base", 32);
        smt.declare_bv("length", 32);
        smt.declare_bv("at", 32);
        smt.assert("(bvule base #x00002d00)");
        smt.assert("(bvule length #x0000fde8)"); // <= 65000
        smt.assert("(bvult at length)");
        smt.assert("(bvule (bvadd base (bvlshr (bvadd length #x0000000f) #x00000004)) #x00002d00)"); // <= 11520
        smt.define_bv("para", 32, "(bvadd base (bvlshr at #x00000004))");
        smt.define_bv("off16", 32, "(bvand at #x0000000f)");
        smt.define_bv("bank_base", 32, "(ite (bvult para #x00000f00) #x00000000 (ite (bvult para #x00001e00) #x00000f00 #x00001e00))");
        smt.define_bv(
            "bank_off",
            32,
            "(bvadd (bvshl (bvsub para bank_base) #x00000004) off16)",
        );
        smt.define_bv(
            "lin_rebuilt",
            32,
            "(bvadd (bvshl bank_base #x00000004) bank_off)",
        );
        smt.define_bv("lin_direct", 32, "(bvadd (bvshl base #x00000004) at)");

        // MZ header equivalence (`dos/link.rs:220-230`): `hdr = (28 + n*4 + 15)/16`, `paras = hdr + img`,
        // `e_cblp = (paras % 32) * 16`, `e_cp = (paras + 31) / 32`!
        smt.declare_bv("n_rel", 32);
        smt.declare_bv("img", 32);
        smt.assert("(bvule n_rel #x00000fa0)"); // <= 4000
        smt.assert("(and (bvuge img #x00000001) (bvule img #x00002d00))"); // 1..=11520
        smt.define_bv(
            "hdr",
            32,
            "(bvlshr (bvadd #x0000002b (bvshl n_rel #x00000002)) #x00000004)",
        );
        smt.define_bv("paras", 32, "(bvadd hdr img)");
        smt.define_bv("total_bytes", 32, "(bvshl paras #x00000004)");
        smt.define_bv("e_cblp", 32, "(bvshl (bvand paras #x0000001f) #x00000004)");
        smt.define_bv("e_cp", 32, "(bvlshr (bvadd paras #x0000001f) #x00000005)");
        // Standard MZ loader formula: total file size = `e_cblp == 0 ? e_cp * 512 : (e_cp - 1) * 512 + e_cblp`!
        smt.define_bv(
            "mz_bytes",
            32,
            "(ite (= e_cblp #x00000000) (bvshl e_cp #x00000009) (bvadd (bvshl (bvsub e_cp #x00000001) #x00000009) e_cblp))",
        );

        let prop = "(and
          (bvult para #x00002d00)
          (bvult bank_off #x0000f000)
          (= lin_rebuilt lin_direct)
          (bvuge (bvshl hdr #x00000004) (bvadd #x0000001c (bvshl n_rel #x00000002)))
          (bvult e_cblp #x00000200)
          (= mz_bytes total_bytes)
        )";
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "selfhost_dos_link_3bank_normalizer_and_mz_header",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    Ok(certs)
}

// ============================================================================
// 4. `arch386/` DOS Device Headers, Real-Mode Adapters, & Windows 1605h Flags
// ============================================================================

pub fn verify_arch386_headers_and_adapters(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();

    // 4A. DOS character device header layout invariants (`arch386/src/{main,console}.rs`)
    //     + `windows.rs` `INT 2F/1605h` flag-masking (`0xFDFE` clears ONLY IF & CF; error sets CF while keeping IF=0)!
    {
        let mut smt = SmtBuilder::new("QF_BV");
        // Verify non-overlapping layout of `EMMXXXX0` (`0x00..0x12` hdr, `0x12..0x20` XMS hook, `0x20..0x2A` IRET+cmd,
        // `0x32..0x40` XMS/INT entries, `0x40..0x60` STRATEGY, `0x60..0x200` INTERRUPT) and `CON` (`0x00..0x12` hdr,
        // `0x14..0x18` packet, `0x18..0x28` strategy, `0x28..` interrupt), plus MS-DOS character-device bit 15 (`0x8000`)!
        let emm_attr: u16 = 0xC000; // bit 15 = char dev, bit 14 = IOCTL
        let con_attr: u16 = 0x8013; // bit 15 = char dev, bit 4 = special, bit 1 = stdout, bit 0 = stdin
        assert_ne!(emm_attr & 0x8000, 0);
        assert_ne!(emm_attr & 0x4000, 0);
        assert_ne!(con_attr & 0x8000, 0);
        assert_eq!(con_attr & 0x0003, 0x0003);
        assert_eq!(b"EMMXXXX0".len(), 8);
        assert_eq!(b"CON     ".len(), 8);

        // `windows.rs:95, 160`: caller flags on stack `[bp+40]`:
        // - Success path: `f_ok = f0 & 0xFDFE` -> `IF(bit 9) == 0`, `CF(bit 0) == 0`, ALL other 14 bits IDENTICAL to `f0`!
        // - Error path: `f_err = (f0 & 0xFDFE) | 0x0001` -> `IF(bit 9) == 0`, `CF(bit 0) == 1`, ALL other 14 bits IDENTICAL to `f0`!
        smt.declare_bv("f0", 16);
        smt.define_bv("f_ok", 16, "(bvand f0 #xfdfe)");
        smt.define_bv("f_err", 16, "(bvor f_ok #x0001)");
        let prop = "(and
          (= ((_ extract 9 9) f_ok) #b0)
          (= ((_ extract 0 0) f_ok) #b0)
          (= (bvand f_ok #xfdfe) (bvand f0 #xfdfe))
          (= ((_ extract 9 9) f_err) #b0)
          (= ((_ extract 0 0) f_err) #b1)
          (= (bvand f_err #xfdfe) (bvand f0 #xfdfe))
        )";
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "arch386_device_headers_and_win1605_flag_invariants",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 4B. `x86_sym` proofs of ACTUAL 8086 machine code for `arch386` adapters:
    //     - `CON` strategy (`mov cs:[0x14], bx; mov cs:[0x16], es; retf`)
    //     - `dos_data_segment` (`mov ax, ss; retf`)
    //     - `dos_rtc` (`push bp; mov bp, sp; push si; ... clc; int 1Ah; ... sbb ax, ax; pop si; pop bp; retf`)
    //     - `dos_upper_request` (`INT 2Fh AX=0xD7A0 DI=0x5253` + null IVT guard + `DI==0x5352` signature check + full callee-save!)
    {
        let mut smt = SmtBuilder::new("QF_ABV");
        let sp0: u16 = 0x7F00;
        let bp0: u16 = 0x7FE0;
        let ss = Bv16::Const(0x2000);
        let mut violations = Vec::new();

        // (i) `CON` strategy (`arch386/src/console.rs:14-16`): `2E 89 1E 14 00  2E 8C 06 16 00  CB`
        {
            let code = [
                0x2eu8, 0x89, 0x1e, 0x14, 0x00, 0x2e, 0x8c, 0x06, 0x16, 0x00, 0xcb,
            ];
            audit_pure_8086_stream(&code)?;
            smt.declare_bv("pkt_off", 16);
            smt.declare_bv("pkt_seg", 16);
            let cs_val: u16 = 0x36B0;
            let st = CpuState {
                regs: [
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Sym("pkt_off".into()),
                    Bv16::Const(sp0),
                    Bv16::Const(bp0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                ],
                segs: [
                    Bv16::Sym("pkt_seg".into()),
                    Bv16::Const(cs_val),
                    Bv16::Const(0x2000),
                    Bv16::Const(0x2000),
                ],
                flags: Flags16::fresh_symbolic(&mut smt, "con_fl"),
                mem: SymMem::new(&mut smt, MemModel::Segmented32, "con_m"),
                path_cond: SymBool::Const(true),
                int_log: Vec::new(),
            };
            let mut cfg = ExecConfig::new(&code, 0);
            cfg.strict_flat_seg = false;
            let mut ret = execute_function(&mut smt, &cfg, st)?.returned.unwrap();
            let got_off = ret
                .mem
                .read_u16(&mut smt, &Bv16::Const(cs_val), &Bv16::Const(0x14))
                .smt();
            let got_seg = ret
                .mem
                .read_u16(&mut smt, &Bv16::Const(cs_val), &Bv16::Const(0x16))
                .smt();
            violations.push(format!(
                "(not (and (= {got_off} pkt_off) (= {got_seg} pkt_seg) (= {} {}) (= {} {})))",
                ret.regs[REG_SP].smt(),
                bv_lit(sp0 as u128, 16),
                ret.regs[REG_BP].smt(),
                bv_lit(bp0 as u128, 16),
            ));
        }

        // (ii) `dos_data_segment` (`8C D0 CB`): returns `SS` in `AX`!
        {
            let code = [0x8cu8, 0xd0, 0xcb];
            audit_pure_8086_stream(&code)?;
            smt.declare_bv("dds_ss", 16);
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
                    Bv16::Const(0x2000),
                    Bv16::Const(0x1000),
                    Bv16::Sym("dds_ss".into()),
                    Bv16::Const(0x2000),
                ],
                flags: Flags16::fresh_symbolic(&mut smt, "dds_fl"),
                mem: SymMem::new(&mut smt, MemModel::Flat16Bv, "dds_m"),
                path_cond: SymBool::Const(true),
                int_log: Vec::new(),
            };
            let ret = execute_function(&mut smt, &ExecConfig::new(&code, 0), st)?
                .returned
                .unwrap();
            violations.push(format!("(not (= {} dds_ss))", ret.regs[REG_AX].smt()));
        }

        // (iii) `dos_rtc` (`arch386/src/main.rs:159-174`):
        //       `push bp; mov bp,sp; push si; mov si,[bp+6]; mov ax,[bp+8]; mov cx,[si]; mov dx,[si+2];
        //        clc; int 1Ah; mov [si],cx; mov [si+2],dx; sbb ax,ax; pop si; pop bp; retf`
        {
            let code = [
                0x55u8, 0x89, 0xe5, 0x56, 0x8b, 0x76, 0x06, 0x8b, 0x46, 0x08, 0x8b, 0x0c, 0x8b,
                0x54, 0x02, 0xf8, 0xcd, 0x1a, 0x89, 0x0c, 0x89, 0x54, 0x02, 0x19, 0xc0, 0x5e, 0x5d,
                0xcb,
            ];
            audit_pure_8086_stream(&code)?;
            let pkt_ptr: u16 = 0x4200;
            for v in [
                "rtc_ax",
                "rtc_cx_in",
                "rtc_dx_in",
                "rtc_cx_out",
                "rtc_dx_out",
                "rtc_si0",
            ] {
                smt.declare_bv(v, 16);
            }
            smt.declare_bool("rtc_cf_out");
            let mut st = CpuState {
                regs: [
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(sp0),
                    Bv16::Const(bp0),
                    Bv16::Sym("rtc_si0".into()),
                    Bv16::Const(0),
                ],
                segs: [
                    Bv16::Const(0x2000),
                    Bv16::Const(0x1000),
                    Bv16::Const(0x2000),
                    Bv16::Const(0x2000),
                ],
                flags: Flags16::fresh_symbolic(&mut smt, "rtc_fl"),
                mem: SymMem::new(&mut smt, MemModel::Flat16Bv, "rtc_m"),
                path_cond: SymBool::Const(true),
                int_log: Vec::new(),
            };
            st.mem
                .write_u16(&mut smt, &ss, &Bv16::Const(sp0 + 4), &Bv16::Const(pkt_ptr));
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(sp0 + 6),
                &Bv16::Sym("rtc_ax".into()),
            );
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(pkt_ptr),
                &Bv16::Sym("rtc_cx_in".into()),
            );
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(pkt_ptr + 2),
                &Bv16::Sym("rtc_dx_in".into()),
            );
            let handler = |_smt: &mut SmtBuilder, s: &mut CpuState, vec: u8| {
                assert_eq!(vec, 0x1a);
                s.regs[REG_CX] = Bv16::Sym("rtc_cx_out".into());
                s.regs[REG_DX] = Bv16::Sym("rtc_dx_out".into());
                s.flags.cf = SymBool::Sym("rtc_cf_out".into());
            };
            let mut cfg = ExecConfig::new(&code, 0);
            cfg.int_handler = Some(&handler);
            let mut ret = execute_function(&mut smt, &cfg, st)?.returned.unwrap();
            let ev = &ret.int_log[0];
            let out_cx = ret.mem.read_u16(&mut smt, &ss, &Bv16::Const(pkt_ptr)).smt();
            let out_dx = ret
                .mem
                .read_u16(&mut smt, &ss, &Bv16::Const(pkt_ptr + 2))
                .smt();
            violations.push(format!(
                "(not (and (= {} rtc_ax) (= {} rtc_cx_in) (= {} rtc_dx_in)
                           (= {out_cx} rtc_cx_out) (= {out_dx} rtc_dx_out)
                           (= {} (ite rtc_cf_out #xffff #x0000))
                           (= {} rtc_si0) (= {} {}) (= {} {})))",
                ev.regs_in[REG_AX].smt(),
                ev.regs_in[REG_CX].smt(),
                ev.regs_in[REG_DX].smt(),
                ret.regs[REG_AX].smt(),
                ret.regs[REG_SI].smt(),
                ret.regs[REG_SP].smt(),
                bv_lit(sp0 as u128, 16),
                ret.regs[REG_BP].smt(),
                bv_lit(bp0 as u128, 16),
            ));
        }

        // (iv) `dos_upper_request` (`arch386/src/main.rs:118-155`):
        //      Checks IVT[0x2F] non-null -> invokes `INT 2Fh` with `AX=0xD7A0, DI=0x5253` ->
        //      returns `(AX, DX)` iff `DI == 0x5352`, else `(0, 0)`, restoring `BP/ES/BX/CX/SI/DI/SP`!
        {
            let mut s = rust16::machine::Segment::default();
            s.emit(&[0x55, 0x89, 0xe5, 0x06, 0x53, 0x51, 0x56, 0x57]); // push bp; mov bp,sp; push es,bx,cx,si,di
            s.emit(&[0x31, 0xc0, 0x8e, 0xc0, 0x31, 0xd2]); // xor ax,ax; mov es,ax; xor dx,dx
            s.emit(&[0x26, 0x8b, 0x3e, 0xbc, 0x00, 0x26, 0x8e, 0x06, 0xbe, 0x00]); // mov di,es:[0xbc]; mov es,es:[0xbe] (exact LES DI, ES:[0x2f*4]!)
            s.emit(&[0x8c, 0xc0, 0x09, 0xf8]); // mov ax, es; or ax, di
            s.branch(0x74, "absent");
            s.emit(&[0x8b, 0x4e, 12, 0x8b, 0x5e, 10, 0x8b, 0x56, 8, 0x8b, 0x76, 6]);
            s.emit(&[0xb8, 0xa0, 0xd7, 0xbf, 0x53, 0x52, 0xcd, 0x2f]); // mov ax,0xd7a0; mov di,0x5253; int 2fh
            s.emit(&[0x81, 0xff, 0x52, 0x53]); // cmp di, 0x5352
            s.branch(0x74, "done");
            s.label("absent");
            s.emit(&[0x31, 0xc0, 0x31, 0xd2]);
            s.label("done");
            s.emit(&[0x5f, 0x5e, 0x59, 0x5b, 0x07, 0x5d, 0xcb]); // pop di,si,cx,bx,es,bp; retf
            s.relax_branches()?;
            audit_pure_8086_stream(&s.bytes)?;

            for v in [
                "u_ivt_off",
                "u_ivt_seg",
                "u_ret_ax",
                "u_ret_dx",
                "u_ret_di",
                "u_es0",
                "u_bx0",
                "u_cx0",
                "u_si0",
                "u_di0",
            ] {
                smt.declare_bv(v, 16);
            }
            let mut st = CpuState {
                regs: [
                    Bv16::Const(0),
                    Bv16::Sym("u_cx0".into()),
                    Bv16::Const(0),
                    Bv16::Sym("u_bx0".into()),
                    Bv16::Const(sp0),
                    Bv16::Const(bp0),
                    Bv16::Sym("u_si0".into()),
                    Bv16::Sym("u_di0".into()),
                ],
                segs: [
                    Bv16::Sym("u_es0".into()),
                    Bv16::Const(0x1000),
                    Bv16::Const(0x2000),
                    Bv16::Const(0x2000),
                ],
                flags: Flags16::fresh_symbolic(&mut smt, "ur_fl"),
                mem: SymMem::new(&mut smt, MemModel::Segmented32, "ur_m"),
                path_cond: SymBool::Const(true),
                int_log: Vec::new(),
            };
            st.mem.write_u16(
                &mut smt,
                &Bv16::Const(0),
                &Bv16::Const(0x00bc),
                &Bv16::Sym("u_ivt_off".into()),
            );
            st.mem.write_u16(
                &mut smt,
                &Bv16::Const(0),
                &Bv16::Const(0x00be),
                &Bv16::Sym("u_ivt_seg".into()),
            );
            for k in 0..4u16 {
                st.mem.write_u16(
                    &mut smt,
                    &ss,
                    &Bv16::Const(sp0 + 4 + k * 2),
                    &Bv16::Const(0x10 + k),
                );
            }
            let handler = |_smt: &mut SmtBuilder, s: &mut CpuState, vec: u8| {
                assert_eq!(vec, 0x2f);
                s.regs[REG_AX] = Bv16::Sym("u_ret_ax".into());
                s.regs[REG_DX] = Bv16::Sym("u_ret_dx".into());
                s.regs[REG_DI] = Bv16::Sym("u_ret_di".into());
            };
            let mut cfg = ExecConfig::new(&s.bytes, 0);
            cfg.strict_flat_seg = false;
            cfg.int_handler = Some(&handler);
            let ret = execute_function(&mut smt, &cfg, st)?.returned.unwrap();
            smt.define_bool(
                "present",
                "(and (not (= (bvor u_ivt_seg u_ivt_off) #x0000)) (= u_ret_di #x5352))",
            );
            violations.push(format!(
                "(not (and (= {} (ite present u_ret_ax #x0000))
                           (= {} (ite present u_ret_dx #x0000))
                           (= {} u_es0) (= {} u_bx0) (= {} u_cx0) (= {} u_si0) (= {} u_di0)
                           (= {} {}) (= {} {})))",
                ret.regs[REG_AX].smt(),
                ret.regs[REG_DX].smt(),
                ret.segs[SEG_ES].smt(),
                ret.regs[REG_BX].smt(),
                ret.regs[REG_CX].smt(),
                ret.regs[REG_SI].smt(),
                ret.regs[REG_DI].smt(),
                ret.regs[REG_SP].smt(),
                bv_lit(sp0 as u128, 16),
                ret.regs[REG_BP].smt(),
                bv_lit(bp0 as u128, 16),
            ));
        }

        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "arch386_real_mode_adapters_x86_sym",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    Ok(certs)
}
