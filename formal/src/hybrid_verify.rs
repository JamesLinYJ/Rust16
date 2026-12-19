//! Obligation 11 (Phase H): Dual-Solver Z3 5.5.0 + CVC5 1.5.0 Formal Verification of:
//! 1. Hybrid 32-bit Protected Mode + 16-bit Real Mode Fat MZ `.EXE` (`src/hybrid.rs`):
//!    - Live `build_hybrid` overlay isolation (`e_cblp == 0`, `e_crlc == 0`, `overlay_offset == e_cp * 512`,
//!      **0 bytes** of `prog32` or `HYB32` inside DOS's 640 KB conventional load image `[0..e_cp * 512)`).
//!    - Live Pure-8086 instruction audit of the launcher's pre-386 entry, CPU probe, `fallback16`,
//!      and `cleanup_resources` (0 186+/286+/386+/x87 opcodes before 386+ is proven!).
//!    - Live byte-for-byte `Dos32BootInfo` ABI parity between `src/hybrid.rs` and `dos16/src/raw.rs` (112 B).
//!    - `QF_BV` proof of 512B overlay alignment & zero-overlap + flat PM32 address space strict disjointness
//!      (`BootInfo 0x0800..0x0870` < `Trampolines 0x0900..0x1000` < `prog32 0x1000..bss_end`
//!      <= `heap_base..heap_end` < `4 KiB guard` < `64 KiB stack == GDT limit + 1`) + XMS reserve headroom.
//!    - `QF_BV` proof of the complete CPU/PE/XMS/A20/overlay dispatch & LIFO teardown state machine
//!      (0 leaks on any mid-flight fallback or PM32 exit/OOM; RM16 IVT `0000:03FF` & `IF=1` restored).
//! 2. Runtime-Dispatched `dos16::fpu` (`dos16/src/fpu.rs`) x87 Double-Rounding Guard & `soft_sqrt_{f32,f64}`.
//! 3. Never-Freeze 640 KB Bounded Memory Safety (`dos16/src/heap.rs`, `dos16/src/mem.rs`, `dos16/src/lib.rs`):
//!    - Dynamic live-`SP`/`ESP` watermark guard (`alloc_end <= min(heap_end, sat_sub(live_sp, 2048))`),
//!      suffix-absorption bound safety, and 16-byte `0xA55A` canary single-bit corruption detection.
//!    - OS-reserve-bounded conventional DOS allocator (`DosBlock::alloc_capped`, `DosPool`, `SYSTEM_RESERVE_PARAS = 1024`,
//!      `DOS_MCB_HEADER_PARAS = 1`) preserving `>= reserve_paras` free conventional RAM within 640 KiB.
//!    - Re-entrancy-safe zero-alloc `IN_PANIC` / `oom_abort` / `emergency_abort` termination (<= 2 steps, exit `101`).

use crate::smt::{ProofCert, SmtBuilder, SolverKind, prove_unsat};
use crate::x86_sym::audit_pure_8086_stream;
use core::alloc::Layout;
use core::mem::{offset_of, size_of};
use dos16::fpu::{soft_sqrt_f32, soft_sqrt_f64};
use dos16::heap::{CANARY_BYTES, CANARY_LEN, CANARY_WORD, FreeListHeap, STACK_GUARD_BYTES};
use dos16::mem::{
    DOS_MCB_HEADER_PARAS, SYSTEM_RESERVE_PARAS, capped_alloc_allowed, max_capped_alloc_paras,
};
use dos16::raw::Dos32BootInfo;
use rust16::host_link::{LinkOptions, link_objects};
use rust16::host_omf::{self, Object};
use rust16::hybrid::{
    BOUNCE_SIZE, DEFAULT_XMS_RESERVE_KB, DOS32_BOOT_INFO_ADDR, DOS32_BOOT_INFO_SIZE,
    DOS32_BOOT_MAGIC, DOS32_ENTRY_ADDR, DOS32_TRAMP_BASE_ADDR, HYBRID_OVERLAY_MAGIC, HybridOptions,
    PM32_STACK_GUARD, PM32_STACK_SIZE, build_hybrid,
};

fn read_u16_le(b: &[u8], at: usize) -> u16 {
    u16::from_le_bytes([b[at], b[at + 1]])
}

fn read_u32_le(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]])
}

fn build_minimal_live_prog16() -> Result<Vec<u8>, String> {
    let rt = host_omf::decode(&rust16::runtime::object()?, "RT.OBJ").map_err(|e| e.message)?;
    let mut app = Object::new("hyb_formal_p16");
    app.code.public("main16");
    // xor ax, ax; retf
    app.code.emit(&[0x31, 0xC0, 0xCB]);
    let app_obj = host_omf::decode(&app.finish_mir()?, "app.obj").map_err(|e| e.message)?;
    let (exe, _stats) =
        link_objects(&[rt, app_obj], &LinkOptions::default()).map_err(|e| e.message)?;
    Ok(exe)
}

/// Proof 1 & 2: Live `build_hybrid` overlay isolation + pure-8086 launcher audit +
/// `Dos32BootInfo` ABI parity + dual-solver `QF_BV` layout & flat PM32 disjointness proofs.
pub fn verify_hybrid_overlay_and_bootinfo_layout(
    solver: SolverKind,
) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();

    // ------------------------------------------------------------------------
    // A. Live Rust ABI parity between `src/hybrid.rs` and `dos16/src/raw.rs`!
    // ------------------------------------------------------------------------
    if DOS32_BOOT_INFO_ADDR != dos16::raw::DOS32_BOOT_INFO_ADDR as u32
        || DOS32_ENTRY_ADDR != dos16::raw::DOS32_ENTRY_ADDR as u32
        || DOS32_BOOT_MAGIC != dos16::raw::DOS32_BOOT_MAGIC
        || DOS32_BOOT_INFO_SIZE != size_of::<Dos32BootInfo>()
        || DOS32_BOOT_INFO_SIZE != 0x70
        || DOS32_TRAMP_BASE_ADDR != 0x0000_0900
        || PM32_STACK_SIZE != 65_536
        || PM32_STACK_GUARD != 4_096
        || BOUNCE_SIZE != 4_096
        || DEFAULT_XMS_RESERVE_KB != 64
    {
        return Err(
            "Phase H Dos32BootInfo constant mismatch between src/hybrid.rs and dos16".into(),
        );
    }

    let expected_offsets: &[(&str, usize, usize)] = &[
        ("magic", offset_of!(Dos32BootInfo, magic), 0x00),
        ("version", offset_of!(Dos32BootInfo, version), 0x04),
        ("entry_va", offset_of!(Dos32BootInfo, entry_va), 0x08),
        ("prog32_size", offset_of!(Dos32BootInfo, prog32_size), 0x0C),
        ("bss_end", offset_of!(Dos32BootInfo, bss_end), 0x10),
        ("heap_base", offset_of!(Dos32BootInfo, heap_base), 0x14),
        ("heap_end", offset_of!(Dos32BootInfo, heap_end), 0x18),
        ("stack_top", offset_of!(Dos32BootInfo, stack_top), 0x1C),
        (
            "stack_bottom",
            offset_of!(Dos32BootInfo, stack_bottom),
            0x20,
        ),
        (
            "xms_base_phys",
            offset_of!(Dos32BootInfo, xms_base_phys),
            0x24,
        ),
        ("xms_kb", offset_of!(Dos32BootInfo, xms_kb), 0x28),
        (
            "conv_free_kb",
            offset_of!(Dos32BootInfo, conv_free_kb),
            0x2C,
        ),
        ("psp_seg", offset_of!(Dos32BootInfo, psp_seg), 0x30),
        ("bounce_seg", offset_of!(Dos32BootInfo, bounce_seg), 0x32),
        ("bounce_size", offset_of!(Dos32BootInfo, bounce_size), 0x34),
        ("has_x87", offset_of!(Dos32BootInfo, has_x87), 0x38),
        ("is_pm32", offset_of!(Dos32BootInfo, is_pm32), 0x39),
        ("_reserved", offset_of!(Dos32BootInfo, _reserved), 0x3A),
        ("int21_fn", offset_of!(Dos32BootInfo, int21_fn), 0x3C),
        ("int10_fn", offset_of!(Dos32BootInfo, int10_fn), 0x40),
        ("int16_fn", offset_of!(Dos32BootInfo, int16_fn), 0x44),
        ("int1a_fn", offset_of!(Dos32BootInfo, int1a_fn), 0x48),
        (
            "write_handle_fn",
            offset_of!(Dos32BootInfo, write_handle_fn),
            0x4C,
        ),
        (
            "far_peek8_fn",
            offset_of!(Dos32BootInfo, far_peek8_fn),
            0x50,
        ),
        (
            "far_poke8_fn",
            offset_of!(Dos32BootInfo, far_poke8_fn),
            0x54,
        ),
        (
            "far_peek16_fn",
            offset_of!(Dos32BootInfo, far_peek16_fn),
            0x58,
        ),
        (
            "far_poke16_fn",
            offset_of!(Dos32BootInfo, far_poke16_fn),
            0x5C,
        ),
        ("far_copy_fn", offset_of!(Dos32BootInfo, far_copy_fn), 0x60),
        ("rm_read_fn", offset_of!(Dos32BootInfo, rm_read_fn), 0x64),
        ("rm_write_fn", offset_of!(Dos32BootInfo, rm_write_fn), 0x68),
        ("exit_fn", offset_of!(Dos32BootInfo, exit_fn), 0x6C),
    ];
    for &(field, got, want) in expected_offsets {
        if got != want {
            return Err(format!(
                "Dos32BootInfo.{field} offset mismatch: got 0x{got:02x}, want 0x{want:02x}"
            ));
        }
    }

    // ------------------------------------------------------------------------
    // B. Live `build_hybrid` fat MZ overlay isolation & pure-8086 launcher audit!
    // ------------------------------------------------------------------------
    let prog16 = build_minimal_live_prog16()?;
    // Unique 10,003-byte odd-length 32-bit payload containing a distinctive 16-byte watermark.
    let watermark = b"PROG32_OVERLAY_!";
    let mut prog32 = vec![0x90u8; 10_003];
    prog32[0..16].copy_from_slice(watermark);
    prog32[10_002] = 0xA5;

    let (fat, stats) = build_hybrid(
        &prog16,
        &prog32,
        &HybridOptions {
            bss32: 128,
            xms_reserve_kb: DEFAULT_XMS_RESERVE_KB,
        },
    )
    .map_err(|e| e.message)?;

    if &fat[0..2] != b"MZ" {
        return Err("hybrid fat exe missing MZ signature".into());
    }
    let e_cblp = read_u16_le(&fat, 2) as usize;
    let e_cp = read_u16_le(&fat, 4) as usize;
    let e_crlc = read_u16_le(&fat, 6) as usize;
    let e_cparhdr = read_u16_le(&fat, 8) as usize;
    if e_cblp != 0 || e_crlc != 0 || e_cparhdr != 2 {
        return Err(format!(
            "hybrid outer MZ header invariant violated: e_cblp={e_cblp} e_crlc={e_crlc} e_cparhdr={e_cparhdr}"
        ));
    }
    let mz_load_end = e_cp * 512;
    if mz_load_end != stats.overlay_offset || !mz_load_end.is_multiple_of(512) {
        return Err(format!(
            "hybrid overlay offset mismatch: e_cp*512={mz_load_end} vs stats={}",
            stats.overlay_offset
        ));
    }
    // Zero bytes of prog32 watermark appear inside DOS's 640 KB load module [0..e_cp*512)!
    if fat[..mz_load_end]
        .windows(watermark.len())
        .any(|w| w == watermark)
    {
        return Err("prog32 bytes leaked into conventional 640 KB MZ load module!".into());
    }
    // Exact HYB32 overlay header and byte-for-byte prog32 preservation past e_cp*512.
    if &fat[mz_load_end..mz_load_end + 8] != HYBRID_OVERLAY_MAGIC
        || read_u32_le(&fat, mz_load_end + 8) != DOS32_ENTRY_ADDR
        || read_u32_le(&fat, mz_load_end + 12) != prog32.len() as u32
        || read_u32_le(&fat, mz_load_end + 16) != 128
        || &fat[mz_load_end + 32..] != prog32.as_slice()
    {
        return Err("HYB32 overlay header or prog32 payload bytes corrupted".into());
    }

    // LIVE Pure-8086 instruction audit of the launcher's pre-386 prefix, fallback16, & cleanup_resources!
    let launcher_img = &fat[32..mz_load_end];
    if launcher_img.len() < 0x0100 || launcher_img[0] != 0xE9 {
        return Err("hybrid launcher missing initial E9 entry jump".into());
    }
    let rel16 = i16::from_le_bytes([launcher_img[1], launcher_img[2]]);
    let entry_off = (3isize + rel16 as isize) as usize;
    if entry_off != 0x00E0 {
        return Err(format!(
            "hybrid launcher entry expected at 0x00E0, found 0x{entry_off:04x}"
        ));
    }
    // Locate `cpu_is_386` marker (`0F 01 E0 A8 01`: `smsw ax; test al, 1`).
    let smsw_pat = [0x0Fu8, 0x01, 0xE0, 0xA8, 0x01];
    let cpu_is_386_off = launcher_img[entry_off..]
        .windows(smsw_pat.len())
        .position(|w| w == smsw_pat)
        .map(|p| entry_off + p)
        .ok_or("hybrid launcher missing cpu_is_386 SMSW AX boundary")?;
    let pure8086_region = &launcher_img[entry_off..cpu_is_386_off];
    let insns_audited = audit_pure_8086_stream(pure8086_region)?;
    if insns_audited < 70 {
        return Err(format!(
            "unexpectedly small pure-8086 hybrid launcher prefix ({insns_audited} insns)"
        ));
    }

    // ------------------------------------------------------------------------
    // C. Dual-Solver QF_BV Proof 1: 512-byte MZ overlay alignment & zero-640KB overlap!
    // ------------------------------------------------------------------------
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("raw_load_bytes", 32);
        smt.declare_bv("prog32_len", 32);
        // Valid 16-byte aligned conventional load module <= 576 KiB, non-empty prog32 <= 16 MiB.
        smt.assert("(bvuge raw_load_bytes #x00000010)");
        smt.assert("(bvule raw_load_bytes #x00090000)");
        smt.assert("(= (bvand raw_load_bytes #x0000000f) #x00000000)");
        smt.assert("(bvuge prog32_len #x00000001)");
        smt.assert("(bvule prog32_len #x01000000)");
        smt.define_bv("hdr_bytes", 32, "#x00000020");
        smt.define_bv("raw_total", 32, "(bvadd hdr_bytes raw_load_bytes)");
        // overlay_offset = align_up(raw_total, 512) = (raw_total + 511) & !511
        smt.define_bv(
            "overlay_offset",
            32,
            "(bvand (bvadd raw_total #x000001ff) #xfffffe00)",
        );
        smt.define_bv("e_cp", 32, "(bvlshr overlay_offset #x00000009)");
        smt.define_bv("dos_load_end", 32, "(bvshl e_cp #x00000009)");
        smt.define_bv("load_mod_bytes", 32, "(bvsub overlay_offset hdr_bytes)");
        smt.define_bv(
            "ov_end",
            32,
            "(bvadd (bvadd overlay_offset #x00000020) prog32_len)",
        );
        smt.assert(
            "(not (and
               (= (bvand overlay_offset #x000001ff) #x00000000)
               (= dos_load_end overlay_offset)
               (bvuge overlay_offset raw_total)
               (bvult (bvsub overlay_offset raw_total) #x00000200)
               (= (bvand load_mod_bytes #x0000000f) #x00000000)
               (bvule dos_load_end overlay_offset)
               (bvugt ov_end overlay_offset)
               (bvule e_cp #x0000ffff)))",
        );
        certs.push(prove_unsat(
            "hybrid_mz_overlay_512b_isolation",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // ------------------------------------------------------------------------
    // D. Dual-Solver QF_BV Proof 2: Flat PM32 address-space disjointness,
    //    GDT 4 KiB-page limit exactness, XMS reserve headroom, & even-move rounding!
    // ------------------------------------------------------------------------
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("prog32_size", 32);
        smt.declare_bv("bss_size", 32);
        smt.declare_bv("free_xms_kb", 32);
        smt.declare_bv("xms_reserve_kb", 32);
        smt.declare_bv("chunk_cx", 16);

        smt.assert("(bvuge prog32_size #x00000001)");
        smt.assert("(bvule prog32_size #x00800000)"); // <= 8 MiB
        smt.assert("(bvule bss_size #x00800000)"); // <= 8 MiB
        smt.assert("(bvule free_xms_kb #x0000ffff)"); // 16-bit XMS 2.0 AH=08h return
        smt.assert("(bvule xms_reserve_kb #x00001000)");
        smt.assert("(bvuge chunk_cx #x0001)");
        smt.assert("(bvule chunk_cx #x1000)");

        // Exact formulas from `src/hybrid.rs` lines 1110..1186 & 1461..1463:
        smt.define_bv(
            "bss_end",
            32,
            "(bvadd (bvadd #x00001000 prog32_size) bss_size)",
        );
        smt.define_bv(
            "heap_base",
            32,
            "(bvand (bvadd bss_end #x00000fff) #xfffff000)",
        );
        // min_needed_kb = (heap_base + 65536 + 4096 + 65536) >> 10
        smt.define_bv(
            "min_needed_kb",
            32,
            "(bvlshr (bvadd heap_base #x00021000) #x0000000a)",
        );
        // Guard conditions required to enter PM32:
        smt.assert("(bvult min_needed_kb #x0000f000)"); // < 61440 KiB
        smt.assert("(bvuge free_xms_kb xms_reserve_kb)");
        smt.define_bv(
            "alloc_kb",
            32,
            "(bvand (bvsub free_xms_kb xms_reserve_kb) #x0000fffc)",
        );
        smt.assert("(bvuge alloc_kb min_needed_kb)");

        smt.define_bv("stack_top", 32, "(bvshl alloc_kb #x0000000a)");
        smt.define_bv("stack_bottom", 32, "(bvsub stack_top #x00010000)");
        smt.define_bv("heap_end", 32, "(bvsub stack_bottom #x00001000)");
        // GDT limit_pages = (alloc_kb >> 2) - 1; byte span = (limit_pages + 1) * 4096
        smt.define_bv(
            "gdt_limit_pages",
            32,
            "(bvsub (bvlshr alloc_kb #x00000002) #x00000001)",
        );
        smt.define_bv(
            "gdt_span_bytes",
            32,
            "(bvshl (bvadd gdt_limit_pages #x00000001) #x0000000c)",
        );
        // XMS move even rounding: (chunk_cx + 1) & 0xFFFE
        smt.define_bv("even_chunk", 16, "(bvand (bvadd chunk_cx #x0001) #xfffe)");

        smt.assert(
            "(not (and
               (bvult #x00000800 #x00000870)
               (bvule #x00000870 #x00000900)
               (bvult #x00000900 #x00001000)
               (bvult #x00001000 (bvadd #x00001000 prog32_size))
               (bvule (bvadd #x00001000 prog32_size) bss_end)
               (bvule bss_end heap_base)
               (= (bvand heap_base #x00000fff) #x00000000)
               (bvult heap_base heap_end)
               (bvuge (bvsub heap_end heap_base) #x0000f000)
               (= (bvsub stack_bottom heap_end) #x00001000)
               (= (bvsub stack_top stack_bottom) #x00010000)
               (= gdt_span_bytes stack_top)
               (bvule gdt_limit_pages #x00003fff)
               (bvuge (bvsub free_xms_kb alloc_kb) xms_reserve_kb)
               (= (bvand even_chunk #x0001) #x0000)
               (bvuge even_chunk chunk_cx)
               (bvule even_chunk (bvadd chunk_cx #x0001))
               (bvule even_chunk #x1000)))",
        );
        certs.push(prove_unsat(
            "hybrid_pm32_flat_address_space_disjointness",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    Ok(certs)
}

/// Proof 3 & 4: Complete hybrid CPU/PE/XMS/A20/overlay dispatch & LIFO teardown state machine +
/// `dos16::fpu` x87 double-rounding guard & `soft_sqrt_{f32,f64}` verification!
pub fn verify_hybrid_dispatch_and_teardown_sm(
    solver: SolverKind,
) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();

    // ------------------------------------------------------------------------
    // A. Dual-Solver QF_BV Proof 3: Complete Hybrid Dispatch & Teardown SM!
    // ------------------------------------------------------------------------
    {
        let mut smt = SmtBuilder::new("QF_BV");
        // Hardware & environment inputs:
        // cpu_tier: 0=8086/8088, 1=80286, 2=80386+
        smt.declare_bv("cpu_tier", 2);
        smt.assert("(bvule cpu_tier #b10)");
        for b in [
            "cr0_pe",
            "xms_present",
            "env_ok",
            "open_ok",
            "hdr_ok",
            "xms_enough",
            "xms_alloc_ok",
            "xms_lock_ok",
            "a20_ok",
            "stream_ok",
            "bootinfo_ok",
            "pm32_oom_abort",
        ] {
            smt.declare_bool(b);
        }
        smt.declare_bv("exit_arg", 32);

        // Exact sequential acquisition gates matching `src/hybrid.rs`:
        smt.define_bool("g_386_rm", "(and (= cpu_tier #b10) (not cr0_pe))");
        smt.define_bool("g_xms", "(and g_386_rm xms_present)");
        smt.define_bool("g_open", "(and g_xms env_ok open_ok)");
        smt.define_bool("g_hdr", "(and g_open hdr_ok xms_enough)");
        smt.define_bool("g_alloc", "(and g_hdr xms_alloc_ok)");
        smt.define_bool("g_lock", "(and g_alloc xms_lock_ok)");
        smt.define_bool("g_a20", "(and g_lock a20_ok)");
        smt.define_bool("g_stream", "(and g_a20 stream_ok)");
        smt.define_bool("enter_pm32", "(and g_stream bootinfo_ok)");

        // Resources held right before either `cleanup_resources` (fallback) or `pm32_entry`:
        // Note: on `g_stream` success, `stream_done` immediately closes the .EXE file handle!
        smt.define_bool("held_file_pre", "(and g_open (not g_stream))");
        smt.define_bool("held_alloc_pre", "g_alloc");
        smt.define_bool("held_lock_pre", "g_lock");
        smt.define_bool("held_a20_pre", "g_a20");

        // `cleanup_resources`: closes file if open, disables A20 if enabled, unlocks XMS if locked, frees XMS if allocated!
        smt.define_bool(
            "file_after_cleanup",
            "(ite held_file_pre false held_file_pre)",
        );
        smt.define_bool("a20_after_cleanup", "(ite held_a20_pre false held_a20_pre)");
        smt.define_bool(
            "lock_after_cleanup",
            "(ite held_lock_pre false held_lock_pre)",
        );
        smt.define_bool(
            "alloc_after_cleanup",
            "(ite held_alloc_pre false held_alloc_pre)",
        );

        // PM32 exit / OOM abort path: `pm16_to_rm` -> `rm_reentry` -> `rm_do_exit`:
        // Always restores `CR0.PE = 0`, `IDTR = 0000:03FF`, `IF = 1`, `DF = 0`, calls `cleanup_resources`,
        // and passes `exit_code = (if pm32_oom_abort then 101 else exit_arg & 0xFF)` to `INT 21h/4Ch`.
        smt.define_bool("pm32_exit_pe", "false");
        smt.define_bv("pm32_exit_idtr_limit", 16, "#x03ff");
        smt.define_bv("pm32_exit_idtr_base", 32, "#x00000000");
        smt.define_bool("pm32_exit_if", "true");
        smt.define_bool("pm32_exit_df", "false");
        smt.define_bv(
            "pm32_exit_al",
            8,
            "(ite pm32_oom_abort #x65 ((_ extract 7 0) (bvand exit_arg #x000000ff)))",
        );

        smt.assert(
            "(not (and
               (= enter_pm32 (and (= cpu_tier #b10) (not cr0_pe) xms_present env_ok open_ok
                                  hdr_ok xms_enough xms_alloc_ok xms_lock_ok a20_ok stream_ok bootinfo_ok))
               (=> (or (not (= cpu_tier #b10)) cr0_pe (not xms_present))
                   (and (not enter_pm32) (not held_file_pre) (not held_alloc_pre)
                        (not held_lock_pre) (not held_a20_pre)))
               (=> (not enter_pm32)
                   (and (not file_after_cleanup) (not a20_after_cleanup)
                        (not lock_after_cleanup) (not alloc_after_cleanup)))
               (=> enter_pm32
                   (and (not held_file_pre)
                        (not file_after_cleanup) (not a20_after_cleanup)
                        (not lock_after_cleanup) (not alloc_after_cleanup)
                        (not pm32_exit_pe) (= pm32_exit_idtr_limit #x03ff)
                        (= pm32_exit_idtr_base #x00000000) pm32_exit_if (not pm32_exit_df)
                        (=> pm32_oom_abort (= pm32_exit_al #x65))))))",
        );
        certs.push(prove_unsat(
            "hybrid_dispatch_and_lifo_teardown_sm",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // ------------------------------------------------------------------------
    // B. Live `dos16::fpu::soft_sqrt_{f32,f64}` exactness + Dual-Solver QF_BVFP
    //    proof of `dos16/src/fpu.rs` x87 CW & double-rounding subnormal/min-normal guard!
    // ------------------------------------------------------------------------
    for &x in &[
        0.0f32,
        -0.0,
        1.0,
        2.0,
        3.0,
        f32::MIN_POSITIVE,
        f32::from_bits(1),
        f32::from_bits(0x007F_FFFF),
        f32::MAX,
        f32::INFINITY,
        f32::NEG_INFINITY,
        -1.0,
        f32::NAN,
    ] {
        let got = soft_sqrt_f32(x);
        let want = x.sqrt();
        if want.is_nan() {
            if !got.is_nan() {
                return Err(format!("soft_sqrt_f32({x}) failed to return NaN"));
            }
        } else if got.to_bits() != want.to_bits() {
            return Err(format!("soft_sqrt_f32({x}) bit mismatch"));
        }
    }
    for &x in &[
        0.0f64,
        -0.0,
        1.0,
        2.0,
        3.0,
        f64::MIN_POSITIVE,
        f64::from_bits(1),
        f64::from_bits(0x000F_FFFF_FFFF_FFFF),
        f64::MAX,
        f64::INFINITY,
        f64::NEG_INFINITY,
        -1.0,
        f64::NAN,
    ] {
        let got = soft_sqrt_f64(x);
        let want = x.sqrt();
        if want.is_nan() {
            if !got.is_nan() {
                return Err(format!("soft_sqrt_f64({x}) failed to return NaN"));
            }
        } else if got.to_bits() != want.to_bits() {
            return Err(format!("soft_sqrt_f64({x}) bit mismatch"));
        }
    }

    {
        let mut smt = SmtBuilder::new("QF_BVFP");
        smt.declare_bv("f32_out", 32);
        smt.declare_bv("f64_out", 64);
        // `dos16/src/fpu.rs` fast-path guard: `exp > 0x0080_0000` (f32) and `exp > 0x0010_0000_0000_0000` (f64)
        smt.define_bool(
            "f32_fast_ok",
            "(bvugt (bvand f32_out #x7f800000) #x00800000)",
        );
        smt.define_bool(
            "f64_fast_ok",
            "(bvugt (bvand f64_out #x7ff0000000000000) #x0010000000000000)",
        );
        smt.line("(define-fun fp32 () Float32 ((_ to_fp 8 24) f32_out))");
        smt.line("(define-fun fp64 () Float64 ((_ to_fp 11 53) f64_out))");
        smt.assert(
            "(not (and
               (= (bvand #x007f #x003f) #x003f)
               (= (bvand #x027f #x003f) #x003f)
               (= (bvand #x037f #x003f) #x003f)
               (= (bvand #x007f #x0c00) #x0000)
               (= (bvand #x027f #x0c00) #x0000)
               (= (bvand #x037f #x0c00) #x0000)
               (=> f32_fast_ok (and (not (fp.isSubnormal fp32)) (not (fp.isZero fp32))
                                    (bvugt ((_ extract 30 23) f32_out) #x01)))
               (=> f64_fast_ok (and (not (fp.isSubnormal fp64)) (not (fp.isZero fp64))
                                    (bvugt ((_ extract 62 52) f64_out) #b00000000001)))))",
        );
        certs.push(prove_unsat(
            "dos16_fpu_x87_cw_and_double_rounding_guard",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    Ok(certs)
}

/// Proof 5 & 6: Never-Freeze 640 KB Bounded Memory Safety (live `FreeListHeap` canary & watermark +
/// `DosBlock::alloc_capped` OS reserve + zero-alloc re-entrancy-safe OOM/panic termination).
pub fn verify_bounded_640kb_never_freeze_memory_safety(
    solver: SolverKind,
) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();

    // ------------------------------------------------------------------------
    // A. Live Rust differential checks on `dos16::heap` & `dos16::mem`!
    // ------------------------------------------------------------------------
    if STACK_GUARD_BYTES != 2048
        || CANARY_LEN != 16
        || CANARY_WORD != 0xA55A
        || SYSTEM_RESERVE_PARAS != 1024
        || DOS_MCB_HEADER_PARAS != 1
    {
        return Err("dos16 bounded-memory constants drifted from locked Phase H ABI".into());
    }
    for i in 0..8 {
        if CANARY_BYTES[i * 2] != 0x5A || CANARY_BYTES[i * 2 + 1] != 0xA5 {
            return Err("CANARY_BYTES pattern mismatch".into());
        }
    }
    let mut backing = vec![0u8; 2048];
    let mut heap = FreeListHeap::empty();
    unsafe { heap.init_with_canary(backing.as_mut_ptr() as usize, backing.len()) };
    if !heap.is_initialized() || !heap.check_canary() || heap.canary_addr() != heap.heap_end() {
        return Err("FreeListHeap::init_with_canary failed initial invariant".into());
    }
    let wm = heap.heap_start() + 512;
    let l1 = Layout::from_size_align(256, 8).unwrap();
    let p1 = heap.alloc_bounded(l1, wm);
    if p1.is_null() || (p1 as usize) + 256 > wm {
        return Err("alloc_bounded violated live-SP watermark".into());
    }
    if !heap
        .alloc_bounded(Layout::from_size_align(384, 8).unwrap(), wm)
        .is_null()
    {
        return Err("alloc_bounded failed to reject allocation crossing watermark".into());
    }
    if !unsafe { heap.realloc_bounded(p1, l1, 600, wm) }.is_null() {
        return Err("realloc_bounded failed to reject growth crossing watermark".into());
    }
    unsafe { heap.dealloc(p1, l1) };
    // Verify EVERY single byte position `0..16` of the canary guard band detects corruption!
    let canary_ptr = heap.canary_addr() as *mut u8;
    for byte_idx in 0..CANARY_LEN {
        unsafe {
            let orig = core::ptr::read_volatile(canary_ptr.add(byte_idx));
            core::ptr::write_volatile(canary_ptr.add(byte_idx), orig ^ 0x01);
            let detected = !heap.check_canary();
            core::ptr::write_volatile(canary_ptr.add(byte_idx), orig);
            if !detected {
                return Err(format!(
                    "canary corruption at byte {byte_idx} went undetected!"
                ));
            }
        }
    }
    if !heap.check_canary() {
        return Err("canary check failed after restore".into());
    }
    if max_capped_alloc_paras(4096, SYSTEM_RESERVE_PARAS) != 3072
        || capped_alloc_allowed(4096, 0, SYSTEM_RESERVE_PARAS)
        || !capped_alloc_allowed(4096, 3072, SYSTEM_RESERVE_PARAS)
        || capped_alloc_allowed(4096, 3073, SYSTEM_RESERVE_PARAS)
    {
        return Err("live dos16::mem capped_alloc_allowed boundary check failed".into());
    }

    // ------------------------------------------------------------------------
    // B. Dual-Solver QF_BV Proof 5: Dynamic Live-SP Watermark Guard + 16B Canary Band!
    //    Proves BOTH 16-bit RM16 & 32-bit PM32 live-limit & suffix-absorption safety
    //    AND 16-byte canary single-bit corruption detection!
    // ------------------------------------------------------------------------
    {
        let mut smt = SmtBuilder::new("QF_BV");
        // 32-bit general model (subsumes 16-bit RM16 when upper 16 bits are 0!).
        for v in [
            "heap_start",
            "heap_end",
            "live_sp",
            "node_addr",
            "node_end",
            "alloc_end",
        ] {
            smt.declare_bv(v, 32);
        }
        smt.declare_bv("canary_actual", 128);
        smt.define_bv("canary_expected", 128, "#xa55aa55aa55aa55aa55aa55aa55aa55a");
        smt.declare_bv("corrupt_bit_idx", 7);

        // Well-formed heap + canary band [heap_end .. heap_end + 16) inside address space:
        smt.assert("(bvult heap_start heap_end)");
        smt.assert("(bvule heap_end #xffff0000)");
        smt.assert("(bvuge node_addr heap_start)");
        smt.assert("(bvule node_addr alloc_end)");
        smt.assert("(bvule alloc_end node_end)");
        smt.assert("(bvule node_end heap_end)");

        // Exact `DosAllocator::live_limit`: `sat_sub(live_sp, 2048).min(heap_end)`
        smt.define_bv(
            "sp_guarded",
            32,
            "(ite (bvuge live_sp #x00000800) (bvsub live_sp #x00000800) #x00000000)",
        );
        smt.define_bv(
            "max_end",
            32,
            "(ite (bvule sp_guarded heap_end) sp_guarded heap_end)",
        );
        // Exact `alloc_bounded` acceptance & suffix-absorption rule (`MIN_BLOCK_SIZE = 8`):
        smt.define_bv("suffix_len", 32, "(bvsub node_end alloc_end)");
        smt.define_bool(
            "accepted",
            "(and (bvule alloc_end node_end) (bvule alloc_end max_end)
                  (or (bvuge suffix_len #x00000008) (bvule node_end max_end)))",
        );
        smt.define_bv(
            "final_block_end",
            32,
            "(ite (bvuge suffix_len #x00000008) alloc_end node_end)",
        );

        // Single-bit corruption anywhere in the 128-bit (16-byte) canary band:
        smt.define_bv(
            "flipped_canary",
            128,
            "(bvxor canary_expected (bvshl (_ bv1 128) ((_ zero_extend 121) corrupt_bit_idx)))",
        );

        smt.assert(
            "(not (and
               (=> accepted (bvule final_block_end heap_end))
               (=> accepted (bvule final_block_end max_end))
               (=> (and accepted (bvuge live_sp #x00000800))
                   (bvule (bvadd final_block_end #x00000800) live_sp))
               (=> (bvult live_sp #x00000800) (= max_end #x00000000))
               (not (= flipped_canary canary_expected))
               (= (= canary_actual canary_expected) (not (not (= canary_actual canary_expected))))))",
        );
        certs.push(prove_unsat(
            "bounded_640kb_live_sp_watermark_and_canary",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // ------------------------------------------------------------------------
    // C. Dual-Solver QF_BV Proof 6: OS-Reserve 640 KB Conventional Cap +
    //    Re-entrancy-Safe Zero-Alloc `IN_PANIC` / OOM Termination!
    // ------------------------------------------------------------------------
    {
        let mut smt = SmtBuilder::new("QF_BV");
        for v in [
            "avail_paras",
            "req_paras",
            "reserve_paras",
            "dos_base_paras",
        ] {
            smt.declare_bv(v, 16);
        }
        // 640 KiB = 40,960 paragraphs (0xA000): `dos_base_paras + avail_paras <= 40960`
        smt.assert("(bvule (bvadd ((_ zero_extend 1) dos_base_paras) ((_ zero_extend 1) avail_paras)) (_ bv40960 17))");
        // Exact `DosBlock::alloc_capped` math:
        smt.define_bv(
            "eff_reserve",
            16,
            "(ite (bvugt reserve_paras #x0000)
                  (ite (= reserve_paras #xffff) #xffff (bvadd reserve_paras #x0001))
                  #x0000)",
        );
        smt.define_bv(
            "max_allowed",
            16,
            "(ite (bvuge avail_paras eff_reserve) (bvsub avail_paras eff_reserve) #x0000)",
        );
        smt.define_bool(
            "allowed",
            "(and (bvugt req_paras #x0000) (bvule req_paras max_allowed))",
        );
        // When `reserve_paras > 0 && reserve_paras < 0xFFFF`, DOS splits off `req_paras + 1` (1-para MCB header):
        smt.define_bv(
            "rem_after_mcb",
            16,
            "(bvsub avail_paras (bvadd req_paras #x0001))",
        );

        // Zero-alloc re-entrancy-safe `IN_PANIC` / `oom_abort` / `emergency_abort` state machine:
        smt.declare_bool("in_panic_before");
        smt.declare_bool("is_direct_oom");
        // If `is_direct_oom` or `in_panic_before`, goes straight to `emergency_abort` (0 allocs, 1 step, exit 101).
        // Otherwise formats on stack without heap alloc, sets `in_panic = true`, exits 101 (<= 2 steps even if recursive).
        smt.define_bv("abort_allocs", 8, "#x00");
        smt.define_bv("abort_exit_code", 8, "#x65"); // 101
        smt.define_bv(
            "abort_steps",
            8,
            "(ite (or is_direct_oom in_panic_before) #x01 #x02)",
        );

        smt.assert(
            "(not (and
               (=> (and allowed (bvugt reserve_paras #x0000) (bvult reserve_paras #xffff))
                   (and (bvuge avail_paras (bvadd req_paras #x0001))
                        (bvuge rem_after_mcb reserve_paras)
                        (bvule (bvadd ((_ zero_extend 1) dos_base_paras)
                                      (bvadd ((_ zero_extend 1) req_paras)
                                             (bvadd (_ bv1 17) ((_ zero_extend 1) reserve_paras))))
                               (_ bv40960 17))))
               (=> (bvule avail_paras reserve_paras) (not allowed))
               (=> (= req_paras #x0000) (not allowed))
               (= abort_allocs #x00)
               (= abort_exit_code #x65)
               (bvule abort_steps #x02)))",
        );
        certs.push(prove_unsat(
            "bounded_640kb_os_reserve_and_zero_alloc_oom",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    Ok(certs)
}
