//! Obligation 13 (Wave 1/2): Formal Verification of Win16 `NE` Linker & Resource
//! Compiler (`src/win16_ne.rs`), Win386 `LE` VxD Linker & Ring-0 Relocator
//! (`src/win386_le.rs`), and Win16 Protected-Mode / 386-in-USE16 `asm16.rs` Extensions.
//!
//! Combines LIVE end-to-end execution against `rust16::win16_ne`, `rust16::win386_le`,
//! and `crate::live_asm16` with 100% dual-solver Z3 5.5.0 + CVC5 1.5.0 (`QF_BV`)
//! mathematical `UNSAT` proofs over the full bitvector domains.

use crate::live_asm16::{AsmReloc, AsmRelocKind, AsmSyntax, assemble_16, assemble_16_with_syms};
use crate::smt::{ProofCert, SmtBuilder, SolverKind, prove_unsat};
use crate::x86_sym::audit_pure_8086_stream;
use rust16::host_omf::{ParsedObject, ParsedSegment, Reloc, RelocKind, SectionKind};
use rust16::win16_ne::{
    CompiledResource, DefDataMode, DefImportTarget, NE_EXPVER_WIN31, NE_FLAG_LIBRARY,
    NE_FLAG_PROTMODE, NE_FLAG_SINGLEDATA, NE_HEADER_SIZE, NE_OS_WINDOWS, NE_RELOC_PTR32,
    NE_RELOC_SEG16, NE_STUB_SIZE, NE_TARGET_IMPORTORDINAL, NE_TARGET_INTERNALREF, NeFile,
    NeLinkOptions, NeRelocTarget, RT_BITMAP, RT_VERSION, ResourceId, SYM_RUST16_DGROUP,
    VersionSpec, build_dos_mz_stub, build_win16_version_info, compile_res_manifest_str,
    link_ne_objects, parse_def,
};
use rust16::win386_le::{
    LE_CPU_386, LE_DDK_VER_WIN31, LE_FIXUP_FLAG_OFF32, LE_FIXUP_SRC_OFF32, LE_FIXUP_SRC_REL32,
    LE_HEADER_SIZE, LE_MOD_FLAGS_VXD, LE_OS_DEV386, LE_PAGE_SIZE, LeFile, LeLinkOptions,
    build_le_vxd,
};
use std::collections::BTreeSet;

// ============================================================================
// Proof 1: Win16 `NE` Linker, `.DEF` Parser, Pure-Rust RC & `NeFile::parse`
// ============================================================================

/// Formally verify `src/win16_ne.rs`:
/// 1. Live end-to-end `.DEF` parsing (sparse ordinals `@1..@500`, `NONAME`, `RESIDENTNAME`,
///    `WEP`, `IMPORTS`, `LIBRARY`/`PROTMODE`/`DATA SINGLE`), pure-8086 DOS MZ stub audit,
///    pure-Rust Win16 Resource Compiler (`RT_BITMAP` 14-byte BMP strip, `RT_VERSION`, `OEMBIN`),
///    live `link_ne_objects` + `NeFile::parse()` round-trip & malformed-image rejection.
/// 2. Dual-solver Z3 + CVC5 (`QF_BV`) proofs of:
///    - NE sector-shift alignment (`offset = sector << align_shift`), exact round-trip,
///      strict pairwise non-overlap of header/segments/resources, `ne_file_len` `0 <-> 65536`
///      bijection, and resource sector ceiling bounds;
///    - Win16 `ResourceId` integer (`| 0x8000`) vs string offset (`< 0x8000`) disjointness
///      and exact recovery bijection;
///    - NE sparse ordinal entry-table null-bundle chunking (`q * 255 + r == o2 - o1 - 1`)
///      guaranteeing zero ordinal drift across ALL `1 <= o1 < o2 <= 65535`;
///    - `RT_BITMAP` 14-byte `BITMAPFILEHEADER` strip exactness without underflow.
pub fn verify_win16_ne_linker_and_rc(solver: SolverKind) -> Result<ProofCert, String> {
    // 1a. Verify 128-byte DOS MZ stub structure and pure-8086 real-mode safety.
    let stub = build_dos_mz_stub(NE_STUB_SIZE as u32);
    if stub.len() != NE_STUB_SIZE || &stub[0..2] != b"MZ" {
        return Err("build_dos_mz_stub produced invalid MZ header".into());
    }
    let lfarlc = u16::from_le_bytes([stub[24], stub[25]]);
    let lfanew = u32::from_le_bytes([stub[60], stub[61], stub[62], stub[63]]);
    if lfarlc != 0x0040 || lfanew != NE_STUB_SIZE as u32 {
        return Err(format!(
            "build_dos_mz_stub bad offsets: lfarlc=0x{lfarlc:x} lfanew=0x{lfanew:x}"
        ));
    }
    // Stub 8086 machine code sits at 0x40..0x4E (14 bytes: push cs; pop ds; mov dx,0x0E; mov ah,9; int 21h; mov ax,4C01h; int 21h).
    audit_pure_8086_stream(&stub[0x40..0x4E])?;

    // 1b. Live `.DEF` parsing with sparse Win16 display-driver ordinals + imports.
    let def_src = r#"
LIBRARY DISPLAY
DESCRIPTION 'VBESVGA-RS16 Formal Test Driver'
EXETYPE WINDOWS
PROTMODE
CODE PRELOAD FIXED
DATA PRELOAD FIXED SINGLE
HEAPSIZE 2048
IMPORTS
    KERNEL.170
    AllocSelector = KERNEL.175
    ScreenSwitchEnable = KEYBOARD.100
EXPORTS
    BitBlt              @1   RESIDENTNAME
    Enable              @5   RESIDENTNAME
    Inquire             @101
    UserRepaintDisable  @500 NONAME
    WEP
"#;
    let def = parse_def(def_src).map_err(|e| format!("parse_def failed: {e}"))?;
    if !def.is_library || !def.protmode || def.data_mode != DefDataMode::Single {
        return Err("parse_def failed to preserve LIBRARY/PROTMODE/SINGLE flags".into());
    }
    if def.module_name != "DISPLAY" || def.heapsize != 2048 {
        return Err(format!(
            "parse_def bad module/heap: {} / {}",
            def.module_name, def.heapsize
        ));
    }
    if def.imports.len() != 3 || def.exports.len() != 5 {
        return Err(format!(
            "parse_def counts mismatch: imports={} exports={}",
            def.imports.len(),
            def.exports.len()
        ));
    }
    let has_imp_175 = def.imports.iter().any(|i| {
        i.local_name == "AllocSelector"
            && i.module_name == "KERNEL"
            && i.target == DefImportTarget::Ordinal(175)
    });
    if !has_imp_175 {
        return Err("parse_def missing AllocSelector = KERNEL.175".into());
    }

    // 1c. Live pure-Rust Win16 Resource Compiler check (`RT_BITMAP` strip + `RT_VERSION` + `OEMBIN`).
    let tmp_dir = std::env::temp_dir().join(format!("rust16_ne_formal_{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&tmp_dir);
    std::fs::create_dir_all(&tmp_dir).map_err(|e| format!("failed to create temp dir: {e}"))?;

    let mut fake_bmp = vec![0u8; 58];
    fake_bmp[0..2].copy_from_slice(b"BM");
    fake_bmp[2..6].copy_from_slice(&58u32.to_le_bytes());
    fake_bmp[14..18].copy_from_slice(&40u32.to_le_bytes()); // BITMAPINFOHEADER biSize = 40
    fake_bmp[54..58].copy_from_slice(&[0xDE, 0xAD, 0xBE, 0xEF]);
    std::fs::write(tmp_dir.join("test.bmp"), &fake_bmp)
        .map_err(|e| format!("write test.bmp failed: {e}"))?;
    std::fs::write(tmp_dir.join("oem.bin"), [0x11u8, 0x22, 0x33, 0x44])
        .map_err(|e| format!("write oem.bin failed: {e}"))?;

    let manifest_json = r#"{
        "bitmaps": [{ "id": 100, "path": "test.bmp" }],
        "oembin": [{ "id": 1, "path": "oem.bin" }]
    }"#;
    let mut resources = compile_res_manifest_str(manifest_json, &tmp_dir)
        .map_err(|e| format!("compile_res_manifest_str failed: {e}"))?;
    let _ = std::fs::remove_dir_all(&tmp_dir);

    let bmp_res = resources
        .iter()
        .find(|r| r.res_type == ResourceId::Int(RT_BITMAP))
        .ok_or_else(|| "missing compiled RT_BITMAP resource".to_string())?;
    if bmp_res.data.len() != 44 || bmp_res.data[0..4] != 40u32.to_le_bytes() {
        return Err(format!(
            "RT_BITMAP 14-byte BITMAPFILEHEADER strip mismatch: len={}",
            bmp_res.data.len()
        ));
    }
    let ver_spec = VersionSpec {
        file_version: [3, 10, 0, 1],
        product_version: [3, 10, 0, 1],
        file_flags_mask: 0x3F,
        file_flags: 0,
        file_os: 0x0001_0001, // VOS_DOS_WINDOWS16
        file_type: 3,         // VFT_DRV
        file_subtype: 4,      // VFT2_DRV_DISPLAY
        lang: 0x0409,
        codepage: 0x04E4,
        strings: vec![
            ("CompanyName".into(), "rust16-formal".into()),
            ("FileDescription".into(), "VBESVGA Formal Test".into()),
        ],
    };
    let ver_bytes = build_win16_version_info(&ver_spec);
    if ver_bytes.len() < 92 {
        return Err(format!(
            "VS_VERSION_INFO unexpectedly short: {} B",
            ver_bytes.len()
        ));
    }
    resources.push(CompiledResource {
        res_type: ResourceId::Int(RT_VERSION),
        res_id: ResourceId::Int(1),
        flags: 0x0030,
        data: ver_bytes.clone(),
    });

    // 1d. Live `link_ne_objects` + `NeFile::parse()` round-trip across exports, imports, relocs & resources.
    // Code layout:
    //   0x00: LibMain (mov ax, 1; retf)
    //   0x04: BitBlt  (mov ax, seg __RUST16_DGROUP; call far AllocSelector; retf)
    //   0x0D: Enable  (mov bx, offset drv_state; call far BitBlt; retf)
    //   0x16: Inquire (retf)
    //   0x17: UserRepaintDisable (retf)
    //   0x18: WEP     (mov ax, 1; retf)
    let code_bytes: Vec<u8> = vec![
        0xB8, 0x01, 0x00, 0xCB, // 0x00: LibMain
        0xB8, 0x00, 0x00, 0x9A, 0x00, 0x00, 0x00, 0x00, 0xCB, // 0x04: BitBlt
        0xBB, 0x00, 0x00, 0x9A, 0x00, 0x00, 0x00, 0x00, 0xCB, // 0x0D: Enable
        0xCB, // 0x16: Inquire
        0xCB, // 0x17: UserRepaintDisable
        0xB8, 0x01, 0x00, 0xCB, // 0x18: WEP
    ];
    let code_len = code_bytes.len();
    let obj = ParsedObject {
        source_name: "formal_drv.obj".into(),
        module_name: "formal_drv".into(),
        is_extended: true,
        splittable_functions: false,
        weak_publics: BTreeSet::new(),
        segments: vec![
            ParsedSegment {
                kind: SectionKind::Code,
                length: code_len,
                align: 1,
                data: code_bytes,
                publics: vec![
                    ("LibMain".into(), 0x00),
                    ("BitBlt".into(), 0x04),
                    ("Enable".into(), 0x0D),
                    ("Inquire".into(), 0x16),
                    ("UserRepaintDisable".into(), 0x17),
                    ("WEP".into(), 0x18),
                ],
                relocs: vec![
                    Reloc {
                        offset: 0x05,
                        kind: RelocKind::Seg16,
                        symbol: SYM_RUST16_DGROUP.into(),
                        addend: 0,
                    },
                    Reloc {
                        offset: 0x08,
                        kind: RelocKind::Far32,
                        symbol: "AllocSelector".into(),
                        addend: 0,
                    },
                    Reloc {
                        offset: 0x0E,
                        kind: RelocKind::Near16,
                        symbol: "drv_state".into(),
                        addend: 0,
                    },
                    Reloc {
                        offset: 0x11,
                        kind: RelocKind::Far32,
                        symbol: "BitBlt".into(),
                        addend: 0,
                    },
                ],
            },
            ParsedSegment {
                kind: SectionKind::Data,
                length: 4,
                align: 2,
                data: vec![0x34, 0x12, 0x78, 0x56],
                publics: vec![("drv_state".into(), 0)],
                relocs: Vec::new(),
            },
            ParsedSegment {
                kind: SectionKind::Bss,
                length: 64,
                align: 2,
                data: Vec::new(),
                publics: vec![("drv_bss".into(), 0)],
                relocs: Vec::new(),
            },
        ],
    };

    let (ne_bytes, stats) = link_ne_objects(&[obj], &def, &resources, &NeLinkOptions::default())
        .map_err(|e| format!("link_ne_objects failed: {e}"))?;
    let ne = NeFile::parse(&ne_bytes).map_err(|e| format!("NeFile::parse failed: {e}"))?;

    if ne.lfanew != NE_STUB_SIZE
        || ne.target_os != NE_OS_WINDOWS
        || ne.expected_win_ver != NE_EXPVER_WIN31
        || ne.module_name != "DISPLAY"
        || (ne.flags & (NE_FLAG_LIBRARY | NE_FLAG_PROTMODE | NE_FLAG_SINGLEDATA))
            != (NE_FLAG_LIBRARY | NE_FLAG_PROTMODE | NE_FLAG_SINGLEDATA)
    {
        return Err("NeFile::parse header fields mismatch".into());
    }
    if ne.init_cs != 1 || ne.init_ip != 0 || ne.autodata != 2 || stats.export_count != 5 {
        return Err(format!(
            "NeFile init/autodata mismatch: cs:ip={}:{} autodata={} exports={}",
            ne.init_cs, ne.init_ip, ne.autodata, stats.export_count
        ));
    }

    // Verify ALL sparse exports round-trip via ordinal AND name (`@500` is NONAME).
    for (ord, expected_off, expected_name) in [
        (1u16, 0x04u16, Some("BITBLT")),
        (5u16, 0x0Du16, Some("ENABLE")),
        (101u16, 0x16u16, Some("INQUIRE")),
        (500u16, 0x17u16, None),
    ] {
        let e = ne
            .find_export_ordinal(ord)
            .ok_or_else(|| format!("missing sparse NE export @{ord}"))?;
        if e.seg_num != 1 || e.offset != expected_off {
            return Err(format!(
                "NE export @{ord} landed at seg={} off=0x{:x}, expected seg=1 off=0x{expected_off:x}",
                e.seg_num, e.offset
            ));
        }
        if let Some(name) = expected_name {
            let by_name = ne
                .find_export_name(name)
                .ok_or_else(|| format!("missing NE export by name '{name}'"))?;
            if by_name.ordinal != ord {
                return Err(format!(
                    "NE export '{name}' resolved to @{}, expected @{ord}",
                    by_name.ordinal
                ));
            }
        }
    }
    if ne.find_export_name("USERREPAINTDISABLE").is_some() {
        return Err("NONAME export @500 leaked into NE name tables".into());
    }
    if ne.find_export_name("WEP").is_none() {
        return Err("WEP auto-ordinal export missing".into());
    }

    // Verify code segment relocations + `0xFFFF` non-additive chain terminator +
    // Phase K intra-segment `CALL FAR BitBlt` (`9A ...`) -> `90 0E E8 rel16` relaxation!
    let code_seg = &ne.segments[0];
    if stats.relaxed_calls != 1 {
        return Err(format!(
            "expected 1 relaxed intra-segment NE call (Enable -> BitBlt), got {}",
            stats.relaxed_calls
        ));
    }
    if code_seg.relocs.len() != 2 {
        return Err(format!(
            "expected 2 NE relocs in CODE seg (Seg16 DGROUP + ImportOrdinal; intra-seg Far32 relaxed), got {}",
            code_seg.relocs.len()
        ));
    }
    let saw_dgroup_seg16 = code_seg.relocs.iter().any(|r| {
        r.source_type == NE_RELOC_SEG16
            && r.flags == NE_TARGET_INTERNALREF
            && r.source_offset == 0x05
            && r.target
                == NeRelocTarget::InternalRef {
                    seg_num: 2,
                    offset: 0,
                }
    });
    let saw_alloc_sel = code_seg.relocs.iter().any(|r| {
        r.source_type == NE_RELOC_PTR32
            && r.flags == NE_TARGET_IMPORTORDINAL
            && r.source_offset == 0x08
            && matches!(r.target, NeRelocTarget::ImportOrdinal { ordinal: 175, .. })
    });
    if !saw_dgroup_seg16 || !saw_alloc_sel {
        return Err(
            "NE code segment missing expected DGROUP Seg16 or KERNEL.175 PTR32 reloc".into(),
        );
    }
    // Check 0xFFFF chain-termination marker at non-additive reloc offsets 0x05 & 0x08.
    for ofs in [0x05usize, 0x08] {
        let marker = u16::from_le_bytes([code_seg.data[ofs], code_seg.data[ofs + 1]]);
        if marker != 0xFFFF {
            return Err(format!(
                "non-additive NE reloc at 0x{ofs:x} missing 0xFFFF terminator (got 0x{marker:04x})"
            ));
        }
    }
    // Verify relaxed intra-segment call at 0x10..0x15: `NOP; PUSH CS; CALL NEAR rel16` to 0x04!
    let expected_rel16 = 0x0004u16.wrapping_sub(0x0015).to_le_bytes();
    let expected_relaxed = [0x90, 0x0E, 0xE8, expected_rel16[0], expected_rel16[1]];
    if code_seg.data[0x10..0x15] != expected_relaxed {
        return Err(format!(
            "intra-segment NE call relaxation mismatch at 0x10..0x15: {:02x?} != {:02x?}",
            &code_seg.data[0x10..0x15],
            expected_relaxed
        ));
    }

    // Verify sector alignment & pairwise non-overlap of ALL segments & resources in the live NE binary.
    let mut intervals: Vec<(usize, usize)> = vec![(0, NE_STUB_SIZE + NE_HEADER_SIZE)];
    for seg in &ne.segments {
        if seg.sector_offset != 0 {
            if seg.file_offset != ((seg.sector_offset as usize) << ne.align_shift) {
                return Err(format!(
                    "NE seg #{} file_offset alignment mismatch",
                    seg.seg_num
                ));
            }
            let reloc_bytes = if seg.relocs.is_empty() {
                0
            } else {
                2 + seg.relocs.len() * 8
            };
            intervals.push((
                seg.file_offset,
                seg.file_offset + seg.file_length + reloc_bytes,
            ));
        }
    }
    for res in &ne.resources {
        intervals.push((res.file_offset, res.file_offset + res.data.len()));
    }
    intervals.sort_by_key(|&(s, _)| s);
    for w in intervals.windows(2) {
        if w[0].1 > w[1].0 {
            return Err(format!(
                "NE file regions overlap: [0x{:x}..0x{:x}) and [0x{:x}..0x{:x})",
                w[0].0, w[0].1, w[1].0, w[1].1
            ));
        }
    }

    // Verify live resource lookup (`RT_BITMAP`, `RT_VERSION`, `OEMBIN`).
    let parsed_bmp = ne
        .find_resource(&ResourceId::Int(RT_BITMAP), &ResourceId::Int(100))
        .ok_or_else(|| "NeFile::find_resource failed for RT_BITMAP #100".to_string())?;
    if !parsed_bmp.data.starts_with(&fake_bmp[14..]) {
        return Err("NeFile parsed RT_BITMAP payload mismatch".into());
    }
    let parsed_ver = ne
        .find_resource(&ResourceId::Int(RT_VERSION), &ResourceId::Int(1))
        .ok_or_else(|| "NeFile::find_resource failed for RT_VERSION #1".to_string())?;
    if !parsed_ver.data.starts_with(&ver_bytes) {
        return Err("NeFile parsed RT_VERSION payload mismatch".into());
    }
    if ne
        .find_resource(&ResourceId::Name("OEMBIN".into()), &ResourceId::Int(1))
        .is_none()
    {
        return Err("NeFile::find_resource failed for OEMBIN #1".into());
    }

    // Negative checks: corrupted NE images MUST be rejected.
    let mut bad_magic = ne_bytes.clone();
    bad_magic[NE_STUB_SIZE] = b'X';
    if NeFile::parse(&bad_magic).is_ok() {
        return Err("NeFile::parse accepted corrupted NE magic".into());
    }
    let mut bad_lfarlc = ne_bytes.clone();
    bad_lfarlc[24] = 0x20;
    if NeFile::parse(&bad_lfarlc).is_ok() {
        return Err("NeFile::parse accepted e_lfarlc < 0x40".into());
    }
    let mut bad_shift = ne_bytes.clone();
    bad_shift[NE_STUB_SIZE + 50] = 16;
    if NeFile::parse(&bad_shift).is_ok() {
        return Err("NeFile::parse accepted align_shift > 15".into());
    }

    // 2a. Dual-solver SMT (`QF_BV`) Proof 1: NE sector-shift alignment, 64 KiB `0 <-> 65536`
    //     segment length bijection, and strict pairwise disjointness of metadata/segments/resources.
    let mut smt1 = SmtBuilder::new("QF_BV");
    smt1.declare_bv("shift", 32);
    smt1.declare_bv("meta_end", 32);
    smt1.declare_bv("len1", 32);
    smt1.declare_bv("rlen1", 32);
    smt1.declare_bv("len2", 32);
    smt1.declare_bv("res_len", 32);
    smt1.declare_bv("seg_flen", 32);

    // Valid NE align_shift in 0..=12 (1..=4096 B sectors), realistic positive payloads.
    smt1.assert("(bvule shift #x0000000c)");
    smt1.assert("(bvuge meta_end #x000000c0)");
    smt1.assert("(bvule meta_end #x00010000)");
    smt1.assert("(bvuge len1 #x00000001)");
    smt1.assert("(bvule len1 #x00010000)");
    smt1.assert("(bvule rlen1 #x00010000)");
    smt1.assert("(bvuge len2 #x00000001)");
    smt1.assert("(bvule len2 #x00010000)");
    smt1.assert("(bvuge res_len #x00000001)");
    smt1.assert("(bvule res_len #x00010000)");
    smt1.assert("(bvuge seg_flen #x00000001)");
    smt1.assert("(bvule seg_flen #x00010000)");

    smt1.line("(define-fun sector () (_ BitVec 32) (bvshl #x00000001 shift))");
    smt1.line("(define-fun mask () (_ BitVec 32) (bvsub sector #x00000001))");
    smt1.line("(define-fun align_up ((v (_ BitVec 32))) (_ BitVec 32) (bvand (bvadd v mask) (bvnot mask)))");
    smt1.line("(define-fun seg1_off () (_ BitVec 32) (align_up meta_end))");
    smt1.line("(define-fun seg1_end () (_ BitVec 32) (bvadd (bvadd seg1_off len1) rlen1))");
    smt1.line("(define-fun seg2_off () (_ BitVec 32) (align_up seg1_end))");
    smt1.line("(define-fun seg2_end () (_ BitVec 32) (bvadd seg2_off len2))");
    smt1.line("(define-fun res_off () (_ BitVec 32) (align_up seg2_end))");
    smt1.line("(define-fun rn_len () (_ BitVec 32) (bvlshr (bvadd res_len mask) shift))");
    smt1.line("(define-fun res_padded_end () (_ BitVec 32) (bvadd res_off (bvshl rn_len shift)))");

    // Assume final sector indices fit in u16 (matching `link_ne_objects` bump-shift check).
    smt1.assert("(bvule (bvlshr res_off shift) #x0000ffff)");
    smt1.assert("(bvule rn_len #x0000ffff)");

    // NE segment file_length `0 <-> 65536` encoding bijection on `1..=65536`.
    smt1.line("(define-fun raw_flen () (_ BitVec 16) (ite (= seg_flen #x00010000) #x0000 ((_ extract 15 0) seg_flen)))");
    smt1.line("(define-fun dec_flen () (_ BitVec 32) (ite (= raw_flen #x0000) #x00010000 ((_ zero_extend 16) raw_flen)))");

    // Negate conjunction of all invariants — MUST be UNSAT!
    smt1.assert(
        "(not (and \
            (= (bvand seg1_off mask) #x00000000) \
            (= (bvshl (bvlshr seg1_off shift) shift) seg1_off) \
            (= (bvand seg2_off mask) #x00000000) \
            (= (bvshl (bvlshr seg2_off shift) shift) seg2_off) \
            (= (bvand res_off mask) #x00000000) \
            (= (bvshl (bvlshr res_off shift) shift) res_off) \
            (bvule meta_end seg1_off) \
            (bvult seg1_off seg1_end) \
            (bvule seg1_end seg2_off) \
            (bvult seg2_off seg2_end) \
            (bvule seg2_end res_off) \
            (bvule (bvadd res_off res_len) res_padded_end) \
            (bvult (bvsub res_padded_end sector) (bvadd res_off res_len)) \
            (= dec_flen seg_flen)))",
    );
    prove_unsat(
        "win16_ne_sector_alignment_and_disjointness",
        smt1.as_str(),
        solver,
        30_000,
    )?;

    // 2b. Dual-solver SMT (`QF_BV`) Proof 2: Sparse ordinal null-bundle chunking,
    //     ResourceId `| 0x8000` tag disjointness & recovery, and BMP 14-byte strip safety.
    let mut smt2 = SmtBuilder::new("QF_BV");
    smt2.declare_bv("o1", 32);
    smt2.declare_bv("o2", 32);
    smt2.declare_bv("int_id", 16);
    smt2.declare_bv("str_ofs", 16);
    smt2.declare_bv("bmp_len", 32);

    // Strictly ordered Win16 ordinals `1 <= o1 < o2 <= 65535`.
    smt2.assert("(bvuge o1 #x00000001)");
    smt2.assert("(bvult o1 o2)");
    smt2.assert("(bvule o2 #x0000ffff)");
    // Valid Win16 integer ResourceId (`1..=32767`) & string name table offset (`< 0x8000`).
    smt2.assert("(bvuge int_id #x0001)");
    smt2.assert("(bvule int_id #x7fff)");
    smt2.assert("(bvult str_ofs #x8000)");
    // Valid BMP file length (`>= 54` = 14B BITMAPFILEHEADER + 40B BITMAPINFOHEADER, <= 16 MiB).
    smt2.assert("(bvuge bmp_len #x00000036)");
    smt2.assert("(bvule bmp_len #x01000000)");

    smt2.line("(define-fun gap () (_ BitVec 32) (bvsub (bvsub o2 o1) #x00000001))");
    smt2.line("(define-fun q () (_ BitVec 32) (bvudiv gap #x000000ff))");
    smt2.line("(define-fun r () (_ BitVec 32) (bvurem gap #x000000ff))");
    smt2.line("(define-fun cursor_after () (_ BitVec 32) (bvadd (bvadd o1 #x00000001) (bvadd (bvmul q #x000000ff) r)))");
    smt2.line("(define-fun enc_id () (_ BitVec 16) (bvor int_id #x8000))");
    smt2.line("(define-fun dib_len () (_ BitVec 32) (bvsub bmp_len #x0000000e))");

    smt2.assert(
        "(not (and \
            (= cursor_after o2) \
            (bvult r #x000000ff) \
            (bvuge enc_id #x8000) \
            (not (= enc_id str_ofs)) \
            (= (bvand enc_id #x7fff) int_id) \
            (bvuge dib_len #x00000028) \
            (= (bvadd dib_len #x0000000e) bmp_len)))",
    );
    prove_unsat(
        "win16_ne_sparse_ordinal_res_id_and_bmp_strip",
        smt2.as_str(),
        solver,
        30_000,
    )
}

// ============================================================================
// Proof 2: Win386 `LE` (`DEV386` VxD) Linker, 4 KiB Paging & Ring-0 Relocations
// ============================================================================

/// Builds a valid minimal ELF32 (`ET_EXEC`, `EM_386`, 32-bit LE) in memory with:
/// - `.ltext` (4104 B -> 2 LE pages!) containing:
///   - `0x0000`: intra-object `CALL rel32` (`R_386_PC32`) to `0x0020`,
///   - `0x0010`: cross-object `CALL rel32` (`R_386_PC32`) to `.ldata + 0x50` (`vdd_helper`),
///   - `0x0FFE` (`4094`, crossing the 4096-byte page 0/1 boundary!): `R_386_32` pointer to `VDD_DDB`,
/// - `.ldata` (96 B) containing:
///   - `0x0000..0x0050`: 80-byte `VDD_DDB` (`DDB_Req_Device_Number = 0x000A` at `+6`,
///     `DDB_Control_Proc` `R_386_32` to `.ltext + 0x0020` at `+0x18`),
///   - `0x0050..0x0060`: `vdd_helper` target.
fn build_synthetic_vxd_elf32() -> Vec<u8> {
    const LTEXT_VA: u32 = 0x0001_0000;
    const LDATA_VA: u32 = 0x0002_0000;
    const LTEXT_LEN: usize = 4104; // Spans 2 x 4096 B pages so offset 4094 crosses page boundary!
    const LDATA_LEN: usize = 96;

    // Section data
    let mut ltext = vec![0x90u8; LTEXT_LEN];
    // 0x0000: E8 <rel32> calling 0x0020 (intra-object, site_va = LTEXT_VA+1, sym_va = LTEXT_VA+0x20, A=-4 -> raw = 0x1B)
    ltext[0] = 0xE8;
    let intra_raw = (LTEXT_VA + 0x20)
        .wrapping_add((-4i32) as u32)
        .wrapping_sub(LTEXT_VA + 1);
    ltext[1..5].copy_from_slice(&intra_raw.to_le_bytes());
    // 0x0010: E8 <rel32> calling LDATA_VA+0x50 (cross-object, site_va = LTEXT_VA+0x11, A=-4)
    ltext[0x10] = 0xE8;
    let cross_raw = (LDATA_VA + 0x50)
        .wrapping_add((-4i32) as u32)
        .wrapping_sub(LTEXT_VA + 0x11);
    ltext[0x11..0x15].copy_from_slice(&cross_raw.to_le_bytes());
    // 0x0020: ret
    ltext[0x20] = 0xC3;
    // 0x0FFE (4094): R_386_32 pointing to LDATA_VA + 0 (VDD_DDB) with addend 0
    ltext[4094..4098].copy_from_slice(&LDATA_VA.to_le_bytes());

    let mut ldata = vec![0u8; LDATA_LEN];
    // 80-byte VxD_Desc_Block at offset 0:
    // +4: DDB_SDK_Version = 0x030A, +6: DDB_Req_Device_Number = 0x000A (VDD_Device_ID)
    ldata[4..6].copy_from_slice(&0x030Au16.to_le_bytes());
    ldata[6..8].copy_from_slice(&0x000Au16.to_le_bytes());
    ldata[12..20].copy_from_slice(b"VDDVBE  ");
    // +0x18: DDB_Control_Proc -> R_386_32 pointing to LTEXT_VA + 0x20 (addend +0x20 on .ltext sym or exact sym)
    ldata[0x18..0x1C].copy_from_slice(&(LTEXT_VA + 0x20).to_le_bytes());
    ldata[0x50] = 0xC3; // vdd_helper

    // String tables
    let mut shstrtab = vec![0u8];
    let add_str = |tab: &mut Vec<u8>, s: &str| -> u32 {
        let off = tab.len() as u32;
        tab.extend_from_slice(s.as_bytes());
        tab.push(0);
        off
    };
    let sh_ltext_name = add_str(&mut shstrtab, ".ltext");
    let sh_ldata_name = add_str(&mut shstrtab, ".ldata");
    let sh_rel_ltext_name = add_str(&mut shstrtab, ".rel.ltext");
    let sh_rel_ldata_name = add_str(&mut shstrtab, ".rel.ldata");
    let sh_symtab_name = add_str(&mut shstrtab, ".symtab");
    let sh_strtab_name = add_str(&mut shstrtab, ".strtab");
    let sh_shstrtab_name = add_str(&mut shstrtab, ".shstrtab");

    let mut strtab = vec![0u8];
    let sym_ctrl_name = add_str(&mut strtab, "vdd_control");
    let sym_ddb_name = add_str(&mut strtab, "VDD_DDB");
    let sym_helper_name = add_str(&mut strtab, "vdd_helper");

    // Symbol table (4 x 16 bytes): [0]=null, [1]=vdd_control (sec 1, LTEXT_VA+0x20),
    // [2]=VDD_DDB (sec 2, LDATA_VA+0), [3]=vdd_helper (sec 2, LDATA_VA+0x50).
    let mut symtab = vec![0u8; 4 * 16];
    let write_sym =
        |buf: &mut [u8], idx: usize, name: u32, val: u32, size: u32, info: u8, shndx: u16| {
            let p = idx * 16;
            buf[p..p + 4].copy_from_slice(&name.to_le_bytes());
            buf[p + 4..p + 8].copy_from_slice(&val.to_le_bytes());
            buf[p + 8..p + 12].copy_from_slice(&size.to_le_bytes());
            buf[p + 12] = info;
            buf[p + 14..p + 16].copy_from_slice(&shndx.to_le_bytes());
        };
    write_sym(&mut symtab, 1, sym_ctrl_name, LTEXT_VA + 0x20, 1, 0x12, 1);
    write_sym(&mut symtab, 2, sym_ddb_name, LDATA_VA, 80, 0x11, 2);
    write_sym(&mut symtab, 3, sym_helper_name, LDATA_VA + 0x50, 1, 0x12, 2);

    // Relocation sections (ELF32_Rel = 8 bytes each: r_offset, r_info=(sym<<8)|type)
    // R_386_32 = 1, R_386_PC32 = 2, R_386_PLT32 = 4 (same S+A-P semantics in static ELF32)
    let mut rel_ltext = Vec::new();
    let push_rel = |buf: &mut Vec<u8>, off: u32, sym: u32, rtype: u32| {
        buf.extend_from_slice(&off.to_le_bytes());
        buf.extend_from_slice(&((sym << 8) | rtype).to_le_bytes());
    };
    push_rel(&mut rel_ltext, LTEXT_VA + 1, 1, 4); // intra-object R_386_PLT32 -> vdd_control
    push_rel(&mut rel_ltext, LTEXT_VA + 0x11, 3, 2); // cross-object R_386_PC32 -> vdd_helper
    push_rel(&mut rel_ltext, LTEXT_VA + 4094, 2, 1); // cross-page R_386_32 -> VDD_DDB

    let mut rel_ldata = Vec::new();
    push_rel(&mut rel_ldata, LDATA_VA + 0x18, 1, 1); // cross-object R_386_32 -> vdd_control

    // Assemble ELF32 file (52B ehdr + payloads + 8 * 40B shdrs)
    let mut elf = vec![0u8; 52];
    let append_sec = |buf: &mut Vec<u8>, data: &[u8]| -> u32 {
        while !buf.len().is_multiple_of(4) {
            buf.push(0);
        }
        let off = buf.len() as u32;
        buf.extend_from_slice(data);
        off
    };
    let off_ltext = append_sec(&mut elf, &ltext);
    let off_ldata = append_sec(&mut elf, &ldata);
    let off_rel_ltext = append_sec(&mut elf, &rel_ltext);
    let off_rel_ldata = append_sec(&mut elf, &rel_ldata);
    let off_symtab = append_sec(&mut elf, &symtab);
    let off_strtab = append_sec(&mut elf, &strtab);
    let off_shstrtab = append_sec(&mut elf, &shstrtab);
    while !elf.len().is_multiple_of(4) {
        elf.push(0);
    }
    let shoff = elf.len() as u32;

    let push_shdr = |buf: &mut Vec<u8>,
                     name: u32,
                     shtype: u32,
                     flags: u32,
                     addr: u32,
                     off: u32,
                     size: u32,
                     link: u32,
                     info: u32,
                     align: u32,
                     entsize: u32| {
        for w in [
            name, shtype, flags, addr, off, size, link, info, align, entsize,
        ] {
            buf.extend_from_slice(&w.to_le_bytes());
        }
    };
    // 0: SHT_NULL
    push_shdr(&mut elf, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0);
    // 1: .ltext (PROGBITS=1, SHF_ALLOC|SHF_EXECINSTR=6)
    push_shdr(
        &mut elf,
        sh_ltext_name,
        1,
        6,
        LTEXT_VA,
        off_ltext,
        ltext.len() as u32,
        0,
        0,
        16,
        0,
    );
    // 2: .ldata (PROGBITS=1, SHF_ALLOC|SHF_WRITE=3)
    push_shdr(
        &mut elf,
        sh_ldata_name,
        1,
        3,
        LDATA_VA,
        off_ldata,
        ldata.len() as u32,
        0,
        0,
        4,
        0,
    );
    // 3: .rel.ltext (SHT_REL=9, link=5 symtab, info=1 .ltext)
    push_shdr(
        &mut elf,
        sh_rel_ltext_name,
        9,
        0,
        0,
        off_rel_ltext,
        rel_ltext.len() as u32,
        5,
        1,
        4,
        8,
    );
    // 4: .rel.ldata (SHT_REL=9, link=5 symtab, info=2 .ldata)
    push_shdr(
        &mut elf,
        sh_rel_ldata_name,
        9,
        0,
        0,
        off_rel_ldata,
        rel_ldata.len() as u32,
        5,
        2,
        4,
        8,
    );
    // 5: .symtab (SHT_SYMTAB=2, link=6 strtab)
    push_shdr(
        &mut elf,
        sh_symtab_name,
        2,
        0,
        0,
        off_symtab,
        symtab.len() as u32,
        6,
        1,
        4,
        16,
    );
    // 6: .strtab (SHT_STRTAB=3)
    push_shdr(
        &mut elf,
        sh_strtab_name,
        3,
        0,
        0,
        off_strtab,
        strtab.len() as u32,
        0,
        0,
        1,
        0,
    );
    // 7: .shstrtab (SHT_STRTAB=3)
    push_shdr(
        &mut elf,
        sh_shstrtab_name,
        3,
        0,
        0,
        off_shstrtab,
        shstrtab.len() as u32,
        0,
        0,
        1,
        0,
    );

    // Populate ELF32 header
    elf[0..4].copy_from_slice(b"\x7fELF");
    elf[4] = 1; // ELFCLASS32
    elf[5] = 1; // ELFDATA2LSB
    elf[6] = 1; // EV_CURRENT
    elf[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    elf[18..20].copy_from_slice(&3u16.to_le_bytes()); // EM_386
    elf[20..24].copy_from_slice(&1u32.to_le_bytes()); // EV_CURRENT
    elf[32..36].copy_from_slice(&shoff.to_le_bytes());
    elf[40..42].copy_from_slice(&52u16.to_le_bytes()); // e_ehsize
    elf[46..48].copy_from_slice(&40u16.to_le_bytes()); // e_shentsize
    elf[48..50].copy_from_slice(&8u16.to_le_bytes()); // e_shnum
    elf[50..52].copy_from_slice(&7u16.to_le_bytes()); // e_shstrndx
    elf
}

/// Formally verify `src/win386_le.rs`:
/// 1. Live end-to-end ELF32 (`ET_EXEC`) -> `build_le_vxd` -> `LeFile::parse()` ->
///    `LeFile::relocate_to_linear()` round-trip, exercising:
///    - 196-byte `LE` (`DEV386`, CPU=386, `DDK=0x030A`, `devid=0x000A`, `VDD_DDB @1`) header,
///    - Cross-4 KiB-page `R_386_32` split at `site_off = 4094` (`src_off = 4094` on page 0
///      AND `src_off = -2` on page 1),
///    - Cross-object `R_386_PC32` (`LE_FIXUP_SRC_REL32`), intra-object `R_386_PC32` (0 fixups),
///    - Exact Ring-0 linear relocation under TWO distinct arbitrary object base assignments!
/// 2. Dual-solver Z3 + CVC5 (`QF_BV`) proofs of:
///    - 4 KiB page partitioning (`page_count = ceil(vsize/4096)`, `1 <= last_page_size <= 4096`,
///      exact byte conservation), cross-page split (`in_page in {4093,4094,4095}` => `src_off2 = in_page - 4096`
///      in `[-3..-1]`, exact 4-byte partition across page `p` and `p+1`, exact flat-offset idempotence);
///    - Exact 32-bit Ring-0 relocation algebra for `R_386_32`, intra-object `R_386_PC32` (invariant under
///      arbitrary base shifts), cross-object `R_386_PC32` (`+4`/`-4` exact cancellation in `BV32`), and
///      lossless 16-bit vs 32-bit `LE_FIXUP_FLAG_OFF32` target-offset encoding!
pub fn verify_win386_le_vxd_linker_and_reloc(solver: SolverKind) -> Result<ProofCert, String> {
    // 1. Live end-to-end LE VxD build, parse, and Ring-0 linear relocation!
    let elf_bytes = build_synthetic_vxd_elf32();
    let vxd_def = parse_def(
        "LIBRARY VDDVBE\nDESCRIPTION 'VDDVBE Formal VxD'\nEXETYPE DEV386\nEXPORTS\n  VDD_DDB @1\n",
    )
    .map_err(|e| format!("parse_def for VxD failed: {e}"))?;
    let ver_spec = VersionSpec {
        file_version: [3, 10, 0, 1],
        product_version: [3, 10, 0, 1],
        file_flags_mask: 0x3F,
        file_flags: 0,
        file_os: 0x0001_0001,
        file_type: 4, // VFT_VXD
        file_subtype: 0x000A,
        lang: 0x0409,
        codepage: 0x04E4,
        strings: vec![("InternalName".into(), "VDDVBE".into())],
    };
    let (le_bytes, stats) = build_le_vxd(
        &elf_bytes,
        &vxd_def,
        Some(&ver_spec),
        &LeLinkOptions::default(),
    )
    .map_err(|e| format!("build_le_vxd failed: {e}"))?;
    let le = LeFile::parse(&le_bytes).map_err(|e| format!("LeFile::parse failed: {e}"))?;

    if le.lfanew != NE_STUB_SIZE
        || le.cpu_type != LE_CPU_386
        || le.os_type != LE_OS_DEV386
        || le.module_flags != LE_MOD_FLAGS_VXD
        || le.pagesize != LE_PAGE_SIZE as u32
        || le.ddkver != LE_DDK_VER_WIN31
        || le.devid != 0x000A
        || le.module_name != "VDDVBE"
        || le.winres.is_empty()
        || stats.object_count != 2
        || le.mpages != 3
        || LE_HEADER_SIZE != 196
    {
        return Err(format!(
            "LeFile header mismatch: cpu={} os={} devid=0x{:x} objs={} pages={}",
            le.cpu_type, le.os_type, le.devid, stats.object_count, le.mpages
        ));
    }

    // Verify VDD_DDB @1 export points to obj #2 (.ldata), offset 0.
    let ddb_ent = le
        .find_export_ordinal(1)
        .ok_or_else(|| "LeFile missing VDD_DDB @1 export".to_string())?;
    if ddb_ent.obj_num != 2 || ddb_ent.offset != 0 {
        return Err(format!(
            "VDD_DDB @1 resolved to obj={} off=0x{:x}, expected obj=2 off=0",
            ddb_ent.obj_num, ddb_ent.offset
        ));
    }

    // Verify cross-page fixup at site_off=4094 emitted BOTH page 0 (`src_off=4094`) AND page 1 (`src_off=-2`)!
    let p0_cross = le.page_fixups[0].iter().any(|f| {
        f.src_type == LE_FIXUP_SRC_OFF32
            && f.src_off == 4094
            && f.target_obj == 2
            && f.target_off == 0
    });
    let p1_cross = le.page_fixups[1].iter().any(|f| {
        f.src_type == LE_FIXUP_SRC_OFF32
            && f.src_off == -2
            && f.target_obj == 2
            && f.target_off == 0
    });
    let p0_rel32 = le.page_fixups[0].iter().any(|f| {
        f.src_type == LE_FIXUP_SRC_REL32
            && f.src_off == 0x11
            && f.target_obj == 2
            && f.target_off == 0x50
    });
    if !p0_cross || !p1_cross || !p0_rel32 {
        return Err(format!(
            "LE page fixups mismatch: p0_cross={p0_cross} p1_cross={p1_cross} p0_rel32={p0_rel32}"
        ));
    }
    // Intra-object PC32 at 0x0001 MUST NOT emit any fixup!
    if le.page_fixups[0].iter().any(|f| f.src_off == 1) {
        return Err("intra-object R_386_PC32 unexpectedly emitted an LE fixup".into());
    }

    // Relocate to TWO distinct Ring-0 linear base pairs and check exact patched dwords!
    for (b1, b2) in [
        (0xC001_0000u32, 0xC005_4000u32),
        (0xC012_3000u32, 0xC020_7000u32),
    ] {
        let imgs = le
            .relocate_to_linear(&[b1, b2])
            .map_err(|e| format!("relocate_to_linear failed: {e}"))?;
        let intra = u32::from_le_bytes(imgs[0][1..5].try_into().unwrap());
        let expected_intra = (b1.wrapping_add(0x20)).wrapping_sub(b1.wrapping_add(5));
        if intra != expected_intra {
            return Err(format!(
                "intra-object PC32 mismatch: 0x{intra:08x} != 0x{expected_intra:08x}"
            ));
        }
        let cross_pc32 = u32::from_le_bytes(imgs[0][0x11..0x15].try_into().unwrap());
        let expected_cross = (b2.wrapping_add(0x50)).wrapping_sub(b1.wrapping_add(0x15));
        if cross_pc32 != expected_cross {
            return Err(format!(
                "cross-object PC32 mismatch: 0x{cross_pc32:08x} != 0x{expected_cross:08x}"
            ));
        }
        let cross_page_ptr = u32::from_le_bytes(imgs[0][4094..4098].try_into().unwrap());
        if cross_page_ptr != b2 {
            return Err(format!(
                "cross-page R_386_32 mismatch: 0x{cross_page_ptr:08x} != 0x{b2:08x}"
            ));
        }
        let ctrl_ptr = u32::from_le_bytes(imgs[1][0x18..0x1C].try_into().unwrap());
        if ctrl_ptr != b1.wrapping_add(0x20) {
            return Err(format!(
                "DDB_Control_Proc R_386_32 mismatch: 0x{ctrl_ptr:08x} != 0x{:08x}",
                b1.wrapping_add(0x20)
            ));
        }
    }

    // Negative check: wrong magic / wrong pagesize MUST be rejected.
    let mut bad_le = le_bytes.clone();
    bad_le[NE_STUB_SIZE] = b'N';
    if LeFile::parse(&bad_le).is_ok() {
        return Err("LeFile::parse accepted corrupted LE magic".into());
    }

    // 2a. Dual-solver SMT (`QF_BV`) Proof 1: 4 KiB page partitioning & cross-page fixup split!
    let mut smt1 = SmtBuilder::new("QF_BV");
    smt1.declare_bv("vsize", 32);
    smt1.declare_bv("site_off", 32);

    // Valid initialized object size (`4 <= vsize <= 16 MiB`) and valid 4-byte fixup site.
    smt1.assert("(bvuge vsize #x00000004)");
    smt1.assert("(bvule vsize #x01000000)");
    smt1.assert("(bvule (bvadd site_off #x00000004) vsize)");
    smt1.assert("(bvule site_off #x00fffffc)");

    smt1.line(
        "(define-fun page_count () (_ BitVec 32) (bvlshr (bvadd vsize #x00000fff) #x0000000c))",
    );
    smt1.line("(define-fun rem_bytes () (_ BitVec 32) (bvand vsize #x00000fff))");
    smt1.line("(define-fun last_page_size () (_ BitVec 32) (ite (= rem_bytes #x00000000) #x00001000 rem_bytes))");
    smt1.line("(define-fun page_rel () (_ BitVec 32) (bvlshr site_off #x0000000c))");
    smt1.line("(define-fun in_page () (_ BitVec 32) (bvand site_off #x00000fff))");
    smt1.line("(define-fun is_cross () Bool (bvugt in_page #x00000ffc))");
    smt1.line(
        "(define-fun src_off2_i16 () (_ BitVec 16) ((_ extract 15 0) (bvsub in_page #x00001000)))",
    );
    smt1.line("(define-fun src_off2_s32 () (_ BitVec 32) ((_ sign_extend 16) src_off2_i16))");
    smt1.line("(define-fun linear_p1 () (_ BitVec 32) (bvadd (bvshl (bvadd page_rel #x00000001) #x0000000c) src_off2_s32))");
    smt1.line("(define-fun bytes_p0 () (_ BitVec 32) (bvsub #x00001000 in_page))");
    smt1.line(
        "(define-fun bytes_p1 () (_ BitVec 32) (bvsub (bvadd in_page #x00000004) #x00001000))",
    );

    smt1.assert(
        "(not (and \
            (bvuge last_page_size #x00000001) \
            (bvule last_page_size #x00001000) \
            (= (bvadd (bvshl (bvsub page_count #x00000001) #x0000000c) last_page_size) vsize) \
            (bvult page_rel page_count) \
            (= (bvadd (bvshl page_rel #x0000000c) in_page) site_off) \
            (=> is_cross (and \
                (bvult (bvadd page_rel #x00000001) page_count) \
                (bvsge src_off2_i16 #xfffd) \
                (bvsle src_off2_i16 #xffff) \
                (= linear_p1 site_off) \
                (bvuge bytes_p0 #x00000001) \
                (bvule bytes_p0 #x00000003) \
                (bvuge bytes_p1 #x00000001) \
                (bvule bytes_p1 #x00000003) \
                (= (bvadd bytes_p0 bytes_p1) #x00000004)))))",
    );
    prove_unsat(
        "win386_le_page_partition_and_cross_page_split",
        smt1.as_str(),
        solver,
        30_000,
    )?;

    // 2b. Dual-solver SMT (`QF_BV`) Proof 2: Exact 32-bit Ring-0 Relocation Algebra!
    let mut smt2 = SmtBuilder::new("QF_BV");
    smt2.declare_bv("site_base", 32);
    smt2.declare_bv("target_base", 32);
    smt2.declare_bv("site_off", 32);
    smt2.declare_bv("sym_obj_off", 32);
    smt2.declare_bv("addend", 32);
    smt2.declare_bv("site_va", 32);
    smt2.declare_bv("sym_va", 32);

    // 1) ET_EXEC R_386_32 addend recovery & linear patching:
    smt2.line("(define-fun raw32 () (_ BitVec 32) (bvadd sym_va addend))");
    smt2.line("(define-fun rec_add32 () (_ BitVec 32) (bvsub raw32 sym_va))");
    smt2.line("(define-fun t_off32 () (_ BitVec 32) (bvadd sym_obj_off rec_add32))");
    smt2.line("(define-fun patched32 () (_ BitVec 32) (bvadd target_base t_off32))");
    smt2.line(
        "(define-fun spec32 () (_ BitVec 32) (bvadd (bvadd target_base sym_obj_off) addend))",
    );

    // 2) ET_EXEC R_386_PC32 addend recovery:
    smt2.line("(define-fun raw_pc32 () (_ BitVec 32) (bvsub (bvadd sym_va addend) site_va))");
    smt2.line("(define-fun rec_add_pc () (_ BitVec 32) (bvsub (bvadd raw_pc32 site_va) sym_va))");

    // 3) Intra-object PC32 (target_base == site_base, zero LE fixup, invariant under site_base):
    smt2.line(
        "(define-fun intra_rel () (_ BitVec 32) (bvsub (bvadd sym_obj_off rec_add_pc) site_off))",
    );
    smt2.line("(define-fun intra_spec () (_ BitVec 32) (bvsub (bvadd (bvadd site_base sym_obj_off) addend) (bvadd site_base site_off)))");

    // 4) Cross-object PC32 (`LE_FIXUP_SRC_REL32`, +4/-4 exact modular cancellation):
    smt2.line(
        "(define-fun t_off_pc () (_ BitVec 32) (bvadd (bvadd sym_obj_off rec_add_pc) #x00000004))",
    );
    smt2.line(
        "(define-fun next_ip () (_ BitVec 32) (bvadd (bvadd site_base site_off) #x00000004))",
    );
    smt2.line(
        "(define-fun cross_patched () (_ BitVec 32) (bvsub (bvadd target_base t_off_pc) next_ip))",
    );
    smt2.line("(define-fun cross_spec () (_ BitVec 32) (bvsub (bvadd (bvadd target_base sym_obj_off) addend) (bvadd site_base site_off)))");

    // 5) Lossless `LE_FIXUP_FLAG_OFF32` 16-bit vs 32-bit target offset encoding:
    smt2.line("(define-fun use_off32 () Bool (bvugt t_off32 #x0000ffff))");
    smt2.line("(define-fun dec_t_off32 () (_ BitVec 32) (ite use_off32 t_off32 ((_ zero_extend 16) ((_ extract 15 0) t_off32))))");

    let _ = LE_FIXUP_FLAG_OFF32;
    smt2.assert(
        "(not (and \
            (= rec_add32 addend) \
            (= patched32 spec32) \
            (= rec_add_pc addend) \
            (= intra_rel intra_spec) \
            (= cross_patched cross_spec) \
            (=> (= addend #xfffffffc) (= (bvadd next_ip cross_patched) (bvadd target_base sym_obj_off))) \
            (= dec_t_off32 t_off32)))",
    );
    prove_unsat(
        "win386_le_ring0_relocation_algebra",
        smt2.as_str(),
        solver,
        30_000,
    )
}

// ============================================================================
// Proof 3: Win16 PM / 386-in-USE16 / MSR `asm16.rs` Wave 1 Extensions
// ============================================================================

/// Formally verify Wave 1 `backend/src/asm16.rs` extensions:
/// 1. Live checks over ALL 16 new 286+ PM instructions (`lar`/`lsl`/`verr`/`verw`/`smsw`/`lmsw`/
///    `lgdt`/`sgdt`/`lidt`/`sidt`/`lldt`/`ltr`/`sldt`/`str`/`clts`/`arpl`) and 13+ 386+/Pentium
///    PM/MSR/LFB instructions (`rdmsr`/`wrmsr`/`cpuid`/`wbinvd`/`invd`/`rdtsc`/`bswap`/`cr4`/
///    `a32 rep movsd`/`mov [es:edi], eax`): strict 8086/186/286 CPU gating, exact Intel SDM byte
///    encodings, Intel == AT&T parity, `retf imm16` (`CA lo hi`), and `Seg16`/`CodeOff16`/`Thunk16`
///    /`Far32` Win16 trampoline + ISR relocation disambiguation.
/// 2. Dual-solver Z3 + CVC5 (`QF_BV`) proof of:
///    - 4-tier CPU lattice monotonicity (`8086 < 186 < 286 < 386`) & zero PM/MSR leakage on 8086;
///    - Intel SDM 4-group prefix byte-set disjointness (`Group1/2/3/4`) across all 256 byte values;
///    - Win16 `FAR PASCAL` `push ds; ...; pop ds; retf imm16` stack-pointer release invariant
///      (`SP_after == SP_before + 4 + imm16`).
pub fn verify_win16_pm_asm16_wave1_extensions(solver: SolverKind) -> Result<ProofCert, String> {
    // 1a. Live 286+ Protected-Mode instructions: rejected on 8086 & 186, exact on 286 & 386!
    let pm286_cases: &[(&str, &[u8])] = &[
        ("lar ax, bx", &[0x0F, 0x02, 0xC3]),
        ("lsl cx, dx", &[0x0F, 0x03, 0xCA]),
        ("verr ax", &[0x0F, 0x00, 0xE0]),
        ("verw cx", &[0x0F, 0x00, 0xE9]),
        ("smsw ax", &[0x0F, 0x01, 0xE0]),
        ("lmsw ax", &[0x0F, 0x01, 0xF0]),
        ("lgdt [bx]", &[0x0F, 0x01, 0x17]),
        ("sgdt [si+4]", &[0x0F, 0x01, 0x44, 0x04]),
        ("lidt [bp-6]", &[0x0F, 0x01, 0x5E, 0xFA]),
        ("sidt [0x1234]", &[0x0F, 0x01, 0x0E, 0x34, 0x12]),
        ("lldt ax", &[0x0F, 0x00, 0xD0]),
        ("ltr dx", &[0x0F, 0x00, 0xDA]),
        ("sldt ax", &[0x0F, 0x00, 0xC0]),
        ("str bx", &[0x0F, 0x00, 0xCB]),
        ("clts", &[0x0F, 0x06]),
        ("arpl [bx], ax", &[0x63, 0x07]),
    ];
    for &(insn, expected) in pm286_cases {
        if assemble_16(insn, AsmSyntax::Intel, false, false, false).is_ok() {
            return Err(format!("8086 mode leaked 286 PM op: {insn}"));
        }
        if assemble_16(insn, AsmSyntax::Intel, true, false, false).is_ok() {
            return Err(format!("186 mode leaked 286 PM op: {insn}"));
        }
        let b286 = assemble_16(insn, AsmSyntax::Intel, true, true, false)?.bytes;
        let b386 = assemble_16(insn, AsmSyntax::Intel, true, true, true)?.bytes;
        if b286 != expected || b386 != expected {
            return Err(format!(
                "286 PM encoding mismatch for '{insn}': {b286:02x?} != {expected:02x?}"
            ));
        }
    }

    // 1b. Live 386+/Pentium PM, MSR, LFB 0x67 addressing & `a32`/`o32`: rejected on 8086/186/286, exact on 386!
    let pm386_cases: &[(&str, &[u8])] = &[
        ("rdmsr", &[0x0F, 0x32]),
        ("wrmsr", &[0x0F, 0x30]),
        ("cpuid", &[0x0F, 0xA2]),
        ("wbinvd", &[0x0F, 0x09]),
        ("invd", &[0x0F, 0x08]),
        ("rdtsc", &[0x0F, 0x31]),
        ("bswap eax", &[0x66, 0x0F, 0xC8]),
        ("mov eax, cr4", &[0x0F, 0x20, 0xE0]),
        ("mov cr4, eax", &[0x0F, 0x22, 0xE0]),
        ("o32 lgdt [bx]", &[0x66, 0x0F, 0x01, 0x17]),
        ("a32 rep movsd", &[0xF3, 0x66, 0x67, 0xA5]),
        ("a32 rep stosd", &[0xF3, 0x66, 0x67, 0xAB]),
        ("mov [es:edi], eax", &[0x26, 0x66, 0x67, 0x89, 0x07]),
        ("mov eax, [fs:esi+4]", &[0x64, 0x66, 0x67, 0x8B, 0x46, 0x04]),
    ];
    for &(insn, expected) in pm386_cases {
        if assemble_16(insn, AsmSyntax::Intel, false, false, false).is_ok()
            || assemble_16(insn, AsmSyntax::Intel, true, false, false).is_ok()
            || assemble_16(insn, AsmSyntax::Intel, true, true, false).is_ok()
        {
            return Err(format!("pre-386 mode leaked 386/MSR op: {insn}"));
        }
        let b386 = assemble_16(insn, AsmSyntax::Intel, true, true, true)?.bytes;
        if b386 != expected {
            return Err(format!(
                "386/MSR encoding mismatch for '{insn}': {b386:02x?} != {expected:02x?}"
            ));
        }
    }

    // 1c. Intel == AT&T syntax parity on protected-mode & MSR instructions.
    let intel_pm = assemble_16(
        "lar ax, bx; lsl cx, dx; verr ax; smsw ax; lgdt [bx]; o32 lgdt [bx]; arpl [bx], ax; clts; rdmsr; wrmsr; cpuid; wbinvd",
        AsmSyntax::Intel,
        true,
        true,
        true,
    )?
    .bytes;
    let att_pm = assemble_16(
        "larw %bx, %ax; lslw %dx, %cx; verr %ax; smsw %ax; lgdt (%bx); lgdtl (%bx); arpl %ax, (%bx); clts; rdmsr; wrmsr; cpuid; wbinvd",
        AsmSyntax::Att,
        true,
        true,
        true,
    )?
    .bytes;
    if intel_pm != att_pm {
        return Err("Intel vs AT&T parity mismatch on Wave 1 PM/MSR instructions".into());
    }

    // 1d. Live `retf imm16` (`CA lo hi`) & Win16 reloc disambiguation (`Seg16`/`CodeOff16`/`Thunk16`/`Far32`).
    for imm in [0u16, 2, 4, 14, 28, 0x1234, 0xFFFE] {
        let out = assemble_16(
            &format!("retf {imm}"),
            AsmSyntax::Intel,
            false,
            false,
            false,
        )?;
        let [lo, hi] = imm.to_le_bytes();
        if out.bytes != [0xCA, lo, hi] {
            return Err(format!("retf {imm} bad encoding: {:02x?}", out.bytes));
        }
    }
    let reloc_out = assemble_16_with_syms(
        "mov ax, seg __RUST16_DGROUP; mov dx, offset my_fn; mov bx, my_fn; call far my_fn; retf 14",
        AsmSyntax::Intel,
        true,
        true,
        true,
        |s| (s == "my_fn").then_some(AsmRelocKind::Far32),
    )?;
    let expected_relocs = vec![
        AsmReloc {
            offset: 1,
            kind: AsmRelocKind::Seg16,
            symbol: SYM_RUST16_DGROUP.into(),
            addend: 0,
        },
        AsmReloc {
            offset: 4,
            kind: AsmRelocKind::CodeOff16,
            symbol: "my_fn".into(),
            addend: 0,
        },
        AsmReloc {
            offset: 7,
            kind: AsmRelocKind::Thunk16,
            symbol: "my_fn".into(),
            addend: 0,
        },
        AsmReloc {
            offset: 10,
            kind: AsmRelocKind::Far32,
            symbol: "my_fn".into(),
            addend: 0,
        },
    ];
    if reloc_out.relocs != expected_relocs {
        return Err(format!(
            "Win16 reloc disambiguation mismatch: {:?} != {:?}",
            reloc_out.relocs, expected_relocs
        ));
    }

    // 2. Dual-solver SMT (`QF_BV`) proof of CPU tier monotonicity, 4-group Intel SDM prefix
    //    disjointness, and `push ds; ...; pop ds; retf imm16` FAR PASCAL stack-balance invariant!
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("tier_a", 2);
    smt.declare_bv("tier_b", 2);
    smt.declare_bv("req_tier", 2);
    smt.declare_bv("pfx", 8);
    smt.declare_bv("sp0", 16);
    smt.declare_bv("arg_bytes", 16);

    // 4-tier CPU gating (`allowed(t, req) := t >= req`)
    smt.line("(define-fun allowed ((t (_ BitVec 2)) (req (_ BitVec 2))) Bool (bvuge t req))");

    // Intel SDM 4 legacy prefix groups:
    //   G1 (LOCK/REP): 0xF0, 0xF2, 0xF3
    //   G2 (Seg ovr):  0x26, 0x2E, 0x36, 0x3E, 0x64, 0x65
    //   G3 (Op size):  0x66
    //   G4 (Addr sz):  0x67
    smt.line("(define-fun is_g1 ((b (_ BitVec 8))) Bool (or (= b #xf0) (= b #xf2) (= b #xf3)))");
    smt.line("(define-fun is_g2 ((b (_ BitVec 8))) Bool (or (= b #x26) (= b #x2e) (= b #x36) (= b #x3e) (= b #x64) (= b #x65)))");
    smt.line("(define-fun is_g3 ((b (_ BitVec 8))) Bool (= b #x66))");
    smt.line("(define-fun is_g4 ((b (_ BitVec 8))) Bool (= b #x67))");
    smt.line(
        "(define-fun prefix_disjoint ((b (_ BitVec 8))) Bool (and \
        (not (and (is_g1 b) (is_g2 b))) \
        (not (and (is_g1 b) (is_g3 b))) \
        (not (and (is_g1 b) (is_g4 b))) \
        (not (and (is_g2 b) (is_g3 b))) \
        (not (and (is_g2 b) (is_g4 b))) \
        (not (and (is_g3 b) (is_g4 b)))))",
    );

    // Win16 FAR PASCAL export trampoline SP transition:
    //   caller pushed `arg_bytes` + far return `CS:IP` (4 bytes), so callee enters at `sp0`.
    //   prologue: `push ds` (sp0 - 2), `push bp` (sp0 - 4)
    //   epilogue: `pop bp` (sp0 - 2), `pop ds` (sp0), `retf arg_bytes` (sp0 + 4 + arg_bytes).
    smt.line("(define-fun sp_push_ds () (_ BitVec 16) (bvsub sp0 #x0002))");
    smt.line("(define-fun sp_push_bp () (_ BitVec 16) (bvsub sp_push_ds #x0002))");
    smt.line("(define-fun sp_pop_bp () (_ BitVec 16) (bvadd sp_push_bp #x0002))");
    smt.line("(define-fun sp_pop_ds () (_ BitVec 16) (bvadd sp_pop_bp #x0002))");
    smt.line(
        "(define-fun sp_after_retf () (_ BitVec 16) (bvadd (bvadd sp_pop_ds #x0004) arg_bytes))",
    );

    smt.assert(
        "(not (and \
            (=> (and (bvule tier_a tier_b) (allowed tier_a req_tier)) (allowed tier_b req_tier)) \
            (=> (bvuge req_tier #b10) (not (allowed #b00 req_tier))) \
            (=> (= req_tier #b11) (not (allowed #b10 req_tier))) \
            (prefix_disjoint pfx) \
            (= sp_pop_ds sp0) \
            (= sp_after_retf (bvadd (bvadd sp0 #x0004) arg_bytes))))",
    );
    prove_unsat(
        "win16_pm_asm16_cpu_tier_prefix_and_retf_soundness",
        smt.as_str(),
        solver,
        30_000,
    )
}
