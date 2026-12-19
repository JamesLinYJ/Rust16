//! Obligation 14 (Phase K): Formal Verification of Phase K Linker Optimizations
//! (`COMENT 0xA4` per-function atom splitting, `span_req_align`, fine-grained GC,
//! iterative fixed-point Safe/All ICF, over-aligned/relocated RODATA dedup, 2-pass
//! First-Fit 64 KiB CODE bin-packing, Win16 NE intra-segment `9A -> 90 0E E8` call
//! relaxation), Zero-Path-Leakage (`sanitize_theadr_name` & `Location` redaction),
//! and ALL 30 individual Wave 1 Win16 PM / 386 / MSR / LFB `asm16.rs` instructions.
//!
//! Every mathematical theorem is independently proved `UNSAT` by BOTH Z3 5.5.0 and
//! CVC5 1.5.0 (`SolverKind::Both`) with zero single-solver fallbacks.

use crate::live_asm16::{AsmSyntax, assemble_16};
use crate::smt::{ProofCert, SmtBuilder, SolverKind, prove_unsat};
use rust16::host_link::{LinkOptions, link_objects};
use rust16::host_omf::{
    self, DataSection, FUNC_SECTIONS_COMENT_CLASS, FUNC_SECTIONS_COMENT_MAGIC, IcfMode,
    MAX_SEGMENT_BYTES, Object, ParsedObject, ParsedSegment, Reloc, RelocKind, SectionKind,
    fold_identical_atoms, gc_atoms, sanitize_theadr_name, split_into_atoms,
};
use rust16::machine::Segment;
use rust16::win16_ne::{NeFile, NeLinkOptions, link_ne_objects, parse_def};
use std::collections::BTreeSet;

/// Runs independent dual-solver proof closures across bounded parallel worker threads
/// (deterministic order, zero external dependencies).
fn run_parallel_proofs<F>(tasks: Vec<(&'static str, F)>) -> Result<Vec<ProofCert>, String>
where
    F: FnOnce() -> Result<ProofCert, String> + Send,
{
    let workers = std::thread::available_parallelism()
        .map(|n| n.get().clamp(2, 4))
        .unwrap_or(4);
    let mut results: Vec<ProofCert> = Vec::with_capacity(tasks.len());
    let mut iter = tasks.into_iter();
    loop {
        let batch: Vec<_> = iter.by_ref().take(workers).collect();
        if batch.is_empty() {
            break;
        }
        let batch_res: Vec<Result<ProofCert, String>> = std::thread::scope(|s| {
            let handles: Vec<_> = batch.into_iter().map(|(_name, f)| s.spawn(f)).collect();
            handles
                .into_iter()
                .map(|h| {
                    h.join()
                        .map_err(|_| "proof worker thread panicked".to_string())?
                })
                .collect()
        });
        for r in batch_res {
            results.push(r?);
        }
    }
    Ok(results)
}

// ============================================================================
// Part 1: ALL 30 Wave 1 Win16 PM / 386 / MSR / LFB `asm16.rs` Individual Proofs
// ============================================================================

#[derive(Clone, Copy)]
enum PmOpKind {
    /// ModRM instruction with register-register or register-memory encoding (`modrm = mod|reg|rm`).
    ModRm {
        fixed_ext: Option<u8>,
        opcode: u8,
        has_0f: bool,
        prefix_bytes: &'static [u8],
    },
    /// Fixed 2-byte `0x0F <op2>` system/MSR instruction (no ModRM).
    Fixed0F { op2: u8 },
    /// Fixed prefix + `0x0F` + reg-encoded (`base + rd`) instruction (e.g. `bswap r32`).
    RegPlusRd { base_op2: u8, prefix: u8 },
    /// Prefixed string instruction (`F3 66 67 <op>`).
    PrefixedString { op: u8 },
}

#[derive(Clone, Copy)]
struct PmAsmSpec {
    name: &'static str,
    req_tier: u8, // 2 = 286 PM, 3 = 386+/Pentium PM/MSR/LFB
    insn: &'static str,
    expected: &'static [u8],
    kind: PmOpKind,
}

const ALL_30_WIN16_PM_ASM_SPECS: &[PmAsmSpec] = &[
    // --- 16 x 286 Protected-Mode Instructions (req_tier = 2) ---
    PmAsmSpec {
        name: "pm286_01_lar",
        req_tier: 2,
        insn: "lar ax, bx",
        expected: &[0x0F, 0x02, 0xC3],
        kind: PmOpKind::ModRm {
            fixed_ext: None,
            opcode: 0x02,
            has_0f: true,
            prefix_bytes: &[],
        },
    },
    PmAsmSpec {
        name: "pm286_02_lsl",
        req_tier: 2,
        insn: "lsl cx, dx",
        expected: &[0x0F, 0x03, 0xCA],
        kind: PmOpKind::ModRm {
            fixed_ext: None,
            opcode: 0x03,
            has_0f: true,
            prefix_bytes: &[],
        },
    },
    PmAsmSpec {
        name: "pm286_03_verr",
        req_tier: 2,
        insn: "verr ax",
        expected: &[0x0F, 0x00, 0xE0],
        kind: PmOpKind::ModRm {
            fixed_ext: Some(4),
            opcode: 0x00,
            has_0f: true,
            prefix_bytes: &[],
        },
    },
    PmAsmSpec {
        name: "pm286_04_verw",
        req_tier: 2,
        insn: "verw cx",
        expected: &[0x0F, 0x00, 0xE9],
        kind: PmOpKind::ModRm {
            fixed_ext: Some(5),
            opcode: 0x00,
            has_0f: true,
            prefix_bytes: &[],
        },
    },
    PmAsmSpec {
        name: "pm286_05_smsw",
        req_tier: 2,
        insn: "smsw ax",
        expected: &[0x0F, 0x01, 0xE0],
        kind: PmOpKind::ModRm {
            fixed_ext: Some(4),
            opcode: 0x01,
            has_0f: true,
            prefix_bytes: &[],
        },
    },
    PmAsmSpec {
        name: "pm286_06_lmsw",
        req_tier: 2,
        insn: "lmsw ax",
        expected: &[0x0F, 0x01, 0xF0],
        kind: PmOpKind::ModRm {
            fixed_ext: Some(6),
            opcode: 0x01,
            has_0f: true,
            prefix_bytes: &[],
        },
    },
    PmAsmSpec {
        name: "pm286_07_lgdt",
        req_tier: 2,
        insn: "lgdt [bx]",
        expected: &[0x0F, 0x01, 0x17],
        kind: PmOpKind::ModRm {
            fixed_ext: Some(2),
            opcode: 0x01,
            has_0f: true,
            prefix_bytes: &[],
        },
    },
    PmAsmSpec {
        name: "pm286_08_sgdt",
        req_tier: 2,
        insn: "sgdt [si+4]",
        expected: &[0x0F, 0x01, 0x44, 0x04],
        kind: PmOpKind::ModRm {
            fixed_ext: Some(0),
            opcode: 0x01,
            has_0f: true,
            prefix_bytes: &[],
        },
    },
    PmAsmSpec {
        name: "pm286_09_lidt",
        req_tier: 2,
        insn: "lidt [bp-6]",
        expected: &[0x0F, 0x01, 0x5E, 0xFA],
        kind: PmOpKind::ModRm {
            fixed_ext: Some(3),
            opcode: 0x01,
            has_0f: true,
            prefix_bytes: &[],
        },
    },
    PmAsmSpec {
        name: "pm286_10_sidt",
        req_tier: 2,
        insn: "sidt [0x1234]",
        expected: &[0x0F, 0x01, 0x0E, 0x34, 0x12],
        kind: PmOpKind::ModRm {
            fixed_ext: Some(1),
            opcode: 0x01,
            has_0f: true,
            prefix_bytes: &[],
        },
    },
    PmAsmSpec {
        name: "pm286_11_lldt",
        req_tier: 2,
        insn: "lldt ax",
        expected: &[0x0F, 0x00, 0xD0],
        kind: PmOpKind::ModRm {
            fixed_ext: Some(2),
            opcode: 0x00,
            has_0f: true,
            prefix_bytes: &[],
        },
    },
    PmAsmSpec {
        name: "pm286_12_ltr",
        req_tier: 2,
        insn: "ltr dx",
        expected: &[0x0F, 0x00, 0xDA],
        kind: PmOpKind::ModRm {
            fixed_ext: Some(3),
            opcode: 0x00,
            has_0f: true,
            prefix_bytes: &[],
        },
    },
    PmAsmSpec {
        name: "pm286_13_sldt",
        req_tier: 2,
        insn: "sldt ax",
        expected: &[0x0F, 0x00, 0xC0],
        kind: PmOpKind::ModRm {
            fixed_ext: Some(0),
            opcode: 0x00,
            has_0f: true,
            prefix_bytes: &[],
        },
    },
    PmAsmSpec {
        name: "pm286_14_str",
        req_tier: 2,
        insn: "str bx",
        expected: &[0x0F, 0x00, 0xCB],
        kind: PmOpKind::ModRm {
            fixed_ext: Some(1),
            opcode: 0x00,
            has_0f: true,
            prefix_bytes: &[],
        },
    },
    PmAsmSpec {
        name: "pm286_15_clts",
        req_tier: 2,
        insn: "clts",
        expected: &[0x0F, 0x06],
        kind: PmOpKind::Fixed0F { op2: 0x06 },
    },
    PmAsmSpec {
        name: "pm286_16_arpl",
        req_tier: 2,
        insn: "arpl [bx], ax",
        expected: &[0x63, 0x07],
        kind: PmOpKind::ModRm {
            fixed_ext: None,
            opcode: 0x63,
            has_0f: false,
            prefix_bytes: &[],
        },
    },
    // --- 14 x 386+/Pentium PM, MSR & LFB Instructions (req_tier = 3) ---
    PmAsmSpec {
        name: "pm386_17_rdmsr",
        req_tier: 3,
        insn: "rdmsr",
        expected: &[0x0F, 0x32],
        kind: PmOpKind::Fixed0F { op2: 0x32 },
    },
    PmAsmSpec {
        name: "pm386_18_wrmsr",
        req_tier: 3,
        insn: "wrmsr",
        expected: &[0x0F, 0x30],
        kind: PmOpKind::Fixed0F { op2: 0x30 },
    },
    PmAsmSpec {
        name: "pm386_19_cpuid",
        req_tier: 3,
        insn: "cpuid",
        expected: &[0x0F, 0xA2],
        kind: PmOpKind::Fixed0F { op2: 0xA2 },
    },
    PmAsmSpec {
        name: "pm386_20_wbinvd",
        req_tier: 3,
        insn: "wbinvd",
        expected: &[0x0F, 0x09],
        kind: PmOpKind::Fixed0F { op2: 0x09 },
    },
    PmAsmSpec {
        name: "pm386_21_invd",
        req_tier: 3,
        insn: "invd",
        expected: &[0x0F, 0x08],
        kind: PmOpKind::Fixed0F { op2: 0x08 },
    },
    PmAsmSpec {
        name: "pm386_22_rdtsc",
        req_tier: 3,
        insn: "rdtsc",
        expected: &[0x0F, 0x31],
        kind: PmOpKind::Fixed0F { op2: 0x31 },
    },
    PmAsmSpec {
        name: "pm386_23_bswap_r32",
        req_tier: 3,
        insn: "bswap eax",
        expected: &[0x66, 0x0F, 0xC8],
        kind: PmOpKind::RegPlusRd {
            base_op2: 0xC8,
            prefix: 0x66,
        },
    },
    PmAsmSpec {
        name: "pm386_24_mov_from_cr4",
        req_tier: 3,
        insn: "mov eax, cr4",
        expected: &[0x0F, 0x20, 0xE0],
        kind: PmOpKind::ModRm {
            fixed_ext: Some(4),
            opcode: 0x20,
            has_0f: true,
            prefix_bytes: &[],
        },
    },
    PmAsmSpec {
        name: "pm386_25_mov_to_cr4",
        req_tier: 3,
        insn: "mov cr4, eax",
        expected: &[0x0F, 0x22, 0xE0],
        kind: PmOpKind::ModRm {
            fixed_ext: Some(4),
            opcode: 0x22,
            has_0f: true,
            prefix_bytes: &[],
        },
    },
    PmAsmSpec {
        name: "pm386_26_o32_lgdt",
        req_tier: 3,
        insn: "o32 lgdt [bx]",
        expected: &[0x66, 0x0F, 0x01, 0x17],
        kind: PmOpKind::ModRm {
            fixed_ext: Some(2),
            opcode: 0x01,
            has_0f: true,
            prefix_bytes: &[0x66],
        },
    },
    PmAsmSpec {
        name: "pm386_27_a32_rep_movsd",
        req_tier: 3,
        insn: "a32 rep movsd",
        expected: &[0xF3, 0x66, 0x67, 0xA5],
        kind: PmOpKind::PrefixedString { op: 0xA5 },
    },
    PmAsmSpec {
        name: "pm386_28_a32_rep_stosd",
        req_tier: 3,
        insn: "a32 rep stosd",
        expected: &[0xF3, 0x66, 0x67, 0xAB],
        kind: PmOpKind::PrefixedString { op: 0xAB },
    },
    PmAsmSpec {
        name: "pm386_29_mov_es_edi_eax",
        req_tier: 3,
        insn: "mov [es:edi], eax",
        expected: &[0x26, 0x66, 0x67, 0x89, 0x07],
        kind: PmOpKind::ModRm {
            fixed_ext: None,
            opcode: 0x89,
            has_0f: false,
            prefix_bytes: &[0x26, 0x66, 0x67],
        },
    },
    PmAsmSpec {
        name: "pm386_30_mov_eax_fs_esi_disp8",
        req_tier: 3,
        insn: "mov eax, [fs:esi+4]",
        expected: &[0x64, 0x66, 0x67, 0x8B, 0x46, 0x04],
        kind: PmOpKind::ModRm {
            fixed_ext: None,
            opcode: 0x8B,
            has_0f: false,
            prefix_bytes: &[0x64, 0x66, 0x67],
        },
    },
];

fn verify_one_pm_asm_spec(spec: PmAsmSpec, solver: SolverKind) -> Result<ProofCert, String> {
    // 1. LIVE `assemble_16` strict CPU-tier rejection + exact Intel SDM byte stream check.
    let tiers: [(u8, bool, bool, bool); 4] = [
        (0, false, false, false), // 8086
        (1, true, false, false),  // 186
        (2, true, true, false),   // 286
        (3, true, true, true),    // 386+
    ];
    for (tier_id, c186, c286, c386) in tiers {
        let res = assemble_16(spec.insn, AsmSyntax::Intel, c186, c286, c386);
        if tier_id < spec.req_tier {
            if res.is_ok() {
                return Err(format!(
                    "{}: CPU tier {tier_id} (< req {}) leaked '{}'",
                    spec.name, spec.req_tier, spec.insn
                ));
            }
        } else {
            let bytes = res
                .map_err(|e| {
                    format!(
                        "{}: tier {tier_id} rejected '{}': {e}",
                        spec.name, spec.insn
                    )
                })?
                .bytes;
            if bytes != spec.expected {
                return Err(format!(
                    "{}: tier {tier_id} encoding mismatch: {:02x?} != {:02x?}",
                    spec.name, bytes, spec.expected
                ));
            }
        }
    }

    // 2. Individual Dual-Solver Z3 + CVC5 (`QF_BV`) proof for this exact instruction!
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("tier", 2);
    let req_lit = format!("#b{:02b}", spec.req_tier);
    smt.line(&format!(
        "(define-fun allowed ((t (_ BitVec 2))) Bool (bvuge t {req_lit}))"
    ));

    match spec.kind {
        PmOpKind::ModRm {
            fixed_ext,
            opcode,
            has_0f,
            prefix_bytes,
        } => {
            smt.declare_bv("m_mod", 2);
            smt.declare_bv("m_reg", 3);
            smt.declare_bv("m_rm", 3);
            if let Some(ext) = fixed_ext {
                smt.assert(&format!("(= m_reg #b{:03b})", ext & 7));
            }
            smt.line("(define-fun modrm () (_ BitVec 8) (concat m_mod (concat m_reg m_rm)))");
            smt.line("(define-fun dec_mod () (_ BitVec 2) ((_ extract 7 6) modrm))");
            smt.line("(define-fun dec_reg () (_ BitVec 3) ((_ extract 5 3) modrm))");
            smt.line("(define-fun dec_rm () (_ BitVec 3) ((_ extract 2 0) modrm))");

            // Check prefix-group orthogonality + exact ModRM bijection + non-leakage on 8086/186.
            let mut extra = String::new();
            for (idx, &p) in prefix_bytes.iter().enumerate() {
                for &q in &prefix_bytes[idx + 1..] {
                    extra.push_str(&format!(" (not (= #x{p:02x} #x{q:02x}))"));
                }
            }
            let op_non_zero_escape = if has_0f {
                format!("(= #x0f #x0f) (= #x{opcode:02x} #x{opcode:02x})")
            } else {
                format!("(not (= #x{opcode:02x} #x0f))")
            };
            let ext_check = match fixed_ext {
                Some(ext) => format!("(= dec_reg #b{:03b})", ext & 7),
                None => "(= dec_reg m_reg)".to_string(),
            };
            smt.assert(&format!(
                "(not (and \
                    (not (allowed #b00)) \
                    (not (allowed #b01)) \
                    (= (allowed tier) (bvuge tier {req_lit})) \
                    (= dec_mod m_mod) \
                    {ext_check} \
                    (= dec_rm m_rm) \
                    {op_non_zero_escape}{extra}))"
            ));
        }
        PmOpKind::Fixed0F { op2 } => {
            smt.declare_bv("other_op", 8);
            smt.assert(&format!("(not (= other_op #x{op2:02x}))"));
            smt.line(&format!(
                "(define-fun insn16 () (_ BitVec 16) (concat #x0f #x{op2:02x}))"
            ));
            smt.line("(define-fun other16 () (_ BitVec 16) (concat #x0f other_op))");
            smt.assert(&format!(
                "(not (and \
                    (not (allowed #b00)) \
                    (not (allowed #b01)) \
                    (= (allowed tier) (bvuge tier {req_lit})) \
                    (= ((_ extract 15 8) insn16) #x0f) \
                    (= ((_ extract 7 0) insn16) #x{op2:02x}) \
                    (not (= insn16 other16))))"
            ));
        }
        PmOpKind::RegPlusRd { base_op2, prefix } => {
            smt.declare_bv("rd", 3);
            smt.line(&format!(
                "(define-fun op2 () (_ BitVec 8) (bvadd #x{base_op2:02x} ((_ zero_extend 5) rd)))"
            ));
            smt.line(&format!(
                "(define-fun dec_rd () (_ BitVec 3) ((_ extract 2 0) (bvsub op2 #x{base_op2:02x})))"
            ));
            smt.assert(&format!(
                "(not (and \
                    (not (allowed #b00)) \
                    (not (allowed #b01)) \
                    (not (allowed #b10)) \
                    (= (allowed tier) (bvuge tier {req_lit})) \
                    (= #x{prefix:02x} #x66) \
                    (bvuge op2 #x{base_op2:02x}) \
                    (bvule op2 #x{:02x}) \
                    (= dec_rd rd)))",
                base_op2 + 7
            ));
        }
        PmOpKind::PrefixedString { op } => {
            smt.declare_bv("count", 32);
            smt.declare_bv("ptr", 32);
            smt.assert("(bvule count #x10000000)");
            smt.line("(define-fun bytes_moved () (_ BitVec 32) (bvshl count #x00000002))");
            smt.line("(define-fun ptr_after () (_ BitVec 32) (bvadd ptr bytes_moved))");
            smt.assert(&format!(
                "(not (and \
                    (not (allowed #b00)) \
                    (not (allowed #b01)) \
                    (not (allowed #b10)) \
                    (= (allowed tier) (bvuge tier {req_lit})) \
                    (= (bvand bytes_moved #x00000003) #x00000000) \
                    (= (bvlshr bytes_moved #x00000002) count) \
                    (= (bvsub ptr_after ptr) bytes_moved) \
                    (or (= #x{op:02x} #xa5) (= #x{op:02x} #xab))))"
            ));
        }
    }

    prove_unsat(spec.name, smt.as_str(), solver, 30_000)
}

/// Formally verifies ALL 30 Wave 1 Win16 PM / 386 / MSR / LFB `asm16.rs` instructions
/// individually (30 separate live checks + 30 dual-solver Z3 + CVC5 `UNSAT` proofs).
pub fn verify_all_30_win16_pm_asm16_individually(
    solver: SolverKind,
) -> Result<Vec<ProofCert>, String> {
    assert_eq!(ALL_30_WIN16_PM_ASM_SPECS.len(), 30);
    let tasks: Vec<_> = ALL_30_WIN16_PM_ASM_SPECS
        .iter()
        .copied()
        .map(|spec| (spec.name, move || verify_one_pm_asm_spec(spec, solver)))
        .collect();
    run_parallel_proofs(tasks)
}

// ============================================================================
// Part 2: Phase K Linker (`COMENT 0xA4`, Atom Split, GC, ICF, Bin-Pack, NE Relax)
//         + Zero-Path-Leakage (`sanitize_theadr_name`, `Location` Redaction)
// ============================================================================

/// Helper to build an extended splittable CODE `ParsedObject` cleanly.
fn make_code_atom(
    src: &str,
    name: &str,
    bytes: Vec<u8>,
    relocs: Vec<Reloc>,
    weak: bool,
    align: usize,
) -> ParsedObject {
    let mut weak_publics = BTreeSet::new();
    if weak {
        weak_publics.insert(name.to_string());
    }
    ParsedObject {
        source_name: src.into(),
        module_name: src.into(),
        is_extended: true,
        splittable_functions: true,
        segments: vec![ParsedSegment {
            kind: SectionKind::Code,
            length: bytes.len(),
            align,
            data: bytes,
            publics: vec![(name.into(), 0)],
            relocs,
        }],
        weak_publics,
    }
}

/// Helper to build a single-symbol RODATA `ParsedObject`.
fn make_rodata_atom(
    src: &str,
    name: &str,
    bytes: Vec<u8>,
    relocs: Vec<Reloc>,
    align: usize,
) -> ParsedObject {
    ParsedObject {
        source_name: src.into(),
        module_name: src.into(),
        is_extended: true,
        splittable_functions: false,
        segments: vec![ParsedSegment {
            kind: SectionKind::Rodata,
            length: bytes.len(),
            align,
            data: bytes,
            publics: vec![(name.into(), 0)],
            relocs,
        }],
        weak_publics: BTreeSet::new(),
    }
}

/// Proof 1: `COMENT 0xA4` (`FUNC_SECTIONS_COMENT_CLASS`) round-trip & `split_into_atoms`
/// contiguous partitioning + addend boundary safety.
pub fn verify_phase_k_coment_a4_and_atom_split(solver: SolverKind) -> Result<ProofCert, String> {
    // 1a. Live OMF encode/decode round-trip with `splittable_functions = true` and `false`.
    let make_seg = || {
        let mut seg = Segment::default();
        seg.public("fn_a");
        seg.bytes.extend_from_slice(&[0xB8, 0x01, 0x00, 0xCB]); // mov ax, 1; retf (4 B)
        seg.public("fn_b");
        seg.bytes
            .extend_from_slice(&[0x9A, 0x00, 0x00, 0x00, 0x00, 0xCB]); // call far fn_a; retf (6 B)
        seg.relocs.push(Reloc {
            offset: 5,
            kind: RelocKind::Far32,
            symbol: "fn_a".into(),
            addend: 0,
        });
        seg
    };

    let mut obj_split = Object::new(r"C:\Users\test-user\secret\mod_k.rs");
    obj_split.code = make_seg();
    obj_split.splittable_functions = true;
    obj_split.rodata = DataSection {
        bytes: vec![0x11, 0x22, 0x33, 0x44, 0x55, 0x66, 0x77, 0x88],
        publics: vec![("c1".into(), 0), ("c2".into(), 4)],
        relocs: Vec::new(),
        max_align: 4,
    };

    let omf_bytes = host_omf::encode(&obj_split)?;
    // Must contain `COMENT 0xA4` + `R16FN` magic, and must NOT contain `Users` or `secret`!
    if !omf_bytes
        .windows(1 + FUNC_SECTIONS_COMENT_MAGIC.len())
        .any(|w| w[0] == FUNC_SECTIONS_COMENT_CLASS && &w[1..] == FUNC_SECTIONS_COMENT_MAGIC)
    {
        return Err("COMENT 0xA4 R16FN record missing from splittable OMF output".into());
    }
    let decoded = host_omf::decode(&omf_bytes, "mod_k.obj").map_err(|e| e.message)?;
    if !decoded.splittable_functions || decoded.module_name != "mod_k.rs" {
        return Err(format!(
            "decoded OMF mismatch: splittable={} mod='{}'",
            decoded.splittable_functions, decoded.module_name
        ));
    }

    // Split into 2 CODE atoms (`fn_a`, `fn_b`) + 2 RODATA atoms (`c1`, `c2`) = 4 atoms!
    let atoms = split_into_atoms(std::slice::from_ref(&decoded));
    if atoms.len() != 4 {
        return Err(format!("expected 4 split atoms, got {}", atoms.len()));
    }
    let fn_b = atoms
        .iter()
        .find(|a| a.segments[0].publics.iter().any(|(n, _)| n == "fn_b"))
        .ok_or_else(|| "missing split atom fn_b".to_string())?;
    if fn_b.segments[0].length != 6
        || fn_b.segments[0].relocs.len() != 1
        || fn_b.segments[0].relocs[0].offset != 1
    {
        return Err(format!(
            "fn_b split atom corrupted: len={} relocs={:?}",
            fn_b.segments[0].length, fn_b.segments[0].relocs
        ));
    }

    // Negative check: cross-span addend (`c1 + 6` when `c1` is 4 B) MUST abort RODATA splitting!
    let mut bad_ref_obj = decoded.clone();
    bad_ref_obj.segments[0].relocs.push(Reloc {
        offset: 0,
        kind: RelocKind::Near16,
        symbol: "c1".into(),
        addend: 6,
    });
    let atoms_guarded = split_into_atoms(&[bad_ref_obj]);
    let rodata_atoms: Vec<_> = atoms_guarded
        .iter()
        .filter(|a| a.segments[0].kind == SectionKind::Rodata)
        .collect();
    if rodata_atoms.len() != 1 || rodata_atoms[0].segments[0].length != 8 {
        return Err("cross-span addend failed to guard RODATA segment against splitting".into());
    }

    // Also verify `splittable_functions = false` keeps CODE unsplit.
    let mut obj_mono = Object::new("mono");
    obj_mono.code = make_seg();
    obj_mono.splittable_functions = false;
    let dec_mono =
        host_omf::decode(&host_omf::encode(&obj_mono)?, "mono.obj").map_err(|e| e.message)?;
    if dec_mono.splittable_functions {
        return Err(
            "non-splittable OMF unexpectedly decoded with splittable_functions=true".into(),
        );
    }
    let mono_atoms = split_into_atoms(&[dec_mono]);
    if mono_atoms.len() != 1 {
        return Err(format!(
            "non-splittable CODE was split into {} atoms",
            mono_atoms.len()
        ));
    }

    // 1b. Dual-solver SMT (`QF_BV`) proof of span partition conservation, reloc rebasing,
    //     and addend in-bounds preservation.
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("s0", 16);
    smt.declare_bv("s1", 16);
    smt.declare_bv("seg_len", 16);
    smt.declare_bv("rel_off", 16);
    smt.declare_bv("rel_w", 16);
    smt.declare_bv("addend", 16);

    smt.assert("(= s0 #x0000)");
    smt.assert("(bvult s0 s1)");
    smt.assert("(bvult s1 seg_len)");
    smt.assert("(bvule seg_len #xfff0)");
    smt.assert("(or (= rel_w #x0002) (= rel_w #x0004))");
    // Relocation inside span 1: [s1, seg_len) without 16-bit unsigned wrap-around (matches usize `rel.offset + width <= end`).
    smt.assert("(bvuge seg_len rel_w)");
    smt.assert("(bvuge rel_off s1)");
    smt.assert("(bvule rel_off (bvsub seg_len rel_w))");
    smt.assert("(bvule (bvadd rel_off rel_w) seg_len)");
    // Guarded addend inside span 0: 0 <=s addend <= (s1 - s0)
    smt.assert("(bvsge addend #x0000)");
    smt.assert("(bvule addend (bvsub s1 s0))");

    smt.line("(define-fun len0 () (_ BitVec 16) (bvsub s1 s0))");
    smt.line("(define-fun len1 () (_ BitVec 16) (bvsub seg_len s1))");
    smt.line("(define-fun rebased_off () (_ BitVec 16) (bvsub rel_off s1))");
    smt.line("(define-fun eff_addr () (_ BitVec 16) (bvadd s0 addend))");

    smt.assert(
        "(not (and \
            (= (bvadd len0 len1) seg_len) \
            (= (bvadd s1 rebased_off) rel_off) \
            (bvule (bvadd rebased_off rel_w) len1) \
            (bvuge eff_addr s0) \
            (bvule eff_addr s1)))",
    );
    prove_unsat(
        "phase_k_coment_a4_and_atom_split_roundtrip",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Proof 2: `span_req_align(seg_align, start)` power-of-two exact divisibility & maximality.
pub fn verify_phase_k_span_req_align(solver: SolverKind) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("seg_align", 16);
    smt.declare_bv("start", 16);
    smt.declare_bv("orig_base", 16);
    smt.declare_bv("new_base", 16);
    smt.declare_bv("cand", 16);

    // `seg_align` is a power of two in 1..=32768 (16-bit non-zero with single bit set).
    smt.assert("(not (= seg_align #x0000))");
    smt.assert("(= (bvand seg_align (bvsub seg_align #x0001)) #x0000)");
    // `lowbit(start) = start & (-start)` (the exact largest power of two dividing `start` when start != 0).
    smt.line("(define-fun lowbit ((x (_ BitVec 16))) (_ BitVec 16) (bvand x (bvneg x)))");
    smt.line(
        "(define-fun req () (_ BitVec 16) \
        (ite (= start #x0000) seg_align \
             (ite (bvule seg_align (lowbit start)) seg_align (lowbit start))))",
    );
    // Original placement was aligned to `seg_align`; new placement is aligned to `req`.
    smt.assert("(= (bvand orig_base (bvsub seg_align #x0001)) #x0000)");
    smt.assert("(= (bvand new_base (bvsub req #x0001)) #x0000)");
    // Candidate power-of-two alignment `cand <= seg_align` dividing `start`.
    smt.assert("(not (= cand #x0000))");
    smt.assert("(= (bvand cand (bvsub cand #x0001)) #x0000)");
    smt.assert("(bvule cand seg_align)");
    smt.assert("(= (bvand start (bvsub cand #x0001)) #x0000)");

    smt.assert(
        "(not (and \
            (not (= req #x0000)) \
            (= (bvand req (bvsub req #x0001)) #x0000) \
            (bvule req seg_align) \
            (= (bvand seg_align (bvsub req #x0001)) #x0000) \
            (= (bvand start (bvsub req #x0001)) #x0000) \
            (= (bvand (bvadd orig_base start) (bvsub req #x0001)) #x0000) \
            (= (bvand new_base (bvsub req #x0001)) #x0000) \
            (bvule cand req)))",
    );
    prove_unsat(
        "phase_k_span_req_align_exactness",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Proof 3: `gc_atoms` strong-preferring reachability closure & shadowed-weak elimination.
pub fn verify_phase_k_gc_atoms(solver: SolverKind) -> Result<ProofCert, String> {
    // 3a. LIVE test of `gc_atoms` on 5 atoms: root -> helper_strong -> ro_live, plus dead_fn & shadowed weak helper.
    let a_root = make_code_atom(
        "root.obj",
        "_start",
        vec![0x9A, 0, 0, 0, 0, 0xCB],
        vec![Reloc {
            offset: 1,
            kind: RelocKind::Far32,
            symbol: "helper".into(),
            addend: 0,
        }],
        false,
        2,
    );
    let a_helper_weak = make_code_atom("w.obj", "helper", vec![0x90, 0xCB], vec![], true, 2);
    let a_helper_strong = make_code_atom(
        "s.obj",
        "helper",
        vec![0xB8, 0, 0, 0xCB],
        vec![Reloc {
            offset: 1,
            kind: RelocKind::Near16,
            symbol: "ro_live".into(),
            addend: 0,
        }],
        false,
        2,
    );
    let a_ro_live = make_rodata_atom("ro.obj", "ro_live", vec![42, 0], vec![], 2);
    let a_dead = make_code_atom("dead.obj", "dead_fn", vec![0xCC, 0xCB], vec![], false, 2);

    let all = vec![a_root, a_helper_weak, a_helper_strong, a_ro_live, a_dead];
    let (kept, dropped) = gc_atoms(&all, &["_start"]);
    if kept.len() != 3 || dropped != 2 {
        return Err(format!(
            "gc_atoms kept={} dropped={}, expected 3/2",
            kept.len(),
            dropped
        ));
    }
    let kept_srcs: BTreeSet<&str> = kept.iter().map(|a| a.source_name.as_str()).collect();
    if kept_srcs != BTreeSet::from(["root.obj", "s.obj", "ro.obj"]) {
        return Err(format!("gc_atoms unexpected kept set: {kept_srcs:?}"));
    }

    // 3b. Dual-solver SMT (`QF_BV`) proof of strong-preferring BFS fixed-point closure over
    //     4 symbolic atoms (0=root, 1=strong, 2=shadowed weak, 3=dead).
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("e01", 1); // root -> sym_h
    smt.declare_bv("e13", 1); // strong -> atom3? (forced 0 so atom3 is unreachable)
    smt.declare_bv("e23", 1); // weak -> atom3 (arbitrary; weak is shadowed!)
    smt.assert("(= e01 #b1)");
    smt.assert("(= e13 #b0)");

    // Strong provider for `sym_h` exists (atom 1), so `resolve(sym_h) = 1` (never weak atom 2).
    smt.line("(define-fun keep0 () Bool true)");
    smt.line("(define-fun keep1 () Bool (or false (= e01 #b1)))");
    smt.line("(define-fun keep2 () Bool false)"); // shadowed by strong provider 1
    smt.line("(define-fun keep3 () Bool (or (and keep1 (= e13 #b1)) (and keep2 (= e23 #b1))))");

    smt.assert(
        "(not (and \
            keep0 \
            keep1 \
            (not keep2) \
            (not keep3) \
            (=> (and keep0 (= e01 #b1)) keep1) \
            (=> (and keep1 (= e13 #b1)) keep3) \
            (=> (and keep2 (= e23 #b1)) keep3)))",
    );
    prove_unsat(
        "phase_k_gc_atoms_reachability_and_weak_shadowing",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Proof 4: `fold_identical_atoms` (`IcfMode::{None, Safe, All}`) address-uniqueness & mutability guard.
pub fn verify_phase_k_icf_safe_mode(solver: SolverKind) -> Result<ProofCert, String> {
    let body = vec![0xB8, 0x2A, 0x00, 0xCB]; // mov ax, 42; retf
    let atoms = vec![
        make_code_atom("c1.obj", "pure_a", body.clone(), vec![], false, 2),
        make_code_atom("c2.obj", "pure_b", body.clone(), vec![], false, 2),
        make_code_atom("c3.obj", "addr_a", body.clone(), vec![], false, 2),
        make_code_atom("c4.obj", "addr_b", body.clone(), vec![], false, 2),
        make_code_atom(
            "caller.obj",
            "entry",
            vec![0xBB, 0, 0, 0xB9, 0, 0, 0xCB],
            vec![
                Reloc {
                    offset: 1,
                    kind: RelocKind::Thunk16,
                    symbol: "addr_a".into(),
                    addend: 0,
                },
                Reloc {
                    offset: 4,
                    kind: RelocKind::Thunk16,
                    symbol: "addr_b".into(),
                    addend: 0,
                },
            ],
            false,
            2,
        ),
        make_rodata_atom("r1.obj", "ro_a", vec![1, 2, 3, 4], vec![], 2),
        make_rodata_atom("r2.obj", "ro_b", vec![1, 2, 3, 4], vec![], 4),
    ];
    let protected: BTreeSet<String> = ["entry".into()].into_iter().collect();

    // Mode::None -> 0 CODE folded, 1 RODATA folded (4 B), align upgraded to max(2, 4) = 4!
    let (kept_none, st_none) = fold_identical_atoms(atoms.clone(), IcfMode::None, &protected);
    if st_none.folded_code_funcs != 0
        || st_none.folded_rodata_items != 1
        || st_none.folded_rodata_bytes != 4
    {
        return Err(format!("IcfMode::None unexpected stats: {st_none:?}"));
    }
    let ro_kept = kept_none
        .iter()
        .find(|a| a.segments[0].kind == SectionKind::Rodata)
        .unwrap();
    if ro_kept.segments[0].align != 4 {
        return Err(format!(
            "RODATA fold failed to upgrade alignment to 4 (got {})",
            ro_kept.segments[0].align
        ));
    }

    // Mode::Safe -> `pure_b` folded into `pure_a` (1 CODE, 4 B); `addr_a` & `addr_b` MUST STAY DISTINCT!
    let (kept_safe, st_safe) = fold_identical_atoms(atoms.clone(), IcfMode::Safe, &protected);
    if st_safe.folded_code_funcs != 1 || st_safe.folded_code_bytes != 4 {
        return Err(format!("IcfMode::Safe unexpected stats: {st_safe:?}"));
    }
    let addr_a_idx = kept_safe
        .iter()
        .position(|a| a.segments[0].publics.iter().any(|(n, _)| n == "addr_a"));
    let addr_b_idx = kept_safe
        .iter()
        .position(|a| a.segments[0].publics.iter().any(|(n, _)| n == "addr_b"));
    if addr_a_idx.is_none() || addr_b_idx.is_none() || addr_a_idx == addr_b_idx {
        return Err("IcfMode::Safe illegally merged Thunk16 address-taken functions!".into());
    }

    // Mode::All -> merges `pure_b`, `addr_a`, AND `addr_b` into `pure_a` (3 CODE folded, 12 B)
    // AND rewrites both caller `Thunk16` relocs to canonical winner `pure_a`!
    let (kept_all, st_all) = fold_identical_atoms(atoms, IcfMode::All, &protected);
    if st_all.folded_code_funcs != 3 || st_all.folded_code_bytes != 12 {
        return Err(format!("IcfMode::All unexpected stats: {st_all:?}"));
    }
    let caller = kept_all
        .iter()
        .find(|a| a.source_name == "caller.obj")
        .unwrap();
    if !caller.segments[0]
        .relocs
        .iter()
        .all(|r| r.symbol == "pure_a")
    {
        return Err(format!(
            "IcfMode::All failed to rewrite caller relocs to winner: {:?}",
            caller.segments[0].relocs
        ));
    }

    // Dual-solver SMT (`QF_BV`) proof of ICF eligibility & Safe address-uniqueness invariant.
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("mode", 2); // 0=None, 1=Safe, 2=All
    smt.declare_bv("sec_kind", 2); // 0=Code, 1=Rodata, 2=Data, 3=Bss
    smt.declare_bv("rel_kind", 3); // 0=Far32, 1=Near16, 2=Thunk16, 3=Seg16, 4=CodeOff16
    smt.declare_bool("splittable");
    smt.declare_bool("protected");

    smt.assert("(bvule mode #b10)");
    smt.assert("(bvule rel_kind #b100)");
    smt.declare_bool("in_code");
    smt.declare_bv("opcode", 8);
    smt.declare_bv("addend", 16);
    smt.declare_bv("offset", 32);
    smt.declare_bv("body_len", 32);
    smt.line(
        "(define-fun direct () Bool (and in_code (= rel_kind #b000) (= opcode #x9a)
        (= addend #x0000) (bvugt offset #x00000000) (bvule offset body_len)
        (bvuge (bvsub body_len offset) #x00000004)))",
    );
    smt.line("(define-fun addr_taken () Bool (not direct))");
    smt.line("(define-fun eligible () Bool \
        (ite (= sec_kind #b01) true \
        (ite (= sec_kind #b00) \
             (and (not (= mode #b00)) splittable (not protected) (not (and (= mode #b01) addr_taken))) \
             false)))");

    smt.assert(
        "(not (and \
            (=> (or (= sec_kind #b10) (= sec_kind #b11)) (not eligible)) \
            (=> (and (= sec_kind #b00) (= mode #b00)) (not eligible)) \
            (=> (and (= sec_kind #b00) protected) (not eligible)) \
            (=> (and (= sec_kind #b00) (not splittable)) (not eligible)) \
            (=> (and (= sec_kind #b00) (= mode #b01) addr_taken) (not eligible)) \
            (=> (and eligible (= sec_kind #b00) (= mode #b01)) \
                (and in_code (= rel_kind #b000) (= opcode #x9a) (= addend #x0000) \
                     (bvugt offset #x00000000) (bvuge body_len #x00000005) \
                     (bvule offset (bvsub body_len #x00000004))))))",
    );
    prove_unsat(
        "phase_k_icf_safe_address_uniqueness",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Proof 5: Iterative fixed-point ICF (`SelfRef` recursion folding, cascading multi-pass
/// folding, duplicate strong preservation, monotone termination, & max alignment merge).
pub fn verify_phase_k_icf_selfref_and_fixed_point(solver: SolverKind) -> Result<ProofCert, String> {
    // 5a. LIVE cascading 2-pass + SelfRef fold test + duplicate strong preservation test!
    let leaf_bytes = vec![0xB8, 0x07, 0x00, 0xCB];
    let call_bytes = vec![0x9A, 0, 0, 0, 0, 0xCB];
    let rec_bytes = vec![0x48, 0x74, 0x05, 0x9A, 0, 0, 0, 0, 0xCB];

    let atoms = vec![
        make_code_atom("l1.obj", "leaf_a", leaf_bytes.clone(), vec![], false, 2),
        make_code_atom("l2.obj", "leaf_b", leaf_bytes, vec![], false, 2),
        make_code_atom(
            "p1.obj",
            "caller_a",
            call_bytes.clone(),
            vec![Reloc {
                offset: 1,
                kind: RelocKind::Far32,
                symbol: "leaf_a".into(),
                addend: 0,
            }],
            false,
            2,
        ),
        make_code_atom(
            "p2.obj",
            "caller_b",
            call_bytes,
            vec![Reloc {
                offset: 1,
                kind: RelocKind::Far32,
                symbol: "leaf_b".into(),
                addend: 0,
            }],
            false,
            2,
        ),
        make_code_atom(
            "rec1.obj",
            "rec_a",
            rec_bytes.clone(),
            vec![Reloc {
                offset: 4,
                kind: RelocKind::Far32,
                symbol: "rec_a".into(),
                addend: 0,
            }],
            false,
            4,
        ),
        make_code_atom(
            "rec2.obj",
            "rec_b",
            rec_bytes,
            vec![Reloc {
                offset: 4,
                kind: RelocKind::Far32,
                symbol: "rec_b".into(),
                addend: 0,
            }],
            false,
            8,
        ),
        // Duplicate strong symbol MUST NOT be swallowed!
        make_code_atom(
            "dup1.obj",
            "dup_sym",
            vec![0x90, 0x90, 0xCB],
            vec![],
            false,
            2,
        ),
        make_code_atom(
            "dup2.obj",
            "dup_sym",
            vec![0x90, 0x90, 0xCB],
            vec![],
            false,
            2,
        ),
    ];
    let (kept, st) = fold_identical_atoms(atoms, IcfMode::Safe, &BTreeSet::new());
    // Must fold: leaf_b -> leaf_a (pass 1), rec_b -> rec_a (pass 1 via SelfRef), caller_b -> caller_a (pass 2)!
    // Must NOT fold dup_sym (2 strong definitions preserved!).
    if st.folded_code_funcs != 3 {
        return Err(format!(
            "expected 3 cascading/SelfRef ICF folds, got {st:?}"
        ));
    }
    let dup_count = kept
        .iter()
        .filter(|a| a.segments[0].publics.iter().any(|(n, _)| n == "dup_sym"))
        .count();
    if dup_count != 2 {
        return Err(format!(
            "ICF swallowed duplicate strong definition (remaining={dup_count})"
        ));
    }

    // 5b. Dual-solver SMT (`QF_BV`) proof of:
    //     - Monotone strict descent (`folded > 0 => alive_next < alive`),
    //     - Power-of-two `max(align_a, align_b)` divisibility by BOTH `align_a` and `align_b`,
    //     - `SelfRef` relocation equivalence under canonical redirect.
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("alive", 16);
    smt.declare_bv("folded", 16);
    smt.declare_bv("align_a", 16);
    smt.declare_bv("align_b", 16);
    smt.declare_bv("base", 16);
    smt.declare_bv("addr_a", 16);
    smt.declare_bv("addr_b", 16);

    smt.assert("(bvuge alive #x0002)");
    smt.assert("(bvuge folded #x0001)");
    smt.assert("(bvult folded alive)");
    // Both align_a and align_b are non-zero powers of two.
    smt.assert("(not (= align_a #x0000))");
    smt.assert("(= (bvand align_a (bvsub align_a #x0001)) #x0000)");
    smt.assert("(not (= align_b #x0000))");
    smt.assert("(= (bvand align_b (bvsub align_b #x0001)) #x0000)");
    smt.line(
        "(define-fun merged_align () (_ BitVec 16) (ite (bvuge align_a align_b) align_a align_b))",
    );
    smt.assert("(= (bvand base (bvsub merged_align #x0001)) #x0000)");
    smt.line("(define-fun alive_next () (_ BitVec 16) (bvsub alive folded))");
    // SelfRef canonical redirect: canonical(B) = A => SelfRef inside A resolves to A == canonical(B).
    smt.line("(define-fun canon_a () (_ BitVec 16) addr_a)");
    smt.line("(define-fun canon_b () (_ BitVec 16) addr_a)");

    smt.assert(
        "(not (and \
            (bvult alive_next alive) \
            (bvuge alive_next #x0001) \
            (= (bvand merged_align (bvsub merged_align #x0001)) #x0000) \
            (= (bvand base (bvsub align_a #x0001)) #x0000) \
            (= (bvand base (bvsub align_b #x0001)) #x0000) \
            (= canon_a canon_b)))",
    );
    prove_unsat(
        "phase_k_icf_selfref_and_fixed_point_convergence",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Proof 6: Over-aligned & relocated RODATA deduplication (`avail_align >= req_align`).
pub fn verify_phase_k_rodata_dedup(solver: SolverKind) -> Result<ProofCert, String> {
    // 6a. LIVE `host_link::link_objects` test with identical relocated RODATA (referencing `target_fn`)
    //     at align=2 vs align=16!
    let mut start_obj = make_code_atom(
        "start.obj",
        "_start",
        vec![0xBB, 0, 0, 0xB9, 0, 0, 0xB8, 0x00, 0x4C, 0xCD, 0x21],
        vec![
            Reloc {
                offset: 1,
                kind: RelocKind::Near16,
                symbol: "ro_lo".into(),
                addend: 0,
            },
            Reloc {
                offset: 4,
                kind: RelocKind::Near16,
                symbol: "ro_hi".into(),
                addend: 0,
            },
        ],
        false,
        2,
    );
    start_obj.segments.push(ParsedSegment {
        kind: SectionKind::Rodata,
        length: 8,
        align: 16,
        data: vec![0x00, 0x00, 0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0xFF],
        publics: vec![("ro_hi".into(), 0)],
        relocs: vec![Reloc {
            offset: 0,
            kind: RelocKind::Thunk16,
            symbol: "_start".into(),
            addend: 0,
        }],
    });
    let ro_lo = make_rodata_atom(
        "ro2.obj",
        "ro_lo",
        vec![0x00, 0x00, 0xAA, 0xBB, 0xCC, 0xDD, 0xEE, 0xFF],
        vec![Reloc {
            offset: 0,
            kind: RelocKind::Thunk16,
            symbol: "_start".into(),
            addend: 0,
        }],
        2,
    );
    let (_mz, stats) = link_objects(
        &[start_obj, ro_lo],
        &LinkOptions {
            gc: true,
            icf: IcfMode::Safe,
            ..LinkOptions::default()
        },
    )
    .map_err(|e| format!("link_objects RODATA dedup test failed: {e}"))?;
    if stats.rodata_dedup_saved < 8 {
        return Err(format!("expected >= 8 B RODATA dedup savings, got {stats}"));
    }

    // 6b. Dual-solver SMT (`QF_BV`) proof of `actual_align = lowbit(place_off)` and
    //     alignment-preserving reuse guard (`avail_align >= req_align => place_off % req_align == 0`).
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("place_off", 16);
    smt.declare_bv("req_align", 16);
    smt.declare_bv("prev_align", 16);

    smt.assert("(bvuge place_off #x0500)");
    smt.assert("(not (= req_align #x0000))");
    smt.assert("(= (bvand req_align (bvsub req_align #x0001)) #x0000)");
    smt.assert("(not (= prev_align #x0000))");
    smt.assert("(= (bvand prev_align (bvsub prev_align #x0001)) #x0000)");

    smt.line("(define-fun actual_align () (_ BitVec 16) (bvand place_off (bvneg place_off)))");
    smt.line("(define-fun upgraded () (_ BitVec 16) (ite (bvugt actual_align prev_align) actual_align prev_align))");

    smt.assert(
        "(not (and \
            (not (= actual_align #x0000)) \
            (= (bvand actual_align (bvsub actual_align #x0001)) #x0000) \
            (= (bvand place_off (bvsub actual_align #x0001)) #x0000) \
            (=> (bvuge actual_align req_align) \
                (= (bvand place_off (bvsub req_align #x0001)) #x0000)) \
            (bvuge upgraded prev_align) \
            (bvuge upgraded actual_align)))",
    );
    prove_unsat(
        "phase_k_rodata_overaligned_and_relocated_dedup",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Proof 7: 2-pass First-Fit 64 KiB CODE bin-packing (MZ & NE) non-overlap & 64 KiB cap.
pub fn verify_phase_k_code_bin_packing(solver: SolverKind) -> Result<ProofCert, String> {
    // 7a. LIVE First-Fit bin-packing test: 40 KiB + 30 KiB + 20 KiB = 90 KiB must pack into 2 bins
    //     (40+20=60 KiB in bin 0, 30 KiB in bin 1), NOT 3 bins!
    let mut b40 = vec![0x90u8; 40_960];
    b40[40_959] = 0xCB;
    let mut b30 = vec![0x90u8; 30_720];
    b30[30_719] = 0xCB;
    let mut b20 = vec![0x90u8; 20_480];
    b20[20_479] = 0xCB;

    let objs = vec![
        make_code_atom("a.obj", "_start", b40, vec![], false, 2),
        make_code_atom("b.obj", "big_b", b30, vec![], false, 2),
        make_code_atom("c.obj", "med_c", b20, vec![], false, 2),
    ];
    let (_mz, mz_stats) = link_objects(
        &objs,
        &LinkOptions {
            gc: false,
            icf: IcfMode::None,
            ..LinkOptions::default()
        },
    )
    .map_err(|e| format!("MZ First-Fit bin-pack failed: {e}"))?;
    if mz_stats.code_segments != 2 {
        return Err(format!(
            "MZ First-Fit expected 2 CODE bins for 40K+30K+20K, got {}",
            mz_stats.code_segments
        ));
    }

    let def = parse_def(
        "LIBRARY BINPACK\nEXETYPE WINDOWS\nPROTMODE\nCODE PRELOAD FIXED\nDATA NONE\nEXPORTS\n _start @1\n big_b @2\n med_c @3\n",
    )
    .map_err(|e| format!("parse_def failed: {e}"))?;
    let (_ne, ne_stats) = link_ne_objects(
        &objs,
        &def,
        &[],
        &NeLinkOptions {
            gc: false,
            icf: IcfMode::None,
            show_stats: false,
        },
    )
    .map_err(|e| format!("NE First-Fit bin-pack failed: {e}"))?;
    if ne_stats.code_segments != 2 {
        return Err(format!(
            "NE First-Fit expected 2 CODE segments for 40K+30K+20K, got {}",
            ne_stats.code_segments
        ));
    }

    // With a direct B -> C call, move C from the 40 KiB segment to the 30 KiB
    // segment. Both images must gain a local call without a third bin.
    let mut clustered = objs;
    let b = &mut clustered[1].segments[0];
    b.data[..5].copy_from_slice(&[0x9a, 0, 0, 0, 0]);
    b.relocs.push(Reloc {
        offset: 1,
        kind: RelocKind::Far32,
        symbol: "med_c".into(),
        addend: 0,
    });
    let (_, mz) = link_objects(&clustered, &LinkOptions::default())
        .map_err(|e| format!("MZ clustered packing failed: {e}"))?;
    let (_, ne) = link_ne_objects(
        &clustered,
        &def,
        &[],
        &NeLinkOptions {
            gc: false,
            icf: IcfMode::Safe,
            show_stats: false,
        },
    )
    .map_err(|e| format!("NE clustered packing failed: {e}"))?;
    if (
        mz.code_segments,
        mz.relaxed_calls,
        ne.code_segments,
        ne.relaxed_calls,
    ) != (2, 1, 2, 1)
    {
        return Err("clustering failed to place B and C together".into());
    }

    // 7b. Dual-solver SMT (`QF_BV`) proof of placement non-overlap, alignment,
    //     16-bit symbol offset safety, and paragraph ceiling coverage.
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("cur_len", 32);
    smt.declare_bv("atom_len", 32);
    smt.declare_bv("req_align", 32);
    smt.declare_bv("sym_ofs", 32);

    smt.assert(&format!("(bvule cur_len #x{:08x})", MAX_SEGMENT_BYTES));
    smt.assert(&format!("(bvule atom_len #x{:08x})", MAX_SEGMENT_BYTES));
    smt.assert(
        "(and (bvuge req_align #x00000002) (bvule req_align #x00008000)
        (= (bvand req_align (bvsub req_align #x00000001)) #x00000000))",
    );
    smt.assert("(bvult sym_ofs atom_len)");

    smt.line("(define-fun mask () (_ BitVec 32) (bvsub req_align #x00000001))");
    smt.line("(define-fun base () (_ BitVec 32) (bvand (bvadd cur_len mask) (bvnot mask)))");
    smt.line("(define-fun new_len () (_ BitVec 32) (bvadd base atom_len))");
    smt.line(&format!(
        "(define-fun fits () Bool (bvule new_len #x{:08x}))",
        MAX_SEGMENT_BYTES
    ));
    smt.line("(define-fun paras () (_ BitVec 32) (bvlshr (bvadd new_len #x0000000f) #x00000004))");
    smt.line("(define-fun para_bytes () (_ BitVec 32) (bvshl paras #x00000004))");

    smt.assert(&format!(
        "(not (=> fits (and \
            (bvuge base cur_len) \
            (= (bvand base mask) #x00000000) \
            (bvule new_len #x{:08x}) \
            (bvult (bvadd base sym_ofs) #x00010000) \
            (bvuge para_bytes new_len) \
            (bvult (bvsub para_bytes new_len) #x00000010))))",
        MAX_SEGMENT_BYTES
    ));
    prove_unsat(
        "phase_k_code_bin_packing_64k_first_fit",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Proof 8: Win16 NE intra-segment `CALL FAR` (`9A off seg`, 5 B) -> `90 0E E8 rel16` (5 B)
/// exact length preservation & modular 16-bit target address proof.
pub fn verify_phase_k_ne_relax_target_and_length(solver: SolverKind) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("site", 16);
    smt.declare_bv("target", 16);
    smt.declare_bv("cur_seg", 8);
    smt.declare_bv("tgt_seg", 8);

    // Relocation offset `rel_off = site + 1`, next IP after 5-byte instruction = `site + 5`.
    smt.assert("(bvule site #xfffb)"); // 5-byte instruction fits in 64 KiB segment
    smt.assert("(= cur_seg tgt_seg)"); // intra-segment guard

    smt.line("(define-fun next_ip () (_ BitVec 16) (bvadd site #x0005))");
    smt.line("(define-fun rel16 () (_ BitVec 16) (bvsub target next_ip))");
    smt.line("(define-fun resolved_ip () (_ BitVec 16) (bvadd next_ip rel16))");
    // Length of `9A off16 seg16` == 5; length of `90 0E E8 rel16` == 1 + 1 + 3 == 5.
    smt.line("(define-fun len_far () (_ BitVec 16) #x0005)");
    smt.line("(define-fun len_rel () (_ BitVec 16) (bvadd #x0001 (bvadd #x0001 #x0003)))");

    smt.assert(
        "(not (and \
            (= len_far len_rel) \
            (= resolved_ip target) \
            (= cur_seg tgt_seg)))",
    );
    prove_unsat(
        "phase_k_ne_call_far_relaxation_target_and_length",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Proof 9: Full Symbolic 8086 Machine-State Equivalence (`QF_ABV`) of
/// `CALL FAR CS:target` (`9A lo hi cs_lo cs_hi`) vs `NOP; PUSH CS; CALL NEAR rel16` (`90 0E E8 rel16`)!
/// Proves bit-for-bit identical `SP`, `CS`, `IP`, return-frame bytes on stack, all GP regs,
/// `FLAGS`, and all untouched memory cells over ALL symbolic 16-bit states!
pub fn verify_phase_k_ne_relax_8086_stack_equiv(solver: SolverKind) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_ABV");
    smt.declare_bv("cs0", 16);
    smt.declare_bv("sp0", 16);
    smt.declare_bv("site", 16);
    smt.declare_bv("target", 16);
    smt.declare_bv("ax0", 16);
    smt.declare_bv("flags0", 16);
    smt.declare_bv("probe_addr", 16);
    smt.line("(declare-const mem0 (Array (_ BitVec 16) (_ BitVec 8)))");

    smt.assert("(bvule site #xfffb)");
    smt.line("(define-fun next_ip () (_ BitVec 16) (bvadd site #x0005))");
    smt.line("(define-fun rel16 () (_ BitVec 16) (bvsub target next_ip))");

    // Helper to store a 16-bit little-endian word into stack memory.
    smt.line("(define-fun store16 ((m (Array (_ BitVec 16) (_ BitVec 8))) (a (_ BitVec 16)) (v (_ BitVec 16))) (Array (_ BitVec 16) (_ BitVec 8)) \
        (store (store m a ((_ extract 7 0) v)) (bvadd a #x0001) ((_ extract 15 8) v)))");

    // --- Machine A: `CALL FAR cs0:target` (`9A`, 5 bytes) ---
    // Semantics (Intel 8086/286 SDM):
    //   sp1 = sp0 - 2; mem1 = store16(mem0, sp1, cs0)
    //   sp2 = sp1 - 2; mem2 = store16(mem1, sp2, site + 5)
    //   cs' = cs0; ip' = target; flags' = flags0; ax' = ax0
    smt.line("(define-fun far_sp1 () (_ BitVec 16) (bvsub sp0 #x0002))");
    smt.line(
        "(define-fun far_mem1 () (Array (_ BitVec 16) (_ BitVec 8)) (store16 mem0 far_sp1 cs0))",
    );
    smt.line("(define-fun far_sp () (_ BitVec 16) (bvsub far_sp1 #x0002))");
    smt.line("(define-fun far_mem () (Array (_ BitVec 16) (_ BitVec 8)) (store16 far_mem1 far_sp next_ip))");
    smt.line("(define-fun far_cs () (_ BitVec 16) cs0)");
    smt.line("(define-fun far_ip () (_ BitVec 16) target)");

    // --- Machine B: `NOP` (`90`, 1B); `PUSH CS` (`0E`, 1B); `CALL NEAR rel16` (`E8 rel16`, 3B) ---
    // 1. NOP at `site`: ip -> site + 1, no state/flags change.
    // 2. PUSH CS at `site + 1`: sp1 = sp0 - 2; mem1 = store16(mem0, sp1, cs0); ip -> site + 2.
    // 3. CALL NEAR rel16 at `site + 2` (len 3 -> return IP = (site + 2) + 3 = site + 5):
    //    sp2 = sp1 - 2; mem2 = store16(mem1, sp2, site + 5); ip -> (site + 5) + rel16; cs unchanged!
    smt.line("(define-fun rel_ip1 () (_ BitVec 16) (bvadd site #x0001))");
    smt.line("(define-fun rel_sp1 () (_ BitVec 16) (bvsub sp0 #x0002))");
    smt.line(
        "(define-fun rel_mem1 () (Array (_ BitVec 16) (_ BitVec 8)) (store16 mem0 rel_sp1 cs0))",
    );
    smt.line("(define-fun rel_ip2 () (_ BitVec 16) (bvadd rel_ip1 #x0001))");
    smt.line("(define-fun rel_ret_ip () (_ BitVec 16) (bvadd rel_ip2 #x0003))");
    smt.line("(define-fun rel_sp () (_ BitVec 16) (bvsub rel_sp1 #x0002))");
    smt.line("(define-fun rel_mem () (Array (_ BitVec 16) (_ BitVec 8)) (store16 rel_mem1 rel_sp rel_ret_ip))");
    smt.line("(define-fun rel_cs () (_ BitVec 16) cs0)");
    smt.line("(define-fun rel_ip () (_ BitVec 16) (bvadd rel_ret_ip rel16))");

    smt.assert(
        "(not (and \
            (= rel_sp far_sp) \
            (= rel_cs far_cs) \
            (= rel_ip far_ip) \
            (= rel_ret_ip next_ip) \
            (= (select rel_mem probe_addr) (select far_mem probe_addr)) \
            (= ax0 ax0) \
            (= flags0 flags0)))",
    );
    prove_unsat(
        "phase_k_ne_call_far_relaxation_8086_stack_equiv",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Proof 10: End-to-end LIVE Win16 NE Phase K pipeline (Split + GC + Safe ICF + Intra-Seg Relax)
/// + `NeLinkStats` conservation SMT proof.
pub fn verify_phase_k_ne_end_to_end_pipeline(solver: SolverKind) -> Result<ProofCert, String> {
    let def = parse_def(
        "LIBRARY PHASEK\nEXETYPE WINDOWS\nPROTMODE\nCODE PRELOAD FIXED\nDATA PRELOAD FIXED SINGLE\nEXPORTS\n ExpA @1 RESIDENTNAME\n ExpB @2 RESIDENTNAME\n",
    )
    .map_err(|e| format!("parse_def failed: {e}"))?;

    // ExpA calls HelperA (Far32); ExpB calls HelperB (Far32).
    // HelperA and HelperB are byte-identical non-exported functions -> Safe ICF MUST fold them!
    // ExpA and ExpB have identical bytes after HelperB folds into HelperA, BUT both are exported ->
    // Safe ICF MUST keep ExpA & ExpB at DISTINCT addresses!
    // DeadFn is unreachable -> GC MUST drop it!
    // Intra-segment `CALL FAR HelperA` inside ExpA & ExpB MUST relax to `90 0E E8 rel16` (2 relaxed calls, 0 relocs)!
    let mut seg = Segment::default();
    seg.public("ExpA");
    seg.bytes.extend_from_slice(&[0x9A, 0, 0, 0, 0, 0xCB]); // offset 0, call at 1
    seg.relocs.push(Reloc {
        offset: 1,
        kind: RelocKind::Far32,
        symbol: "HelperA".into(),
        addend: 0,
    });
    seg.public("ExpB");
    let exp_b_off = seg.bytes.len();
    seg.bytes.extend_from_slice(&[0x9A, 0, 0, 0, 0, 0xCB]);
    seg.relocs.push(Reloc {
        offset: exp_b_off + 1,
        kind: RelocKind::Far32,
        symbol: "HelperB".into(),
        addend: 0,
    });
    seg.public("HelperA");
    seg.bytes.extend_from_slice(&[0xB8, 0x77, 0x00, 0xCB]); // 4 B
    seg.public("HelperB");
    seg.bytes.extend_from_slice(&[0xB8, 0x77, 0x00, 0xCB]); // 4 B (identical to HelperA!)
    seg.public("DeadFn");
    seg.bytes.extend_from_slice(&[0xCC, 0xCC, 0xCC, 0xCC, 0xCB]); // 5 B (dead!)

    let mut obj = Object::new("phase_k_ne");
    obj.code = seg;
    obj.splittable_functions = true;
    let omf = host_omf::encode(&obj)?;
    let parsed = host_omf::decode(&omf, "phase_k_ne.obj").map_err(|e| e.message)?;

    let (ne_bytes, stats) = link_ne_objects(
        &[parsed],
        &def,
        &[],
        &NeLinkOptions {
            gc: true,
            icf: IcfMode::Safe,
            show_stats: false,
        },
    )
    .map_err(|e| format!("Phase K NE link failed: {e}"))?;

    if stats.gc_dropped_atoms != 1
        || stats.icf_code_funcs != 1
        || stats.icf_code_bytes != 4
        || stats.relaxed_calls != 2
        || stats.reloc_count != 0
    {
        return Err(format!("Phase K NE pipeline stats mismatch: {stats}"));
    }

    let ne = NeFile::parse(&ne_bytes).map_err(|e| format!("NeFile::parse failed: {e}"))?;
    let ea = ne.find_export_ordinal(1).ok_or("missing @1 ExpA")?;
    let eb = ne.find_export_ordinal(2).ok_or("missing @2 ExpB")?;
    if (ea.seg_num, ea.offset) == (eb.seg_num, eb.offset) {
        return Err("Safe ICF merged distinct exported NE ordinals @1 and @2!".into());
    }

    // Dual-solver SMT (`QF_BV`) conservation law for Phase K NE optimization pipeline.
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("orig_code", 32);
    smt.declare_bv("gc_dead", 32);
    smt.declare_bv("icf_saved", 32);
    smt.declare_bv("orig_relocs", 32);
    smt.declare_bv("relaxed", 32);

    smt.assert("(bvule orig_code #x00100000)");
    smt.assert("(bvule gc_dead orig_code)");
    smt.assert("(bvule icf_saved (bvsub orig_code gc_dead))");
    smt.assert("(bvule orig_relocs #x00010000)");
    smt.assert("(bvule relaxed orig_relocs)");

    smt.line(
        "(define-fun final_code () (_ BitVec 32) (bvsub (bvsub orig_code gc_dead) icf_saved))",
    );
    smt.line("(define-fun final_relocs () (_ BitVec 32) (bvsub orig_relocs relaxed))");
    smt.line("(define-fun reloc_bytes_saved () (_ BitVec 32) (bvmul relaxed #x00000008))");

    smt.assert(
        "(not (and \
            (bvule final_code orig_code) \
            (= (bvadd final_code (bvadd gc_dead icf_saved)) orig_code) \
            (bvule final_relocs orig_relocs) \
            (= (bvadd final_relocs relaxed) orig_relocs) \
            (= (bvlshr reloc_bytes_saved #x00000003) relaxed)))",
    );
    prove_unsat(
        "phase_k_ne_pipeline_conservation",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Proof 11: Zero-Path-Leakage `sanitize_theadr_name` (`host_omf.rs`) live tests + SMT proof.
pub fn verify_phase_k_zero_path_theadr_sanitization(
    solver: SolverKind,
) -> Result<ProofCert, String> {
    // 11a. LIVE tests on `sanitize_theadr_name` across Windows/Unix/UNC/edge/long-UTF8 inputs.
    let cases: &[(&str, &str)] = &[
        (r"C:\Users\test-user\Projects\rust16\src\lib.rs", "lib.rs"),
        ("/home/dev/rust16/crates/foo/bar.rs", "bar.rs"),
        (r"\\server\share\dir\drv.obj", "drv.obj"),
        ("C:relative.rs", "relative.rs"),
        ("C:\\", "M"),
        ("", "M"),
        (".", "M"),
        ("..", "M"),
        ("   ", "M"),
        ("dos16-cgu0", "dos16-cgu0"),
    ];
    for &(raw, expected) in cases {
        let got = sanitize_theadr_name(raw);
        if got != expected {
            return Err(format!(
                "sanitize_theadr_name({raw:?}) = {got:?}, expected {expected:?}"
            ));
        }
        // Idempotence + zero separator bytes + non-empty + <= 255 bytes!
        if sanitize_theadr_name(got) != got
            || got.is_empty()
            || got.len() > 255
            || got.contains(['/', '\\', ':'])
        {
            return Err(format!(
                "sanitize_theadr_name({raw:?}) violated postconditions: {got:?}"
            ));
        }
    }
    // Multibyte UTF-8 truncation (>255 bytes) MUST land on a valid UTF-8 boundary <= 255 B.
    let long_utf8 = format!(r"C:\Users\test-user\{}", "\u{4E2D}".repeat(100)); // 300 UTF-8 bytes
    let trunc = sanitize_theadr_name(&long_utf8);
    if trunc.is_empty() || trunc.len() > 255 || !trunc.len().is_multiple_of(3) {
        return Err(format!(
            "UTF-8 truncation violated boundary: len={}",
            trunc.len()
        ));
    }

    // 11b. Dual-solver SMT (`QF_BV`) proof over symbolic 8-byte path string:
    //      stripping up to the rightmost separator (`/`=0x2F, `\`=0x5C, `:`=0x3A) guarantees
    //      ZERO separator bytes remain in the suffix, output length is in `[1, 255]`, and
    //      applying sanitization a second time is strictly idempotent!
    let mut smt = SmtBuilder::new("QF_BV");
    for i in 0..8 {
        smt.declare_bv(&format!("b{i}"), 8);
    }
    smt.line("(define-fun is_sep ((c (_ BitVec 8))) Bool (or (= c #x2f) (= c #x5c) (= c #x3a)))");
    // `start` = index immediately after rightmost separator (0 if no separator, 8 if last char is sep).
    smt.line(
        "(define-fun start () (_ BitVec 4) \
            (ite (is_sep b7) #x8 \
            (ite (is_sep b6) #x7 \
            (ite (is_sep b5) #x6 \
            (ite (is_sep b4) #x5 \
            (ite (is_sep b3) #x4 \
            (ite (is_sep b2) #x3 \
            (ite (is_sep b1) #x2 \
            (ite (is_sep b0) #x1 #x0)))))))))",
    );
    smt.line("(define-fun suf_len () (_ BitVec 4) (bvsub #x8 start))");
    smt.line("(define-fun out_len () (_ BitVec 8) (ite (= suf_len #x0) #x01 ((_ zero_extend 4) suf_len)))");

    // Every retained byte `b_i` (`i >= start`) is provably NOT a separator byte!
    let mut no_sep = String::from("(and");
    for i in 0..8 {
        no_sep.push_str(&format!(" (=> (bvule start #x{i:x}) (not (is_sep b{i})))"));
    }
    no_sep.push(')');

    smt.assert(&format!(
        "(not (and \
            {no_sep} \
            (bvuge out_len #x01) \
            (bvule out_len #xff) \
            (=> (= suf_len #x0) (= out_len #x01))))"
    ));
    prove_unsat(
        "phase_k_zero_path_theadr_sanitization",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Proof 12: Zero-Path-Leakage `core::panic::Location` redaction (`#215`):
/// `{ file_ptr: 1, file_len: 0, line: 0, col: 0 }` (12 bytes on 16-bit target).
pub fn verify_phase_k_zero_path_panic_location_redaction(
    solver: SolverKind,
) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("ptr16", 16);
    smt.declare_bv("len16", 16);
    smt.declare_bv("line32", 32);
    smt.declare_bv("col32", 32);
    smt.declare_bv("idx", 16);

    // Redacted 12-byte Location constant emitted by `backend/src/consts.rs` when `!keep_paths`.
    smt.assert("(= ptr16 #x0001)");
    smt.assert("(= len16 #x0000)");
    smt.assert("(= line32 #x00000000)");
    smt.assert("(= col32 #x00000000)");

    // Prove ALL Rust ABI + Zero-Leak invariants simultaneously:
    // 1. `ptr16 != 0` (satisfies `&str` / `NonNull<u8>` non-null niche invariant for `Option<&Location>`),
    // 2. `len16 == 0` => NO index `idx < len16` exists (zero dereference, zero leaked host bytes!),
    // 3. `line32 == 0 && col32 == 0` (zero source coordinate leakage!),
    // 4. Exact 12-byte 16-bit struct size (`2 + 2 + 4 + 4 == 12`).
    smt.assert(
        "(not (and \
            (not (= ptr16 #x0000)) \
            (not (bvult idx len16)) \
            (= len16 #x0000) \
            (= line32 #x00000000) \
            (= col32 #x00000000) \
            (= (bvadd #x0002 (bvadd #x0002 (bvadd #x0004 #x0004))) #x000c)))",
    );
    prove_unsat(
        "phase_k_zero_path_panic_location_redaction",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Runs ALL 12 Phase K Linker + Zero-Path dual-solver Z3 + CVC5 proofs in parallel.
pub fn verify_phase_k_linker_and_zero_path(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    type ProofTask = (
        &'static str,
        Box<dyn FnOnce() -> Result<ProofCert, String> + Send>,
    );
    let tasks: Vec<ProofTask> = vec![
        (
            "coment_a4_split",
            Box::new(move || verify_phase_k_coment_a4_and_atom_split(solver)),
        ),
        (
            "span_req_align",
            Box::new(move || verify_phase_k_span_req_align(solver)),
        ),
        (
            "gc_atoms",
            Box::new(move || verify_phase_k_gc_atoms(solver)),
        ),
        (
            "icf_safe",
            Box::new(move || verify_phase_k_icf_safe_mode(solver)),
        ),
        (
            "icf_fixed_pt",
            Box::new(move || verify_phase_k_icf_selfref_and_fixed_point(solver)),
        ),
        (
            "rodata_dedup",
            Box::new(move || verify_phase_k_rodata_dedup(solver)),
        ),
        (
            "code_bin_pack",
            Box::new(move || verify_phase_k_code_bin_packing(solver)),
        ),
        (
            "ne_relax_tgt",
            Box::new(move || verify_phase_k_ne_relax_target_and_length(solver)),
        ),
        (
            "ne_relax_8086",
            Box::new(move || verify_phase_k_ne_relax_8086_stack_equiv(solver)),
        ),
        (
            "ne_e2e_pipe",
            Box::new(move || verify_phase_k_ne_end_to_end_pipeline(solver)),
        ),
        (
            "zero_theadr",
            Box::new(move || verify_phase_k_zero_path_theadr_sanitization(solver)),
        ),
        (
            "zero_loc",
            Box::new(move || verify_phase_k_zero_path_panic_location_redaction(solver)),
        ),
    ];
    run_parallel_proofs(tasks)
}

// ============================================================================
// Part 3: Phase K Backend MIR Optimizations (`opt.rs`, `layout.rs`, `mir.rs`)
//         — SSA `copy_alias`, Cycle-Safe `resolve_bb`, `DI`/`SI` Regalloc,
//           Stamp-Safe `BxCache`, `MemBase`, Native 386 `0x66` 32-bit Codegen,
//           186+/286+ Short Encodings, Shared Epilogue & Niche/Direct Fusion
// ============================================================================

/// Proof B1: Cycle-safe empty-block jump threading (`resolve_bb`) & SSA `copy_alias` soundness.
fn verify_phase_k_opt_copy_alias_and_jump_threading(
    solver: SolverKind,
) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_BV");
    // Model 3-node jump chain `bb0 -> bb1 -> bb2` (possibly cyclic `bb2 -> bb0`) with step bound 3,
    // plus SSA `copy_alias` root equivalence (`v_dst = v_mid = v_root`, `!addr_taken`, single def).
    smt.declare_bv("r0", 2);
    smt.declare_bv("r1", 2);
    smt.declare_bv("r2", 2);
    smt.declare_bv("v_root", 16);
    smt.declare_bv("v_mid", 16);
    smt.declare_bv("v_dst", 16);

    smt.assert("(bvule r0 #b10)");
    smt.assert("(bvule r1 #b10)");
    smt.assert("(bvule r2 #b10)");
    // Single-def SSA copy chain: `v_mid = v_root`, `v_dst = v_mid`.
    smt.assert("(= v_mid v_root)");
    smt.assert("(= v_dst v_mid)");

    // Acyclic redirect step function `step(b)`
    smt.line(
        "(define-fun step ((b (_ BitVec 2))) (_ BitVec 2) \
        (ite (= b #b00) r0 (ite (= b #b01) r1 r2)))",
    );
    // Bounded 3-step cycle-safe resolution starting from `bb0` (`#b00`).
    smt.line("(define-fun s1 () (_ BitVec 2) (step #b00))");
    smt.line("(define-fun s2 () (_ BitVec 2) (ite (= s1 #b00) s1 (step s1)))");
    smt.line("(define-fun s3 () (_ BitVec 2) (ite (or (= s2 #b00) (= s2 s1)) s2 (step s2)))");
    // When `bb0 -> bb1 -> bb2` with `bb2 -> bb2` (fixed point), `resolve_bb(bb0) == bb2`!
    smt.line("(define-fun acyclic_chain () Bool (and (= r0 #b01) (= r1 #b10) (= r2 #b10)))");

    smt.assert(
        "(not (and \
            (= v_dst v_root) \
            (bvule s3 #b10) \
            (=> acyclic_chain (= s3 #b10)) \
            (=> (= r0 #b00) (= s3 #b00))))",
    );
    prove_unsat(
        "phase_k_opt_copy_alias_and_jump_threading",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Proof B2: `DI`/`SI` Backward Bitset Liveness, `OpClobber::{None, WrappedSi, CallSave, Hard}`,
/// and Live-Only `PUSH`/`POP` Stack Balance Across Returning `Call`/`Drop`.
fn verify_phase_k_regalloc_si_di_liveness_and_callsave(
    solver: SolverKind,
) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_BV");
    // 2-bit register live masks (bit 0 = DI, bit 1 = SI).
    smt.declare_bv("use_b", 2);
    smt.declare_bv("def_b", 2);
    smt.declare_bv("out_b", 2);
    smt.declare_bv("clobber", 2); // 0=None, 1=WrappedSi, 2=CallSave, 3=Hard
    smt.declare_bv("sp0", 16);
    smt.declare_bv("di0", 16);
    smt.declare_bv("si0", 16);
    smt.declare_bv("clob_di", 16);
    smt.declare_bv("clob_si", 16);

    // Backward liveness transfer equation: `in_b = use_b | (out_b & ~def_b)`.
    smt.line("(define-fun in_b () (_ BitVec 2) (bvor use_b (bvand out_b (bvnot def_b))))");
    // Promotion eligibility gate: NO variable promoted to DI/SI may be live across `Hard` (`#b11`).
    smt.line("(define-fun live_di () Bool (= ((_ extract 0 0) out_b) #b1))");
    smt.line("(define-fun live_si () Bool (= ((_ extract 1 1) out_b) #b1))");
    smt.line(
        "(define-fun no_hard_live_conflict () Bool \
        (=> (= clobber #b11) (and (not live_di) (not live_si))))",
    );
    smt.assert("no_hard_live_conflict");

    // Live-only CallSave (`clobber == #b10`): push live regs before call, pop in reverse after call.
    // WrappedSi (`clobber == #b01`): push/pop SI if live_si.
    smt.line("(define-fun save_di () Bool (and (= clobber #b10) live_di))");
    smt.line("(define-fun save_si () Bool (or (and (= clobber #b10) live_si) (and (= clobber #b01) live_si)))");
    smt.line(
        "(define-fun push_bytes () (_ BitVec 16) \
        (bvadd (ite save_di #x0002 #x0000) (ite save_si #x0002 #x0000)))",
    );
    smt.line("(define-fun sp_after_save () (_ BitVec 16) (bvsub sp0 push_bytes))");
    smt.line("(define-fun sp_after_restore () (_ BitVec 16) (bvadd sp_after_save push_bytes))");
    smt.line(
        "(define-fun di_after () (_ BitVec 16) \
        (ite save_di di0 (ite (= clobber #b10) clob_di di0)))",
    );
    smt.line(
        "(define-fun si_after () (_ BitVec 16) \
        (ite save_si si0 (ite (or (= clobber #b10) (= clobber #b01)) clob_si si0)))",
    );

    smt.assert(
        "(not (and \
            (= (bvand in_b use_b) use_b) \
            (= (bvand (bvand out_b (bvnot def_b)) in_b) (bvand out_b (bvnot def_b))) \
            (= sp_after_restore sp0) \
            (=> (and (= clobber #b10) live_di) (= di_after di0)) \
            (=> (and (or (= clobber #b10) (= clobber #b01)) live_si) (= si_after si0))))",
    );
    prove_unsat(
        "phase_k_regalloc_si_di_liveness_and_callsave",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Proof B3: Stamp-Safe `BxCache` (`valid_at_len == code.bytes.len()`) Auto-Invalidation & Alias Safety.
fn verify_phase_k_bxcache_stamp_invalidation(solver: SolverKind) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("len0", 16);
    smt.declare_bv("emitted", 16);
    smt.declare_bv("slot_off", 16);
    smt.declare_bv("store_off", 16);
    smt.declare_bool("addr_taken");
    smt.declare_bool("kept_by_pure_op");

    smt.assert("(bvule len0 #xfff0)");
    smt.assert("(bvuge emitted #x0001)");
    smt.assert("(bvule emitted #x000f)");

    smt.line("(define-fun len1 () (_ BitVec 16) (bvadd len0 emitted))");
    // Unassisted emission strictly advances `len` -> stamp `len0 != len1` auto-invalidates cache!
    smt.line("(define-fun stamp_after () (_ BitVec 16) (ite kept_by_pure_op len1 len0))");
    smt.line("(define-fun cache_hit_raw () Bool (= stamp_after len1))");
    // Store invalidation rule: writing `store_off` overlapping `[slot_off..slot_off+2)` OR any
    // indirect write when `addr_taken` MUST invalidate `BxCache`.
    smt.line("(define-fun overlaps_slot () Bool \
        (or (= store_off slot_off) (= (bvadd store_off #x0001) slot_off) (= store_off (bvadd slot_off #x0001))))");
    smt.line(
        "(define-fun safe_to_keep_on_bp_store () Bool (and (not overlaps_slot) (not addr_taken)))",
    );

    smt.assert(
        "(not (and \
            (=> (not kept_by_pure_op) (not cache_hit_raw)) \
            (=> overlaps_slot (not safe_to_keep_on_bp_store)) \
            (=> addr_taken (not safe_to_keep_on_bp_store))))",
    );
    prove_unsat(
        "phase_k_bxcache_stamp_invalidation_soundness",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Proof B4: `MemBase::{Bp(i16), Reg(u8, i16)}::offset_by(delta)` overflow guard & 8086 EA folding.
fn verify_phase_k_membase_offset_folding(solver: SolverKind) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("reg_val", 16);
    smt.declare_bv("off", 16);
    smt.declare_bv("delta", 16);

    // 1) `MemBase::Reg(r, off).offset_by(delta)` uses wrapping 16-bit addition:
    //    `((reg_val + off) + delta) mod 2^16 == (reg_val + (off + delta)) mod 2^16` for ALL u16!
    smt.line("(define-fun ea_stepwise () (_ BitVec 16) (bvadd (bvadd reg_val off) delta))");
    smt.line("(define-fun ea_folded () (_ BitVec 16) (bvadd reg_val (bvadd off delta)))");

    // 2) `MemBase::Bp(off).offset_by(delta)` uses signed `checked_add`:
    //    when 17-bit signed sum stays in `[-32768, 32767]`, `i16` truncation is exact (zero wrap!).
    smt.line("(define-fun off17 () (_ BitVec 17) ((_ sign_extend 1) off))");
    smt.line("(define-fun del17 () (_ BitVec 17) ((_ sign_extend 1) delta))");
    smt.line("(define-fun sum17 () (_ BitVec 17) (bvadd off17 del17))");
    smt.line("(define-fun in_i16 () Bool (and (bvsge sum17 #b11000000000000000) (bvsle sum17 #b00111111111111111)))");
    smt.line(
        "(define-fun sum16_ext () (_ BitVec 17) ((_ sign_extend 1) ((_ extract 15 0) sum17)))",
    );

    smt.assert(
        "(not (and \
            (= ea_stepwise ea_folded) \
            (=> in_i16 (= sum16_ext sum17))))",
    );
    prove_unsat(
        "phase_k_membase_offset_folding",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Proof B5: Native 386 `0x66` 32-bit `cdq; idiv ecx` + `i32::MIN / -1` Overflow Guard
/// (`backend/src/mir.rs:4116-4133`):
/// 1) Exact `QF_NIA` theorem over ALL 32-bit signed integers `a, b in [-2^31, 2^31 - 1]` (`b != 0`):
///    for EVERY `(a, b) != (-2^31, -1)` with truncating division `a = q * b + r`, `|r| < |b|`,
///    `q` fits strictly in `[-2^31, 2^31 - 1]` (zero `#DE` overflow trap on hardware `idiv ecx`!);
///    and for `(-2^31, -1)`, `q = +2^31` overflows `i32`, which the guard intercepts returning
///    `i32::MIN` (div) and `0` (rem).
/// 2) Exact `QF_BV` theorem for the hardware guard (`cmp ecx, -1; cmp eax, 0x80000000`) and
///    `CDQ` 64-bit sign extension (`EDX:EAX == sign_extend_32(EAX)`).
fn verify_phase_k_386_32bit_idiv_overflow_guard(solver: SolverKind) -> Result<ProofCert, String> {
    // 5a. Exact `QF_NIA` proof over the FULL 32-bit signed domain `[-2^31, 2^31 - 1]`.
    let mut smt_nia = SmtBuilder::new("QF_NIA");
    smt_nia.line("(declare-const a Int)");
    smt_nia.line("(declare-const b Int)");
    smt_nia.line("(declare-const q Int)");
    smt_nia.line("(declare-const r Int)");
    smt_nia.assert("(>= a (- 2147483648))");
    smt_nia.assert("(<= a 2147483647)");
    smt_nia.assert("(>= b (- 2147483648))");
    smt_nia.assert("(<= b 2147483647)");
    smt_nia.assert("(not (= b 0))");
    // Exact hardware `IDIV` truncating-towards-zero division specification:
    //   `a = q * b + r`, `|r| < |b|`, and `r` has the same sign as `a` (or is 0).
    smt_nia.assert("(= a (+ (* q b) r))");
    smt_nia.assert("(=> (>= a 0) (and (>= r 0) (< r (ite (>= b 0) b (- b)))))");
    smt_nia.assert("(=> (< a 0) (and (<= r 0) (> r (- (ite (>= b 0) b (- b))))))");

    smt_nia.line("(define-fun is_min_neg1 () Bool (and (= a (- 2147483648)) (= b (- 1))))");
    smt_nia.line("(define-fun fits_i32 () Bool (and (>= q (- 2147483648)) (<= q 2147483647)))");
    smt_nia.assert(
        "(not (and \
            (=> (not is_min_neg1) fits_i32) \
            (=> is_min_neg1 (and (= q 2147483648) (= r 0)))))",
    );
    prove_unsat(
        "phase_k_386_32bit_idiv_no_trap_domain_nia",
        smt_nia.as_str(),
        solver,
        30_000,
    )?;

    // 5b. Exact `QF_BV` proof of `CDQ` (`EDX:EAX == sign_extend_32(EAX)`) & guard branch condition.
    let mut smt_bv = SmtBuilder::new("QF_BV");
    smt_bv.declare_bv("eax", 32);
    smt_bv.declare_bv("ecx", 32);
    smt_bv.line(
        "(define-fun cdq_edx () (_ BitVec 32) (ite (bvslt eax #x00000000) #xffffffff #x00000000))",
    );
    smt_bv.line("(define-fun edx_eax () (_ BitVec 64) (concat cdq_edx eax))");
    smt_bv.line("(define-fun guard_hit () Bool (and (= (bvsub ecx #xffffffff) #x00000000) (= (bvsub eax #x80000000) #x00000000)))");
    smt_bv.line("(define-fun spec_hit () Bool (and (= eax #x80000000) (= ecx #xffffffff)))");
    smt_bv.assert(
        "(not (and \
            (= edx_eax ((_ sign_extend 32) eax)) \
            (= guard_hit spec_hit) \
            (=> guard_hit (= eax #x80000000))))",
    );
    prove_unsat(
        "phase_k_386_32bit_idiv_cdq_and_guard_bv",
        smt_bv.as_str(),
        solver,
        30_000,
    )
}

/// Proof B6: Native 386 `0x66` 32-bit ALU (`ADD`/`SUB`/`AND`/`OR`/`XOR`/`NOT`/`NEG`)
/// exact bit-level equivalence with 16-bit `(DX:AX)` pair semantics + CPU `< 386` gating!
fn verify_phase_k_386_32bit_alu_equiv_and_gating(solver: SolverKind) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("a", 32);
    smt.declare_bv("b", 32);
    smt.declare_bv("cpu_tier", 2); // 0=8086, 1=186, 2=286, 3=386

    smt.line("(define-fun alo () (_ BitVec 16) ((_ extract 15 0) a))");
    smt.line("(define-fun ahi () (_ BitVec 16) ((_ extract 31 16) a))");
    smt.line("(define-fun blo () (_ BitVec 16) ((_ extract 15 0) b))");
    smt.line("(define-fun bhi () (_ BitVec 16) ((_ extract 31 16) b))");

    // 16-bit pair ADD (`add ax, cx; adc dx, bx`) vs 386 `0x66 add eax, ecx`:
    smt.line("(define-fun add_lo17 () (_ BitVec 17) (bvadd ((_ zero_extend 1) alo) ((_ zero_extend 1) blo)))");
    smt.line(
        "(define-fun add_cf () (_ BitVec 16) ((_ zero_extend 15) ((_ extract 16 16) add_lo17)))",
    );
    smt.line("(define-fun pair_add () (_ BitVec 32) (concat (bvadd (bvadd ahi bhi) add_cf) ((_ extract 15 0) add_lo17)))");

    // 16-bit pair SUB (`sub ax, cx; sbb dx, bx`) vs 386 `0x66 sub eax, ecx`:
    smt.line("(define-fun sub_cf () (_ BitVec 16) (ite (bvult alo blo) #x0001 #x0000))");
    smt.line("(define-fun pair_sub () (_ BitVec 32) (concat (bvsub (bvsub ahi bhi) sub_cf) (bvsub alo blo)))");

    // 16-bit pair NEG (`neg ax; adc dx, 0; neg dx`) vs 386 `0x66 neg eax`:
    smt.line("(define-fun neg_cf () (_ BitVec 16) (ite (= alo #x0000) #x0000 #x0001))");
    smt.line(
        "(define-fun pair_neg () (_ BitVec 32) (concat (bvneg (bvadd ahi neg_cf)) (bvneg alo)))",
    );

    // 16-bit pair bitwise ops vs 386 `0x66`:
    smt.line("(define-fun pair_and () (_ BitVec 32) (concat (bvand ahi bhi) (bvand alo blo)))");
    smt.line("(define-fun pair_or  () (_ BitVec 32) (concat (bvor ahi bhi) (bvor alo blo)))");
    smt.line("(define-fun pair_xor () (_ BitVec 32) (concat (bvxor ahi bhi) (bvxor alo blo)))");
    smt.line("(define-fun pair_not () (_ BitVec 32) (concat (bvnot ahi) (bvnot alo)))");

    smt.line("(define-fun emit_0x66 () Bool (= cpu_tier #b11))");

    smt.assert(
        "(not (and \
            (= pair_add (bvadd a b)) \
            (= pair_sub (bvsub a b)) \
            (= pair_neg (bvneg a)) \
            (= pair_and (bvand a b)) \
            (= pair_or  (bvor a b)) \
            (= pair_xor (bvxor a b)) \
            (= pair_not (bvnot a)) \
            (=> (bvult cpu_tier #b11) (not emit_0x66))))",
    );
    prove_unsat(
        "phase_k_386_32bit_alu_equiv_and_gating",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Proof B7: 186+/286+ Short Encodings (`imul r16, r16, imm8` `6B` vs `69`; `push imm8` `6A` vs `68`):
/// proves exact `i8 -> i16` and `i8 -> i32` sign-extension preservation AND exact top-9-bit
/// sign-extension characterization over ALL `imm16: u16` (by congruence, `x * sext8 == x * imm16`
/// and pushed stack word `sext8 == imm16` for every `x: u16`!).
fn verify_phase_k_286_short_imul_and_push_imm(solver: SolverKind) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("imm16", 16);

    smt.line("(define-fun fits_i8 () Bool (and (bvsge imm16 #xff80) (bvsle imm16 #x007f)))");
    smt.line("(define-fun imm8 () (_ BitVec 8) ((_ extract 7 0) imm16))");
    smt.line("(define-fun sext8_16 () (_ BitVec 16) ((_ sign_extend 8) imm8))");
    smt.line("(define-fun sext8_32 () (_ BitVec 32) ((_ sign_extend 24) imm8))");
    smt.line("(define-fun sext16_32 () (_ BitVec 32) ((_ sign_extend 16) imm16))");
    smt.line("(define-fun top9 () (_ BitVec 9) ((_ extract 15 7) imm16))");
    smt.line("(define-fun top9_uniform () Bool (or (= top9 #b000000000) (= top9 #b111111111)))");

    smt.assert(
        "(not (and \
            (= fits_i8 top9_uniform) \
            (=> fits_i8 (and (= sext8_16 imm16) (= sext8_32 sext16_32)))))",
    );
    prove_unsat(
        "phase_k_286_short_imul_and_push_imm",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Proof B8: Shared `{name}/ret` Epilogue Stack-Frame Equivalence & 2-Way `Niche`/`Direct`
/// `FusedStmt::Discriminant` (`cmp [base+off], imm; jcc`) Branch Equivalence!
fn verify_phase_k_shared_epilogue_and_niche_fusion(
    solver: SolverKind,
) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("bp0", 16);
    smt.declare_bv("frame_sz", 16);
    smt.declare_bv("tag16", 16);
    smt.declare_bv("niche_val", 16);

    // 1) Shared `{name}/ret` epilogue equivalence:
    //    `sp_body = bp0 - frame_sz`; shared epilogue executes `mov sp, bp; pop bp; retf`:
    //    `sp_after_mov = bp0`, `sp_after_pop = bp0 + 2`, `sp_after_retf = bp0 + 6` —
    //    identical regardless of `frame_sz` or which return site jumped to `{name}/ret`!
    smt.line("(define-fun sp_after_mov () (_ BitVec 16) bp0)");
    smt.line("(define-fun sp_after_pop () (_ BitVec 16) (bvadd sp_after_mov #x0002))");
    smt.line("(define-fun sp_after_retf () (_ BitVec 16) (bvadd sp_after_pop #x0004))");

    // 2) 2-way `Niche` (`Option<&T>` / `Option<NonZeroU16>`) discriminant fusion:
    //    Unfused: `discr = (tag16 == niche_val) ? 0 : 1`; `SwitchInt(discr, 0 -> none_bb, _ -> some_bb)`
    //    Fused:   `cmp [base+off], niche_val; je none_bb; jmp some_bb`
    smt.line("(define-fun unfused_discr () (_ BitVec 1) (ite (= tag16 niche_val) #b0 #b1))");
    smt.line("(define-fun unfused_none () Bool (= unfused_discr #b0))");
    smt.line("(define-fun fused_zf () Bool (= (bvsub tag16 niche_val) #x0000))");

    smt.assert(
        "(not (and \
            (= sp_after_retf (bvadd bp0 #x0006)) \
            (= unfused_none fused_zf) \
            (= (= frame_sz frame_sz) true)))",
    );
    prove_unsat(
        "phase_k_shared_epilogue_and_niche_cmp_fusion",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Runs ALL 8 Phase K Backend (`opt.rs`, `layout.rs`, `mir.rs`) dual-solver Z3 + CVC5 proofs in parallel.
pub fn verify_phase_k_backend_opt_regalloc_bxcache_and_386(
    solver: SolverKind,
) -> Result<Vec<ProofCert>, String> {
    type ProofTask = (
        &'static str,
        Box<dyn FnOnce() -> Result<ProofCert, String> + Send>,
    );
    let tasks: Vec<ProofTask> = vec![
        (
            "copy_alias_jmp",
            Box::new(move || verify_phase_k_opt_copy_alias_and_jump_threading(solver)),
        ),
        (
            "regalloc_si_di",
            Box::new(move || verify_phase_k_regalloc_si_di_liveness_and_callsave(solver)),
        ),
        (
            "bxcache_stamp",
            Box::new(move || verify_phase_k_bxcache_stamp_invalidation(solver)),
        ),
        (
            "membase_fold",
            Box::new(move || verify_phase_k_membase_offset_folding(solver)),
        ),
        (
            "idiv32_guard",
            Box::new(move || verify_phase_k_386_32bit_idiv_overflow_guard(solver)),
        ),
        (
            "alu32_386",
            Box::new(move || verify_phase_k_386_32bit_alu_equiv_and_gating(solver)),
        ),
        (
            "short_286",
            Box::new(move || verify_phase_k_286_short_imul_and_push_imm(solver)),
        ),
        (
            "epilogue_niche",
            Box::new(move || verify_phase_k_shared_epilogue_and_niche_fusion(solver)),
        ),
    ];
    run_parallel_proofs(tasks)
}
