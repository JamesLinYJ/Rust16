//! Comprehensive Formal Verification Test Suite for `rust16`.
//!
//! Every single test executes real SMT-LIB2 proofs (`unsat`) via Z3 5.5.0 and CVC5 1.5.0.
//! Any `sat` (counterexample), `unknown`, timeout, or solver error FAILS the test suite.

use rust16_formal::asm_full_isa_verify;
use rust16_formal::asm_verify;
use rust16_formal::coverage_gate;
use rust16_formal::dos_oracle_verify;
use rust16_formal::driver_verify;
use rust16_formal::extmem_verify;
use rust16_formal::heap_verify;
use rust16_formal::helpers_verify;
use rust16_formal::hybrid_verify;
use rust16_formal::intrinsics_verify;
use rust16_formal::invariants_verify;
use rust16_formal::layout_abi_verify;
use rust16_formal::lean_bridge_verify;
use rust16_formal::linker_verify;
use rust16_formal::live_helpers::Helper;
use rust16_formal::opt_verify;
use rust16_formal::peephole_verify;
use rust16_formal::phase_k_verify;
use rust16_formal::phase_l_verify;
use rust16_formal::repo_wide_verify;
use rust16_formal::runtime_verify;
use rust16_formal::smt::{SolverKind, find_cvc5, find_z3, solver_version};
use rust16_formal::softfloat_verify;
use rust16_formal::stage2_verify;
use rust16_formal::win_exe_verify;

#[test]
fn obligation_0_solvers_available_and_verified() {
    let z3 = find_z3().expect("Z3 must be installed");
    let cvc5 = find_cvc5().expect("CVC5 must be installed");
    let z3_ver = solver_version(&z3).expect("z3 --version");
    let cvc5_ver = solver_version(&cvc5).expect("cvc5 --version");
    assert!(z3_ver.contains("Z3"), "unexpected Z3 version: {z3_ver}");
    assert!(
        cvc5_ver.contains("cvc5"),
        "unexpected CVC5 version: {cvc5_ver}"
    );
}

// ============================================================================
// Obligation 1A: ACTUAL Emitted 8086 Machine Code in `backend/src/helpers.rs`
// ============================================================================

#[test]
fn live_scalar_limits_8086() {
    let proofs = helpers_verify::verify_scalar_limits(SolverKind::Both)
        .expect("saturation and min/max on scalar integers");
    assert_eq!(proofs.len(), 24);
}

#[test]
fn constant_byte_survives_an_unknown_register_half() {
    use rust16_formal::smt::{SmtBuilder, prove_unsat};
    use rust16_formal::x86_sym::{Bv8, bv16_from_bytes, bv16_hi, bv16_lo};
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("x", 8);
    let mut checks = Vec::new();
    for c in u8::MIN..=u8::MAX {
        let symbolic = Bv8::Sym("x".into());
        let fixed = Bv8::Const(c);
        for (lo, hi) in [(fixed.clone(), symbolic.clone()), (symbolic, fixed)] {
            let word = bv16_from_bytes(&mut smt, lo.clone(), hi.clone());
            let a = bv16_lo(&mut smt, &word);
            let b = bv16_hi(&mut smt, &word);
            assert_eq!(matches!(a, Bv8::Const(_)), matches!(lo, Bv8::Const(_)));
            assert_eq!(matches!(b, Bv8::Const(_)), matches!(hi, Bv8::Const(_)));
            checks.push(format!(
                "(and (= {} {}) (= {} {}) (= (concat {} {}) {}))",
                a.smt(),
                lo.smt(),
                b.smt(),
                hi.smt(),
                b.smt(),
                a.smt(),
                word.smt()
            ));
        }
    }
    smt.assert(&format!("(not (and {}))", checks.join(" ")));
    prove_unsat(
        "register_extract_after_concat",
        smt.as_str(),
        SolverKind::Both,
        30_000,
    )
    .expect("register byte propagation agrees with the full bitvector");
}

#[test]
fn live_fixed_shifts_386() {
    use rust16_formal::dword_verify;
    let proofs = dword_verify::verify_fixed_shifts_386(SolverKind::Both)
        .expect("386 native shifts including funnel bits and sign fill");
    assert_eq!(proofs.len(), 2 * 3 * 2);
    dword_verify::verify_shift_mutation_386(SolverKind::Both)
        .expect("mutation must admit a counterexample");
}

#[test]
fn live_fixed_shifts_8086() {
    let proofs = helpers_verify::verify_fixed_shifts(SolverKind::Both)
        .expect("constant shifts with in-place and disjoint outputs");
    assert_eq!(proofs.len(), 2 * 3 * 2);
}

#[test]
fn live_flow_certificates() {
    use rust16_formal::flow_verify;
    assert_eq!(
        flow_verify::verify_forwarders(SolverKind::Both)
            .expect("redirects preserve terminals and cycles")
            .len(),
        2
    );
    assert_eq!(
        flow_verify::verify_sparse_joins(SolverKind::Both)
            .expect("sparse join and stale plan discrimination")
            .len(),
        3
    );
    assert_eq!(
        flow_verify::verify_region_solver(SolverKind::Both)
            .expect("all entry states and a sound discard boundary")
            .len(),
        2
    );
    flow_verify::verify_demand(SolverKind::Both)
        .expect("least live set and exact coalesced use counts");
}

#[test]
fn live_8086_product_plans() {
    use rust16_formal::product_verify;
    let plans = product_verify::verify_product_plans(SolverKind::Both)
        .expect("bounded product chains and their register contracts");
    assert_eq!(plans.len(), 4 * (1 + 3) + 1);
    let selected = product_verify::verify_product_selection(SolverKind::Both)
        .expect("constant product selection and compact fallback alternatives");
    assert_eq!(selected.len(), 4);
    let terms = product_verify::verify_product_cross_terms(SolverKind::Both)
        .expect("high word corrections and lost-borrow counterexample");
    assert_eq!(terms.len(), 4);
}

#[test]
fn constant_wide_386_powers_and_negation() {
    let certs = rust16_formal::dword_verify::verify_scaled_dwords(SolverKind::Both).unwrap();
    assert_eq!(certs.len(), 4);
}

#[test]
fn constant_wide_digits_and_power_masks() {
    let certs = helpers_verify::verify_constant_digits(SolverKind::Both).unwrap();
    assert_eq!(certs.len(), 156 + 6);
}

#[test]
fn live_wide_alu_8086() {
    let proofs = helpers_verify::verify_wide_alu(SolverKind::Both)
        .expect("wide results, flags, alias handling and stack layout");
    assert_eq!(proofs.len(), 102);
}

#[test]
fn live_scalar_8086_bits() {
    let proofs = helpers_verify::verify_scalar_bits(SolverKind::Both)
        .expect("all rotates, population counts, leading/trailing zeros and bit reversals");
    assert_eq!(proofs.len(), 3 * 4 + (8 + 16 + 32) * 2 * 2 * 2);
}

#[test]
fn live_scalar_8086_shifts() {
    let proofs = helpers_verify::verify_scalar_shifts(SolverKind::Both)
        .expect("shift templates for all 32 counts");
    assert!(proofs.len() >= 3 * 32 * 3);
}

#[test]
fn live_word_product_and_dead_extension() {
    let proofs = helpers_verify::verify_word_product(SolverKind::Both)
        .expect("word products and bounds after peephole rewriting");
    assert_eq!(proofs.len(), 6);
}

#[test]
fn live_checked_scalar_value_and_flags() {
    let proofs = helpers_verify::verify_checked_scalar(SolverKind::Both)
        .expect("checked scalar ALU and carry/overflow materialization");
    assert_eq!(proofs.len(), 96);
}

#[test]
fn live_scalar_arithmetic_and_register_preservation() {
    let proofs = helpers_verify::verify_scalar_arithmetic(SolverKind::Both)
        .expect("32-bit arithmetic and signed power-of-two templates");
    assert_eq!(proofs.len(), 50);
}

#[test]
fn obligation_1a_helpers_32bit_divmod_and_mul_ovf() {
    for h in [
        Helper::Udiv32,
        Helper::Urem32,
        Helper::Sdiv32,
        Helper::Srem32,
    ] {
        helpers_verify::verify_divmod32(h, SolverKind::Both)
            .unwrap_or_else(|e| panic!("formal proof failed for {}: {e}", h.symbol()));
    }
    for h in [Helper::UmulOvf32, Helper::SmulOvf32] {
        helpers_verify::verify_mul_ovf32(h, SolverKind::Both)
            .unwrap_or_else(|e| panic!("formal proof failed for {}: {e}", h.symbol()));
    }
    // Non-vacuity check: injected 1-byte bug in Udiv32 MUST yield SAT counterexample!
    helpers_verify::verify_non_vacuity_bug_detection()
        .expect("mutated Udiv32 must produce a SAT counterexample");
}

#[test]
fn obligation_1a_helpers_64bit_and_128bit_shifts() {
    for h in [
        Helper::Shl64,
        Helper::Shr64,
        Helper::Sar64,
        Helper::Shl128,
        Helper::Shr128,
        Helper::Sar128,
    ] {
        let proofs = helpers_verify::verify_shift_wide(h, SolverKind::Both)
            .unwrap_or_else(|e| panic!("formal proof failed for {}: {e}", h.symbol()));
        let words = if matches!(h, Helper::Shl64 | Helper::Shr64 | Helper::Sar64) {
            4
        } else {
            8
        };
        assert_eq!(proofs.len(), words);
    }
}

#[test]
fn obligation_1a_helpers_64bit_and_128bit_divmod_inductive() {
    for h in [
        Helper::Udiv64,
        Helper::Urem64,
        Helper::Sdiv64,
        Helper::Srem64,
        Helper::Udiv128,
        Helper::Urem128,
        Helper::Sdiv128,
        Helper::Srem128,
    ] {
        helpers_verify::verify_divmod_wide_inductive(h, SolverKind::Both)
            .unwrap_or_else(|e| panic!("inductive formal proof failed for {}: {e}", h.symbol()));
    }
}

#[test]
fn wide_division_mutations_have_counterexamples() {
    let certs = helpers_verify::verify_wide_division_mutations(SolverKind::Both).unwrap();
    assert_eq!(certs.len(), 10);
}

#[test]
fn obligation_1a_helpers_64bit_and_128bit_mul_exact() {
    for h in [
        Helper::Mul64,
        Helper::UmulOvf64,
        Helper::SmulOvf64,
        Helper::Mul128,
        Helper::UmulOvf128,
        Helper::SmulOvf128,
    ] {
        helpers_verify::verify_mul_wide_exact(h, SolverKind::Both)
            .unwrap_or_else(|e| panic!("formal proof failed for {}: {e}", h.symbol()));
    }
}

// ============================================================================
// Obligation 1B: ACTUAL Emitted 8086 Machine Code in `src/runtime.rs` (`RT.OBJ`)
// ============================================================================

#[test]
fn obligation_1b_runtime_int_dispatchers_dual_solver() {
    for (sym, vec) in [
        ("rust16_int21", 0x21u8),
        ("rust16_int10", 0x10u8),
        ("rust16_int16", 0x16u8),
        ("rust16_int1a", 0x1Au8),
        ("rust16_int2f", 0x2Fu8),
        ("rust16_int67", 0x67u8),
    ] {
        runtime_verify::verify_rt_int_dispatcher(sym, vec, SolverKind::Both)
            .unwrap_or_else(|e| panic!("formal proof failed for {sym}: {e}"));
    }
    runtime_verify::verify_rt_far_call_regs(SolverKind::Both)
        .expect("formal proof failed for rust16_far_call_regs");
}

#[test]
fn obligation_1b_runtime_far_mem_introspection_and_bss_zeroing() {
    runtime_verify::verify_rt_far_mem_ops(SolverKind::Both)
        .expect("rust16_far_peek/poke formal proof failed");
    runtime_verify::verify_rt_introspection_and_write(SolverKind::Both)
        .expect("rust16_bss_end/stack_top/write_handle formal proof failed");
    runtime_verify::verify_rt_bss_zeroing_and_far_copy(SolverKind::Both)
        .expect("_start BSS zeroing & rust16_far_copy inductive proof failed");
}

#[test]
fn obligation_1c_softfloat_ieee754_f32_all_5_routines_dual_solver() {
    softfloat_verify::verify_ieee754_special_case_bridge(SolverKind::Both)
        .expect("IEEE-754 QF_BVFP special-case bridge failed");
    softfloat_verify::verify_f32_cmp(SolverKind::Both)
        .expect("__r16_f32_cmp IEEE-754 QF_BVFP proof failed");
    softfloat_verify::verify_f32_add_and_sub(SolverKind::Both)
        .expect("__r16_f32_add / __r16_f32_sub compositional IEEE-754 proof failed");
    softfloat_verify::verify_f32_mul_compositional(SolverKind::Both)
        .expect("__r16_f32_mul compositional IEEE-754 proof failed");
    softfloat_verify::verify_f32_div_compositional(SolverKind::Both)
        .expect("__r16_f32_div compositional IEEE-754 proof failed");
    softfloat_verify::verify_x87_fast_path_dispatch_and_double_rounding_safety(SolverKind::Both)
        .expect("x87 runtime dispatch & double-rounding-elimination proof failed");
}

#[test]
fn obligation_1c_softfloat_ieee754_f64_all_5_routines_dual_solver() {
    softfloat_verify::verify_f64_cmp(SolverKind::Both)
        .expect("__r16_f64_cmp IEEE-754 QF_BVFP proof failed");
    softfloat_verify::verify_f64_add_and_sub(SolverKind::Both)
        .expect("__r16_f64_add / __r16_f64_sub compositional IEEE-754 proof failed");
    softfloat_verify::verify_f64_mul_compositional(SolverKind::Both)
        .expect("__r16_f64_mul compositional IEEE-754 proof failed");
    softfloat_verify::verify_f64_div_compositional(SolverKind::Both)
        .expect("__r16_f64_div compositional IEEE-754 proof failed");
}

#[test]
fn obligation_1d_all_intrinsics_and_8_16_32_atomics() {
    intrinsics_verify::verify_bit_manipulation_all_widths(SolverKind::Both)
        .expect("intrinsics.rs bit manipulation (8..128-bit) proof failed");
    intrinsics_verify::verify_saturating_minmax_and_misc_intrinsics(SolverKind::Both)
        .expect("intrinsics.rs saturating/minmax/ptr/mem/cmp proof failed");
    intrinsics_verify::verify_atomics_8_16_32_all_ops(SolverKind::Both)
        .expect("intrinsics.rs 8/16/32-bit PUSHF/CLI/POPF atomics proof failed");
}

// ============================================================================
// Obligation 2: Optimizer (`backend/src/opt.rs`), IEEE-754 Float, & Peephole TV
// ============================================================================

#[test]
fn obligation_2_unsigned_bounds() {
    let checks = opt_verify::verify_unsigned_bounds(SolverKind::Both)
        .expect("unsigned transfer inclusion or negative control failed");
    assert_eq!(checks.len(), 5 * (3 + 2));
}

#[test]
fn obligation_2_optimizer_sccp_ieee754_and_peephole_tv() {
    opt_verify::verify_opt_sign_ext_and_casts(SolverKind::Both)
        .expect("opt.rs sign_ext / Not / IntToInt proof failed");
    opt_verify::verify_opt_binop_folding(SolverKind::Both)
        .expect("opt.rs BinOp folding proof failed");
    opt_verify::verify_ieee754_float_rules(SolverKind::Both)
        .expect("IEEE-754 QF_BVFP float proof failed");
    opt_verify::verify_sccp_lattice_axioms(SolverKind::Both)
        .expect("SCCP lattice axiom proof failed");
    opt_verify::verify_core_peephole_rewrites(SolverKind::Both)
        .expect("8086 peephole & MIR translation validation failed");
}

#[test]
fn obligation_2b_stage1_a10_atomics64_and_stage2_mir_opt() {
    stage2_verify::verify_stage1_a10_atomics64(SolverKind::Both)
        .expect("Stage 1 A10 64-bit atomics proof failed");
    stage2_verify::verify_stage2_mir_fast_shifts_and_strength_reduction(SolverKind::Both)
        .expect("Stage 2 mir.rs fast shifts & strength reduction proof failed");
    stage2_verify::verify_stage2_mir_fused_branches_and_dce(SolverKind::Both)
        .expect("Stage 2 mir.rs fused branches & opt.rs DCE proof failed");
    stage2_verify::verify_stage2_mir_inplace_alu_scale_and_word_ops(SolverKind::Both).expect(
        "Stage 2 mir.rs in-place ALU / scale_index / word-copy / leaf elision proof failed",
    );
}

#[test]
fn live_frame_forwarding_and_dead_stores() {
    let proofs = peephole_verify::verify_frame_forwarding(SolverKind::Both)
        .expect("live frame forwarding or store elimination changed a live value");
    assert_eq!(proofs.len(), 22);
}

#[test]
fn obligation_2c_live_peephole_rules_p1_to_p20_and_decoder_safety() {
    peephole_verify::verify_all_live_peephole_rules(SolverKind::Both)
        .expect("live backend/src/peephole.rs rules P1-P13 proof failed");
    let p14_20 = peephole_verify::verify_phase_k_peephole_p14_to_p20(SolverKind::Both)
        .expect("live backend/src/peephole.rs Phase K rules P14-P20 proof failed");
    assert_eq!(p14_20.len(), 14);
    peephole_verify::verify_peephole_decoder_and_reloc_safety(SolverKind::Both)
        .expect("live peephole.rs decode_insn_len & reloc-shift safety failed");
}

#[test]
fn obligation_2d_layout_abi_consts_a5_and_inline_asm() {
    layout_abi_verify::verify_layout_slots_and_abi(SolverKind::Both)
        .expect("layout.rs slots / over-alignment / ABI stack-balance proof failed");
    layout_abi_verify::verify_shortener_consts_a5_and_inline_asm(SolverKind::Both)
        .expect("lib.rs shortener / consts.rs / Stage 1 A5 / inline_asm proof failed");
}

// ============================================================================
// Obligation 3: `src/machine.rs` & LIVE `backend/src/asm16.rs`
// ============================================================================

#[test]
fn obligation_3_machine_and_asm16_encoder_relaxation_and_cpu_safety() {
    asm_verify::verify_machine_encoders(SolverKind::Both)
        .expect("machine.rs ModRM/arithmetic_word verification failed");
    asm_verify::verify_branch_relaxation(SolverKind::Both)
        .expect("machine.rs branch relaxation proof failed");
    asm_verify::verify_live_asm16(SolverKind::Both)
        .expect("live backend/src/asm16.rs encoder & CPU-tier proof failed");
}

#[test]
fn minimum_local_branch_layout_and_live_inversion() {
    let certs = rust16_formal::branch_verify::verify_minimum_branches(SolverKind::Both)
        .expect("invalid local branch layout");
    assert_eq!(certs.len(), 4);
}

#[test]
fn obligation_3b_asm16_full_244_isa_modrm_and_alu83_smt() {
    let forms = asm_full_isa_verify::verify_all_244_asm16_forms_and_cpu_tiers()
        .expect("asm16 244+ instruction forms / CPU-tier / Intel-AT&T parity failed");
    assert!(forms >= 244, "expected >= 244 verified forms, got {forms}");
    asm_full_isa_verify::verify_asm16_modrm_and_alu83_smt(SolverKind::Both)
        .expect("asm16 ModRM EA & 0x83/0x81 ALU SMT proof failed");
}

// ============================================================================
// Obligation 4: `src/host_omf.rs` & `src/host_link.rs`
// ============================================================================

#[test]
fn obligation_4_linker_layout_thunks_weak_com_mz_and_omf() {
    linker_verify::verify_linker_layout_and_reloc_invariants(SolverKind::Both)
        .expect("host_link / host_omf SMT invariants failed");
    linker_verify::verify_live_com_relocator_and_omf_roundtrip(SolverKind::Both)
        .expect("live .COM self-relocator & OMF round-trip proof failed");
}

// ============================================================================
// Obligation 5: `dos16::heap::FreeListHeap` & `dos16::env::Args`
// ============================================================================

#[test]
fn obligation_5_dos16_heap_inductive_bmc_and_env_args() {
    heap_verify::verify_heap_align_and_init(SolverKind::Both)
        .expect("heap16 align/init proof failed");
    heap_verify::verify_heap_alloc_inductive(SolverKind::Both)
        .expect("heap16 alloc inductive proof failed");
    heap_verify::verify_heap_dealloc_coalesce_inductive(SolverKind::Both)
        .expect("heap16 dealloc coalescing inductive proof failed");
    heap_verify::verify_heap_realloc_inductive(SolverKind::Both)
        .expect("heap16 realloc inductive proof failed");
    heap_verify::verify_heap_symbolic_bmc_sequence(SolverKind::Both)
        .expect("heap16 5-step symbolic BMC proof failed");
    heap_verify::verify_dos16_env_args_safety(SolverKind::Both)
        .expect("dos16::env::Args safety proof failed");
}

// ============================================================================
// Obligation 6: `driver/src/patch.rs` & `driver/src/archive.rs`
// ============================================================================

#[test]
fn obligation_6_driver_patcher_and_archive_invariants() {
    driver_verify::verify_driver_archive_invariants(SolverKind::Both)
        .expect("driver archive framing proof failed");
    driver_verify::verify_driver_patcher_invariants(SolverKind::Both)
        .expect("driver patcher splice/bounds/invertibility proof failed");
    driver_verify::verify_dos83_filename_and_rustlib_sysroot(SolverKind::Both)
        .expect("Phase J DOS 8.3 filename validator & rustlib/targets proof failed");
}

// ============================================================================
// Obligation 7: Repo-Wide Coverage (`dos16`, BIOS/Firmware, Self-Hosted, `arch386`)
// ============================================================================

#[test]
fn obligation_7_repo_wide_dos16_bios_selfhost_and_arch386() {
    repo_wide_verify::verify_dos16_io_fs_mem_task(SolverKind::Both)
        .expect("dos16::{io,fs,mem,task} proof failed");
    repo_wide_verify::verify_bios_boot_and_firmware(SolverKind::Both)
        .expect("boot_record / bios_disk / firmware / real_io proof failed");
    repo_wide_verify::verify_self_hosted_dos_toolchain(SolverKind::Both)
        .expect("dos/{common,link}.rs self-hosted toolchain proof failed");
    repo_wide_verify::verify_arch386_headers_and_adapters(SolverKind::Both)
        .expect("arch386 DOS device headers & adapters proof failed");
}

#[test]
fn obligation_7b_runwrap_oracle_sha256_builder_and_selfhost_compile() {
    dos_oracle_verify::verify_runwrap_com_oracle(SolverKind::Both)
        .expect("RUNWRAP.COM live 8086 symbolic proof failed");
    dos_oracle_verify::verify_sha256_and_driver_builder(SolverKind::Both)
        .expect("live driver/src/sha256.rs & builder invariants failed");
    dos_oracle_verify::verify_self_hosted_compile_and_literals_mux(SolverKind::Both)
        .expect("live dos/compile.rs OMF TV & literals/mux proof failed");
}

// ============================================================================
// Obligation 8: Automated Lean 4 Kernel Build, Zero-Cheat Scan, `#print axioms`
//               Audit (All 346+ Exported Theorems), Live Rust Constant Parity,
//               & 24 live byte streams (GeneratedLiveBytes and X86Decoder)
// ============================================================================

#[test]
fn obligation_8_lean4_mechanized_proofs_axiom_audit_and_parity() {
    let report = lean_bridge_verify::verify_lean4_proofs_axioms_and_parity()
        .expect("Lean 4 mechanized proof bridge / axiom audit / live-bytes lock failed");
    assert!(report.theorems_axiom_audited >= 490);
    assert_eq!(report.constants_parity_checked, 56);
    assert_eq!(report.live_byte_streams_locked, 24);
}

// ============================================================================
// Obligation 9: First-Class Named Invariants (ALL 27 × 4 Pillars: Non-Vacuity,
//               Init, Inductive Preservation, & Safety Consequence)
// ============================================================================

#[test]
fn obligation_9_all_first_class_invariants_4_pillars() {
    let reports = invariants_verify::verify_all_first_class_invariants(SolverKind::Both)
        .expect("first-class 27x4 invariant suite failed");
    assert_eq!(reports.len(), 27);
}

// ============================================================================
// Obligation 10: Programmatic production file coverage gate
// ============================================================================

#[test]
fn obligation_10_repo_100_percent_formal_coverage_gate() {
    let report = coverage_gate::verify_100_percent_repo_formal_coverage()
        .expect("100% repo-file formal coverage gate failed");
    assert_eq!(report.repo_files_covered, report.repo_files_discovered);
    assert!(report.repo_files_covered >= 60);
    assert_eq!(
        report.distinct_invariants_linked,
        invariants_verify::INVARIANT_NAMES.len()
    );
}

// ============================================================================
// Obligation 11 (Phase H): Hybrid PM32/RM16 Fat MZ `.EXE`, `dos16::fpu`, &
//                          Never-Freeze 640 KB Bounded Memory Safety
// ============================================================================

#[test]
fn obligation_11_phase_h_hybrid_pm32_and_640kb_bounded_memory() {
    hybrid_verify::verify_hybrid_overlay_and_bootinfo_layout(SolverKind::Both)
        .expect("Phase H hybrid overlay isolation, pure-8086 prefix, & PM32 layout proof failed");
    hybrid_verify::verify_hybrid_dispatch_and_teardown_sm(SolverKind::Both)
        .expect("Phase H hybrid dispatch/teardown SM & dos16::fpu proof failed");
    hybrid_verify::verify_bounded_640kb_never_freeze_memory_safety(SolverKind::Both).expect(
        "Phase H 640 KB bounded memory safety (watermark/canary/OS-reserve/OOM) proof failed",
    );
}

// ============================================================================
// Obligation 12 (Phase I): Multi-Tier Extended/Expanded Memory (`dos16::extmem`:
//                          LIM EMS 3.2/4.0, 16-bit XMS 2.0/3.0, 4-Tier Cascade,
//                          & Zero-Leak Emergency Handle Registry)
// ============================================================================

#[test]
fn obligation_12_phase_i_extmem_xms_ems_zero_leak() {
    extmem_verify::verify_ems_ivt_guard_and_page_chunking(SolverKind::Both)
        .expect("Phase I EMS IVT guard & 16 KiB page chunking proof failed");
    extmem_verify::verify_xms_odd_staging_and_emb_move(SolverKind::Both)
        .expect("Phase I XMS 3-phase odd staging & multi-seg Conv640K proof failed");
    extmem_verify::verify_extmem_cascade_and_zero_leak_registry(SolverKind::Both)
        .expect("Phase I ExtMem 4-tier cascade & zero-leak registry proof failed");
}

// ============================================================================
// Obligation 13 (Wave 1/2): Win16 `NE` Linker & RC (`src/win16_ne.rs`),
//                           Win386 `LE` VxD Linker (`src/win386_le.rs`), &
//                           Win16 Protected-Mode / 386 `asm16.rs` Extensions
// ============================================================================

#[test]
fn obligation_13_win16_ne_win386_le_and_win16_asm() {
    win_exe_verify::verify_win16_ne_linker_and_rc(SolverKind::Both)
        .expect("Win16 NE linker, .DEF parser, pure-Rust RC & NeFile::parse proof failed");
    win_exe_verify::verify_win386_le_vxd_linker_and_reloc(SolverKind::Both)
        .expect("Win386 LE VxD linker, 4 KiB paging & Ring-0 reloc proof failed");
    win_exe_verify::verify_win16_pm_asm16_wave1_extensions(SolverKind::Both)
        .expect("Win16 PM / 386-in-USE16 / MSR asm16.rs extensions proof failed");
}

// ============================================================================
// Obligation 14 (Phase K): 30 Individual Win16 PM/386/MSR `asm16.rs` Proofs,
//                          Phase K Linker (COMENT 0xA4 Split, GC, Safe/All ICF,
//                          RODATA Dedup, 64 KiB Bin-Pack, NE `9A -> 90 0E E8`),
//                          & Zero-Path-Leakage (`THEADR` + `Location` Redaction)
// ============================================================================

#[test]
fn obligation_14a_all_30_win16_pm_asm16_ops_individually() {
    let certs = phase_k_verify::verify_all_30_win16_pm_asm16_individually(SolverKind::Both)
        .expect("Phase K individual 30 Win16 PM/386/MSR asm16.rs proofs failed");
    assert_eq!(certs.len(), 30);
}

#[test]
fn obligation_14b_phase_k_linker_icf_gc_relax_and_zero_path() {
    let certs = phase_k_verify::verify_phase_k_linker_and_zero_path(SolverKind::Both).expect(
        "Phase K linker (COMENT 0xA4, GC, ICF, bin-pack, NE relax) & zero-path proofs failed",
    );
    assert_eq!(certs.len(), 12);
}

#[test]
fn obligation_14c_phase_k_backend_opt_regalloc_bxcache_and_386() {
    let certs = phase_k_verify::verify_phase_k_backend_opt_regalloc_bxcache_and_386(
        SolverKind::Both,
    )
    .expect(
        "Phase K backend (copy_alias, DI/SI regalloc, BxCache, MemBase, 386 0x66) proofs failed",
    );
    assert_eq!(certs.len(), 8);
}

// ============================================================================
// Obligation 15 (Phase L): Proof-Guided Inductive Compiler Optimizations
//                          (`AbsState` Whole-Block Dataflow, Backward Dead-Write,
//                           Iterative `rel8` Branch Shortening, 386 `EDI`/`ESI`,
//                           Pow2 & `{3,5,6,9,10}` Strength Reduction, Frameless Leaf)
// ============================================================================

#[test]
fn obligation_15_phase_l_inductive_dataflow_rel8_edi_esi_and_strength_reduction() {
    let certs = phase_l_verify::verify_phase_l_inductive_opt_proofs(SolverKind::Both)
        .expect("Phase L inductive dataflow / rel8 / EDI-ESI / strength-reduction proofs failed");
    assert_eq!(certs.len(), 12);
    let live_certs =
        phase_l_verify::verify_phase_l_live_absstate_and_branch_shortening(SolverKind::Both)
            .expect(
                "Phase L live AbsState / backward-liveness / shorten_branches_and_invert failed",
            );
    assert_eq!(live_certs.len(), 6);
}

#[test]
fn within_segment_alignment_and_endpoint_optimality() {
    let certs = rust16_formal::packing_verify::verify_alignment_placement(SolverKind::Both)
        .expect("code segment alignment verification failed");
    assert_eq!(certs.len(), 12);
}

#[test]
fn checked_layout_exchanges_and_capacity() {
    let certs = rust16_formal::packing_verify::verify_layout_exchanges(SolverKind::Both)
        .expect("layout verification failed");
    assert_eq!(certs.len(), 5);
}

#[test]
fn live_width_caller_save_sequences() {
    let certs = rust16_formal::saves_verify::verify_caller_saves(SolverKind::Both)
        .expect("per-call save verification failed");
    assert_eq!(certs.len(), 11);
}

#[test]
fn scaled_index_affine_templates() {
    let certs = rust16_formal::address_verify::verify_scaled_indices(SolverKind::Both)
        .expect("scaled index verification failed");
    assert_eq!(certs.len(), 11);
}

#[test]
fn segmented_effective_address_templates() {
    let certs = rust16_formal::address_verify::verify_addresses(SolverKind::Both)
        .expect("indexed address verification failed");
    assert_eq!(certs.len(), 14);
}

#[test]
fn optimal_register_intervals_and_spill_fallback() {
    let certs = rust16_formal::storage_verify::verify_register_schedules(SolverKind::Both)
        .expect("register schedule verification failed");
    assert_eq!(certs.len(), 2);
}

#[test]
fn compact_bp_window_and_signed_boundary() {
    let certs = rust16_formal::storage_verify::verify_bp_window(SolverKind::Both)
        .expect("BP selection verification failed");
    assert_eq!(certs.len(), 2);
}

#[test]
fn storage_reuse_liveness_and_dead_write_interference() {
    let certs = rust16_formal::storage_verify::verify_storage(SolverKind::Both)
        .expect("storage reuse verification failed");
    assert_eq!(certs.len(), 7);
}
