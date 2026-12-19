//! End-to-End MIR Semantics & Compiled `.OBJ` Translation-Validation Test Suite (`formal-mir`).
//!
//! Every test runs dual-solver SMT-LIB2 proofs (`SolverKind::Both` = Z3 5.5.0 + CVC5 1.5.0).

use rust16_formal_mir::cast_matrix_verify;
use rust16_formal_mir::e2e_rustc_obj_tv;
use rust16_formal_mir::phase_h_verify;
use rust16_formal_mir::phase_k_opt_verify;
use rust16_formal_mir::phase_l_inductive_verify;
use rust16_formal_mir::root_cause_verify;
use rust16_formal_mir::rvalue_proj_term_verify;
use rust16_formal_mir::smt::{SolverKind, find_cvc5, find_z3, solver_version};

#[test]
fn g2_0_dual_solvers_z3_and_cvc5_available() {
    let z3 = find_z3().expect("Z3 5.5.0 must be installed");
    let cvc5 = find_cvc5().expect("CVC5 1.5.0 must be installed");
    let zv = solver_version(&z3).expect("z3 --version");
    let cv = solver_version(&cvc5).expect("cvc5 --version");
    assert!(zv.contains("Z3"), "unexpected Z3 version: {zv}");
    assert!(cv.contains("cvc5"), "unexpected CVC5 version: {cv}");
}

#[test]
fn g2_1a_cast_matrix_all_50_int_to_int_and_mutation_witness() {
    let (certs, witness) = cast_matrix_verify::verify_all_50_int_to_int_casts(SolverKind::Both)
        .expect("exhaustive 50-pattern IntToInt cast matrix proof failed");
    assert!(!certs.is_empty());
    assert!(witness.z3_model.is_some() && witness.cvc5_model.is_some());
}

#[test]
fn g2_1b_cast_matrix_float_int_and_float_to_float_qf_bvfp() {
    let certs = cast_matrix_verify::verify_float_int_and_float_casts(SolverKind::Both)
        .expect("FloatToInt / IntToFloat / FloatToFloat QF_BVFP proof failed");
    assert_eq!(certs.len(), 5);
}

#[test]
fn g2_1c_cast_matrix_pointer_provenance_unsize_upcast_and_transmute() {
    let certs = cast_matrix_verify::verify_pointer_unsize_and_transmute_casts(SolverKind::Both)
        .expect("Pointer provenance / Unsize / trait-upcast / Transmute proof failed");
    assert_eq!(certs.len(), 3);
}

#[test]
fn g2_2a_rvalue_all_binop_overflow_offset_and_unop_families() {
    let certs = rvalue_proj_term_verify::verify_all_binop_and_unop_families(SolverKind::Both)
        .expect("BinOp / Overflow / Offset / UnOp proof suite failed");
    assert_eq!(certs.len(), 12);
}

#[test]
fn g2_2b_chained_projections_address_and_metadata_calculus() {
    let certs =
        rvalue_proj_term_verify::verify_chained_projections_address_and_metadata(SolverKind::Both)
            .expect("chained ProjectionElem address & metadata calculus proof failed");
    assert_eq!(certs.len(), 1);
}

#[test]
fn g2_2c_discriminant_repeat_switchint_assert_dyndrop_and_sret_call() {
    let (certs, witness) =
        rvalue_proj_term_verify::verify_rvalues_and_terminators(SolverKind::Both)
            .expect("Discriminant / Repeat / SwitchInt / Assert / Drop / Call sret proof failed");
    assert_eq!(certs.len(), 5);
    assert!(witness.z3_model.is_some() && witness.cvc5_model.is_some());
}

#[test]
fn g2_3_live_e2e_rustc_compiled_obj_translation_validation_and_mutation() {
    let report =
        e2e_rustc_obj_tv::verify_live_e2e_rustc_obj_translation_validation(SolverKind::Both)
            .expect(
                "live rustc + rustc_codegen_rust16.dll compiled .OBJ translation validation failed",
            );
    assert_eq!(report.certs.len(), 18);
    assert!(report.obj_byte_len > 0 && report.code_byte_len > 0 && report.audited_8086_insns > 0);
    assert!(
        report.mutation_witness.z3_model.is_some() && report.mutation_witness.cvc5_model.is_some()
    );
}

#[test]
fn g2_4a_phase_f_root_cause_templates_and_bug_witnesses() {
    let (certs, witnesses) =
        root_cause_verify::verify_phase_f_root_cause_templates(SolverKind::Both)
            .expect("Phase F root-cause MIR/helper/peephole/segment template proofs failed");
    assert_eq!(certs.len(), 14);
    assert_eq!(witnesses.len(), 6);
    for w in &witnesses {
        assert!(w.z3_model.is_some() && w.cvc5_model.is_some());
    }
}

#[test]
fn g2_4b_phase_f_live_rustc_obj_root_cause_tv() {
    let certs = root_cause_verify::verify_phase_f_live_rustc_obj_root_causes(SolverKind::Both)
        .expect("Phase F live rustc + rustc_codegen_rust16.dll .OBJ root-cause TV failed");
    assert_eq!(certs.len(), 14);
}

#[test]
fn g2_5a_phase_h_x87_probe_fast_path_and_double_rounding() {
    let (certs, witnesses) =
        phase_h_verify::verify_phase_h_x87_probe_and_fast_path_templates(SolverKind::Both)
            .expect("Phase H x87 non-wait probe, fast-path, and double-rounding proofs failed");
    assert_eq!(certs.len(), 4);
    assert_eq!(witnesses.len(), 5);
    for w in &witnesses {
        assert!(w.z3_model.is_some() && w.cvc5_model.is_some());
    }
}

#[test]
fn g2_5b_phase_h_hybrid_dispatch_and_bounded_mem_invariants() {
    let (certs, witnesses) =
        phase_h_verify::verify_phase_h_hybrid_dispatch_and_bounded_memory_invariants(
            SolverKind::Both,
        )
        .expect("Phase H HybridDispatchInv and BoundedMemSafetyInv 4-pillar proofs failed");
    assert_eq!(certs.len(), 2);
    assert_eq!(witnesses.len(), 3);
    for w in &witnesses {
        assert!(w.z3_model.is_some() && w.cvc5_model.is_some());
    }
}

#[test]
fn g2_5c_phase_h_live_rustc_obj_x87_rt_and_hybrid_tv() {
    let certs = phase_h_verify::verify_phase_h_live_rustc_obj_x87_and_rt_tv(SolverKind::Both)
        .expect("Phase H live RT.OBJ, hybrid.rs, and rustc .OBJ x87 translation validation failed");
    assert_eq!(certs.len(), 10);
}

#[test]
fn g2_6a_phase_k_regalloc_and_regcache_soundness_and_witnesses() {
    let (certs, witnesses) =
        phase_k_opt_verify::verify_phase_k_regalloc_and_regcache(SolverKind::Both)
            .expect("Phase K regalloc & RegCache proofs failed");
    assert_eq!(certs.len(), 14);
    assert_eq!(witnesses.len(), 4);
    for w in &witnesses {
        assert!(w.z3_model.is_some() && w.cvc5_model.is_some());
    }
}

#[test]
fn g2_6b_phase_k_memfold_short286_peephole_and_branch_shortening() {
    let (certs, witnesses) =
        phase_k_opt_verify::verify_phase_k_memfold_short286_and_peephole(SolverKind::Both)
            .expect("Phase K memfold, 286+ short ops, peephole & branch-shortening proofs failed");
    assert_eq!(certs.len(), 38);
    assert_eq!(witnesses.len(), 4);
    for w in &witnesses {
        assert!(w.z3_model.is_some() && w.cvc5_model.is_some());
    }
}

#[test]
fn g2_6c_phase_k_live_rustc_obj_tv_8086_286_386_and_zero_path() {
    let certs =
        phase_k_opt_verify::verify_phase_k_live_rustc_obj_tv_and_zero_path(SolverKind::Both)
            .expect("Phase K live rustc .OBJ translation validation & zero-path audit failed");
    assert_eq!(certs.len(), 12);
}

#[test]
fn g2_6d_phase_k_peephole_p14_p20_bxcache_and_386_o32_tv() {
    let (certs, witnesses) =
        phase_k_opt_verify::verify_phase_k_peephole_p14_p20_bxcache_and_386_o32_tv(
            SolverKind::Both,
        )
        .expect("Phase K P14..P20 peephole, BxCache, FusedStmt, and 386 0x66 o32 TV failed");
    assert_eq!(certs.len(), 17);
    assert_eq!(witnesses.len(), 2);
    for w in &witnesses {
        assert!(w.z3_model.is_some() && w.cvc5_model.is_some());
    }
}

#[test]
fn g2_7a_phase_l_inductive_absstate_and_backward_liveness() {
    let (certs, witnesses) =
        phase_l_inductive_verify::verify_phase_l_inductive_absstate_and_backward_liveness(
            SolverKind::Both,
        )
        .expect("Phase L unbounded inductive AbsState & backward liveness proofs failed");
    assert_eq!(certs.len(), 7);
    assert_eq!(witnesses.len(), 3);
    for w in &witnesses {
        assert!(w.z3_model.is_some() && w.cvc5_model.is_some());
    }
}

#[test]
fn g2_7b_phase_l_decoder_strength_reduction_and_386_edi_esi() {
    let (certs, witnesses) =
        phase_l_inductive_verify::verify_phase_l_decoder_strength_reduction_and_386_edi_esi(
            SolverKind::Both,
        )
        .expect("Phase L 286/386 decoder, strength reduction, & 386 EDI/ESI proofs failed");
    assert_eq!(certs.len(), 16);
    assert_eq!(witnesses.len(), 3);
    for w in &witnesses {
        assert!(w.z3_model.is_some() && w.cvc5_model.is_some());
    }
}

#[test]
fn g2_7c_phase_l_rel8_prefix_sum_remap_and_fixed_point() {
    let (certs, witnesses) =
        phase_l_inductive_verify::verify_phase_l_rel8_prefix_sum_remap_and_fixed_point(
            SolverKind::Both,
        )
        .expect("Phase L O(N) prefix-sum remap & iterative rel8 branch-shortening proofs failed");
    assert_eq!(certs.len(), 3);
    assert_eq!(witnesses.len(), 1);
    for w in &witnesses {
        assert!(w.z3_model.is_some() && w.cvc5_model.is_some());
    }
}

#[test]
fn g2_7d_phase_l_live_rustc_obj_tv_8086_286_386() {
    let certs =
        phase_l_inductive_verify::verify_phase_l_live_rustc_obj_tv_8086_286_386(SolverKind::Both)
            .expect("Phase L live rustc .OBJ translation validation across 8086/286/386 failed");
    assert_eq!(certs.len(), 14);
}

#[test]
fn g2_7e_phase_l_live_peephole_shorten_and_hot_cold_trace_tv() {
    let (certs, witnesses) =
        phase_l_inductive_verify::verify_phase_l_live_peephole_shorten_and_hot_cold_trace_tv(
            SolverKind::Both,
        )
        .expect("Phase L live backend/src/peephole.rs & shorten_branches_and_invert TV failed");
    assert_eq!(certs.len(), 8);
    assert_eq!(witnesses.len(), 2);
    for w in &witnesses {
        assert!(w.z3_model.is_some() && w.cvc5_model.is_some());
    }
}

#[test]
fn g2_7f_live_commutative_edges_and_width_witnesses() {
    let (certs, witnesses) =
        phase_l_inductive_verify::edge::verify_commutative_edges(SolverKind::Both)
            .expect("commutative folding or exit mask failed");
    assert_eq!(certs.len(), 10);
    assert_eq!(witnesses.len(), 4);
    for w in witnesses {
        assert!(w.z3_model.is_some() && w.cvc5_model.is_some());
    }
}

#[test]
fn g2_7g_bounded_variable_digits() {
    let (proofs, mutations) = rust16_formal_mir::narrow_verify::verify_narrow(SolverKind::Both)
        .expect("live variable-digit arithmetic");
    eprintln!("  [CHECKED DIGITS] {proofs} equivalences, {mutations} mutants");
    assert_eq!(proofs, 415);
    assert_eq!(mutations, 6);
}

#[test]
fn g2_7h_frame_transfers() {
    let (proofs, mutations) =
        rust16_formal_mir::transfer_verify::verify_transfers(SolverKind::Both)
            .expect("wide transfers through real x86 instruction streams");
    eprintln!("  [CHECKED TRANSFERS] {proofs} equivalences, {mutations} mutants");
    assert_eq!(proofs, 596);
    assert_eq!(mutations, 66);
}

#[test]
fn g2_7i_direct_returns() {
    let (proofs, mutations) = rust16_formal_mir::result_verify::verify_results(SolverKind::Both)
        .expect("hidden-result templates and caller memory preservation");
    eprintln!("  [CHECKED RETURNS] {proofs} equivalences, {mutations} mutants");
    assert_eq!(proofs, 132);
    assert_eq!(mutations, 48);
}

#[test]
fn g2_7j_direct_wide_comparisons() {
    let (proofs, mutations) =
        rust16_formal_mir::compare_verify::verify_comparisons(SolverKind::Both)
            .expect("live variable and constant wide comparisons");
    eprintln!("  [CHECKED COMPARISONS] {proofs} equivalences, {mutations} mutants");
    assert_eq!(proofs, 1336);
    assert_eq!(mutations, 48);
}

#[test]
fn g2_7k_by_value_arguments() {
    let (proofs, mutations) =
        rust16_formal_mir::argument_verify::verify_arguments(SolverKind::Both)
            .expect("stack values, SP and caller memory preservation");
    eprintln!("  [CHECKED ARGUMENTS] {proofs} equivalences, {mutations} mutants");
    assert_eq!(proofs, 317);
    assert_eq!(mutations, 32);
}

#[test]
fn g2_7l_ieee_float_predicates() {
    let (proofs, mutations) =
        rust16_formal_mir::float_order_verify::verify_float_predicates(SolverKind::Both)
            .expect("IEEE predicate instructions after relaxation");
    eprintln!("  [CHECKED IEEE PREDICATES] {proofs} equivalences, {mutations} mutants");
    assert_eq!(proofs, 744);
    assert_eq!(mutations, 16);
}
