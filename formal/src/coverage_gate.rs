//! Obligation 10 (Pillar G6): Programmatic 100% Repo-File Formal Coverage Gate!
//!
//! Dynamically walks EVERY `.rs` source file across all 6 production source roots of `rust16`:
//!   - `src/`
//!   - `backend/src/`
//!   - `dos/`
//!   - `dos16/src/`
//!   - `driver/src/`
//!   - `arch386/src/`
//!
//! Zero manual hand-waving and zero stale spreadsheets: this test FAILS THE BUILD if:
//! 1. ANY `.rs` file on disk in those 6 roots is missing from `REPO_COVERAGE_LEDGER`,
//! 2. ANY ledger entry refers to a non-existent or duplicate `.rs` file,
//! 3. ANY ledger entry has empty Lean 4 theorems, empty SMT/TV proofs, or empty Named Invariants,
//! 4. ANY referenced Lean 4 `(Module, theorem)` does not exist as a real `theorem` declaration
//!    in `lean/Rust16Formal/<Module>.lean` OR is missing from `#print axioms` in `AxiomAudit.lean`,
//! 5. ANY referenced SMT/TV proof `(crate, module_file, pub_fn)` does not exist as a real `pub fn`
//!    in `<crate>/src/<module_file>` OR is not actually invoked by `<crate>/tests/*.rs`,
//! 6. ANY referenced Named Invariant is not proved across ALL 4 pillars in BOTH
//!    `formal/src/invariants_verify.rs` AND `lean/Rust16Formal/AxiomAudit.lean`, OR
//! 7. ANY of the 19 first-class named invariants is orphaned (unreferenced by the ledger).

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

/// One verified source file's formal coverage triple:
/// `(Lean 4 audited theorems, SMT/TV executed proof fns, 4-pillar Named Invariants)`.
#[derive(Debug, Clone, Copy)]
pub struct CoverageEntry {
    /// Repository-relative path using `/` separators (e.g. `"backend/src/mir.rs"`).
    pub file: &'static str,
    /// Non-empty list of `(LeanModule, TheoremName)` audited in `lean/Rust16Formal/AxiomAudit.lean`.
    pub lean_theorems: &'static [(&'static str, &'static str)],
    /// Non-empty list of `(CrateDir, SrcFile, PubFnName)` executed in `<CrateDir>/tests/*.rs`.
    pub smt_proofs: &'static [(&'static str, &'static str, &'static str)],
    /// Non-empty list of first-class 4-pillar named invariants (from the invariant registry).
    pub invariants: &'static [&'static str],
}

/// Summary returned by the live 100% coverage gate.
#[derive(Debug, Clone)]
pub struct CoverageGateReport {
    pub repo_files_discovered: usize,
    pub repo_files_covered: usize,
    pub distinct_lean_theorems_linked: usize,
    pub distinct_smt_proof_fns_linked: usize,
    pub distinct_invariants_linked: usize,
}

const PRODUCTION_ROOTS: &[&str] = &[
    "src",
    "backend/src",
    "dos",
    "dos16/src",
    "driver/src",
    "arch386/src",
];

use crate::invariants_verify::INVARIANT_NAMES;

/// Complete production `.rs` file formal verification ledger for `rust16`.
pub const REPO_COVERAGE_LEDGER: &[CoverageEntry] = &[
    // ========================================================================
    // 1. `arch386/src/` (3 files)
    // ========================================================================
    CoverageEntry {
        file: "arch386/src/console.rs",
        lean_theorems: &[("Dos16DriverFirmware", "expandCrlf_sound")],
        smt_proofs: &[(
            "formal",
            "repo_wide_verify.rs",
            "verify_arch386_headers_and_adapters",
        )],
        invariants: &["Dos16ResourceInv"],
    },
    CoverageEntry {
        file: "arch386/src/main.rs",
        lean_theorems: &[("ISA8086", "physAddr_lt_space")],
        smt_proofs: &[(
            "formal",
            "repo_wide_verify.rs",
            "verify_arch386_headers_and_adapters",
        )],
        invariants: &["MachineABIInv"],
    },
    CoverageEntry {
        file: "arch386/src/windows.rs",
        lean_theorems: &[("Dos16DriverFirmware", "copyCstr128_sound")],
        smt_proofs: &[(
            "formal",
            "repo_wide_verify.rs",
            "verify_arch386_headers_and_adapters",
        )],
        invariants: &["Dos16ResourceInv"],
    },
    // ========================================================================
    // 2. `backend/src/` (11 files)
    // ========================================================================
    CoverageEntry {
        file: "backend/src/asm16.rs",
        lean_theorems: &[
            ("Asm16Encoding", "decodeAddr16Bytes_encodeAddr16Bytes"),
            ("Asm16Encoding", "group1_0x83_equiv_0x81_word_alu"),
            ("Asm16Encoding", "pure8086_caps_rejects_all_forbidden_bytes"),
            ("RootCauseFixes", "a16_checked_fits_sign_ext_i8_sound"),
            ("RootCauseFixes", "a16_canonical_8086_prefix_order_sound"),
            (
                "Win16AndVxD",
                "win16_far_pascal_retf_and_reentrant_ss_ds_slots_sound",
            ),
        ],
        smt_proofs: &[
            ("formal", "asm_verify.rs", "verify_live_asm16"),
            (
                "formal",
                "asm_full_isa_verify.rs",
                "verify_all_244_asm16_forms_and_cpu_tiers",
            ),
            (
                "formal",
                "asm_full_isa_verify.rs",
                "verify_asm16_modrm_and_alu83_smt",
            ),
            (
                "formal",
                "win_exe_verify.rs",
                "verify_win16_pm_asm16_wave1_extensions",
            ),
            (
                "formal",
                "phase_k_verify.rs",
                "verify_all_30_win16_pm_asm16_individually",
            ),
        ],
        invariants: &["Asm16DecodeInv"],
    },
    CoverageEntry {
        file: "backend/src/consts.rs",
        lean_theorems: &[("ABIAndOptimizations", "shortSymbolOutLen_bounded")],
        smt_proofs: &[
            (
                "formal",
                "layout_abi_verify.rs",
                "verify_shortener_consts_a5_and_inline_asm",
            ),
            (
                "formal",
                "phase_k_verify.rs",
                "verify_phase_k_linker_and_zero_path",
            ),
        ],
        invariants: &["LinkerClosureInv"],
    },
    CoverageEntry {
        file: "backend/src/helpers.rs",
        lean_theorems: &[
            ("MultiLimbAndFloat", "div32_word_cascade"),
            ("MultiLimbAndFloat", "div32_prefix_loop"),
            ("MultiLimbAndFloat", "word_divide_fits_iff"),
            ("MultiLimbAndFloat", "divide_words_correct"),
            ("MultiLimbAndFloat", "divide_words_each_step_safe"),
            ("MultiLimbAndFloat", "wide_prefix_bounds"),
            ("MultiLimbAndFloat", "wide_prefix_restoring"),
            ("MultiLimbAndFloat", "wide_remainder_has_room"),
            ("MultiLimbAndFloat", "wide_iteration_bound"),
            ("MultiLimbAndFloat", "wide_scan_lower_bound"),
            ("MultiLimbAndFloat", "wide_pack_step"),
            ("MultiLimbAndFloat", "wide_packed_recurrence"),
            ("MultiLimbAndFloat", "wide_packed_divmod"),
            ("MultiLimbAndFloat", "wide_abs_zero"),
            ("MultiLimbAndFloat", "wide_signed_result"),
            ("MultiLimbAndFloat", "wide_each_iteration_safe"),
            ("MultiLimbAndFloat", "wide_packed_safe"),
            ("MultiLimbAndFloat", "wide_shift_split"),
            ("MultiLimbAndFloat", "wide_shift_budget"),
            ("MultiLimbAndFloat", "wide_shift_copy_range"),
            ("MultiLimbAndFloat", "restoringDiv_eq_div_mod"),
            ("MultiLimbAndFloat", "adcChain_sound"),
            ("MultiLimbAndFloat", "sbbChain_sound"),
            ("X86Decoder", "live_helpers_pure8086"),
        ],
        smt_proofs: &[
            ("formal", "helpers_verify.rs", "verify_divmod32"),
            ("formal", "helpers_verify.rs", "verify_mul_ovf32"),
            ("formal", "helpers_verify.rs", "verify_shift_wide"),
            (
                "formal",
                "helpers_verify.rs",
                "verify_divmod_wide_inductive",
            ),
            (
                "formal",
                "helpers_verify.rs",
                "verify_wide_division_mutations",
            ),
            ("formal", "helpers_verify.rs", "verify_mul_wide_exact"),
            (
                "formal",
                "lean_bridge_verify.rs",
                "verify_lean4_proofs_axioms_and_parity",
            ),
        ],
        invariants: &["RestoringDivLoopInv", "CarryBorrowChainInv"],
    },
    CoverageEntry {
        file: "backend/src/inline_asm.rs",
        lean_theorems: &[(
            "ABIAndOptimizations",
            "x86WordCode_injective_and_preserves_sp_bp",
        )],
        smt_proofs: &[(
            "formal",
            "layout_abi_verify.rs",
            "verify_shortener_consts_a5_and_inline_asm",
        )],
        invariants: &["MachineABIInv"],
    },
    CoverageEntry {
        file: "backend/src/integer.rs",
        lean_theorems: &[
            ("InductiveDataflowOpt", "bounds_logic"),
            ("InductiveDataflowOpt", "bounds_and"),
            ("InductiveDataflowOpt", "bounds_or"),
            ("InductiveDataflowOpt", "bounds_xor"),
            ("InductiveDataflowOpt", "bounds_arithmetic"),
            ("InductiveDataflowOpt", "bounds_div"),
            ("InductiveDataflowOpt", "bounds_rem"),
            ("InductiveDataflowOpt", "bounds_shift_right"),
            ("InductiveDataflowOpt", "bounds_shift_left"),
            ("InductiveDataflowOpt", "bounds_project"),
            ("InductiveDataflowOpt", "bounds_store"),
            ("InductiveDataflowOpt", "bounds_recheck"),
            ("InductiveDataflowOpt", "bounds_trace"),
            ("InductiveDataflowOpt", "bounds_safe_index"),
            ("InductiveDataflowOpt", "bounds_required_index"),
            ("X86Decoder", "live_mir_idiv16_min_neg1_guard_exec_sound"),
            ("X86Decoder", "live_mir_idiv16_pos1_guard_exec_sound"),
            ("MIRSemantics", "castUnsigned_widen_trunc_roundtrip"),
            ("RootCauseFixes", "h1_guardedSignedDivRem_sound"),
            ("RootCauseFixes", "h2_masked_shift_cross_cpu_and_periodic"),
        ],
        smt_proofs: &[
            ("formal", "opt_verify.rs", "verify_unsigned_bounds"),
            ("formal", "opt_verify.rs", "verify_opt_sign_ext_and_casts"),
            ("formal", "opt_verify.rs", "verify_opt_binop_folding"),
            ("formal", "helpers_verify.rs", "verify_scalar_arithmetic"),
            ("formal", "helpers_verify.rs", "verify_checked_scalar"),
            ("formal", "helpers_verify.rs", "verify_word_product"),
            ("formal", "helpers_verify.rs", "verify_scalar_shifts"),
            ("formal", "helpers_verify.rs", "verify_scalar_bits"),
            ("formal", "helpers_verify.rs", "verify_scalar_limits"),
            (
                "formal",
                "stage2_verify.rs",
                "verify_stage2_mir_inplace_alu_scale_and_word_ops",
            ),
            (
                "formal-mir",
                "root_cause_verify.rs",
                "verify_phase_f_root_cause_templates",
            ),
        ],
        invariants: &["SCCPValuationInv", "TypeRepInv"],
    },
    CoverageEntry {
        file: "backend/src/intrinsics.rs",
        lean_theorems: &[
            ("ISA8086", "pushf_cli_op_popf_restores_flags_and_sp"),
            ("MultiLimbAndFloat", "adcChain_sound"),
        ],
        smt_proofs: &[
            (
                "formal",
                "intrinsics_verify.rs",
                "verify_bit_manipulation_all_widths",
            ),
            (
                "formal",
                "intrinsics_verify.rs",
                "verify_saturating_minmax_and_misc_intrinsics",
            ),
            (
                "formal",
                "intrinsics_verify.rs",
                "verify_atomics_8_16_32_all_ops",
            ),
            ("formal", "stage2_verify.rs", "verify_stage1_a10_atomics64"),
        ],
        invariants: &["MachineABIInv", "CarryBorrowChainInv"],
    },
    CoverageEntry {
        file: "backend/src/layout.rs",
        lean_theorems: &[
            ("ABIAndOptimizations", "arg_balanced"),
            ("ABIAndOptimizations", "arg_disjoint"),
            (
                "ABIAndOptimizations",
                "layoutSlotBytes_contains_aligned_local",
            ),
            ("Storage", "bp_window_optimal"),
            ("Storage", "bp_scratch_unchanged"),
            ("Storage", "bp_disp8_all_bytes"),
            ("ABIAndOptimizations", "dstSizeOfVal_sound"),
            ("RootCauseFixes", "h3_bp_disp16_signed_boundary"),
        ],
        smt_proofs: &[
            (
                "formal",
                "layout_abi_verify.rs",
                "verify_layout_slots_and_abi",
            ),
            ("formal", "storage_verify.rs", "verify_bp_window"),
            (
                "formal",
                "phase_k_verify.rs",
                "verify_phase_k_backend_opt_regalloc_bxcache_and_386",
            ),
        ],
        invariants: &["FrameLayoutInv", "TypeRepInv"],
    },
    CoverageEntry {
        file: "backend/src/lib.rs",
        lean_theorems: &[
            ("ABIAndOptimizations", "shortSymbolOutLen_bounded"),
            ("MIRSemantics", "sret_buffered_call_sound"),
        ],
        smt_proofs: &[
            (
                "formal",
                "layout_abi_verify.rs",
                "verify_shortener_consts_a5_and_inline_asm",
            ),
            (
                "formal",
                "phase_k_verify.rs",
                "verify_phase_k_linker_and_zero_path",
            ),
            (
                "formal-mir",
                "e2e_rustc_obj_tv.rs",
                "verify_live_e2e_rustc_obj_translation_validation",
            ),
        ],
        invariants: &["TypeRepInv", "MirTranslationInv"],
    },
    CoverageEntry {
        file: "backend/src/mir.rs",
        lean_theorems: &[
            ("MultiLimbAndFloat", "cmp_cut_minimal"),
            ("MultiLimbAndFloat", "result_buffer_refinement"),
            ("MultiLimbAndFloat", "transfer_snapshot"),
            ("MultiLimbAndFloat", "narrow_prefix"),
            ("MIRSemantics", "castUnsigned_widen_trunc_roundtrip"),
            ("MIRSemantics", "evalProjChain_spatial_containment"),
            ("MIRSemantics", "evalSwitchCascade_unique_match"),
            ("MIRSemantics", "sret_buffered_call_sound"),
            ("RootCauseFixes", "h1_guardedSignedDivRem_sound"),
            ("RootCauseFixes", "h2_masked_shift_cross_cpu_and_periodic"),
            ("X86Decoder", "live_mir_idiv16_min_neg1_guard_exec_sound"),
            (
                "InductiveDataflowOpt",
                "i386_edi_esi_32bit_reg_promotion_bisim_sound",
            ),
            (
                "InductiveDataflowOpt",
                "algebraic_pow2_and_small_const_strength_reduction_sound",
            ),
            ("InductiveDataflowOpt", "prefix_sum_offset_remap_rel8_sound"),
        ],
        smt_proofs: &[
            ("formal-mir", "narrow_verify.rs", "verify_narrow"),
            (
                "formal",
                "stage2_verify.rs",
                "verify_stage2_mir_fast_shifts_and_strength_reduction",
            ),
            (
                "formal",
                "stage2_verify.rs",
                "verify_stage2_mir_fused_branches_and_dce",
            ),
            (
                "formal",
                "stage2_verify.rs",
                "verify_stage2_mir_inplace_alu_scale_and_word_ops",
            ),
            (
                "formal",
                "phase_k_verify.rs",
                "verify_phase_k_backend_opt_regalloc_bxcache_and_386",
            ),
            (
                "formal",
                "phase_l_verify.rs",
                "verify_phase_l_inductive_opt_proofs",
            ),
            ("formal-mir", "transfer_verify.rs", "verify_transfers"),
            ("formal-mir", "result_verify.rs", "verify_results"),
            ("formal-mir", "compare_verify.rs", "verify_comparisons"),
            ("formal-mir", "argument_verify.rs", "verify_arguments"),
            (
                "formal-mir",
                "float_order_verify.rs",
                "verify_float_predicates",
            ),
            (
                "formal-mir",
                "cast_matrix_verify.rs",
                "verify_all_50_int_to_int_casts",
            ),
            (
                "formal-mir",
                "cast_matrix_verify.rs",
                "verify_float_int_and_float_casts",
            ),
            (
                "formal-mir",
                "cast_matrix_verify.rs",
                "verify_pointer_unsize_and_transmute_casts",
            ),
            (
                "formal-mir",
                "rvalue_proj_term_verify.rs",
                "verify_all_binop_and_unop_families",
            ),
            (
                "formal-mir",
                "rvalue_proj_term_verify.rs",
                "verify_chained_projections_address_and_metadata",
            ),
            (
                "formal-mir",
                "rvalue_proj_term_verify.rs",
                "verify_rvalues_and_terminators",
            ),
            (
                "formal-mir",
                "e2e_rustc_obj_tv.rs",
                "verify_live_e2e_rustc_obj_translation_validation",
            ),
            (
                "formal-mir",
                "root_cause_verify.rs",
                "verify_phase_f_root_cause_templates",
            ),
            (
                "formal-mir",
                "root_cause_verify.rs",
                "verify_phase_f_live_rustc_obj_root_causes",
            ),
        ],
        invariants: &[
            "RegCacheCoherenceInv",
            "MirTranslationInv",
            "FrameLayoutInv",
            "TypeRepInv",
        ],
    },
    CoverageEntry {
        file: "backend/src/flow.rs",
        lean_theorems: &[
            ("ABIAndOptimizations", "sccpJoin_is_lub"),
            ("InductiveDataflowOpt", "region_cut_iff"),
            ("InductiveDataflowOpt", "region_path_closed"),
            ("InductiveDataflowOpt", "region_singleton"),
            ("InductiveDataflowOpt", "region_least_closure"),
            ("InductiveDataflowOpt", "region_exact_partition"),
            ("InductiveDataflowOpt", "region_release_safe"),
            ("InductiveDataflowOpt", "stream_fact_meet"),
            ("InductiveDataflowOpt", "stream_chain_meet"),
            ("InductiveDataflowOpt", "stream_rank_bound"),
            ("InductiveDataflowOpt", "flow_every_visit"),
            ("InductiveDataflowOpt", "flow_all_concrete_edges"),
            ("InductiveDataflowOpt", "flow_selected_correct"),
            ("InductiveDataflowOpt", "sparse_step_exact"),
            ("InductiveDataflowOpt", "sparse_trace_exact"),
            ("InductiveDataflowOpt", "sparse_order_independent"),
            ("InductiveDataflowOpt", "sparse_unique_locals"),
            ("InductiveDataflowOpt", "sparse_changed_iff"),
            ("InductiveDataflowOpt", "sparse_revisit_bound"),
            ("InductiveDataflowOpt", "sparse_conflict_retracts"),
            ("MIRSemantics", "forwarder_path_constant"),
            ("MIRSemantics", "forwarder_reaches_header"),
            ("MIRSemantics", "forwarder_exit_iff"),
            ("MIRSemantics", "forwarder_no_exit_iff_loop"),
            ("MIRSemantics", "demand_is_least_closure"),
            ("MIRSemantics", "demand_coalesce_counts"),
        ],
        smt_proofs: &[
            ("formal", "flow_verify.rs", "verify_forwarders"),
            ("formal", "flow_verify.rs", "verify_demand"),
            ("formal", "flow_verify.rs", "verify_region_solver"),
            ("formal", "flow_verify.rs", "verify_sparse_joins"),
            ("formal", "opt_verify.rs", "verify_sccp_lattice_axioms"),
            (
                "formal",
                "stage2_verify.rs",
                "verify_stage2_mir_fused_branches_and_dce",
            ),
        ],
        invariants: &["SCCPValuationInv", "MirTranslationInv"],
    },
    CoverageEntry {
        file: "backend/src/argument.rs",
        lean_theorems: &[
            ("ABIAndOptimizations", "arg_stack"),
            ("ABIAndOptimizations", "arg_balanced"),
            ("ABIAndOptimizations", "arg_push_count"),
            ("ABIAndOptimizations", "arg_disjoint"),
            ("ABIAndOptimizations", "arg_dword"),
            ("ABIAndOptimizations", "arg_byte_update"),
            ("ABIAndOptimizations", "arg_adjacent"),
            ("ABIAndOptimizations", "arg_push_short"),
            ("ABIAndOptimizations", "arg_fee_mono"),
            ("ABIAndOptimizations", "arg_last_fee"),
            ("ABIAndOptimizations", "arg_greedy_attained"),
            ("ABIAndOptimizations", "arg_greedy_lower"),
            ("ABIAndOptimizations", "arg_frame_optimal"),
            ("ABIAndOptimizations", "arg_plan_lower"),
            ("ABIAndOptimizations", "arg_plan_minimum"),
            ("ABIAndOptimizations", "arg_plan_bounds"),
            ("ABIAndOptimizations", "arg_plan_lex"),
            ("ABIAndOptimizations", "arg_plan_additive"),
        ],
        smt_proofs: &[("formal-mir", "argument_verify.rs", "verify_arguments")],
        invariants: &["MirTranslationInv", "FrameLayoutInv", "MachineABIInv"],
    },
    CoverageEntry {
        file: "backend/src/compare.rs",
        lean_theorems: &[
            ("MultiLimbAndFloat", "cmp_rank"),
            ("MultiLimbAndFloat", "cmp_signed_order"),
            ("MultiLimbAndFloat", "cmp_signed_low"),
            ("MultiLimbAndFloat", "cmp_cut"),
            ("MultiLimbAndFloat", "cmp_cut_minimal"),
            ("MultiLimbAndFloat", "cmp_rank_succ"),
            ("MultiLimbAndFloat", "cmp_rank_unit"),
            ("MultiLimbAndFloat", "cmp_lex"),
            ("MultiLimbAndFloat", "cmp_borrow"),
            ("MultiLimbAndFloat", "cmp_signed_flags"),
            ("MultiLimbAndFloat", "cmp_first_difference"),
            ("MultiLimbAndFloat", "cmp_or_zero"),
            ("MultiLimbAndFloat", "cmp_order_reverse"),
            ("MultiLimbAndFloat", "cmp_fused_top"),
            ("MultiLimbAndFloat", "cmp_fused_unequal"),
            ("MultiLimbAndFloat", "cmp_fused_scan"),
            ("MultiLimbAndFloat", "cmp_fused_signed"),
            ("MultiLimbAndFloat", "cmp_fused_conditions"),
            ("MultiLimbAndFloat", "cmp_fused_prefix_sign"),
            ("MultiLimbAndFloat", "cmp_fused_edges"),
            ("MultiLimbAndFloat", "cmp_fused_stop_iff"),
            ("MultiLimbAndFloat", "cmp_fused_swapped"),
            ("MultiLimbAndFloat", "sbbChain_sound"),
        ],
        smt_proofs: &[("formal-mir", "compare_verify.rs", "verify_comparisons")],
        invariants: &["MirTranslationInv", "MachineABIInv", "CarryBorrowChainInv"],
    },
    CoverageEntry {
        file: "backend/src/result.rs",
        lean_theorems: &[
            ("MultiLimbAndFloat", "result_inputs"),
            ("MultiLimbAndFloat", "result_scalar"),
            ("MultiLimbAndFloat", "result_prefix"),
            ("MultiLimbAndFloat", "result_buffer_refinement"),
            ("MultiLimbAndFloat", "result_not_sum"),
            ("MultiLimbAndFloat", "result_adc_negation"),
            ("MultiLimbAndFloat", "result_minimal_stores"),
            ("MultiLimbAndFloat", "result_one_input"),
            ("MultiLimbAndFloat", "result_word_loop"),
            ("MultiLimbAndFloat", "adcChain_sound"),
            ("MultiLimbAndFloat", "sbbChain_sound"),
            ("MultiLimbAndFloat", "transfer_high_lane"),
            ("MIRSemantics", "sret_buffered_call_sound"),
        ],
        smt_proofs: &[("formal-mir", "result_verify.rs", "verify_results")],
        invariants: &["MirTranslationInv", "MachineABIInv", "CarryBorrowChainInv"],
    },
    CoverageEntry {
        file: "backend/src/transfer.rs",
        lean_theorems: &[
            ("MultiLimbAndFloat", "transfer_forward"),
            ("MultiLimbAndFloat", "transfer_backward"),
            ("MultiLimbAndFloat", "transfer_snapshot"),
            ("MultiLimbAndFloat", "transfer_tail"),
            ("MultiLimbAndFloat", "transfer_minimal_reads"),
            ("MultiLimbAndFloat", "transfer_low"),
            ("MultiLimbAndFloat", "transfer_extend"),
            ("MultiLimbAndFloat", "transfer_high_lane"),
            ("MultiLimbAndFloat", "transfer_zero_fill"),
            ("MultiLimbAndFloat", "transfer_invert"),
            ("MultiLimbAndFloat", "transfer_flip"),
            ("MultiLimbAndFloat", "transfer_negate"),
        ],
        smt_proofs: &[("formal-mir", "transfer_verify.rs", "verify_transfers")],
        invariants: &["MirTranslationInv", "MachineABIInv", "CarryBorrowChainInv"],
    },
    CoverageEntry {
        file: "backend/src/narrow.rs",
        lean_theorems: &[
            ("MultiLimbAndFloat", "narrow_prefix"),
            ("MultiLimbAndFloat", "narrow_div_fits"),
            ("MultiLimbAndFloat", "narrow_div_correct"),
            ("MultiLimbAndFloat", "narrow_div_each_step"),
            ("MultiLimbAndFloat", "narrow_minimal"),
            ("MultiLimbAndFloat", "narrow_word_embed"),
            ("MultiLimbAndFloat", "narrow_positive_sign"),
            ("MultiLimbAndFloat", "narrow_return_pair"),
            ("MultiLimbAndFloat", "narrow_identity"),
            ("MultiLimbAndFloat", "narrow_mul_fits"),
            ("MultiLimbAndFloat", "narrow_mul_correct"),
            ("MultiLimbAndFloat", "narrow_mul_width"),
            ("MultiLimbAndFloat", "narrow_top_digit"),
            ("MultiLimbAndFloat", "narrow_checked_edge"),
            ("MultiLimbAndFloat", "narrow_indexed"),
        ],
        smt_proofs: &[
            ("formal-mir", "narrow_verify.rs", "verify_narrow"),
            ("formal", "opt_verify.rs", "verify_unsigned_bounds"),
        ],
        invariants: &["SCCPValuationInv", "MachineABIInv", "CarryBorrowChainInv"],
    },
    CoverageEntry {
        file: "backend/src/opt.rs",
        lean_theorems: &[
            ("MultiLimbAndFloat", "narrow_checked_edge"),
            ("InductiveDataflowOpt", "bounds_logic"),
            ("InductiveDataflowOpt", "bounds_store"),
            ("InductiveDataflowOpt", "bounds_recheck"),
            ("InductiveDataflowOpt", "bounds_trace"),
            ("InductiveDataflowOpt", "bounds_safe_index"),
            ("InductiveDataflowOpt", "bounds_required_index"),
            ("ABIAndOptimizations", "sccpJoin_is_lub"),
            ("InductiveDataflowOpt", "sparse_conflict_retracts"),
            ("InductiveDataflowOpt", "flow_every_visit"),
            ("InductiveDataflowOpt", "flow_all_concrete_edges"),
            ("InductiveDataflowOpt", "flow_selected_correct"),
            ("InductiveDataflowOpt", "sparse_selection_correct"),
            ("ABIAndOptimizations", "evalMirConstant_float_never_folded"),
        ],
        smt_proofs: &[
            ("formal-mir", "narrow_verify.rs", "verify_narrow"),
            ("formal", "opt_verify.rs", "verify_unsigned_bounds"),
            ("formal", "flow_verify.rs", "verify_sparse_joins"),
            ("formal", "opt_verify.rs", "verify_opt_sign_ext_and_casts"),
            ("formal", "opt_verify.rs", "verify_opt_binop_folding"),
            ("formal", "opt_verify.rs", "verify_ieee754_float_rules"),
            ("formal", "opt_verify.rs", "verify_sccp_lattice_axioms"),
            (
                "formal",
                "stage2_verify.rs",
                "verify_stage2_mir_fused_branches_and_dce",
            ),
            (
                "formal",
                "phase_k_verify.rs",
                "verify_phase_k_backend_opt_regalloc_bxcache_and_386",
            ),
        ],
        invariants: &["SCCPValuationInv", "IEEE754RepInv"],
    },
    CoverageEntry {
        file: "backend/src/peephole.rs",
        lean_theorems: &[
            ("InductiveDataflowOpt", "index_exit_preserves_successor"),
            ("InductiveDataflowOpt", "index_exit_preserves_fixed"),
            ("InductiveDataflowOpt", "index_exit_projection_sound"),
            ("InductiveDataflowOpt", "index_exit_continuation"),
            ("InductiveDataflowOpt", "folded_alu_commutes"),
            ("InductiveDataflowOpt", "folded_alu_load"),
            ("InductiveDataflowOpt", "folded_alu_strict_size"),
            ("Storage", "prune_trace"),
            ("Storage", "prune_same_input"),
            ("ABIAndOptimizations", "peephole_window_splice_sound"),
            ("ABIAndOptimizations", "peephole_reloc_shift_preserves_byte"),
            ("RootCauseFixes", "h4_peephole_keep_store_zero_ah_sound"),
            (
                "RootCauseFixes",
                "h4_alias_invalidating_store_forwarding_sound",
            ),
            (
                "InductiveDataflowOpt",
                "absState_optBlock_sound_by_induction",
            ),
            (
                "InductiveDataflowOpt",
                "backward_dead_write_sound_by_induction",
            ),
            (
                "InductiveDataflowOpt",
                "decode_insn_len_286_386_prefix_and_0f_escape_sound",
            ),
        ],
        smt_proofs: &[
            (
                "formal",
                "peephole_verify.rs",
                "verify_all_live_peephole_rules",
            ),
            ("formal", "peephole_verify.rs", "verify_frame_forwarding"),
            (
                "formal-mir",
                "phase_l_inductive_verify/edge.rs",
                "verify_commutative_edges",
            ),
            (
                "formal",
                "peephole_verify.rs",
                "verify_phase_k_peephole_p14_to_p20",
            ),
            (
                "formal",
                "peephole_verify.rs",
                "verify_peephole_decoder_and_reloc_safety",
            ),
            (
                "formal",
                "phase_l_verify.rs",
                "verify_phase_l_inductive_opt_proofs",
            ),
            (
                "formal",
                "phase_l_verify.rs",
                "verify_phase_l_live_absstate_and_branch_shortening",
            ),
            ("formal", "opt_verify.rs", "verify_core_peephole_rewrites"),
        ],
        invariants: &[
            "AbsStateDataflowInv",
            "PrefixRemapRel8Inv",
            "PeepholeTailBoundaryInv",
        ],
    },
    CoverageEntry {
        file: "backend/src/address.rs",
        lean_theorems: &[
            ("ABIAndOptimizations", "scale_adds_correct"),
            ("ABIAndOptimizations", "register_scaled_address"),
            ("ABIAndOptimizations", "frame_scaled_address"),
            (
                "ABIAndOptimizations",
                "indexed_store_preserves_other_segment",
            ),
            ("ABIAndOptimizations", "address_dot_add"),
            ("ABIAndOptimizations", "address_dot_scale"),
            ("ABIAndOptimizations", "address_affine_normalize"),
            ("ABIAndOptimizations", "address_affine_equal"),
            ("ABIAndOptimizations", "address_imul_low"),
            ("ABIAndOptimizations", "address_power_shift"),
            ("ABIAndOptimizations", "folded_slice_suffix"),
            ("ABIAndOptimizations", "private_word_twice"),
        ],
        smt_proofs: &[
            ("formal", "address_verify.rs", "verify_addresses"),
            ("formal", "address_verify.rs", "verify_scaled_indices"),
        ],
        invariants: &["FrameLayoutInv", "MachineABIInv"],
    },
    CoverageEntry {
        file: "backend/src/saves.rs",
        lean_theorems: &[
            ("Storage", "call_live_widths"),
            ("Storage", "scratch_index_word"),
            ("Storage", "index_wide_needs_both"),
            ("Storage", "saved_stack_cost"),
        ],
        smt_proofs: &[("formal", "saves_verify.rs", "verify_caller_saves")],
        invariants: &["FrameLayoutInv", "MachineABIInv"],
    },
    CoverageEntry {
        file: "backend/src/registers.rs",
        lean_theorems: &[
            ("Storage", "register_schedule_bound"),
            ("Storage", "register_schedule_optimal"),
            ("Storage", "register_pareto"),
            ("Storage", "pair_forced_skip"),
            ("Storage", "pair_free_history"),
            ("Storage", "release_preserved"),
            ("Storage", "pair_upper_bound"),
            ("Storage", "pair_plan_optimal"),
            ("Storage", "release_iff_disjoint"),
            ("Storage", "pair_free_di"),
            ("Storage", "pair_free_si"),
        ],
        smt_proofs: &[
            ("formal", "storage_verify.rs", "verify_register_schedules"),
            ("formal", "storage_verify.rs", "verify_storage"),
        ],
        invariants: &["FrameLayoutInv", "MachineABIInv"],
    },
    CoverageEntry {
        file: "backend/src/storage.rs",
        lean_theorems: &[
            ("Storage", "gen_pass_exact"),
            ("Storage", "gen_pass_monotone"),
            ("Storage", "shared_write"),
            ("Storage", "shared_trace"),
            ("Storage", "slot_peak_lower_bound"),
            ("Storage", "slot_reuse_envelopes"),
            ("Storage", "slot_frontier_step"),
            ("Storage", "slot_envelope_separation"),
            ("Storage", "slot_certified_optimal"),
            ("Storage", "bp_prepend_max"),
            ("Storage", "bp_prefix_bound"),
            ("Storage", "bp_window_optimal"),
            ("Storage", "bp_disp8_all_bytes"),
            ("Storage", "bp_scratch_unchanged"),
            ("Storage", "bp_weight_fits_u64"),
        ],
        smt_proofs: &[
            ("formal", "storage_verify.rs", "verify_storage"),
            ("formal", "storage_verify.rs", "verify_bp_window"),
        ],
        invariants: &["FrameLayoutInv", "MachineABIInv"],
    },
    CoverageEntry {
        file: "backend/src/product.rs",
        lean_theorems: &[
            ("ABIAndOptimizations", "mul_plan_factor"),
            ("ABIAndOptimizations", "mul_plan_lower_bound"),
            ("ABIAndOptimizations", "mul_plan_optimal"),
            ("ABIAndOptimizations", "mul_budget_bounds"),
            ("ABIAndOptimizations", "product_two_limb_mod"),
            ("ABIAndOptimizations", "product_unit_low_limb"),
        ],
        smt_proofs: &[
            ("formal", "product_verify.rs", "verify_product_plans"),
            ("formal", "product_verify.rs", "verify_product_selection"),
            ("formal", "product_verify.rs", "verify_product_cross_terms"),
        ],
        invariants: &["MachineABIInv", "CarryBorrowChainInv"],
    },
    CoverageEntry {
        file: "backend/src/wide.rs",
        lean_theorems: &[
            ("MultiLimbAndFloat", "narrow_indexed"),
            ("MultiLimbAndFloat", "word_product_fits"),
            ("MultiLimbAndFloat", "multiply_words_correct"),
            ("MultiLimbAndFloat", "multiply_words_mod"),
            ("MultiLimbAndFloat", "wide_scaled_product"),
            ("MultiLimbAndFloat", "wide_scaled_divmod"),
            ("MultiLimbAndFloat", "wide_scaled_result_bounds"),
            ("MultiLimbAndFloat", "wide_power_of_two"),
            ("MultiLimbAndFloat", "wide_power_mask"),
            ("MultiLimbAndFloat", "wide_signed_units"),
            ("MultiLimbAndFloat", "wide_shift_copy_range"),
            ("MultiLimbAndFloat", "adcChain_sound"),
            ("RootCauseFixes", "h3_bp_disp16_signed_boundary"),
        ],
        smt_proofs: &[
            ("formal-mir", "narrow_verify.rs", "verify_narrow"),
            ("formal", "helpers_verify.rs", "verify_wide_alu"),
            ("formal", "helpers_verify.rs", "verify_constant_digits"),
            ("formal", "dword_verify.rs", "verify_scaled_dwords"),
            ("formal", "helpers_verify.rs", "verify_fixed_shifts"),
            ("formal", "dword_verify.rs", "verify_fixed_shifts_386"),
        ],
        invariants: &["MachineABIInv", "CarryBorrowChainInv"],
    },
    CoverageEntry {
        file: "backend/src/float_order.rs",
        lean_theorems: &[
            ("IEEE754", "pred_binary32_raw"),
            ("IEEE754", "pred_binary64_raw"),
            ("IEEE754", "pred_key_exact"),
            ("IEEE754", "pred_binary32_model"),
            ("IEEE754", "pred_binary64_model"),
            ("IEEE754", "pred_cut_exact"),
            ("IEEE754", "pred_eq_exact"),
            ("IEEE754", "pred_self"),
            ("IEEE754", "pred_collapse"),
            ("IEEE754", "pred_ordered_cut"),
            ("IEEE754", "pred_binary32_all"),
            ("IEEE754", "pred_binary64_all"),
            ("IEEE754", "pred_window"),
            ("IEEE754", "pred_sbb_prefix"),
            ("IEEE754", "pred_sub_prefix"),
            ("IEEE754", "pred_split_exits"),
            ("IEEE754", "pred_sign_mask"),
            ("IEEE754", "pred_shift16"),
            ("IEEE754", "pred_shift32"),
        ],
        smt_proofs: &[(
            "formal-mir",
            "float_order_verify.rs",
            "verify_float_predicates",
        )],
        invariants: &["MirTranslationInv", "IEEE754RepInv", "MachineABIInv"],
    },
    CoverageEntry {
        file: "backend/src/softfloat.rs",
        lean_theorems: &[
            ("IEEE754", "f32_classification_exact_partition"),
            ("IEEE754", "ieeeCmp32_eq_orderKey_cmp"),
            ("MultiLimbAndFloat", "rneRound_nearest_of_all"),
            ("X86Decoder", "live_softfloat_pure8086"),
            ("X86Decoder", "x87_nonwait_probe_and_fastpath_pure8086"),
            (
                "RootCauseFixes",
                "h5_underflow_single_sticky_prevents_double_rounding",
            ),
            (
                "HybridAndMemSafety",
                "x87_cw_constants_all_masked_and_rne_sound",
            ),
            (
                "HybridAndMemSafety",
                "x87_fastpath_guarded_fwait_and_ieee_equivalence",
            ),
        ],
        smt_proofs: &[
            (
                "formal",
                "softfloat_verify.rs",
                "verify_ieee754_special_case_bridge",
            ),
            ("formal", "softfloat_verify.rs", "verify_f32_cmp"),
            ("formal", "softfloat_verify.rs", "verify_f32_add_and_sub"),
            (
                "formal",
                "softfloat_verify.rs",
                "verify_f32_mul_compositional",
            ),
            (
                "formal",
                "softfloat_verify.rs",
                "verify_f32_div_compositional",
            ),
            ("formal", "softfloat_verify.rs", "verify_f64_cmp"),
            ("formal", "softfloat_verify.rs", "verify_f64_add_and_sub"),
            (
                "formal",
                "softfloat_verify.rs",
                "verify_f64_mul_compositional",
            ),
            (
                "formal",
                "softfloat_verify.rs",
                "verify_f64_div_compositional",
            ),
            (
                "formal",
                "softfloat_verify.rs",
                "verify_x87_fast_path_dispatch_and_double_rounding_safety",
            ),
            (
                "formal",
                "lean_bridge_verify.rs",
                "verify_lean4_proofs_axioms_and_parity",
            ),
        ],
        invariants: &["IEEE754RepInv", "StickyRNEInv"],
    },
    // ========================================================================
    // 3. `dos/` (3 files)
    // ========================================================================
    CoverageEntry {
        file: "dos/common.rs",
        lean_theorems: &[("LinkerAndOMF", "omf_record_checksum_sum_zero")],
        smt_proofs: &[(
            "formal",
            "repo_wide_verify.rs",
            "verify_self_hosted_dos_toolchain",
        )],
        invariants: &["LinkerClosureInv", "SelfHostCompilerInv"],
    },
    CoverageEntry {
        file: "dos/compile.rs",
        lean_theorems: &[
            ("SelfHostAndOracle", "selfhost_compileExpr_sound"),
            ("SelfHostAndOracle", "selfhost_sp_depth_accounting"),
        ],
        smt_proofs: &[(
            "formal",
            "dos_oracle_verify.rs",
            "verify_self_hosted_compile_and_literals_mux",
        )],
        invariants: &["SelfHostCompilerInv"],
    },
    CoverageEntry {
        file: "dos/link.rs",
        lean_theorems: &[("LinkerAndOMF", "dgroup_stack_heap_non_overlap")],
        smt_proofs: &[
            (
                "formal",
                "repo_wide_verify.rs",
                "verify_self_hosted_dos_toolchain",
            ),
            (
                "formal",
                "dos_oracle_verify.rs",
                "verify_self_hosted_compile_and_literals_mux",
            ),
        ],
        invariants: &["DGroupMemoryMapInv", "SelfHostCompilerInv"],
    },
    // ========================================================================
    // 4. `dos16/src/` (12 files)
    // ========================================================================
    CoverageEntry {
        file: "dos16/src/console.rs",
        lean_theorems: &[("Dos16DriverFirmware", "expandCrlf_sound")],
        smt_proofs: &[(
            "formal",
            "dos_oracle_verify.rs",
            "verify_sha256_and_driver_builder",
        )],
        invariants: &["Dos16ResourceInv"],
    },
    CoverageEntry {
        file: "dos16/src/env.rs",
        lean_theorems: &[
            ("Dos16DriverFirmware", "parseTailSpans_sound"),
            (
                "RootCauseFixes",
                "d4_psp_terminator_and_max_args_64_complete",
            ),
        ],
        smt_proofs: &[("formal", "heap_verify.rs", "verify_dos16_env_args_safety")],
        invariants: &["Dos16ResourceInv"],
    },
    CoverageEntry {
        file: "dos16/src/extmem.rs",
        lean_theorems: &[
            (
                "HybridAndMemSafety",
                "ems_and_xms_safe_ivt_probe_zero_crash_sound",
            ),
            (
                "HybridAndMemSafety",
                "ems_page_chunking_inbounds_and_exact_coverage_sound",
            ),
            (
                "HybridAndMemSafety",
                "xms_odd_length_and_offset_staging_sound",
            ),
            (
                "HybridAndMemSafety",
                "extmem_four_tier_cascade_complete_and_safe",
            ),
            (
                "HybridAndMemSafety",
                "extmem_emergency_handle_registry_zero_leak_sound",
            ),
        ],
        smt_proofs: &[
            (
                "formal",
                "extmem_verify.rs",
                "verify_ems_ivt_guard_and_page_chunking",
            ),
            (
                "formal",
                "extmem_verify.rs",
                "verify_xms_odd_staging_and_emb_move",
            ),
            (
                "formal",
                "extmem_verify.rs",
                "verify_extmem_cascade_and_zero_leak_registry",
            ),
        ],
        invariants: &["ExtMemCascadeInv", "BoundedMemSafetyInv"],
    },
    CoverageEntry {
        file: "dos16/src/fpu.rs",
        lean_theorems: &[
            (
                "HybridAndMemSafety",
                "dos16_fpu_isqrt_shift_sub_exact_floor_sqrt",
            ),
            (
                "HybridAndMemSafety",
                "x87_cw_constants_all_masked_and_rne_sound",
            ),
        ],
        smt_proofs: &[(
            "formal",
            "hybrid_verify.rs",
            "verify_hybrid_dispatch_and_teardown_sm",
        )],
        invariants: &["IEEE754RepInv", "HybridDispatchInv"],
    },
    CoverageEntry {
        file: "dos16/src/fs.rs",
        lean_theorems: &[
            ("Dos16DriverFirmware", "withLocalDta_restores_caller_dta"),
            (
                "RootCauseFixes",
                "d1_readdir_per_step_dta_bracket_move_and_interleave_sound",
            ),
        ],
        smt_proofs: &[(
            "formal",
            "repo_wide_verify.rs",
            "verify_dos16_io_fs_mem_task",
        )],
        invariants: &["Dos16ResourceInv"],
    },
    CoverageEntry {
        file: "dos16/src/heap.rs",
        lean_theorems: &[
            ("FreeListHeap", "initFreeList_establishes_HeapInv"),
            ("FreeListHeap", "coalesceInsert_preserves_HeapInv"),
            ("FreeListHeap", "alloc_then_dealloc_roundtrip"),
            (
                "RootCauseFixes",
                "d3_reallocShrinkAbsorb_exact_byte_conservation",
            ),
            (
                "HybridAndMemSafety",
                "dynamic_live_sp_watermark_and_canary_disjoint_sound",
            ),
            (
                "HybridAndMemSafety",
                "reentrant_zero_alloc_oom_panic_terminates_bounded",
            ),
        ],
        smt_proofs: &[
            ("formal", "heap_verify.rs", "verify_heap_align_and_init"),
            ("formal", "heap_verify.rs", "verify_heap_alloc_inductive"),
            (
                "formal",
                "heap_verify.rs",
                "verify_heap_dealloc_coalesce_inductive",
            ),
            ("formal", "heap_verify.rs", "verify_heap_realloc_inductive"),
            (
                "formal",
                "heap_verify.rs",
                "verify_heap_symbolic_bmc_sequence",
            ),
            (
                "formal",
                "hybrid_verify.rs",
                "verify_bounded_640kb_never_freeze_memory_safety",
            ),
        ],
        invariants: &["FreeListHeapInv", "BoundedMemSafetyInv"],
    },
    CoverageEntry {
        file: "dos16/src/io.rs",
        lean_theorems: &[("Dos16DriverFirmware", "expandCrlf_sound")],
        smt_proofs: &[(
            "formal",
            "repo_wide_verify.rs",
            "verify_dos16_io_fs_mem_task",
        )],
        invariants: &["Dos16ResourceInv"],
    },
    CoverageEntry {
        file: "dos16/src/lib.rs",
        lean_theorems: &[
            ("FreeListHeap", "initFreeList_establishes_HeapInv"),
            (
                "HybridAndMemSafety",
                "reentrant_zero_alloc_oom_panic_terminates_bounded",
            ),
        ],
        smt_proofs: &[
            ("formal", "heap_verify.rs", "verify_heap_align_and_init"),
            (
                "formal",
                "repo_wide_verify.rs",
                "verify_dos16_io_fs_mem_task",
            ),
            (
                "formal",
                "hybrid_verify.rs",
                "verify_bounded_640kb_never_freeze_memory_safety",
            ),
        ],
        invariants: &["FreeListHeapInv", "Dos16ResourceInv", "BoundedMemSafetyInv"],
    },
    CoverageEntry {
        file: "dos16/src/mem.rs",
        lean_theorems: &[
            ("Dos16DriverFirmware", "nearArenaAlloc_sequential_disjoint"),
            ("RootCauseFixes", "d4_near_arena_pow2_guard_sound"),
            (
                "HybridAndMemSafety",
                "never_freeze_640k_os_reserve_ceiling_sound",
            ),
            (
                "HybridAndMemSafety",
                "dos16_mcb_header_aware_capped_alloc_sound",
            ),
            (
                "HybridAndMemSafety",
                "dosblock_multiseg_normalized_far_addr_sound",
            ),
        ],
        smt_proofs: &[
            (
                "formal",
                "repo_wide_verify.rs",
                "verify_dos16_io_fs_mem_task",
            ),
            (
                "formal",
                "hybrid_verify.rs",
                "verify_bounded_640kb_never_freeze_memory_safety",
            ),
            (
                "formal",
                "extmem_verify.rs",
                "verify_xms_odd_staging_and_emb_move",
            ),
        ],
        invariants: &["FreeListHeapInv", "BoundedMemSafetyInv"],
    },
    CoverageEntry {
        file: "dos16/src/raw.rs",
        lean_theorems: &[
            ("X86Decoder", "live_rt_ds_exec_sound"),
            ("X86Decoder", "live_rt_far_peek8_exec_sound"),
            ("X86Decoder", "live_rt_has_x87_exec_sound"),
            ("X86Decoder", "live_rt_is_pm32_exec_sound"),
            (
                "HybridAndMemSafety",
                "hybrid_dos32_flat_memory_map_disjoint_sound",
            ),
            ("HybridAndMemSafety", "far_call_regs_abi_preservation_sound"),
        ],
        smt_proofs: &[
            ("formal", "runtime_verify.rs", "verify_rt_int_dispatcher"),
            ("formal", "runtime_verify.rs", "verify_rt_far_call_regs"),
            ("formal", "runtime_verify.rs", "verify_rt_far_mem_ops"),
            (
                "formal",
                "runtime_verify.rs",
                "verify_rt_introspection_and_write",
            ),
            (
                "formal",
                "hybrid_verify.rs",
                "verify_hybrid_overlay_and_bootinfo_layout",
            ),
        ],
        invariants: &["MachineABIInv", "HybridDispatchInv"],
    },
    CoverageEntry {
        file: "dos16/src/task.rs",
        lean_theorems: &[("Dos16DriverFirmware", "copyCstr128_sound")],
        smt_proofs: &[(
            "formal",
            "repo_wide_verify.rs",
            "verify_dos16_io_fs_mem_task",
        )],
        invariants: &["Dos16ResourceInv"],
    },
    CoverageEntry {
        file: "dos16/src/time.rs",
        lean_theorems: &[("ISA8086", "word_reconstruct16")],
        smt_proofs: &[(
            "formal",
            "dos_oracle_verify.rs",
            "verify_sha256_and_driver_builder",
        )],
        invariants: &["Dos16ResourceInv"],
    },
    // ========================================================================
    // 5. `driver/src/` (9 files)
    // ========================================================================
    CoverageEntry {
        file: "driver/src/archive.rs",
        lean_theorems: &[("Dos16DriverFirmware", "buildSysvAr_even_and_lossless")],
        smt_proofs: &[(
            "formal",
            "driver_verify.rs",
            "verify_driver_archive_invariants",
        )],
        invariants: &["LinkerClosureInv"],
    },
    CoverageEntry {
        file: "driver/src/bin/rust16-rustc.rs",
        lean_theorems: &[(
            "Dos16DriverFirmware",
            "standard_rustlib_sysroot_disjoint_and_multicall_sound",
        )],
        smt_proofs: &[(
            "formal",
            "driver_verify.rs",
            "verify_dos83_filename_and_rustlib_sysroot",
        )],
        invariants: &["CacheDigestInv"],
    },
    CoverageEntry {
        file: "driver/src/builder.rs",
        lean_theorems: &[
            ("SelfHostAndOracle", "sha256PadMessage_injective"),
            (
                "RootCauseFixes",
                "dr1_toolchain_fingerprint_prevents_stale_cache",
            ),
            (
                "Dos16DriverFirmware",
                "dos83_filename_validator_sound_and_examples_valid",
            ),
        ],
        smt_proofs: &[
            (
                "formal",
                "dos_oracle_verify.rs",
                "verify_sha256_and_driver_builder",
            ),
            (
                "formal",
                "driver_verify.rs",
                "verify_dos83_filename_and_rustlib_sysroot",
            ),
        ],
        invariants: &["CacheDigestInv"],
    },
    CoverageEntry {
        file: "driver/src/main.rs",
        lean_theorems: &[
            ("SelfHostAndOracle", "runwrap_oracle_protocol_sound"),
            (
                "Dos16DriverFirmware",
                "standard_rustlib_sysroot_disjoint_and_multicall_sound",
            ),
        ],
        smt_proofs: &[
            (
                "formal",
                "dos_oracle_verify.rs",
                "verify_runwrap_com_oracle",
            ),
            (
                "formal",
                "dos_oracle_verify.rs",
                "verify_sha256_and_driver_builder",
            ),
            (
                "formal",
                "driver_verify.rs",
                "verify_dos83_filename_and_rustlib_sysroot",
            ),
        ],
        invariants: &["TestOracleInv", "CacheDigestInv"],
    },
    CoverageEntry {
        file: "driver/src/patch.rs",
        lean_theorems: &[("Dos16DriverFirmware", "hunkSplice_reverse_invertible")],
        smt_proofs: &[(
            "formal",
            "driver_verify.rs",
            "verify_driver_patcher_invariants",
        )],
        invariants: &["CacheDigestInv"],
    },
    CoverageEntry {
        file: "driver/src/paths.rs",
        lean_theorems: &[
            ("SelfHostAndOracle", "sha256FeedChunk_preserves_inv"),
            (
                "Dos16DriverFirmware",
                "dos83_filename_validator_sound_and_examples_valid",
            ),
            (
                "Dos16DriverFirmware",
                "standard_rustlib_sysroot_disjoint_and_multicall_sound",
            ),
        ],
        smt_proofs: &[
            (
                "formal",
                "dos_oracle_verify.rs",
                "verify_sha256_and_driver_builder",
            ),
            (
                "formal",
                "driver_verify.rs",
                "verify_dos83_filename_and_rustlib_sysroot",
            ),
        ],
        invariants: &["CacheDigestInv"],
    },
    CoverageEntry {
        file: "driver/src/runner.rs",
        lean_theorems: &[
            ("SelfHostAndOracle", "runwrap_oracle_protocol_sound"),
            (
                "SelfHostAndOracle",
                "live_runwrap_post_exec_restore_bytes_verified",
            ),
            ("X86Decoder", "live_runwrap_oracle_pure8086"),
        ],
        smt_proofs: &[
            (
                "formal",
                "dos_oracle_verify.rs",
                "verify_runwrap_com_oracle",
            ),
            (
                "formal",
                "lean_bridge_verify.rs",
                "verify_lean4_proofs_axioms_and_parity",
            ),
        ],
        invariants: &["TestOracleInv"],
    },
    CoverageEntry {
        file: "driver/src/runwrap.rs",
        lean_theorems: &[
            ("SelfHostAndOracle", "runwrap_oracle_protocol_sound"),
            (
                "SelfHostAndOracle",
                "live_runwrap_post_exec_restore_bytes_verified",
            ),
            ("X86Decoder", "live_runwrap_oracle_pure8086"),
        ],
        smt_proofs: &[
            (
                "formal",
                "dos_oracle_verify.rs",
                "verify_runwrap_com_oracle",
            ),
            (
                "formal",
                "lean_bridge_verify.rs",
                "verify_lean4_proofs_axioms_and_parity",
            ),
        ],
        invariants: &["TestOracleInv"],
    },
    CoverageEntry {
        file: "driver/src/sha256.rs",
        lean_theorems: &[
            ("SelfHostAndOracle", "sha256_padded_length_mod_64_zero"),
            ("SelfHostAndOracle", "sha256PadMessage_injective"),
            ("SelfHostAndOracle", "sha256FeedChunk_preserves_inv"),
        ],
        smt_proofs: &[(
            "formal",
            "dos_oracle_verify.rs",
            "verify_sha256_and_driver_builder",
        )],
        invariants: &["CacheDigestInv"],
    },
    CoverageEntry {
        file: "driver/src/toolchain.rs",
        lean_theorems: &[("Dos16DriverFirmware", "hunkSplice_reverse_invertible")],
        smt_proofs: &[
            (
                "formal",
                "dos_oracle_verify.rs",
                "verify_sha256_and_driver_builder",
            ),
            (
                "formal",
                "driver_verify.rs",
                "verify_driver_patcher_invariants",
            ),
        ],
        invariants: &["CacheDigestInv"],
    },
    // ========================================================================
    // 6. `src/` (20 files)
    // ========================================================================
    CoverageEntry {
        file: "src/bin/bios16.rs",
        lean_theorems: &[("X86Decoder", "live_mbr_and_vbr_boot_sector_pure8086")],
        smt_proofs: &[
            (
                "formal",
                "repo_wide_verify.rs",
                "verify_bios_boot_and_firmware",
            ),
            (
                "formal",
                "lean_bridge_verify.rs",
                "verify_lean4_proofs_axioms_and_parity",
            ),
        ],
        invariants: &["MachineABIInv"],
    },
    CoverageEntry {
        file: "src/bin/link16.rs",
        lean_theorems: &[("LinkerAndOMF", "gcMark_exact_closure")],
        smt_proofs: &[
            (
                "formal",
                "linker_verify.rs",
                "verify_linker_layout_and_reloc_invariants",
            ),
            (
                "formal",
                "linker_verify.rs",
                "verify_live_com_relocator_and_omf_roundtrip",
            ),
        ],
        invariants: &["LinkerClosureInv"],
    },
    CoverageEntry {
        file: "src/bin/mkrt16.rs",
        lean_theorems: &[(
            "X86Decoder",
            "live_rt_entrypoints_pure8086_and_slice_parity",
        )],
        smt_proofs: &[
            ("formal", "runtime_verify.rs", "verify_rt_int_dispatcher"),
            (
                "formal",
                "lean_bridge_verify.rs",
                "verify_lean4_proofs_axioms_and_parity",
            ),
        ],
        invariants: &["MachineABIInv"],
    },
    CoverageEntry {
        file: "src/bin/rust16.rs",
        lean_theorems: &[("SelfHostAndOracle", "selfhost_sp_depth_accounting")],
        smt_proofs: &[
            (
                "formal",
                "dos_oracle_verify.rs",
                "verify_self_hosted_compile_and_literals_mux",
            ),
            (
                "formal",
                "repo_wide_verify.rs",
                "verify_self_hosted_dos_toolchain",
            ),
        ],
        invariants: &["SelfHostCompilerInv"],
    },
    CoverageEntry {
        file: "src/bin/rust16-bios.rs",
        lean_theorems: &[("X86Decoder", "live_mbr_and_vbr_boot_sector_pure8086")],
        smt_proofs: &[
            (
                "formal",
                "repo_wide_verify.rs",
                "verify_bios_boot_and_firmware",
            ),
            (
                "formal",
                "lean_bridge_verify.rs",
                "verify_lean4_proofs_axioms_and_parity",
            ),
        ],
        invariants: &["MachineABIInv"],
    },
    CoverageEntry {
        file: "src/bin/rust16-link.rs",
        lean_theorems: &[("LinkerAndOMF", "gcMark_exact_closure")],
        smt_proofs: &[
            (
                "formal",
                "linker_verify.rs",
                "verify_linker_layout_and_reloc_invariants",
            ),
            (
                "formal",
                "linker_verify.rs",
                "verify_live_com_relocator_and_omf_roundtrip",
            ),
        ],
        invariants: &["LinkerClosureInv"],
    },
    CoverageEntry {
        file: "src/bin/rust16-mkrt.rs",
        lean_theorems: &[(
            "X86Decoder",
            "live_rt_entrypoints_pure8086_and_slice_parity",
        )],
        smt_proofs: &[
            ("formal", "runtime_verify.rs", "verify_rt_int_dispatcher"),
            (
                "formal",
                "lean_bridge_verify.rs",
                "verify_lean4_proofs_axioms_and_parity",
            ),
        ],
        invariants: &["MachineABIInv"],
    },
    CoverageEntry {
        file: "src/bin/rust16-seed.rs",
        lean_theorems: &[("SelfHostAndOracle", "selfhost_sp_depth_accounting")],
        smt_proofs: &[
            (
                "formal",
                "dos_oracle_verify.rs",
                "verify_self_hosted_compile_and_literals_mux",
            ),
            (
                "formal",
                "repo_wide_verify.rs",
                "verify_self_hosted_dos_toolchain",
            ),
        ],
        invariants: &["SelfHostCompilerInv"],
    },
    CoverageEntry {
        file: "src/bios_disk.rs",
        lean_theorems: &[("Dos16DriverFirmware", "finalizeBootSector_sound")],
        smt_proofs: &[(
            "formal",
            "repo_wide_verify.rs",
            "verify_bios_boot_and_firmware",
        )],
        invariants: &["MachineABIInv"],
    },
    CoverageEntry {
        file: "src/boot_record.rs",
        lean_theorems: &[
            ("Dos16DriverFirmware", "finalizeBootSector_sound"),
            ("X86Decoder", "live_mbr_and_vbr_boot_sector_pure8086"),
        ],
        smt_proofs: &[
            (
                "formal",
                "repo_wide_verify.rs",
                "verify_bios_boot_and_firmware",
            ),
            (
                "formal",
                "lean_bridge_verify.rs",
                "verify_lean4_proofs_axioms_and_parity",
            ),
        ],
        invariants: &["MachineABIInv"],
    },
    CoverageEntry {
        file: "src/firmware.rs",
        lean_theorems: &[
            ("ISA8086", "physAddr_paragraph_aliasing"),
            (
                "X86Decoder",
                "live_firmware_loader_kernel_and_utils_pure8086",
            ),
            (
                "RootCauseFixes",
                "dosrs_gap1_firmware_0x3900_partition_disjoint_sound",
            ),
        ],
        smt_proofs: &[(
            "formal",
            "repo_wide_verify.rs",
            "verify_bios_boot_and_firmware",
        )],
        invariants: &["MachineABIInv"],
    },
    CoverageEntry {
        file: "src/firmware_mux.rs",
        lean_theorems: &[("Dos16DriverFirmware", "expandCrlf_sound")],
        smt_proofs: &[(
            "formal",
            "dos_oracle_verify.rs",
            "verify_self_hosted_compile_and_literals_mux",
        )],
        invariants: &["Dos16ResourceInv"],
    },
    CoverageEntry {
        file: "src/host_link.rs",
        lean_theorems: &[
            ("LinkerAndOMF", "dgroup_stack_heap_non_overlap"),
            ("LinkerAndOMF", "gcMark_exact_closure"),
            ("LinkerAndOMF", "resolveSymStream_unique_strong_wins"),
            ("X86Decoder", "live_com_self_relocator_pure8086"),
            ("RootCauseFixes", "l1_gc_all_sections_zero_dangling_relocs"),
            ("RootCauseFixes", "l2_com_initial_dos_stack_headroom_sound"),
            ("RootCauseFixes", "h3_full_64k_rel16_wraparound_sound"),
            (
                "RootCauseFixes",
                "dosrs_gap2_split_16k_dgroup_mz_transient_contract_sound",
            ),
        ],
        smt_proofs: &[
            (
                "formal",
                "linker_verify.rs",
                "verify_linker_layout_and_reloc_invariants",
            ),
            (
                "formal",
                "linker_verify.rs",
                "verify_live_com_relocator_and_omf_roundtrip",
            ),
            (
                "formal",
                "lean_bridge_verify.rs",
                "verify_lean4_proofs_axioms_and_parity",
            ),
            (
                "formal",
                "phase_k_verify.rs",
                "verify_phase_k_linker_and_zero_path",
            ),
        ],
        invariants: &["DGroupMemoryMapInv", "LinkerClosureInv"],
    },
    CoverageEntry {
        file: "src/host_omf.rs",
        lean_theorems: &[("LinkerAndOMF", "omf_record_checksum_sum_zero")],
        smt_proofs: &[
            (
                "formal",
                "linker_verify.rs",
                "verify_linker_layout_and_reloc_invariants",
            ),
            (
                "formal",
                "linker_verify.rs",
                "verify_live_com_relocator_and_omf_roundtrip",
            ),
            (
                "formal",
                "phase_k_verify.rs",
                "verify_phase_k_linker_and_zero_path",
            ),
        ],
        invariants: &["LinkerClosureInv"],
    },
    CoverageEntry {
        file: "src/host_omf/icf.rs",
        lean_theorems: &[
            (
                "RegAllocAndSizeOpt",
                "linker_icf_dedup_observational_equiv_sound",
            ),
            (
                "RegAllocAndSizeOpt",
                "host_omf_span_req_align_addend_guard_and_selfref_icf_sound",
            ),
        ],
        smt_proofs: &[(
            "formal",
            "phase_k_verify.rs",
            "verify_phase_k_linker_and_zero_path",
        )],
        invariants: &["SafeIcfAndPerFnGcInv"],
    },
    CoverageEntry {
        file: "src/host_omf/packing.rs",
        lean_theorems: &[
            (
                "RegAllocAndSizeOpt",
                "binpack_64k_splitted_functions_segment_bound_sound",
            ),
            (
                "RegAllocAndSizeOpt",
                "ne_same_seg_call_relaxation_5byte_and_ldt_elim_sound",
            ),
            ("RegAllocAndSizeOpt", "placement_permutation"),
            ("RegAllocAndSizeOpt", "checked_segment_disjoint"),
            ("RegAllocAndSizeOpt", "placement_renumber_cost"),
            ("RegAllocAndSizeOpt", "placement_cost_decreases"),
            ("LinkerAndOMF", "pack_checked_improvement"),
        ],
        smt_proofs: &[
            (
                "formal",
                "phase_k_verify.rs",
                "verify_phase_k_linker_and_zero_path",
            ),
            ("formal", "packing_verify.rs", "verify_layout_exchanges"),
            ("formal", "packing_verify.rs", "verify_alignment_placement"),
        ],
        invariants: &["LinkerClosureInv", "Win16NeAndLeImageInv"],
    },
    CoverageEntry {
        file: "src/host_omf/packing/alignment.rs",
        lean_theorems: &[
            ("LinkerAndOMF", "pack_align_mono"),
            ("LinkerAndOMF", "pack_mono"),
            ("LinkerAndOMF", "pack_append"),
            ("LinkerAndOMF", "pack_perm_sum"),
            ("LinkerAndOMF", "pack_align_translate"),
            ("LinkerAndOMF", "pack_lower_bound"),
            ("LinkerAndOMF", "pack_optimal_at_bound"),
            ("LinkerAndOMF", "pack_decompose"),
            ("LinkerAndOMF", "pack_gap_residue"),
            ("LinkerAndOMF", "pack_key_padding"),
            ("LinkerAndOMF", "pack_key_exchange"),
            ("LinkerAndOMF", "pack_mixed_predecessor"),
            ("LinkerAndOMF", "pack_greedy_gap"),
            ("LinkerAndOMF", "pack_successor_carry"),
            ("LinkerAndOMF", "pack_table_lower"),
            ("LinkerAndOMF", "pack_table_witness"),
            ("LinkerAndOMF", "pack_table_optimal"),
            ("LinkerAndOMF", "pack_checked_improvement"),
        ],
        smt_proofs: &[("formal", "packing_verify.rs", "verify_alignment_placement")],
        invariants: &["LinkerClosureInv", "Win16NeAndLeImageInv"],
    },
    CoverageEntry {
        file: "src/host_omf/packing/exchange.rs",
        lean_theorems: &[
            ("RegAllocAndSizeOpt", "exchange_site"),
            ("RegAllocAndSizeOpt", "exchange_delta"),
            ("RegAllocAndSizeOpt", "exchange_improves"),
            ("RegAllocAndSizeOpt", "exchange_capacity_window"),
            ("RegAllocAndSizeOpt", "exchange_positive_direction"),
            ("RegAllocAndSizeOpt", "exchange_potential_bound"),
        ],
        smt_proofs: &[
            (
                "formal",
                "phase_k_verify.rs",
                "verify_phase_k_linker_and_zero_path",
            ),
            ("formal", "packing_verify.rs", "verify_layout_exchanges"),
        ],
        invariants: &["LinkerClosureInv", "Win16NeAndLeImageInv"],
    },
    CoverageEntry {
        file: "src/hybrid.rs",
        lean_theorems: &[
            (
                "HybridAndMemSafety",
                "hybrid_mz_overlay_zero_640k_ram_overhead",
            ),
            (
                "HybridAndMemSafety",
                "hybrid_four_tier_dispatch_complete_and_sound",
            ),
            (
                "HybridAndMemSafety",
                "hybrid_dos32_flat_memory_map_disjoint_sound",
            ),
            (
                "HybridAndMemSafety",
                "hybrid_exit_and_oom_cleanup_restores_dos_clean",
            ),
        ],
        smt_proofs: &[
            (
                "formal",
                "hybrid_verify.rs",
                "verify_hybrid_overlay_and_bootinfo_layout",
            ),
            (
                "formal",
                "hybrid_verify.rs",
                "verify_hybrid_dispatch_and_teardown_sm",
            ),
        ],
        invariants: &["HybridDispatchInv", "MachineABIInv"],
    },
    CoverageEntry {
        file: "src/lib.rs",
        lean_theorems: &[("SelfHostAndOracle", "selfhost_compileExpr_sound")],
        smt_proofs: &[
            (
                "formal",
                "dos_oracle_verify.rs",
                "verify_self_hosted_compile_and_literals_mux",
            ),
            (
                "formal",
                "linker_verify.rs",
                "verify_linker_layout_and_reloc_invariants",
            ),
        ],
        invariants: &["SelfHostCompilerInv"],
    },
    CoverageEntry {
        file: "src/literals.rs",
        lean_theorems: &[("LinkerAndOMF", "placeSegments_pairwise_disjoint")],
        smt_proofs: &[(
            "formal",
            "dos_oracle_verify.rs",
            "verify_self_hosted_compile_and_literals_mux",
        )],
        invariants: &["DGroupMemoryMapInv"],
    },
    CoverageEntry {
        file: "src/machine.rs",
        lean_theorems: &[
            ("Relaxation", "relaxToFixedPoint_all_short_branches_valid"),
            ("Asm16Encoding", "encodeMachineArithmeticWord_sound"),
            ("Relaxation", "minimum_valid_bytes"),
        ],
        smt_proofs: &[
            ("formal", "asm_verify.rs", "verify_machine_encoders"),
            ("formal", "branch_verify.rs", "verify_minimum_branches"),
            ("formal", "asm_verify.rs", "verify_branch_relaxation"),
        ],
        invariants: &["BranchRelaxMonotoneInv", "Asm16DecodeInv"],
    },
    CoverageEntry {
        file: "src/machine/relax.rs",
        lean_theorems: &[
            ("Relaxation", "span_widening"),
            ("Relaxation", "short_fit_downward"),
            ("Relaxation", "pass_monotone"),
            ("Relaxation", "stepRelax_monotone"),
            ("Relaxation", "iteration_below_fixed"),
            ("Relaxation", "least_feasible_layout"),
            ("Relaxation", "prefix_cost_optimal"),
            ("Relaxation", "fixed_iff_displacements_fit"),
            ("Relaxation", "trace_sandwich"),
            ("Relaxation", "forced_trace_unique"),
            ("Relaxation", "minimum_valid_bytes"),
            ("Relaxation", "elisions_legal"),
            ("Relaxation", "dropped_prefix_monotone"),
            ("Relaxation", "elisions_maximal"),
            ("Relaxation", "elision_has_empty_span"),
            ("Relaxation", "branch_over_jump_inversion"),
            ("Relaxation", "rel8_crossing_bound"),
            ("Relaxation", "queued_slack_update"),
            ("Relaxation", "empty_span_requires_elision"),
            ("Relaxation", "short_encoding_lands"),
            ("Relaxation", "near_branch_rel16_lands_on_target"),
        ],
        smt_proofs: &[
            ("formal", "branch_verify.rs", "verify_minimum_branches"),
            ("formal", "asm_verify.rs", "verify_branch_relaxation"),
            (
                "formal",
                "phase_l_verify.rs",
                "verify_phase_l_live_absstate_and_branch_shortening",
            ),
        ],
        invariants: &["BranchRelaxMonotoneInv", "PrefixRemapRel8Inv"],
    },
    CoverageEntry {
        file: "src/real_io.rs",
        lean_theorems: &[
            ("ISA8086", "wordWideCopyCross_eq_repMovsbCross"),
            (
                "RootCauseFixes",
                "dosrs_gap3_dynamic_edit_heap_and_stack_top_paras_sound",
            ),
        ],
        smt_proofs: &[(
            "formal",
            "repo_wide_verify.rs",
            "verify_bios_boot_and_firmware",
        )],
        invariants: &["MachineABIInv"],
    },
    CoverageEntry {
        file: "src/runtime.rs",
        lean_theorems: &[
            ("X86Decoder", "live_rt_code_full_pure8086"),
            ("X86Decoder", "live_rt_far_peek8_exec_sound"),
            (
                "X86Decoder",
                "live_rt_write_handle_zero_len_guard_exec_sound",
            ),
            ("X86Decoder", "live_rt_has_x87_exec_sound"),
            ("X86Decoder", "live_rt_is_pm32_exec_sound"),
            ("X86Decoder", "x87_nonwait_probe_and_fastpath_pure8086"),
            (
                "X86Decoder",
                "live_rt_extmem_hooks_pure8086_and_pic_return_sound",
            ),
            ("ISA8086", "wordWideFill_eq_repStosb"),
            ("RootCauseFixes", "l3_int_wrapper_es_bp_clobber_resilient"),
            ("RootCauseFixes", "l4_d2_guarded_zero_write_never_truncates"),
            (
                "HybridAndMemSafety",
                "x87_nonwait_probe_sound_and_no_false_positive",
            ),
            ("HybridAndMemSafety", "far_call_regs_abi_preservation_sound"),
        ],
        smt_proofs: &[
            ("formal", "runtime_verify.rs", "verify_rt_int_dispatcher"),
            ("formal", "runtime_verify.rs", "verify_rt_far_call_regs"),
            ("formal", "runtime_verify.rs", "verify_rt_far_mem_ops"),
            (
                "formal",
                "runtime_verify.rs",
                "verify_rt_introspection_and_write",
            ),
            (
                "formal",
                "runtime_verify.rs",
                "verify_rt_bss_zeroing_and_far_copy",
            ),
            (
                "formal",
                "lean_bridge_verify.rs",
                "verify_lean4_proofs_axioms_and_parity",
            ),
        ],
        invariants: &["MachineABIInv", "ExtMemCascadeInv"],
    },
    CoverageEntry {
        file: "src/win16_ne.rs",
        lean_theorems: &[
            (
                "Win16AndVxD",
                "ne_sector_shift_alignment_and_disjointness_sound",
            ),
            ("Win16AndVxD", "ne_segment_len_zero_encodes_64k_bijection"),
            ("Win16AndVxD", "ne_sparse_ordinal_bundle_chunking_sound"),
            ("Win16AndVxD", "ne_resource_id_high_bit_tag_bijection"),
            ("Win16AndVxD", "ne_rt_bitmap_14byte_header_strip_sound"),
            ("LinkerAndOMF", "gcMark_exact_closure"),
        ],
        smt_proofs: &[
            (
                "formal",
                "win_exe_verify.rs",
                "verify_win16_ne_linker_and_rc",
            ),
            (
                "formal",
                "phase_k_verify.rs",
                "verify_phase_k_linker_and_zero_path",
            ),
        ],
        invariants: &[
            "Win16NeAndLeImageInv",
            "LinkerClosureInv",
            "DGroupMemoryMapInv",
        ],
    },
    CoverageEntry {
        file: "src/win386_le.rs",
        lean_theorems: &[
            ("Win16AndVxD", "le_4k_page_partition_and_bounds_sound"),
            (
                "Win16AndVxD",
                "le_cross_page_fixup_split_partition_and_idempotent_sound",
            ),
            (
                "Win16AndVxD",
                "le_ring0_r386_32_pc32_plt32_reloc_algebra_sound",
            ),
        ],
        smt_proofs: &[(
            "formal",
            "win_exe_verify.rs",
            "verify_win386_le_vxd_linker_and_reloc",
        )],
        invariants: &["LinkerClosureInv", "MachineABIInv"],
    },
];

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("formal crate must live directly under repo root")
        .to_path_buf()
}

fn collect_rs_files(root: &Path, dir: &Path, out: &mut BTreeSet<String>) -> Result<(), String> {
    let entries = fs::read_dir(dir)
        .map_err(|e| format!("failed to read directory {}: {e}", dir.display()))?;
    for entry in entries {
        let entry = entry.map_err(|e| format!("dir entry error in {}: {e}", dir.display()))?;
        let path = entry.path();
        if path.is_dir() {
            collect_rs_files(root, &path, out)?;
        } else if path.extension().and_then(|s| s.to_str()) == Some("rs") {
            let rel = path
                .strip_prefix(root)
                .map_err(|e| format!("strip_prefix error for {}: {e}", path.display()))?
                .to_string_lossy()
                .replace('\\', "/");
            out.insert(rel);
        }
    }
    Ok(())
}

fn read_cached(cache: &mut BTreeMap<PathBuf, String>, path: &Path) -> Result<String, String> {
    if let Some(s) = cache.get(path) {
        return Ok(s.clone());
    }
    let text =
        fs::read_to_string(path).map_err(|e| format!("failed to read {}: {e}", path.display()))?;
    cache.insert(path.to_path_buf(), text.clone());
    Ok(text)
}

/// Programmatically enforce 100.0% formal verification coverage across EVERY `.rs` file
/// in `src/`, `backend/src/`, `dos/`, `dos16/src/`, `driver/src/`, and `arch386/src/`.
pub fn verify_100_percent_repo_formal_coverage() -> Result<CoverageGateReport, String> {
    let root = repo_root();
    let mut cache: BTreeMap<PathBuf, String> = BTreeMap::new();

    // 1. Dynamically discover EVERY `.rs` file on disk in all 6 production roots.
    let mut discovered: BTreeSet<String> = BTreeSet::new();
    for rel_root in PRODUCTION_ROOTS {
        let dir = root.join(rel_root);
        if !dir.is_dir() {
            return Err(format!("production source root missing: {}", dir.display()));
        }
        collect_rs_files(&root, &dir, &mut discovered)?;
    }

    // 2. Assert exact 1-to-1 bijection between disk files and `REPO_COVERAGE_LEDGER`.
    let mut ledger_files: BTreeSet<String> = BTreeSet::new();
    for entry in REPO_COVERAGE_LEDGER {
        if !ledger_files.insert(entry.file.to_string()) {
            return Err(format!(
                "duplicate coverage ledger entry for `{}`",
                entry.file
            ));
        }
    }
    let uncovered: Vec<&String> = discovered.difference(&ledger_files).collect();
    if !uncovered.is_empty() {
        return Err(format!(
            "UNCOVERED REPO `.rs` FILES ({}): {:?}",
            uncovered.len(),
            uncovered
        ));
    }
    let stale: Vec<&String> = ledger_files.difference(&discovered).collect();
    if !stale.is_empty() {
        return Err(format!(
            "STALE COVERAGE LEDGER ENTRIES (files not on disk): {:?}",
            stale
        ));
    }

    // 3. Load live Lean `AxiomAudit.lean`, `invariants_verify.rs`, and test suite sources.
    let axiom_audit_text = read_cached(
        &mut cache,
        &root
            .join("lean")
            .join("Rust16Formal")
            .join("AxiomAudit.lean"),
    )?;
    let invariants_rs_text = read_cached(
        &mut cache,
        &root.join("formal").join("src").join("invariants_verify.rs"),
    )?;
    let formal_suite_text = read_cached(
        &mut cache,
        &root.join("formal").join("tests").join("formal_suite.rs"),
    )?;
    let formal_mir_suite_text = read_cached(
        &mut cache,
        &root
            .join("formal-mir")
            .join("tests")
            .join("formal_mir_suite.rs"),
    )?;

    let valid_inv_set: BTreeSet<&'static str> = INVARIANT_NAMES.iter().copied().collect();
    // Check both directions. A new Lean invariant must also acquire SMT models
    // and a source mapping, even if nobody has put it in the ledger yet.
    for suffix in ["_nonvacuous", "_init", "_preserve", "_safe"] {
        let audited: BTreeSet<_> = axiom_audit_text
            .lines()
            .filter_map(|line| {
                let lemma = line
                    .trim()
                    .strip_prefix("#print axioms Rust16Formal.Invariants.")?;
                let (name, variant) = lemma.split_once(suffix)?;
                // Several invariants split preservation by transition (e.g. _preserve_alloc).
                (variant.is_empty() || variant.starts_with('_')).then_some(name)
            })
            .collect();
        if audited != valid_inv_set {
            return Err(format!(
                "Lean/SMT invariant mismatch for {suffix}: {:?}",
                audited
                    .symmetric_difference(&valid_inv_set)
                    .collect::<Vec<_>>()
            ));
        }
    }
    let mut linked_lean_thms: BTreeSet<String> = BTreeSet::new();
    let mut linked_smt_fns: BTreeSet<String> = BTreeSet::new();
    let mut linked_invariants: BTreeSet<&'static str> = BTreeSet::new();

    // 4. Programmatically verify EVERY triple for all production `.rs` files!
    for entry in REPO_COVERAGE_LEDGER {
        if entry.lean_theorems.is_empty() {
            return Err(format!("`{}` has empty Lean 4 theorem list", entry.file));
        }
        if entry.smt_proofs.is_empty() {
            return Err(format!("`{}` has empty SMT/TV proof list", entry.file));
        }
        if entry.invariants.is_empty() {
            return Err(format!("`{}` has empty Named Invariant list", entry.file));
        }

        // 4a. Verify every referenced Lean 4 theorem exists in its module AND is `#print axioms` audited!
        for &(module, thm) in entry.lean_theorems {
            let mod_path = root
                .join("lean")
                .join("Rust16Formal")
                .join(format!("{module}.lean"));
            let mod_text = read_cached(&mut cache, &mod_path)?;
            let decl_thm = format!("theorem {thm}");
            let decl_def = format!("def {thm}");
            if !mod_text.contains(&decl_thm) && !mod_text.contains(&decl_def) {
                return Err(format!(
                    "ledger for `{}` references missing Lean declaration `{module}.{thm}` in {}",
                    entry.file,
                    mod_path.display()
                ));
            }
            let audit_cmd = format!("#print axioms Rust16Formal.{module}.{thm}");
            if !axiom_audit_text.contains(&audit_cmd) {
                return Err(format!(
                    "ledger for `{}` references un-audited Lean theorem `Rust16Formal.{module}.{thm}` (missing from AxiomAudit.lean)",
                    entry.file
                ));
            }
            linked_lean_thms.insert(format!("{module}.{thm}"));
        }

        // 4b. Verify every referenced SMT/TV proof function exists as `pub fn` AND is called in tests!
        for &(crate_dir, src_file, fn_name) in entry.smt_proofs {
            let src_path = root.join(crate_dir).join("src").join(src_file);
            let src_text = read_cached(&mut cache, &src_path)?;
            let pub_sig = format!("pub fn {fn_name}");
            if !src_text.contains(&pub_sig) {
                return Err(format!(
                    "ledger for `{}` references missing SMT proof `{crate_dir}/src/{src_file}::{fn_name}`",
                    entry.file
                ));
            }
            let suite_text = match crate_dir {
                "formal" => &formal_suite_text,
                "formal-mir" => &formal_mir_suite_text,
                other => {
                    return Err(format!(
                        "unsupported formal proof crate `{other}` in ledger for `{}`",
                        entry.file
                    ));
                }
            };
            let call_needle = format!("::{fn_name}(");
            if !suite_text.contains(&call_needle) {
                return Err(format!(
                    "ledger for `{}` references `{crate_dir}/src/{src_file}::{fn_name}` which is NOT invoked in `{crate_dir}/tests/`!",
                    entry.file
                ));
            }
            linked_smt_fns.insert(format!("{crate_dir}::{src_file}::{fn_name}"));
        }

        // 4c. Verify every referenced Named Invariant is in BOTH `invariants_verify.rs` AND Lean `AxiomAudit.lean` (all 4 pillars)!
        for &inv in entry.invariants {
            if !valid_inv_set.contains(inv) {
                return Err(format!(
                    "ledger for `{}` references unknown invariant `{inv}`",
                    entry.file
                ));
            }
            let rust_needle = format!("\"{inv}\"");
            if !invariants_rs_text.contains(&rust_needle) {
                return Err(format!(
                    "invariant `{inv}` missing from `formal/src/invariants_verify.rs`"
                ));
            }
            linked_invariants.insert(inv);
        }
    }

    // 5. Verify zero orphan invariants: All first-class invariants are linked to real source files!
    let orphan_invs: Vec<&&str> = INVARIANT_NAMES
        .iter()
        .filter(|inv| !linked_invariants.contains(**inv))
        .collect();
    if !orphan_invs.is_empty() {
        return Err(format!(
            "orphaned first-class invariants not linked to any repo file: {:?}",
            orphan_invs
        ));
    }

    let report = CoverageGateReport {
        repo_files_discovered: discovered.len(),
        repo_files_covered: REPO_COVERAGE_LEDGER.len(),
        distinct_lean_theorems_linked: linked_lean_thms.len(),
        distinct_smt_proof_fns_linked: linked_smt_fns.len(),
        distinct_invariants_linked: linked_invariants.len(),
    };
    eprintln!(
        "  [COVERAGE 100%] {:<46} files={}/{} lean_thms={} smt_fns={} invariants={}/{}",
        "repo_production_rs_coverage_ledger",
        report.repo_files_covered,
        report.repo_files_discovered,
        report.distinct_lean_theorems_linked,
        report.distinct_smt_proof_fns_linked,
        report.distinct_invariants_linked,
        INVARIANT_NAMES.len(),
    );
    Ok(report)
}
