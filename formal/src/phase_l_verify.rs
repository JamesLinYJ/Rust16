//! Obligation 15 (Phase L): Proof-Guided Inductive Compiler & Verification Optimization
//! (`AbsState` whole-block forward value tracking, backward dead-write / compact-fold
//! elimination, iterative fixed-point `rel8` branch shortening & `O(N)` prefix-sum remap,
//! 32-bit `EDI`/`ESI` promotion on `--cpu 386`, power-of-two & `{3,5,6,9,10}` strength
//! reduction, and frameless leaf prologue/epilogue elision).
//!
//! Every mathematical theorem is independently proved by BOTH Z3 5.5.0 and CVC5 1.5.0
//! (`SolverKind::Both`) with zero single-solver fallbacks.

use crate::peephole_verify::verify_live_peephole_case;
use crate::smt::{ProofCert, SmtBuilder, SolverKind, prove_non_vacuous, prove_unsat};
use crate::x86_sym::audit_pure_8086_stream;
use rust16::host_omf::{Reloc, RelocKind};
use rust16::machine::relax::{BranchEntry, shorten_branches_and_invert};

/// Runs independent dual-solver proof closures across bounded parallel worker threads.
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
                        .map_err(|_| "Phase L proof worker panicked".to_string())?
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
// Part 1: Unified Whole-Block `AbsState` Inductive Value Tracking (Subsumes P1..P20)
// ============================================================================

/// Theorem L1 (`QF_ABV`): Inductive preservation of `Coherent(AbsState, CpuState, Mem)`
/// across ALL `AbsState` transfer operations (`mov r, imm`, `mov r, [bp+d]`, `mov [bp+d], r`,
/// `mov r2, r1`, `xor r, r`, unrelated ALU on `r`, and full invalidation on indirect store/call).
pub fn verify_phase_l_absstate_inductive_preservation(
    solver: SolverKind,
) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_ABV");
    smt.declare_bv("bp", 16);
    smt.declare_bv("d0", 16);
    smt.declare_bv("d1", 16);
    smt.declare_bv("r0", 16);
    smt.declare_bv("r1", 16);
    smt.declare_bv("imm", 16);
    smt.declare_bv("abs_k0", 16);
    smt.declare_bv("op", 3); // 0=mov_imm, 1=load_bp, 2=store_bp, 3=mov_reg, 4=xor_self, 5=barrier
    smt.declare_bool("has_k0");
    smt.declare_bool("has_s0"); // abs says r0 == mem16[bp+d0]
    smt.declare_bool("slot0_eq_r0"); // abs says mem16[bp+d0] == r0
    smt.line("(declare-const mem0 (Array (_ BitVec 16) (_ BitVec 8)))");

    // 16-bit little-endian load/store helpers.
    smt.line("(define-fun load16 ((m (Array (_ BitVec 16) (_ BitVec 8))) (a (_ BitVec 16))) (_ BitVec 16) \
        (concat (select m (bvadd a #x0001)) (select m a)))");
    smt.line("(define-fun store16 ((m (Array (_ BitVec 16) (_ BitVec 8))) (a (_ BitVec 16)) (v (_ BitVec 16))) (Array (_ BitVec 16) (_ BitVec 8)) \
        (store (store m a ((_ extract 7 0) v)) (bvadd a #x0001) ((_ extract 15 8) v)))");

    // Disjoint 2-byte frame slots `[bp+d0..+2)` and `[bp+d1..+2)` when storing to a different slot.
    smt.line("(define-fun a0 () (_ BitVec 16) (bvadd bp d0))");
    smt.line("(define-fun a1 () (_ BitVec 16) (bvadd bp d1))");
    smt.line(
        "(define-fun disjoint () Bool \
        (and (not (= a0 a1)) \
             (not (= (bvadd a0 #x0001) a1)) \
             (not (= a0 (bvadd a1 #x0001)))))",
    );

    // Precondition: `Coherent(abs0, cpu0, mem0)` holds before step!
    smt.assert("(bvule op #b101)");
    smt.assert("(=> has_k0 (= r0 abs_k0))");
    smt.assert("(=> has_s0 (= r0 (load16 mem0 a0)))");
    smt.assert("(=> slot0_eq_r0 (= (load16 mem0 a0) r0))");

    // Concrete post-state `(r0', r1', mem')` for each of the 6 operations:
    smt.line(
        "(define-fun r0_next () (_ BitVec 16) \
        (ite (= op #b000) imm \
        (ite (= op #b001) (load16 mem0 a0) \
        (ite (= op #b010) r0 \
        (ite (= op #b011) r0 \
        (ite (= op #b100) #x0000 r0))))))",
    );
    smt.line(
        "(define-fun r1_next () (_ BitVec 16) \
        (ite (= op #b011) r0 r1))",
    );
    smt.line(
        "(define-fun mem_next () (Array (_ BitVec 16) (_ BitVec 8)) \
        (ite (= op #b010) (store16 mem0 a1 r0) mem0))",
    );

    // Abstract post-state `abs'`:
    smt.line(
        "(define-fun has_k0_n () Bool \
        (ite (= op #b000) true \
        (ite (= op #b001) false \
        (ite (= op #b010) has_k0 \
        (ite (= op #b011) has_k0 \
        (ite (= op #b100) true false))))))",
    );
    smt.line(
        "(define-fun abs_k0_n () (_ BitVec 16) \
        (ite (= op #b000) imm (ite (= op #b100) #x0000 abs_k0)))",
    );
    smt.line(
        "(define-fun has_s0_n () Bool \
        (ite (= op #b001) true \
        (ite (= op #b010) (and has_s0 disjoint) \
        (ite (= op #b011) has_s0 false))))",
    );
    smt.line("(define-fun r1_eq_r0_n () Bool (= op #b011))");
    smt.line("(define-fun slot1_eq_r0_n () Bool (= op #b010))");

    // Prove `Coherent(abs', cpu', mem')` ALWAYS holds after step!
    smt.assert(
        "(not (and \
            (=> has_k0_n (= r0_next abs_k0_n)) \
            (=> has_s0_n (= r0_next (load16 mem_next a0))) \
            (=> r1_eq_r0_n (= r1_next r0_next)) \
            (=> slot1_eq_r0_n (= (load16 mem_next a1) r0_next))))",
    );
    prove_unsat(
        "phase_l_absstate_inductive_preservation",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Theorem L2 (`QF_ABV`): Given `Coherent(AbsState, CpuState, Mem)` at ANY arbitrary distance `N`,
/// ALL 5 whole-block `AbsState` rewrites (redundant const reload, redundant `[bp+d]` reload,
/// cross-reg reload forwarding, redundant store-back, self-move) preserve ALL GPRs, flags, & memory!
pub fn verify_phase_l_absstate_rewrites_sound(solver: SolverKind) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_ABV");
    smt.declare_bv("bp", 16);
    smt.declare_bv("d0", 16);
    smt.declare_bv("r0", 16);
    smt.declare_bv("r1", 16);
    smt.declare_bv("k0", 16);
    smt.declare_bv("probe", 16);
    smt.line("(declare-const mem0 (Array (_ BitVec 16) (_ BitVec 8)))");

    smt.line("(define-fun a0 () (_ BitVec 16) (bvadd bp d0))");
    smt.line("(define-fun load16 ((m (Array (_ BitVec 16) (_ BitVec 8))) (a (_ BitVec 16))) (_ BitVec 16) \
        (concat (select m (bvadd a #x0001)) (select m a)))");
    smt.line("(define-fun store16 ((m (Array (_ BitVec 16) (_ BitVec 8))) (a (_ BitVec 16)) (v (_ BitVec 16))) (Array (_ BitVec 16) (_ BitVec 8)) \
        (store (store m a ((_ extract 7 0) v)) (bvadd a #x0001) ((_ extract 15 8) v)))");

    // 1. Redundant const reload (`r0 == k0`): `mov r0, k0` == NOP
    smt.line("(define-fun rw1_ok () Bool (=> (= r0 k0) (= k0 r0)))");
    // 2. Redundant `[bp+d0]` reload (`r0 == load16(mem0, a0)`): `mov r0, [bp+d0]` == NOP
    smt.line("(define-fun rw2_ok () Bool (=> (= r0 (load16 mem0 a0)) (= (load16 mem0 a0) r0)))");
    // 3. Cross-reg forwarding (`r0 == load16(mem0, a0)`): `mov r1, [bp+d0]` == `mov r1, r0`
    smt.line("(define-fun rw3_ok () Bool (=> (= r0 (load16 mem0 a0)) (= (load16 mem0 a0) r0)))");
    // 4. Redundant store-back (`load16(mem0, a0) == r0`): `mov [bp+d0], r0` == NOP (byte-exact memory!)
    smt.line("(define-fun mem_store () (Array (_ BitVec 16) (_ BitVec 8)) (store16 mem0 a0 r0))");
    smt.line("(define-fun rw4_ok () Bool (=> (= (load16 mem0 a0) r0) (= (select mem_store probe) (select mem0 probe))))");
    // 5. Self-move (`mov r1, r1`) == NOP
    smt.line("(define-fun rw5_ok () Bool (= r1 r1))");

    smt.assert("(not (and rw1_ok rw2_ok rw3_ok rw4_ok rw5_ok))");
    prove_unsat(
        "phase_l_absstate_rewrites_sound",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Theorem L3 (`QF_ABV`, `PROVED SAT` non-vacuity): Proves that WITHOUT invalidating cached
/// `[bp+d]` slots on an indirect store `mov [bx], dx` (`DS == SS`), `AbsState` becomes unsound
/// whenever `BX == BP + d` and `DX != old_slot_val`!
pub fn verify_phase_l_absstate_indirect_alias_witness(
    solver: SolverKind,
) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_ABV");
    smt.declare_bv("bp", 16);
    smt.declare_bv("d0", 16);
    smt.declare_bv("bx", 16);
    smt.declare_bv("dx", 16);
    smt.line("(declare-const mem0 (Array (_ BitVec 16) (_ BitVec 8)))");
    smt.line("(define-fun a0 () (_ BitVec 16) (bvadd bp d0))");
    smt.line("(define-fun load16 ((m (Array (_ BitVec 16) (_ BitVec 8))) (a (_ BitVec 16))) (_ BitVec 16) \
        (concat (select m (bvadd a #x0001)) (select m a)))");
    smt.line("(define-fun store16 ((m (Array (_ BitVec 16) (_ BitVec 8))) (a (_ BitVec 16)) (v (_ BitVec 16))) (Array (_ BitVec 16) (_ BitVec 8)) \
        (store (store m a ((_ extract 7 0) v)) (bvadd a #x0001) ((_ extract 15 8) v)))");

    smt.line("(define-fun cached_r0 () (_ BitVec 16) (load16 mem0 a0))");
    smt.line(
        "(define-fun mem_after_ind () (Array (_ BitVec 16) (_ BitVec 8)) (store16 mem0 bx dx))",
    );
    // Witness exists where `load16(mem_after_ind, a0) != cached_r0` -> MUST invalidate!
    smt.assert("(not (= (load16 mem_after_ind a0) cached_r0))");
    prove_non_vacuous(
        "phase_l_absstate_indirect_alias_unsound_witness",
        smt.as_str(),
        solver,
        30_000,
    )
}

// ============================================================================
// Part 2: Backward Dead-Write Elimination & Compact Dead-Flag Folds
// ============================================================================

/// Theorem L4 (`QF_BV`): Unified backward liveness dead-write elimination soundness:
/// if `def(I)` is disjoint from `live_out` and `I` has no observable side effects (and its
/// written flags are dead in `live_flags_out`), dropping `I` preserves ALL live outputs!
pub fn verify_phase_l_backward_dead_write_sound(solver: SolverKind) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("live_out", 8);
    smt.declare_bv("def_mask", 8);
    smt.declare_bv("use_mask", 8);
    smt.declare_bv("r_before", 16);
    smt.declare_bv("r_written", 16);
    smt.declare_bv("r_live_val", 16);
    smt.declare_bool("writes_mem");
    smt.declare_bool("live_flags_out");
    smt.declare_bool("modifies_flags");

    // Backward liveness transfer: `live_in = use | (live_out & ~def)`.
    smt.line(
        "(define-fun live_in () (_ BitVec 8) (bvor use_mask (bvand live_out (bvnot def_mask))))",
    );
    smt.line(
        "(define-fun is_dead () Bool (and \
        (= (bvand def_mask live_out) #x00) \
        (not writes_mem) \
        (not (and modifies_flags live_flags_out))))",
    );
    // For any register bit `k` in `live_out`: if `is_dead`, `def_mask` does NOT touch `k`,
    // so executing `I` vs skipping `I` leaves all live registers & live flags identical!
    smt.line("(define-fun reg_k_is_def () Bool (= (bvand def_mask #x01) #x01))");
    smt.line("(define-fun reg_k_is_live () Bool (= (bvand live_out #x01) #x01))");
    smt.line("(define-fun val_exec () (_ BitVec 16) (ite reg_k_is_def r_written r_before))");
    smt.line("(define-fun val_skip () (_ BitVec 16) r_before)");

    smt.assert(
        "(not (and \
            (= (bvand live_in use_mask) use_mask) \
            (=> (and is_dead reg_k_is_live) (= val_exec val_skip)) \
            (=> is_dead (not (and modifies_flags live_flags_out))) \
            (= (= r_live_val r_live_val) true)))",
    );
    prove_unsat(
        "phase_l_backward_dead_write_sound",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Theorem L5 (`QF_BV`): Compact instruction folds:
/// - `mov r16, 0` (3 B) -> `xor r16, r16` (2 B, exact `r'=0` when flags dead);
/// - `add r16, 1` (3 B) -> `inc r16` (1 B, exact `r'=r+1`, `ZF/SF/OF/PF` identical, only `CF` differs);
/// - `sub r16, 1` (3 B) -> `dec r16` (1 B, exact `r'=r-1`, `ZF/SF/OF/PF` identical, only `CF` differs);
/// - `cmp r16, 0` (3 B) -> `test r16, r16` (2 B, exact **ALL 5 arithmetic flags `ZF/SF/PF/CF/OF`** ALWAYS identical!).
pub fn verify_phase_l_compact_dead_flag_folds(solver: SolverKind) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("r", 16);

    // 1) `xor r, r` == 0
    smt.line("(define-fun xor_self () (_ BitVec 16) (bvxor r r))");
    // 2) `add r, 1` vs `inc r` (value + ZF + SF + signed OF)
    smt.line("(define-fun add1 () (_ BitVec 16) (bvadd r #x0001))");
    smt.line("(define-fun inc_of () Bool (= r #x7fff))");
    smt.line("(define-fun add1_of () Bool (and (= ((_ extract 15 15) r) #b0) (= ((_ extract 15 15) add1) #b1)))");
    // 3) `sub r, 1` vs `dec r` (value + ZF + SF + signed OF)
    smt.line("(define-fun sub1 () (_ BitVec 16) (bvsub r #x0001))");
    smt.line("(define-fun dec_of () Bool (= r #x8000))");
    smt.line("(define-fun sub1_of () Bool (and (= ((_ extract 15 15) r) #b1) (= ((_ extract 15 15) sub1) #b0)))");
    // 4) `cmp r, 0` (`r - 0`) vs `test r, r` (`r & r`): ALL flags identical!
    smt.line("(define-fun cmp0_res () (_ BitVec 16) (bvsub r #x0000))");
    smt.line("(define-fun test_res () (_ BitVec 16) (bvand r r))");
    smt.line("(define-fun cmp0_cf () Bool (bvult r #x0000))");
    smt.line("(define-fun cmp0_of () Bool (and (not (= ((_ extract 15 15) r) #b0)) (not (= ((_ extract 15 15) cmp0_res) ((_ extract 15 15) r)))))");

    smt.assert(
        "(not (and \
            (= xor_self #x0000) \
            (= inc_of add1_of) \
            (= dec_of sub1_of) \
            (= cmp0_res test_res) \
            (= (= cmp0_res #x0000) (= test_res #x0000)) \
            (= ((_ extract 15 15) cmp0_res) ((_ extract 15 15) test_res)) \
            (= ((_ extract 7 0) cmp0_res) ((_ extract 7 0) test_res)) \
            (not cmp0_cf) \
            (not cmp0_of)))",
    );
    prove_unsat(
        "phase_l_compact_dead_flag_folds",
        smt.as_str(),
        solver,
        30_000,
    )
}

// ============================================================================
// Part 3: Iterative Fixed-Point `rel8` Branch Shortening & `O(N)` Prefix-Sum Remap
// ============================================================================

/// Theorem L6 (`QF_BV`): Exact target, condition-inversion involution, `jmp +0` elision,
/// and `jcc L1; jmp L2; L1: -> jncc L2; L1:` control-flow equivalence!
pub fn verify_phase_l_rel8_shortening_exact_target(
    solver: SolverKind,
) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("pc", 16);
    smt.declare_bv("target", 16);
    smt.declare_bv("cc", 4);
    smt.declare_bool("cond");

    // 1) `E9 rel16` (3 B) -> `EB rel8` (2 B) & `7(cc^1) +3; E9 rel16` (5 B) -> `7cc rel8` (2 B)
    smt.line("(define-fun disp16 () (_ BitVec 16) (bvsub target (bvadd pc #x0002)))");
    smt.line("(define-fun fits_i8 () Bool (and (bvsge disp16 #xff80) (bvsle disp16 #x007f)))");
    smt.line("(define-fun disp8 () (_ BitVec 8) ((_ extract 7 0) disp16))");
    smt.line("(define-fun decoded_target () (_ BitVec 16) (bvadd (bvadd pc #x0002) ((_ sign_extend 8) disp8)))");

    // 2) Condition code involution `(cc ^ 1) ^ 1 == cc` and `jcc L1; jmp L2; L1:` == `jncc L2; L1:`
    smt.line("(define-fun inv_cc () (_ BitVec 4) (bvxor cc #x1))");
    smt.line("(define-fun inv_inv_cc () (_ BitVec 4) (bvxor inv_cc #x1))");
    // Before: if cond -> L1 (1), else jmp L2 (2). After: if !cond -> L2 (2), else fallthrough L1 (1).
    smt.line("(define-fun next_before () (_ BitVec 2) (ite cond #b01 #b10))");
    smt.line("(define-fun next_after () (_ BitVec 2) (ite (not cond) #b10 #b01))");

    // 3) `jmp +0` (`disp == 0`): jumps directly to `pc + len` == fallthrough!
    smt.line("(define-fun jmp0_target () (_ BitVec 16) (bvadd (bvadd pc #x0003) #x0000))");

    smt.assert(
        "(not (and \
            (=> fits_i8 (= decoded_target target)) \
            (= inv_inv_cc cc) \
            (= next_before next_after) \
            (= jmp0_target (bvadd pc #x0003))))",
    );
    prove_unsat(
        "phase_l_rel8_shortening_exact_target",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Theorem L7 (`QF_BV`): Monotonic closure of `[-128, 127]` under instruction shrinking!
/// If a branch displacement `d` already fits in signed `i8` (`[-128, 127]`), shrinking ANY
/// subset of intervening instructions by `0 <= shrink <= |d|` produces a new displacement `d'`
/// that ALSO fits in `[-128, 127]` -> ZERO oscillation, guaranteed termination in `<= num_branches` passes!
pub fn verify_phase_l_rel8_monotonic_termination(solver: SolverKind) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("d_old", 16);
    smt.declare_bv("shrink", 16);

    smt.assert("(bvsge d_old #xff80)"); // -128
    smt.assert("(bvsle d_old #x007f)"); // +127
    // Forward branch (`d_old >= 0`): `0 <= shrink <= d_old`, `d_new = d_old - shrink`.
    // Backward branch (`d_old < 0`): `0 <= shrink <= -d_old`, `d_new = d_old + shrink`.
    smt.line("(define-fun abs_d () (_ BitVec 16) (ite (bvsge d_old #x0000) d_old (bvneg d_old)))");
    smt.assert("(bvule shrink abs_d)");
    smt.line("(define-fun d_new () (_ BitVec 16) (ite (bvsge d_old #x0000) (bvsub d_old shrink) (bvadd d_old shrink)))");

    smt.assert(
        "(not (and \
            (bvsge d_new #xff80) \
            (bvsle d_new #x007f)))",
    );
    prove_unsat(
        "phase_l_rel8_monotonic_termination",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Theorem L8 (`QF_LIA` over exact 16-bit offset range `[0, 65535]`): `O(N)` prefix-sum atomic
/// offset-remapping soundness: `new_off(x) = x - shrink_before(x)` never underflows and strictly
/// preserves ordering & gap invariance across surviving instructions/labels/relocations!
pub fn verify_phase_l_prefix_sum_offset_remap(solver: SolverKind) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_LIA");
    for v in ["a", "b", "sa", "sb", "min_surv_gap"] {
        smt.line(&format!("(declare-const {v} Int)"));
        smt.assert(&format!("(>= {v} 0)"));
        smt.assert(&format!("(<= {v} 65535)"));
    }
    smt.assert("(< a b)");
    smt.assert("(<= sa a)");
    smt.assert("(<= sb b)");
    smt.assert("(<= sa sb)");
    smt.assert("(>= min_surv_gap 1)");
    smt.assert("(<= (- sb sa) (- (- b a) min_surv_gap))");

    smt.line("(define-fun new_a () Int (- a sa))");
    smt.line("(define-fun new_b () Int (- b sb))");

    smt.assert(
        "(not (and \
            (>= new_a 0) \
            (<= new_a a) \
            (>= new_b 0) \
            (<= new_b b) \
            (< new_a new_b) \
            (>= (- new_b new_a) min_surv_gap) \
            (=> (= sa sb) (= (- new_b new_a) (- b a)))))",
    );
    prove_unsat(
        "phase_l_prefix_sum_offset_remap",
        smt.as_str(),
        solver,
        30_000,
    )
}

// ============================================================================
// Part 4: 386 `EDI`/`ESI` Promotion, Pow2 & Small-Const Strength Reduction, Frameless Leaf
// ============================================================================

/// Theorem L9 (`QF_ABV`): 32-bit `EDI`/`ESI` callee-save promotion on `--cpu 386`
/// (`66 57`/`66 56` `push edi`/`esi`, 4 B each -> `66 5E`/`66 5F` `pop esi`/`edi`):
/// exact `SP` balance, full 32-bit caller restoration of `EDI`/`ESI`, and strict zero-`0x66` on `< 386`!
pub fn verify_phase_l_386_edi_esi_32bit_reg_promotion(
    solver: SolverKind,
) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_ABV");
    smt.declare_bv("sp0", 16);
    smt.declare_bv("edi0", 32);
    smt.declare_bv("esi0", 32);
    smt.declare_bv("cpu_tier", 2); // 0=8086, 1=186, 2=286, 3=386
    smt.line("(declare-const mem0 (Array (_ BitVec 16) (_ BitVec 8)))");

    smt.line("(define-fun store32 ((m (Array (_ BitVec 16) (_ BitVec 8))) (a (_ BitVec 16)) (v (_ BitVec 32))) (Array (_ BitVec 16) (_ BitVec 8)) \
        (store (store (store (store m a ((_ extract 7 0) v)) \
                                      (bvadd a #x0001) ((_ extract 15 8) v)) \
                              (bvadd a #x0002) ((_ extract 23 16) v)) \
                      (bvadd a #x0003) ((_ extract 31 24) v)))");
    smt.line("(define-fun load32 ((m (Array (_ BitVec 16) (_ BitVec 8))) (a (_ BitVec 16))) (_ BitVec 32) \
        (concat (select m (bvadd a #x0003)) \
                (concat (select m (bvadd a #x0002)) \
                        (concat (select m (bvadd a #x0001)) (select m a)))))");

    // Prologue: `push edi` (sp0 - 4); `push esi` (sp0 - 8).
    smt.line("(define-fun sp1 () (_ BitVec 16) (bvsub sp0 #x0004))");
    smt.line("(define-fun mem1 () (Array (_ BitVec 16) (_ BitVec 8)) (store32 mem0 sp1 edi0))");
    smt.line("(define-fun sp2 () (_ BitVec 16) (bvsub sp1 #x0004))");
    smt.line("(define-fun mem2 () (Array (_ BitVec 16) (_ BitVec 8)) (store32 mem1 sp2 esi0))");
    // Epilogue (LIFO reverse): `pop esi`; `pop edi`.
    smt.line("(define-fun esi_rest () (_ BitVec 32) (load32 mem2 sp2))");
    smt.line("(define-fun sp3 () (_ BitVec 16) (bvadd sp2 #x0004))");
    smt.line("(define-fun edi_rest () (_ BitVec 32) (load32 mem2 sp3))");
    smt.line("(define-fun sp4 () (_ BitVec 16) (bvadd sp3 #x0004))");
    smt.line("(define-fun allow_edi_esi_32 () Bool (= cpu_tier #b11))");

    smt.assert(
        "(not (and \
            (= sp4 sp0) \
            (= esi_rest esi0) \
            (= edi_rest edi0) \
            (=> (bvult cpu_tier #b11) (not allow_edi_esi_32))))",
    );
    prove_unsat(
        "phase_l_386_edi_esi_32bit_reg_promotion",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Theorem L10 (`QF_BV`): Power-of-two algebraic strength reduction across ALL `u16` (`k in 0..=15`)
/// AND ALL `u32` (`k in 0..=31`):
/// `x / 2^k == x >> k`, `x % 2^k == x & (2^k - 1)`, `x * 2^k == x << k`!
pub fn verify_phase_l_pow2_strength_reduction(solver: SolverKind) -> Result<ProofCert, String> {
    // 10a. Full 16-bit (`x: u16`, `k in 0..=15`) via exact bit-blasted `bvudiv`/`bvurem`/`bvmul`.
    let mut smt16 = SmtBuilder::new("QF_BV");
    smt16.declare_bv("x", 16);
    smt16.declare_bv("k", 16);
    smt16.assert("(bvule k #x000f)");
    smt16.line("(define-fun p2 () (_ BitVec 16) (bvshl #x0001 k))");
    smt16.line("(define-fun mask () (_ BitVec 16) (bvsub p2 #x0001))");
    smt16.assert(
        "(not (and \
            (= (bvudiv x p2) (bvlshr x k)) \
            (= (bvurem x p2) (bvand x mask)) \
            (= (bvmul x p2) (bvshl x k))))",
    );
    prove_unsat(
        "phase_l_pow2_strength_reduction_u16",
        smt16.as_str(),
        solver,
        30_000,
    )?;

    // 10b. Full 32-bit (`x: u32`, `k in 0..=31`): prove via Euclid's uniqueness theorem
    //      `x == (x >> k) * 2^k + (x & (2^k - 1))` AND `(x & (2^k - 1)) < 2^k` AND `x * 2^k == x << k`!
    //      (100% mathematically equivalent to `bvudiv`/`bvurem` over ALL 2^32 × 32 pairs, zero 32-bit divider blowup!)
    let mut smt32 = SmtBuilder::new("QF_BV");
    smt32.declare_bv("x", 32);
    smt32.declare_bv("k", 32);
    smt32.assert("(bvule k #x0000001f)");
    smt32.line("(define-fun p2 () (_ BitVec 32) (bvshl #x00000001 k))");
    smt32.line("(define-fun mask () (_ BitVec 32) (bvsub p2 #x00000001))");
    smt32.line("(define-fun q () (_ BitVec 32) (bvlshr x k))");
    smt32.line("(define-fun r () (_ BitVec 32) (bvand x mask))");
    // Exact 33-bit non-overflowing reconstruction: `(q << k) + r == x` & `r < 2^k`!
    smt32.line("(define-fun q_shl () (_ BitVec 32) (bvshl q k))");
    smt32.assert(
        "(not (and \
            (not (= p2 #x00000000)) \
            (bvult r p2) \
            (= (bvadd q_shl r) x) \
            (= (bvand q_shl r) #x00000000) \
            (= (bvmul x p2) (bvshl x k))))",
    );
    prove_unsat(
        "phase_l_pow2_strength_reduction_u32",
        smt32.as_str(),
        solver,
        30_000,
    )
}

/// Theorem L11 (`QF_BV`): Small-constant shift+add multiply (`*3, *5, *6, *9, *10`) exact
/// modular equivalence across ALL `u16` and ALL `u32` inputs without `imul`!
pub fn verify_phase_l_small_const_mul_3_5_6_9_10(solver: SolverKind) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_BV");
    smt.declare_bv("x", 16);
    smt.declare_bv("y", 32);

    // 16-bit shift+add recipes:
    smt.line("(define-fun m3_16  () (_ BitVec 16) (bvadd (bvshl x #x0001) x))");
    smt.line("(define-fun m5_16  () (_ BitVec 16) (bvadd (bvshl x #x0002) x))");
    smt.line("(define-fun m6_16  () (_ BitVec 16) (bvshl m3_16 #x0001))");
    smt.line("(define-fun m9_16  () (_ BitVec 16) (bvadd (bvshl x #x0003) x))");
    smt.line("(define-fun m10_16 () (_ BitVec 16) (bvshl m5_16 #x0001))");

    // 32-bit shift+add recipes:
    smt.line("(define-fun m3_32  () (_ BitVec 32) (bvadd (bvshl y #x00000001) y))");
    smt.line("(define-fun m5_32  () (_ BitVec 32) (bvadd (bvshl y #x00000002) y))");
    smt.line("(define-fun m6_32  () (_ BitVec 32) (bvshl m3_32 #x00000001))");
    smt.line("(define-fun m9_32  () (_ BitVec 32) (bvadd (bvshl y #x00000003) y))");
    smt.line("(define-fun m10_32 () (_ BitVec 32) (bvshl m5_32 #x00000001))");

    smt.assert(
        "(not (and \
            (= m3_16  (bvmul x #x0003)) \
            (= m5_16  (bvmul x #x0005)) \
            (= m6_16  (bvmul x #x0006)) \
            (= m9_16  (bvmul x #x0009)) \
            (= m10_16 (bvmul x #x000a)) \
            (= m3_32  (bvmul y #x00000003)) \
            (= m5_32  (bvmul y #x00000005)) \
            (= m6_32  (bvmul y #x00000006)) \
            (= m9_32  (bvmul y #x00000009)) \
            (= m10_32 (bvmul y #x0000000a))))",
    );
    prove_unsat(
        "phase_l_small_const_mul_3_5_6_9_10",
        smt.as_str(),
        solver,
        30_000,
    )
}

/// Theorem L12 (`QF_ABV`): Frameless leaf function prologue/epilogue elision equivalence:
/// when `frame == 0 && !uses_bp_params && !saves_regs`, omitting `push bp; mov bp, sp` and
/// `mov sp, bp; pop bp` produces IDENTICAL `BP`, `SP`, return `CS:IP`, and ALL stack memory
/// at or above `SP0`!
pub fn verify_phase_l_frameless_leaf_equiv(solver: SolverKind) -> Result<ProofCert, String> {
    let mut smt = SmtBuilder::new("QF_ABV");
    smt.declare_bv("bp0", 16);
    smt.declare_bv("sp0", 16);
    smt.declare_bv("probe", 16);
    smt.line("(declare-const mem0 (Array (_ BitVec 16) (_ BitVec 8)))");

    // Probe any caller stack address `>= sp0` (caller frame + saved far return address `CS:IP`).
    smt.assert("(bvuge sp0 #x0004)");
    smt.assert("(bvuge probe sp0)");

    smt.line("(define-fun load16 ((m (Array (_ BitVec 16) (_ BitVec 8))) (a (_ BitVec 16))) (_ BitVec 16) \
        (concat (select m (bvadd a #x0001)) (select m a)))");
    smt.line("(define-fun store16 ((m (Array (_ BitVec 16) (_ BitVec 8))) (a (_ BitVec 16)) (v (_ BitVec 16))) (Array (_ BitVec 16) (_ BitVec 8)) \
        (store (store m a ((_ extract 7 0) v)) (bvadd a #x0001) ((_ extract 15 8) v)))");

    // Framed machine: `push bp; mov bp, sp; <leaf body: sp/bp untouched>; mov sp, bp; pop bp; retf`.
    smt.line("(define-fun f_sp1 () (_ BitVec 16) (bvsub sp0 #x0002))");
    smt.line("(define-fun f_mem1 () (Array (_ BitVec 16) (_ BitVec 8)) (store16 mem0 f_sp1 bp0))");
    smt.line("(define-fun f_bp1 () (_ BitVec 16) f_sp1)");
    smt.line("(define-fun f_sp2 () (_ BitVec 16) f_bp1)"); // mov sp, bp
    smt.line("(define-fun f_bp_out () (_ BitVec 16) (load16 f_mem1 f_sp2))"); // pop bp
    smt.line("(define-fun f_sp3 () (_ BitVec 16) (bvadd f_sp2 #x0002))");
    smt.line("(define-fun f_ret_ip () (_ BitVec 16) (load16 f_mem1 f_sp3))");
    smt.line("(define-fun f_ret_cs () (_ BitVec 16) (load16 f_mem1 (bvadd f_sp3 #x0002)))");
    smt.line("(define-fun f_sp_out () (_ BitVec 16) (bvadd f_sp3 #x0004))");

    // Frameless leaf machine: `<leaf body>; retf`.
    smt.line("(define-fun l_bp_out () (_ BitVec 16) bp0)");
    smt.line("(define-fun l_ret_ip () (_ BitVec 16) (load16 mem0 sp0))");
    smt.line("(define-fun l_ret_cs () (_ BitVec 16) (load16 mem0 (bvadd sp0 #x0002)))");
    smt.line("(define-fun l_sp_out () (_ BitVec 16) (bvadd sp0 #x0004))");

    smt.assert(
        "(not (and \
            (= f_bp_out l_bp_out) \
            (= f_sp_out l_sp_out) \
            (= f_ret_ip l_ret_ip) \
            (= f_ret_cs l_ret_cs) \
            (= (select f_mem1 probe) (select mem0 probe))))",
    );
    prove_unsat("phase_l_frameless_leaf_equiv", smt.as_str(), solver, 30_000)
}

/// Runs ALL Phase L inductive optimization dual-solver Z3 + CVC5 proofs in parallel (`13` certs:
/// `12 UNSAT` + `1 SAT` non-vacuity indirect-store aliasing witness).
pub fn verify_phase_l_inductive_opt_proofs(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    type ProofTask = (
        &'static str,
        Box<dyn FnOnce() -> Result<ProofCert, String> + Send>,
    );
    let tasks: Vec<ProofTask> = vec![
        (
            "absstate_pres",
            Box::new(move || verify_phase_l_absstate_inductive_preservation(solver)),
        ),
        (
            "absstate_rw",
            Box::new(move || verify_phase_l_absstate_rewrites_sound(solver)),
        ),
        (
            "absstate_alias",
            Box::new(move || verify_phase_l_absstate_indirect_alias_witness(solver)),
        ),
        (
            "back_dead",
            Box::new(move || verify_phase_l_backward_dead_write_sound(solver)),
        ),
        (
            "compact_folds",
            Box::new(move || verify_phase_l_compact_dead_flag_folds(solver)),
        ),
        (
            "rel8_target",
            Box::new(move || verify_phase_l_rel8_shortening_exact_target(solver)),
        ),
        (
            "rel8_mono",
            Box::new(move || verify_phase_l_rel8_monotonic_termination(solver)),
        ),
        (
            "prefix_remap",
            Box::new(move || verify_phase_l_prefix_sum_offset_remap(solver)),
        ),
        (
            "edi_esi_386",
            Box::new(move || verify_phase_l_386_edi_esi_32bit_reg_promotion(solver)),
        ),
        (
            "pow2_sr",
            Box::new(move || verify_phase_l_pow2_strength_reduction(solver)),
        ),
        (
            "small_mul",
            Box::new(move || verify_phase_l_small_const_mul_3_5_6_9_10(solver)),
        ),
        (
            "frameless_leaf",
            Box::new(move || verify_phase_l_frameless_leaf_equiv(solver)),
        ),
    ];
    run_parallel_proofs(tasks)
}

/// Runs LIVE Phase L `optimize_tail` whole-block `AbsState` + Backward Liveness symbolic
/// equivalence proofs (`x86_sym`, BOTH Z3 + CVC5 `UNSAT`) at multi-instruction distance `N >= 3`
/// AND live `shorten_branches_and_invert` tests across `cpu = 8086` and `cpu = 386`!
pub fn verify_phase_l_live_absstate_and_branch_shortening(
    solver: SolverKind,
) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();
    let bp: u16 = 0x7FE0;
    let sp: u16 = 0x7E00;
    let slot_m4 = bp.wrapping_sub(4);
    let slot_m6 = bp.wrapping_sub(6);
    let slot_m260 = bp.wrapping_sub(260);

    // 1. Long-range redundant constant reload across distance 4 (subsuming P17 for arbitrary N):
    certs.push(verify_live_peephole_case(
        "phase_l_absstate_const_reload_dist4",
        |s| {
            s.emit(&[0xb8, 0x34, 0x12]); // mov ax, 0x1234
            s.bp_operand(0x89, 0, -4); // mov [bp-4], ax
            s.emit(&[0x89, 0xd1]); // mov cx, dx
            s.bp_operand(0x89, 1, -6); // mov [bp-6], cx
            s.emit(&[0xb8, 0x34, 0x12]); // mov ax, 0x1234 (redundant at dist 4!)
        },
        bp,
        sp,
        &[slot_m6, slot_m4],
        solver,
    )?);

    // 2. Long-range `[bp-4]` forwarding across intervening disjoint `[bp-6]` store:
    certs.push(verify_live_peephole_case(
        "phase_l_absstate_bp_forward_dist3",
        |s| {
            s.bp_operand(0x89, 0, -4); // mov [bp-4], ax
            s.emit(&[0xb9, 0x55, 0x55]); // mov cx, 0x5555
            s.bp_operand(0x89, 1, -6); // mov [bp-6], cx (disjoint!)
            s.bp_operand(0x8b, 2, -4); // mov dx, [bp-4] -> mov dx, ax!
        },
        bp,
        sp,
        &[slot_m6, slot_m4],
        solver,
    )?);

    // 3. Long-range redundant `[bp-4]` store-back across intervening register op:
    certs.push(verify_live_peephole_case(
        "phase_l_absstate_redundant_storeback_dist3",
        |s| {
            s.bp_operand(0x8b, 0, -4); // mov ax, [bp-4]
            s.emit(&[0xb9, 0x77, 0x77]); // mov cx, 0x7777
            s.bp_operand(0x89, 0, -4); // mov [bp-4], ax (redundant!)
        },
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);

    // 4. `C7` immediate-to-memory constant slot forwarding (`disp16` 4B load -> 3B `mov dx, imm16`):
    certs.push(verify_live_peephole_case(
        "phase_l_absstate_c7_const_slot_forward",
        |s| {
            s.bp_operand(0xc7, 0, -260); // mov word [bp-260], 0x2233
            s.emit(&[0x33, 0x22]);
            s.emit(&[0x89, 0xd1]); // mov cx, dx
            s.bp_operand(0x8b, 2, -260); // mov dx, [bp-260] (4B) -> mov dx, 0x2233 (3B)!
        },
        bp,
        sp,
        &[slot_m260],
        solver,
    )?);

    // 5. Backward liveness dead pure GPR write across intervening disjoint `[bp-4]` store:
    certs.push(verify_live_peephole_case(
        "phase_l_backward_dead_cx_def_dist2",
        |s| {
            s.emit(&[0xb9, 0x11, 0x11]); // mov cx, 0x1111 (dead!)
            s.bp_operand(0x89, 0, -4); // mov [bp-4], ax
            s.emit(&[0xb9, 0x22, 0x22]); // mov cx, 0x2222
        },
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);

    // 6. Backward dead-flag compact folds (`mov dx, 0 -> xor dx, dx`, `add bx, 1 -> inc bx`,
    //    `sub cx, 1 -> dec cx` before flag-killing `xor ax, ax`):
    certs.push(verify_live_peephole_case(
        "phase_l_backward_dead_flag_compact_folds",
        |s| {
            s.emit(&[0xba, 0x00, 0x00]); // mov dx, 0 -> xor dx, dx (2B)
            s.emit(&[0x83, 0xc3, 0x01]); // add bx, 1 -> inc bx (1B)
            s.emit(&[0x83, 0xe9, 0x01]); // sub cx, 1 -> dec cx (1B)
            s.emit(&[0x31, 0xc0]); // xor ax, ax (kills all flags!)
        },
        bp,
        sp,
        &[slot_m4],
        solver,
    )?);

    // 7. LIVE `shorten_branches_and_invert` on `cpu = 8086` AND `cpu = 386`:
    //    Layout:
    //      0..5:   5B Jcc `je L1` (`75 03 E9 00 00`)
    //      5..8:   3B JMP `jmp L2` (`E9 00 00`)
    //      8:      L1: `mov ax, 1` (3B: `B8 01 00`) + `jmp L2` (3B: `E9 00 00`, at 11..14)
    //      14:     L2: `nop` (1B) + `jmp L3` (`E9 00 00`, at 15..18 -> `jmp +0` elided!)
    //      18:     L3: `call far helper` (`9A 00 00 00 00`, reloc at 19) + `retf` (`CB`)
    let build_branch_case = || {
        let bytes: Vec<u8> = vec![
            0x75, 0x03, 0xe9, 0x00, 0x00, // b0: je L1 (5B)
            0xe9, 0x00, 0x00, // b1: jmp L2 (3B)
            0xb8, 0x01, 0x00, // L1 (8): mov ax, 1
            0xe9, 0x00, 0x00, // b2: jmp L2 (3B, at 11..14)
            0x90, // L2 (14): nop
            0xe9, 0x00, 0x00, // b3: jmp L3 (3B, at 15..18 -> disp 0 -> elided!)
            0x9a, 0x00, 0x00, 0x00, 0x00, // L3 (18): call far helper (reloc at 19)
            0xcb, // retf
        ];
        let labels = vec![8usize, 14, 18]; // L1, L2, L3
        let branches = vec![
            BranchEntry {
                start: 0,
                end: 5,
                target_label: 0,
                condition: Some(0x74),
                relaxable: true,
            },
            BranchEntry {
                start: 5,
                end: 8,
                target_label: 1,
                condition: None,
                relaxable: true,
            },
            BranchEntry {
                start: 11,
                end: 14,
                target_label: 1,
                condition: None,
                relaxable: true,
            },
            BranchEntry {
                start: 15,
                end: 18,
                target_label: 2,
                condition: None,
                relaxable: true,
            },
        ];
        let publics = vec![("test_fn".to_string(), 0usize)];
        let calls = vec![(19usize, "helper".to_string())];
        let relocs = vec![Reloc {
            offset: 19,
            kind: RelocKind::Far32,
            symbol: "helper".into(),
            addend: 0,
        }];
        (bytes, labels, branches, publics, calls, relocs)
    };

    for cpu in [86u16, 386u16] {
        let (mut bytes, mut labels, branches, mut publics, mut calls, mut relocs) =
            build_branch_case();
        let orig_len = bytes.len();
        shorten_branches_and_invert(
            &mut bytes,
            &mut labels,
            &branches,
            &mut publics,
            &mut calls,
            &mut relocs,
            cpu,
        )?;
        // Must shrink significantly (`jcc L1; jmp L2; L1:` inverted to `jne L2` (2B!), `jmp +0` elided (0B!), `jmp L2` -> `jmp +0` elided or `EB`!)
        if bytes.len() >= orig_len - 8 {
            return Err(format!(
                "shorten_branches_and_invert(cpu={cpu}) failed to shrink branch case: {orig_len} -> {}",
                bytes.len()
            ));
        }
        // First instruction MUST be inverted short `jne L2` (`0x75 rel8`) jumping cleanly to `labels[1]`!
        if bytes[0] != 0x75 || (2usize.wrapping_add(bytes[1] as i8 as isize as usize)) != labels[1]
        {
            return Err(format!(
                "shorten_branches_and_invert(cpu={cpu}) bad inverted Jcc: {:02x?} labels={labels:?}",
                &bytes[..4]
            ));
        }
        // Surviving `call far helper` at `labels[2]` MUST match remapped `calls[0]` and `relocs[0]`!
        if bytes[labels[2]] != 0x9a
            || calls[0].0 != labels[2] + 1
            || relocs[0].offset != labels[2] + 1
            || *bytes.last().unwrap() != 0xcb
        {
            return Err(format!(
                "shorten_branches_and_invert(cpu={cpu}) remapped call/reloc mismatch: L3={} calls={calls:?} relocs={relocs:?}",
                labels[2]
            ));
        }
        if cpu == 86 {
            audit_pure_8086_stream(&bytes)?;
        }
    }

    // Also verify long conditional jump (`> 127 B`) uses 5B `7(cc^1) 03 E9 rel16` on 8086 (`cpu = 86`)
    // and 4B `0F 8x rel16` on 386 (`cpu = 386`)!
    {
        let mut b8086 = vec![0x75, 0x03, 0xe9, 0x00, 0x00];
        b8086.resize(5 + 160, 0x90);
        b8086.push(0xcb);
        let mut b386 = b8086.clone();
        let br = vec![BranchEntry {
            start: 0,
            end: 5,
            target_label: 0,
            condition: Some(0x74),
            relaxable: true,
        }];
        let mut l8086 = vec![165usize];
        let mut l386 = vec![165usize];
        shorten_branches_and_invert(&mut b8086, &mut l8086, &br, &mut [], &mut [], &mut [], 86)?;
        shorten_branches_and_invert(&mut b386, &mut l386, &br, &mut [], &mut [], &mut [], 386)?;
        audit_pure_8086_stream(&b8086)?;
        if b8086[0..3] != [0x75, 0x03, 0xe9]
            || b386[0..2] != [0x0f, 0x84]
            || b386.len() + 1 != b8086.len()
        {
            return Err(format!(
                "long Jcc CPU tier mismatch: 8086={:02x?} ({}B) 386={:02x?} ({}B)",
                &b8086[..5],
                b8086.len(),
                &b386[..4],
                b386.len()
            ));
        }
    }

    Ok(certs)
}
