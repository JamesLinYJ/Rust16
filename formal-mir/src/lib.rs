//! Pillar G2: Exhaustive MIR Lowering Formal Verification & Live End-to-End
//! `rustc + rustc_codegen_rust16.dll` Compiled `.OBJ` Translation Validation (`formal-mir`).
//!
//! Cross-checks every obligation via BOTH **Z3 5.5.0** and **CVC5 1.5.0** (`UNSAT`),
//! plus dual-solver `SAT` mutation witnesses proving non-vacuity.

pub mod cast_matrix_verify;
pub mod e2e_rustc_obj_tv;
pub mod phase_h_verify;
pub mod phase_k_opt_verify;
pub mod phase_l_inductive_verify;
pub mod root_cause_verify;
pub mod rvalue_proj_term_verify;
pub mod smt;
pub mod x86_sym;

#[allow(dead_code, clippy::all)]
#[path = "../../backend/src/integer.rs"]
pub mod live_integer;

#[allow(dead_code, clippy::all)]
#[path = "../../backend/src/helpers.rs"]
pub mod live_helpers;

pub(crate) use live_integer as integer;
#[path = "../../backend/src/narrow.rs"]
pub mod narrow;
pub mod narrow_verify;
#[path = "../../backend/src/transfer.rs"]
pub mod transfer;
pub mod transfer_verify;
// MemBase shares an address selector with the production multiplication planner.
#[path = "../../backend/src/address.rs"]
pub mod address;
#[path = "../../backend/src/argument.rs"]
pub mod argument;
pub mod argument_verify;
#[path = "../../backend/src/compare.rs"]
pub mod compare;
pub mod compare_verify;
#[path = "../../backend/src/float_order.rs"]
pub mod float_order;
pub mod float_order_verify;
#[allow(dead_code)]
#[path = "../../backend/src/product.rs"]
mod product;
#[path = "../../backend/src/result.rs"]
pub mod result;
pub mod result_verify;
#[path = "../../backend/src/wide.rs"]
pub mod wide;
