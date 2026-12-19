//! Real SMT Formal Verification Suite for EVERY component of `rust16`.
//!
//! Uses Z3 5.5.0 and CVC5 1.5.0 (`QF_BV`, `QF_ABV`, `QF_BVFP`) to produce real
//! mathematical `unsat` proofs directly against the LIVE `rust16` codebase.

pub mod address_verify;
pub mod asm_full_isa_verify;
pub mod asm_verify;
pub mod branch_verify;
pub mod coverage_gate;
pub mod dos_oracle_verify;
pub mod driver_verify;
pub mod dword_verify;
pub mod extmem_verify;
pub mod flow_verify;
pub mod heap_verify;

pub mod helpers_verify;
pub mod hybrid_verify;
pub mod intrinsics_verify;
pub mod invariants_verify;
pub mod layout_abi_verify;
pub mod lean_bridge_verify;
pub mod linker_verify;
#[allow(dead_code, clippy::all)]
#[path = "../../backend/src/flow.rs"]
pub mod live_flow;
pub mod opt_verify;
pub mod packing_verify;
pub mod peephole_verify;
pub mod phase_k_verify;
pub mod phase_l_verify;
pub mod product_verify;
pub mod repo_wide_verify;
pub mod runtime_verify;
pub mod saves_verify;
pub mod smt;
pub mod softfloat_verify;
pub mod stage2_verify;
pub mod storage_verify;
pub mod win_exe_verify;
pub mod x86_sym;

#[allow(dead_code, clippy::all)]
#[path = "../../backend/src/integer.rs"]
pub mod live_integer;
pub(crate) use live_integer as integer;

#[allow(dead_code, clippy::all)]
#[path = "../../backend/src/product.rs"]
pub mod live_product;

#[allow(dead_code, clippy::all)]
#[path = "../../backend/src/wide.rs"]
pub mod live_wide;

// Live read-only imports of standalone `rust16` source modules (zero stale copies!):
#[allow(dead_code, clippy::all)]
#[path = "../../backend/src/helpers.rs"]
pub mod live_helpers;

#[allow(dead_code, clippy::all)]
#[path = "../../backend/src/softfloat.rs"]
pub mod live_softfloat;

#[allow(dead_code, clippy::all)]
#[path = "../../backend/src/peephole.rs"]
pub mod live_peephole;

#[allow(dead_code, clippy::all)]
#[path = "../../backend/src/asm16.rs"]
pub mod live_asm16;

#[allow(dead_code, clippy::all)]
#[path = "../../driver/src/patch.rs"]
pub mod live_patch;

#[allow(dead_code, clippy::all)]
#[path = "../../driver/src/archive.rs"]
pub mod live_archive;

#[allow(dead_code, clippy::all)]
#[path = "../../driver/src/sha256.rs"]
pub mod live_sha256;

// Host-only unreachable stubs for `dos16/src/raw.rs` extern "C" DOS runtime symbols
// so `formal/` can link `dos16` on Windows host and run live differential checks on
// `dos16::heap::FreeListHeap` and `dos16::env::Args` without ever invoking DOS interrupts.
mod dos16_host_link_stubs {
    #[unsafe(no_mangle)]
    pub extern "C" fn rust16_ds() -> u16 {
        unreachable!()
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn rust16_sp() -> u16 {
        unreachable!()
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn rust16_psp_seg() -> u16 {
        unreachable!()
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn rust16_bss_end() -> u16 {
        unreachable!()
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn rust16_stack_top() -> u16 {
        unreachable!()
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn rust16_exit(_: u8) -> ! {
        unreachable!()
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn rust16_int21(_: *mut u8) {
        unreachable!()
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn rust16_int10(_: *mut u8) {
        unreachable!()
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn rust16_int16(_: *mut u8) {
        unreachable!()
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn rust16_int1a(_: *mut u8) {
        unreachable!()
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn rust16_int2f(_: *mut u8) {
        unreachable!()
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn rust16_int67(_: *mut u8) {
        unreachable!()
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn rust16_far_call_regs(_: u16, _: u16, _: *mut u8) {
        unreachable!()
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn rust16_far_copy(_: u16, _: u16, _: u16, _: u16, _: u16) {
        unreachable!()
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn rust16_far_peek8(_: u16, _: u16) -> u8 {
        unreachable!()
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn rust16_far_poke8(_: u16, _: u16, _: u8) {
        unreachable!()
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn rust16_far_peek16(_: u16, _: u16) -> u16 {
        unreachable!()
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn rust16_far_poke16(_: u16, _: u16, _: u16) {
        unreachable!()
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn rust16_write_handle(_: u16, _: *const u8, _: u16) -> i16 {
        unreachable!()
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn rust16_has_x87() -> u8 {
        unreachable!()
    }
    #[unsafe(no_mangle)]
    pub extern "C" fn rust16_is_pm32() -> u8 {
        unreachable!()
    }
}

#[path = "../../backend/src/narrow.rs"]
pub mod narrow;
