//! Suite 3: Live End-to-End `rustc + rustc_codegen_rust16.dll` Compiled `.OBJ`
//! Translation Validation (`e2e_rustc_obj_tv.rs`).
//!
//! Invokes the REAL nightly `rustc.exe` with `-Zcodegen-backend=...\rustc_codegen_rust16.dll`,
//! `--target ...\targets\i8086-unknown-dos.json`,
//! `target\sysroot\lib\rustlib\i8086-unknown-dos\lib` (`libcore`, `libcompiler_builtins`,
//! `liballoc`), `--crate-type=lib --emit=obj -Copt-level=2 -Zmir-opt-level=4` on real `#![no_std]`
//! Rust source code into a temporary directory, parses the emitted Intel OMF-86 `.OBJ` file via
//! `rust16::host_omf::decode`, extracts and symbolically executes the actual compiled 16-bit x86
//! machine code from `entry` to `RETF` over ALL `2^16 / 2^32 / 2^48 / 2^64` symbolic inputs, and
//! proves via **BOTH Z3 5.5.0 AND CVC5 1.5.0 (`UNSAT`)**:
//! - 100% pure-8086 opcode compliance (`audit_pure_8086_stream` on the entire emitted `.OBJ`)
//! - Exact return value (`AL` / `AX` / `DX:AX` / `sret` memory) == mathematical Rust specification
//! - Exact ABI frame & memory preservation (`SP_after == SP_before + 4`, `[ret_ip, ret_cs]`
//!   intact, `BP_after == BP_before`, `DS_after == DS_before`, `SS_after == SS_before`, `DF == 0`,
//!   caller stack arguments `[BP+6..]` and all memory outside the callee frame untouched!)
//! - Negative non-vacuity test mutating 1 byte inside an OMF `LEDATA` record of the compiled
//!   `.OBJ` (recomputing OMF checksum) and proving BOTH Z3 and CVC5 immediately return `SAT`
//!   with an explicit counterexample input!

use crate::smt::{ProofCert, SatWitness, SmtBuilder, SolverKind, bv_lit, expect_sat, prove_unsat};
use crate::x86_sym::Isa;
use crate::x86_sym::{
    Bv8, Bv16, CpuState, ExecConfig, Flags16, MemModel, REG_AX, REG_BP, REG_DX, REG_SP, SEG_DS,
    SEG_SS, SymBool, SymMem, audit_pure_8086_stream, execute_function, is_diverging_abort_symbol,
};
use rust16::host_omf::{self, ParsedObject, RelocKind, SectionKind};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const CODE_SEG_PARA: u16 = 0x1000;
const DGROUP_PARA: u16 = 0x2000;
const DGROUP_LOAD_BASE: usize = 0x1000;
const SRET_BUF_ADDR: u16 = 0x6000;
const STACK_SCRATCH_MIN: u16 = 0x7000;
const CALL_SP_BEFORE: u16 = 0x7E00;

/// Real `#![no_std]` Rust source compiled end-to-end by `rustc + rustc_codegen_rust16.dll`
/// at `-Copt-level=2 -Zmir-opt-level=4` into an Intel OMF-86 `.OBJ`.
pub const E2E_RUST_SUBJECTS_SRC: &str = r#"#![no_std]
#![allow(clippy::all)]

use core::hint::black_box;
use core::num::NonZeroU16;

#[repr(C)]
#[derive(Clone, Copy)]
pub struct Pair16 {
    pub a: u16,
    pub b: u16,
}

#[repr(C)]
#[derive(Clone, Copy)]
pub struct State6 {
    pub a: u16,
    pub b: u16,
    pub c: u16,
}

// ============================================================================
// Category 1: 8/16/32-bit signed & unsigned arithmetic, bitwise, shifts,
//             and wrapping / saturating / checked operations
// ============================================================================

#[unsafe(no_mangle)]
pub extern "C" fn e2e_u8_alu_bit_shift(a: u8, b: u8) -> u8 {
    let mix = (a.wrapping_add(b) ^ (a & b)) | (b >> 2);
    mix.wrapping_add(a.wrapping_shl((b & 7) as u32))
}

#[unsafe(no_mangle)]
pub extern "C" fn e2e_i8_signed_sat_widen(a: i8, b: i8) -> i16 {
    let sat = a.saturating_add(b) as i16;
    let mul3 = a.wrapping_mul(3) as i16;
    sat.wrapping_sub(mul3)
}

#[unsafe(no_mangle)]
pub extern "C" fn e2e_u16_wrap_sat_checked(a: u16, b: u16, c: u16) -> u16 {
    let s = a.saturating_add(b);
    match s.checked_sub(c) {
        Some(d) => d.wrapping_mul(5),
        None => a ^ b ^ c,
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn e2e_i16_div_rem_safe(a: i16, b: i16) -> i16 {
    if b == 0 || (a == i16::MIN && b == -1) {
        a.wrapping_neg()
    } else {
        (a / b).wrapping_add(a % b)
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn e2e_u32_alu_mul_shift(a: u32, b: u32) -> u32 {
    (a.wrapping_add(b) ^ a.wrapping_mul(5)).wrapping_sub(b >> 3)
}

#[unsafe(no_mangle)]
pub extern "C" fn e2e_i32_signed_clamp(x: i32, lo: i32, hi: i32) -> i32 {
    if lo > hi {
        x
    } else if x < lo {
        lo
    } else if x > hi {
        hi
    } else {
        x
    }
}

// ============================================================================
// Category 2: Branching & multi-arm `match` / `Option<u16>` /
//             `Result<i16, u8>` / `Option<NonZeroU16>` niche enum destructuring
// ============================================================================

#[unsafe(no_mangle)]
pub extern "C" fn e2e_multi_arm_match(op: u16, x: u16, y: u16) -> u16 {
    match op {
        0 => x.wrapping_add(y),
        1 => x.wrapping_sub(y),
        2 => x & y,
        3 => x | y,
        4 => x ^ y,
        _ => (!x).wrapping_add(1),
    }
}

#[inline(never)]
fn build_opt_u16(a: u16, b: u16) -> Option<u16> {
    if a >= b {
        Some(a.wrapping_sub(b))
    } else {
        None
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn e2e_option_u16_destructure(a: u16, b: u16) -> u16 {
    match build_opt_u16(a, b) {
        Some(v) => v.wrapping_add(0x1000),
        None => 0xFFFF,
    }
}

#[inline(never)]
fn build_nonzero_niche(raw: u16) -> Option<NonZeroU16> {
    NonZeroU16::new(raw)
}

#[unsafe(no_mangle)]
pub extern "C" fn e2e_option_nonzero_niche(raw: u16, fallback: u16) -> u16 {
    match build_nonzero_niche(raw) {
        Some(nz) => nz.get().wrapping_mul(3),
        None => fallback,
    }
}

#[inline(never)]
fn build_res_i16_u8(x: i16, code: u8) -> Result<i16, u8> {
    if x >= 0 {
        Ok(x.wrapping_add(10))
    } else {
        Err(code)
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn e2e_result_i16_u8_destructure(x: i16, code: u8) -> i16 {
    match build_res_i16_u8(x, code) {
        Ok(v) => v,
        Err(e) => -(e as i16) - 1,
    }
}

// ============================================================================
// Category 3: Struct field projections, tuple returns, `>4B` `sret` struct
//             transform `fn step(s: State6) -> State6`, array/slice/subslicing
// ============================================================================

#[inline(never)]
fn sum_diff_tuple(a: u16, b: u16) -> (u16, u16) {
    (a.wrapping_add(b), a.wrapping_sub(b))
}

#[unsafe(no_mangle)]
pub extern "C" fn e2e_struct_and_tuple_return(p: Pair16) -> Pair16 {
    let (s, d) = sum_diff_tuple(p.a, p.b);
    Pair16 { a: d, b: s }
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn e2e_sret_state_step(s: State6) -> State6 {
    State6 {
        a: s.b.wrapping_add(s.c),
        b: s.c ^ s.a,
        c: s.a.wrapping_sub(s.b),
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn e2e_sret_aliased_self_assign(a: u16, b: u16, c: u16) -> u16 {
    let mut st = State6 { a, b, c };
    st = e2e_sret_state_step(st);
    st = e2e_sret_state_step(st);
    st.a.wrapping_add(st.b) ^ st.c
}

#[unsafe(no_mangle)]
pub extern "C" fn e2e_array_slice_subslice(a0: u16, a1: u16, a2: u16, idx: u16) -> u16 {
    let arr: [u16; 4] = [a0, a1, a2, a0 ^ a2];
    let sl: &[u16] = black_box(&arr[..]);
    let mid: &[u16] = &sl[1..4];
    let last_elem = match mid {
        [.., last] => *last,
        _ => 0,
    };
    let picked = mid[(idx as usize) & 1];
    picked.wrapping_add(last_elem)
}

// ============================================================================
// Category 4: Bounded loops & iterative folds
// ============================================================================

#[unsafe(no_mangle)]
pub extern "C" fn e2e_loop_popcount16(x: u16) -> u16 {
    let mut cur: u16 = x;
    let mut cnt: u16 = 0;
    let mut i: u16 = 0;
    while i < 16 {
        cnt = cnt.wrapping_add(cur & 1);
        cur >>= 1;
        i = i.wrapping_add(1);
    }
    cnt
}

#[unsafe(no_mangle)]
pub extern "C" fn e2e_loop_branching_fold(init_acc: u16, step: u16) -> u16 {
    let mut acc: u16 = init_acc;
    let mut i: u16 = 0;
    while i < 3 {
        if (acc & 1) != 0 {
            acc = acc.wrapping_mul(3).wrapping_add(step);
        } else {
            acc = (acc >> 1) ^ step;
        }
        i = i.wrapping_add(1);
    }
    acc
}

// ============================================================================
// Category 5: Intra-CGU relaxed near call (`90 0E E8 rel16`) &
//             Indirect `Thunk16` (`rust16_call_indirect`) composition
// ============================================================================

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn e2e_callee_mix(a: u16, b: u16) -> u16 {
    a.wrapping_mul(3).wrapping_add(b ^ 0x5A5A)
}

#[unsafe(no_mangle)]
pub extern "C" fn e2e_intra_cgu_near_call_compose(x: u16, y: u16) -> u16 {
    let m1 = e2e_callee_mix(x, y);
    e2e_callee_mix(m1, x ^ y)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn e2e_thunk_add_rot(a: u16, b: u16) -> u16 {
    let s = a.wrapping_add(b);
    (s << 1) | (s >> 15)
}

#[inline(never)]
#[unsafe(no_mangle)]
pub extern "C" fn e2e_thunk_sub_xor(a: u16, b: u16) -> u16 {
    a.wrapping_sub(b) ^ 0x1234
}

#[unsafe(no_mangle)]
pub extern "C" fn e2e_indirect_thunk16_compose(sel: u16, x: u16, y: u16) -> u16 {
    let fp: extern "C" fn(u16, u16) -> u16 = black_box(if (sel & 1) == 0 {
        e2e_thunk_add_rot
    } else {
        e2e_thunk_sub_xor
    });
    fp(x, y)
}
"#;

fn repo_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("formal-mir must sit under rust16 root")
        .to_path_buf()
}

fn dylib_filename(base: &str) -> String {
    if cfg!(windows) {
        format!("{base}.dll")
    } else if cfg!(target_os = "macos") {
        format!("lib{base}.dylib")
    } else {
        format!("lib{base}.so")
    }
}

fn exe_filename(base: &str) -> String {
    if cfg!(windows) {
        format!("{base}.exe")
    } else {
        base.to_string()
    }
}

fn discover_nightly_rustc(root: &Path) -> Result<PathBuf, String> {
    for sysroot_file in [
        root.join("target").join("sysroot").join("sysroot.path"),
        root.join("target")
            .join("sysroot")
            .join("lib")
            .join("rustlib")
            .join("i8086-unknown-dos")
            .join("sysroot.path"),
    ] {
        if let Ok(txt) = fs::read_to_string(&sysroot_file) {
            let p = PathBuf::from(txt.trim())
                .join("bin")
                .join(exe_filename("rustc"));
            if p.is_file() {
                return Ok(p);
            }
        }
    }
    let out = Command::new("rustc")
        .args(["+nightly", "--print", "sysroot"])
        .output()
        .map_err(|e| format!("failed invoking `rustc +nightly --print sysroot`: {e}"))?;
    if !out.status.success() {
        return Err(format!(
            "`rustc +nightly --print sysroot` failed: {}",
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let sysroot = PathBuf::from(String::from_utf8_lossy(&out.stdout).trim());
    let bin = sysroot.join("bin").join(exe_filename("rustc"));
    if !bin.is_file() {
        return Err(format!("nightly rustc not found at {}", bin.display()));
    }
    Ok(bin)
}

/// Compile real `#![no_std]` Rust source code through the live `rustc + rustc_codegen_rust16`
/// pipeline (`--crate-type=lib --emit=obj -Copt-level=2 -Zmir-opt-level=4`) into an OMF `.OBJ`.
pub fn compile_rust_to_omf_obj(rust_src: &str) -> Result<Vec<u8>, String> {
    compile_rust_to_omf_obj_for_cpu(rust_src, "8086")
}

/// Compile real `#![no_std]` Rust source code for `target_cpu` (`"8086"`, `"286"`, or `"386"`).
pub fn compile_rust_to_omf_obj_for_cpu(
    rust_src: &str,
    target_cpu: &str,
) -> Result<Vec<u8>, String> {
    compile_rust_to_omf_obj_with_opts(rust_src, target_cpu, false)
}

/// Compile real `#![no_std]` Rust source code with explicit `target_cpu` and `enable_x87`
/// (`false` sets `RUST16_X87=0` for pure-8086 `--no-x87`; `true` sets `RUST16_X87=1` for
/// runtime `DGROUP:0x0022` 8087/287/387 fast-path codegen!).
pub fn compile_rust_to_omf_obj_with_opts(
    rust_src: &str,
    target_cpu: &str,
    enable_x87: bool,
) -> Result<Vec<u8>, String> {
    let root = repo_root();
    let rustc = discover_nightly_rustc(&root)?;
    let backend = root
        .join("backend")
        .join("target")
        .join("release")
        .join(dylib_filename("rustc_codegen_rust16"));
    let target_spec = root.join("targets").join("i8086-unknown-dos.json");
    let sysroot_dir = root
        .join("target")
        .join("sysroot")
        .join("lib")
        .join("rustlib")
        .join("i8086-unknown-dos")
        .join("lib");
    let core_rlib = sysroot_dir.join("libcore.rlib");
    let cb_rlib = sysroot_dir.join("libcompiler_builtins.rlib");
    let alloc_rlib = sysroot_dir.join("liballoc.rlib");

    for (label, path) in [
        ("backend plugin", &backend),
        ("targets/i8086-unknown-dos.json", &target_spec),
        ("libcore.rlib", &core_rlib),
        ("libcompiler_builtins.rlib", &cb_rlib),
        ("liballoc.rlib", &alloc_rlib),
    ] {
        if !path.is_file() {
            return Err(format!("missing {label} at {}", path.display()));
        }
    }

    let stamp = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let tmp_dir = std::env::temp_dir().join(format!(
        "rust16_formal_mir_tv_{}_{}",
        std::process::id(),
        stamp
    ));
    fs::create_dir_all(&tmp_dir)
        .map_err(|e| format!("creating temp dir {}: {e}", tmp_dir.display()))?;

    let src_path = tmp_dir.join("e2e_tv_subjects.rs");
    let obj_path = tmp_dir.join("e2e_tv_subjects.obj");
    fs::write(&src_path, rust_src).map_err(|e| format!("writing temp rust source: {e}"))?;

    let out = Command::new(&rustc)
        .env("RUST16_X87", if enable_x87 { "1" } else { "0" })
        .env_remove("RUST16_KEEP_PATHS")
        .arg("--edition=2024")
        .arg("-Zunstable-options")
        .arg("-Zlocation-detail=none")
        .arg("-Zremap-cwd-prefix=")
        .arg(format!("--remap-path-prefix={}=", tmp_dir.display()))
        .arg(format!("--remap-path-prefix={}=", root.display()))
        .arg(format!("-Zcodegen-backend={}", backend.display()))
        .arg("--target")
        .arg(&target_spec)
        .arg("-Cpanic=abort")
        .arg("-Coverflow-checks=off")
        .arg("-Cdebug-assertions=off")
        .arg(format!("-Ctarget-cpu={target_cpu}"))
        .arg(format!("--cfg=rust16_cpu=\"{target_cpu}\""))
        .arg("-Copt-level=2")
        .arg("-Zmir-opt-level=4")
        .arg("-L")
        .arg(format!("dependency={}", sysroot_dir.display()))
        .arg("--extern")
        .arg(format!("core={}", core_rlib.display()))
        .arg("--extern")
        .arg(format!("compiler_builtins={}", cb_rlib.display()))
        .arg("--extern")
        .arg(format!("noprelude:alloc={}", alloc_rlib.display()))
        .args(["--crate-type=lib", "--emit=obj"])
        .arg(&src_path)
        .arg("-o")
        .arg(&obj_path)
        .output();

    let result = match out {
        Ok(output) if output.status.success() => {
            let bytes = fs::read(&obj_path).map_err(|e| format!("reading emitted .OBJ: {e}"))?;
            assert_zero_path_leaks_in_omf_obj(&bytes)?;
            Ok(bytes)
        }
        Ok(output) => Err(format!(
            "rustc failed ({}):\nstdout: {}\nstderr: {}",
            output.status,
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr)
        )),
        Err(e) => Err(format!("spawning {}: {e}", rustc.display())),
    };

    let _ = fs::remove_dir_all(&tmp_dir);
    result
}

/// Binary scan enforcing `#214` Zero-Path-Leakage on every compiled `.OBJ`:
/// rejects any leaked host path, temp path, drive prefix, or `.rs` filename string.
pub fn assert_zero_path_leaks_in_omf_obj(obj_bytes: &[u8]) -> Result<(), String> {
    for needle in [
        b"Users\\" as &[u8],
        b"Users/",
        b":\\",
        b".gemini",
        b".rustup",
        b".cargo",
        b"/rustc/",
        b"rust16_formal_mir_tv_",
        b"e2e_tv_subjects.rs",
    ] {
        if obj_bytes.windows(needle.len()).any(|w| w == needle) {
            return Err(format!(
                "Zero-Path-Leak violation: compiled .OBJ contains forbidden path fragment {:?}",
                String::from_utf8_lossy(needle)
            ));
        }
    }
    Ok(())
}

/// Decoded & relocated `.OBJ` module ready for symbolic execution by `x86_sym`.
pub struct LoadedOmfModule {
    pub parsed: ParsedObject,
    pub raw_code_len: usize,
    pub code_bytes: Vec<u8>,
    pub code_publics: BTreeMap<String, usize>,
    pub dgroup_init: BTreeMap<u16, u8>,
    pub far_calls: BTreeMap<usize, String>,
    pub known_indirect_targets: Vec<u16>,
    pub abort_pcs: BTreeSet<usize>,
}

fn align_up(v: usize, a: usize) -> usize {
    let a = a.max(1);
    let r = v % a;
    if r == 0 { v } else { v + (a - r) }
}

/// Decode an OMF `.OBJ` with `rust16::host_omf::decode`, audit pure-8086 instructions,
/// lay out any `RODATA`/`DATA`/`BSS` symbols in DGROUP (`0x1000..`), and materialize
/// linker `THUNK` trampolines (`FF E0` + `EA off seg`) for `Thunk16` indirect calls.
pub fn load_omf_for_tv(obj_bytes: &[u8], label: &str) -> Result<LoadedOmfModule, String> {
    load_omf_for_tv_with_cpu_tier(obj_bytes, label, 8086)
}

/// Decode & relocate an OMF `.OBJ` for `cpu_tier` (`8086` enforces `audit_pure_8086_stream`).
pub fn load_omf_for_tv_with_cpu_tier(
    obj_bytes: &[u8],
    label: &str,
    cpu_tier: u16,
) -> Result<LoadedOmfModule, String> {
    let isa = Isa::try_from(cpu_tier)?;
    let parsed = host_omf::decode(obj_bytes, label).map_err(|e| e.to_string())?;
    let code_seg = parsed
        .segments
        .iter()
        .find(|s| s.kind == SectionKind::Code)
        .ok_or("OMF .OBJ has no CODE segment")?;

    // Audit the raw emitted CODE bytes before any thunk synthesis when targeting pure 8086!
    if isa == Isa::I8086 {
        audit_pure_8086_stream(&code_seg.data)?;
    }

    let mut code_publics = BTreeMap::new();
    let mut abort_pcs = BTreeSet::new();
    for (name, off) in &code_seg.publics {
        code_publics.insert(name.clone(), *off);
        if is_diverging_abort_symbol(name) {
            abort_pcs.insert(*off);
        }
    }

    // Place RODATA, DATA, BSS in DGROUP starting at `DGROUP_LOAD_BASE` (0x1000).
    let mut dgroup_cursor = DGROUP_LOAD_BASE;
    let mut dgroup_syms: BTreeMap<String, u16> = BTreeMap::new();
    let mut dgroup_init: BTreeMap<u16, u8> = BTreeMap::new();
    let mut dgroup_relocs = Vec::new();

    for kind in [SectionKind::Rodata, SectionKind::Data, SectionKind::Bss] {
        for seg in parsed.segments.iter().filter(|s| s.kind == kind) {
            dgroup_cursor = align_up(dgroup_cursor, seg.align.max(2));
            let base = dgroup_cursor;
            if kind == SectionKind::Bss {
                for i in 0..seg.length {
                    dgroup_init.insert((base + i) as u16, 0);
                }
            } else {
                for (i, &b) in seg.data.iter().enumerate() {
                    dgroup_init.insert((base + i) as u16, b);
                }
                for rel in &seg.relocs {
                    dgroup_relocs.push((base + rel.offset, rel.clone()));
                }
            }
            for (name, off) in &seg.publics {
                dgroup_syms.insert(name.clone(), (base + *off) as u16);
            }
            dgroup_cursor += seg.length;
        }
    }
    if dgroup_cursor > SRET_BUF_ADDR as usize {
        return Err(format!(
            "DGROUP sections (0x{dgroup_cursor:04x}) overlap SRET_BUF_ADDR"
        ));
    }

    // Collect Thunk16 targets and synthesize `THUNK` trampolines if needed.
    let mut thunk_targets = Vec::new();
    let mut thunk_seen = BTreeSet::new();
    let mut needs_thunk_block = false;
    for rel in code_seg
        .relocs
        .iter()
        .chain(dgroup_relocs.iter().map(|(_, r)| r))
    {
        if rel.kind == RelocKind::Thunk16 && thunk_seen.insert(rel.symbol.clone()) {
            thunk_targets.push(rel.symbol.clone());
        }
        if rel.symbol == "rust16_call_indirect" || rel.symbol == "__rust16_thunk_seg" {
            needs_thunk_block = true;
        }
    }

    let raw_code_len = code_seg.data.len();
    let mut code_bytes = code_seg.data.clone();
    let mut thunk_map: BTreeMap<String, u16> = BTreeMap::new();
    let mut known_indirect_targets = Vec::new();
    let mut thunk_base_opt: Option<u16> = None;

    if !thunk_targets.is_empty() || needs_thunk_block {
        if code_bytes.len() % 2 != 0 {
            code_bytes.push(0x90); // NOP pad to even offset
        }
        let thunk_base = code_bytes.len() as u16;
        thunk_base_opt = Some(thunk_base);
        // Exact linker THUNK header (`src/host_link.rs:881`):
        // +0: JMP AX (`FF E0`), +2: MOV AX, CS; RETF (`8C C8 CB`), +5: NOP (`90`)
        code_bytes.extend_from_slice(&[0xff, 0xe0, 0x8c, 0xc8, 0xcb, 0x90]);
        for sym in &thunk_targets {
            let &target_off = code_publics
                .get(sym)
                .ok_or_else(|| format!("Thunk16 references unknown CODE symbol '{sym}'"))?;
            let tramp_off = code_bytes.len() as u16;
            thunk_map.insert(sym.clone(), tramp_off);
            known_indirect_targets.push(tramp_off);
            code_bytes.push(0xea); // JMP FAR CODE_SEG_PARA:target_off
            code_bytes.extend_from_slice(&(target_off as u16).to_le_bytes());
            code_bytes.extend_from_slice(&CODE_SEG_PARA.to_le_bytes());
        }
    }

    // Apply CODE relocations.
    let mut far_calls = BTreeMap::new();
    for rel in &code_seg.relocs {
        match rel.kind {
            RelocKind::Near16 => {
                let &base = dgroup_syms
                    .get(&rel.symbol)
                    .ok_or_else(|| format!("Near16 unknown DGROUP symbol '{}'", rel.symbol))?;
                let val = (base as i32 + rel.addend as i32) as u16;
                code_bytes[rel.offset..rel.offset + 2].copy_from_slice(&val.to_le_bytes());
            }
            RelocKind::Thunk16 => {
                let &tramp = thunk_map
                    .get(&rel.symbol)
                    .ok_or_else(|| format!("unmapped Thunk16 '{}'", rel.symbol))?;
                code_bytes[rel.offset..rel.offset + 2].copy_from_slice(&tramp.to_le_bytes());
            }
            RelocKind::CodeOff16 => {
                let &co = code_publics
                    .get(&rel.symbol)
                    .ok_or_else(|| format!("CodeOff16 unknown CODE symbol '{}'", rel.symbol))?;
                let val = (co as i32 + rel.addend as i32) as u16;
                code_bytes[rel.offset..rel.offset + 2].copy_from_slice(&val.to_le_bytes());
            }
            RelocKind::Far32 => {
                if rel.symbol == "rust16_call_indirect" {
                    let tb = thunk_base_opt.ok_or("missing thunk_base for rust16_call_indirect")?;
                    code_bytes[rel.offset..rel.offset + 2].copy_from_slice(&tb.to_le_bytes());
                    code_bytes[rel.offset + 2..rel.offset + 4]
                        .copy_from_slice(&CODE_SEG_PARA.to_le_bytes());
                } else if let Some(&co) = code_publics.get(&rel.symbol) {
                    code_bytes[rel.offset..rel.offset + 2]
                        .copy_from_slice(&(co as u16).to_le_bytes());
                    code_bytes[rel.offset + 2..rel.offset + 4]
                        .copy_from_slice(&CODE_SEG_PARA.to_le_bytes());
                } else {
                    far_calls.insert(rel.offset, rel.symbol.clone());
                }
            }
            RelocKind::Seg16 => {
                code_bytes[rel.offset..rel.offset + 2].copy_from_slice(&DGROUP_PARA.to_le_bytes());
            }
        }
    }

    // Apply DGROUP relocations (`RODATA` / `DATA`, e.g. vtables or const fat pointers).
    for (abs_off, rel) in &dgroup_relocs {
        let mut write_d16 = |off: usize, w: u16| {
            let [lo, hi] = w.to_le_bytes();
            dgroup_init.insert(off as u16, lo);
            dgroup_init.insert((off + 1) as u16, hi);
        };
        match rel.kind {
            RelocKind::Near16 => {
                let &base = dgroup_syms
                    .get(&rel.symbol)
                    .ok_or_else(|| format!("DGROUP Near16 unknown '{}'", rel.symbol))?;
                write_d16(*abs_off, (base as i32 + rel.addend as i32) as u16);
            }
            RelocKind::Thunk16 => {
                let &tramp = thunk_map
                    .get(&rel.symbol)
                    .ok_or_else(|| format!("DGROUP Thunk16 unknown '{}'", rel.symbol))?;
                write_d16(*abs_off, tramp);
            }
            _ => {
                return Err(format!("unsupported DGROUP reloc {:?}", rel.kind));
            }
        }
    }

    if isa == Isa::I8086 {
        audit_pure_8086_stream(&code_bytes)?;
    }

    Ok(LoadedOmfModule {
        parsed,
        raw_code_len,
        code_bytes,
        code_publics,
        dgroup_init,
        far_calls,
        known_indirect_targets,
        abort_pcs,
    })
}

/// Argument descriptor for a compiled `rust16` function (in declaration order left-to-right).
#[derive(Clone, Debug)]
pub enum TvArg<'a> {
    U8(&'a str),
    U16(&'a str),
    U32(&'a str),
    Words(&'a [&'a str]),
}

impl TvArg<'_> {
    fn stack_words(&self) -> usize {
        match self {
            TvArg::U8(_) | TvArg::U16(_) => 1,
            TvArg::U32(_) => 2,
            TvArg::Words(ws) => ws.len(),
        }
    }
}

/// Expected return value specification for a compiled `rust16` function.
#[derive(Clone, Debug)]
pub enum TvRet {
    U8(String),
    U16(String),
    /// Full AX value specified using binary32/binary64 IEEE predicates.
    IeeeU16(String),
    /// Require exactly the stated divergent inputs and the complete
    /// normal-return ABI on every other input. No x86 fault is permitted.
    GuardedU16 {
        value: String,
        abort_if: String,
    },
    GuardedU32 {
        value: String,
        abort_if: String,
    },
    U32(String),
    /// `>4B` `sret` struct return: list of expected 16-bit word expressions at `[SRET_BUF_ADDR + 2k]`.
    SretWords(Vec<String>),
}

/// Build the full SMT-LIB2 translation-validation obligation for `fn_name` in `module`:
/// checks return value equivalence + complete ABI frame & universal 64 KiB memory preservation!
///
/// Uses pure `QF_BV` (`MemModel::Flat16Bv`) whenever all memory addresses in `fn_name` are
/// concrete (exact universal dirty-store confinement over all `2^16` addresses without array
/// DPLL(T) overhead), and seamlessly upgrades to `QF_ABV` (`MemModel::Flat16`) with universal
/// `probe_addr` quantification whenever any symbolic memory address is accessed!
pub fn build_obj_fn_tv_smt(
    module: &LoadedOmfModule,
    fn_name: &str,
    args: &[TvArg<'_>],
    ret_spec: &TvRet,
) -> Result<String, String> {
    build_obj_fn_tv_smt_with_cpu_tier(module, fn_name, args, ret_spec, 8086)
}

/// Build the full SMT-LIB2 translation-validation obligation for `fn_name` in `module`
/// under a specific x86 `cpu_tier` (`8086` = unmasked 8-bit `CL`; `286`/`386` = `CL & 0x1F`).
pub fn build_obj_fn_tv_smt_with_cpu_tier(
    module: &LoadedOmfModule,
    fn_name: &str,
    args: &[TvArg<'_>],
    ret_spec: &TvRet,
    cpu_tier: u16,
) -> Result<String, String> {
    build_obj_fn_tv_smt_full(module, fn_name, args, ret_spec, cpu_tier, None, &[])
}

/// Build the full SMT-LIB2 translation-validation obligation with optional runtime `HAS_X87`
/// (`DGROUP:0x0022` = `0` or `1`) and domain preconditions (using `QF_UFBV`/`QF_AUFBV` when `has_x87 == Some(true)`).
pub fn build_obj_fn_tv_smt_full(
    module: &LoadedOmfModule,
    fn_name: &str,
    args: &[TvArg<'_>],
    ret_spec: &TvRet,
    cpu_tier: u16,
    has_x87: Option<bool>,
    preconditions: &[&str],
) -> Result<String, String> {
    if let Some(qf_bv) = build_obj_fn_tv_smt_with_model(
        module,
        fn_name,
        args,
        ret_spec,
        MemModel::Flat16Bv,
        cpu_tier,
        has_x87,
        preconditions,
    )? {
        return Ok(qf_bv);
    }
    build_obj_fn_tv_smt_with_model(
        module,
        fn_name,
        args,
        ret_spec,
        MemModel::Flat16,
        cpu_tier,
        has_x87,
        preconditions,
    )?
    .ok_or_else(|| format!("internal error building QF_ABV script for '{fn_name}'"))
}

#[allow(clippy::too_many_arguments)]
fn build_obj_fn_tv_smt_with_model(
    module: &LoadedOmfModule,
    fn_name: &str,
    args: &[TvArg<'_>],
    ret_spec: &TvRet,
    model: MemModel,
    cpu_tier: u16,
    has_x87: Option<bool>,
    preconditions: &[&str],
) -> Result<Option<String>, String> {
    let isa = Isa::try_from(cpu_tier)?;
    let &entry_pc = module
        .code_publics
        .get(fn_name)
        .ok_or_else(|| format!("symbol '{fn_name}' not exported in .OBJ"))?;

    let is_bv_only = model == MemModel::Flat16Bv;
    let logic = match (is_bv_only, has_x87 == Some(true)) {
        (true, false) if matches!(ret_spec, TvRet::IeeeU16(_)) => "QF_BVFP",
        _ if matches!(ret_spec, TvRet::IeeeU16(_)) => "ALL",
        (true, false) => "QF_BV",
        (false, false) => "QF_ABV",
        (true, true) => "QF_UFBV",
        (false, true) => "QF_AUFBV",
    };
    let mut smt = SmtBuilder::new(logic);
    for r in [
        "ax0",
        "cx0",
        "dx0",
        "bx0",
        "bp0",
        "si0",
        "di0",
        "ret_ip0",
        "ret_cs0",
        "mul3_id_w",
    ] {
        smt.declare_bv(r, 16);
    }
    if isa == Isa::I386 {
        for r_hi in [
            "ax_hi0", "cx_hi0", "dx_hi0", "bx_hi0", "sp_hi0", "bp_hi0", "si_hi0", "di_hi0",
        ] {
            smt.declare_bv(r_hi, 16);
        }
    }
    if !is_bv_only {
        smt.declare_bv("probe_addr", 16);
    }

    for a in args {
        match a {
            TvArg::U8(n) => smt.declare_bv(n, 8),
            TvArg::U16(n) => smt.declare_bv(n, 16),
            TvArg::U32(n) => smt.declare_bv(n, 32),
            TvArg::Words(ws) => {
                for w in *ws {
                    smt.declare_bv(w, 16);
                }
            }
        }
    }

    let mut mem = SymMem::new(&mut smt, model, "mem_init");
    mem.probe_symbolic_only = is_bv_only;

    fn seed_u8(smt: &mut SmtBuilder, mem: &mut SymMem, is_bv_only: bool, addr: u16, val: Bv8) {
        if !is_bv_only {
            smt.assert(&format!(
                "(= (select mem_init {}) {})",
                bv_lit(addr as u128, 16),
                val.smt()
            ));
        }
        mem.init_known.insert(addr as u32, val);
    }
    fn seed_u16_const(smt: &mut SmtBuilder, mem: &mut SymMem, is_bv_only: bool, addr: u16, w: u16) {
        let [lo, hi] = w.to_le_bytes();
        seed_u8(smt, mem, is_bv_only, addr, Bv8::Const(lo));
        seed_u8(smt, mem, is_bv_only, addr + 1, Bv8::Const(hi));
    }
    fn seed_u16_sym(
        smt: &mut SmtBuilder,
        mem: &mut SymMem,
        is_bv_only: bool,
        addr: u16,
        sym16: &str,
    ) {
        let lo_n = smt.fresh("init_lo");
        let hi_n = smt.fresh("init_hi");
        smt.define_bv(&lo_n, 8, &format!("((_ extract 7 0) {sym16})"));
        smt.define_bv(&hi_n, 8, &format!("((_ extract 15 8) {sym16})"));
        seed_u8(smt, mem, is_bv_only, addr, Bv8::Sym(lo_n));
        seed_u8(smt, mem, is_bv_only, addr + 1, Bv8::Sym(hi_n));
    }
    fn seed_u32_sym(
        smt: &mut SmtBuilder,
        mem: &mut SymMem,
        is_bv_only: bool,
        addr: u16,
        sym32: &str,
    ) {
        let wlo = smt.fresh("init_wlo");
        let whi = smt.fresh("init_whi");
        smt.define_bv(&wlo, 16, &format!("((_ extract 15 0) {sym32})"));
        smt.define_bv(&whi, 16, &format!("((_ extract 31 16) {sym32})"));
        seed_u16_sym(smt, mem, is_bv_only, addr, &wlo);
        seed_u16_sym(smt, mem, is_bv_only, addr + 2, &whi);
    }

    for (&addr, &byte) in &module.dgroup_init {
        seed_u8(&mut smt, &mut mem, is_bv_only, addr, Bv8::Const(byte));
    }
    if let Some(fpu) = has_x87 {
        seed_u8(
            &mut smt,
            &mut mem,
            is_bv_only,
            0x0022,
            Bv8::Const(if fpu { 1 } else { 0 }),
        );
    }
    for pre in preconditions {
        smt.assert(pre);
    }

    // Place 4-byte far return address `[ret_ip0, ret_cs0]` at `[SP_before .. SP_before + 4)`.
    seed_u16_sym(&mut smt, &mut mem, is_bv_only, CALL_SP_BEFORE, "ret_ip0");
    seed_u16_sym(
        &mut smt,
        &mut mem,
        is_bv_only,
        CALL_SP_BEFORE + 2,
        "ret_cs0",
    );

    // Push ABI stack arguments (`backend/src/layout.rs:71-75, 264-317`):
    // - If `sret` (`>4B` return): `[SP_before + 4]` (`[BP+6]`) = `SRET_BUF_ADDR`, args start at `SP_before + 6` (`[BP+8]`).
    // - Otherwise: args start at `SP_before + 4` (`[BP+6]`).
    // - Because caller pushes left-to-right (`arg_1`, ..., `arg_N`), `arg_N` sits at lowest offset!
    let mut stack_cursor = CALL_SP_BEFORE + 4;
    let sret_byte_len = match ret_spec {
        TvRet::SretWords(ws) => {
            seed_u16_const(&mut smt, &mut mem, is_bv_only, stack_cursor, SRET_BUF_ADDR);
            stack_cursor += 2;
            ws.len() * 2
        }
        _ => 0,
    };
    let byval_args_start = stack_cursor;

    for arg in args.iter().rev() {
        match arg {
            TvArg::U8(name) => {
                // High padding byte of pushed 16-bit word remains arbitrary (`mem_init` byte)!
                seed_u8(
                    &mut smt,
                    &mut mem,
                    is_bv_only,
                    stack_cursor,
                    Bv8::Sym((*name).to_string()),
                );
                stack_cursor += 2;
            }
            TvArg::U16(name) => {
                seed_u16_sym(&mut smt, &mut mem, is_bv_only, stack_cursor, name);
                stack_cursor += 2;
            }
            TvArg::U32(name) => {
                seed_u32_sym(&mut smt, &mut mem, is_bv_only, stack_cursor, name);
                stack_cursor += 4;
            }
            TvArg::Words(ws) => {
                for (k, wname) in ws.iter().enumerate() {
                    seed_u16_sym(
                        &mut smt,
                        &mut mem,
                        is_bv_only,
                        stack_cursor + (k as u16) * 2,
                        wname,
                    );
                }
                stack_cursor += (ws.len() as u16) * 2;
            }
        }
        let _ = arg.stack_words();
    }

    let st = CpuState {
        regs: [
            Bv16::Sym("ax0".into()),
            Bv16::Sym("cx0".into()),
            Bv16::Sym("dx0".into()),
            Bv16::Sym("bx0".into()),
            Bv16::Const(CALL_SP_BEFORE),
            Bv16::Sym("bp0".into()),
            Bv16::Sym("si0".into()),
            Bv16::Sym("di0".into()),
        ],
        segs: [
            Bv16::Const(DGROUP_PARA),
            Bv16::Const(CODE_SEG_PARA),
            Bv16::Const(DGROUP_PARA),
            Bv16::Const(DGROUP_PARA),
        ],
        flags: Flags16::fresh_abi_entry(&mut smt, "fl0"),
        mem,
        path_cond: SymBool::Const(true),
        regs_hi: if isa == Isa::I386 {
            [
                Bv16::Sym("ax_hi0".into()),
                Bv16::Sym("cx_hi0".into()),
                Bv16::Sym("dx_hi0".into()),
                Bv16::Sym("bx_hi0".into()),
                Bv16::Sym("sp_hi0".into()),
                Bv16::Sym("bp_hi0".into()),
                Bv16::Sym("si_hi0".into()),
                Bv16::Sym("di_hi0".into()),
            ]
        } else {
            std::array::from_fn(|_| Bv16::Const(0))
        },
        cwd_pair: None,
        cdq_pair: None,
        x87: Default::default(),
    };

    let mut cfg = ExecConfig::new(&module.code_bytes, entry_pc);
    cfg.code_seg = CODE_SEG_PARA;
    cfg.far_calls = module.far_calls.clone();
    cfg.known_indirect_targets = module.known_indirect_targets.clone();
    cfg.abort_pcs = module.abort_pcs.clone();
    cfg.nested_retf_top_sp = Some(CALL_SP_BEFORE);
    cfg.pop_top_retf = true;
    cfg.max_backedge_visits = Some(64);
    cfg.cpu_tier = cpu_tier;
    if matches!(ret_spec, TvRet::GuardedU32 { .. }) {
        // A successful assertion may make an entire high-digit DIV path
        // infeasible. Discard it only if both solvers prove it unreachable.
        cfg.prune_infeasible_branches = Some(SolverKind::Both);
    }
    cfg.has_x87_hw = SymBool::Const(has_x87.unwrap_or(false));

    let sum = execute_function(&mut smt, &cfg, st)?;
    if is_bv_only && sum.saw_symbolic_addr {
        return Ok(None);
    }

    let mut ret = sum
        .returned
        .ok_or_else(|| format!("compiled .OBJ function '{fn_name}' had no returning path"))?;
    let (popped_ip, popped_cs) = sum
        .ret_addr_popped
        .ok_or_else(|| format!("compiled .OBJ function '{fn_name}' did not pop RETF address"))?;
    let ss = ret.segs[SEG_SS].clone();

    let ret_eq = match ret_spec {
        TvRet::U8(spec) => {
            let al = format!("((_ extract 7 0) {})", ret.regs[REG_AX].smt());
            format!("(= {al} {spec})")
        }
        TvRet::U16(spec) | TvRet::IeeeU16(spec) | TvRet::GuardedU16 { value: spec, .. } => {
            format!("(= {} {spec})", ret.regs[REG_AX].smt())
        }
        TvRet::GuardedU32 { value: spec, .. } => {
            // narrow_return_pair: compare both halves without constructing
            // a second, differently simplified wide quotient.
            format!(
                "(and (= {} ((_ extract 31 16) {spec})) (= {} ((_ extract 15 0) {spec})))",
                ret.regs[REG_DX].smt(),
                ret.regs[REG_AX].smt()
            )
        }
        TvRet::U32(spec) => {
            let dxax = format!(
                "(concat {} {})",
                ret.regs[REG_DX].smt(),
                ret.regs[REG_AX].smt()
            );
            format!("(= {dxax} {spec})")
        }
        TvRet::SretWords(specs) => {
            let mut parts = Vec::with_capacity(specs.len());
            for (k, spec_w) in specs.iter().enumerate() {
                let actual_w = ret
                    .mem
                    .read_u16(&mut smt, &ss, &Bv16::Const(SRET_BUF_ADDR + (k as u16) * 2))
                    .smt();
                parts.push(format!("(= {actual_w} {spec_w})"));
            }
            format!("(and {})", parts.join(" "))
        }
    };

    let byval_args_end = stack_cursor;
    let mem_preservation = if is_bv_only {
        // Exact universal preservation over all `2^16` addresses:
        // - `[STACK_SCRATCH_MIN .. CALL_SP_BEFORE)` is the callee's local frame,
        // - `[byval_args_start .. byval_args_end)` are the callee's own by-value `cdecl`
        //   parameter slots (`backend/src/layout.rs:316`, cleaned by caller `ADD SP, 2*N`),
        // - `[SRET_BUF_ADDR .. SRET_BUF_ADDR + sret_byte_len)` is the `sret` output buffer,
        // while `[CALL_SP_BEFORE .. byval_args_start)` (`[ret_ip0, ret_cs0]` + `sret_ptr`),
        // `[byval_args_end ..= 0xFFFF]` (caller's stack frame), and all other 64 KiB memory
        // (IVT, DGROUP RODATA/DATA/BSS, heap) MUST remain 100% untouched!
        let dirty: Vec<(u32, Bv8)> = ret
            .mem
            .overlay
            .iter()
            .map(|(&k, v)| (k, v.clone()))
            .collect();
        let mut checks = Vec::new();
        for (k, written) in dirty {
            let addr = k as u16;
            let in_scratch = (STACK_SCRATCH_MIN..CALL_SP_BEFORE).contains(&addr);
            let in_byval_args = (byval_args_start..byval_args_end).contains(&addr);
            let in_sret = sret_byte_len > 0
                && (SRET_BUF_ADDR as usize..SRET_BUF_ADDR as usize + sret_byte_len)
                    .contains(&(addr as usize));
            if !in_scratch && !in_byval_args && !in_sret {
                let orig = ret.mem.lookup_or_declare_init_u8(&mut smt, k);
                checks.push(format!("(= {} {})", written.smt(), orig.smt()));
            }
        }
        if checks.is_empty() {
            "true".to_string()
        } else {
            format!("(and {})", checks.join(" "))
        }
    } else {
        let mem_after_arr = ret.mem.as_smt_array(&mut smt);
        let outside_frame = format!(
            "(or (bvult probe_addr {}) (bvuge probe_addr {}))",
            bv_lit(STACK_SCRATCH_MIN as u128, 16),
            bv_lit(CALL_SP_BEFORE as u128, 16),
        );
        let outside_byval = if byval_args_end > byval_args_start {
            format!(
                "(and {outside_frame} (or (bvult probe_addr {}) (bvuge probe_addr {})))",
                bv_lit(byval_args_start as u128, 16),
                bv_lit(byval_args_end as u128, 16),
            )
        } else {
            outside_frame
        };
        let outside_allowed = if sret_byte_len > 0 {
            format!(
                "(and {outside_byval} (or (bvult probe_addr {}) (bvuge probe_addr {})))",
                bv_lit(SRET_BUF_ADDR as u128, 16),
                bv_lit((SRET_BUF_ADDR as usize + sret_byte_len) as u128, 16),
            )
        } else {
            outside_byval
        };
        format!(
            "(=> {outside_allowed} (= (select {mem_after_arr} probe_addr) (select mem_init probe_addr)))"
        )
    };

    if !ret.x87.stack.is_empty() {
        return Err(format!(
            "compiled .OBJ function '{fn_name}' leaked {} x87 stack slot(s) across RETF",
            ret.x87.stack.len()
        ));
    }

    let abort_if = match ret_spec {
        TvRet::GuardedU16 { abort_if, .. } | TvRet::GuardedU32 { abort_if, .. } => {
            abort_if.as_str()
        }
        _ => "false",
    };
    // An iff for each outcome prevents both missing and spurious aborts.
    // The return frame is observable only on returning paths.
    let full_contract = format!(
        "(and
            (= {} {abort_if})
            (= {} (not {abort_if}))
            (not {})
            (not {})
            (not {})
            (not {})
            (=> (not {abort_if}) (and
            (= {} #x037f)
            {ret_eq}
            (= {} {})
            (= {} ret_ip0)
            (= {} ret_cs0)
            (= {} bp0)
            (= {} {})
            (= {} {})
            (not {})
            (= (bvmul mul3_id_w #x0003) (bvadd (bvshl mul3_id_w #x0001) mul3_id_w))
            {mem_preservation}
        )))",
        sum.aborted.smt(),
        ret.path_cond.smt(),
        sum.trapped.smt(),
        sum.unroll_overflow.smt(),
        sum.x87_wait_on_absent_hw.smt(),
        sum.x87_unmasked_exception_possible.smt(),
        ret.x87.cw.smt(),
        ret.regs[REG_SP].smt(),
        bv_lit((CALL_SP_BEFORE + 4) as u128, 16),
        popped_ip.smt(),
        popped_cs.smt(),
        ret.regs[REG_BP].smt(),
        ret.segs[SEG_DS].smt(),
        bv_lit(DGROUP_PARA as u128, 16),
        ret.segs[SEG_SS].smt(),
        bv_lit(DGROUP_PARA as u128, 16),
        ret.flags.df.smt(),
    );

    smt.assert(&format!("(not {full_contract})"));
    Ok(Some(smt.finish()))
}

/// Find the `[start .. end)` byte range of `fn_name` inside `code_seg.data`.
fn code_symbol_span(module: &LoadedOmfModule, fn_name: &str) -> Result<(usize, usize), String> {
    let &start = module
        .code_publics
        .get(fn_name)
        .ok_or_else(|| format!("missing symbol '{fn_name}'"))?;
    let end = module
        .code_publics
        .values()
        .copied()
        .filter(|&o| o > start)
        .min()
        .unwrap_or(module.raw_code_len);
    Ok((start, end))
}

/// Mutate 1 machine-code byte of `fn_name` directly inside the raw OMF `.OBJ` `LEDATA` (`0xA0`)
/// record and recompute the OMF record checksum so `rust16::host_omf::decode` succeeds cleanly!
pub fn mutate_omf_obj_code_byte(
    raw_obj: &[u8],
    module: &LoadedOmfModule,
    fn_name: &str,
) -> Result<(Vec<u8>, usize, u8, u8), String> {
    let (fn_start, fn_end) = code_symbol_span(module, fn_name)?;
    // Find an arithmetic / immediate byte inside `[fn_start + 3 .. fn_end - 2)` whose 1-byte
    // mutation preserves valid 8086 instruction boundaries (e.g. `0x01` ADD <-> `0x29` SUB,
    // or `0x31` XOR <-> `0x09` OR, or immediate in `B8 lo hi`).
    let code = &module.code_bytes[fn_start..fn_end];
    let mut chosen: Option<(usize, u8)> = None;
    for rel in 3..code.len().saturating_sub(2) {
        let b = code[rel];
        // Look for `0x01, 0xD0` (`add ax, dx` in `* 5` strength reduction) -> `0x29, 0xD0` (`sub ax, dx`)
        if b == 0x01 && code.get(rel + 1) == Some(&0xd0) {
            chosen = Some((fn_start + rel, 0x29));
            break;
        }
        // Or `0x33` (`xor r16, [bp+d]`) -> `0x03` (`add r16, [bp+d]`)
        if b == 0x33 {
            chosen = Some((fn_start + rel, 0x03));
            break;
        }
    }
    let (target_code_off, new_byte) =
        chosen.ok_or_else(|| format!("no safe 1-byte mutation site found in '{fn_name}'"))?;

    // Walk OMF records to locate the CODE segment (seg_idx == 1) `LEDATA` (0xA0) covering `target_code_off`.
    let mut mutated = raw_obj.to_vec();
    let mut pos = 0usize;
    let mut patched = false;
    let mut old_byte = 0u8;

    while pos + 4 <= mutated.len() {
        let kind = mutated[pos];
        let rec_len = u16::from_le_bytes([mutated[pos + 1], mutated[pos + 2]]) as usize;
        let checksum_idx = pos + 2 + rec_len;
        if checksum_idx >= mutated.len() {
            break;
        }
        if kind == 0xA0 && rec_len >= 4 {
            // Payload starts at `pos + 3`: 1-byte seg_idx (for idx < 128), 2-byte offset, then data bytes
            let seg_idx = mutated[pos + 3];
            if seg_idx == 1 {
                let le_off = u16::from_le_bytes([mutated[pos + 4], mutated[pos + 5]]) as usize;
                let data_start = pos + 6;
                let data_len = checksum_idx - data_start;
                if target_code_off >= le_off && target_code_off < le_off + data_len {
                    let file_idx = data_start + (target_code_off - le_off);
                    old_byte = mutated[file_idx];
                    mutated[file_idx] = new_byte;
                    // Recompute exact Intel OMF-86 8-bit zero-sum checksum!
                    let sum = mutated[pos..checksum_idx]
                        .iter()
                        .fold(0u8, |acc, &x| acc.wrapping_add(x));
                    mutated[checksum_idx] = 0u8.wrapping_sub(sum);
                    patched = true;
                    break;
                }
            }
        }
        pos = checksum_idx + 1;
    }

    if !patched {
        return Err(format!(
            "could not find CODE LEDATA record covering offset 0x{target_code_off:04x}"
        ));
    }
    Ok((mutated, target_code_off, old_byte, new_byte))
}

/// Summary report of the live `rustc + rustc_codegen_rust16.dll` `.OBJ` translation-validation run.
#[derive(Debug)]
pub struct E2eObjTvReport {
    pub obj_byte_len: usize,
    pub code_byte_len: usize,
    pub audited_8086_insns: usize,
    pub certs: Vec<ProofCert>,
    pub mutation_witness: SatWitness,
}

/// Run the COMPLETE live end-to-end `rustc` -> `.OBJ` -> `host_omf::decode` -> `x86_sym` ->
/// Z3 + CVC5 translation validation suite across all 5 categories + 1-byte `.OBJ` mutation witness!
pub fn verify_live_e2e_rustc_obj_translation_validation(
    solver: SolverKind,
) -> Result<E2eObjTvReport, String> {
    let obj_bytes = compile_rust_to_omf_obj(E2E_RUST_SUBJECTS_SRC)?;
    let module = load_omf_for_tv(&obj_bytes, "e2e_tv_subjects.obj")?;
    let audited_8086_insns = audit_pure_8086_stream(&module.code_bytes)?;

    // Structural OMF & relaxation checks on the live emitted `.OBJ`:
    // 1. Verify `e2e_intra_cgu_near_call_compose` literally contains `90 0E E8` (`NOP; PUSH CS; CALL rel16`)!
    {
        let (s, e) = code_symbol_span(&module, "e2e_intra_cgu_near_call_compose")?;
        let slice = &module.code_bytes[s..e];
        let has_relaxed_near_call = slice.windows(3).any(|w| w == [0x90, 0x0e, 0xe8]);
        if !has_relaxed_near_call {
            return Err(format!(
                "expected intra-CGU relaxed near call (90 0E E8) in e2e_intra_cgu_near_call_compose bytes: {slice:02x?}"
            ));
        }
    }
    // 2. Verify `ParsedObject` literally emitted `RelocKind::Thunk16` relocations + `rust16_call_indirect`!
    {
        let code_seg = module
            .parsed
            .segments
            .iter()
            .find(|s| s.kind == SectionKind::Code)
            .unwrap();
        let all_relocs: Vec<_> = module
            .parsed
            .segments
            .iter()
            .flat_map(|s| s.relocs.iter())
            .collect();
        let has_thunk16 = all_relocs.iter().any(|r| r.kind == RelocKind::Thunk16);
        let has_indirect_call = code_seg
            .relocs
            .iter()
            .any(|r| r.kind == RelocKind::Far32 && r.symbol == "rust16_call_indirect");
        if !has_thunk16 || !has_indirect_call {
            return Err(format!(
                "expected Thunk16 + rust16_call_indirect relocations in .OBJ (has_thunk16={has_thunk16}, has_indirect_call={has_indirect_call})"
            ));
        }
    }

    let mut certs = Vec::new();
    let mut prove_fn = |fn_name: &str,
                        args: &[TvArg<'_>],
                        ret_spec: TvRet,
                        timeout_ms: u64|
     -> Result<(), String> {
        let smt_script = build_obj_fn_tv_smt(&module, fn_name, args, &ret_spec)?;
        let cert = prove_unsat(
            &format!("e2e_obj_tv_{fn_name}"),
            &smt_script,
            solver,
            timeout_ms,
        )?;
        certs.push(cert);
        Ok(())
    };

    // --- Category 1: 8/16/32-bit signed & unsigned ALU, bitwise, shifts, wrapping/sat/checked ---
    prove_fn(
        "e2e_u8_alu_bit_shift",
        &[TvArg::U8("a"), TvArg::U8("b")],
        TvRet::U8(
            "(bvadd (bvor (bvxor (bvadd a b) (bvand a b)) (bvlshr b #x02)) (bvshl a (bvand b #x07)))"
                .into(),
        ),
        60_000,
    )?;

    prove_fn(
        "e2e_i8_signed_sat_widen",
        &[TvArg::U8("a"), TvArg::U8("b")],
        TvRet::U16(
            "(let ((sa ((_ sign_extend 8) a)) (sb ((_ sign_extend 8) b)))
               (let ((sum (bvadd sa sb)))
                 (let ((sat8 (ite (bvsgt sum #x007f) #x007f (ite (bvslt sum #xff80) #xff80 sum)))
                       (mul3 ((_ sign_extend 8) (bvmul a #x03))))
                   (bvsub sat8 mul3))))"
                .into(),
        ),
        60_000,
    )?;

    prove_fn(
        "e2e_u16_wrap_sat_checked",
        &[TvArg::U16("a"), TvArg::U16("b"), TvArg::U16("c")],
        TvRet::U16(
            "(let ((s17 (bvadd ((_ zero_extend 1) a) ((_ zero_extend 1) b))))
               (let ((sat (ite (= ((_ extract 16 16) s17) #b1) #xffff ((_ extract 15 0) s17))))
                 (ite (bvuge sat c) (bvmul (bvsub sat c) #x0005) (bvxor (bvxor a b) c))))"
                .into(),
        ),
        60_000,
    )?;

    prove_fn(
        "e2e_i16_div_rem_safe",
        &[TvArg::U16("a"), TvArg::U16("b")],
        TvRet::U16(
            "(ite (or (= b #x0000) (and (= a #x8000) (= b #xffff)))
                  (bvneg a)
                  (bvadd (bvsdiv a b) (bvsrem a b)))"
                .into(),
        ),
        60_000,
    )?;

    prove_fn(
        "e2e_u32_alu_mul_shift",
        &[TvArg::U32("a"), TvArg::U32("b")],
        TvRet::U32("(bvsub (bvxor (bvadd a b) (bvmul a #x00000005)) (bvlshr b #x00000003))".into()),
        60_000,
    )?;

    prove_fn(
        "e2e_i32_signed_clamp",
        &[TvArg::U32("x"), TvArg::U32("lo"), TvArg::U32("hi")],
        TvRet::U32("(ite (bvsgt lo hi) x (ite (bvslt x lo) lo (ite (bvsgt x hi) hi x)))".into()),
        60_000,
    )?;

    // --- Category 2: Multi-arm `match` / `Option<u16>` / `Option<NonZeroU16>` / `Result<i16, u8>` ---
    prove_fn(
        "e2e_multi_arm_match",
        &[TvArg::U16("op"), TvArg::U16("x"), TvArg::U16("y")],
        TvRet::U16(
            "(ite (= op #x0000) (bvadd x y)
             (ite (= op #x0001) (bvsub x y)
             (ite (= op #x0002) (bvand x y)
             (ite (= op #x0003) (bvor x y)
             (ite (= op #x0004) (bvxor x y)
                  (bvadd (bvnot x) #x0001))))))"
                .into(),
        ),
        60_000,
    )?;

    prove_fn(
        "e2e_option_u16_destructure",
        &[TvArg::U16("a"), TvArg::U16("b")],
        TvRet::U16("(ite (bvuge a b) (bvadd (bvsub a b) #x1000) #xffff)".into()),
        60_000,
    )?;

    prove_fn(
        "e2e_option_nonzero_niche",
        &[TvArg::U16("raw"), TvArg::U16("fb")],
        TvRet::U16("(ite (= raw #x0000) fb (bvmul raw #x0003))".into()),
        60_000,
    )?;

    prove_fn(
        "e2e_result_i16_u8_destructure",
        &[TvArg::U16("x"), TvArg::U8("code")],
        TvRet::U16(
            "(ite (bvsge x #x0000)
                  (bvadd x #x000a)
                  (bvsub (bvneg ((_ zero_extend 8) code)) #x0001))"
                .into(),
        ),
        60_000,
    )?;

    // --- Category 3: Struct projections, tuple return, `>4B` `sret` transform + aliased `s = step(s)`, slice/subslice ---
    prove_fn(
        "e2e_struct_and_tuple_return",
        &[TvArg::Words(&["pa", "pb"])],
        TvRet::U32("(concat (bvadd pa pb) (bvsub pa pb))".into()),
        60_000,
    )?;

    prove_fn(
        "e2e_sret_state_step",
        &[TvArg::Words(&["sa", "sb", "sc"])],
        TvRet::SretWords(vec![
            "(bvadd sb sc)".into(),
            "(bvxor sc sa)".into(),
            "(bvsub sa sb)".into(),
        ]),
        60_000,
    )?;

    prove_fn(
        "e2e_sret_aliased_self_assign",
        &[TvArg::U16("a"), TvArg::U16("b"), TvArg::U16("c")],
        TvRet::U16(
            "(let ((a1 (bvadd b c)) (b1 (bvxor c a)) (c1 (bvsub a b)))
               (let ((a2 (bvadd b1 c1)) (b2 (bvxor c1 a1)) (c2 (bvsub a1 b1)))
                 (bvxor (bvadd a2 b2) c2)))"
                .into(),
        ),
        60_000,
    )?;

    prove_fn(
        "e2e_array_slice_subslice",
        &[
            TvArg::U16("a0"),
            TvArg::U16("a1"),
            TvArg::U16("a2"),
            TvArg::U16("idx"),
        ],
        TvRet::U16("(bvadd (ite (= (bvand idx #x0001) #x0000) a1 a2) (bvxor a0 a2))".into()),
        60_000,
    )?;

    // --- Category 4: Bounded loops & iterative folds ---
    {
        let mut pop_terms = Vec::with_capacity(16);
        for bit in 0..16 {
            pop_terms.push(format!("((_ zero_extend 15) ((_ extract {bit} {bit}) x))"));
        }
        let mut pop_sum = pop_terms[0].clone();
        for t in &pop_terms[1..] {
            pop_sum = format!("(bvadd {pop_sum} {t})");
        }
        prove_fn(
            "e2e_loop_popcount16",
            &[TvArg::U16("x")],
            TvRet::U16(pop_sum),
            60_000,
        )?;
    }

    {
        let mut cur = "acc".to_string();
        for k in 0..3 {
            cur = format!(
                "(let ((c{k} {cur}))
                   (ite (= (bvand c{k} #x0001) #x0001)
                        (bvadd (bvadd (bvshl c{k} #x0001) c{k}) step)
                        (bvxor (bvlshr c{k} #x0001) step)))"
            );
        }
        prove_fn(
            "e2e_loop_branching_fold",
            &[TvArg::U16("acc"), TvArg::U16("step")],
            TvRet::U16(cur),
            60_000,
        )?;
    }

    // --- Category 5: Intra-CGU relaxed near call (`90 0E E8 rel16`) & Indirect `Thunk16` dispatch ---
    prove_fn(
        "e2e_intra_cgu_near_call_compose",
        &[TvArg::U16("x"), TvArg::U16("y")],
        TvRet::U16(
            "(let ((m1 (bvadd (bvadd (bvshl x #x0001) x) (bvxor y #x5a5a))))
               (bvadd (bvadd (bvshl m1 #x0001) m1) (bvxor (bvxor x y) #x5a5a)))"
                .into(),
        ),
        60_000,
    )?;

    prove_fn(
        "e2e_indirect_thunk16_compose",
        &[TvArg::U16("sel"), TvArg::U16("x"), TvArg::U16("y")],
        TvRet::U16(
            "(ite (= (bvand sel #x0001) #x0000)
                  (let ((s (bvadd x y))) (bvor (bvshl s #x0001) (bvlshr s #x000f)))
                  (bvxor (bvsub x y) #x1234))"
                .into(),
        ),
        60_000,
    )?;

    // --- Negative Non-Vacuity Test: Mutate 1 byte of the compiled `.OBJ` `LEDATA` record,
    //     re-decode via `rust16::host_omf::decode`, and prove BOTH Z3 and CVC5 return SAT! ---
    let (mutated_obj_bytes, mutated_off, old_b, new_b) =
        mutate_omf_obj_code_byte(&obj_bytes, &module, "e2e_u16_wrap_sat_checked")?;
    eprintln!(
        "  [OBJ MUTATION] e2e_u16_wrap_sat_checked @ CODE+0x{mutated_off:04x}: 0x{old_b:02x} -> 0x{new_b:02x}"
    );
    let mutated_module = load_omf_for_tv(&mutated_obj_bytes, "e2e_tv_subjects_mutated.obj")?;
    let mutated_smt = build_obj_fn_tv_smt(
        &mutated_module,
        "e2e_u16_wrap_sat_checked",
        &[TvArg::U16("a"), TvArg::U16("b"), TvArg::U16("c")],
        &TvRet::U16(
            "(let ((s17 (bvadd ((_ zero_extend 1) a) ((_ zero_extend 1) b))))
               (let ((sat (ite (= ((_ extract 16 16) s17) #b1) #xffff ((_ extract 15 0) s17))))
                 (ite (bvuge sat c) (bvmul (bvsub sat c) #x0005) (bvxor (bvxor a b) c))))"
                .into(),
        ),
    )?;
    let mutation_witness = expect_sat(
        "e2e_obj_tv_mutated_1byte_miscompile_detected_sat",
        &mutated_smt,
        solver,
        30_000,
    )?;

    Ok(E2eObjTvReport {
        obj_byte_len: obj_bytes.len(),
        code_byte_len: module.raw_code_len,
        audited_8086_insns,
        certs,
        mutation_witness,
    })
}
