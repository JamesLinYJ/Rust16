//! Toolchain setup, self-hosting seed build, backend dylib build, DOS sysroot
//! (`libcore` + `libcompiler_builtins` + `liballoc`) compilation, and environment diagnostics.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use crate::archive::pack_metadata_rlib;
use crate::patch::build_core_overlay;
use crate::paths::{
    TARGET_DOS16_TRIPLE, TARGET_DOS32_TRIPLE, ToolchainInfo, discover_toolchain, display_path,
    dylib_name, env_keep_paths, exe_name, find_dosbox_x, find_nasm_tools, zero_path_rustc_flags,
};
use crate::sha256::Sha256;

pub fn backend_dylib_path(root: &Path) -> PathBuf {
    root.join("backend")
        .join("target")
        .join("release")
        .join(dylib_name("rustc_codegen_rust16"))
}

pub fn sysroot_root_dir(root: &Path) -> PathBuf {
    root.join("target").join("sysroot")
}

pub fn dos16_target_dir(root: &Path) -> PathBuf {
    sysroot_root_dir(root)
        .join("lib")
        .join("rustlib")
        .join(TARGET_DOS16_TRIPLE)
}

pub fn dos_sysroot_dir(root: &Path) -> PathBuf {
    dos16_target_dir(root).join("lib")
}

pub fn dos32_target_dir(root: &Path) -> PathBuf {
    sysroot_root_dir(root)
        .join("lib")
        .join("rustlib")
        .join(TARGET_DOS32_TRIPLE)
}

pub fn dos32_sysroot_dir(root: &Path) -> PathBuf {
    dos32_target_dir(root).join("lib")
}

pub fn dos16_target_spec_path(root: &Path) -> PathBuf {
    let canonical = root
        .join("targets")
        .join(format!("{TARGET_DOS16_TRIPLE}.json"));
    if canonical.is_file() {
        canonical
    } else {
        root.join("backend").join("dos16.json")
    }
}

pub fn dos32_target_spec_path(root: &Path) -> PathBuf {
    let canonical = root
        .join("targets")
        .join(format!("{TARGET_DOS32_TRIPLE}.json"));
    if canonical.is_file() {
        canonical
    } else {
        root.join("backend").join("dos32.json")
    }
}

pub fn dos32_linker_script_path(root: &Path) -> PathBuf {
    let canonical = root
        .join("targets")
        .join(format!("{TARGET_DOS32_TRIPLE}.ld"));
    if canonical.is_file() {
        canonical
    } else {
        root.join("backend").join("dos32.ld")
    }
}

fn host_tool_path(root: &Path, canonical: &str, legacy: &str) -> PathBuf {
    let rel = root.join("target").join("release");
    let canon_p = rel.join(exe_name(canonical));
    if canon_p.is_file() {
        return canon_p;
    }
    let leg_p = rel.join(exe_name(legacy));
    if leg_p.is_file() {
        return leg_p;
    }
    canon_p
}

pub fn link16_path(root: &Path) -> PathBuf {
    host_tool_path(root, "rust16-link", "link16")
}

pub fn mkrt16_path(root: &Path) -> PathBuf {
    host_tool_path(root, "rust16-mkrt", "mkrt16")
}

pub fn bios16_path(root: &Path) -> PathBuf {
    host_tool_path(root, "rust16-bios", "bios16")
}

pub fn rust16_seed_path(root: &Path) -> PathBuf {
    host_tool_path(root, "rust16-seed", "rust16")
}

pub fn default_runtime_path(root: &Path) -> PathBuf {
    let crt0 = dos16_target_dir(root).join("crt0.obj");
    if crt0.is_file() {
        return crt0;
    }
    root.join("dist").join("RT.OBJ")
}

pub fn dist_runtime_path(root: &Path) -> PathBuf {
    root.join("dist").join("RT.OBJ")
}

fn run_checked(cmd: &mut Command, label: &str) -> Result<(), String> {
    let status = cmd
        .status()
        .map_err(|e| format!("failed to launch {label}: {e}"))?;
    if !status.success() {
        return Err(format!("{label} failed with {status}"));
    }
    Ok(())
}

/// Build host tools (`rust16-mkrt`, `rust16-link`, `rust16-seed`, `rust16-bios` and legacy aliases)
/// and generate `dist/RT.OBJ` + `target/sysroot/lib/rustlib/i8086-unknown-dos/crt0.obj`.
pub fn build_host_tools(root: &Path) -> Result<(), String> {
    eprintln!(
        "[rust16] Building host tools (rust16-mkrt, rust16-link, rust16-bios, rust16-seed)..."
    );
    let mut cmd = Command::new("cargo");
    cmd.current_dir(root)
        .env_remove("RUSTFLAGS")
        .env_remove("CARGO_ENCODED_RUSTFLAGS")
        .env_remove("CARGO_BUILD_RUSTFLAGS")
        .args(["build", "--release", "--locked"]);
    run_checked(&mut cmd, "cargo build --release --locked (root)")?;

    let dist = root.join("dist");
    fs::create_dir_all(&dist).map_err(|e| format!("creating {}: {e}", dist.display()))?;

    let rt_obj = dist_runtime_path(root);
    eprintln!(
        "[rust16] Generating {}...",
        display_path(&rt_obj, Some(root), env_keep_paths())
    );
    let mut mkrt = Command::new(mkrt16_path(root));
    mkrt.arg(&rt_obj);
    run_checked(&mut mkrt, "rust16-mkrt")?;

    let target_dir = dos16_target_dir(root);
    fs::create_dir_all(&target_dir)
        .map_err(|e| format!("creating {}: {e}", target_dir.display()))?;
    let crt0 = target_dir.join("crt0.obj");
    fs::copy(&rt_obj, &crt0)
        .map_err(|e| format!("syncing {} -> {}: {e}", rt_obj.display(), crt0.display()))?;
    Ok(())
}

/// Pure-Rust replacement for `scripts/seed.sh`: builds `dist/RT.OBJ`, `dist/RUST16.EXE`,
/// and `dist/LINK16.EXE` plus copies `TRI.RS` and `CRC.RS`.
pub fn build_seed(root: &Path) -> Result<(), String> {
    build_host_tools(root)?;
    let dist = root.join("dist");
    fs::copy(root.join("examples").join("tri.rs"), dist.join("TRI.RS"))
        .map_err(|e| format!("copying examples/tri.rs: {e}"))?;
    fs::copy(root.join("examples").join("crc.rs"), dist.join("CRC.RS"))
        .map_err(|e| format!("copying examples/crc.rs: {e}"))?;

    let common = fs::read(root.join("dos").join("common.rs"))
        .map_err(|e| format!("reading dos/common.rs: {e}"))?;
    let compile = fs::read(root.join("dos").join("compile.rs"))
        .map_err(|e| format!("reading dos/compile.rs: {e}"))?;
    let link = fs::read(root.join("dos").join("link.rs"))
        .map_err(|e| format!("reading dos/link.rs: {e}"))?;

    let mut cc_rs = Vec::with_capacity(common.len() + compile.len());
    cc_rs.extend_from_slice(&common);
    cc_rs.extend_from_slice(&compile);
    fs::write(dist.join("CC.RS"), &cc_rs).map_err(|e| format!("writing dist/CC.RS: {e}"))?;

    let mut ld_rs = Vec::with_capacity(common.len() + link.len());
    ld_rs.extend_from_slice(&common);
    ld_rs.extend_from_slice(&link);
    fs::write(dist.join("LD.RS"), &ld_rs).map_err(|e| format!("writing dist/LD.RS: {e}"))?;

    let rust16 = rust16_seed_path(root);
    let link16 = link16_path(root);
    let rt_obj = dist_runtime_path(root);

    eprintln!("[rust16] Compiling self-hosted CC.OBJ and LD.OBJ...");
    for part in ["CC", "LD"] {
        let mut cmd = Command::new(&rust16);
        cmd.arg(dist.join(format!("{part}.RS")))
            .arg("-o")
            .arg(dist.join(format!("{part}.OBJ")));
        run_checked(&mut cmd, &format!("rust16 {part}.RS"))?;
    }

    eprintln!("[rust16] Linking dist/RUST16.EXE and dist/LINK16.EXE...");
    let mut link_cc = Command::new(&link16);
    link_cc
        .arg(dist.join("CC.OBJ"))
        .arg(&rt_obj)
        .arg("-o")
        .arg(dist.join("RUST16.EXE"));
    run_checked(&mut link_cc, "link16 RUST16.EXE")?;

    let mut link_ld = Command::new(&link16);
    link_ld
        .arg(dist.join("LD.OBJ"))
        .arg(&rt_obj)
        .arg("-o")
        .arg(dist.join("LINK16.EXE"));
    run_checked(&mut link_ld, "link16 LINK16.EXE")?;

    eprintln!(
        "[rust16] Seed artifacts ready in {}",
        display_path(&dist, Some(root), env_keep_paths())
    );
    Ok(())
}

/// Build the `rustc_codegen_rust16` dylib using the selected nightly toolchain.
pub fn build_backend(root: &Path, tc: &ToolchainInfo) -> Result<PathBuf, String> {
    if !tc.has_rustc_dev {
        return Err(format!(
            "component `rustc-dev` is missing for toolchain `{}`.\n\
             Install it with:\n  rustup component add --toolchain {} rustc-dev rust-src llvm-tools-preview",
            tc.selector, tc.selector
        ));
    }

    eprintln!(
        "[rust16] Building codegen backend with {} ({})...",
        tc.release, tc.selector
    );
    let mut cmd = Command::new(&tc.cargo);
    cmd.current_dir(root)
        .env_remove("RUSTFLAGS")
        .env_remove("CARGO_ENCODED_RUSTFLAGS")
        .env_remove("CARGO_BUILD_RUSTFLAGS")
        .env("RUSTC", &tc.rustc)
        .env("RUSTUP_TOOLCHAIN", &tc.selector)
        .args([
            "rustc",
            "--manifest-path",
            "backend/Cargo.toml",
            "--release",
            "--locked",
            "--",
        ])
        .arg("-L")
        .arg(format!("native={}", tc.sysroot.join("lib").display()));

    if cfg!(windows) {
        // On Windows MSVC, rustc_driver DLL lives in `<sysroot>/bin`.
        cmd.arg("-L")
            .arg(format!("native={}", tc.sysroot.join("bin").display()));
    }

    run_checked(&mut cmd, "cargo rustc backend")?;

    let dylib = backend_dylib_path(root);
    if !dylib.is_file() {
        return Err(format!(
            "backend build succeeded but {} was not found",
            dylib.display()
        ));
    }
    Ok(dylib)
}

fn find_compiler_builtins_lib_rs(overlay_lib: &Path) -> Result<PathBuf, String> {
    let candidates = [
        overlay_lib
            .join("compiler-builtins")
            .join("compiler-builtins")
            .join("src")
            .join("lib.rs"),
        overlay_lib
            .join("compiler-builtins")
            .join("src")
            .join("lib.rs"),
    ];
    for cand in &candidates {
        if cand.is_file() {
            return Ok(cand.clone());
        }
    }
    Err(format!(
        "could not locate compiler-builtins lib.rs under {}",
        overlay_lib.join("compiler-builtins").display()
    ))
}

fn hash_framed(h: &mut Sha256, tag: &[u8], data: &[u8]) {
    h.update(tag);
    h.update(&(data.len() as u64).to_le_bytes());
    h.update(data);
}

pub fn sysroot_fingerprint(
    root: &Path,
    tc: &ToolchainInfo,
    backend_dylib: &Path,
    keep_paths: bool,
) -> Result<String, String> {
    let mut h = Sha256::new();
    h.update(b"rust16-sysroot-i8086-v7\n");
    hash_framed(&mut h, b":tc:", tc.version_verbose.as_bytes());
    hash_framed(&mut h, b":kp:", if keep_paths { b"1" } else { b"0" });
    for p in [
        root.join("backend").join("rust-src.patch"),
        dos16_target_spec_path(root),
        backend_dylib.to_path_buf(),
    ] {
        let bytes =
            fs::read(&p).map_err(|e| format!("reading {} for fingerprint: {e}", p.display()))?;
        hash_framed(&mut h, b":file:", &bytes);
    }
    Ok(h.finalize_hex())
}

/// Build patched `core` + `compiler_builtins` + `alloc` metadata archives in
/// `target/sysroot/lib/rustlib/i8086-unknown-dos/lib/`.
pub fn build_sysroot(
    root: &Path,
    tc: &ToolchainInfo,
    backend_dylib: &Path,
    force: bool,
    keep_paths: bool,
) -> Result<PathBuf, String> {
    if !tc.has_rust_src {
        return Err(format!(
            "component `rust-src` is missing for toolchain `{}`.\n\
             Install it with:\n  rustup component add --toolchain {} rust-src",
            tc.selector, tc.selector
        ));
    }

    let target_dir = dos16_target_dir(root);
    let lib_dir = dos_sysroot_dir(root);
    fs::create_dir_all(&lib_dir).map_err(|e| format!("creating {}: {e}", lib_dir.display()))?;

    let target_spec = dos16_target_spec_path(root);
    let fp = sysroot_fingerprint(root, tc, backend_dylib, keep_paths)?;
    let fp_file = target_dir.join("fingerprint.txt");
    let core_rlib = lib_dir.join("libcore.rlib");
    let cb_rlib = lib_dir.join("libcompiler_builtins.rlib");
    let alloc_rlib = lib_dir.join("liballoc.rlib");

    let rt_dist = dist_runtime_path(root);
    let crt0 = target_dir.join("crt0.obj");
    if rt_dist.is_file() {
        let _ = fs::copy(&rt_dist, &crt0);
    }
    if target_spec.is_file() {
        let _ = fs::copy(&target_spec, target_dir.join("target.json"));
    }

    if !force
        && core_rlib.is_file()
        && cb_rlib.is_file()
        && alloc_rlib.is_file()
        && fs::read_to_string(&fp_file).ok().as_deref().map(str::trim) == Some(fp.as_str())
    {
        eprintln!(
            "[rust16] {TARGET_DOS16_TRIPLE} sysroot is up to date ({}). Use --force to rebuild.",
            display_path(&lib_dir, Some(root), keep_paths)
        );
        write_sysroot_meta(&target_dir, tc, backend_dylib, &fp)?;
        return Ok(lib_dir);
    }

    // Invalidate previous fingerprint before mutating sysroot so an interrupted rebuild
    // is never mistakenly treated as up to date.
    let _ = fs::remove_file(&fp_file);

    eprintln!(
        "[rust16] Building patched core/alloc source overlay in {}...",
        display_path(&target_dir, Some(root), keep_paths)
    );
    let patch_path = root.join("backend").join("rust-src.patch");
    let notes = build_core_overlay(&tc.rust_src_library(), &target_dir, &patch_path)?;
    for note in &notes {
        eprintln!("[rust16] patch note: {note}");
    }

    let overlay_lib = target_dir.join("library");
    let zp_flags = zero_path_rustc_flags(
        root,
        Some(&tc.sysroot),
        &[target_dir.as_path(), overlay_lib.as_path()],
        keep_paths,
        false,
    );

    let core_src = overlay_lib.join("core").join("src").join("lib.rs");
    let core_rmeta = lib_dir.join("libcore.rmeta");
    let cb_src = find_compiler_builtins_lib_rs(&overlay_lib)?;
    let cb_rmeta = lib_dir.join("libcompiler_builtins.rmeta");
    let alloc_src = overlay_lib.join("alloc").join("src").join("lib.rs");
    let alloc_rmeta = lib_dir.join("liballoc.rmeta");

    eprintln!("[rust16] Compiling libcore metadata for {TARGET_DOS16_TRIPLE}...");
    let mut cmd_core = Command::new(&tc.rustc);
    cmd_core
        .current_dir(root)
        .arg("--edition=2024")
        .arg(format!("-Zcodegen-backend={}", backend_dylib.display()))
        .arg("-Zunstable-options")
        .arg("--target")
        .arg(&target_spec)
        .args(&zp_flags)
        .args([
            "--crate-name",
            "core",
            "--crate-type",
            "rlib",
            "--emit=metadata",
            "-Zalways-encode-mir",
            "--cfg",
            r#"feature="optimize_for_size""#,
            "-Copt-level=s",
            "-Cdebug-assertions=off",
            "-Coverflow-checks=off",
            "-Cpanic=abort",
            "-Zmir-opt-level=4",
            "--cap-lints",
            "allow",
        ])
        .arg(&core_src)
        .arg("-o")
        .arg(&core_rmeta);
    if keep_paths {
        cmd_core.env("RUST16_KEEP_PATHS", "1");
    } else {
        cmd_core.env_remove("RUST16_KEEP_PATHS");
    }
    run_checked(&mut cmd_core, "rustc libcore")?;

    eprintln!(
        "[rust16] Compiling libcompiler_builtins metadata (with MIR) for {TARGET_DOS16_TRIPLE}..."
    );
    let mut cmd_cb = Command::new(&tc.rustc);
    cmd_cb
        .current_dir(root)
        .arg("--edition=2024")
        .arg(format!("-Zcodegen-backend={}", backend_dylib.display()))
        .arg("-Zunstable-options")
        .arg("--target")
        .arg(&target_spec)
        .args(&zp_flags)
        .args([
            "--crate-name",
            "compiler_builtins",
            "--crate-type",
            "rlib",
            "--emit=metadata",
            "-Zalways-encode-mir",
            "--extern",
        ])
        .arg(format!("core={}", core_rmeta.display()))
        .args([
            "--cfg",
            r#"feature="compiler-builtins""#,
            "--cfg",
            r#"feature="unmangled-names""#,
            "-Copt-level=s",
            "-Cdebug-assertions=off",
            "-Coverflow-checks=off",
            "-Cpanic=abort",
            "-Zmir-opt-level=4",
            "--cap-lints",
            "allow",
        ])
        .arg(&cb_src)
        .arg("-o")
        .arg(&cb_rmeta);
    if keep_paths {
        cmd_cb.env("RUST16_KEEP_PATHS", "1");
    } else {
        cmd_cb.env_remove("RUST16_KEEP_PATHS");
    }
    run_checked(&mut cmd_cb, "rustc libcompiler_builtins")?;

    eprintln!("[rust16] Compiling liballoc metadata (with MIR) for {TARGET_DOS16_TRIPLE}...");
    let mut cmd_alloc = Command::new(&tc.rustc);
    cmd_alloc
        .current_dir(root)
        .arg("--edition=2024")
        .arg(format!("-Zcodegen-backend={}", backend_dylib.display()))
        .arg("-Zunstable-options")
        .arg("--target")
        .arg(&target_spec)
        .args(&zp_flags)
        .args([
            "--crate-name",
            "alloc",
            "--crate-type",
            "rlib",
            "--emit=metadata",
            "-Zalways-encode-mir",
            "--extern",
        ])
        .arg(format!("core={}", core_rmeta.display()))
        .arg("--extern")
        .arg(format!("compiler_builtins={}", cb_rmeta.display()))
        .args([
            "--cfg",
            r#"feature="optimize_for_size""#,
            "-Copt-level=s",
            "-Cdebug-assertions=off",
            "-Coverflow-checks=off",
            "-Cpanic=abort",
            "-Zmir-opt-level=4",
            "--cap-lints",
            "allow",
        ])
        .arg(&alloc_src)
        .arg("-o")
        .arg(&alloc_rmeta);
    if keep_paths {
        cmd_alloc.env("RUST16_KEEP_PATHS", "1");
    } else {
        cmd_alloc.env_remove("RUST16_KEEP_PATHS");
    }
    run_checked(&mut cmd_alloc, "rustc liballoc")?;

    pack_metadata_rlib(&core_rmeta)?;
    pack_metadata_rlib(&cb_rmeta)?;
    pack_metadata_rlib(&alloc_rmeta)?;
    write_sysroot_meta(&target_dir, tc, backend_dylib, &fp)?;

    eprintln!(
        "[rust16] {TARGET_DOS16_TRIPLE} sysroot ready at {}",
        display_path(&lib_dir, Some(root), keep_paths)
    );
    Ok(lib_dir)
}

pub fn dos32_sysroot_fingerprint(
    root: &Path,
    tc: &ToolchainInfo,
    keep_paths: bool,
) -> Result<String, String> {
    let mut h = Sha256::new();
    h.update(b"rust16-sysroot-i386-v3\n");
    hash_framed(&mut h, b":tc:", tc.version_verbose.as_bytes());
    hash_framed(&mut h, b":kp:", if keep_paths { b"1" } else { b"0" });
    let spec = dos32_target_spec_path(root);
    let spec_bytes = fs::read(&spec)
        .map_err(|e| format!("reading {} for dos32 fingerprint: {e}", spec.display()))?;
    hash_framed(&mut h, b":spec:", &spec_bytes);
    let ld = dos32_linker_script_path(root);
    if ld.is_file() {
        let ld_bytes = fs::read(&ld)
            .map_err(|e| format!("reading {} for dos32 fingerprint: {e}", ld.display()))?;
        hash_framed(&mut h, b":ld:", &ld_bytes);
    }
    Ok(h.finalize_hex())
}

/// Build LLVM-compiled 32-bit protected-mode `core` + `compiler_builtins` + `alloc`
/// `.rlib`s in `target/sysroot/lib/rustlib/i386-unknown-dos/lib/`.
pub fn build_dos32_sysroot(
    root: &Path,
    tc: &ToolchainInfo,
    force: bool,
    keep_paths: bool,
) -> Result<PathBuf, String> {
    if !tc.has_rust_src {
        return Err(format!(
            "component `rust-src` is missing for toolchain `{}`.\n\
             Install it with:\n  rustup component add --toolchain {} rust-src",
            tc.selector, tc.selector
        ));
    }
    let target_spec = dos32_target_spec_path(root);
    if !target_spec.is_file() {
        return Err(format!(
            "32-bit target spec not found: {}",
            target_spec.display()
        ));
    }

    let target_dir = dos32_target_dir(root);
    let lib_dir = dos32_sysroot_dir(root);
    fs::create_dir_all(&lib_dir).map_err(|e| format!("creating {}: {e}", lib_dir.display()))?;

    let _ = fs::copy(&target_spec, target_dir.join("target.json"));
    let ld_src = dos32_linker_script_path(root);
    if ld_src.is_file() {
        let _ = fs::copy(&ld_src, target_dir.join("link.ld"));
    }

    let fp = dos32_sysroot_fingerprint(root, tc, keep_paths)?;
    let fp_file = target_dir.join("fingerprint.txt");
    let core_rlib = lib_dir.join("libcore.rlib");
    let cb_rlib = lib_dir.join("libcompiler_builtins.rlib");
    let alloc_rlib = lib_dir.join("liballoc.rlib");

    if !force
        && core_rlib.is_file()
        && cb_rlib.is_file()
        && alloc_rlib.is_file()
        && fs::read_to_string(&fp_file).ok().as_deref().map(str::trim) == Some(fp.as_str())
    {
        eprintln!(
            "[rust16] {TARGET_DOS32_TRIPLE} sysroot is up to date ({}). Use --force to rebuild.",
            display_path(&lib_dir, Some(root), keep_paths)
        );
        write_dos32_sysroot_meta(&target_dir, tc, &fp)?;
        return Ok(lib_dir);
    }

    let _ = fs::remove_file(&fp_file);

    let rust_src_lib = tc.rust_src_library();
    let zp_flags = zero_path_rustc_flags(
        root,
        Some(&tc.sysroot),
        &[target_dir.as_path(), rust_src_lib.as_path()],
        keep_paths,
        true,
    );
    let core_src = rust_src_lib.join("core").join("src").join("lib.rs");
    let cb_src = find_compiler_builtins_lib_rs(&rust_src_lib)?;
    let alloc_src = rust_src_lib.join("alloc").join("src").join("lib.rs");

    eprintln!("[rust16] Compiling libcore.rlib for {TARGET_DOS32_TRIPLE} (i386 PM)...");
    let mut cmd_core = Command::new(&tc.rustc);
    cmd_core
        .current_dir(root)
        .arg("--edition=2024")
        .arg("-Zunstable-options")
        .arg("--target")
        .arg(&target_spec)
        .args(&zp_flags)
        .args([
            "--crate-name",
            "core",
            "--crate-type",
            "rlib",
            "--cfg",
            r#"feature="optimize_for_size""#,
            "-Copt-level=s",
            "-Cdebug-assertions=off",
            "-Coverflow-checks=off",
            "-Cpanic=abort",
            "--cap-lints",
            "allow",
        ])
        .arg(&core_src)
        .arg("-o")
        .arg(&core_rlib);
    run_checked(&mut cmd_core, "rustc dos32 libcore")?;

    eprintln!(
        "[rust16] Compiling libcompiler_builtins.rlib for {TARGET_DOS32_TRIPLE} (i386 PM)..."
    );
    let mut cmd_cb = Command::new(&tc.rustc);
    cmd_cb
        .current_dir(root)
        .arg("--edition=2024")
        .arg("-Zunstable-options")
        .arg("--target")
        .arg(&target_spec)
        .args(&zp_flags)
        .args([
            "--crate-name",
            "compiler_builtins",
            "--crate-type",
            "rlib",
            "--extern",
        ])
        .arg(format!("core={}", core_rlib.display()))
        .args([
            "--cfg",
            r#"feature="compiler-builtins""#,
            "--cfg",
            r#"feature="unmangled-names""#,
            "--cfg",
            r#"feature="mem""#,
            "--cfg",
            "mem_unaligned",
            "--cfg",
            "x86_no_sse2",
            "--cfg",
            "intrinsics_enabled",
            "--cfg",
            "optimizations_enabled",
            "-Copt-level=s",
            "-Cdebug-assertions=off",
            "-Coverflow-checks=off",
            "-Cpanic=abort",
            "--cap-lints",
            "allow",
        ])
        .arg(&cb_src)
        .arg("-o")
        .arg(&cb_rlib);
    run_checked(&mut cmd_cb, "rustc dos32 libcompiler_builtins")?;

    eprintln!("[rust16] Compiling liballoc.rlib for {TARGET_DOS32_TRIPLE} (i386 PM)...");
    let mut cmd_alloc = Command::new(&tc.rustc);
    cmd_alloc
        .current_dir(root)
        .arg("--edition=2024")
        .arg("-Zunstable-options")
        .arg("--target")
        .arg(&target_spec)
        .args(&zp_flags)
        .args(["--crate-name", "alloc", "--crate-type", "rlib", "--extern"])
        .arg(format!("core={}", core_rlib.display()))
        .arg("--extern")
        .arg(format!("compiler_builtins={}", cb_rlib.display()))
        .args([
            "--cfg",
            r#"feature="optimize_for_size""#,
            "-Copt-level=s",
            "-Cdebug-assertions=off",
            "-Coverflow-checks=off",
            "-Cpanic=abort",
            "--cap-lints",
            "allow",
        ])
        .arg(&alloc_src)
        .arg("-o")
        .arg(&alloc_rlib);
    run_checked(&mut cmd_alloc, "rustc dos32 liballoc")?;

    write_dos32_sysroot_meta(&target_dir, tc, &fp)?;
    eprintln!(
        "[rust16] {TARGET_DOS32_TRIPLE} sysroot ready at {}",
        display_path(&lib_dir, Some(root), keep_paths)
    );
    Ok(lib_dir)
}

fn write_dos32_sysroot_meta(out: &Path, tc: &ToolchainInfo, fp: &str) -> Result<(), String> {
    fs::write(
        out.join("sysroot.path"),
        format!("{}\n", tc.sysroot.display()),
    )
    .map_err(|e| format!("writing dos32 sysroot.path: {e}"))?;
    fs::write(out.join("toolchain.name"), format!("{}\n", tc.selector))
        .map_err(|e| format!("writing dos32 toolchain.name: {e}"))?;
    fs::write(out.join("fingerprint.txt"), format!("{fp}\n"))
        .map_err(|e| format!("writing dos32 fingerprint.txt: {e}"))?;
    Ok(())
}

fn write_sysroot_meta(
    out: &Path,
    tc: &ToolchainInfo,
    backend_dylib: &Path,
    fp: &str,
) -> Result<(), String> {
    fs::write(
        out.join("backend.path"),
        format!("{}\n", backend_dylib.display()),
    )
    .map_err(|e| format!("writing backend.path: {e}"))?;
    fs::write(
        out.join("sysroot.path"),
        format!("{}\n", tc.sysroot.display()),
    )
    .map_err(|e| format!("writing sysroot.path: {e}"))?;
    fs::write(out.join("toolchain.name"), format!("{}\n", tc.selector))
        .map_err(|e| format!("writing toolchain.name: {e}"))?;
    fs::write(out.join("fingerprint.txt"), format!("{fp}\n"))
        .map_err(|e| format!("writing fingerprint.txt: {e}"))?;
    Ok(())
}

/// Full one-command toolchain setup: root tools + RT.OBJ (+ optional seed) + backend + DOS sysroot.
/// When `sysroot_only` is true, skips rebuilding host tools and backend plugin and only refreshes
/// `target/dos-sysroot` using the existing backend plugin.
pub fn setup(
    root: &Path,
    toolchain_override: Option<&str>,
    force: bool,
    seed: bool,
    sysroot_only: bool,
    keep_paths: bool,
) -> Result<(), String> {
    let tc = discover_toolchain(toolchain_override)?;
    let backend = if sysroot_only {
        let dylib = backend_dylib_path(root);
        if !dylib.is_file() {
            return Err(format!(
                "backend plugin not found at {}; run `cargo-rust16 setup` without --sysroot-only",
                dylib.display()
            ));
        }
        dylib
    } else {
        if seed {
            build_seed(root)?;
        } else {
            build_host_tools(root)?;
        }
        build_backend(root, &tc)?
    };
    build_sysroot(root, &tc, &backend, force, keep_paths)?;
    if dos32_target_spec_path(root).is_file() {
        build_dos32_sysroot(root, &tc, force, keep_paths)?;
    }
    // Clean up legacy pre-rustlib sysroot directories if still present on disk.
    for obsolete in ["dos-sysroot", "dos32-sysroot"] {
        let p = root.join("target").join(obsolete);
        if p.is_dir() {
            let _ = fs::remove_dir_all(&p);
        }
    }
    eprintln!(
        "[rust16] Setup complete! Toolchain ready at {}.",
        display_path(&sysroot_root_dir(root), Some(root), keep_paths)
    );
    Ok(())
}

/// Print a clean diagnostic of the entire `rust16` environment.
pub fn check_env(root: &Path, toolchain_override: Option<&str>) -> i32 {
    println!("rust16 environment check");
    println!("  repo root        : {}", root.display());

    let mut ready = true;
    let dylib = backend_dylib_path(root);
    let dos16_dir = dos16_target_dir(root);
    let dos16_lib = dos_sysroot_dir(root);
    let dos16_spec = dos16_target_spec_path(root);
    let dos32_dir = dos32_target_dir(root);
    let dos32_lib = dos32_sysroot_dir(root);
    let dos32_spec = dos32_target_spec_path(root);
    let has_dos32_spec = dos32_spec.is_file();

    match discover_toolchain(toolchain_override) {
        Ok(tc) => {
            println!(
                "  [OK] toolchain   : {} ({} / {}, host {})",
                tc.selector,
                tc.release,
                &tc.commit_hash[..tc.commit_hash.len().min(9)],
                tc.host
            );
            println!("       sysroot     : {}", tc.sysroot.display());
            if let Ok(built_sysroot) = fs::read_to_string(dos16_dir.join("sysroot.path")) {
                let built_sysroot = built_sysroot.trim();
                if !built_sysroot.is_empty() && Path::new(built_sysroot) != tc.sysroot.as_path() {
                    println!(
                        "  [STALE] sysroot  : built for {} (run `cargo-rust16 setup` to rebuild for {})",
                        built_sysroot, tc.selector
                    );
                    ready = false;
                }
            }
            let keep_paths = env_keep_paths();
            if dylib.is_file()
                && dos16_lib.join("libcore.rlib").is_file()
                && let Ok(expected_fp) = sysroot_fingerprint(root, &tc, &dylib, keep_paths)
            {
                let stored_fp = fs::read_to_string(dos16_dir.join("fingerprint.txt"))
                    .ok()
                    .map(|s| s.trim().to_string());
                if stored_fp.as_deref() != Some(expected_fp.as_str()) {
                    println!(
                        "  [STALE] {TARGET_DOS16_TRIPLE}: backend/target.json/patch/toolchain changed (run `cargo-rust16 setup`)"
                    );
                    ready = false;
                }
            }
            if has_dos32_spec
                && dos32_lib.join("libcore.rlib").is_file()
                && let Ok(expected_fp32) = dos32_sysroot_fingerprint(root, &tc, keep_paths)
            {
                let stored_fp32 = fs::read_to_string(dos32_dir.join("fingerprint.txt"))
                    .ok()
                    .map(|s| s.trim().to_string());
                if stored_fp32.as_deref() != Some(expected_fp32.as_str()) {
                    println!(
                        "  [STALE] {TARGET_DOS32_TRIPLE}: target.json/link.ld/toolchain changed (run `cargo-rust16 setup`)"
                    );
                    ready = false;
                }
            }
            if tc.has_rustc_dev {
                println!("  [OK] rustc-dev   : installed");
            } else {
                println!(
                    "  [MISSING] rustc-dev (run: rustup component add --toolchain {} rustc-dev)",
                    tc.selector
                );
                ready = false;
            }
            if tc.has_rust_src {
                println!("  [OK] rust-src    : installed");
            } else {
                println!(
                    "  [MISSING] rust-src (run: rustup component add --toolchain {} rust-src)",
                    tc.selector
                );
                ready = false;
            }
            if tc.has_llvm_tools {
                println!("  [OK] llvm-tools  : installed");
            } else {
                println!("  [OPT] llvm-tools : not installed (optional)");
            }
            match tc.rust_lld() {
                Some(p) => println!("  [OK] rust-lld    : {}", p.display()),
                None if has_dos32_spec => {
                    println!("  [MISSING] rust-lld (required for --hybrid 32-bit PM linking)");
                    ready = false;
                }
                None => println!("  [OPT] rust-lld   : not found (optional)"),
            }
            if let Some(p) = tc.llvm_objcopy() {
                println!("  [OK] objcopy     : {}", p.display());
            }
        }
        Err(e) => {
            println!("  [MISSING] toolchain: {e}");
            ready = false;
        }
    }

    let mut checks: Vec<(&str, PathBuf)> = vec![
        ("rust16-mkrt", mkrt16_path(root)),
        ("rust16-link", link16_path(root)),
        ("rust16-bios", bios16_path(root)),
        ("rust16-seed", rust16_seed_path(root)),
        ("RT.OBJ / crt0", default_runtime_path(root)),
        ("backend plugin", dylib),
        ("i8086 target", dos16_spec),
        ("i8086 libcore", dos16_lib.join("libcore.rlib")),
        (
            "i8086 compiler_builtins",
            dos16_lib.join("libcompiler_builtins.rlib"),
        ),
        ("i8086 liballoc", dos16_lib.join("liballoc.rlib")),
    ];
    if has_dos32_spec {
        checks.push(("i386 target", dos32_spec));
        checks.push(("i386 link.ld", dos32_linker_script_path(root)));
        checks.push(("i386 libcore", dos32_lib.join("libcore.rlib")));
        checks.push((
            "i386 compiler_builtins",
            dos32_lib.join("libcompiler_builtins.rlib"),
        ));
        checks.push(("i386 liballoc", dos32_lib.join("liballoc.rlib")));
    }
    for (label, path) in checks {
        if path.is_file() {
            println!("  [OK] {:<12}: {}", label, path.display());
        } else {
            println!(
                "  [MISSING] {:<7}: {} (run: cargo-rust16 setup)",
                label,
                path.display()
            );
            ready = false;
        }
    }

    match find_dosbox_x(None) {
        Some(p) => println!("  [OK] DOSBox-X    : {}", p.display()),
        None => {
            println!("  [OPT] DOSBox-X   : not found (set DOSBOX_X or install DOSBox-X for `run`)")
        }
    }

    let (nasm, ndisasm) = find_nasm_tools();
    match (nasm, ndisasm) {
        (Some(n), Some(nd)) => {
            println!("  [OK] NASM        : {}", n.display());
            println!("  [OK] ndisasm     : {}", nd.display());
        }
        (Some(n), None) => println!("  [OK] NASM        : {}", n.display()),
        (None, Some(nd)) => println!("  [OK] ndisasm     : {}", nd.display()),
        (None, None) => println!("  [OPT] NASM       : not found (optional)"),
    }

    if ready { 0 } else { 1 }
}
