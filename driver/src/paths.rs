//! Cross-platform discovery for the `rust16` checkout, Rust nightly toolchain,
//! DOSBox-X, NASM/ndisasm, and Cargo manifests.

use std::env;
use std::path::{Path, PathBuf};
use std::process::Command;

pub const DEFAULT_TOOLCHAIN: &str = "nightly";
pub const TARGET_DOS16_TRIPLE: &str = "i8086-unknown-dos";
pub const TARGET_DOS32_TRIPLE: &str = "i386-unknown-dos";
pub const TARGET_HYBRID_DIR: &str = "i386-unknown-dos-hybrid";

pub fn exe_name(base: &str) -> String {
    if cfg!(windows) {
        format!("{base}.exe")
    } else {
        base.to_string()
    }
}

pub fn dylib_name(base: &str) -> String {
    if cfg!(windows) {
        format!("{base}.dll")
    } else if cfg!(target_os = "macos") {
        format!("lib{base}.dylib")
    } else {
        format!("lib{base}.so")
    }
}

fn is_rust16_root(dir: &Path) -> bool {
    (dir.join("targets")
        .join(format!("{TARGET_DOS16_TRIPLE}.json"))
        .is_file()
        || dir.join("backend").join("dos16.json").is_file())
        && dir.join("Cargo.toml").is_file()
        && dir.join("src").is_dir()
}

/// Locate the `rust16` repository root from `RUST16_ROOT`, executable location,
/// compile-time `CARGO_MANIFEST_DIR`, or current working directory.
pub fn find_repo_root() -> Result<PathBuf, String> {
    if let Some(env_root) = env::var_os("RUST16_ROOT") {
        let p = PathBuf::from(env_root);
        if is_rust16_root(&p) {
            return Ok(p);
        }
        return Err(format!(
            "RUST16_ROOT={} does not contain backend/dos16.json",
            p.display()
        ));
    }

    if let Ok(exe) = env::current_exe() {
        for anc in exe.ancestors() {
            if is_rust16_root(anc) {
                return Ok(anc.to_path_buf());
            }
        }
    }

    if let Some(manifest_dir) = option_env!("CARGO_MANIFEST_DIR") {
        for anc in Path::new(manifest_dir).ancestors() {
            if is_rust16_root(anc) {
                return Ok(anc.to_path_buf());
            }
        }
    }

    if let Ok(cwd) = env::current_dir() {
        for anc in cwd.ancestors() {
            if is_rust16_root(anc) {
                return Ok(anc.to_path_buf());
            }
        }
    }

    Err("could not locate rust16 repository root; set RUST16_ROOT=/path/to/rust16".into())
}

#[derive(Debug, Clone)]
pub struct ToolchainInfo {
    pub selector: String,
    pub sysroot: PathBuf,
    pub rustc: PathBuf,
    pub cargo: PathBuf,
    pub version_verbose: String,
    pub release: String,
    pub commit_hash: String,
    pub host: String,
    pub has_rust_src: bool,
    pub has_rustc_dev: bool,
    pub has_llvm_tools: bool,
}

impl ToolchainInfo {
    pub fn rust_src_library(&self) -> PathBuf {
        self.sysroot
            .join("lib")
            .join("rustlib")
            .join("src")
            .join("rust")
            .join("library")
    }

    pub fn rustlib_host_bin(&self) -> PathBuf {
        self.sysroot
            .join("lib")
            .join("rustlib")
            .join(&self.host)
            .join("bin")
    }

    pub fn rust_lld(&self) -> Option<PathBuf> {
        let p = self.rustlib_host_bin().join(exe_name("rust-lld"));
        p.is_file().then_some(p)
    }

    pub fn llvm_objcopy(&self) -> Option<PathBuf> {
        let bin = self.rustlib_host_bin();
        for tool in ["llvm-objcopy", "rust-objcopy"] {
            let p = bin.join(exe_name(tool));
            if p.is_file() {
                return Some(p);
            }
        }
        None
    }
}

pub fn resolve_toolchain_selector(cli_override: Option<&str>) -> String {
    if let Some(tc) = cli_override
        && !tc.trim().is_empty()
    {
        return tc.trim().to_string();
    }
    if let Ok(tc) = env::var("RUST16_TOOLCHAIN")
        && !tc.trim().is_empty()
    {
        return tc.trim().to_string();
    }
    DEFAULT_TOOLCHAIN.to_string()
}

pub fn discover_toolchain(cli_override: Option<&str>) -> Result<ToolchainInfo, String> {
    let selector = resolve_toolchain_selector(cli_override);
    let sysroot = if let Some(explicit) = env::var_os("RUST16_SYSROOT") {
        let p = PathBuf::from(explicit);
        if !p.is_dir() {
            return Err(format!("RUST16_SYSROOT does not exist: {}", p.display()));
        }
        p
    } else {
        query_rustup_sysroot(&selector)?
    };

    let rustc = sysroot.join("bin").join(exe_name("rustc"));
    let cargo = sysroot.join("bin").join(exe_name("cargo"));
    if !rustc.is_file() {
        return Err(format!("rustc not found in sysroot: {}", rustc.display()));
    }
    if !cargo.is_file() {
        return Err(format!("cargo not found in sysroot: {}", cargo.display()));
    }

    let out = Command::new(&rustc)
        .arg("-vV")
        .output()
        .map_err(|e| format!("running {} -vV: {e}", rustc.display()))?;
    if !out.status.success() {
        return Err(format!(
            "{} -vV failed: {}",
            rustc.display(),
            String::from_utf8_lossy(&out.stderr)
        ));
    }
    let version_verbose = String::from_utf8_lossy(&out.stdout).into_owned();
    let release = extract_kv(&version_verbose, "release:").unwrap_or_default();
    let commit_hash = extract_kv(&version_verbose, "commit-hash:").unwrap_or_default();
    let host = extract_kv(&version_verbose, "host:").unwrap_or_default();

    let has_rust_src = sysroot
        .join("lib")
        .join("rustlib")
        .join("src")
        .join("rust")
        .join("library")
        .join("core")
        .join("src")
        .join("lib.rs")
        .is_file();

    let rustlib_host = sysroot.join("lib").join("rustlib").join(&host);
    let has_rustc_dev = dir_contains_prefix(&rustlib_host.join("lib"), "rustc_driver")
        || dir_contains_prefix(&rustlib_host.join("lib"), "librustc_driver");
    let has_llvm_tools = rustlib_host
        .join("bin")
        .join(exe_name("llvm-objdump"))
        .is_file();

    Ok(ToolchainInfo {
        selector,
        sysroot,
        rustc,
        cargo,
        version_verbose,
        release,
        commit_hash,
        host,
        has_rust_src,
        has_rustc_dev,
        has_llvm_tools,
    })
}

fn query_rustup_sysroot(selector: &str) -> Result<PathBuf, String> {
    let plus = format!("+{selector}");
    let out = Command::new("rustc")
        .arg(&plus)
        .arg("--print")
        .arg("sysroot")
        .output()
        .map_err(|e| {
            format!(
                "failed to invoke `rustc {plus} --print sysroot`: {e}\n\
                 Install the nightly toolchain with:\n  \
                 rustup toolchain install {selector} --component rustc-dev --component rust-src --component llvm-tools-preview"
            )
        })?;
    if !out.status.success() {
        let stderr = String::from_utf8_lossy(&out.stderr);
        return Err(format!(
            "Rust toolchain `{selector}` is not available ({}).\n\
             Install it with:\n  \
             rustup toolchain install {selector} --component rustc-dev --component rust-src --component llvm-tools-preview",
            stderr.trim()
        ));
    }
    let path_str = String::from_utf8_lossy(&out.stdout).trim().to_string();
    if path_str.is_empty() {
        return Err(format!("empty sysroot returned for toolchain `{selector}`"));
    }
    Ok(PathBuf::from(path_str))
}

fn extract_kv(text: &str, key: &str) -> Option<String> {
    for line in text.lines() {
        if let Some(rest) = line.strip_prefix(key) {
            return Some(rest.trim().to_string());
        }
    }
    None
}

fn dir_contains_prefix(dir: &Path, prefix: &str) -> bool {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return false;
    };
    for entry in entries.flatten() {
        if let Some(name) = entry.file_name().to_str()
            && name.starts_with(prefix)
        {
            return true;
        }
    }
    false
}

pub fn find_in_path(name: &str) -> Option<PathBuf> {
    let target = exe_name(name);
    let path_var = env::var_os("PATH")?;
    for dir in env::split_paths(&path_var) {
        let cand = dir.join(&target);
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

/// Auto-discover `dosbox-x` executable (preferring fast SDL2 build on Windows).
pub fn find_dosbox_x(explicit: Option<&Path>) -> Option<PathBuf> {
    if let Some(p) = explicit
        && p.is_file()
    {
        return Some(p.to_path_buf());
    }
    if let Some(env_p) = env::var_os("DOSBOX_X") {
        let p = PathBuf::from(env_p);
        if p.is_file() {
            return Some(p);
        }
    }
    if let Some(p) = find_in_path("dosbox-x") {
        return Some(p);
    }

    let mut candidates = Vec::new();
    if cfg!(windows) {
        if let Some(local) = env::var_os("LOCALAPPDATA") {
            let base = PathBuf::from(local).join("Programs").join("DOSBox-X");
            candidates.push(
                base.join("bin")
                    .join("x64")
                    .join("Release SDL2")
                    .join("dosbox-x.exe"),
            );
            candidates.push(
                base.join("bin")
                    .join("x64")
                    .join("Release")
                    .join("dosbox-x.exe"),
            );
            candidates.push(base.join("dosbox-x.exe"));
        }
        candidates.push(PathBuf::from(r"C:\DOSBox-X\dosbox-x.exe"));
        candidates.push(PathBuf::from(r"C:\Program Files\DOSBox-X\dosbox-x.exe"));
        candidates.push(PathBuf::from(
            r"C:\Program Files (x86)\DOSBox-X\dosbox-x.exe",
        ));
    } else if cfg!(target_os = "macos") {
        candidates.push(PathBuf::from(
            "/Applications/dosbox-x.app/Contents/MacOS/dosbox-x",
        ));
        candidates.push(PathBuf::from("/opt/homebrew/bin/dosbox-x"));
        candidates.push(PathBuf::from("/usr/local/bin/dosbox-x"));
    } else {
        candidates.push(PathBuf::from("/usr/bin/dosbox-x"));
        candidates.push(PathBuf::from("/usr/local/bin/dosbox-x"));
    }

    candidates.into_iter().find(|p| p.is_file())
}

/// Auto-discover `nasm` and `ndisasm` (optional disassembly/reference tool).
pub fn find_nasm_tools() -> (Option<PathBuf>, Option<PathBuf>) {
    let mut nasm = find_in_path("nasm");
    let mut ndisasm = find_in_path("ndisasm");

    if cfg!(windows) && (nasm.is_none() || ndisasm.is_none()) {
        let mut dirs = Vec::new();
        if let Some(local) = env::var_os("LOCALAPPDATA") {
            let root = PathBuf::from(local).join("Programs").join("NASM");
            dirs.push(root.clone());
            if let Ok(entries) = std::fs::read_dir(&root) {
                for entry in entries.flatten() {
                    if entry.path().is_dir() {
                        dirs.push(entry.path());
                    }
                }
            }
        }
        dirs.push(PathBuf::from(r"C:\Program Files\NASM"));
        dirs.push(PathBuf::from(r"C:\Program Files (x86)\NASM"));
        for dir in dirs {
            if nasm.is_none() && dir.join("nasm.exe").is_file() {
                nasm = Some(dir.join("nasm.exe"));
            }
            if ndisasm.is_none() && dir.join("ndisasm.exe").is_file() {
                ndisasm = Some(dir.join("ndisasm.exe"));
            }
        }
    }

    (nasm, ndisasm)
}

pub fn find_manifest_upwards(start: &Path) -> Option<PathBuf> {
    for anc in start.ancestors() {
        let cand = anc.join("Cargo.toml");
        if cand.is_file() {
            return Some(cand);
        }
    }
    None
}

pub fn resolve_abs(path: &Path) -> Result<PathBuf, String> {
    if path.is_absolute() {
        return Ok(path.to_path_buf());
    }
    let cwd = env::current_dir().map_err(|e| format!("reading current directory: {e}"))?;
    Ok(cwd.join(path))
}

fn is_valid_dos_8_3_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric()
        || matches!(
            b,
            b'!' | b'#'
                | b'$'
                | b'%'
                | b'&'
                | b'\''
                | b'('
                | b')'
                | b'-'
                | b'@'
                | b'^'
                | b'_'
                | b'`'
                | b'{'
                | b'}'
                | b'~'
        )
}

fn is_dos_reserved_device(stem_upper: &str) -> bool {
    matches!(
        stem_upper,
        "CON"
            | "PRN"
            | "AUX"
            | "NUL"
            | "CLOCK$"
            | "COM1"
            | "COM2"
            | "COM3"
            | "COM4"
            | "COM5"
            | "COM6"
            | "COM7"
            | "COM8"
            | "COM9"
            | "LPT1"
            | "LPT2"
            | "LPT3"
            | "LPT4"
            | "LPT5"
            | "LPT6"
            | "LPT7"
            | "LPT8"
            | "LPT9"
    )
}

/// Validate that the filename component of `path` is a strict DOS 8.3 filename
/// (1..=8 stem chars, optional `.` + 1..=3 ext chars, legal FAT/DOS ASCII charset,
/// and not a reserved DOS device name like `CON`, `NUL`, `COM1`, `LPT1`).
pub fn validate_dos_8_3_name(path: &Path) -> Result<(), String> {
    let Some(name_os) = path.file_name() else {
        return Err(format!("path `{}` has no filename", path.display()));
    };
    let Some(name) = name_os.to_str() else {
        return Err(format!(
            "filename `{}` is not valid UTF-8/ASCII for DOS 8.3",
            name_os.to_string_lossy()
        ));
    };
    if name.is_empty() {
        return Err("empty DOS filename".into());
    }
    let dot_count = name.bytes().filter(|&b| b == b'.').count();
    if dot_count > 1 {
        return Err(format!(
            "`{name}` contains multiple dots (not valid DOS 8.3)"
        ));
    }
    let (stem, ext) = match name.split_once('.') {
        Some((s, e)) => (s, Some(e)),
        None => (name, None),
    };
    if stem.is_empty() || stem.len() > 8 {
        return Err(format!(
            "`{name}` has stem `{stem}` of length {} (DOS 8.3 requires 1..=8)",
            stem.len()
        ));
    }
    if let Some(e) = ext
        && (e.is_empty() || e.len() > 3)
    {
        return Err(format!(
            "`{name}` has extension `{e}` of length {} (DOS 8.3 requires 1..=3)",
            e.len()
        ));
    }
    if !stem.bytes().all(is_valid_dos_8_3_byte) {
        return Err(format!(
            "`{name}` stem `{stem}` contains invalid DOS 8.3 characters"
        ));
    }
    if let Some(e) = ext
        && !e.bytes().all(is_valid_dos_8_3_byte)
    {
        return Err(format!(
            "`{name}` extension `{e}` contains invalid DOS 8.3 characters"
        ));
    }
    let upper = stem.to_ascii_uppercase();
    if is_dos_reserved_device(&upper) {
        return Err(format!("`{name}` uses reserved DOS device name `{upper}`"));
    }
    Ok(())
}

/// Return true when the user explicitly opted out of zero-path-leak redaction via
/// `RUST16_KEEP_PATHS=1|true|yes|on`.
pub fn env_keep_paths() -> bool {
    env::var("RUST16_KEEP_PATHS")
        .map(|v| {
            let trimmed = v.trim();
            trimmed == "1"
                || trimmed.eq_ignore_ascii_case("true")
                || trimmed.eq_ignore_ascii_case("yes")
                || trimmed.eq_ignore_ascii_case("on")
        })
        .unwrap_or(false)
}

/// Format a path for normal CLI status output without exposing absolute host directories
/// (unless `keep_paths` is true).
pub fn display_path(path: &Path, root: Option<&Path>, keep_paths: bool) -> String {
    if keep_paths || !path.is_absolute() {
        return path.display().to_string();
    }
    if let Ok(cwd) = env::current_dir()
        && let Ok(rel) = path.strip_prefix(&cwd)
    {
        return if rel.as_os_str().is_empty() {
            ".".to_string()
        } else {
            rel.display().to_string()
        };
    }
    if let Some(r) = root
        && let Ok(rel) = path.strip_prefix(r)
    {
        return if rel.as_os_str().is_empty() {
            ".".to_string()
        } else {
            rel.display().to_string()
        };
    }
    path.file_name()
        .map(|n| n.to_string_lossy().into_owned())
        .unwrap_or_else(|| "<redacted>".to_string())
}

fn push_remap_candidate(raw: &str, out: &mut Vec<String>) {
    let stripped = raw
        .strip_prefix(r"\\?\")
        .unwrap_or(raw)
        .trim_end_matches(['/', '\\']);
    // Skip empty strings and bare drive/filesystem roots (`/` or `C:`).
    let is_bare_root = stripped.is_empty()
        || stripped == "/"
        || (stripped.len() == 2 && stripped.as_bytes()[1] == b':');
    if is_bare_root {
        return;
    }
    out.push(stripped.to_string());
    if stripped.contains('\\') {
        out.push(stripped.replace('\\', "/"));
    }
}

fn push_remap_path(path: &Path, out: &mut Vec<String>) {
    if let Some(s) = path.to_str() {
        push_remap_candidate(s, out);
    }
    if let Ok(canon) = std::fs::canonicalize(path)
        && let Some(s) = canon.to_str()
    {
        push_remap_candidate(s, out);
    }
}

/// Collect and normalize all host filesystem prefixes that must be remapped out of
/// compiled binaries and diagnostics, sorted ascending by length so `rustc` (which
/// evaluates `--remap-path-prefix` in reverse order) always applies the most specific
/// prefix first.
pub fn collect_host_remap_prefixes(
    root: &Path,
    tc_sysroot: Option<&Path>,
    extra: &[&Path],
) -> Vec<String> {
    let mut raw = Vec::new();
    for var in [
        "USERPROFILE",
        "HOME",
        "RUSTUP_HOME",
        "CARGO_HOME",
        "TMP",
        "TEMP",
        "TMPDIR",
    ] {
        if let Some(v) = env::var_os(var)
            && !v.is_empty()
        {
            push_remap_path(Path::new(&v), &mut raw);
        }
    }
    push_remap_path(&env::temp_dir(), &mut raw);
    if let Ok(cwd) = env::current_dir() {
        push_remap_path(&cwd, &mut raw);
    }

    push_remap_path(root, &mut raw);
    if let Some(parent) = root.parent() {
        push_remap_path(parent, &mut raw);
    }
    let sysroot_rustlib = root
        .join("target")
        .join("sysroot")
        .join("lib")
        .join("rustlib");
    let dos16_dir = sysroot_rustlib.join(TARGET_DOS16_TRIPLE);
    push_remap_path(&dos16_dir, &mut raw);
    push_remap_path(&dos16_dir.join("library"), &mut raw);
    push_remap_path(&sysroot_rustlib.join(TARGET_DOS32_TRIPLE), &mut raw);

    if let Some(sys) = tc_sysroot {
        push_remap_path(sys, &mut raw);
        let src_rust = sys.join("lib").join("rustlib").join("src").join("rust");
        push_remap_path(&src_rust, &mut raw);
        push_remap_path(&src_rust.join("library"), &mut raw);
    }

    for &p in extra {
        push_remap_path(p, &mut raw);
    }

    // Sort shortest-first (then lexicographically) and deduplicate so rustc's reverse-order
    // matcher always prefers the longest/most-specific prefix.
    raw.sort_by(|a, b| a.len().cmp(&b.len()).then_with(|| a.cmp(b)));
    raw.dedup();
    raw
}

/// Build the default zero-path-leak `rustc` flags for both sysroot and user builds.
/// Returns an empty list only when `keep_paths` is explicitly enabled (`--keep-paths` /
/// `RUST16_KEEP_PATHS=1`).
pub fn zero_path_rustc_flags(
    root: &Path,
    tc_sysroot: Option<&Path>,
    extra_prefixes: &[&Path],
    keep_paths: bool,
    strip_debuginfo: bool,
) -> Vec<String> {
    if keep_paths {
        return Vec::new();
    }
    let mut flags = vec![
        "-Zlocation-detail=none".to_string(),
        "-Zremap-cwd-prefix=".to_string(),
        "-Ztranslate-remapped-path-to-local-path=no".to_string(),
        "-Ztrim-diagnostic-paths=yes".to_string(),
    ];
    if strip_debuginfo {
        flags.push("-Cdebuginfo=0".to_string());
        flags.push("-Cstrip=debuginfo".to_string());
    }
    for prefix in collect_host_remap_prefixes(root, tc_sysroot, extra_prefixes) {
        flags.push(format!("--remap-path-prefix={prefix}="));
    }
    flags
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn zero_path_flags_default_and_keep_paths_opt_out() {
        let root = Path::new(r"C:\fake_user\work\rust16");
        let sys = Path::new(r"C:\fake_user\.rustup\toolchains\nightly");
        let crate_dir = Path::new(r"C:\fake_user\work\proj\crates\drv");

        // Opt-out produces zero redaction flags
        assert!(zero_path_rustc_flags(root, Some(sys), &[crate_dir], true, true).is_empty());

        // Default 16-bit flags
        let f16 = zero_path_rustc_flags(root, Some(sys), &[crate_dir], false, false);
        assert!(f16.iter().any(|s| s == "-Zlocation-detail=none"));
        assert!(f16.iter().any(|s| s == "-Zremap-cwd-prefix="));
        assert!(
            f16.iter()
                .any(|s| s == "-Ztranslate-remapped-path-to-local-path=no")
        );
        assert!(f16.iter().any(|s| s == "-Ztrim-diagnostic-paths=yes"));
        assert!(!f16.iter().any(|s| s == "-Cstrip=debuginfo"));

        // Default 32-bit flags include debuginfo stripping
        let f32 = zero_path_rustc_flags(root, Some(sys), &[crate_dir], false, true);
        assert!(f32.iter().any(|s| s == "-Cdebuginfo=0"));
        assert!(f32.iter().any(|s| s == "-Cstrip=debuginfo"));

        // Remap prefixes are ordered ascending by length (most specific last so rustc matches it first)
        let remaps: Vec<&str> = f16
            .iter()
            .filter_map(|s| s.strip_prefix("--remap-path-prefix="))
            .filter_map(|s| s.strip_suffix('='))
            .collect();
        assert!(remaps.contains(&r"C:\fake_user\work\rust16"));
        assert!(remaps.contains(&"C:/fake_user/work/rust16"));
        assert!(remaps.contains(&r"C:\fake_user\work\proj\crates\drv"));
        for win in remaps.windows(2) {
            assert!(
                win[0].len() <= win[1].len(),
                "expected ascending remap length order: `{}` before `{}`",
                win[0],
                win[1]
            );
        }
    }

    #[test]
    fn display_path_redacts_host_prefixes() {
        let root = Path::new(r"C:\secret_user\rust16");
        assert_eq!(
            display_path(Path::new("dist/VBESVGA.DRV"), Some(root), false),
            "dist/VBESVGA.DRV"
        );
        let inside = root.join("target").join("sysroot");
        let shown = display_path(&inside, Some(root), false);
        assert!(
            !shown.contains("secret_user"),
            "host user directory leaked: {shown}"
        );
        let outside = Path::new(r"C:\other_user\private\TEST.DRV");
        assert_eq!(display_path(outside, Some(root), false), "TEST.DRV");
        assert_eq!(
            display_path(outside, Some(root), true),
            r"C:\other_user\private\TEST.DRV"
        );
    }

    #[test]
    fn dos_8_3_validation_rules() {
        for good in [
            "hello.exe",
            "filetool.exe",
            "math64.exe",
            "tiny_com.com",
            "fullrust.exe",
            "mandel16.exe",
            "hybrid16.exe",
            r"C:\some long dir\HYBRID16.EXE",
            "A.C",
            "PROG",
            "APP-1_2$.EXE",
        ] {
            assert!(
                validate_dos_8_3_name(Path::new(good)).is_ok(),
                "expected valid DOS 8.3: {good}"
            );
        }
        for bad in [
            "hybrid_stress.exe",
            "triangle16.exe",
            "a.b.exe",
            "bad name.exe",
            "toolong.exec",
            ".exe",
            "foo.",
            "CON.exe",
            "nul.com",
            "com1.exe",
            "LPT9.EXE",
            "café.exe",
            "bad+ch.exe",
        ] {
            assert!(
                validate_dos_8_3_name(Path::new(bad)).is_err(),
                "expected invalid DOS 8.3: {bad}"
            );
        }
    }
}
