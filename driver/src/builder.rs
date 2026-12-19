//! Cargo project builds (`build`, `check`) and single-file compilation (`rustc`) for 16-bit DOS.
//! Pure-Rust cross-platform replacement for `scripts/cargo16.py` and `scripts/rustc16.sh`.

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

use crate::paths::{
    TARGET_DOS16_TRIPLE, TARGET_DOS32_TRIPLE, TARGET_HYBRID_DIR, ToolchainInfo, discover_toolchain,
    display_path, env_keep_paths, find_manifest_upwards, resolve_abs, validate_dos_8_3_name,
    zero_path_rustc_flags,
};
use crate::sha256::{
    Sha256, extract_json_string_array_field, extract_json_string_field, json_array_field,
    json_string_array,
};
use crate::toolchain::{
    backend_dylib_path, build_dos32_sysroot, build_sysroot, default_runtime_path, dos_sysroot_dir,
    dos16_target_dir, dos16_target_spec_path, dos32_linker_script_path, dos32_sysroot_dir,
    dos32_sysroot_fingerprint, dos32_target_dir, dos32_target_spec_path, link16_path, setup,
    sysroot_fingerprint,
};

static TEMP_OBJ_SEQ: AtomicU64 = AtomicU64::new(0);

/// Exactly the levels accepted by rustc's `-Copt-level`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OptLevel {
    Off,
    One,
    Two,
    Three,
    Size,
    MinSize,
}

impl OptLevel {
    pub fn parse(s: &str) -> Result<Self, String> {
        match s {
            "0" => Ok(Self::Off),
            "1" => Ok(Self::One),
            "2" => Ok(Self::Two),
            "3" => Ok(Self::Three),
            "s" => Ok(Self::Size),
            "z" => Ok(Self::MinSize),
            _ => Err(format!(
                "invalid optimization level `{s}` (expected 0, 1, 2, 3, s or z)"
            )),
        }
    }

    fn name(self) -> &'static str {
        match self {
            Self::Off => "0",
            Self::One => "1",
            Self::Two => "2",
            Self::Three => "3",
            Self::Size => "s",
            Self::MinSize => "z",
        }
    }

    fn cargo_value(self) -> &'static str {
        match self {
            Self::Size => "\"s\"",
            Self::MinSize => "\"z\"",
            _ => self.name(),
        }
    }

    fn optimized(self) -> bool {
        self != Self::Off
    }

    fn mir(self) -> &'static str {
        match self {
            Self::Off => "1",
            Self::One => "2",
            Self::Two => "3",
            Self::Three | Self::Size | Self::MinSize => "4",
        }
    }
}

#[derive(Debug, Clone)]
pub struct BuildOptions {
    pub toolchain: Option<String>,
    pub manifest_path: Option<PathBuf>,
    pub target_dir: Option<PathBuf>,
    pub release: bool,
    pub opt_level: Option<OptLevel>,
    pub profile: Option<String>,
    pub cpu: String,
    pub cpu_explicit: bool,
    pub com: bool,
    pub hybrid: bool,
    pub ne: bool,
    pub le: bool,
    pub def: Option<PathBuf>,
    pub res: Option<PathBuf>,
    pub ld: Option<PathBuf>,
    pub output: Option<PathBuf>,
    pub no_x87: bool,
    pub strict_83: bool,
    pub keep_paths: bool,
    pub xms_reserve_kb: Option<u32>,
    pub platform: String,
    pub runtime: Option<PathBuf>,
    pub objects: Vec<PathBuf>,
    pub link_args: Vec<String>,
    pub no_gc: bool,
    pub icf: Option<String>,
    pub bin: Option<String>,
    pub example: Option<String>,
    pub package: Option<String>,
    pub features: Vec<String>,
    pub no_default_features: bool,
    pub all_features: bool,
    pub workspace: bool,
    pub all_targets: bool,
    pub lib: bool,
    pub bins: bool,
    pub examples: bool,
    pub locked: bool,
    pub frozen: bool,
    pub offline: bool,
    pub jobs: Option<String>,
    pub verbose: u8,
    pub quiet: bool,
    pub auto_setup: bool,
    pub extra_cargo_args: Vec<String>,
}

impl Default for BuildOptions {
    fn default() -> Self {
        Self {
            toolchain: None,
            manifest_path: None,
            target_dir: None,
            release: false,
            opt_level: None,
            profile: None,
            cpu: env::var("RUST16_CPU").unwrap_or_else(|_| "8086".into()),
            cpu_explicit: env::var("RUST16_CPU").is_ok_and(|v| !v.trim().is_empty()),
            com: false,
            hybrid: false,
            ne: false,
            le: false,
            def: None,
            res: None,
            ld: None,
            output: None,
            no_x87: env::var("RUST16_X87").ok().as_deref() == Some("0"),
            strict_83: false,
            keep_paths: env_keep_paths(),
            xms_reserve_kb: None,
            platform: env::var("RUST16_PLATFORM").unwrap_or_else(|_| "dos".into()),
            runtime: env::var_os("RUST16_RUNTIME").map(PathBuf::from),
            objects: env::var_os("RUST16_OBJECTS")
                .map(|v| {
                    env::split_paths(&v)
                        .filter(|p| !p.as_os_str().is_empty())
                        .collect()
                })
                .unwrap_or_default(),
            link_args: Vec::new(),
            no_gc: false,
            icf: None,
            bin: None,
            example: None,
            package: None,
            features: Vec::new(),
            no_default_features: false,
            all_features: false,
            workspace: false,
            all_targets: false,
            lib: false,
            bins: false,
            examples: false,
            locked: false,
            frozen: false,
            offline: false,
            jobs: None,
            verbose: 0,
            quiet: false,
            auto_setup: false,
            extra_cargo_args: Vec::new(),
        }
    }
}

#[derive(Debug, Clone)]
pub struct RustcOptions {
    pub toolchain: Option<String>,
    pub input: PathBuf,
    pub output: PathBuf,
    pub emit_obj: bool,
    pub release: bool,
    pub opt_level: Option<OptLevel>,
    pub cpu: String,
    pub cpu_explicit: bool,
    pub com: bool,
    pub ne: bool,
    pub le: bool,
    pub def: Option<PathBuf>,
    pub res: Option<PathBuf>,
    pub ld: Option<PathBuf>,
    pub no_x87: bool,
    pub strict_83: bool,
    pub keep_paths: bool,
    pub edition: String,
    pub platform: String,
    pub runtime: Option<PathBuf>,
    pub objects: Vec<PathBuf>,
    pub link_args: Vec<String>,
    pub no_gc: bool,
    pub icf: Option<String>,
    pub auto_setup: bool,
    pub extra_rustc_args: Vec<String>,
}

impl BuildOptions {
    fn profile_name(&self) -> Result<&str, String> {
        match (self.release, self.profile.as_deref()) {
            (true, Some(_)) => Err("choose either --release or --profile, not both".into()),
            (true, None) => Ok("release"),
            (false, Some("")) => Err("--profile requires a nonempty name".into()),
            (false, Some(name)) => Ok(name),
            (false, None) => Ok("dev"),
        }
    }

    /// Keep the implicit size preset for a plain --com invocation. A named
    /// Cargo profile or an explicit -O level always takes priority.
    fn auto_com(&self) -> bool {
        self.com && !self.release && self.profile.is_none() && self.opt_level.is_none()
    }

    fn link_optimized(&self) -> bool {
        self.release
            || matches!(self.profile.as_deref(), Some("release" | "bench"))
            || self.opt_level.is_some_and(OptLevel::optimized)
    }

    fn configure_profile(&self, cmd: &mut Command, subcommand: &str) -> Result<(), String> {
        let mut name = self.profile_name()?;
        if subcommand == "check" && name == "test" {
            // Cargo treats exactly "check --profile test" as a request to
            // compile a libtest harness. DOS is no_std. Inherit all test
            // settings while retaining the requested application targets.
            name = "rust16-check-test";
            cmd.arg("--config")
                .arg(r#"profile.rust16-check-test.inherits="test""#);
        }
        if self.release {
            cmd.arg("--release");
        } else if self.profile.is_some() {
            cmd.arg("--profile").arg(name);
        }
        if let Some(level) = self.opt_level {
            // Cargo must see the override too. This keeps OPT_LEVEL in
            // build scripts and the artifact fingerprint consistent.
            cmd.arg("--config").arg(format!(
                "profile.{}.opt-level={}",
                crate::sha256::json_string(name),
                level.cargo_value()
            ));
        }
        Ok(())
    }
}

impl RustcOptions {
    fn level(&self, com: bool) -> Option<OptLevel> {
        self.opt_level
            .or((self.release || com).then_some(OptLevel::Size))
    }

    fn configure_optimization(&self, cmd: &mut Command, dos16: bool, com: bool) {
        if let Some(level) = self.level(com) {
            cmd.arg(format!("-Copt-level={}", level.name()));
            if dos16 {
                cmd.arg(format!("-Zmir-opt-level={}", level.mir()));
            }
        }
        if self.release || (com && self.opt_level.is_none()) {
            cmd.arg("-Cdebug-assertions=off");
        }
    }
}

pub fn validate_cpu(cpu: &str) -> Result<(), String> {
    match cpu {
        "8086" | "8088" | "186" | "286" | "386" => Ok(()),
        other => Err(format!(
            "unsupported --cpu `{other}`; expected one of: 8086, 8088, 186, 286, 386"
        )),
    }
}

pub fn validate_platform(platform: &str) -> Result<(), String> {
    match platform {
        "dos" | "bios-loader" | "bios-kernel" | "win16" | "none" => Ok(()),
        other => Err(format!(
            "unsupported --platform `{other}`; expected one of: dos, bios-loader, bios-kernel, win16, none"
        )),
    }
}

pub fn effective_cpu_for_mode(cpu: &str, cpu_explicit: bool, ne: bool) -> &str {
    if ne && !cpu_explicit { "386" } else { cpu }
}

pub fn effective_platform_for_mode(platform: &str, ne: bool) -> &str {
    if ne && platform == "dos" {
        "win16"
    } else {
        platform
    }
}

#[allow(clippy::too_many_arguments)]
pub fn validate_output_modes(
    com: bool,
    hybrid: bool,
    ne: bool,
    le: bool,
    cpu: &str,
    cpu_explicit: bool,
    platform: &str,
    def: Option<&Path>,
    res: Option<&Path>,
    ld: Option<&Path>,
    require_def: bool,
) -> Result<String, String> {
    let modes = usize::from(com) + usize::from(hybrid) + usize::from(ne) + usize::from(le);
    if modes > 1 {
        return Err("--com, --hybrid, --ne, and --le are mutually exclusive output modes".into());
    }
    if hybrid && platform != "dos" {
        return Err("--hybrid is only supported with --platform dos".into());
    }
    if ne {
        if require_def && def.is_none() {
            return Err("--ne requires --def <file.def>".into());
        }
        if ld.is_some() {
            return Err("--ld is only supported with --le".into());
        }
        let eff_cpu = effective_cpu_for_mode(cpu, cpu_explicit, true);
        validate_cpu(eff_cpu)?;
        if !matches!(eff_cpu, "286" | "386") {
            return Err(format!(
                "--ne requires protected-mode --cpu 286 or 386 (got `{eff_cpu}`)"
            ));
        }
        validate_platform(platform)?;
        if !matches!(platform, "dos" | "win16" | "none") {
            return Err(format!(
                "--ne is not compatible with --platform `{platform}`"
            ));
        }
        return Ok(eff_cpu.to_string());
    }
    if le {
        if require_def && def.is_none() {
            return Err("--le requires --def <file.def>".into());
        }
        if cpu_explicit && cpu != "386" {
            return Err(format!(
                "--le targets 32-bit i386 protected mode and requires --cpu 386 (got `{cpu}`)"
            ));
        }
        return Ok("386".to_string());
    }
    if def.is_some() {
        return Err("--def is only supported with --ne or --le".into());
    }
    if res.is_some() {
        return Err("--res is only supported with --ne or --le".into());
    }
    if ld.is_some() {
        return Err("--ld is only supported with --le".into());
    }
    validate_cpu(cpu)?;
    validate_platform(platform)?;
    Ok(cpu.to_string())
}

fn resolve_existing_file(path: &Path, flag: &str) -> Result<PathBuf, String> {
    let abs = resolve_abs(path)?;
    if !abs.is_file() {
        return Err(format!("{flag} file not found: {}", abs.display()));
    }
    Ok(abs)
}

fn is_linkable_cdylib_artifact(path: &Path) -> bool {
    let ext = path
        .extension()
        .and_then(|s| s.to_str())
        .map(str::to_ascii_lowercase);
    !matches!(
        ext.as_deref(),
        Some("rlib" | "rmeta" | "d" | "a" | "o" | "obj" | "pdb" | "lib" | "exp")
    )
}

struct PreparedToolchain {
    tc: ToolchainInfo,
    plugin: PathBuf,
    linker: PathBuf,
    sysroot_out: PathBuf,
    runtime: PathBuf,
}

fn extra_remap_ancestors(file: &Path) -> Vec<&Path> {
    let mut out = Vec::new();
    let mut cur = file.parent();
    for _ in 0..3 {
        if let Some(d) = cur {
            out.push(d);
            cur = d.parent();
        } else {
            break;
        }
    }
    out
}

fn prepare_for_build(
    root: &Path,
    toolchain_override: Option<&str>,
    platform: &str,
    runtime_override: Option<&Path>,
    auto_setup: bool,
    keep_paths: bool,
) -> Result<PreparedToolchain, String> {
    let target_dir = dos16_target_dir(root);
    let sysroot_out = dos_sysroot_dir(root);
    let plugin = backend_dylib_path(root);
    let linker = link16_path(root);
    let runtime = match runtime_override {
        Some(p) => resolve_abs(p)?,
        None => default_runtime_path(root),
    };

    let core_rlib = sysroot_out.join("libcore.rlib");
    let cb_rlib = sysroot_out.join("libcompiler_builtins.rlib");
    let alloc_rlib = sysroot_out.join("liballoc.rlib");
    let needs_runtime = platform == "dos";

    let missing = !plugin.is_file()
        || !linker.is_file()
        || !core_rlib.is_file()
        || !cb_rlib.is_file()
        || !alloc_rlib.is_file()
        || (needs_runtime && !runtime.is_file());

    if missing {
        if auto_setup {
            setup(root, toolchain_override, false, false, false, keep_paths)?;
        } else {
            return Err(
                "rust16 toolchain artifacts are not built yet (missing one of backend plugin, rust16-link, crt0.obj/RT.OBJ, or i8086-unknown-dos sysroot {libcore, libcompiler_builtins, liballoc}).\n\
                 Run `cargo-rust16 setup` first (or pass `--auto-setup`)."
                    .into(),
            );
        }
    }

    let tc = discover_toolchain(toolchain_override)?;
    let stored_sysroot = fs::read_to_string(target_dir.join("sysroot.path"))
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());
    let wrong_rustc = stored_sysroot
        .as_deref()
        .is_some_and(|s| Path::new(s) != tc.sysroot.as_path());
    let stale_fp = auto_setup
        && sysroot_fingerprint(root, &tc, &plugin, keep_paths)
            .ok()
            .is_some_and(|expected| {
                fs::read_to_string(target_dir.join("fingerprint.txt"))
                    .ok()
                    .as_deref()
                    .map(str::trim)
                    != Some(expected.as_str())
            });

    if wrong_rustc || stale_fp {
        if auto_setup {
            build_sysroot(root, &tc, &plugin, false, keep_paths)?;
        } else if wrong_rustc {
            return Err(format!(
                "sysroot ({}) was built for a different rustc sysroot ({}) than `{}` ({}).\n\
                 Run `cargo-rust16 setup` (or pass `--auto-setup`) to rebuild it.",
                target_dir.display(),
                stored_sysroot.unwrap_or_default(),
                tc.selector,
                tc.sysroot.display()
            ));
        }
    }

    Ok(PreparedToolchain {
        tc,
        plugin,
        linker,
        sysroot_out,
        runtime,
    })
}

pub fn validate_icf(mode: &str) -> Result<(), String> {
    match mode {
        "safe" | "all" | "none" => Ok(()),
        other => Err(format!(
            "unsupported --icf `{other}`; expected one of: safe, all, none"
        )),
    }
}

pub fn apply_default_icf(
    mut args: Vec<String>,
    explicit_icf: Option<&str>,
    release: bool,
    com: bool,
) -> Vec<String> {
    let has_icf = args.iter().any(|a| a == "--icf" || a.starts_with("--icf="));
    if let Some(mode) = explicit_icf {
        if !has_icf {
            args.push(format!("--icf={mode}"));
        }
    } else if (release || com) && !has_icf {
        args.push("--icf=safe".to_string());
    }
    args
}

pub fn effective_link_args(
    explicit: &[String],
    release: bool,
    com: bool,
    no_gc: bool,
) -> Vec<String> {
    let mut args = Vec::with_capacity(explicit.len() + 1);
    let has_gc = explicit.iter().any(|a| a == "--gc");
    if (release || com) && !no_gc && !has_gc {
        args.push("--gc".to_string());
    }
    for a in explicit {
        if no_gc && a == "--gc" {
            continue;
        }
        args.push(a.clone());
    }
    args
}

fn hash_framed(h: &mut Sha256, tag: &[u8], data: &[u8]) {
    h.update(tag);
    h.update(&(data.len() as u64).to_le_bytes());
    h.update(data);
}

// Versioned build fingerprints frame every artifact by byte length and hash
// fixed-size chunks in file order. Scheduling and CPU count do not affect the
// key. Even a same-length change with a restored timestamp invalidates Cargo.
const CHUNK_BYTES: usize = 1024 * 1024;
const MAX_WORKERS: usize = 6;

fn chunk_digest(bytes: &[u8]) -> [u8; 32] {
    let mut sha = Sha256::new();
    sha.update(bytes);
    sha.finalize()
}

fn hash_contents(
    h: &mut Sha256,
    mut reader: impl std::io::Read,
    len: u64,
    buffer: &mut Vec<u8>,
    workers: usize,
) -> std::io::Result<()> {
    use std::io::{Error, ErrorKind};

    h.update(b":art:");
    h.update(&len.to_le_bytes());
    let limit = workers.clamp(1, MAX_WORKERS) * CHUNK_BYTES;
    let mut remaining = len;
    while remaining != 0 {
        let n = remaining.min(limit as u64) as usize;
        if buffer.len() < n {
            buffer.resize(n, 0);
        }
        let batch = &mut buffer[..n];
        reader.read_exact(batch)?;
        if n <= CHUNK_BYTES {
            h.update(&chunk_digest(batch));
        } else {
            std::thread::scope(|scope| -> std::io::Result<()> {
                let (first, tail) = batch.split_at(CHUNK_BYTES);
                let handles: Vec<_> = tail
                    .chunks(CHUNK_BYTES)
                    .map(|chunk| {
                        std::thread::Builder::new()
                            .spawn_scoped(scope, move || chunk_digest(chunk))
                            .map_err(|_| chunk)
                    })
                    .collect();
                h.update(&chunk_digest(first));
                for job in handles {
                    // Keep working sequentially if the OS refuses a thread.
                    let digest = match job {
                        Ok(handle) => handle
                            .join()
                            .map_err(|_| Error::other("hash worker failed"))?,
                        Err(chunk) => chunk_digest(chunk),
                    };
                    h.update(&digest);
                }
                Ok(())
            })?;
        }
        remaining -= n as u64;
    }
    if reader.read(&mut [0])? != 0 {
        return Err(Error::new(
            ErrorKind::InvalidData,
            "artifact grew while reading it",
        ));
    }
    Ok(())
}

fn hash_artifacts(
    h: &mut Sha256,
    artifacts: impl IntoIterator<Item = PathBuf>,
) -> Result<(), String> {
    let workers = std::thread::available_parallelism().map_or(1, usize::from);
    let mut buffer = Vec::new();
    for path in artifacts {
        let mut read = || -> std::io::Result<()> {
            let file = fs::File::open(&path)?;
            let len = file.metadata()?.len();
            hash_contents(h, file, len, &mut buffer, workers)
        };
        read().map_err(|e| {
            format!(
                "reading artifact {} for build fingerprint: {e}",
                path.display()
            )
        })?;
    }
    Ok(())
}

// The NE linker reads external data relative to the manifest's base_dir.
// Cargo does not see these paths in rustc dep-info. Include their contents in
// the key, in declaration order within each of the five resource classes.
fn hash_ne_resources(h: &mut Sha256, manifest: &Path, json: &str) -> Result<(), String> {
    let dir = manifest.parent().unwrap_or_else(|| Path::new("."));
    let base = dir.join(extract_json_string_field(json, "base_dir").unwrap_or_default());
    for key in ["cursors", "icons", "bitmaps", "oembin", "raw"] {
        for entry in json_array_field(json, key).unwrap_or_default() {
            let path = extract_json_string_field(entry, "path")
                .ok_or_else(|| format!("missing {key} resource path in {}", manifest.display()))?;
            let bytes = fs::read(base.join(&path)).map_err(|e| {
                format!("reading {key} resource {path:?} for build fingerprint: {e}")
            })?;
            hash_framed(h, b":resource:", &bytes);
        }
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn compute_fingerprint(
    root: &Path,
    platform: &str,
    com: bool,
    ne: bool,
    cpu: &str,
    no_x87: bool,
    keep_paths: bool,
    link_args: &[String],
    prep: &PreparedToolchain,
    extra_objects: &[PathBuf],
    def_path: Option<&Path>,
    res_path: Option<&Path>,
) -> Result<String, String> {
    let mut h = Sha256::new();
    h.update(b"rust16-build-fp-v7\n");
    // An unchecked cached crate must not satisfy a request for flow replay.
    if let Ok(setting) = env::var("RUST16_VERIFY_FLOW") {
        hash_framed(&mut h, b":flow-audit:", setting.as_bytes());
    }
    hash_framed(&mut h, b":tc:", prep.tc.version_verbose.as_bytes());
    hash_framed(&mut h, b":plat:", platform.as_bytes());
    let fmt: &[u8] = if ne {
        b"ne"
    } else if com {
        b"com"
    } else {
        b"mz"
    };
    hash_framed(&mut h, b":fmt:", fmt);
    hash_framed(&mut h, b":cpu:", cpu.as_bytes());
    hash_framed(&mut h, b":x87:", if no_x87 { b"0" } else { b"1" });
    hash_framed(&mut h, b":kp:", if keep_paths { b"1" } else { b"0" });
    for arg in link_args {
        hash_framed(&mut h, b":la:", arg.as_bytes());
    }
    if let Some(def) = def_path {
        let bytes = fs::read(def)
            .map_err(|e| format!("reading --def {} for build fingerprint: {e}", def.display()))?;
        hash_framed(&mut h, b":def:", &bytes);
    }
    if let Some(res) = res_path {
        let bytes = fs::read(res)
            .map_err(|e| format!("reading --res {} for build fingerprint: {e}", res.display()))?;
        hash_framed(&mut h, b":res:", &bytes);
        if ne {
            let json = std::str::from_utf8(&bytes)
                .map_err(|e| format!("invalid UTF-8 in --res {}: {e}", res.display()))?;
            hash_ne_resources(&mut h, res, json)?;
        }
    }

    let mut artifacts = vec![
        dos16_target_spec_path(root),
        prep.plugin.clone(),
        prep.linker.clone(),
        prep.sysroot_out.join("libcore.rlib"),
        prep.sysroot_out.join("libcompiler_builtins.rlib"),
        prep.sysroot_out.join("liballoc.rlib"),
    ];
    if platform == "dos" && !ne {
        artifacts.push(prep.runtime.clone());
    }
    artifacts.extend(extra_objects.iter().cloned());

    hash_artifacts(&mut h, artifacts)?;
    Ok(h.finalize_hex())
}

const CHECK_CFG_FLAGS: &[&str] = &[
    r#"--check-cfg=cfg(rust16_cpu,values("8086","8088","186","286","386"))"#,
    r#"--check-cfg=cfg(rust16_format,values("exe","com","ne","le"))"#,
    "--check-cfg=cfg(rust16_build,values(any()))",
];

fn build_cargo_command(
    root: &Path,
    opts: &BuildOptions,
    subcommand: &str,
    parse_json: bool,
    require_def: bool,
) -> Result<Command, String> {
    let eff_cpu = validate_output_modes(
        opts.com,
        opts.hybrid,
        opts.ne,
        opts.le,
        &opts.cpu,
        opts.cpu_explicit,
        &opts.platform,
        opts.def.as_deref(),
        opts.res.as_deref(),
        opts.ld.as_deref(),
        require_def,
    )?;
    let eff_platform = effective_platform_for_mode(&opts.platform, opts.ne);
    let def_abs = match opts.def.as_deref() {
        Some(p) => Some(resolve_existing_file(p, "--def")?),
        None => None,
    };
    let res_abs = match opts.res.as_deref() {
        Some(p) => Some(resolve_existing_file(p, "--res")?),
        None => None,
    };

    let prep = prepare_for_build(
        root,
        opts.toolchain.as_deref(),
        eff_platform,
        opts.runtime.as_deref(),
        opts.auto_setup,
        opts.keep_paths,
    )?;

    let manifest = match &opts.manifest_path {
        Some(p) => resolve_abs(p)?,
        None => {
            let cwd = env::current_dir().map_err(|e| format!("reading cwd: {e}"))?;
            find_manifest_upwards(&cwd).ok_or_else(|| {
                "no Cargo.toml found in current directory or its parents (use --manifest-path)"
                    .to_string()
            })?
        }
    };
    if !manifest.is_file() {
        return Err(format!("manifest not found: {}", manifest.display()));
    }

    let target_dir = match &opts.target_dir {
        Some(p) => Some(resolve_abs(p)?),
        None => None,
    };

    let mut extra_objects = Vec::new();
    for obj in &opts.objects {
        extra_objects.push(resolve_abs(obj)?);
    }

    if let Some(icf) = opts.icf.as_deref() {
        validate_icf(icf)?;
    }
    let eff_link_args = apply_default_icf(
        effective_link_args(&opts.link_args, opts.link_optimized(), opts.com, opts.no_gc),
        opts.icf.as_deref(),
        opts.link_optimized(),
        opts.com,
    );

    let fp = compute_fingerprint(
        root,
        eff_platform,
        opts.com,
        opts.ne,
        &eff_cpu,
        opts.no_x87,
        opts.keep_paths,
        &eff_link_args,
        &prep,
        &extra_objects,
        def_abs.as_deref(),
        res_abs.as_deref(),
    )?;

    let mut flags = vec![
        "-Zalways-encode-mir".to_string(),
        format!("-Ldependency={}", prep.sysroot_out.display()),
        "-Zunstable-options".to_string(),
        format!("-Zcodegen-backend={}", prep.plugin.display()),
        format!("-Ctarget-cpu={eff_cpu}"),
        format!("--cfg=rust16_cpu=\"{eff_cpu}\""),
        format!("--cfg=rust16_build=\"{fp}\""),
        format!(
            "--extern=core={}",
            prep.sysroot_out.join("libcore.rlib").display()
        ),
        format!(
            "--extern=compiler_builtins={}",
            prep.sysroot_out.join("libcompiler_builtins.rlib").display()
        ),
        format!(
            "--extern=noprelude:alloc={}",
            prep.sysroot_out.join("liballoc.rlib").display()
        ),
    ];
    let remap_extra = extra_remap_ancestors(&manifest);
    flags.extend(zero_path_rustc_flags(
        root,
        Some(&prep.tc.sysroot),
        &remap_extra,
        opts.keep_paths,
        false,
    ));
    for cfg in CHECK_CFG_FLAGS {
        flags.push((*cfg).to_string());
    }
    if let Some(level) = opts.opt_level {
        flags.push(format!("-Zmir-opt-level={}", level.mir()));
    } else if opts.link_optimized() {
        // Keep the established release MIR pipeline. Leave codegen level,
        // debug assertions and checked arithmetic to Cargo's actual profile.
        flags.push("-Zmir-opt-level=4".into());
    } else if opts.auto_com() {
        flags.push("-Copt-level=s".into());
        flags.push("-Zmir-opt-level=4".into());
        flags.push("-Cdebug-assertions=off".into());
        flags.push("-Coverflow-checks=off".into());
    }
    if opts.com {
        flags.push("--cfg=rust16_format=\"com\"".to_string());
    } else if opts.ne {
        flags.push("--cfg=rust16_format=\"ne\"".to_string());
    }
    for la in &eff_link_args {
        flags.push(format!("-Clink-arg={la}"));
    }
    if let Ok(extra_rf) = env::var("RUST16_RUSTFLAGS") {
        for tok in extra_rf.split_whitespace() {
            flags.push(tok.to_string());
        }
    }

    let target_spec = dos16_target_spec_path(root);
    let target_name = target_spec
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or(TARGET_DOS16_TRIPLE);
    let rustflags_cfg = format!(
        "target.\"{target_name}\".rustflags={}",
        json_string_array(&flags)
    );

    let mut cmd = Command::new(&prep.tc.cargo);
    // Run from `root` so unrelated `.cargo/config.toml` in caller trees don't hijack build-std.
    // Clear ambient RUSTFLAGS env vars so Cargo never silently overrides target rustflags
    // (which carries `-Zcodegen-backend` and `--cfg=rust16_build=...`).
    cmd.current_dir(root)
        .env_remove("RUSTFLAGS")
        .env_remove("CARGO_ENCODED_RUSTFLAGS")
        .env_remove("CARGO_BUILD_RUSTFLAGS")
        .env_remove("CARGO_TARGET_I8086_UNKNOWN_DOS_RUSTFLAGS")
        .env_remove("CARGO_TARGET_DOS16_RUSTFLAGS")
        .env("RUSTC", &prep.tc.rustc)
        .env("RUSTUP_TOOLCHAIN", &prep.tc.selector)
        .env("RUST16_LINKER", &prep.linker)
        .env("RUST16_RUNTIME", &prep.runtime)
        .env("RUST16_PLATFORM", eff_platform)
        .env(
            "RUST16_FORMAT",
            if opts.ne {
                "ne"
            } else if opts.com {
                "com"
            } else {
                "exe"
            },
        )
        .env("RUST16_BUILD_FINGERPRINT", &fp);

    if opts.ne {
        cmd.env("RUST16_NO_RT", "1");
        if let Some(def) = &def_abs {
            cmd.env("RUST16_NE_DEF", def);
        } else {
            cmd.env_remove("RUST16_NE_DEF");
        }
        if let Some(res) = &res_abs {
            cmd.env("RUST16_NE_RES", res);
        } else {
            cmd.env_remove("RUST16_NE_RES");
        }
    } else {
        cmd.env_remove("RUST16_NO_RT");
        cmd.env_remove("RUST16_NE_DEF");
        cmd.env_remove("RUST16_NE_RES");
    }

    if opts.no_x87 {
        cmd.env("RUST16_X87", "0");
    } else {
        cmd.env_remove("RUST16_X87");
    }

    if opts.keep_paths {
        cmd.env("RUST16_KEEP_PATHS", "1");
    } else {
        cmd.env_remove("RUST16_KEEP_PATHS");
    }

    if !extra_objects.is_empty() {
        let joined =
            env::join_paths(&extra_objects).map_err(|e| format!("joining RUST16_OBJECTS: {e}"))?;
        cmd.env("RUST16_OBJECTS", joined);
    } else {
        cmd.env_remove("RUST16_OBJECTS");
    }

    cmd.arg(subcommand)
        .arg("-Zjson-target-spec")
        .arg("--config")
        .arg(&rustflags_cfg)
        .arg("--target")
        .arg(&target_spec)
        .arg("--manifest-path")
        .arg(&manifest);

    if let Some(td) = &target_dir {
        cmd.arg("--target-dir").arg(td);
    }
    opts.configure_profile(&mut cmd, subcommand)?;
    if let Some(bin) = &opts.bin {
        cmd.arg("--bin").arg(bin);
    }
    if let Some(example) = &opts.example {
        cmd.arg("--example").arg(example);
    }
    if let Some(pkg) = &opts.package {
        cmd.arg("--package").arg(pkg);
    }
    for feat in &opts.features {
        cmd.arg("--features").arg(feat);
    }
    if opts.no_default_features {
        cmd.arg("--no-default-features");
    }
    if opts.all_features {
        cmd.arg("--all-features");
    }
    if opts.workspace {
        cmd.arg("--workspace");
    }
    if opts.all_targets {
        cmd.arg("--all-targets");
    }
    if opts.lib {
        cmd.arg("--lib");
    }
    if opts.bins {
        cmd.arg("--bins");
    }
    if opts.examples {
        cmd.arg("--examples");
    }
    if opts.locked {
        cmd.arg("--locked");
    }
    if opts.frozen {
        cmd.arg("--frozen");
    }
    if opts.offline {
        cmd.arg("--offline");
    }
    if let Some(jobs) = &opts.jobs {
        cmd.arg("--jobs").arg(jobs);
    }
    for _ in 0..opts.verbose {
        cmd.arg("-v");
    }
    if opts.quiet {
        cmd.arg("--quiet");
    }
    if parse_json {
        cmd.arg("--message-format=json-render-diagnostics");
    }
    cmd.args(&opts.extra_cargo_args);

    Ok(cmd)
}

fn prepare_dos32_sysroot(
    root: &Path,
    tc: &ToolchainInfo,
    auto_setup: bool,
    mode_label: &str,
    keep_paths: bool,
) -> Result<(PathBuf, PathBuf, PathBuf), String> {
    let target_spec = dos32_target_spec_path(root);
    let linker_script = dos32_linker_script_path(root);
    let target_dir = dos32_target_dir(root);
    let sysroot32 = dos32_sysroot_dir(root);
    if !target_spec.is_file() {
        return Err(format!(
            "{mode_label} requires 32-bit target spec at {}",
            target_spec.display()
        ));
    }
    if !linker_script.is_file() {
        return Err(format!(
            "{mode_label} requires 32-bit linker script at {}",
            linker_script.display()
        ));
    }
    if tc.rust_lld().is_none() {
        return Err(format!(
            "{mode_label} requires `rust-lld` inside toolchain `{}` ({})",
            tc.selector,
            tc.rustlib_host_bin().display()
        ));
    }

    let core_rlib = sysroot32.join("libcore.rlib");
    let cb_rlib = sysroot32.join("libcompiler_builtins.rlib");
    let alloc_rlib = sysroot32.join("liballoc.rlib");
    let missing = !core_rlib.is_file() || !cb_rlib.is_file() || !alloc_rlib.is_file();

    let stored_sysroot = fs::read_to_string(target_dir.join("sysroot.path"))
        .ok()
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty());
    let wrong_rustc = stored_sysroot
        .as_deref()
        .is_some_and(|s| Path::new(s) != tc.sysroot.as_path());
    let stale_fp = auto_setup
        && dos32_sysroot_fingerprint(root, tc, keep_paths)
            .ok()
            .is_some_and(|expected| {
                fs::read_to_string(target_dir.join("fingerprint.txt"))
                    .ok()
                    .as_deref()
                    .map(str::trim)
                    != Some(expected.as_str())
            });

    if missing || wrong_rustc || stale_fp {
        if auto_setup {
            build_dos32_sysroot(root, tc, false, keep_paths)?;
        } else if missing {
            return Err(format!(
                "{TARGET_DOS32_TRIPLE} sysroot artifacts are not built yet (missing {}/{{libcore,libcompiler_builtins,liballoc}}.rlib).\n\
                 Run `cargo-rust16 setup` first (or pass `--auto-setup`).",
                sysroot32.display()
            ));
        } else if wrong_rustc {
            return Err(format!(
                "sysroot ({}) was built for a different rustc sysroot ({}) than `{}` ({}).\n\
                 Run `cargo-rust16 setup` (or pass `--auto-setup`) to rebuild it.",
                target_dir.display(),
                stored_sysroot.unwrap_or_default(),
                tc.selector,
                tc.sysroot.display()
            ));
        }
    }

    Ok((target_spec, linker_script, sysroot32))
}

fn resolve_le_linker_script(
    default_ld: &Path,
    base_dir: Option<&Path>,
    explicit_ld: Option<&Path>,
) -> Result<PathBuf, String> {
    if let Some(p) = explicit_ld {
        return resolve_existing_file(p, "--ld");
    }
    if let Some(dir) = base_dir {
        let local_vxd = dir.join("vxd.ld");
        if local_vxd.is_file() {
            return Ok(local_vxd);
        }
    }
    Ok(default_ld.to_path_buf())
}

#[allow(clippy::too_many_arguments)]
fn compute_dos32_fingerprint(
    tc: &ToolchainInfo,
    target_spec: &Path,
    linker_script: &Path,
    sysroot32: &Path,
    le_mode: bool,
    no_x87: bool,
    no_gc: bool,
    keep_paths: bool,
    def_path: Option<&Path>,
    res_path: Option<&Path>,
) -> Result<String, String> {
    let mut h = Sha256::new();
    h.update(b"rust16-dos32-build-fp-v5\n");
    hash_framed(&mut h, b":tc:", tc.version_verbose.as_bytes());
    hash_framed(&mut h, b":mode:", if le_mode { b"le" } else { b"dos32" });
    hash_framed(&mut h, b":x87:", if no_x87 { b"0" } else { b"1" });
    hash_framed(&mut h, b":gc:", if no_gc { b"0" } else { b"1" });
    hash_framed(&mut h, b":kp:", if keep_paths { b"1" } else { b"0" });
    if let Some(def) = def_path {
        let bytes = fs::read(def).map_err(|e| {
            format!(
                "reading --def {} for dos32 build fingerprint: {e}",
                def.display()
            )
        })?;
        hash_framed(&mut h, b":def:", &bytes);
    }
    if let Some(res) = res_path {
        let bytes = fs::read(res).map_err(|e| {
            format!(
                "reading --res {} for dos32 build fingerprint: {e}",
                res.display()
            )
        })?;
        hash_framed(&mut h, b":res:", &bytes);
    }
    hash_artifacts(
        &mut h,
        [
            target_spec.to_path_buf(),
            linker_script.to_path_buf(),
            sysroot32.join("libcore.rlib"),
            sysroot32.join("libcompiler_builtins.rlib"),
            sysroot32.join("liballoc.rlib"),
        ],
    )?;
    Ok(h.finalize_hex())
}

fn build_dos32_cargo_command(
    root: &Path,
    opts: &BuildOptions,
    subcommand: &str,
    parse_json: bool,
) -> Result<Command, String> {
    let mode_label = if opts.le { "--le" } else { "--hybrid" };
    let tc = discover_toolchain(opts.toolchain.as_deref())?;
    let (target_spec, default_ld, sysroot32) =
        prepare_dos32_sysroot(root, &tc, opts.auto_setup, mode_label, opts.keep_paths)?;

    let manifest = match &opts.manifest_path {
        Some(p) => resolve_abs(p)?,
        None => {
            let cwd = env::current_dir().map_err(|e| format!("reading cwd: {e}"))?;
            find_manifest_upwards(&cwd).ok_or_else(|| {
                "no Cargo.toml found in current directory or its parents (use --manifest-path)"
                    .to_string()
            })?
        }
    };
    if !manifest.is_file() {
        return Err(format!("manifest not found: {}", manifest.display()));
    }

    let linker_script = if opts.le {
        resolve_le_linker_script(&default_ld, manifest.parent(), opts.ld.as_deref())?
    } else {
        default_ld
    };
    let def_abs = match opts.def.as_deref() {
        Some(p) => Some(resolve_existing_file(p, "--def")?),
        None => None,
    };
    let res_abs = match opts.res.as_deref() {
        Some(p) => Some(resolve_existing_file(p, "--res")?),
        None => None,
    };

    let target_dir = match &opts.target_dir {
        Some(p) => Some(resolve_abs(p)?),
        None => None,
    };

    let fp32 = compute_dos32_fingerprint(
        &tc,
        &target_spec,
        &linker_script,
        &sysroot32,
        opts.le,
        opts.no_x87,
        opts.no_gc,
        opts.keep_paths,
        def_abs.as_deref(),
        res_abs.as_deref(),
    )?;

    let mut flags = vec![
        format!("-Ldependency={}", sysroot32.display()),
        "-Zunstable-options".to_string(),
        "-Cpanic=abort".to_string(),
        format!("--cfg=rust16_build=\"{fp32}\""),
        format!("--extern=core={}", sysroot32.join("libcore.rlib").display()),
        format!(
            "--extern=compiler_builtins={}",
            sysroot32.join("libcompiler_builtins.rlib").display()
        ),
        format!(
            "--extern=noprelude:alloc={}",
            sysroot32.join("liballoc.rlib").display()
        ),
        format!("-Clink-arg=-T{}", linker_script.display()),
        "-Clink-arg=--build-id=none".to_string(),
    ];
    let remap_extra = extra_remap_ancestors(&manifest);
    flags.extend(zero_path_rustc_flags(
        root,
        Some(&tc.sysroot),
        &remap_extra,
        opts.keep_paths,
        true,
    ));
    if opts.le {
        flags.push("-Clink-arg=--emit-relocs".to_string());
        flags.push("--cfg=rust16_format=\"le\"".to_string());
        flags.push("--cfg=rust16_cpu=\"386\"".to_string());
    }
    if !opts.no_gc {
        flags.push("-Clink-arg=--gc-sections".to_string());
    }
    for cfg in CHECK_CFG_FLAGS {
        flags.push((*cfg).to_string());
    }
    if let Ok(extra_rf) = env::var("RUST32_RUSTFLAGS") {
        for tok in extra_rf.split_whitespace() {
            flags.push(tok.to_string());
        }
    }

    let target_name = target_spec
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or(TARGET_DOS32_TRIPLE);
    let rustflags_cfg = format!(
        "target.\"{target_name}\".rustflags={}",
        json_string_array(&flags)
    );

    let mut cmd = Command::new(&tc.cargo);
    cmd.current_dir(root)
        .env_remove("RUSTFLAGS")
        .env_remove("CARGO_ENCODED_RUSTFLAGS")
        .env_remove("CARGO_BUILD_RUSTFLAGS")
        .env_remove("CARGO_TARGET_I386_UNKNOWN_DOS_RUSTFLAGS")
        .env_remove("CARGO_TARGET_DOS32_RUSTFLAGS")
        .env("RUSTC", &tc.rustc)
        .env("RUSTUP_TOOLCHAIN", &tc.selector)
        .env("RUST16_BUILD_FINGERPRINT", &fp32);

    if opts.no_x87 {
        cmd.env("RUST16_X87", "0");
    } else {
        cmd.env_remove("RUST16_X87");
    }

    cmd.arg(subcommand)
        .arg("-Zjson-target-spec")
        .arg("--config")
        .arg(&rustflags_cfg)
        .arg("--target")
        .arg(&target_spec)
        .arg("--manifest-path")
        .arg(&manifest);

    if let Some(td) = &target_dir {
        cmd.arg("--target-dir").arg(td);
    }
    opts.configure_profile(&mut cmd, subcommand)?;
    if let Some(bin) = &opts.bin {
        cmd.arg("--bin").arg(bin);
    }
    if let Some(example) = &opts.example {
        cmd.arg("--example").arg(example);
    }
    if let Some(pkg) = &opts.package {
        cmd.arg("--package").arg(pkg);
    }
    for feat in &opts.features {
        cmd.arg("--features").arg(feat);
    }
    if opts.no_default_features {
        cmd.arg("--no-default-features");
    }
    if opts.all_features {
        cmd.arg("--all-features");
    }
    if opts.workspace {
        cmd.arg("--workspace");
    }
    if opts.all_targets {
        cmd.arg("--all-targets");
    }
    if opts.lib {
        cmd.arg("--lib");
    }
    if opts.bins {
        cmd.arg("--bins");
    }
    if opts.examples {
        cmd.arg("--examples");
    }
    if opts.locked {
        cmd.arg("--locked");
    }
    if opts.frozen {
        cmd.arg("--frozen");
    }
    if opts.offline {
        cmd.arg("--offline");
    }
    if let Some(jobs) = &opts.jobs {
        cmd.arg("--jobs").arg(jobs);
    }
    for _ in 0..opts.verbose {
        cmd.arg("-v");
    }
    if opts.quiet {
        cmd.arg("--quiet");
    }
    if parse_json {
        cmd.arg("--message-format=json-render-diagnostics");
    }
    cmd.args(&opts.extra_cargo_args);

    Ok(cmd)
}

/// Compute the dedicated output path for a hybrid fat MZ `.EXE` so Cargo's cached
/// pure-16-bit `.exe` under `.../i8086-unknown-dos/...` is never overwritten in place.
pub fn hybrid_output_path(exe16: &Path) -> PathBuf {
    let comps: Vec<_> = exe16.components().collect();
    if let Some(idx) = comps
        .iter()
        .rposition(|c| c.as_os_str() == TARGET_DOS16_TRIPLE || c.as_os_str() == "dos16")
    {
        let mut out = PathBuf::new();
        for (i, c) in comps.iter().enumerate() {
            if i == idx {
                out.push(TARGET_HYBRID_DIR);
            } else {
                out.push(c.as_os_str());
            }
        }
        return out.with_extension("exe");
    }
    let stem = exe16
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or("hybrid");
    exe16.with_file_name(format!("{stem}-hybrid.exe"))
}

fn check_dos_8_3_outputs(paths: &[PathBuf], strict_83: bool) -> Result<(), String> {
    for path in paths {
        if let Err(reason) = validate_dos_8_3_name(path) {
            if strict_83 {
                return Err(format!(
                    "--strict-83 violation: {reason} ({})",
                    path.display()
                ));
            }
            eprintln!(
                "[rust16] warning: DOS 8.3 filename check: {reason} ({}); pass --strict-83 to enforce",
                path.display()
            );
        }
    }
    Ok(())
}

fn artifact_key(path: &Path) -> (bool, String) {
    let in_examples = path
        .parent()
        .and_then(|p| p.file_name())
        .and_then(|s| s.to_str())
        .is_some_and(|n| n.eq_ignore_ascii_case("examples"));
    let stem = path
        .file_stem()
        .and_then(|s| s.to_str())
        .unwrap_or_default()
        .to_ascii_lowercase();
    (in_examples, stem)
}

pub fn pair_hybrid_artifacts(
    exes16: &[PathBuf],
    exes32: &[PathBuf],
) -> Result<Vec<(PathBuf, PathBuf)>, String> {
    let mut pairs = Vec::with_capacity(exes16.len());
    for e16 in exes16 {
        let k16 = artifact_key(e16);
        let matched = exes32.iter().find(|e32| artifact_key(e32) == k16);
        match matched {
            Some(e32) => pairs.push((e16.clone(), e32.clone())),
            None => {
                return Err(format!(
                    "hybrid build produced 16-bit executable {} without matching 32-bit ELF artifact",
                    e16.display()
                ));
            }
        }
    }
    Ok(pairs)
}

fn run_cargo_json_executables(
    mut cmd: Command,
    label: &str,
    allow_cdylib: bool,
) -> Result<Vec<PathBuf>, String> {
    cmd.stdout(Stdio::piped()).stderr(Stdio::inherit());
    let output = cmd
        .output()
        .map_err(|e| format!("launching {label}: {e}"))?;
    if !output.status.success() {
        return Err(format!("{label} failed with {}", output.status));
    }
    let stdout_str = String::from_utf8_lossy(&output.stdout);
    let mut executables = Vec::new();
    for line in stdout_str.lines() {
        if extract_json_string_field(line, "reason").as_deref() != Some("compiler-artifact") {
            continue;
        }
        if let Some(exe) = extract_json_string_field(line, "executable") {
            executables.push(PathBuf::from(exe));
        } else if allow_cdylib
            && let Some(filenames) = extract_json_string_array_field(line, "filenames")
        {
            for file in filenames {
                let p = PathBuf::from(file);
                if is_linkable_cdylib_artifact(&p) {
                    executables.push(p);
                }
            }
        }
    }
    Ok(executables)
}

// Cargo may name the output "program.exe" while -o selects "PROGRAM.EXE"
// on a case-insensitive volume. Hard links create the same situation even on
// Unix, where copying onto the source can truncate the only copy. Avoid both
// self-copies and rewriting an unchanged DOS/NE executable on every warm build.
fn copy_artifact(src: &Path, dest: &Path) -> std::io::Result<()> {
    if src == dest {
        return Ok(());
    }
    if let Ok(existing) = fs::metadata(dest)
        && existing.is_file()
        && existing.len() == fs::metadata(src)?.len()
        && let Ok(bytes) = fs::read(dest)
        && bytes == fs::read(src)?
    {
        return Ok(());
    }
    fs::copy(src, dest)?;
    Ok(())
}

fn ensure_parent_dir(path: &Path) -> Result<(), String> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent)
            .map_err(|e| format!("creating output dir {}: {e}", parent.display()))?;
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn invoke_link16_le(
    root: &Path,
    linker: &Path,
    def_path: &Path,
    res_path: Option<&Path>,
    link_args: &[String],
    elf_in: &Path,
    out_path: &Path,
    keep_paths: bool,
) -> Result<(), String> {
    ensure_parent_dir(out_path)?;
    let mut link = Command::new(linker);
    link.arg("--le").arg("--def").arg(def_path);
    if let Some(res) = res_path {
        link.arg("--res").arg(res);
    }
    for la in link_args {
        if la == "--gc" || la == "--icf" || la == "--no-icf" || la.starts_with("--icf=") {
            continue;
        }
        link.arg(la);
    }
    link.arg(elf_in).arg("-o").arg(out_path);
    let status = link
        .status()
        .map_err(|e| format!("launching rust16-link --le: {e}"))?;
    if !status.success() {
        return Err(format!("rust16-link --le failed with {status}"));
    }
    if let Ok(meta) = fs::metadata(out_path) {
        eprintln!(
            "[rust16] Emitted Win386 LE VxD: {} ({} bytes)",
            display_path(out_path, Some(root), keep_paths),
            meta.len()
        );
    }
    Ok(())
}

/// Fast type/borrow/MIR check for a Cargo project targeting 16-bit DOS/Win16 or 32-bit PM/LE.
pub fn cargo_check(root: &Path, opts: &BuildOptions) -> Result<(), String> {
    validate_output_modes(
        opts.com,
        opts.hybrid,
        opts.ne,
        opts.le,
        &opts.cpu,
        opts.cpu_explicit,
        &opts.platform,
        opts.def.as_deref(),
        opts.res.as_deref(),
        opts.ld.as_deref(),
        false,
    )?;
    if opts.le {
        let mut cmd32 = build_dos32_cargo_command(root, opts, "check", false)?;
        let status32 = cmd32
            .status()
            .map_err(|e| format!("launching cargo check (win386 le): {e}"))?;
        if !status32.success() {
            return Err(format!("cargo check (win386 le) failed with {status32}"));
        }
        return Ok(());
    }
    let mut cmd = build_cargo_command(root, opts, "check", false, false)?;
    let status = cmd
        .status()
        .map_err(|e| format!("launching cargo check: {e}"))?;
    if !status.success() {
        return Err(format!("cargo check (dos16) failed with {status}"));
    }
    if opts.hybrid {
        let mut cmd32 = build_dos32_cargo_command(root, opts, "check", false)?;
        let status32 = cmd32
            .status()
            .map_err(|e| format!("launching cargo check (dos32): {e}"))?;
        if !status32.success() {
            return Err(format!("cargo check (dos32) failed with {status32}"));
        }
    }
    Ok(())
}

/// Build a Cargo project targeting 16-bit DOS, Win16 NE (`--ne`), Win386 LE (`--le`), or
/// fat 32-bit PM + 16-bit RM fallback (`--hybrid`).
/// When `capture_executables` is true, parses Cargo's JSON output and returns built executables.
pub fn cargo_build(
    root: &Path,
    opts: &BuildOptions,
    capture_executables: bool,
) -> Result<Vec<PathBuf>, String> {
    validate_output_modes(
        opts.com,
        opts.hybrid,
        opts.ne,
        opts.le,
        &opts.cpu,
        opts.cpu_explicit,
        &opts.platform,
        opts.def.as_deref(),
        opts.res.as_deref(),
        opts.ld.as_deref(),
        true,
    )?;

    let explicit_out = match opts.output.as_deref() {
        Some(p) => {
            let dest = resolve_abs(p)?;
            if opts.strict_83 {
                check_dos_8_3_outputs(std::slice::from_ref(&dest), true)?;
            }
            Some(dest)
        }
        None => None,
    };

    if opts.le {
        let def_abs = resolve_existing_file(
            opts.def
                .as_deref()
                .ok_or_else(|| "--le requires --def <file.def>".to_string())?,
            "--def",
        )?;
        let res_abs = match opts.res.as_deref() {
            Some(p) => Some(resolve_existing_file(p, "--res")?),
            None => None,
        };
        let linker = link16_path(root);
        if !linker.is_file() {
            if opts.auto_setup {
                setup(
                    root,
                    opts.toolchain.as_deref(),
                    false,
                    false,
                    false,
                    opts.keep_paths,
                )?;
            } else {
                return Err(format!(
                    "rust16-link not found at {} (run `cargo-rust16 setup` or pass `--auto-setup`)",
                    linker.display()
                ));
            }
        }

        let cmd32 = build_dos32_cargo_command(root, opts, "build", true)?;
        let elfs = run_cargo_json_executables(cmd32, "cargo build (win386 le)", false)?;
        if let Some(dest) = &explicit_out
            && elfs.len() != 1
        {
            return Err(format!(
                "--out / -o ({}) requires exactly one built artifact, but --le build produced {} (pass --bin <name>)",
                dest.display(),
                elfs.len()
            ));
        }
        let mut le_outs = Vec::with_capacity(elfs.len());
        for elf in elfs {
            let out = explicit_out
                .clone()
                .unwrap_or_else(|| elf.with_extension("386"));
            invoke_link16_le(
                root,
                &linker,
                &def_abs,
                res_abs.as_deref(),
                &opts.link_args,
                &elf,
                &out,
                opts.keep_paths,
            )?;
            le_outs.push(out);
        }
        check_dos_8_3_outputs(&le_outs, opts.strict_83)?;
        return Ok(le_outs);
    }

    if opts.hybrid {
        let cmd16 = build_cargo_command(root, opts, "build", true, true)?;
        let exes16 = run_cargo_json_executables(cmd16, "cargo build (dos16)", false)?;

        let cmd32 = build_dos32_cargo_command(root, opts, "build", true)?;
        let exes32 = run_cargo_json_executables(cmd32, "cargo build (dos32)", false)?;

        let pairs = pair_hybrid_artifacts(&exes16, &exes32)?;
        if let Some(dest) = &explicit_out
            && pairs.len() != 1
        {
            return Err(format!(
                "--out / -o ({}) requires exactly one built artifact, but --hybrid build produced {} (pass --bin <name>)",
                dest.display(),
                pairs.len()
            ));
        }
        let linker = link16_path(root);
        let mut hybrid_exes = Vec::with_capacity(pairs.len());
        for (prog16, prog32) in pairs {
            let out = explicit_out
                .clone()
                .unwrap_or_else(|| hybrid_output_path(&prog16));
            ensure_parent_dir(&out)?;
            let mut link = Command::new(&linker);
            link.arg("--hybrid").arg(&prog16).arg(&prog32);
            if let Some(reserve_kb) = opts.xms_reserve_kb {
                link.arg("--xms-reserve-kb").arg(reserve_kb.to_string());
            }
            link.arg("-o").arg(&out);
            let status = link
                .status()
                .map_err(|e| format!("launching link16 --hybrid: {e}"))?;
            if !status.success() {
                return Err(format!("link16 --hybrid failed with {status}"));
            }
            if let Ok(meta) = fs::metadata(&out) {
                eprintln!(
                    "[rust16] Emitted Hybrid DOS .EXE: {} ({} bytes)",
                    display_path(&out, Some(root), opts.keep_paths),
                    meta.len()
                );
            }
            hybrid_exes.push(out);
        }
        check_dos_8_3_outputs(&hybrid_exes, opts.strict_83)?;
        return Ok(hybrid_exes);
    }

    let user_msg_fmt = opts
        .extra_cargo_args
        .iter()
        .any(|a| a.starts_with("--message-format"));
    let parse_json = !user_msg_fmt
        || capture_executables
        || opts.com
        || opts.ne
        || explicit_out.is_some()
        || opts.strict_83;
    let mut cmd = build_cargo_command(root, opts, "build", parse_json, true)?;

    if !parse_json {
        let status = cmd
            .status()
            .map_err(|e| format!("launching cargo build: {e}"))?;
        if !status.success() {
            return Err(format!("cargo build failed with {status}"));
        }
        return Ok(Vec::new());
    }

    let label = if opts.ne {
        "cargo build (win16 ne)"
    } else {
        "cargo build"
    };
    let raw_exes = run_cargo_json_executables(cmd, label, opts.ne)?;
    if let Some(dest) = &explicit_out {
        if raw_exes.len() != 1 {
            return Err(format!(
                "--out / -o ({}) requires exactly one built artifact, but build produced {} (pass --bin <name>)",
                dest.display(),
                raw_exes.len()
            ));
        }
        let src = &raw_exes[0];
        ensure_parent_dir(dest)?;
        copy_artifact(src, dest).map_err(|e| {
            format!(
                "copying built artifact {} -> {}: {e}",
                display_path(src, Some(root), opts.keep_paths),
                display_path(dest, Some(root), opts.keep_paths)
            )
        })?;
        if let Ok(meta) = fs::metadata(dest) {
            let kind = if opts.ne {
                "Win16 NE"
            } else if opts.com {
                "DOS .COM"
            } else {
                "DOS .EXE"
            };
            eprintln!(
                "[rust16] Emitted {kind}: {} ({} bytes)",
                display_path(dest, Some(root), opts.keep_paths),
                meta.len()
            );
        }
        let outputs = vec![dest.clone()];
        check_dos_8_3_outputs(&outputs, opts.strict_83)?;
        return Ok(outputs);
    }

    let mut executables = Vec::with_capacity(raw_exes.len());
    for exe_path in raw_exes {
        if opts.com {
            let com_path = exe_path.with_extension("com");
            if com_path != exe_path {
                copy_artifact(&exe_path, &com_path).map_err(|e| {
                    format!(
                        "copying COM binary {} -> {}: {e}",
                        exe_path.display(),
                        com_path.display()
                    )
                })?;
                if let Ok(meta) = fs::metadata(&com_path) {
                    eprintln!(
                        "[rust16] Emitted DOS .COM: {} ({} bytes)",
                        display_path(&com_path, Some(root), opts.keep_paths),
                        meta.len()
                    );
                }
            }
            executables.push(com_path);
        } else if opts.ne {
            let ne_path = match exe_path.extension().and_then(|s| s.to_str()) {
                Some(ext) if ext.eq_ignore_ascii_case("exe") || ext.eq_ignore_ascii_case("so") => {
                    exe_path.with_extension("dll")
                }
                _ => exe_path.clone(),
            };
            if ne_path != exe_path {
                copy_artifact(&exe_path, &ne_path).map_err(|e| {
                    format!(
                        "copying Win16 NE binary {} -> {}: {e}",
                        exe_path.display(),
                        ne_path.display()
                    )
                })?;
            }
            if let Ok(meta) = fs::metadata(&ne_path) {
                eprintln!(
                    "[rust16] Emitted Win16 NE: {} ({} bytes)",
                    display_path(&ne_path, Some(root), opts.keep_paths),
                    meta.len()
                );
            }
            executables.push(ne_path);
        } else {
            executables.push(exe_path);
        }
    }
    check_dos_8_3_outputs(&executables, opts.strict_83)?;
    Ok(executables)
}

struct TempFileGuard(Option<PathBuf>);

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        if let Some(p) = self.0.take() {
            let _ = fs::remove_file(p);
        }
    }
}

fn rustc_single_le(root: &Path, opts: &RustcOptions, is_obj: bool) -> Result<PathBuf, String> {
    let input = resolve_abs(&opts.input)?;
    let output = resolve_abs(&opts.output)?;
    if !input.is_file() {
        return Err(format!("input source file not found: {}", input.display()));
    }
    ensure_parent_dir(&output)?;
    if !is_obj {
        check_dos_8_3_outputs(std::slice::from_ref(&output), opts.strict_83)?;
    }

    let def_abs = match opts.def.as_deref() {
        Some(p) => Some(resolve_existing_file(p, "--def")?),
        None if !is_obj => return Err("--le requires --def <file.def>".into()),
        None => None,
    };
    let res_abs = match opts.res.as_deref() {
        Some(p) => Some(resolve_existing_file(p, "--res")?),
        None => None,
    };

    let tc = discover_toolchain(opts.toolchain.as_deref())?;
    let (target_spec, default_ld, sysroot32) =
        prepare_dos32_sysroot(root, &tc, opts.auto_setup, "--le", opts.keep_paths)?;
    let linker_script = resolve_le_linker_script(&default_ld, input.parent(), opts.ld.as_deref())?;
    let linker = link16_path(root);
    if !is_obj && !linker.is_file() {
        if opts.auto_setup {
            setup(
                root,
                opts.toolchain.as_deref(),
                false,
                false,
                false,
                opts.keep_paths,
            )?;
        } else {
            return Err(format!(
                "rust16-link not found at {} (run `cargo-rust16 setup` or pass `--auto-setup`)",
                linker.display()
            ));
        }
    }

    let temp_elf = if is_obj {
        TempFileGuard(None)
    } else {
        let seq = TEMP_OBJ_SEQ.fetch_add(1, Ordering::Relaxed);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        TempFileGuard(Some(std::env::temp_dir().join(format!(
            "rust16_le_{}_{}_{}.elf",
            std::process::id(),
            seq,
            nanos
        ))))
    };

    let remap_extra = extra_remap_ancestors(&input);
    let zp_flags =
        zero_path_rustc_flags(root, Some(&tc.sysroot), &remap_extra, opts.keep_paths, true);

    let mut cmd = Command::new(&tc.rustc);
    cmd.arg(format!("--edition={}", opts.edition))
        .arg("-Zunstable-options")
        .arg("--target")
        .arg(&target_spec)
        .args(&zp_flags)
        .arg("-Cpanic=abort")
        .arg("--cfg=rust16_cpu=\"386\"")
        .arg("--cfg=rust16_format=\"le\"")
        .args(CHECK_CFG_FLAGS)
        .arg("-L")
        .arg(format!("dependency={}", sysroot32.display()))
        .arg("--extern")
        .arg(format!("core={}", sysroot32.join("libcore.rlib").display()))
        .arg("--extern")
        .arg(format!(
            "compiler_builtins={}",
            sysroot32.join("libcompiler_builtins.rlib").display()
        ))
        .arg("--extern")
        .arg(format!(
            "noprelude:alloc={}",
            sysroot32.join("liballoc.rlib").display()
        ));

    opts.configure_optimization(&mut cmd, false, false);

    if is_obj {
        cmd.args(["--crate-type=lib", "--emit=obj"]);
    } else {
        cmd.args(["--crate-type=bin", "--emit=link"])
            .arg(format!("-Clink-arg=-T{}", linker_script.display()))
            .arg("-Clink-arg=--build-id=none")
            .arg("-Clink-arg=--emit-relocs");
        if !opts.no_gc {
            cmd.arg("-Clink-arg=--gc-sections");
        }
    }

    if let Ok(extra_rf) = env::var("RUST32_RUSTFLAGS") {
        for tok in extra_rf.split_whitespace() {
            cmd.arg(tok);
        }
    }

    cmd.args(&opts.extra_rustc_args);
    let rustc_out = temp_elf.0.as_deref().unwrap_or(&output);
    cmd.arg(&input).arg("-o").arg(rustc_out);

    let status = cmd
        .status()
        .map_err(|e| format!("launching rustc (win386 le): {e}"))?;
    if !status.success() {
        return Err(format!("rustc (win386 le) failed with {status}"));
    }

    if let Some(elf) = temp_elf.0.as_deref() {
        let def = def_abs
            .as_deref()
            .ok_or_else(|| "--le requires --def <file.def>".to_string())?;
        invoke_link16_le(
            root,
            &linker,
            def,
            res_abs.as_deref(),
            &opts.link_args,
            elf,
            &output,
            opts.keep_paths,
        )?;
    }

    Ok(output)
}

/// Compile a single Rust source file into a 16-bit DOS `.EXE`/`.COM`/`.OBJ`, Win16 NE, or Win386 LE.
pub fn rustc_single(root: &Path, opts: &RustcOptions) -> Result<PathBuf, String> {
    let is_obj = opts.emit_obj
        || opts
            .output
            .extension()
            .and_then(|s| s.to_str())
            .is_some_and(|e| e.eq_ignore_ascii_case("obj"));
    let eff_cpu = validate_output_modes(
        opts.com,
        false,
        opts.ne,
        opts.le,
        &opts.cpu,
        opts.cpu_explicit,
        &opts.platform,
        opts.def.as_deref(),
        opts.res.as_deref(),
        opts.ld.as_deref(),
        !is_obj,
    )?;

    if opts.le {
        return rustc_single_le(root, opts, is_obj);
    }

    let eff_platform = effective_platform_for_mode(&opts.platform, opts.ne);
    let def_abs = match opts.def.as_deref() {
        Some(p) => Some(resolve_existing_file(p, "--def")?),
        None => None,
    };
    let res_abs = match opts.res.as_deref() {
        Some(p) => Some(resolve_existing_file(p, "--res")?),
        None => None,
    };

    let prep = prepare_for_build(
        root,
        opts.toolchain.as_deref(),
        eff_platform,
        opts.runtime.as_deref(),
        opts.auto_setup,
        opts.keep_paths,
    )?;

    let input = resolve_abs(&opts.input)?;
    let output = resolve_abs(&opts.output)?;
    if !input.is_file() {
        return Err(format!("input source file not found: {}", input.display()));
    }
    ensure_parent_dir(&output)?;

    let is_com = !is_obj
        && !opts.ne
        && (opts.com
            || output
                .extension()
                .and_then(|s| s.to_str())
                .is_some_and(|e| e.eq_ignore_ascii_case("com")));
    if !is_obj {
        check_dos_8_3_outputs(std::slice::from_ref(&output), opts.strict_83)?;
    }

    let mut extra_objects = Vec::new();
    for obj in &opts.objects {
        extra_objects.push(resolve_abs(obj)?);
    }

    // Bare single-file `main16` programs (like `examples/mir.rs`) omit `#![no_main]`
    // and `#[panic_handler]`; compile those as `--crate-type=lib --emit=obj` and link
    // via `link16` directly, while `#![no_main]` files use `--crate-type=bin --emit=link`.
    let src_text = fs::read_to_string(&input).unwrap_or_default();
    let link_via_obj =
        !is_obj && !src_text.contains("no_main") && !src_text.contains("panic_handler");

    let temp_guard = if link_via_obj {
        let seq = TEMP_OBJ_SEQ.fetch_add(1, Ordering::Relaxed);
        let nanos = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        TempFileGuard(Some(std::env::temp_dir().join(format!(
            "rust16_single_{}_{}_{}.obj",
            std::process::id(),
            seq,
            nanos
        ))))
    } else {
        TempFileGuard(None)
    };

    let target_spec = dos16_target_spec_path(root);
    let mut cmd = Command::new(&prep.tc.rustc);
    cmd.env("RUST16_LINKER", &prep.linker)
        .env("RUST16_RUNTIME", &prep.runtime)
        .env("RUST16_PLATFORM", eff_platform)
        .env(
            "RUST16_FORMAT",
            if opts.ne {
                "ne"
            } else if is_com {
                "com"
            } else {
                "exe"
            },
        );
    if opts.ne {
        cmd.env("RUST16_NO_RT", "1");
        if let Some(def) = &def_abs {
            cmd.env("RUST16_NE_DEF", def);
        } else {
            cmd.env_remove("RUST16_NE_DEF");
        }
        if let Some(res) = &res_abs {
            cmd.env("RUST16_NE_RES", res);
        } else {
            cmd.env_remove("RUST16_NE_RES");
        }
    } else {
        cmd.env_remove("RUST16_NO_RT");
        cmd.env_remove("RUST16_NE_DEF");
        cmd.env_remove("RUST16_NE_RES");
    }
    if opts.no_x87 {
        cmd.env("RUST16_X87", "0");
    } else {
        cmd.env_remove("RUST16_X87");
    }
    if opts.keep_paths {
        cmd.env("RUST16_KEEP_PATHS", "1");
    } else {
        cmd.env_remove("RUST16_KEEP_PATHS");
    }

    if !extra_objects.is_empty() {
        let joined =
            env::join_paths(&extra_objects).map_err(|e| format!("joining RUST16_OBJECTS: {e}"))?;
        cmd.env("RUST16_OBJECTS", joined);
    } else {
        cmd.env_remove("RUST16_OBJECTS");
    }

    let remap_extra = extra_remap_ancestors(&input);
    let zp_flags = zero_path_rustc_flags(
        root,
        Some(&prep.tc.sysroot),
        &remap_extra,
        opts.keep_paths,
        false,
    );

    cmd.arg(format!("--edition={}", opts.edition))
        .arg("-Zunstable-options")
        .arg(format!("-Zcodegen-backend={}", prep.plugin.display()))
        .arg("--target")
        .arg(&target_spec)
        .args(&zp_flags)
        .arg("-Cpanic=abort")
        .arg(format!("-Ctarget-cpu={eff_cpu}"))
        .arg(format!("--cfg=rust16_cpu=\"{eff_cpu}\""))
        .args(CHECK_CFG_FLAGS)
        .arg("-L")
        .arg(format!("dependency={}", prep.sysroot_out.display()))
        .arg("--extern")
        .arg(format!(
            "core={}",
            prep.sysroot_out.join("libcore.rlib").display()
        ))
        .arg("--extern")
        .arg(format!(
            "compiler_builtins={}",
            prep.sysroot_out.join("libcompiler_builtins.rlib").display()
        ))
        .arg("--extern")
        .arg(format!(
            "noprelude:alloc={}",
            prep.sysroot_out.join("liballoc.rlib").display()
        ));

    opts.configure_optimization(&mut cmd, true, is_com);
    let optimized = opts.release || opts.level(is_com).is_some_and(OptLevel::optimized);

    if let Some(icf) = opts.icf.as_deref() {
        validate_icf(icf)?;
    }
    let eff_link_args = apply_default_icf(
        effective_link_args(&opts.link_args, optimized, is_com, opts.no_gc),
        opts.icf.as_deref(),
        optimized,
        is_com,
    );
    if is_com {
        cmd.arg("--cfg=rust16_format=\"com\"");
    } else if opts.ne {
        cmd.arg("--cfg=rust16_format=\"ne\"");
    }

    if is_obj || link_via_obj {
        cmd.args(["--crate-type=lib", "--emit=obj"]);
    } else {
        cmd.args(["--crate-type=bin", "--emit=link"]);
        for la in &eff_link_args {
            cmd.arg(format!("-Clink-arg={la}"));
        }
    }

    if let Ok(extra_rf) = env::var("RUST16_RUSTFLAGS") {
        for tok in extra_rf.split_whitespace() {
            cmd.arg(tok);
        }
    }

    cmd.args(&opts.extra_rustc_args);
    let rustc_out = temp_guard.0.as_deref().unwrap_or(&output);
    cmd.arg(&input).arg("-o").arg(rustc_out);

    let status = cmd.status().map_err(|e| format!("launching rustc: {e}"))?;
    if !status.success() {
        return Err(format!("rustc failed with {status}"));
    }

    if let Some(tmp) = temp_guard.0.as_deref() {
        let mut link = Command::new(&prep.linker);
        if opts.ne {
            link.arg("--ne");
            if let Some(def) = &def_abs {
                link.arg("--def").arg(def);
            }
            if let Some(res) = &res_abs {
                link.arg("--res").arg(res);
            }
        } else if is_com {
            link.arg("--com");
        }
        for la in &eff_link_args {
            link.arg(la);
        }
        if eff_platform == "dos" && !opts.ne {
            link.arg(&prep.runtime);
        }
        for extra in &extra_objects {
            link.arg(extra);
        }
        link.arg(tmp).arg("-o").arg(&output);
        let link_status = link
            .status()
            .map_err(|e| format!("launching link16: {e}"))?;
        if !link_status.success() {
            return Err(format!("link16 failed with {link_status}"));
        }
    }

    Ok(output)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cargo_levels_keep_profile_types_and_explicit_com_overrides() {
        let mut opts = BuildOptions {
            com: true,
            ..BuildOptions::default()
        };
        assert!(opts.auto_com());
        opts.opt_level = Some(OptLevel::Off);
        assert!(!opts.auto_com());
        for (name, literal) in [("0", "0"), ("2", "2"), ("s", "\"s\""), ("z", "\"z\"")] {
            opts.opt_level = Some(OptLevel::parse(name).unwrap());
            opts.profile = Some("compact".to_string());
            let mut cmd = Command::new("cargo");
            opts.configure_profile(&mut cmd, "build").unwrap();
            let args: Vec<_> = cmd.get_args().map(|a| a.to_str().unwrap()).collect();
            assert_eq!(&args[..3], ["--profile", "compact", "--config"]);
            assert_eq!(args[3], format!("profile.\"compact\".opt-level={literal}"));
        }
        opts.release = true;
        assert!(opts.profile_name().is_err());
        opts.profile = None;
        assert_eq!(opts.profile_name().unwrap(), "release");
    }

    #[test]
    fn artifact_output_preserves_source_aliases_and_refreshes_changed_files() {
        let id = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .unwrap()
            .as_nanos();
        let dir = env::temp_dir().join(format!("rust16-copy-{}-{id}", std::process::id()));
        fs::create_dir_all(dir.join("sub")).unwrap();
        let src = dir.join("out.exe");
        let alias = dir.join("alias.exe");
        let dest = dir.join("dest.exe");
        fs::write(&src, b"MZone").unwrap();
        copy_artifact(&src, &dir.join("sub/../out.exe")).unwrap();
        // DOS volumes and sandboxed temporary directories may not support links.
        if fs::hard_link(&src, &alias).is_ok() {
            copy_artifact(&src, &alias).unwrap();
        }
        assert_eq!(fs::read(&src).unwrap(), b"MZone");
        #[cfg(windows)]
        copy_artifact(&src, &dir.join("OUT.EXE")).unwrap();
        copy_artifact(&src, &dest).unwrap();
        assert_eq!(fs::read(&dest).unwrap(), b"MZone");
        fs::write(&src, b"MZtwo").unwrap();
        copy_artifact(&src, &dest).unwrap();
        assert_eq!(fs::read(&dest).unwrap(), b"MZtwo");
        fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn build_hash_is_ordered_bounded_and_independent_of_worker_count() {
        let mut bytes = vec![0u8; 2 * CHUNK_BYTES + 1];
        bytes[CHUNK_BYTES] = 21;
        let digest = |data: &[u8], n: usize| {
            let mut h = Sha256::new();
            let mut buf = Vec::new();
            hash_contents(&mut h, data, data.len() as u64, &mut buf, n).unwrap();
            assert!(buf.len() <= MAX_WORKERS * CHUNK_BYTES);
            h.finalize()
        };
        let ordered = digest(&bytes, 1);
        assert_eq!(ordered, digest(&bytes, 2));
        assert_eq!(ordered, digest(&bytes, usize::MAX));
        assert_ne!(ordered, digest(&bytes[..2 * CHUNK_BYTES], 1));
        bytes.swap(0, CHUNK_BYTES);
        assert_ne!(ordered, digest(&bytes, 3));
        for len in [0, 2] {
            assert!(hash_contents(&mut Sha256::new(), &[1][..], len, &mut Vec::new(), 1).is_err());
        }
    }

    #[test]
    fn effective_link_args_auto_gc_and_no_gc() {
        assert_eq!(
            effective_link_args(&[], false, false, false),
            Vec::<String>::new()
        );
        assert_eq!(effective_link_args(&[], true, false, false), vec!["--gc"]);
        assert_eq!(effective_link_args(&[], false, true, false), vec!["--gc"]);
        assert_eq!(
            effective_link_args(&[], true, true, true),
            Vec::<String>::new()
        );
        assert_eq!(
            effective_link_args(&["--gc".into(), "--stats".into()], true, false, false),
            vec!["--gc", "--stats"]
        );
        assert_eq!(
            effective_link_args(&["--gc".into(), "--stats".into()], true, false, true),
            vec!["--stats"]
        );

        // --icf=safe default ON for release/com, explicit override works, invalid rejected
        assert_eq!(
            apply_default_icf(vec!["--gc".into()], None, true, false),
            vec!["--gc", "--icf=safe"]
        );
        assert_eq!(
            apply_default_icf(vec!["--gc".into()], None, false, true),
            vec!["--gc", "--icf=safe"]
        );
        assert_eq!(
            apply_default_icf(Vec::new(), None, false, false),
            Vec::<String>::new()
        );
        assert_eq!(
            apply_default_icf(vec!["--gc".into()], Some("none"), true, false),
            vec!["--gc", "--icf=none"]
        );
        assert_eq!(
            apply_default_icf(vec!["--gc".into()], Some("all"), true, false),
            vec!["--gc", "--icf=all"]
        );
        assert!(validate_icf("safe").is_ok());
        assert!(validate_icf("all").is_ok());
        assert!(validate_icf("none").is_ok());
        assert!(validate_icf("invalid").is_err());
    }

    #[test]
    fn fingerprint_detects_any_artifact_or_target_spec_change() {
        let base = std::env::temp_dir().join(format!("rust16_fp_test_{}", std::process::id()));
        let _ = fs::remove_dir_all(&base);
        fs::create_dir_all(base.join("targets")).unwrap();
        fs::create_dir_all(base.join("sysroot")).unwrap();

        let dos16 = base.join("targets").join("i8086-unknown-dos.json");
        let plugin = base.join("plugin.dll");
        let linker = base.join("link16.exe");
        let rt = base.join("RT.OBJ");
        let core = base.join("sysroot").join("libcore.rlib");
        let cb = base.join("sysroot").join("libcompiler_builtins.rlib");
        let alloc = base.join("sysroot").join("liballoc.rlib");

        fs::write(&dos16, b"{}").unwrap();
        fs::write(&plugin, b"plugin-v1").unwrap();
        fs::write(&linker, b"linker-v1").unwrap();
        fs::write(&rt, b"rt-v1").unwrap();
        fs::write(&core, b"core-v1").unwrap();
        fs::write(&cb, b"cb-v1").unwrap();
        fs::write(&alloc, b"alloc-v1").unwrap();

        let prep = PreparedToolchain {
            tc: ToolchainInfo {
                selector: "nightly".into(),
                sysroot: base.clone(),
                rustc: base.join("rustc"),
                cargo: base.join("cargo"),
                version_verbose: "rustc 1.102.0-nightly".into(),
                release: "1.102.0-nightly".into(),
                commit_hash: "09a4ad6b6".into(),
                host: "x86_64-pc-windows-msvc".into(),
                has_rust_src: true,
                has_rustc_dev: true,
                has_llvm_tools: true,
            },
            plugin: plugin.clone(),
            linker: linker.clone(),
            sysroot_out: base.join("sysroot"),
            runtime: rt.clone(),
        };

        let def = base.join("DRV.DEF");
        let res = base.join("res.json");
        fs::write(&def, b"LIBRARY DRV\nEXETYPE WINDOWS\n").unwrap();
        fs::write(&res, b"{\"version\":1}").unwrap();

        let fp0 = compute_fingerprint(
            &base,
            "dos",
            false,
            false,
            "8086",
            false,
            false,
            &[],
            &prep,
            &[],
            None,
            None,
        )
        .unwrap();
        // Mutating RT.OBJ must invalidate fingerprint
        fs::write(&rt, b"rt-v2").unwrap();
        let fp1 = compute_fingerprint(
            &base,
            "dos",
            false,
            false,
            "8086",
            false,
            false,
            &[],
            &prep,
            &[],
            None,
            None,
        )
        .unwrap();
        assert_ne!(fp0, fp1);
        // Mutating dos16.json must invalidate fingerprint
        fs::write(&dos16, b"{\"max-atomic-width\":64}").unwrap();
        let fp2 = compute_fingerprint(
            &base,
            "dos",
            false,
            false,
            "8086",
            false,
            false,
            &[],
            &prep,
            &[],
            None,
            None,
        )
        .unwrap();
        assert_ne!(fp1, fp2);
        // Mutating backend plugin must invalidate fingerprint
        fs::write(&plugin, b"plugin-v2").unwrap();
        let fp3 = compute_fingerprint(
            &base,
            "dos",
            false,
            false,
            "8086",
            false,
            false,
            &[],
            &prep,
            &[],
            None,
            None,
        )
        .unwrap();
        assert_ne!(fp2, fp3);
        // Switching MZ -> COM must invalidate fingerprint
        let fp4 = compute_fingerprint(
            &base,
            "dos",
            true,
            false,
            "8086",
            false,
            false,
            &[],
            &prep,
            &[],
            None,
            None,
        )
        .unwrap();
        assert_ne!(fp3, fp4);
        // Toggling --no-x87 must invalidate fingerprint
        let fp5 = compute_fingerprint(
            &base,
            "dos",
            true,
            false,
            "8086",
            true,
            false,
            &[],
            &prep,
            &[],
            None,
            None,
        )
        .unwrap();
        assert_ne!(fp4, fp5);
        // Toggling --keep-paths must invalidate fingerprint
        let fp5_kp = compute_fingerprint(
            &base,
            "dos",
            true,
            false,
            "8086",
            true,
            true,
            &[],
            &prep,
            &[],
            None,
            None,
        )
        .unwrap();
        assert_ne!(fp5, fp5_kp);
        // Switching to NE + mutating .def / .res must invalidate fingerprint
        let fp6 = compute_fingerprint(
            &base,
            "win16",
            false,
            true,
            "386",
            false,
            false,
            &[],
            &prep,
            &[],
            Some(&def),
            Some(&res),
        )
        .unwrap();
        assert_ne!(fp5, fp6);
        fs::write(&def, b"LIBRARY DRV2\nEXETYPE WINDOWS\n").unwrap();
        let fp7 = compute_fingerprint(
            &base,
            "win16",
            false,
            true,
            "386",
            false,
            false,
            &[],
            &prep,
            &[],
            Some(&def),
            Some(&res),
        )
        .unwrap();
        assert_ne!(fp6, fp7);
        fs::write(&res, b"{\"version\":2}").unwrap();
        let fp8 = compute_fingerprint(
            &base,
            "win16",
            false,
            true,
            "386",
            false,
            false,
            &[],
            &prep,
            &[],
            Some(&def),
            Some(&res),
        )
        .unwrap();
        assert_ne!(fp7, fp8);

        let assets = base.join("assets");
        fs::create_dir_all(&assets).unwrap();
        let icon = assets.join("space icon.ico");
        fs::write(&icon, b"icon0").unwrap();
        fs::write(
            &res,
            r#"{
            "base_dir": "assets",
            "metadata": {"icons": [{"path":"absent"}]},
            "icons": [{"flags":["MOVEABLE"], "id":1, "path":"space\u0020icon.ico"}]
        }"#,
        )
        .unwrap();
        let fingerprint = || {
            compute_fingerprint(
                &base,
                "win16",
                false,
                true,
                "386",
                false,
                false,
                &[],
                &prep,
                &[],
                Some(&def),
                Some(&res),
            )
        };
        let fp9 = fingerprint().unwrap();
        fs::write(&icon, b"icon1").unwrap();
        assert_ne!(fp9, fingerprint().unwrap());
        fs::remove_file(&icon).unwrap();
        assert!(fingerprint().unwrap_err().contains("space icon.ico"));

        let _ = fs::remove_dir_all(&base);
    }

    #[test]
    fn ne_and_le_mode_validation_and_default_cpu() {
        let def = Path::new("DRV.DEF");
        let res = Path::new("res.json");
        let ld = Path::new("vxd.ld");

        // --ne defaults CPU to 386 when not explicit, allows explicit 286/386, rejects 8086/186
        assert_eq!(
            validate_output_modes(
                false,
                false,
                true,
                false,
                "8086",
                false,
                "dos",
                Some(def),
                Some(res),
                None,
                true
            )
            .unwrap(),
            "386"
        );
        assert_eq!(
            validate_output_modes(
                false,
                false,
                true,
                false,
                "286",
                true,
                "win16",
                Some(def),
                None,
                None,
                true
            )
            .unwrap(),
            "286"
        );
        assert!(
            validate_output_modes(
                false,
                false,
                true,
                false,
                "8086",
                true,
                "dos",
                Some(def),
                None,
                None,
                true
            )
            .is_err()
        );
        assert!(
            validate_output_modes(
                false, false, true, false, "8086", false, "dos", None, None, None, true
            )
            .is_err()
        );
        // cargo check allows --ne without --def
        assert_eq!(
            validate_output_modes(
                false, false, true, false, "8086", false, "dos", None, None, None, false
            )
            .unwrap(),
            "386"
        );
        // --ne rejects --ld and mutually exclusive modes
        assert!(
            validate_output_modes(
                false,
                false,
                true,
                false,
                "386",
                true,
                "dos",
                Some(def),
                None,
                Some(ld),
                true
            )
            .is_err()
        );
        assert!(
            validate_output_modes(
                true,
                false,
                true,
                false,
                "386",
                true,
                "dos",
                Some(def),
                None,
                None,
                true
            )
            .is_err()
        );
        assert!(
            validate_output_modes(
                false,
                false,
                true,
                true,
                "386",
                true,
                "dos",
                Some(def),
                None,
                None,
                true
            )
            .is_err()
        );

        // --le targets 386, requires --def on build, allows --ld and --res, rejects explicit 286
        assert_eq!(
            validate_output_modes(
                false,
                false,
                false,
                true,
                "8086",
                false,
                "dos",
                Some(def),
                Some(res),
                Some(ld),
                true
            )
            .unwrap(),
            "386"
        );
        assert!(
            validate_output_modes(
                false, false, false, true, "8086", false, "dos", None, None, None, true
            )
            .is_err()
        );
        assert_eq!(
            validate_output_modes(
                false, false, false, true, "8086", false, "dos", None, None, None, false
            )
            .unwrap(),
            "386"
        );
        assert!(
            validate_output_modes(
                false,
                false,
                false,
                true,
                "286",
                true,
                "dos",
                Some(def),
                None,
                None,
                true
            )
            .is_err()
        );

        // MZ / COM reject --def, --res, --ld
        assert!(
            validate_output_modes(
                false,
                false,
                false,
                false,
                "8086",
                false,
                "dos",
                Some(def),
                None,
                None,
                true
            )
            .is_err()
        );
        assert!(
            validate_output_modes(
                true,
                false,
                false,
                false,
                "8086",
                false,
                "dos",
                None,
                Some(res),
                None,
                true
            )
            .is_err()
        );
        assert!(
            validate_output_modes(
                false,
                false,
                false,
                false,
                "8086",
                false,
                "dos",
                None,
                None,
                Some(ld),
                true
            )
            .is_err()
        );

        // cdylib artifact filter skips non-linked metadata/library files
        assert!(is_linkable_cdylib_artifact(Path::new("vbesvga.dll")));
        assert!(is_linkable_cdylib_artifact(Path::new("libvbesvga.so")));
        assert!(is_linkable_cdylib_artifact(Path::new("VBESVGA.DRV")));
        assert!(!is_linkable_cdylib_artifact(Path::new("libvbesvga.rlib")));
        assert!(!is_linkable_cdylib_artifact(Path::new("libvbesvga.rmeta")));
        assert!(!is_linkable_cdylib_artifact(Path::new("vbesvga.d")));
        assert!(!is_linkable_cdylib_artifact(Path::new("vbesvga.obj")));
    }

    #[test]
    fn hybrid_output_path_and_pairing() {
        let p16 = Path::new(r"C:\proj\target\i8086-unknown-dos\release\hybrid16.exe");
        let out = hybrid_output_path(p16);
        assert_eq!(
            out,
            Path::new(r"C:\proj\target\i386-unknown-dos-hybrid\release\hybrid16.exe")
        );

        let ex16 = Path::new(r"C:\proj\target\i8086-unknown-dos\debug\examples\demo.exe");
        let ex_out = hybrid_output_path(ex16);
        assert_eq!(
            ex_out,
            Path::new(r"C:\proj\target\i386-unknown-dos-hybrid\debug\examples\demo.exe")
        );

        let p32 = PathBuf::from(r"C:\proj\target\i386-unknown-dos\release\hybrid16");
        let ex32 = PathBuf::from(r"C:\proj\target\i386-unknown-dos\debug\examples\demo");
        let pairs = pair_hybrid_artifacts(
            &[p16.to_path_buf(), ex16.to_path_buf()],
            &[ex32.clone(), p32.clone()],
        )
        .unwrap();
        assert_eq!(pairs.len(), 2);
        assert_eq!(pairs[0], (p16.to_path_buf(), p32));
        assert_eq!(pairs[1], (ex16.to_path_buf(), ex32));
    }
}
