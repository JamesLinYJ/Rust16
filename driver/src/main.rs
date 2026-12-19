//! `cargo-rust16`: Cross-platform CLI driver for building and running 16-bit real-mode x86 DOS
//! Rust programs on Windows, Linux, and macOS (zero Python, bash, `patch`, or symlink deps).

pub(crate) mod archive;
pub(crate) mod builder;
pub(crate) mod patch;
pub(crate) mod paths;
pub(crate) mod runner;
pub(crate) mod sha256;
pub(crate) mod toolchain;

use std::env;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::process;

use builder::{BuildOptions, OptLevel, RustcOptions, cargo_build, cargo_check, rustc_single};
use paths::find_repo_root;
use runner::{RunOptions, run_in_dosbox};

fn print_help() {
    println!(
        "\
cargo-rust16 — cross-platform 16-bit real-mode x86 DOS Rust toolchain driver

USAGE:
    cargo-rust16 <COMMAND> [OPTIONS]
    cargo rust16 <COMMAND> [OPTIONS]
    rust16-rustc <INPUT.RS> [RUSTC OPTIONS]

COMMANDS:
    check-env        Inspect installed Rust nightly, backend plugin, rustlib sysroot, rust16-link, DOSBox-X
    setup            Build host tools (rust16-mkrt/link/bios/seed), RT.OBJ, backend plugin & rustlib sysroot
    build-toolchain  Alias for `setup`
    seed             Build self-hosted dist/RUST16.EXE & dist/LINK16.EXE (replaces scripts/seed.sh)
    check            Type- and borrow-check a Cargo project for i8086-unknown-dos without linking
    build            Build a Cargo project targeting i8086-unknown-dos (and i386-unknown-dos with --hybrid)
    rustc            Compile a single Rust file to a DOS .EXE, .COM, or .OBJ (also via `rust16-rustc`)
    run              Build (or take --binary) and run headlessly in DOSBox-X, propagating exit code
    help             Show this help message

COMMON OPTIONS:
    --toolchain <NAME>     Rust toolchain to use (default: $RUST16_TOOLCHAIN or `nightly`)
    --cpu <CPU>            Target CPU: 8086, 8088, 186, 286, 386 (default: $RUST16_CPU or 8086)
    --com                  Link flat single-segment DOS .COM binary (passes --com to rust16-link)
    --hybrid               Build fat 32-bit PM + 16-bit RM fallback .EXE via `rust16-link --hybrid`
    --ne                   Build Win16 16-bit protected-mode NE DLL/driver via `rust16-link --ne`
    --le                   Build Win386 32-bit Ring-0 LE VxD via `i386-unknown-dos` + `rust16-link --le`
    --def <FILE.DEF>       Module definition file (required for --ne and --le)
    --res <MANIFEST.JSON>  Win16/Win386 pure-Rust resource manifest (optional for --ne and --le)
    --ld <SCRIPT.LD>       Custom 32-bit linker script for --le (defaults to <crate>/vxd.ld or i386-unknown-dos.ld)
    -o, --out <OUTPUT>     Write final linked artifact directly to <OUTPUT> (e.g. VBESVGA.DRV, VDDVBE.386)
    --no-x87               Disable 16-bit runtime x87 FPU fast path (forces SoftFloat, RUST16_X87=0)
    --strict-83            Fail build if any emitted DOS .EXE/.COM filename violates strict DOS 8.3 rules
    --keep-paths           Opt out of default zero-path-leak redaction (or set RUST16_KEEP_PATHS=1)
    --xms-reserve-kb <KB>  XMS headroom reserved for DOS in --hybrid builds (passed to rust16-link)
    --release              Use Cargo's release profile (single-file default -Os)
    --opt-level <LEVEL>    Rust optimization level 0, 1, 2, 3, s, z
    -O, -O<LEVEL>          -O means -O3. Also accepts -C opt-level=<LEVEL>
    --auto-setup           Run `setup` automatically if toolchain artifacts are missing

SETUP OPTIONS:
    --force                Rebuild the patched core/alloc/compiler_builtins sysroot even if cached
    --seed                 Also build self-hosted dist/RUST16.EXE and dist/LINK16.EXE
    --sysroot-only         Only rebuild target/sysroot/lib/rustlib/{{i8086,i386}}-unknown-dos

BUILD / CHECK OPTIONS:
    --manifest-path <P>    Path to Cargo.toml (defaults to nearest Cargo.toml)
    --target-dir <DIR>     Override Cargo target directory
    --profile <NAME>       Use dev, release, test, bench, or a custom Cargo profile
    --bin <NAME>           Build only the specified binary
    --example <NAME>       Build only the specified example
    --package, -p <PKG>    Package to build
    --features, -F <LIST>  Space or comma separated list of features to activate
    --no-default-features  Do not activate the `default` feature
    --all-features         Activate all available features
    --workspace            Build/check all packages in the workspace
    --all-targets          Build/check all targets
    --lib, --bins, --examples
    --locked, --frozen, --offline
    --jobs, -j <N>         Number of parallel jobs
    -v, --verbose / -q, --quiet
    --platform <PLAT>      dos (default), bios-loader, bios-kernel, win16, or none
    --runtime <OBJ>        Override RT.OBJ path (default: dist/RT.OBJ)
    --object <OBJ>         Link an additional OMF object (repeatable)
    --gc                   Enable linker reachable-object GC (auto-enabled on --release/--com)
    --no-gc                Disable automatic --gc on --release/--com builds
    --icf <MODE>           Identical code/RODATA folding: safe (default on --release/--com), all, none
    --no-icf               Alias for --icf=none
    --stats                Print linker CODE/DGROUP size breakdown (--stats)
    --stats-top            Print top CODE/RODATA contributors in linker stats
    --min-stack <BYTES>    Minimum DGROUP stack reservation passed to link16
    --stack-top <OFFSET>   Initial DGROUP SP offset passed to link16
    --link-arg <ARG>       Forward an arbitrary flag to link16 (repeatable)
    -- <ARGS...>           Extra arguments forwarded to `cargo`

RUSTC OPTIONS:
    <INPUT.RS>             Rust source file
    -o <OUTPUT>            Output path (.exe, .com, or .obj)
    --emit-obj             Emit an OMF .OBJ instead of linking
    --edition <ED>         Rust edition (default: 2024)
    --gc, --no-gc, --stats, --stats-top, --min-stack, --stack-top, --link-arg
    -- <ARGS...>           Extra arguments forwarded to `rustc`

RUN OPTIONS:
    --binary <FILE>        Run an existing .EXE/.COM without invoking Cargo
    --cwd <DIR>            Host directory mounted as C: during execution
    --fpu <on|off>         Enable or disable DOSBox-X x87 FPU emulation (default: on)
    --memsize <MB>         DOSBox-X memory size in MB (default: 1 on 8086/286, 4 on 386/EMS, 16 with XMS)
    --xms <on|off>         Enable or disable DOSBox-X XMS extended memory (default: off; on for --hybrid --cpu 386)
    --ems <on|off>         Enable or disable DOSBox-X LIM EMS expanded memory (default: off)
    --timeout <SECS>       Hard timeout in seconds (default: 30)
    --dosbox <PATH>        Explicit path to dosbox-x executable
    [all build options]    Used when --binary is not given
    -- <GUEST ARGS...>     Command-line arguments passed to the DOS program"
    );
}

fn next_val(args: &[String], i: &mut usize, flag: &str) -> Result<String, String> {
    *i += 1;
    args.get(*i)
        .cloned()
        .ok_or_else(|| format!("missing value for {flag}"))
}

/// Consume only optimization flags. Unrelated -C switches still go to
/// rustc (or Cargo), and `--` is handled by the individual commands.
fn parse_opt_level(args: &[String], i: &mut usize) -> Result<Option<OptLevel>, String> {
    let arg = args[*i].as_str();
    if arg == "--opt-level" {
        return OptLevel::parse(&next_val(args, i, arg)?).map(Some);
    }
    if arg == "-O" {
        return Ok(Some(OptLevel::Three));
    }
    if let Some(s) = arg
        .strip_prefix("--opt-level=")
        .or_else(|| arg.strip_prefix("-O"))
    {
        return OptLevel::parse(s).map(Some);
    }
    let pair = matches!(arg, "-C" | "--codegen");
    let codegen = if pair {
        args.get(*i + 1).map(String::as_str)
    } else {
        arg.strip_prefix("-C")
            .or_else(|| arg.strip_prefix("--codegen="))
    };
    match codegen {
        Some("opt-level") => Err("missing value for -C opt-level=<LEVEL>".into()),
        Some(s) if s.starts_with("opt-level=") => {
            let level = OptLevel::parse(&s["opt-level=".len()..])?;
            *i += usize::from(pair);
            Ok(Some(level))
        }
        _ => Ok(None),
    }
}

fn invoked_as_rustc(argv0: Option<&str>) -> bool {
    argv0
        .and_then(|s| Path::new(s).file_stem())
        .and_then(|s| s.to_str())
        .is_some_and(|stem| stem.eq_ignore_ascii_case("rust16-rustc"))
}

pub fn run_rustc_entrypoint(raw_args: &[String]) -> i32 {
    if raw_args.is_empty() || matches!(raw_args[0].as_str(), "-h" | "--help" | "help") {
        print_help();
        return 0;
    }
    if matches!(raw_args[0].as_str(), "-V" | "--version") {
        println!("rust16-rustc {}", env!("CARGO_PKG_VERSION"));
        return 0;
    }
    let root = match find_repo_root() {
        Ok(r) => r,
        Err(e) => {
            eprintln!("error: {e}");
            return 2;
        }
    };
    cmd_rustc(&root, raw_args)
}

fn main() {
    let mut all_args = env::args();
    let argv0 = all_args.next();
    let raw_args: Vec<String> = all_args.collect();

    if invoked_as_rustc(argv0.as_deref()) {
        process::exit(run_rustc_entrypoint(&raw_args));
    }

    // Support Cargo subcommand invocation (`cargo rust16 <cmd> ...`).
    let args: &[String] = if raw_args.first().map(String::as_str) == Some("rust16") {
        &raw_args[1..]
    } else {
        &raw_args
    };

    if args.is_empty() || matches!(args[0].as_str(), "help" | "-h" | "--help") {
        print_help();
        return;
    }
    if matches!(args[0].as_str(), "-V" | "--version") {
        println!("cargo-rust16 {}", env!("CARGO_PKG_VERSION"));
        return;
    }

    let root = match find_repo_root() {
        Ok(r) => r,
        Err(e) => {
            eprintln!("error: {e}");
            process::exit(2);
        }
    };

    let code = match args[0].as_str() {
        "check-env" => cmd_check_env(&root, &args[1..]),
        "setup" | "build-toolchain" => cmd_setup(&root, &args[1..]),
        "seed" => cmd_seed(&root, &args[1..]),
        "check" => cmd_check(&root, &args[1..]),
        "build" => cmd_build(&root, &args[1..]),
        "rustc" => cmd_rustc(&root, &args[1..]),
        "run" => cmd_run(&root, &args[1..]),
        other => {
            eprintln!("error: unknown command `{other}` (run `cargo-rust16 help`)");
            2
        }
    };
    process::exit(code);
}

fn cmd_check_env(root: &Path, args: &[String]) -> i32 {
    let mut tc = None;
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--toolchain" => match next_val(args, &mut i, "--toolchain") {
                Ok(v) => tc = Some(v),
                Err(e) => {
                    eprintln!("error: {e}");
                    return 2;
                }
            },
            arg if arg.starts_with("--toolchain=") => {
                tc = Some(arg["--toolchain=".len()..].to_string());
            }
            "-h" | "--help" => {
                print_help();
                return 0;
            }
            other => {
                eprintln!("error: unexpected argument `{other}` for `check-env`");
                return 2;
            }
        }
        i += 1;
    }
    toolchain::check_env(root, tc.as_deref())
}

fn cmd_setup(root: &Path, args: &[String]) -> i32 {
    let mut tc = None;
    let mut force = false;
    let mut seed = false;
    let mut sysroot_only = false;
    let mut keep_paths = paths::env_keep_paths();
    let mut i = 0;
    while i < args.len() {
        match args[i].as_str() {
            "--toolchain" => match next_val(args, &mut i, "--toolchain") {
                Ok(v) => tc = Some(v),
                Err(e) => {
                    eprintln!("error: {e}");
                    return 2;
                }
            },
            arg if arg.starts_with("--toolchain=") => {
                tc = Some(arg["--toolchain=".len()..].to_string());
            }
            "--force" => force = true,
            "--seed" => seed = true,
            "--sysroot-only" => sysroot_only = true,
            "--keep-paths" => keep_paths = true,
            "-h" | "--help" => {
                print_help();
                return 0;
            }
            other => {
                eprintln!("error: unexpected argument `{other}` for `setup`");
                return 2;
            }
        }
        i += 1;
    }
    match toolchain::setup(root, tc.as_deref(), force, seed, sysroot_only, keep_paths) {
        Ok(()) => 0,
        Err(e) => {
            eprintln!("error: {e}");
            1
        }
    }
}

fn cmd_seed(root: &Path, args: &[String]) -> i32 {
    if args.iter().any(|a| a == "-h" || a == "--help") {
        print_help();
        return 0;
    }
    if !args.is_empty() {
        eprintln!("error: unexpected argument `{}` for `seed`", args[0]);
        return 2;
    }
    match toolchain::build_seed(root) {
        Ok(()) => 0,
        Err(e) => {
            eprintln!("error: {e}");
            1
        }
    }
}

fn parse_build_flag(
    opts: &mut BuildOptions,
    args: &[String],
    i: &mut usize,
) -> Result<bool, String> {
    if let Some(level) = parse_opt_level(args, i)? {
        opts.opt_level = Some(level);
        return Ok(true);
    }
    let arg = args[*i].as_str();
    match arg {
        "--toolchain" => opts.toolchain = Some(next_val(args, i, "--toolchain")?),
        "--manifest-path" => {
            opts.manifest_path = Some(PathBuf::from(next_val(args, i, "--manifest-path")?))
        }
        "--target-dir" => opts.target_dir = Some(PathBuf::from(next_val(args, i, "--target-dir")?)),
        "--release" => opts.release = true,
        "--profile" => opts.profile = Some(next_val(args, i, "--profile")?),
        "--cpu" => {
            opts.cpu = next_val(args, i, "--cpu")?;
            opts.cpu_explicit = true;
        }
        "--com" => opts.com = true,
        "--hybrid" => opts.hybrid = true,
        "--ne" => opts.ne = true,
        "--le" => opts.le = true,
        "--def" => opts.def = Some(PathBuf::from(next_val(args, i, "--def")?)),
        "--res" => opts.res = Some(PathBuf::from(next_val(args, i, "--res")?)),
        "--ld" => opts.ld = Some(PathBuf::from(next_val(args, i, "--ld")?)),
        "-o" | "--out" => opts.output = Some(PathBuf::from(next_val(args, i, arg)?)),
        "--no-x87" => opts.no_x87 = true,
        "--strict-83" => opts.strict_83 = true,
        "--keep-paths" => opts.keep_paths = true,
        "--xms-reserve-kb" => {
            let v = next_val(args, i, "--xms-reserve-kb")?;
            opts.xms_reserve_kb = Some(v.parse::<u32>().map_err(|_| {
                format!("invalid --xms-reserve-kb `{v}` (expected non-negative integer KB)")
            })?);
        }
        "--platform" => opts.platform = next_val(args, i, "--platform")?,
        "--runtime" => opts.runtime = Some(PathBuf::from(next_val(args, i, "--runtime")?)),
        "--object" => opts
            .objects
            .push(PathBuf::from(next_val(args, i, "--object")?)),
        "--bin" => opts.bin = Some(next_val(args, i, "--bin")?),
        "--example" => opts.example = Some(next_val(args, i, "--example")?),
        "--package" | "-p" => opts.package = Some(next_val(args, i, arg)?),
        "--features" | "-F" => opts.features.push(next_val(args, i, arg)?),
        "--no-default-features" => opts.no_default_features = true,
        "--all-features" => opts.all_features = true,
        "--workspace" => opts.workspace = true,
        "--all-targets" => opts.all_targets = true,
        "--lib" => opts.lib = true,
        "--bins" => opts.bins = true,
        "--examples" => opts.examples = true,
        "--locked" => opts.locked = true,
        "--frozen" => opts.frozen = true,
        "--offline" => opts.offline = true,
        "--jobs" | "-j" => opts.jobs = Some(next_val(args, i, arg)?),
        "-v" | "--verbose" => opts.verbose = opts.verbose.saturating_add(1),
        "-vv" => opts.verbose = opts.verbose.saturating_add(2),
        "-q" | "--quiet" => opts.quiet = true,
        "--gc" => {
            opts.no_gc = false;
            opts.link_args.push("--gc".to_string());
        }
        "--no-gc" => opts.no_gc = true,
        "--icf" => {
            let v = next_val(args, i, "--icf")?;
            builder::validate_icf(&v)?;
            opts.icf = Some(v);
        }
        "--no-icf" => opts.icf = Some("none".to_string()),
        "--stats" => opts.link_args.push("--stats".to_string()),
        "--stats-top" => opts.link_args.push("--stats-top".to_string()),
        "--min-stack" => {
            let v = next_val(args, i, "--min-stack")?;
            opts.link_args.push("--min-stack".to_string());
            opts.link_args.push(v);
        }
        "--stack-top" => {
            let v = next_val(args, i, "--stack-top")?;
            opts.link_args.push("--stack-top".to_string());
            opts.link_args.push(v);
        }
        "--link-arg" => opts.link_args.push(next_val(args, i, "--link-arg")?),
        "--auto-setup" => opts.auto_setup = true,
        _ if arg.starts_with("--manifest-path=") => {
            opts.manifest_path = Some(PathBuf::from(&arg["--manifest-path=".len()..]));
        }
        _ if arg.starts_with("--target-dir=") => {
            opts.target_dir = Some(PathBuf::from(&arg["--target-dir=".len()..]));
        }
        _ if arg.starts_with("--profile=") => {
            opts.profile = Some(arg["--profile=".len()..].to_string());
        }
        _ if arg.starts_with("--cpu=") => {
            opts.cpu = arg["--cpu=".len()..].to_string();
            opts.cpu_explicit = true;
        }
        _ if arg.starts_with("--def=") => {
            opts.def = Some(PathBuf::from(&arg["--def=".len()..]));
        }
        _ if arg.starts_with("--res=") => {
            opts.res = Some(PathBuf::from(&arg["--res=".len()..]));
        }
        _ if arg.starts_with("--ld=") => {
            opts.ld = Some(PathBuf::from(&arg["--ld=".len()..]));
        }
        _ if arg.starts_with("--out=") => {
            opts.output = Some(PathBuf::from(&arg["--out=".len()..]));
        }
        _ if arg.starts_with("--toolchain=") => {
            opts.toolchain = Some(arg["--toolchain=".len()..].to_string());
        }
        _ if arg.starts_with("--bin=") => {
            opts.bin = Some(arg["--bin=".len()..].to_string());
        }
        _ if arg.starts_with("--example=") => {
            opts.example = Some(arg["--example=".len()..].to_string());
        }
        _ if arg.starts_with("--package=") => {
            opts.package = Some(arg["--package=".len()..].to_string());
        }
        _ if arg.starts_with("--features=") => {
            opts.features.push(arg["--features=".len()..].to_string());
        }
        _ if arg.starts_with("--jobs=") => {
            opts.jobs = Some(arg["--jobs=".len()..].to_string());
        }
        _ if arg.starts_with("--platform=") => {
            opts.platform = arg["--platform=".len()..].to_string();
        }
        _ if arg.starts_with("--runtime=") => {
            opts.runtime = Some(PathBuf::from(&arg["--runtime=".len()..]));
        }
        _ if arg.starts_with("--min-stack=") => {
            opts.link_args.push("--min-stack".to_string());
            opts.link_args.push(arg["--min-stack=".len()..].to_string());
        }
        _ if arg.starts_with("--stack-top=") => {
            opts.link_args.push("--stack-top".to_string());
            opts.link_args.push(arg["--stack-top=".len()..].to_string());
        }
        _ if arg.starts_with("--link-arg=") => {
            opts.link_args.push(arg["--link-arg=".len()..].to_string());
        }
        _ if arg.starts_with("--icf=") => {
            let v = arg["--icf=".len()..].to_string();
            builder::validate_icf(&v)?;
            opts.icf = Some(v);
        }
        _ if arg.starts_with("--xms-reserve-kb=") => {
            let v = &arg["--xms-reserve-kb=".len()..];
            opts.xms_reserve_kb = Some(v.parse::<u32>().map_err(|_| {
                format!("invalid --xms-reserve-kb `{v}` (expected non-negative integer KB)")
            })?);
        }
        _ => return Ok(false),
    }
    Ok(true)
}

fn cmd_check(root: &Path, args: &[String]) -> i32 {
    let mut opts = BuildOptions::default();
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "-h" || arg == "--help" {
            print_help();
            return 0;
        }
        if arg == "--" {
            opts.extra_cargo_args.extend(args[i + 1..].iter().cloned());
            break;
        }
        match parse_build_flag(&mut opts, args, &mut i) {
            Ok(true) => {}
            Ok(false) => opts.extra_cargo_args.push(args[i].clone()),
            Err(e) => {
                eprintln!("error: {e}");
                return 2;
            }
        }
        i += 1;
    }

    match cargo_check(root, &opts) {
        Ok(()) => 0,
        Err(e) => {
            eprintln!("error: {e}");
            1
        }
    }
}

fn cmd_build(root: &Path, args: &[String]) -> i32 {
    let mut opts = BuildOptions::default();
    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "-h" || arg == "--help" {
            print_help();
            return 0;
        }
        if arg == "--" {
            opts.extra_cargo_args.extend(args[i + 1..].iter().cloned());
            break;
        }
        match parse_build_flag(&mut opts, args, &mut i) {
            Ok(true) => {}
            Ok(false) => opts.extra_cargo_args.push(args[i].clone()),
            Err(e) => {
                eprintln!("error: {e}");
                return 2;
            }
        }
        i += 1;
    }

    match cargo_build(root, &opts, false) {
        Ok(_) => 0,
        Err(e) => {
            eprintln!("error: {e}");
            1
        }
    }
}

fn cmd_rustc(root: &Path, args: &[String]) -> i32 {
    let mut input: Option<PathBuf> = None;
    let mut output: Option<PathBuf> = None;
    let mut emit_obj = false;
    let mut release = false;
    let mut opt_level = None;
    let mut cpu = env::var("RUST16_CPU").unwrap_or_else(|_| "8086".into());
    let mut cpu_explicit = env::var("RUST16_CPU").is_ok_and(|v| !v.trim().is_empty());
    let mut com = false;
    let mut ne = false;
    let mut le = false;
    let mut def: Option<PathBuf> = None;
    let mut res_manifest: Option<PathBuf> = None;
    let mut ld: Option<PathBuf> = None;
    let mut no_x87 = env::var("RUST16_X87").ok().as_deref() == Some("0");
    let mut strict_83 = false;
    let mut keep_paths = paths::env_keep_paths();
    let mut edition = "2024".to_string();
    let mut platform = env::var("RUST16_PLATFORM").unwrap_or_else(|_| "dos".into());
    let mut runtime = env::var_os("RUST16_RUNTIME").map(PathBuf::from);
    let mut objects: Vec<PathBuf> = env::var_os("RUST16_OBJECTS")
        .map(|v| {
            env::split_paths(&v)
                .filter(|p| !p.as_os_str().is_empty())
                .collect()
        })
        .unwrap_or_default();
    let mut link_args = Vec::new();
    let mut no_gc = false;
    let mut icf: Option<String> = None;
    let mut toolchain = None;
    let mut auto_setup = false;
    let mut extra = Vec::new();

    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "-h" || arg == "--help" {
            print_help();
            return 0;
        }
        if arg == "--" {
            extra.extend(args[i + 1..].iter().cloned());
            break;
        }
        let res: Result<(), String> = (|| {
            if let Some(level) = parse_opt_level(args, &mut i)? {
                opt_level = Some(level);
                return Ok(());
            }
            match arg {
                "-o" | "--out" => output = Some(PathBuf::from(next_val(args, &mut i, arg)?)),
                "--emit-obj" => emit_obj = true,
                "--release" => release = true,
                "--cpu" => {
                    cpu = next_val(args, &mut i, "--cpu")?;
                    cpu_explicit = true;
                }
                "--com" => com = true,
                "--ne" => ne = true,
                "--le" => le = true,
                "--def" => def = Some(PathBuf::from(next_val(args, &mut i, "--def")?)),
                "--res" => res_manifest = Some(PathBuf::from(next_val(args, &mut i, "--res")?)),
                "--ld" => ld = Some(PathBuf::from(next_val(args, &mut i, "--ld")?)),
                "--no-x87" => no_x87 = true,
                "--strict-83" => strict_83 = true,
                "--keep-paths" => keep_paths = true,
                "--edition" => edition = next_val(args, &mut i, "--edition")?,
                "--platform" => platform = next_val(args, &mut i, "--platform")?,
                "--runtime" => runtime = Some(PathBuf::from(next_val(args, &mut i, "--runtime")?)),
                "--object" => objects.push(PathBuf::from(next_val(args, &mut i, "--object")?)),
                "--gc" => {
                    no_gc = false;
                    link_args.push("--gc".to_string());
                }
                "--no-gc" => no_gc = true,
                "--icf" => {
                    let v = next_val(args, &mut i, "--icf")?;
                    builder::validate_icf(&v)?;
                    icf = Some(v);
                }
                "--no-icf" => icf = Some("none".to_string()),
                "--stats" => link_args.push("--stats".to_string()),
                "--stats-top" => link_args.push("--stats-top".to_string()),
                "--min-stack" => {
                    let v = next_val(args, &mut i, "--min-stack")?;
                    link_args.push("--min-stack".to_string());
                    link_args.push(v);
                }
                "--stack-top" => {
                    let v = next_val(args, &mut i, "--stack-top")?;
                    link_args.push("--stack-top".to_string());
                    link_args.push(v);
                }
                "--link-arg" => link_args.push(next_val(args, &mut i, "--link-arg")?),
                "--toolchain" => toolchain = Some(next_val(args, &mut i, "--toolchain")?),
                "--auto-setup" => auto_setup = true,
                _ if arg.starts_with("--cpu=") => {
                    cpu = arg["--cpu=".len()..].to_string();
                    cpu_explicit = true;
                }
                _ if arg.starts_with("--def=") => {
                    def = Some(PathBuf::from(&arg["--def=".len()..]));
                }
                _ if arg.starts_with("--res=") => {
                    res_manifest = Some(PathBuf::from(&arg["--res=".len()..]));
                }
                _ if arg.starts_with("--ld=") => {
                    ld = Some(PathBuf::from(&arg["--ld=".len()..]));
                }
                _ if arg.starts_with("--out=") => {
                    output = Some(PathBuf::from(&arg["--out=".len()..]));
                }
                _ if arg.starts_with("--edition=") => {
                    edition = arg["--edition=".len()..].to_string()
                }
                _ if arg.starts_with("--platform=") => {
                    platform = arg["--platform=".len()..].to_string()
                }
                _ if arg.starts_with("--runtime=") => {
                    runtime = Some(PathBuf::from(&arg["--runtime=".len()..]))
                }
                _ if arg.starts_with("--object=") => {
                    objects.push(PathBuf::from(&arg["--object=".len()..]))
                }
                _ if arg.starts_with("--min-stack=") => {
                    link_args.push("--min-stack".to_string());
                    link_args.push(arg["--min-stack=".len()..].to_string());
                }
                _ if arg.starts_with("--stack-top=") => {
                    link_args.push("--stack-top".to_string());
                    link_args.push(arg["--stack-top=".len()..].to_string());
                }
                _ if arg.starts_with("--link-arg=") => {
                    link_args.push(arg["--link-arg=".len()..].to_string())
                }
                _ if arg.starts_with("--icf=") => {
                    let v = arg["--icf=".len()..].to_string();
                    builder::validate_icf(&v)?;
                    icf = Some(v);
                }
                _ if arg.starts_with("--toolchain=") => {
                    toolchain = Some(arg["--toolchain=".len()..].to_string())
                }
                _ if arg.starts_with('-') => {
                    extra.push(arg.to_string());
                    // Forward value for common two-token rustc flags like `--extern`, `-L`, `-C`, `--cfg`
                    if matches!(
                        arg,
                        "--extern" | "-L" | "-C" | "--codegen" | "--cfg" | "--crate-name"
                    ) {
                        extra.push(next_val(args, &mut i, arg)?);
                    }
                }
                _ => {
                    if input.is_none() {
                        input = Some(PathBuf::from(arg));
                    } else {
                        return Err(format!("unexpected positional argument `{arg}`"));
                    }
                }
            }
            Ok(())
        })();
        if let Err(e) = res {
            eprintln!("error: {e}");
            return 2;
        }
        i += 1;
    }

    let Some(input) = input else {
        eprintln!("error: `rustc` requires an input `.rs` file");
        return 2;
    };
    if ne {
        if def.is_none() {
            def = env::var_os("RUST16_NE_DEF")
                .filter(|v| !v.is_empty())
                .map(PathBuf::from);
        }
        if res_manifest.is_none() {
            res_manifest = env::var_os("RUST16_NE_RES")
                .filter(|v| !v.is_empty())
                .map(PathBuf::from);
        }
    }
    let output = output.unwrap_or_else(|| {
        let ext = if emit_obj {
            "obj"
        } else if ne {
            "dll"
        } else if le {
            "386"
        } else if com {
            "com"
        } else {
            "exe"
        };
        input.with_extension(ext)
    });

    let opts = RustcOptions {
        toolchain,
        input,
        output,
        emit_obj,
        release,
        opt_level,
        cpu,
        cpu_explicit,
        com,
        ne,
        le,
        def,
        res: res_manifest,
        ld,
        no_x87,
        strict_83,
        keep_paths,
        edition,
        platform,
        runtime,
        objects,
        link_args,
        no_gc,
        icf,
        auto_setup,
        extra_rustc_args: extra,
    };

    match rustc_single(root, &opts) {
        Ok(out) => {
            eprintln!(
                "[rust16] Built {}",
                paths::display_path(&out, Some(root), opts.keep_paths)
            );
            0
        }
        Err(e) => {
            eprintln!("error: {e}");
            1
        }
    }
}

fn parse_on_off(flag: &str, v: &str) -> Result<bool, String> {
    match v.to_ascii_lowercase().as_str() {
        "on" | "true" | "1" | "yes" => Ok(true),
        "off" | "false" | "0" | "no" => Ok(false),
        _ => Err(format!("invalid {flag} `{v}` (expected `on` or `off`)")),
    }
}

fn cmd_run(root: &Path, args: &[String]) -> i32 {
    let mut build_opts = BuildOptions::default();
    let mut binary: Option<PathBuf> = None;
    let mut cwd: Option<PathBuf> = None;
    let mut fpu: bool = true;
    let mut memsize_mb: Option<u32> = None;
    let mut xms: Option<bool> = None;
    let mut ems: bool = false;
    let mut timeout_secs: u64 = 30;
    let mut dosbox_override: Option<PathBuf> = None;
    let mut guest_args: Vec<String> = Vec::new();

    let mut i = 0;
    while i < args.len() {
        let arg = args[i].as_str();
        if arg == "-h" || arg == "--help" {
            print_help();
            return 0;
        }
        if arg == "--" {
            guest_args.extend(args[i + 1..].iter().cloned());
            break;
        }
        let parsed =
            match arg {
                "--binary" => match next_val(args, &mut i, "--binary") {
                    Ok(v) => {
                        binary = Some(PathBuf::from(v));
                        Ok(true)
                    }
                    Err(e) => Err(e),
                },
                "--cwd" => match next_val(args, &mut i, "--cwd") {
                    Ok(v) => {
                        cwd = Some(PathBuf::from(v));
                        Ok(true)
                    }
                    Err(e) => Err(e),
                },
                "--fpu" => match next_val(args, &mut i, "--fpu") {
                    Ok(v) => parse_on_off("--fpu", &v).map(|b| {
                        fpu = b;
                        true
                    }),
                    Err(e) => Err(e),
                },
                "--memsize" => match next_val(args, &mut i, "--memsize") {
                    Ok(v) => match v.parse::<u32>() {
                        Ok(mb) if mb >= 1 => {
                            memsize_mb = Some(mb);
                            Ok(true)
                        }
                        _ => Err(format!(
                            "invalid --memsize `{v}` (expected positive integer MB)"
                        )),
                    },
                    Err(e) => Err(e),
                },
                "--xms" => match next_val(args, &mut i, "--xms") {
                    Ok(v) => parse_on_off("--xms", &v).map(|b| {
                        xms = Some(b);
                        true
                    }),
                    Err(e) => Err(e),
                },
                "--ems" => match next_val(args, &mut i, "--ems") {
                    Ok(v) => parse_on_off("--ems", &v).map(|b| {
                        ems = b;
                        true
                    }),
                    Err(e) => Err(e),
                },
                "--timeout" => match next_val(args, &mut i, "--timeout") {
                    Ok(v) => match v.parse::<u64>() {
                        Ok(secs) => {
                            timeout_secs = secs;
                            Ok(true)
                        }
                        Err(_) => Err(format!(
                            "invalid --timeout `{v}` (expected integer seconds)"
                        )),
                    },
                    Err(e) => Err(e),
                },
                "--dosbox" => match next_val(args, &mut i, "--dosbox") {
                    Ok(v) => {
                        dosbox_override = Some(PathBuf::from(v));
                        Ok(true)
                    }
                    Err(e) => Err(e),
                },
                _ if arg.starts_with("--binary=") => {
                    binary = Some(PathBuf::from(&arg["--binary=".len()..]));
                    Ok(true)
                }
                _ if arg.starts_with("--cwd=") => {
                    cwd = Some(PathBuf::from(&arg["--cwd=".len()..]));
                    Ok(true)
                }
                _ if arg.starts_with("--fpu=") => parse_on_off("--fpu", &arg["--fpu=".len()..])
                    .map(|b| {
                        fpu = b;
                        true
                    }),
                _ if arg.starts_with("--memsize=") => {
                    let v = &arg["--memsize=".len()..];
                    match v.parse::<u32>() {
                        Ok(mb) if mb >= 1 => {
                            memsize_mb = Some(mb);
                            Ok(true)
                        }
                        _ => Err(format!(
                            "invalid --memsize `{v}` (expected positive integer MB)"
                        )),
                    }
                }
                _ if arg.starts_with("--xms=") => parse_on_off("--xms", &arg["--xms=".len()..])
                    .map(|b| {
                        xms = Some(b);
                        true
                    }),
                _ if arg.starts_with("--ems=") => parse_on_off("--ems", &arg["--ems=".len()..])
                    .map(|b| {
                        ems = b;
                        true
                    }),
                _ if arg.starts_with("--timeout=") => {
                    let v = &arg["--timeout=".len()..];
                    match v.parse::<u64>() {
                        Ok(secs) => {
                            timeout_secs = secs;
                            Ok(true)
                        }
                        Err(_) => Err(format!(
                            "invalid --timeout `{v}` (expected integer seconds)"
                        )),
                    }
                }
                _ if arg.starts_with("--dosbox=") => {
                    dosbox_override = Some(PathBuf::from(&arg["--dosbox=".len()..]));
                    Ok(true)
                }
                _ => parse_build_flag(&mut build_opts, args, &mut i),
            };

        match parsed {
            Ok(true) => {}
            Ok(false) => {
                // Allow a direct binary path as positional argument if it ends in .exe/.com
                if binary.is_none()
                    && !arg.starts_with('-')
                    && (arg.ends_with(".exe")
                        || arg.ends_with(".EXE")
                        || arg.ends_with(".com")
                        || arg.ends_with(".COM"))
                {
                    binary = Some(PathBuf::from(arg));
                } else {
                    eprintln!(
                        "error: unexpected argument `{arg}` for `run` (pass guest args after `--`)"
                    );
                    return 2;
                }
            }
            Err(e) => {
                eprintln!("error: {e}");
                return 2;
            }
        }
        i += 1;
    }

    if let Err(e) = builder::validate_cpu(&build_opts.cpu) {
        eprintln!("error: {e}");
        return 2;
    }

    let bin_to_run = match binary {
        Some(p) => p,
        None => match cargo_build(root, &build_opts, true) {
            Ok(mut exes) => match exes.len() {
                0 => {
                    eprintln!(
                        "error: Cargo build produced no executable binary (try --bin <name>)"
                    );
                    return 1;
                }
                1 => exes.pop().unwrap(),
                _ => {
                    eprintln!(
                        "error: Cargo build produced multiple executables ({}); specify --bin <name>",
                        exes.iter()
                            .map(|p| p.display().to_string())
                            .collect::<Vec<_>>()
                            .join(", ")
                    );
                    return 1;
                }
            },
            Err(e) => {
                eprintln!("error: {e}");
                return 1;
            }
        },
    };

    let default_xms = build_opts.hybrid && build_opts.cpu == "386";
    let run_opts = RunOptions {
        binary: bin_to_run,
        guest_args,
        cwd,
        cpu: build_opts.cpu,
        fpu,
        memsize_mb,
        xms: xms.unwrap_or(default_xms),
        ems,
        timeout_secs,
        dosbox_override,
    };

    match run_in_dosbox(&run_opts) {
        Ok(res) => {
            let _ = std::io::stdout().write_all(&res.stdout);
            let _ = std::io::stdout().flush();
            if !res.stderr.is_empty() {
                let _ = std::io::stderr().write_all(&res.stderr);
                let _ = std::io::stderr().flush();
            }
            res.exit_code as i32
        }
        Err(e) => {
            eprintln!("error: {e}");
            1
        }
    }
}

#[cfg(test)]
mod level_tests {
    use super::*;

    #[test]
    fn level_aliases_and_last_flag_precedence() {
        for name in ["0", "1", "2", "3", "s", "z"] {
            let expected = Some(OptLevel::parse(name).unwrap());
            for spelling in [
                format!("-O{name}"),
                format!("--opt-level {name}"),
                format!("--opt-level={name}"),
                format!("-Copt-level={name}"),
                format!("-C opt-level={name}"),
                format!("--codegen opt-level={name}"),
                format!("--codegen=opt-level={name}"),
            ] {
                let args: Vec<_> = spelling.split_whitespace().map(String::from).collect();
                let mut i = 0;
                assert_eq!(parse_opt_level(&args, &mut i).unwrap(), expected);
                assert_eq!(i + 1, args.len(), "{spelling}");
            }
        }
        let args = ["-O".into(), "--opt-level".into(), "0".into()];
        let mut opts = BuildOptions::default();
        let mut i = 0;
        assert!(parse_build_flag(&mut opts, &args, &mut i).unwrap());
        assert_eq!(opts.opt_level, Some(OptLevel::Three));
        i += 1;
        assert!(parse_build_flag(&mut opts, &args, &mut i).unwrap());
        assert_eq!(opts.opt_level, Some(OptLevel::Off));
    }

    #[test]
    fn malformed_levels_fail_without_swallowing_other_flags() {
        for arg in [
            "--opt-level",
            "-O4",
            "-OZ",
            "--opt-level=",
            "-Copt-level",
            "-Copt-level=fast",
        ] {
            assert!(parse_opt_level(&[arg.into()], &mut 0).is_err(), "{arg}");
        }
        let mut i = 0;
        let other = ["-C".into(), "overflow-checks=on".into()];
        assert_eq!(parse_opt_level(&other, &mut i).unwrap(), None);
        assert_eq!(i, 0);
    }
}
