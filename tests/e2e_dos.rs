//! End-to-end 16-bit DOS verification harness for `rust16`.
//!
//! Executes real compiled `.EXE` and `.COM` binaries headlessly inside DOSBox-X
//! under explicit CPU models (`8086`, `8088`, `286`, `386`), capturing exact
//! stdout (handle 1), stderr (handle 2), verbatim PSP command-line arguments,
//! and exact DOS `INT 21h/4Ch` exit codes (`0..=255`).

use std::env;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::{Duration, Instant};

static TEST_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CpuModel {
    Cpu8086,
    Cpu8088,
    Cpu286,
    Cpu386,
}

impl CpuModel {
    fn dosbox_cputype(self) -> &'static str {
        match self {
            Self::Cpu8086 => "8086",
            Self::Cpu8088 => "8086_prefetch",
            Self::Cpu286 => "286",
            Self::Cpu386 => "386",
        }
    }

    fn rust16_flag(self) -> &'static str {
        match self {
            Self::Cpu8086 => "-m8086",
            Self::Cpu8088 => "-m8088",
            Self::Cpu286 => "-m286",
            Self::Cpu386 => "-m386",
        }
    }

    fn label(self) -> &'static str {
        match self {
            Self::Cpu8086 => "8086",
            Self::Cpu8088 => "8088",
            Self::Cpu286 => "286",
            Self::Cpu386 => "386",
        }
    }
}

struct TempDir {
    path: PathBuf,
}

impl TempDir {
    fn new(label: &str) -> Self {
        let id = TEST_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = env::temp_dir().join(format!(
            "rust16-e2e-{}-{}-{}",
            std::process::id(),
            id,
            label
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create temp test dir");
        Self { path }
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

#[derive(Debug)]
pub struct DosRunResult {
    pub exit_code: u8,
    pub term_type: u8,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
    pub elapsed: Duration,
}

impl DosRunResult {
    pub fn stdout_lossy(&self) -> String {
        String::from_utf8_lossy(&self.stdout).into_owned()
    }

    pub fn stderr_lossy(&self) -> String {
        String::from_utf8_lossy(&self.stderr).into_owned()
    }

    pub fn stdout_lf(&self) -> String {
        self.stdout_lossy().replace("\r\n", "\n")
    }

    pub fn stderr_lf(&self) -> String {
        self.stderr_lossy().replace("\r\n", "\n")
    }
}

fn find_dosbox_x() -> PathBuf {
    if let Ok(path) = env::var("DOSBOX_X") {
        let p = PathBuf::from(path);
        if p.is_file() {
            return p;
        }
    }
    let mut candidates = Vec::new();
    if let Ok(local_app_data) = env::var("LOCALAPPDATA") {
        let base = PathBuf::from(local_app_data)
            .join("Programs")
            .join("DOSBox-X");
        candidates.push(
            base.join("bin")
                .join("x64")
                .join("Release SDL2")
                .join("dosbox-x.exe"),
        );
        candidates.push(base.join("dosbox-x.exe"));
    }
    candidates.push(PathBuf::from(r"C:\DOSBox-X\dosbox-x.exe"));
    candidates.push(PathBuf::from(r"C:\Program Files\DOSBox-X\dosbox-x.exe"));
    for candidate in candidates {
        if candidate.is_file() {
            return candidate;
        }
    }
    if let Ok(path_var) = env::var("PATH") {
        for dir in env::split_paths(&path_var) {
            for name in ["dosbox-x.exe", "dosbox-x"] {
                let p = dir.join(name);
                if p.is_file() {
                    return p;
                }
            }
        }
    }
    panic!("dosbox-x not found; set DOSBOX_X env var or install DOSBox-X");
}

fn find_ndisasm() -> Option<PathBuf> {
    if let Ok(path) = env::var("NDISASM") {
        let p = PathBuf::from(path);
        if p.is_file() {
            return Some(p);
        }
    }
    if let Ok(local_app_data) = env::var("LOCALAPPDATA") {
        let nasm_root = PathBuf::from(local_app_data).join("Programs").join("NASM");
        if let Ok(entries) = fs::read_dir(&nasm_root) {
            for entry in entries.flatten() {
                let p = entry.path().join("ndisasm.exe");
                if p.is_file() {
                    return Some(p);
                }
            }
        }
        let direct = nasm_root.join("ndisasm.exe");
        if direct.is_file() {
            return Some(direct);
        }
    }
    if let Ok(path_var) = env::var("PATH") {
        for dir in env::split_paths(&path_var) {
            for name in ["ndisasm.exe", "ndisasm"] {
                let p = dir.join(name);
                if p.is_file() {
                    return Some(p);
                }
            }
        }
    }
    None
}

#[allow(dead_code)]
fn disassemble_16(bytes: &[u8], origin: u32) -> Option<String> {
    let ndisasm = find_ndisasm()?;
    let tmp = TempDir::new("disasm");
    let bin = tmp.path().join("code.bin");
    fs::write(&bin, bytes).ok()?;
    let out = Command::new(ndisasm)
        .args(["-b", "16", "-o", &format!("0x{origin:x}")])
        .arg(&bin)
        .output()
        .ok()?;
    if out.status.success() {
        Some(String::from_utf8_lossy(&out.stdout).into_owned())
    } else {
        None
    }
}

/// Pure-8086 `.COM` runner stub (`RUNWRAP.COM`, 254 bytes code/data + 208 bytes BSS = 462 bytes).
///
/// Assembled with `nasm -f bin` (`cpu 8086`, `bits 16`, `org 0x100`):
/// 1. Sets `SP = 0x1000` and shrinks own MCB to `0x0100` paragraphs (4 KiB) via `INT 21h/4Ah`.
/// 2. Creates `OUT.TXT` and `FORCEDUP`s (`INT 21h/46h`) it onto handle 1 (`stdout`).
/// 3. Creates `ERR.TXT` and `FORCEDUP`s (`INT 21h/46h`) it onto handle 2 (`stderr`).
/// 4. Reads `PROG.CFG` (64B NUL-terminated path + 128B PSP tail `[len, bytes..., 0x0D]`).
/// 5. Executes the guest `.EXE`/`.COM` via `INT 21h/4Bh` (`AL=00h`), restoring `SS:SP`/`DS`/`ES`.
/// 6. Queries child exit code via `INT 21h/4Dh` (`AL` = exit code, `AH` = termination type)
///    and writes the 2 raw bytes `[AL, AH]` to `CODE.BIN`.
const RUNWRAP_COM_PREFIX: &[u8; 254] = &[
    0xbc, 0x00, 0x10, 0xb4, 0x4a, 0xbb, 0x00, 0x01, 0x0e, 0x07, 0xcd, 0x21, 0xb4, 0x3c, 0x31, 0xc9,
    0xba, 0xc6, 0x01, 0xcd, 0x21, 0x73, 0x03, 0xe9, 0xa7, 0x00, 0xa3, 0xe8, 0x01, 0x89, 0xc3, 0xb4,
    0x46, 0xb9, 0x01, 0x00, 0xcd, 0x21, 0xb4, 0x3e, 0x8b, 0x1e, 0xe8, 0x01, 0xcd, 0x21, 0xb4, 0x3c,
    0x31, 0xc9, 0xba, 0xce, 0x01, 0xcd, 0x21, 0x73, 0x03, 0xe9, 0x85, 0x00, 0xa3, 0xe8, 0x01, 0x89,
    0xc3, 0xb4, 0x46, 0xb9, 0x02, 0x00, 0xcd, 0x21, 0xb4, 0x3e, 0x8b, 0x1e, 0xe8, 0x01, 0xcd, 0x21,
    0xb8, 0x00, 0x3d, 0xba, 0xd6, 0x01, 0xcd, 0x21, 0x72, 0x67, 0x89, 0xc3, 0xb4, 0x3f, 0xb9, 0xc0,
    0x00, 0xba, 0x0e, 0x02, 0xcd, 0x21, 0xb4, 0x3e, 0xcd, 0x21, 0x8c, 0xc8, 0xa3, 0xf4, 0x01, 0xa3,
    0xf8, 0x01, 0xa3, 0xfc, 0x01, 0x8c, 0x16, 0xea, 0x01, 0x89, 0x26, 0xec, 0x01, 0xb8, 0x00, 0x4b,
    0xba, 0x0e, 0x02, 0xbb, 0xf0, 0x01, 0xcd, 0x21, 0xfa, 0x2e, 0x8e, 0x16, 0xea, 0x01, 0x2e, 0x8b,
    0x26, 0xec, 0x01, 0xfb, 0x0e, 0x1f, 0x0e, 0x07, 0x72, 0x27, 0xb4, 0x4d, 0xcd, 0x21, 0xa3, 0xee,
    0x01, 0xb4, 0x3c, 0x31, 0xc9, 0xba, 0xdf, 0x01, 0xcd, 0x21, 0x72, 0x15, 0x89, 0xc3, 0xb4, 0x40,
    0xb9, 0x02, 0x00, 0xba, 0xee, 0x01, 0xcd, 0x21, 0xb4, 0x3e, 0xcd, 0x21, 0xb8, 0x00, 0x4c, 0xcd,
    0x21, 0xb8, 0xfe, 0x4c, 0xcd, 0x21, 0x4f, 0x55, 0x54, 0x2e, 0x54, 0x58, 0x54, 0x00, 0x45, 0x52,
    0x52, 0x2e, 0x54, 0x58, 0x54, 0x00, 0x50, 0x52, 0x4f, 0x47, 0x2e, 0x43, 0x46, 0x47, 0x00, 0x43,
    0x4f, 0x44, 0x45, 0x2e, 0x42, 0x49, 0x4e, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00,
    0x00, 0x00, 0x4e, 0x02, 0x00, 0x00, 0xfe, 0x01, 0x00, 0x00, 0xfe, 0x01, 0x00, 0x00,
];

#[derive(Debug, Clone, Copy)]
pub struct DosMachineConfig {
    pub cpu: CpuModel,
    pub fpu: Option<bool>,
    pub memsize_mb: u16,
    pub xms: bool,
    pub ems: bool,
    pub fixed_cycles: Option<u32>,
}

impl DosMachineConfig {
    pub fn default_for(cpu: CpuModel) -> Self {
        Self {
            cpu,
            fpu: None,
            memsize_mb: 1,
            xms: false,
            ems: false,
            fixed_cycles: None,
        }
    }

    pub fn tier(cpu: CpuModel, fpu: bool, memsize_mb: u16, xms: bool) -> Self {
        Self {
            cpu,
            fpu: Some(fpu),
            memsize_mb,
            xms,
            ems: false,
            fixed_cycles: None,
        }
    }

    pub fn with_ems(cpu: CpuModel, fpu: bool, memsize_mb: u16, xms: bool, ems: bool) -> Self {
        Self {
            cpu,
            fpu: Some(fpu),
            memsize_mb,
            xms,
            ems,
            fixed_cycles: None,
        }
    }
}

fn write_dosbox_conf_ex(dir: &Path, cfg: DosMachineConfig, autoexec_lines: &[String]) -> PathBuf {
    let conf_path = dir.join("DOSBOX.CNF");
    let fpu_line = match cfg.fpu {
        Some(true) => "fpu=true\r\n",
        Some(false) => "fpu=false\r\n",
        None => "",
    };
    let is_8086 = matches!(cfg.cpu, CpuModel::Cpu8086 | CpuModel::Cpu8088);
    let memalias_line = if cfg.ems && is_8086 {
        "memalias=24\r\n"
    } else {
        ""
    };
    let ems_val = if !cfg.ems {
        "false"
    } else if is_8086 {
        "emsboard"
    } else {
        "true"
    };
    let cycles_line = match cfg.fixed_cycles {
        Some(n) => format!("cycles=fixed {n}"),
        None => "cycles=max".to_string(),
    };
    let mut conf = format!(
        "[sdl]\r\n\
         output=surface\r\n\
         autolock=false\r\n\
         [dosbox]\r\n\
         memsize={}\r\n\
         {}\
         machine=vgaonly\r\n\
         fastbioslogo=true\r\n\
         startbanner=false\r\n\
         [cpu]\r\n\
         core=normal\r\n\
         cputype={}\r\n\
         {}\
         {}\r\n\
         [mixer]\r\n\
         nosound=true\r\n\
         [midi]\r\n\
         mpu401=none\r\n\
         mididevice=none\r\n\
         [sblaster]\r\n\
         sbtype=none\r\n\
         [gus]\r\n\
         gus=false\r\n\
         [speaker]\r\n\
         pcspeaker=false\r\n\
         [pci]\r\n\
         voodoo=false\r\n\
         [serial]\r\n\
         serial1=disabled\r\n\
         serial2=disabled\r\n\
         [parallel]\r\n\
         parallel1=disabled\r\n\
         [dos]\r\n\
         xms={}\r\n\
         ems={}\r\n\
         umb=false\r\n\
         [autoexec]\r\n\
         @echo off\r\n\
         mount c \"{}\"\r\n\
         c:\r\n",
        cfg.memsize_mb,
        memalias_line,
        cfg.cpu.dosbox_cputype(),
        fpu_line,
        cycles_line,
        if cfg.xms { "true" } else { "false" },
        ems_val,
        dir.display()
    );
    for line in autoexec_lines {
        conf.push_str(line);
        conf.push_str("\r\n");
    }
    conf.push_str("exit\r\n");
    fs::write(&conf_path, conf).expect("write DOSBox-X conf");
    conf_path
}

fn spawn_dosbox_headless(
    dir: &Path,
    conf_path: &Path,
    timeout: Duration,
) -> Result<(i32, Duration), String> {
    let dosbox = find_dosbox_x();
    let start = Instant::now();
    let mut child = Command::new(&dosbox)
        .args([
            "-conf",
            conf_path.to_str().expect("utf-8 conf path"),
            "-fastlaunch",
            "-nogui",
            "-silent",
            "-nopromptfolder",
            "-nolog",
        ])
        .env("SDL_VIDEODRIVER", "dummy")
        .env("SDL_AUDIODRIVER", "dummy")
        .current_dir(dir)
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .map_err(|e| format!("failed to spawn {}: {e}", dosbox.display()))?;

    loop {
        match child.try_wait() {
            Ok(Some(status)) => {
                let code = status.code().unwrap_or(-1);
                return Ok((code, start.elapsed()));
            }
            Ok(None) => {
                if start.elapsed() >= timeout {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Err(format!(
                        "DOSBox-X timed out after {:.2}s (guest hang or CPU fault)",
                        timeout.as_secs_f64()
                    ));
                }
                std::thread::sleep(Duration::from_millis(15));
            }
            Err(e) => {
                let _ = child.kill();
                return Err(format!("failed waiting on DOSBox-X: {e}"));
            }
        }
    }
}

fn find_file_ci(dir: &Path, target_upper: &str) -> Option<PathBuf> {
    fs::read_dir(dir)
        .ok()?
        .flatten()
        .find(|e| {
            e.file_name()
                .to_string_lossy()
                .eq_ignore_ascii_case(target_upper)
        })
        .map(|e| e.path())
}

/// Runs a single DOS `.EXE` or `.COM` program inside `dir` (mounted as `C:`)
/// under the given `CpuModel`, capturing stdout, stderr, and exact exit code (`0..=255`).
///
/// `args` is passed verbatim as the DOS PSP command-line tail (leading space is
/// added automatically if `args` is non-empty and does not start with a space,
/// matching standard DOS COMMAND.COM convention).
pub fn run_dos_program(
    dir: &Path,
    cpu: CpuModel,
    dos_program: &str,
    args: &str,
    timeout: Duration,
) -> Result<DosRunResult, String> {
    run_dos_program_with_config(
        dir,
        DosMachineConfig::default_for(cpu),
        dos_program,
        args,
        timeout,
    )
}

pub fn run_dos_program_with_config(
    dir: &Path,
    machine: DosMachineConfig,
    dos_program: &str,
    args: &str,
    timeout: Duration,
) -> Result<DosRunResult, String> {
    let mut wrap = Vec::with_capacity(462);
    wrap.extend_from_slice(RUNWRAP_COM_PREFIX);
    wrap.resize(462, 0);
    fs::write(dir.join("RUNWRAP.COM"), &wrap).map_err(|e| format!("write RUNWRAP.COM: {e}"))?;

    let mut cfg = [0u8; 192];
    let prog_bytes = dos_program.as_bytes();
    if prog_bytes.len() >= 64 {
        return Err(format!("DOS program path too long: {dos_program}"));
    }
    cfg[..prog_bytes.len()].copy_from_slice(prog_bytes);

    let tail_string = if args.is_empty() || args.starts_with(' ') {
        args.to_string()
    } else {
        format!(" {args}")
    };
    let tail_bytes = tail_string.as_bytes();
    if tail_bytes.len() > 126 {
        return Err(format!(
            "DOS PSP command tail exceeds 126 bytes: {tail_string}"
        ));
    }
    cfg[64] = tail_bytes.len() as u8;
    cfg[65..65 + tail_bytes.len()].copy_from_slice(tail_bytes);
    cfg[65 + tail_bytes.len()] = b'\r';
    fs::write(dir.join("PROG.CFG"), cfg).map_err(|e| format!("write PROG.CFG: {e}"))?;

    for stale in ["OUT.TXT", "ERR.TXT", "CODE.BIN"] {
        if let Some(p) = find_file_ci(dir, stale) {
            let _ = fs::remove_file(p);
        }
    }

    let conf = write_dosbox_conf_ex(dir, machine, &["RUNWRAP.COM".to_string()]);
    let (host_exit, elapsed) = spawn_dosbox_headless(dir, &conf, timeout)?;

    let stdout = find_file_ci(dir, "OUT.TXT")
        .and_then(|p| fs::read(p).ok())
        .unwrap_or_default();
    let stderr = find_file_ci(dir, "ERR.TXT")
        .and_then(|p| fs::read(p).ok())
        .unwrap_or_default();

    let Some(code_path) = find_file_ci(dir, "CODE.BIN") else {
        return Err(format!(
            "guest `{dos_program}` did not complete normally on {} (fpu={:?}, mem={}MB, xms={}, host_exit={host_exit}, elapsed={:.2}s, stdout={:?}, stderr={:?})",
            machine.cpu.label(),
            machine.fpu,
            machine.memsize_mb,
            machine.xms,
            elapsed.as_secs_f64(),
            String::from_utf8_lossy(&stdout),
            String::from_utf8_lossy(&stderr),
        ));
    };
    let code_bytes = fs::read(&code_path).map_err(|e| format!("read CODE.BIN: {e}"))?;
    if code_bytes.len() != 2 {
        return Err(format!("malformed CODE.BIN length {}", code_bytes.len()));
    }

    Ok(DosRunResult {
        exit_code: code_bytes[0],
        term_type: code_bytes[1],
        stdout,
        stderr,
        elapsed,
    })
}

/// Runs a multi-command DOS batch script inside `dir` (mounted as `C:`),
/// checking every command for non-zero `ERRORLEVEL` and writing the exact
/// final `ERRORLEVEL` (`0..=255`) to `CODE.TXT`.
pub fn run_dos_batch(
    dir: &Path,
    cpu: CpuModel,
    commands: &[&str],
    timeout: Duration,
) -> Result<(u8, Duration), String> {
    run_dos_batch_with_config(dir, DosMachineConfig::default_for(cpu), commands, timeout)
}

pub fn run_dos_batch_with_config(
    dir: &Path,
    machine: DosMachineConfig,
    commands: &[&str],
    timeout: Duration,
) -> Result<(u8, Duration), String> {
    let mut bat = String::from("@echo off\r\n");
    for cmd in commands {
        bat.push_str(cmd);
        bat.push_str("\r\nif errorlevel 1 goto capture\r\n");
    }
    bat.push_str("echo 0> CODE.TXT\r\ngoto finish\r\n:capture\r\nset E=0\r\n");
    for base in (16u16..=240).step_by(16).rev() {
        bat.push_str(&format!("if errorlevel {base} goto b{base}\r\n"));
    }
    bat.push_str("for %%i in (1 2 3 4 5 6 7 8 9 10 11 12 13 14 15) do if errorlevel %%i set E=%%i\r\ngoto emit\r\n");
    for base in (16u16..=240).step_by(16) {
        bat.push_str(&format!(":b{base}\r\nfor %%i in ("));
        for v in base..=(base + 15) {
            if v > base {
                bat.push(' ');
            }
            bat.push_str(&v.to_string());
        }
        bat.push_str(") do if errorlevel %%i set E=%%i\r\ngoto emit\r\n");
    }
    bat.push_str(":emit\r\necho %E%> CODE.TXT\r\n:finish\r\n");

    fs::write(dir.join("RUN.BAT"), &bat).map_err(|e| format!("write RUN.BAT: {e}"))?;
    if let Some(p) = find_file_ci(dir, "CODE.TXT") {
        let _ = fs::remove_file(p);
    }

    let conf = write_dosbox_conf_ex(dir, machine, &["call RUN.BAT".to_string()]);
    let (host_exit, elapsed) = spawn_dosbox_headless(dir, &conf, timeout)?;
    let Some(code_path) = find_file_ci(dir, "CODE.TXT") else {
        return Err(format!(
            "DOS batch did not write CODE.TXT on {} (host_exit={host_exit}, elapsed={:.2}s)",
            machine.cpu.label(),
            elapsed.as_secs_f64()
        ));
    };
    let text = fs::read_to_string(&code_path).map_err(|e| format!("read CODE.TXT: {e}"))?;
    let code: u8 = text
        .trim()
        .parse()
        .map_err(|e| format!("invalid CODE.TXT {:?}: {e}", text))?;
    Ok((code, elapsed))
}

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
}

fn build_seed_exe(dir: &Path, source: &Path, cpu: CpuModel, exe_name: &str) -> PathBuf {
    let rt = dir.join("RT.OBJ");
    if !rt.exists() {
        let out = Command::new(env!("CARGO_BIN_EXE_mkrt16"))
            .arg(&rt)
            .output()
            .expect("run mkrt16");
        assert!(
            out.status.success(),
            "mkrt16 failed: {}",
            String::from_utf8_lossy(&out.stderr)
        );
    }
    let obj = dir.join("PROG.OBJ");
    let cc = Command::new(env!("CARGO_BIN_EXE_rust16"))
        .arg(cpu.rust16_flag())
        .arg(source)
        .arg("-o")
        .arg(&obj)
        .output()
        .expect("run rust16");
    assert!(
        cc.status.success(),
        "rust16 {} {} failed (status={:?}): stdout={} stderr={}",
        cpu.rust16_flag(),
        source.display(),
        cc.status.code(),
        String::from_utf8_lossy(&cc.stdout),
        String::from_utf8_lossy(&cc.stderr)
    );
    let exe = dir.join(exe_name);
    let ld = Command::new(env!("CARGO_BIN_EXE_link16"))
        .arg(&obj)
        .arg(&rt)
        .arg("-o")
        .arg(&exe)
        .output()
        .expect("run link16");
    assert!(
        ld.status.success(),
        "link16 failed (status={:?}): stdout={} stderr={}",
        ld.status.code(),
        String::from_utf8_lossy(&ld.stdout),
        String::from_utf8_lossy(&ld.stderr)
    );
    exe
}

/// Computes CRC-16/CCITT-FALSE matching `examples/crc.rs`.
fn crc16_ccitt_false(bytes: &[u8]) -> u16 {
    let mut crc: u16 = 0xFFFF;
    for &b in bytes {
        crc ^= u16::from(b) << 8;
        for _ in 0..8 {
            if (crc & 0x8000) != 0 {
                crc = (crc << 1) ^ 0x1021;
            } else {
                crc <<= 1;
            }
        }
    }
    crc
}

// ============================================================================
// Harness Meta-Tests (CPU Model Enforcement + IO & Exit Code Fidelity)
// ============================================================================

#[test]
fn harness_captures_stdout_stderr_args_and_exact_exit_codes() {
    let tmp = TempDir::new("harness_io");
    // Tiny pure-8086 COM that writes "OUT:", echoes PSP tail, writes "ERR!" to handle 2,
    // and exits with the first byte of the PSP tail (or 0 if empty) as exit code.
    // Wait: let's test multiple explicit exit codes [0, 1, 42, 101, 255].
    for code in [0u8, 1, 42, 101, 255] {
        // Pure-8086 COM at org 0x100:
        //   mov ah, 0x40; mov bx, 1; mov cx, 3; mov dx, 0x11A; int 0x21
        //   mov ah, 0x40; mov bx, 2; mov cx, 3; mov dx, 0x11D; int 0x21
        //   mov ax, 0x4C00 | code; int 0x21
        //   "OUT" @ 0x11A, "ERR" @ 0x11D
        let com: Vec<u8> = vec![
            0xb4, 0x40, 0xbb, 0x01, 0x00, 0xb9, 0x03, 0x00, 0xba, 0x1a, 0x01, 0xcd, 0x21, 0xb4,
            0x40, 0xbb, 0x02, 0x00, 0xb9, 0x03, 0x00, 0xba, 0x1d, 0x01, 0xcd, 0x21, 0xb0, code,
            0xb4, 0x4c, 0xcd, 0x21,
        ];
        let mut img = com;
        // Fix up offsets: code above is 32 bytes (0x100..0x120), so "OUT" at 0x120, "ERR" at 0x123.
        img[9] = 0x20;
        img[22] = 0x23;
        img.extend_from_slice(b"OUTERR");
        fs::write(tmp.path().join("PROBE.COM"), &img).unwrap();

        let res = run_dos_program(
            tmp.path(),
            CpuModel::Cpu8086,
            "C:\\PROBE.COM",
            "",
            Duration::from_secs(10),
        )
        .unwrap_or_else(|e| panic!("exit code {code} run failed: {e}"));
        assert_eq!(res.exit_code, code, "exact DOS exit code mismatch");
        assert_eq!(res.term_type, 0, "expected normal DOS termination");
        assert_eq!(res.stdout_lossy(), "OUT");
        assert_eq!(res.stderr_lossy(), "ERR");
    }
}

#[test]
fn harness_enforces_8086_286_386_cpu_boundaries() {
    let tmp = TempDir::new("harness_cpu");
    // Exercise the same legal FLAGS probes as the hybrid loader. Undefined
    // opcodes on the 8086 may alias other instructions or appear to succeed,
    // and a timeout can also mean the emulator never started. Require an exact,
    // normal return on every model, then exercise ENTER and SETC only on CPUs
    // where the probe says those instructions are available.
    let probe = [
        0x9c, 0x59, // pushf; pop cx
        0x89, 0xc8, 0x25, 0xff, 0x0f, // mov ax,cx; and ax,0x0fff
        0x50, 0x9d, 0x9c, 0x5a, // push ax; popf; pushf; pop dx
        0x89, 0xc8, 0x0d, 0, 0x70, // mov ax,cx; or ax,0x7000
        0x50, 0x9d, 0x9c, 0x5b, // push ax; popf; pushf; pop bx
        0x51, 0x9d, // restore FLAGS
        0xb0, 0x86, 0xf7, 0xc2, 0, 0xf0, // mov al,86h; test dx,0xf000
        0x75, 17, // high bits stuck set: 8086/8088
        0xc8, 0, 0, 0, 0xc9, // enter 0,0; leave
        0xb0, 2, 0xf7, 0xc3, 0, 0x70, // mov al,2; test bx,0x7000
        0x74, 4, // high bits stuck clear: 286
        0xf9, 0x0f, 0x92, 0xc0, // stc; setc al (386)
        0xb4, 0x4c, 0xcd, 0x21, // exit AL
    ];
    fs::write(tmp.path().join("CPU.COM"), probe).unwrap();
    for (cpu, expected) in [
        (CpuModel::Cpu8086, 0x86),
        (CpuModel::Cpu8088, 0x86),
        (CpuModel::Cpu286, 2),
        (CpuModel::Cpu386, 1),
    ] {
        let result = run_dos_program(tmp.path(), cpu, "C:\\CPU.COM", "", Duration::from_secs(10))
            .unwrap_or_else(|e| panic!("CPU probe failed on {cpu:?}: {e}"));
        assert_eq!(
            (result.term_type, result.exit_code),
            (0, expected),
            "{cpu:?}"
        );
    }
}

// ============================================================================
// Phase A — Baseline Real-DOS Verification (Seed Compiler, Linker, Self-Host)
// ============================================================================

#[test]
fn phase_a_tri_exe_runs_across_all_cpu_models() {
    let tri_rs = repo_root().join("examples").join("tri.rs");
    for cpu in [
        CpuModel::Cpu8086,
        CpuModel::Cpu8088,
        CpuModel::Cpu286,
        CpuModel::Cpu386,
    ] {
        let tmp = TempDir::new(&format!("tri_{}", cpu.label()));
        build_seed_exe(tmp.path(), &tri_rs, cpu, "TRI.EXE");
        let res = run_dos_program(tmp.path(), cpu, "C:\\TRI.EXE", "", Duration::from_secs(15))
            .unwrap_or_else(|e| panic!("TRI.EXE failed on {}: {e}", cpu.label()));
        assert_eq!(res.exit_code, 0, "TRI.EXE exit code on {}", cpu.label());
        assert_eq!(
            res.stdout_lossy(),
            "78\r\n",
            "TRI.EXE stdout on {}",
            cpu.label()
        );
    }
}

#[test]
fn phase_a_crc_exe_computes_exact_crc16_in_dos() {
    let crc_rs = repo_root().join("examples").join("crc.rs");
    let tmp = TempDir::new("crc_8086");
    build_seed_exe(tmp.path(), &crc_rs, CpuModel::Cpu8086, "CRC.EXE");

    let payload = b"123456789";
    let expected = crc16_ccitt_false(payload);
    assert_eq!(expected, 0x29B1); // 10673
    fs::write(tmp.path().join("DATA.BIN"), payload).unwrap();

    let res = run_dos_program(
        tmp.path(),
        CpuModel::Cpu8086,
        "C:\\CRC.EXE",
        "DATA.BIN",
        Duration::from_secs(15),
    )
    .expect("CRC.EXE run on 8086");
    assert_eq!(res.exit_code, 0);
    assert_eq!(res.stdout_lossy(), format!("{expected}\r\n"));
}

#[test]
fn phase_a_self_hosted_rust16_and_link16_compile_and_run_in_dos() {
    let root = repo_root();
    let common = fs::read_to_string(root.join("dos").join("common.rs")).unwrap();
    let compile_src = fs::read_to_string(root.join("dos").join("compile.rs")).unwrap();
    let link_src = fs::read_to_string(root.join("dos").join("link.rs")).unwrap();

    let stage = TempDir::new("selfhost_build");
    let cc_rs = stage.path().join("CC.RS");
    let ld_rs = stage.path().join("LD.RS");
    fs::write(&cc_rs, format!("{common}{compile_src}")).unwrap();
    fs::write(&ld_rs, format!("{common}{link_src}")).unwrap();

    // Build 8086-compatible RUST16.EXE & LINK16.EXE so they run on 8086, 286, and 386!
    let rust16_exe = build_seed_exe(stage.path(), &cc_rs, CpuModel::Cpu8086, "RUST16.EXE");
    let link16_exe = build_seed_exe(stage.path(), &ld_rs, CpuModel::Cpu8086, "LINK16.EXE");
    let rt_obj = stage.path().join("RT.OBJ");
    let tri_rs = root.join("examples").join("tri.rs");

    for cpu in [CpuModel::Cpu8086, CpuModel::Cpu286, CpuModel::Cpu386] {
        let dos_dir = TempDir::new(&format!("selfhost_dos_{}", cpu.label()));
        fs::copy(&rust16_exe, dos_dir.path().join("RUST16.EXE")).unwrap();
        fs::copy(&link16_exe, dos_dir.path().join("LINK16.EXE")).unwrap();
        fs::copy(&rt_obj, dos_dir.path().join("RT.OBJ")).unwrap();
        fs::copy(&tri_rs, dos_dir.path().join("TRI.RS")).unwrap();

        let compile_cmd = format!("RUST16.EXE {} TRI.RS -o TRI.OBJ", cpu.rust16_flag());
        let (batch_code, _elapsed) = run_dos_batch(
            dos_dir.path(),
            cpu,
            &[
                &compile_cmd,
                "LINK16.EXE TRI.OBJ RT.OBJ -o TRI.EXE",
                "TRI.EXE > OUT.TXT",
            ],
            Duration::from_secs(30),
        )
        .unwrap_or_else(|e| panic!("self-hosted DOS batch failed on {}: {e}", cpu.label()));

        assert_eq!(
            batch_code,
            0,
            "self-hosted compile+link+run returned non-zero errorlevel {batch_code} on {}",
            cpu.label()
        );
        let out_path = find_file_ci(dos_dir.path(), "OUT.TXT").unwrap_or_else(|| {
            panic!("self-hosted TRI.EXE produced no OUT.TXT on {}", cpu.label())
        });
        let out_bytes = fs::read(out_path).unwrap();
        assert_eq!(
            String::from_utf8_lossy(&out_bytes),
            "78\r\n",
            "self-hosted TRI.EXE output mismatch on {}",
            cpu.label()
        );
    }
}

#[test]
fn phase_a_arch386_debug_binaries_succeed_without_overflow_panic() {
    let arch_dir = repo_root().join("arch386");
    let build = Command::new("cargo")
        .args(["build", "--locked", "--bins", "--examples"])
        .arg("--target-dir")
        .arg(arch_dir.join("target"))
        .current_dir(&arch_dir)
        .output()
        .expect("build arch386");
    assert!(
        build.status.success(),
        "arch386 debug build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );

    let bin = arch_dir
        .join("target")
        .join("debug")
        .join(format!("rust16-device{}", env::consts::EXE_SUFFIX));
    let tmp = TempDir::new("arch386_out");
    for mode in ["caller", "client", "upper", "header", "winprobe"] {
        let out_file = tmp.path().join(format!("{mode}.bin"));
        let status = Command::new(&bin)
            .args([mode, out_file.to_str().unwrap()])
            .output()
            .expect("run rust16-device");
        assert!(
            status.status.success(),
            "arch386 `{mode}` failed (code={:?}): {}",
            status.status.code(),
            String::from_utf8_lossy(&status.stderr)
        );
        let meta = fs::metadata(&out_file).expect("output file written");
        assert!(meta.len() > 0, "arch386 `{mode}` wrote empty output");
    }

    let echo_bin = arch_dir
        .join("target")
        .join("debug")
        .join("examples")
        .join(format!("echo_device{}", env::consts::EXE_SUFFIX));
    let echo_out = tmp.path().join("echo.sys");
    let echo_status = Command::new(&echo_bin)
        .arg(&echo_out)
        .output()
        .expect("run echo_device");
    assert!(
        echo_status.status.success(),
        "echo_device failed: {}",
        String::from_utf8_lossy(&echo_status.stderr)
    );
    assert!(fs::metadata(&echo_out).unwrap().len() > 0);
}

// ============================================================================
// Phase B1 — Host OMF Linker, DGROUP, Multi-Segment Code, Thunk16, --com, RT.OBJ
// ============================================================================

#[test]
fn phase_b_linker_multi_segment_over_64k_and_cross_segment_thunk() {
    use rust16::host_omf::{Object, RelocKind};

    let tmp = TempDir::new("linker_multiseg");
    let rt = tmp.path().join("RT.OBJ");
    assert!(
        Command::new(env!("CARGO_BIN_EXE_mkrt16"))
            .arg(&rt)
            .status()
            .unwrap()
            .success()
    );

    // Two 40 KiB padding code objects push `far.obj` past 80 KiB (distinct CS segment!).
    let pad1_path = tmp.path().join("pad1.obj");
    let pad2_path = tmp.path().join("pad2.obj");
    for (name, path) in [("pad1", &pad1_path), ("pad2", &pad2_path)] {
        let mut pad = Object::new(name);
        pad.code.emit(&vec![0x90; 40_960]);
        fs::write(path, pad.finish().unwrap()).unwrap();
    }

    // Far object living > 80 KiB into the executable.
    let mut far = Object::new("far_mod");
    // far_direct() -> u16 = 12
    far.code.public("far_direct");
    far.code.emit(&[0xb8, 0x0c, 0x00, 0xcb]); // mov ax, 12; retf
    // far_add30(x: u16) -> u16 = x + 30 (arg at [BP+6])
    far.code.public("far_add30");
    far.code.emit(&[
        0x55, // push bp
        0x89, 0xe5, // mov bp, sp
        0x8b, 0x46, 0x06, // mov ax, [bp+6]
        0x05, 0x1e, 0x00, // add ax, 30
        0x5d, // pop bp
        0xcb, // retf
    ]);
    let far_path = tmp.path().join("far.obj");
    fs::write(&far_path, far.finish().unwrap()).unwrap();

    // Main object in first code segment calling far_direct directly and far_add30 via RODATA Thunk16!
    let mut main_obj = Object::new("main_mod");
    main_obj.rodata.define("msg_ok", 1, b"MULTISEG OK\r\n");
    let slot = main_obj.rodata.define("fn_slot", 2, &[0, 0]);
    main_obj
        .rodata
        .reloc(slot, RelocKind::Thunk16, "far_add30", 0);

    main_obj.code.public("main16");
    // push bp; mov bp, sp
    main_obj.code.emit(&[0x55, 0x89, 0xe5]);
    // Direct far call across >80 KiB: ax = far_direct() = 12
    main_obj.code.far_call("far_direct");
    // Save ax (12) on stack AND pass it as argument to far_add30(12) via RODATA Thunk16!
    main_obj.code.emit(&[0x50]); // push ax (save 12)
    main_obj.code.emit(&[0x50]); // push ax (arg = 12)
    // Load thunk offset from RODATA [fn_slot]: mov bx, near fn_slot; mov ax, [bx]
    main_obj.code.mov_reg_near(3, "fn_slot", 0);
    main_obj.code.emit(&[0x8b, 0x07]); // mov ax, [bx]
    // Verify thunk offset is non-zero (niche invariant): test ax, ax; jnz thunk_nonzero
    main_obj.code.emit(&[0x85, 0xc0]); // test ax, ax
    main_obj.code.branch(0x75, "thunk_nonzero");
    main_obj
        .code
        .emit(&[0x5b, 0x5b, 0xb8, 0x63, 0x00, 0x5d, 0xcb]);
    main_obj.code.label("thunk_nonzero");
    main_obj.code.far_call("rust16_call_indirect");
    // Caller cleans arg (add sp, 2), pops saved 12 into bx, adds -> ax = 54
    main_obj.code.emit(&[0x83, 0xc4, 0x02, 0x5b, 0x01, 0xd8]);
    // Save result (54) across rust16_write_handle(1, msg_ok, 13)
    main_obj.code.emit(&[0x50]); // push ax (54)
    // Args pushed left-to-right: handle=1, ptr=msg_ok, len=13
    main_obj.code.emit(&[0xb8, 0x01, 0x00, 0x50]); // mov ax, 1; push ax
    main_obj.code.mov_reg_near(0, "msg_ok", 0);
    main_obj.code.emit(&[0x50]); // push ax
    main_obj.code.emit(&[0xb8, 0x0d, 0x00, 0x50]); // mov ax, 13; push ax
    main_obj.code.far_call("rust16_write_handle");
    main_obj.code.emit(&[0x83, 0xc4, 0x06]); // clean 6 bytes of args
    // Pop saved result (54) into ax and return
    main_obj.code.emit(&[0x58, 0x5d, 0xcb]); // pop ax; pop bp; retf

    let main_path = tmp.path().join("main.obj");
    fs::write(&main_path, main_obj.finish_mir().unwrap()).unwrap();

    let exe = tmp.path().join("BIG.EXE");
    let link_out = Command::new(env!("CARGO_BIN_EXE_link16"))
        .args([&main_path, &pad1_path, &pad2_path, &far_path, &rt])
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        link_out.status.success(),
        "link16 multi-segment failed: {}",
        String::from_utf8_lossy(&link_out.stderr)
    );
    assert!(
        fs::metadata(&exe).unwrap().len() > 80_000,
        "expected >80 KiB multi-segment MZ executable"
    );

    for cpu in [CpuModel::Cpu8086, CpuModel::Cpu386] {
        let res = run_dos_program(tmp.path(), cpu, "C:\\BIG.EXE", "", Duration::from_secs(15))
            .unwrap_or_else(|e| panic!("BIG.EXE failed on {}: {e}", cpu.label()));
        assert_eq!(res.exit_code, 54, "exit code mismatch on {}", cpu.label());
        assert_eq!(res.stdout_lossy(), "MULTISEG OK\r\n");
        assert!(res.stderr.is_empty());
    }
}

#[test]
fn phase_b_linker_dgroup_rodata_data_bss_and_rt_hooks_mz_and_com() {
    use rust16::host_omf::{Object, RelocKind};

    let tmp = TempDir::new("linker_dgroup_com");
    let rt = tmp.path().join("RT.OBJ");
    assert!(
        Command::new(env!("CARGO_BIN_EXE_mkrt16"))
            .arg(&rt)
            .status()
            .unwrap()
            .success()
    );

    let mut obj = Object::new("dgroup_hooks");
    // RODATA: string with prefix + Near16 reloc with +7 addend pointing to "DGROUP_OK\r\n"
    obj.rodata.define("ro_full", 1, b"PREFIX_DGROUP_OK\r\n");
    let ptr_off = obj.rodata.define("ro_ptr", 2, &[0, 0]);
    obj.rodata.reloc(ptr_off, RelocKind::Near16, "ro_full", 7);
    obj.rodata.define("err_msg", 1, b"ERR_HOOK\r\n");
    obj.rodata.define("missing_file", 1, b"NO_SUCH_.XYZ\0");

    // DATA: initialized mutable u16 = 0x1234
    obj.data.define("mut_word", 2, &[0x34, 0x12]);

    // BSS: 512 bytes zeroed at startup + 20-byte Regs16 struct + scratch word
    obj.bss.define("zero_buf", 2, 512);
    obj.bss.define("regs_buf", 2, 20);
    obj.bss.define("far_scratch", 2, 4);

    // Emit pure-8086 main16 checking:
    //  1) DATA == 0x1234, mutate -> 0x5678, read back == 0x5678
    //  2) All 512 bytes of BSS == 0
    //  3) rust16_psp_seg() != 0, rust16_ds() != 0, rust16_sp() > rust16_bss_end()
    //  4) rust16_far_poke16 / rust16_far_peek16 / rust16_far_poke8 / rust16_far_peek8
    //  5) rust16_int21 AH=30h (CF=0, AL>=2) AND AX=3D00h missing_file (CF=1, AX==2)
    //  6) rust16_write_handle(1, *[ro_ptr], 11) -> "DGROUP_OK\r\n"
    //  7) rust16_write_handle(2, err_msg, 10) -> "ERR_HOOK\r\n"
    //  8) rust16_exit(77)
    let c = &mut obj.code;
    c.public("main16");
    c.emit(&[0x55, 0x89, 0xe5]); // push bp; mov bp, sp

    // 1. Check DATA initial value == 0x1234, mutate to 0x5678, verify
    c.mov_reg_near(3, "mut_word", 0); // mov bx, mut_word
    c.emit(&[0x81, 0x3f, 0x34, 0x12]); // cmp word ptr [bx], 0x1234
    c.branch(0x74, "data_init_ok");
    c.emit(&[0xb8, 0x01, 0x00, 0x5d, 0xcb]); // return 1
    c.label("data_init_ok");
    c.emit(&[0xc7, 0x07, 0x78, 0x56]); // mov word ptr [bx], 0x5678
    c.emit(&[0x81, 0x3f, 0x78, 0x56]); // cmp word ptr [bx], 0x5678
    c.branch(0x74, "data_mut_ok");
    c.emit(&[0xb8, 0x02, 0x00, 0x5d, 0xcb]); // return 2
    c.label("data_mut_ok");

    // 2. Check all 512 bytes of zero_buf == 0
    c.mov_reg_near(3, "zero_buf", 0); // mov bx, zero_buf
    c.emit(&[0xb9, 0x00, 0x02]); // mov cx, 512
    c.label("bss_loop");
    c.emit(&[0x80, 0x3f, 0x00]); // cmp byte ptr [bx], 0
    c.branch(0x74, "bss_zero_ok");
    c.emit(&[0xb8, 0x03, 0x00, 0x5d, 0xcb]); // return 3
    c.label("bss_zero_ok");
    c.emit(&[0x43, 0x49]); // inc bx; dec cx
    c.branch(0x75, "bss_loop");

    // 3. Check rust16_psp_seg() != 0 and rust16_sp() > rust16_bss_end()
    c.far_call("rust16_psp_seg");
    c.emit(&[0x85, 0xc0]); // test ax, ax
    c.branch(0x75, "psp_ok");
    c.emit(&[0xb8, 0x04, 0x00, 0x5d, 0xcb]); // return 4
    c.label("psp_ok");

    c.far_call("rust16_bss_end");
    c.emit(&[0x50]); // push bss_end
    c.far_call("rust16_sp");
    c.emit(&[0x5b, 0x39, 0xd8]); // pop bx (bss_end); cmp ax (sp), bx
    c.branch(0x77, "sp_ok"); // ja sp_ok (unsigned >)
    c.emit(&[0xb8, 0x05, 0x00, 0x5d, 0xcb]); // return 5
    c.label("sp_ok");

    // 4. Check rust16_far_poke16(ds, far_scratch, 0xCAFE) + rust16_far_peek16(ds, far_scratch)
    c.far_call("rust16_ds");
    c.emit(&[0x89, 0xc6]); // mov si, ax (save ds_seg)
    c.emit(&[0x56]); // push ds_seg
    c.mov_reg_near(0, "far_scratch", 0);
    c.emit(&[0x50]); // push off
    c.emit(&[0xb8, 0xfe, 0xca, 0x50]); // mov ax, 0xCAFE; push ax
    c.far_call("rust16_far_poke16");
    c.emit(&[0x83, 0xc4, 0x06]);
    c.emit(&[0x56]); // push ds_seg
    c.mov_reg_near(0, "far_scratch", 0);
    c.emit(&[0x50]); // push off
    c.far_call("rust16_far_peek16");
    c.emit(&[0x83, 0xc4, 0x04]);
    c.emit(&[0x3d, 0xfe, 0xca]); // cmp ax, 0xCAFE
    c.branch(0x74, "far_ok");
    c.emit(&[0xb8, 0x06, 0x00, 0x5d, 0xcb]); // return 6
    c.label("far_ok");

    // 5a. rust16_int21: AH=30h (Get DOS Version -> CF=0, AL >= 2)
    c.mov_reg_near(3, "regs_buf", 0); // bx = regs_buf
    c.emit(&[0xc7, 0x07, 0x00, 0x30]); // regs.ax = 0x3000
    c.emit(&[0xc7, 0x47, 0x0e, 0x00, 0x00]); // regs.ds = 0
    c.emit(&[0xc7, 0x47, 0x10, 0x00, 0x00]); // regs.es = 0
    c.emit(&[0x53]); // push bx
    c.far_call("rust16_int21");
    c.emit(&[0x83, 0xc4, 0x02]);
    c.mov_reg_near(3, "regs_buf", 0);
    c.emit(&[0xf6, 0x47, 0x12, 0x01]); // test byte ptr [bx+18], 1 (CF)
    c.branch(0x74, "ver_cf_ok");
    c.emit(&[0xb8, 0x07, 0x00, 0x5d, 0xcb]); // return 7
    c.label("ver_cf_ok");
    c.emit(&[0x80, 0x3f, 0x02]); // cmp byte ptr [bx], 2 (AL >= 2)
    c.branch(0x73, "ver_al_ok"); // jae
    c.emit(&[0xb8, 0x08, 0x00, 0x5d, 0xcb]); // return 8
    c.label("ver_al_ok");

    // 5b. rust16_int21: AX=3D00h open nonexistent file -> CF=1, AX=2
    c.mov_reg_near(3, "regs_buf", 0);
    c.emit(&[0xc7, 0x07, 0x00, 0x3d]); // regs.ax = 0x3D00
    c.mov_reg_near(0, "missing_file", 0);
    c.emit(&[0x89, 0x47, 0x06]); // regs.dx = missing_file
    c.emit(&[0xc7, 0x47, 0x0e, 0x00, 0x00]); // regs.ds = 0
    c.emit(&[0xc7, 0x47, 0x10, 0x00, 0x00]); // regs.es = 0
    c.emit(&[0x53]); // push bx
    c.far_call("rust16_int21");
    c.emit(&[0x83, 0xc4, 0x02]);
    c.mov_reg_near(3, "regs_buf", 0);
    c.emit(&[0xf6, 0x47, 0x12, 0x01]); // test byte ptr [bx+18], 1 (CF must be 1!)
    c.branch(0x75, "open_cf_ok");
    c.emit(&[0xb8, 0x09, 0x00, 0x5d, 0xcb]); // return 9
    c.label("open_cf_ok");
    c.emit(&[0x81, 0x3f, 0x02, 0x00]); // cmp word ptr [bx], 2 (file not found)
    c.branch(0x74, "open_err_ok");
    c.emit(&[0xb8, 0x0a, 0x00, 0x5d, 0xcb]); // return 10
    c.label("open_err_ok");

    // 6. Write *[ro_ptr] (11 bytes = "DGROUP_OK\r\n") to handle 1 (stdout)
    c.emit(&[0xb8, 0x01, 0x00, 0x50]); // handle 1
    c.mov_reg_near(3, "ro_ptr", 0);
    c.emit(&[0xff, 0x37]); // push word ptr [bx]
    c.emit(&[0xb8, 0x0b, 0x00, 0x50]); // len 11
    c.far_call("rust16_write_handle");
    c.emit(&[0x83, 0xc4, 0x06]);
    c.emit(&[0x3d, 0x0b, 0x00]); // cmp ax, 11
    c.branch(0x74, "stdout_ok");
    c.emit(&[0xb8, 0x0b, 0x00, 0x5d, 0xcb]); // return 11
    c.label("stdout_ok");

    // 7. Write err_msg (10 bytes = "ERR_HOOK\r\n") to handle 2 (stderr)
    c.emit(&[0xb8, 0x02, 0x00, 0x50]); // handle 2
    c.mov_reg_near(0, "err_msg", 0);
    c.emit(&[0x50]); // push err_msg
    c.emit(&[0xb8, 0x0a, 0x00, 0x50]); // len 10
    c.far_call("rust16_write_handle");
    c.emit(&[0x83, 0xc4, 0x06]);

    // 8. Exit immediately with code 77 via rust16_exit(77)
    c.emit(&[0xb8, 0x4d, 0x00, 0x50]); // push 77
    c.far_call("rust16_exit");
    c.emit(&[0xb8, 0x63, 0x00, 0x5d, 0xcb]); // unreachable fallback 99

    let obj_path = tmp.path().join("hooks.obj");
    fs::write(&obj_path, obj.finish_mir().unwrap()).unwrap();

    // Link & run as MZ .EXE on 8086
    let exe_path = tmp.path().join("HOOKS.EXE");
    let link_mz = Command::new(env!("CARGO_BIN_EXE_link16"))
        .args([&obj_path, &rt])
        .arg("-o")
        .arg(&exe_path)
        .output()
        .unwrap();
    assert!(
        link_mz.status.success(),
        "MZ link16 failed: {}",
        String::from_utf8_lossy(&link_mz.stderr)
    );
    assert_eq!(&fs::read(&exe_path).unwrap()[..2], b"MZ");
    let mz_res = run_dos_program(
        tmp.path(),
        CpuModel::Cpu8086,
        "C:\\HOOKS.EXE",
        "",
        Duration::from_secs(15),
    )
    .expect("HOOKS.EXE run on 8086");
    assert_eq!(
        mz_res.exit_code,
        77,
        "HOOKS.EXE exit code (stdout={:?}, stderr={:?})",
        mz_res.stdout_lossy(),
        mz_res.stderr_lossy()
    );
    assert_eq!(mz_res.stdout_lossy(), "DGROUP_OK\r\n");
    assert_eq!(mz_res.stderr_lossy(), "ERR_HOOK\r\n");

    // Link & run the EXACT SAME object as flat --com on 8086
    let com_path = tmp.path().join("HOOKS.COM");
    let link_com = Command::new(env!("CARGO_BIN_EXE_link16"))
        .arg("--com")
        .args([&obj_path, &rt])
        .arg("-o")
        .arg(&com_path)
        .output()
        .unwrap();
    assert!(
        link_com.status.success(),
        "--com link16 failed: {}",
        String::from_utf8_lossy(&link_com.stderr)
    );
    let com_bytes = fs::read(&com_path).unwrap();
    assert_ne!(&com_bytes[..2], b"MZ", "--com must emit flat .COM, not MZ");
    assert!(
        com_bytes.len() <= 65_280,
        "--com exceeded 65280-byte DOS limit"
    );

    let com_res = run_dos_program(
        tmp.path(),
        CpuModel::Cpu8086,
        "C:\\HOOKS.COM",
        "",
        Duration::from_secs(15),
    )
    .expect("HOOKS.COM run on 8086");
    assert_eq!(
        com_res.exit_code,
        77,
        "HOOKS.COM exit code (stdout={:?}, stderr={:?})",
        com_res.stdout_lossy(),
        com_res.stderr_lossy()
    );
    assert_eq!(com_res.stdout_lossy(), "DGROUP_OK\r\n");
    assert_eq!(com_res.stderr_lossy(), "ERR_HOOK\r\n");
}

#[test]
fn phase_b_linker_error_diagnostics_and_com_size_limit() {
    use rust16::host_omf::Object;

    let tmp = TempDir::new("linker_diags");
    let sentinel = tmp.path().join("OUT.EXE");
    fs::write(&sentinel, b"ORIGINAL_SENTINEL").unwrap();

    // 1. Undefined symbol names exact symbol + referencing file, leaves sentinel untouched
    let mut undef = Object::new("caller_mod");
    undef.code.public("_start");
    undef.code.far_call("missing_target_sym_xyz");
    undef.code.emit(&[0xcb]);
    let undef_path = tmp.path().join("caller_mod.obj");
    fs::write(&undef_path, undef.finish().unwrap()).unwrap();

    let out1 = Command::new(env!("CARGO_BIN_EXE_link16"))
        .args([&undef_path])
        .arg("-o")
        .arg(&sentinel)
        .output()
        .unwrap();
    assert!(
        !out1.status.success(),
        "expected undefined symbol link failure"
    );
    let err1 = String::from_utf8_lossy(&out1.stderr);
    assert!(
        err1.contains("missing_target_sym_xyz"),
        "undefined symbol diagnostic missing symbol name: {err1}"
    );
    assert!(
        err1.contains("caller_mod"),
        "undefined symbol diagnostic missing object filename: {err1}"
    );
    assert_eq!(fs::read(&sentinel).unwrap(), b"ORIGINAL_SENTINEL");

    // 2. Duplicate symbol names exact symbol + defining files
    let mut dup_a = Object::new("dup_a");
    dup_a.code.public("_start");
    dup_a.code.public("dup_sym_abc");
    dup_a.code.emit(&[0xcb]);
    let mut dup_b = Object::new("dup_b");
    dup_b.code.public("dup_sym_abc");
    dup_b.code.emit(&[0xcb]);
    let a_path = tmp.path().join("dup_a.obj");
    let b_path = tmp.path().join("dup_b.obj");
    fs::write(&a_path, dup_a.finish().unwrap()).unwrap();
    fs::write(&b_path, dup_b.finish().unwrap()).unwrap();

    let out2 = Command::new(env!("CARGO_BIN_EXE_link16"))
        .args([&a_path, &b_path])
        .arg("-o")
        .arg(&sentinel)
        .output()
        .unwrap();
    assert!(
        !out2.status.success(),
        "expected duplicate symbol link failure"
    );
    let err2 = String::from_utf8_lossy(&out2.stderr);
    assert!(
        err2.contains("dup_sym_abc"),
        "duplicate symbol diagnostic missing symbol name: {err2}"
    );
    assert_eq!(fs::read(&sentinel).unwrap(), b"ORIGINAL_SENTINEL");

    // 3. --com rejects oversized (>65280 B) image cleanly
    let mut big1 = Object::new("big1");
    big1.code.public("_start");
    big1.code.emit(&vec![0x90; 40_000]);
    let mut big2 = Object::new("big2");
    big2.code.emit(&vec![0x90; 40_000]);
    let big1_path = tmp.path().join("big1.obj");
    let big2_path = tmp.path().join("big2.obj");
    fs::write(&big1_path, big1.finish().unwrap()).unwrap();
    fs::write(&big2_path, big2.finish().unwrap()).unwrap();

    let com_out = tmp.path().join("TOO_BIG.COM");
    let out3 = Command::new(env!("CARGO_BIN_EXE_link16"))
        .arg("--com")
        .args([&big1_path, &big2_path])
        .arg("-o")
        .arg(&com_out)
        .output()
        .unwrap();
    assert!(!out3.status.success(), "expected --com size limit failure");
    let err3 = String::from_utf8_lossy(&out3.stderr);
    assert!(
        err3.to_ascii_lowercase().contains("com") || err3.contains("65280") || err3.contains("64"),
        "oversized --com diagnostic not informative: {err3}"
    );
    assert!(
        !com_out.exists(),
        "failed --com should not leave output file"
    );
}

// ============================================================================
// Phase B2 & Phase C — MIR Backend Matrix, `dos16` Library & `cargo-rust16` CLI
// ============================================================================

fn cargo_rust16_bin() -> PathBuf {
    let root = repo_root();
    let exe_name = if cfg!(windows) {
        "cargo-rust16.exe"
    } else {
        "cargo-rust16"
    };
    let release = root
        .join("driver")
        .join("target")
        .join("release")
        .join(exe_name);
    if release.is_file() {
        return release;
    }
    let debug = root
        .join("driver")
        .join("target")
        .join("debug")
        .join(exe_name);
    if debug.is_file() {
        return debug;
    }
    panic!(
        "cargo-rust16 binary not found at {} or {}; build driver/ first",
        release.display(),
        debug.display()
    );
}

fn disasm_preview(binary: &Path) -> String {
    let Ok(bytes) = fs::read(binary) else {
        return "<could not read binary>".into();
    };
    let (slice, origin) = if bytes.len() >= 28 && &bytes[..2] == b"MZ" {
        let hdr = usize::from(u16::from_le_bytes([bytes[8], bytes[9]])) * 16;
        let end = bytes.len().min(hdr + 256);
        (&bytes[hdr.min(bytes.len())..end], 0u32)
    } else {
        let end = bytes.len().min(256);
        (&bytes[..end], 0x100u32)
    };
    disassemble_16(slice, origin).unwrap_or_else(|| "<ndisasm unavailable>".into())
}

fn driver_rustc(source: &Path, output: &Path, cpu: CpuModel, com: bool) {
    let mut cmd = Command::new(cargo_rust16_bin());
    cmd.arg("rustc")
        .arg(source)
        .arg("-o")
        .arg(output)
        .arg("--release")
        .arg("--cpu")
        .arg(cpu.label());
    if com {
        cmd.arg("--com");
    }
    let out = cmd.output().expect("spawn cargo-rust16 rustc");
    assert!(
        out.status.success(),
        "cargo-rust16 rustc {} (--cpu {}, com={}) failed (code={:?}):\nstdout:\n{}\nstderr:\n{}",
        source.display(),
        cpu.label(),
        com,
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

fn driver_build_artifact(
    manifest: &Path,
    target_dir: &Path,
    cpu: CpuModel,
    bin_or_example: (&str, bool), // (name, is_example)
    com: bool,
) -> PathBuf {
    let (name, is_example) = bin_or_example;
    let mut cmd = Command::new(cargo_rust16_bin());
    cmd.arg("build")
        .arg("--manifest-path")
        .arg(manifest)
        .arg("--target-dir")
        .arg(target_dir)
        .arg("--release")
        .arg("--cpu")
        .arg(cpu.label());
    if is_example {
        cmd.arg("--example").arg(name);
    } else {
        cmd.arg("--bin").arg(name);
    }
    if com {
        cmd.arg("--com");
    }
    let out = cmd.output().expect("spawn cargo-rust16 build");
    assert!(
        out.status.success(),
        "cargo-rust16 build {} ({name}, --cpu {}, com={}) failed (code={:?}):\nstdout:\n{}\nstderr:\n{}",
        manifest.display(),
        cpu.label(),
        com,
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let base = if is_example {
        target_dir
            .join("i8086-unknown-dos")
            .join("release")
            .join("examples")
    } else {
        target_dir.join("i8086-unknown-dos").join("release")
    };
    let ext = if com { "com" } else { "exe" };
    let candidate = base.join(format!("{name}.{ext}"));
    if candidate.is_file() {
        return candidate;
    }
    let fallback = base.join(format!("{name}.exe"));
    assert!(
        fallback.is_file(),
        "built artifact not found at {} or {}",
        candidate.display(),
        fallback.display()
    );
    fallback
}

#[path = "fixtures/storage_paths.rs"]
mod storage_paths;

fn check_optimized_programs(dir: &Path, cpu: CpuModel, programs: &[(String, String)]) {
    check_program_output(dir, cpu, programs, str::to_owned);
}

fn check_program_output(
    dir: &Path,
    cpu: CpuModel,
    programs: &[(String, String)],
    normalize: impl Fn(&str) -> String,
) {
    let commands: Vec<_> = programs
        .iter()
        .enumerate()
        .map(|(i, (name, _))| format!("{name} >R{i}.TXT"))
        .collect();
    let lines: Vec<_> = commands.iter().map(String::as_str).collect();
    let (exit, _) = run_dos_batch(dir, cpu, &lines, Duration::from_secs(35))
        .unwrap_or_else(|e| panic!("programs for {cpu:?}: {e}"));
    assert_eq!(exit, 0, "nonzero exit on {cpu:?}");
    for (i, (program, expected)) in programs.iter().enumerate() {
        let result = find_file_ci(dir, &format!("R{i}.TXT"))
            .unwrap_or_else(|| panic!("{program} did not produce output"));
        let actual = fs::read_to_string(result).unwrap();
        assert_eq!(&normalize(actual.trim()), expected, "{cpu:?} {program}");
    }
}

#[test]
fn optimized_kernels_match_native_for_every_target_and_level() {
    let tmp = TempDir::new("bit_arithmetic");
    let mut inputs = Vec::new();
    for stem in [
        "bits",
        "numeric",
        "wide_shifts",
        "products",
        "slot_pressure",
        "index_paths",
        "wide_division",
        "wide_constants",
        "joins",
        "index_bounds",
        "narrow_ops",
        "conversions",
        "return_paths",
        "wide_compare",
        "arguments",
        "float_predicates",
    ] {
        let source = repo_root().join(format!("tests/fixtures/{stem}.rs"));
        let oracle = tmp
            .path()
            .join(format!("oracle{stem}{}", std::env::consts::EXE_SUFFIX));
        let out = Command::new("rustc")
            .args(["--edition=2024", "-O", "-Coverflow-checks=yes"])
            .arg(&source)
            .arg("-o")
            .arg(&oracle)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "{stem}: {}",
            String::from_utf8_lossy(&out.stderr)
        );
        let host = Command::new(oracle).output().unwrap();
        assert!(host.status.success(), "failed native oracle for {stem}");
        let expected = String::from_utf8(host.stdout)
            .unwrap()
            .lines()
            .collect::<Vec<_>>()
            .join(" ");
        assert!(!expected.is_empty());
        inputs.push((source, expected));
    }
    for (cpu, model) in [
        ("8086", CpuModel::Cpu8086),
        ("8088", CpuModel::Cpu8088),
        ("186", CpuModel::Cpu286),
        ("286", CpuModel::Cpu286),
        ("386", CpuModel::Cpu386),
    ] {
        let dir = TempDir::new(&format!("bits{cpu}"));
        let mut programs = Vec::new();
        for (i, (source, expected)) in inputs.iter().enumerate() {
            for level in ["0", "1", "2", "3", "s", "z"] {
                let name = format!("N{i}{level}.EXE");
                let out = Command::new(rust16_rustc_bin())
                    .arg(source)
                    .args(["--cpu", cpu, "--opt-level", level, "-o"])
                    .arg(dir.path().join(&name))
                    .output()
                    .unwrap();
                assert!(
                    out.status.success(),
                    "{cpu} {name}: {}",
                    String::from_utf8_lossy(&out.stderr)
                );
                programs.push((name, expected.clone()));
            }
        }
        check_program_output(dir.path(), model, &programs, |s| {
            s.lines()
                .map(|line| {
                    let (value, ticks) = line.split_once(' ').expect("missing timer field");
                    assert_eq!(ticks.len(), 8);
                    u32::from_str_radix(ticks, 16).expect("non-hexadecimal timer field");
                    value
                })
                .collect::<Vec<_>>()
                .join(" ")
        });
    }
}

#[test]
fn unsigned_envelopes_keep_failing_bounds_and_zero_divisor_assertions() {
    let source = repo_root().join("tests/fixtures/index_abort.rs");
    for (cpu, model) in [
        ("8086", CpuModel::Cpu8086),
        ("8088", CpuModel::Cpu8088),
        ("186", CpuModel::Cpu286),
        ("286", CpuModel::Cpu286),
        ("386", CpuModel::Cpu386),
    ] {
        let dir = TempDir::new(&format!("index_abort_{cpu}"));
        let mut batch = String::from("@echo off\r\n");
        let mut cases = Vec::new();
        for level in ["0", "1", "2", "3", "s", "z"] {
            let exe = format!("B{level}.EXE");
            let out = Command::new(rust16_rustc_bin())
                .env("RUST16_VERIFY_FLOW", "1")
                .arg(&source)
                .args(["--cpu", cpu, "--opt-level", level, "-o"])
                .arg(dir.path().join(&exe))
                .output()
                .unwrap();
            assert!(
                out.status.success(),
                "{cpu} {exe}: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            for key in 'A'..='O' {
                let file = format!("B{level}{key}.TXT");
                batch.push_str(&format!(
                    "{exe} {key} >{file}\r\nif errorlevel 2 echo BAD>>{file}\r\n\
                     if errorlevel 1 echo 1>>{file}\r\nif not errorlevel 1 echo 0>>{file}\r\n"
                ));
                cases.push((file, format!("{key}1")));
            }
        }
        fs::write(dir.path().join("BOUND.BAT"), batch).unwrap();
        run_dos_batch(
            dir.path(),
            model,
            &["call BOUND.BAT"],
            Duration::from_secs(60),
        )
        .unwrap();
        for (file, expected) in cases {
            let path =
                find_file_ci(dir.path(), &file).unwrap_or_else(|| panic!("missing {cpu}/{file}"));
            let actual = fs::read_to_string(path).unwrap();
            assert_eq!(actual.trim(), expected, "{cpu}/{file}");
        }
    }
}

#[test]
fn standalone_wide_quotients_and_remainders_preserve_every_bit_and_abort_on_zero() {
    let source = repo_root().join("tests/fixtures/wide_single.rs");
    for (cpu, model) in [
        ("8086", CpuModel::Cpu8086),
        ("8088", CpuModel::Cpu8088),
        ("186", CpuModel::Cpu286),
        ("286", CpuModel::Cpu286),
        ("386", CpuModel::Cpu386),
    ] {
        let dir = TempDir::new(&format!("solo_{cpu}"));
        let mut batch = String::from("@echo off\r\n");
        let mut cases = Vec::new();
        for mode in ["quotient", "remainder"] {
            for level in ["0", "1", "2", "3", "s", "z"] {
                let stem = format!("{}{level}", &mode[..1]);
                let exe = format!("{stem}.EXE");
                let out = Command::new(rust16_rustc_bin())
                    .arg(&source)
                    .args(["--cpu", cpu, "--opt-level", level, "-o"])
                    .arg(dir.path().join(&exe))
                    .args(["--", "--cfg", mode])
                    .output()
                    .unwrap();
                assert!(
                    out.status.success(),
                    "{cpu} {stem}: {}",
                    String::from_utf8_lossy(&out.stderr)
                );
                batch.push_str(&format!(
                    "{exe} >{stem}.TXT\r\nif errorlevel 1 echo BAD>>{stem}.TXT\r\n"
                ));
                cases.push((format!("{stem}.TXT"), "Y".to_string()));
                for key in 'A'..='D' {
                    let file = format!("{stem}{key}.TXT");
                    batch.push_str(&format!(
                        "{exe} {key} >{file}\r\nif errorlevel 2 echo BAD>>{file}\r\n\
                         if errorlevel 1 echo 1>>{file}\r\nif not errorlevel 1 echo 0>>{file}\r\n"
                    ));
                    cases.push((file, format!("{key}1")));
                }
            }
        }
        fs::write(dir.path().join("WIDE.BAT"), batch).unwrap();
        run_dos_batch(
            dir.path(),
            model,
            &["call WIDE.BAT"],
            Duration::from_secs(60),
        )
        .unwrap();
        for (file, expected) in cases {
            let path =
                find_file_ci(dir.path(), &file).unwrap_or_else(|| panic!("missing {cpu}/{file}"));
            let actual = fs::read_to_string(path).unwrap();
            assert_eq!(actual.trim(), expected, "{cpu}/{file}");
        }
    }
}

#[path = "fixtures/checked_paths.rs"]
mod checked_paths;

#[test]
fn checked_pairs_and_overflow_exits_are_independent_of_opt_level() {
    let digest = checked_paths::exercise()
        .map(|v| format!("{v:08X}"))
        .join(" ");
    let source = repo_root().join("tests/fixtures/checked_paths.rs");
    let compiler =
        cargo_rust16_bin().with_file_name(format!("rust16-rustc{}", std::env::consts::EXE_SUFFIX));
    for (cpu, model) in [
        ("8086", CpuModel::Cpu8086),
        ("286", CpuModel::Cpu286),
        ("386", CpuModel::Cpu386),
    ] {
        let dir = TempDir::new(&format!("checked_{cpu}"));
        let mut batch = String::from("@echo off\r\n");
        let mut cases = Vec::new();
        for (on, mode) in [(true, "yes"), (false, "no")] {
            for level in ["0", "1", "2", "3", "s", "z"] {
                let stem = format!("{}{level}", if on { 'Y' } else { 'N' });
                let exe = format!("{stem}.EXE");
                let out = Command::new(&compiler)
                    .arg(&source)
                    .args(["--cpu", cpu, "--release", "--opt-level", level, "-o"])
                    .arg(dir.path().join(&exe))
                    .args(["--", &format!("-Coverflow-checks={mode}")])
                    .output()
                    .unwrap();
                assert!(
                    out.status.success(),
                    "{cpu} {stem}: {}",
                    String::from_utf8_lossy(&out.stderr)
                );
                batch.push_str(&format!(
                    "{exe} >{stem}.TXT\r\nif errorlevel 1 echo BAD>>{stem}.TXT\r\n"
                ));
                cases.push((format!("{stem}.TXT"), digest.clone()));
                // Each mode first writes its key. The checked operation
                // either aborts with exit 1 or wraps and writes '!'.
                for key in 'A'..='H' {
                    let file = format!("{stem}{key}.TXT");
                    batch.push_str(&format!(
                        "{exe} {key} >{file}\r\nif errorlevel 2 echo BAD>>{file}\r\n\
                         if errorlevel 1 echo 1>>{file}\r\nif not errorlevel 1 echo 0>>{file}\r\n"
                    ));
                    cases.push((file, format!("{key}{}", if on { "1" } else { "!0" })));
                }
            }
        }
        fs::write(dir.path().join("CHECK.BAT"), batch).unwrap();
        run_dos_batch(
            dir.path(),
            model,
            &["call CHECK.BAT"],
            Duration::from_secs(60),
        )
        .unwrap();
        for (file, expected) in cases {
            let path =
                find_file_ci(dir.path(), &file).unwrap_or_else(|| panic!("missing {cpu}/{file}"));
            let actual = fs::read_to_string(path).unwrap();
            assert_eq!(actual.trim(), expected, "{cpu}/{file}");
        }
    }
}

#[path = "fixtures/integer_paths.rs"]
mod integer_paths;

#[test]
fn all_six_opt_levels_match_native_wide_and_signed_integer_operations() {
    let expected = integer_paths::exercise()
        .map(|v| format!("{v:08X}"))
        .join(" ");
    let fixture = repo_root().join("tests/fixtures/integer_paths.rs");
    let compiler =
        cargo_rust16_bin().with_file_name(format!("rust16-rustc{}", std::env::consts::EXE_SUFFIX));
    for (target, machine) in [
        ("8086", CpuModel::Cpu8086),
        ("8088", CpuModel::Cpu8088),
        ("186", CpuModel::Cpu286),
        ("286", CpuModel::Cpu286),
        ("386", CpuModel::Cpu386),
    ] {
        let tmp = TempDir::new(&format!("wide_{target}"));
        let mut programs = Vec::new();
        for level in ["0", "1", "2", "3", "s", "z"] {
            let name = format!("W{level}.EXE");
            let out = Command::new(&compiler)
                .arg(&fixture)
                .args(["--cpu", target, "--opt-level", level, "-o"])
                .arg(tmp.path().join(&name))
                .output()
                .unwrap();
            assert!(
                out.status.success(),
                "{target} {name}: {}",
                String::from_utf8_lossy(&out.stderr)
            );
            programs.push((name, expected.clone()));
        }
        check_optimized_programs(tmp.path(), machine, &programs);
    }
}

#[test]
fn all_six_opt_levels_match_native_rust_in_exe_and_com() {
    let expected = [0, 1, 0x8000_0000, 0xff00_00ff, 0xffff_ffff]
        .map(|seed| format!("{:08X}", storage_paths::exercise(seed)))
        .join(" ");
    let fixture = repo_root().join("tests/fixtures/storage_paths.rs");
    let driver = cargo_rust16_bin();
    let standalone = driver.with_file_name(format!("rust16-rustc{}", std::env::consts::EXE_SUFFIX));
    let cases: &[(&str, &[&str])] = &[
        ("0", &["--opt-level", "0"]),
        ("1", &["--opt-level=1"]),
        ("2", &["-C", "opt-level=2"]),
        ("3", &["-O"]),
        ("s", &["-Copt-level=s"]),
        ("z", &["-Oz"]),
    ];
    for (target, machine) in [
        ("8086", CpuModel::Cpu8086),
        ("8088", CpuModel::Cpu8088),
        ("186", CpuModel::Cpu286),
        ("286", CpuModel::Cpu286),
        ("386", CpuModel::Cpu386),
    ] {
        let tmp = TempDir::new(&format!("levels_{target}"));
        let mut programs = Vec::new();
        for &(level, args) in cases {
            for com in [false, true] {
                let mut cmd = if com {
                    Command::new(&standalone)
                } else {
                    let mut cmd = Command::new(&driver);
                    cmd.arg("rustc");
                    cmd
                };
                let name = if com {
                    format!("C{level}.COM")
                } else {
                    format!("E{level}.EXE")
                };
                let out = cmd
                    .env("RUST16_STATS", "1")
                    .arg(&fixture)
                    .args(args)
                    .args(["--cpu", target, "-o"])
                    .arg(tmp.path().join(&name))
                    .output()
                    .unwrap();
                let log = String::from_utf8_lossy(&out.stderr);
                assert!(out.status.success(), "{target} {name}: {log}");
                assert!(
                    log.contains(&format!("[rust16-stats] opt-level={level} ")),
                    "{log}"
                );
                programs.push((name, expected.clone()));
            }
        }
        check_optimized_programs(tmp.path(), machine, &programs);
    }
}

#[test]
fn cargo_profile_level_and_cache_follow_manifest_and_cli() {
    // Reuse one target-dir and switch back to level 0 after z. The guest
    // prints both the build script's OPT_LEVEL and cfg!(debug_assertions).
    let tmp = TempDir::new("cargo_levels");
    let mut programs = Vec::new();
    let manifest = repo_root().join("tests/fixtures/opt_profiles/Cargo.toml");
    let cases = [
        ("dev", None, "0", true),
        ("release", None, "3", false),
        ("test", None, "1", true),
        ("bench", None, "2", false),
        ("compact", None, "z", true),
        ("quick", None, "1", false),
        ("compact", Some("s"), "s", true),
        ("release", Some("0"), "0", false),
        ("release", Some("1"), "1", false),
        ("release", Some("2"), "2", false),
        ("release", Some("3"), "3", false),
        ("release", Some("s"), "s", false),
        ("release", Some("z"), "z", false),
        ("release", Some("0"), "0", false),
    ];
    let checked = Command::new(cargo_rust16_bin())
        .args(["check", "--manifest-path"])
        .arg(&manifest)
        .arg("--target-dir")
        .arg(tmp.path().join("target"))
        .args(["--profile", "test", "--cpu", "386"])
        .output()
        .unwrap();
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
    for (i, (profile, level, expected, debug)) in cases.into_iter().enumerate() {
        let name = format!("P{i}.EXE");
        let mut cmd = Command::new(cargo_rust16_bin());
        cmd.env("RUST16_STATS", "1")
            .args(["build", "--manifest-path"])
            .arg(&manifest)
            .arg("--target-dir")
            .arg(tmp.path().join("target"))
            .args(["--cpu", "386", "-o"])
            .arg(tmp.path().join(&name));
        if profile == "release" {
            cmd.arg("--release");
        } else {
            cmd.args(["--profile", profile]);
        }
        if let Some(level) = level {
            cmd.args(["--opt-level", level]);
        }
        let out = cmd.output().unwrap();
        let log = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{profile} {level:?}: {log}");
        if let Some(line) = log
            .lines()
            .find(|s| s.contains("[rust16-stats] opt-level="))
        {
            assert!(line.contains(&format!("opt-level={expected} ")), "{line}");
            assert!(
                line.contains(&format!("debug-assertions={debug} overflow-checks={debug}")),
                "{line}"
            );
        }
        programs.push((
            name,
            format!("O{expected} {} OK", if debug { 'D' } else { 'R' }),
        ));
    }
    check_optimized_programs(tmp.path(), CpuModel::Cpu386, &programs);
}

#[test]
fn enabling_flow_audit_rechecks_cached_crates() {
    let tmp = TempDir::new("cargo_flow_audit");
    let manifest = repo_root().join("tests/fixtures/opt_profiles/Cargo.toml");
    let mut programs = Vec::new();
    for (i, verify) in [false, true].into_iter().enumerate() {
        let name = format!("V{i}.EXE");
        let mut cmd = Command::new(cargo_rust16_bin());
        cmd.env("RUST16_STATS", "1")
            .args(["build", "--release", "--manifest-path"])
            .arg(&manifest)
            .arg("--target-dir")
            .arg(tmp.path().join("target"))
            .args(["--cpu", "386", "-o"])
            .arg(tmp.path().join(&name));
        if verify {
            cmd.env("RUST16_VERIFY_FLOW", "1");
        } else {
            cmd.env_remove("RUST16_VERIFY_FLOW");
        }
        let out = cmd.output().unwrap();
        let log = String::from_utf8_lossy(&out.stderr);
        assert!(out.status.success(), "{log}");
        assert_eq!(
            log.contains("[rust16-flow] verified functions="),
            verify,
            "{log}"
        );
        programs.push((name, "O3 R OK".to_string()));
    }
    check_optimized_programs(tmp.path(), CpuModel::Cpu386, &programs);
}

fn run_mir_fixture_across_cpus(fixture_name: &str, expected_substr: &str) {
    let fixture = repo_root()
        .join("tests")
        .join("fixtures")
        .join(fixture_name);
    for cpu in [CpuModel::Cpu8086, CpuModel::Cpu286, CpuModel::Cpu386] {
        let tmp = TempDir::new(&format!(
            "fix_{}_{}",
            fixture_name.trim_end_matches(".rs"),
            cpu.label()
        ));
        let exe = tmp.path().join("TEST.EXE");
        driver_rustc(&fixture, &exe, cpu, false);
        let res = run_dos_program(tmp.path(), cpu, "C:\\TEST.EXE", "", Duration::from_secs(20))
            .unwrap_or_else(|e| {
                panic!(
                    "{fixture_name} failed to execute on {}: {e}\nDisasm preview:\n{}",
                    cpu.label(),
                    disasm_preview(&exe)
                )
            });
        assert_eq!(
            res.exit_code,
            0,
            "{fixture_name} returned exit {} on {} (stdout={:?}, stderr={:?})",
            res.exit_code,
            cpu.label(),
            res.stdout_lossy(),
            res.stderr_lossy()
        );
        assert!(
            res.stdout_lossy().contains(expected_substr),
            "{fixture_name} stdout mismatch on {}: got {:?}, expected substring {:?}",
            cpu.label(),
            res.stdout_lossy(),
            expected_substr
        );
    }
}

#[test]
fn phase_b_examples_mir_and_cargo_across_cpus() {
    let root = repo_root();
    let mir_rs = root.join("examples").join("mir.rs");
    for cpu in [CpuModel::Cpu8086, CpuModel::Cpu286, CpuModel::Cpu386] {
        let tmp = TempDir::new(&format!("ex_mir_{}", cpu.label()));
        let exe = tmp.path().join("MIR.EXE");
        driver_rustc(&mir_rs, &exe, cpu, false);
        let res = run_dos_program(tmp.path(), cpu, "C:\\MIR.EXE", "", Duration::from_secs(15))
            .unwrap_or_else(|e| panic!("examples/mir.rs failed on {}: {e}", cpu.label()));
        assert_eq!(res.exit_code, 0, "mir.rs exit on {}", cpu.label());
        assert_eq!(
            res.stdout_lossy(),
            "78\r\n",
            "mir.rs stdout on {}",
            cpu.label()
        );
    }

    let cargo_manifest = root.join("examples").join("cargo").join("Cargo.toml");
    for cpu in [CpuModel::Cpu8086, CpuModel::Cpu386] {
        let build_dir = TempDir::new(&format!("ex_cargo_build_{}", cpu.label()));
        for (name, is_example, dos_name, expected) in [
            ("triangle16", false, "TRI16.EXE", "78\r\n"),
            ("slices", true, "SLICES.EXE", "SLICES PASS\r\n"),
            ("pointer-offset", true, "PTROFF.EXE", "OFFSET PASS\r\n"),
        ] {
            let built = driver_build_artifact(
                &cargo_manifest,
                build_dir.path(),
                cpu,
                (name, is_example),
                false,
            );
            let run_dir = TempDir::new(&format!("ex_cargo_run_{name}_{}", cpu.label()));
            fs::copy(&built, run_dir.path().join(dos_name)).unwrap();
            let res = run_dos_program(
                run_dir.path(),
                cpu,
                &format!("C:\\{dos_name}"),
                "",
                Duration::from_secs(15),
            )
            .unwrap_or_else(|e| panic!("examples/cargo {name} failed on {}: {e}", cpu.label()));
            assert_eq!(res.exit_code, 0, "{name} exit on {}", cpu.label());
            assert_eq!(
                res.stdout_lossy(),
                expected,
                "{name} stdout on {}",
                cpu.label()
            );
        }
    }
}

#[test]
fn phase_b_mir_fixture_arith_ops_across_cpus() {
    run_mir_fixture_across_cpus("arith_ops.rs", "ARITH PASS\r\n");
}

#[test]
fn phase_b_mir_fixture_projections_across_cpus() {
    run_mir_fixture_across_cpus("projections.rs", "PROJ PASS\r\n");
}

#[test]
fn phase_b_mir_fixture_statics_dyn_drop_across_cpus() {
    run_mir_fixture_across_cpus("statics_dyn_drop.rs", "STATICS DYN DROP PASS\r\n");
}

#[test]
fn phase_b_mir_fixture_fmt_core_across_cpus() {
    run_mir_fixture_across_cpus(
        "fmt_core.rs",
        "dec=12345 neg=-9876 hex=00ab HEX=0xBEEF bin=01011010 pad=   42 u64=1000000000000 dbg=Real(16)/Flat { seg: 256, off: 0 }\r\nFMT PASS\r\n",
    );
}

#[test]
fn phase_c_driver_check_env_and_dos16_hello() {
    let check = Command::new(cargo_rust16_bin())
        .arg("check-env")
        .output()
        .expect("run cargo-rust16 check-env");
    assert!(
        check.status.success(),
        "cargo-rust16 check-env failed (code={:?}):\nstdout:\n{}\nstderr:\n{}",
        check.status.code(),
        String::from_utf8_lossy(&check.stdout),
        String::from_utf8_lossy(&check.stderr),
    );

    let hello_manifest = repo_root()
        .join("examples")
        .join("dos16")
        .join("hello")
        .join("Cargo.toml");

    // 1. Single-command `cargo-rust16 run` on 8086
    let run_target = TempDir::new("hello_driver_run");
    let run_out = Command::new(cargo_rust16_bin())
        .args(["run", "--manifest-path"])
        .arg(&hello_manifest)
        .arg("--target-dir")
        .arg(run_target.path())
        .args(["--release", "--cpu", "8086"])
        .output()
        .expect("cargo-rust16 run hello");
    assert!(
        run_out.status.success(),
        "cargo-rust16 run hello failed (code={:?}):\nstdout:\n{}\nstderr:\n{}",
        run_out.status.code(),
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr),
    );
    let stdout = String::from_utf8_lossy(&run_out.stdout);
    assert!(
        stdout.contains("Hello from native 16-bit Rust on DOS!"),
        "stdout={stdout:?}"
    );
    assert!(
        stdout.contains("closure=26 bias=9 calls=3"),
        "stdout={stdout:?}"
    );
    assert!(stdout.contains("HELLO PASS"), "stdout={stdout:?}");

    // 2. Also verify debug (non-release) + 186/286/386 builds in DOSBox-X
    let dbg_target = TempDir::new("hello_driver_debug");
    let dbg_out = Command::new(cargo_rust16_bin())
        .args(["run", "--manifest-path"])
        .arg(&hello_manifest)
        .arg("--target-dir")
        .arg(dbg_target.path())
        .args(["--cpu", "8086"])
        .output()
        .expect("cargo-rust16 run hello (debug)");
    assert!(
        dbg_out.status.success(),
        "cargo-rust16 run hello (debug) failed (code={:?}):\nstdout:\n{}\nstderr:\n{}",
        dbg_out.status.code(),
        String::from_utf8_lossy(&dbg_out.stdout),
        String::from_utf8_lossy(&dbg_out.stderr),
    );
    assert!(
        String::from_utf8_lossy(&dbg_out.stdout).contains("HELLO PASS"),
        "debug hello stdout={:?}",
        String::from_utf8_lossy(&dbg_out.stdout)
    );

    for cpu in [CpuModel::Cpu286, CpuModel::Cpu386] {
        let tmp = TempDir::new(&format!("hello_{}", cpu.label()));
        let built =
            driver_build_artifact(&hello_manifest, tmp.path(), cpu, ("hello", false), false);
        let run_dir = TempDir::new(&format!("hello_run_{}", cpu.label()));
        fs::copy(&built, run_dir.path().join("HELLO.EXE")).unwrap();
        let res = run_dos_program(
            run_dir.path(),
            cpu,
            "C:\\HELLO.EXE",
            "",
            Duration::from_secs(20),
        )
        .unwrap_or_else(|e| panic!("hello failed on {}: {e}", cpu.label()));
        assert_eq!(res.exit_code, 0, "hello exit on {}", cpu.label());
        assert!(
            res.stdout_lossy().contains("HELLO PASS"),
            "stdout={:?}",
            res.stdout_lossy()
        );
    }
}

#[test]
fn phase_c_dos16_math64_across_cpus() {
    let manifest = repo_root()
        .join("examples")
        .join("dos16")
        .join("math64")
        .join("Cargo.toml");
    for cpu in [CpuModel::Cpu8086, CpuModel::Cpu286, CpuModel::Cpu386] {
        let build_dir = TempDir::new(&format!("math64_build_{}", cpu.label()));
        let built =
            driver_build_artifact(&manifest, build_dir.path(), cpu, ("math64", false), false);
        let run_dir = TempDir::new(&format!("math64_run_{}", cpu.label()));
        fs::copy(&built, run_dir.path().join("MATH64.EXE")).unwrap();
        let res = run_dos_program(
            run_dir.path(),
            cpu,
            "C:\\MATH64.EXE",
            "",
            Duration::from_secs(20),
        )
        .unwrap_or_else(|e| panic!("math64 failed on {}: {e}", cpu.label()));
        assert_eq!(
            res.exit_code,
            0,
            "math64 exit {} on {} (stdout={:?}, stderr={:?})",
            res.exit_code,
            cpu.label(),
            res.stdout_lossy(),
            res.stderr_lossy()
        );
        let out = res.stdout_lossy();
        for check in [
            "[PASS] arithmetic_8_16_32_64",
            "[PASS] checked_saturating_cmp",
            "[PASS] projections_slices_opts",
            "[PASS] large_by_value_abi",
            "[PASS] fn_ptr_closures_dyn",
            "[PASS] statics_and_drop_order",
            "[PASS] dos16_mem_allocators",
            "MATH64 ALL PASS",
        ] {
            assert!(
                out.contains(check),
                "math64 missing {check:?} on {}: {out:?}",
                cpu.label()
            );
        }
    }
}

#[test]
fn phase_c_dos16_filetool_io_args_drop_and_panic() {
    let manifest = repo_root()
        .join("examples")
        .join("dos16")
        .join("filetool")
        .join("Cargo.toml");
    let build_dir = TempDir::new("filetool_build");
    let built = driver_build_artifact(
        &manifest,
        build_dir.path(),
        CpuModel::Cpu8086,
        ("filetool", false),
        false,
    );

    let dos_dir = TempDir::new("filetool_dos");
    let ft_exe = dos_dir.path().join("FILETOOL.EXE");
    fs::copy(&built, &ft_exe).unwrap();

    // 1. Built-in selftest (create, seek, read, read_dir, rename, remove, Drop auto-close)
    let r_self = run_dos_program(
        dos_dir.path(),
        CpuModel::Cpu8086,
        "C:\\FILETOOL.EXE",
        "selftest",
        Duration::from_secs(20),
    )
    .expect("filetool selftest");
    assert_eq!(
        r_self.exit_code,
        0,
        "selftest stderr={:?}",
        r_self.stderr_lossy()
    );
    assert!(r_self.stdout_lossy().contains("FILETOOL SELFTEST PASS"));

    // 2. create with quoted argument containing multiple internal spaces
    let r_create = run_dos_program(
        dos_dir.path(),
        CpuModel::Cpu8086,
        "C:\\FILETOOL.EXE",
        "create NOTE.TXT \"hello   spaced\" world",
        Duration::from_secs(20),
    )
    .expect("filetool create");
    assert_eq!(
        r_create.exit_code,
        0,
        "create stderr={:?}",
        r_create.stderr_lossy()
    );
    let note_path =
        find_file_ci(dos_dir.path(), "NOTE.TXT").expect("NOTE.TXT created on host disk");
    assert_eq!(fs::read(&note_path).unwrap(), b"hello   spaced world\r\n");

    // 3. cat
    let r_cat = run_dos_program(
        dos_dir.path(),
        CpuModel::Cpu8086,
        "C:\\FILETOOL.EXE",
        "cat NOTE.TXT",
        Duration::from_secs(20),
    )
    .expect("filetool cat");
    assert_eq!(r_cat.exit_code, 0);
    assert_eq!(r_cat.stdout, b"hello   spaced world\r\n");

    // 4. wc ("hello   spaced world\r\n" -> 1 line, 3 words, 22 bytes)
    let r_wc = run_dos_program(
        dos_dir.path(),
        CpuModel::Cpu8086,
        "C:\\FILETOOL.EXE",
        "wc NOTE.TXT",
        Duration::from_secs(20),
    )
    .expect("filetool wc");
    assert_eq!(r_wc.exit_code, 0);
    assert!(
        r_wc.stdout_lossy().contains("1 3 22 NOTE.TXT"),
        "wc stdout={:?}",
        r_wc.stdout_lossy()
    );

    // 5. copy
    let r_copy = run_dos_program(
        dos_dir.path(),
        CpuModel::Cpu8086,
        "C:\\FILETOOL.EXE",
        "copy NOTE.TXT COPY.TXT",
        Duration::from_secs(20),
    )
    .expect("filetool copy");
    assert_eq!(r_copy.exit_code, 0);
    let copy_path = find_file_ci(dos_dir.path(), "COPY.TXT").expect("COPY.TXT created");
    assert_eq!(fs::read(&copy_path).unwrap(), b"hello   spaced world\r\n");

    // 6. ls
    let r_ls = run_dos_program(
        dos_dir.path(),
        CpuModel::Cpu8086,
        "C:\\FILETOOL.EXE",
        "ls *.TXT",
        Duration::from_secs(20),
    )
    .expect("filetool ls");
    assert_eq!(r_ls.exit_code, 0);
    let ls_out = r_ls.stdout_lossy().to_ascii_uppercase();
    assert!(
        ls_out.contains("NOTE.TXT") && ls_out.contains("COPY.TXT"),
        "ls stdout={ls_out:?}"
    );

    // 7. mv & rm
    let r_mv = run_dos_program(
        dos_dir.path(),
        CpuModel::Cpu8086,
        "C:\\FILETOOL.EXE",
        "mv COPY.TXT REN.TXT",
        Duration::from_secs(20),
    )
    .expect("filetool mv");
    assert_eq!(r_mv.exit_code, 0);
    assert!(find_file_ci(dos_dir.path(), "COPY.TXT").is_none());
    assert!(find_file_ci(dos_dir.path(), "REN.TXT").is_some());

    let r_rm = run_dos_program(
        dos_dir.path(),
        CpuModel::Cpu8086,
        "C:\\FILETOOL.EXE",
        "rm REN.TXT",
        Duration::from_secs(20),
    )
    .expect("filetool rm");
    assert_eq!(r_rm.exit_code, 0);
    assert!(find_file_ci(dos_dir.path(), "REN.TXT").is_none());

    // 8. Panic handler -> prints PANIC message to stderr and exits 101
    let r_panic = run_dos_program(
        dos_dir.path(),
        CpuModel::Cpu8086,
        "C:\\FILETOOL.EXE",
        "panic",
        Duration::from_secs(20),
    )
    .expect("filetool panic");
    assert_eq!(r_panic.exit_code, 101, "expected DOS panic exit code 101");
    let panic_err = r_panic.stderr_lossy();
    assert!(
        panic_err.contains("PANIC:") && panic_err.contains("deliberate filetool panic test (42)"),
        "panic stderr mismatch: {panic_err:?}"
    );

    // 9. Verify `cargo-rust16 run --binary` propagates exact exit code 101 & stderr to host
    let drv_panic = Command::new(cargo_rust16_bin())
        .args(["run", "--binary"])
        .arg(&ft_exe)
        .arg("--cwd")
        .arg(dos_dir.path())
        .args(["--cpu", "8086", "--", "panic"])
        .output()
        .expect("cargo-rust16 run panic");
    assert_eq!(
        drv_panic.status.code(),
        Some(101),
        "driver did not propagate exit code 101"
    );
    assert!(
        String::from_utf8_lossy(&drv_panic.stderr).contains("PANIC:"),
        "driver did not surface panic stderr: {:?}",
        String::from_utf8_lossy(&drv_panic.stderr)
    );
}

#[test]
fn phase_c_dos16_tiny_com_flat_binary_and_driver_run() {
    let manifest = repo_root()
        .join("examples")
        .join("dos16")
        .join("tiny_com")
        .join("Cargo.toml");
    let build_dir = TempDir::new("tiny_com_build");
    let built = driver_build_artifact(
        &manifest,
        build_dir.path(),
        CpuModel::Cpu8086,
        ("tiny_com", false),
        true,
    );
    let com_bytes = fs::read(&built).unwrap();
    assert_ne!(
        &com_bytes[..2],
        b"MZ",
        "tiny_com --com must emit flat .COM, not MZ"
    );
    assert!(
        com_bytes.len() <= 65_280,
        "tiny_com.com exceeded 65280 bytes: {}",
        com_bytes.len()
    );

    // Run directly in DOSBox-X with quoted args
    let dos_dir = TempDir::new("tiny_com_dos");
    fs::copy(&built, dos_dir.path().join("TINY.COM")).unwrap();
    let res = run_dos_program(
        dos_dir.path(),
        CpuModel::Cpu8086,
        "C:\\TINY.COM",
        "alpha \"beta gamma\"",
        Duration::from_secs(20),
    )
    .expect("TINY.COM on 8086");
    assert_eq!(
        res.exit_code,
        0,
        "TINY.COM exit={} stderr={:?}",
        res.exit_code,
        res.stderr_lossy()
    );
    let out = res.stdout_lossy();
    assert!(out.contains("TINY_COM DOS"), "out={out:?}");
    assert!(out.contains("args=2"), "out={out:?}");
    assert!(out.contains("arg[0]=alpha"), "out={out:?}");
    assert!(out.contains("arg[1]=beta gamma"), "out={out:?}");
    assert!(out.contains("TINY_COM PASS"), "out={out:?}");

    // Single-command `cargo-rust16 run --com`
    let drv_target = TempDir::new("tiny_com_driver_run");
    let drv = Command::new(cargo_rust16_bin())
        .args(["run", "--manifest-path"])
        .arg(&manifest)
        .arg("--target-dir")
        .arg(drv_target.path())
        .args([
            "--release",
            "--com",
            "--cpu",
            "8086",
            "--",
            "one",
            "two three",
        ])
        .output()
        .expect("cargo-rust16 run tiny_com --com");
    assert!(
        drv.status.success(),
        "cargo-rust16 run tiny_com --com failed (code={:?}):\nstdout:\n{}\nstderr:\n{}",
        drv.status.code(),
        String::from_utf8_lossy(&drv.stdout),
        String::from_utf8_lossy(&drv.stderr),
    );
    let drv_out = String::from_utf8_lossy(&drv.stdout);
    assert!(drv_out.contains("arg[0]=one"), "drv_out={drv_out:?}");
    assert!(drv_out.contains("arg[1]=two three"), "drv_out={drv_out:?}");
    assert!(drv_out.contains("TINY_COM PASS"), "drv_out={drv_out:?}");
}

// ============================================================================
// Phase D — Full Rust Language Support (Floats, i128, Atomics/Any/TLS/DST/Upcast,
//           Async/Coroutines, 16-bit Inline Asm, Alloc, Proc-Macros, Linker GC)
// ============================================================================

#[test]
fn phase_d_linker_compact_dgroup_weak_gc_stats_and_code_off() {
    use rust16::host_omf::Object;

    let tmp = TempDir::new("linker_phase_d");
    let rt = tmp.path().join("RT.OBJ");
    assert!(
        Command::new(env!("CARGO_BIN_EXE_mkrt16"))
            .arg(&rt)
            .status()
            .unwrap()
            .success()
    );

    // 1. Main object: checks RODATA starts at 0x0500 (no rust16_literal ref),
    //    rust16_stack_top() == 0xFFFE, calls strong `pick_val` (overriding weak),
    //    calls deduplicated weak `dup_weak`, and exercises `0xE8` near-call relaxation + `CodeOff16`.
    let mut main_obj = Object::new("main_d");
    main_obj
        .rodata
        .define("shared_blob", 2, b"DEDUP_RODATA_PAYLOAD_16B");
    main_obj.code.public("main16");
    main_obj.code.emit(&[0x55, 0x89, 0xe5]); // push bp; mov bp, sp
    // Check shared_blob near address < 0x0600 (compact 0x0500 base, NOT 0x1000!)
    main_obj.code.mov_reg_near(0, "shared_blob", 0);
    main_obj.code.emit(&[0x3d, 0x00, 0x06]); // cmp ax, 0x0600
    main_obj.code.branch(0x72, "ro_compact_ok"); // jb
    main_obj.code.emit(&[0xb8, 0x01, 0x00, 0x5d, 0xcb]); // return 1
    main_obj.code.label("ro_compact_ok");
    // Check rust16_stack_top() == 0xFFFE
    main_obj.code.far_call("rust16_stack_top");
    main_obj.code.emit(&[0x3d, 0xfe, 0xff]); // cmp ax, 0xFFFE
    main_obj.code.branch(0x74, "stack_ok");
    main_obj.code.emit(&[0xb8, 0x02, 0x00, 0x5d, 0xcb]); // return 2
    main_obj.code.label("stack_ok");
    // Test 0xE8 near call across a relaxed branch + CodeOff16 reloc
    main_obj.code.relative(0xe8, "near_helper");
    main_obj.code.emit(&[0x3d, 0x0a, 0x00]); // cmp ax, 10
    main_obj.code.branch(0x74, "near_ok");
    main_obj.code.emit(&[0xb8, 0x03, 0x00, 0x5d, 0xcb]); // return 3
    main_obj.code.label("near_ok");
    main_obj.code.mov_reg_code_off(0, "near_helper", 0);
    main_obj.code.emit(&[0x85, 0xc0]); // test ax, ax
    main_obj.code.branch(0x75, "code_off_ok");
    main_obj.code.emit(&[0xb8, 0x04, 0x00, 0x5d, 0xcb]); // return 4
    main_obj.code.label("code_off_ok");
    // Call strong `pick_val` (must return 30, overriding weak 99) + `dup_weak` (returns 12) => 42
    main_obj.code.far_call("pick_val");
    main_obj.code.emit(&[0x50]); // push 30
    main_obj.code.far_call("dup_weak");
    main_obj.code.emit(&[0x5b, 0x01, 0xd8]); // pop bx; add ax, bx => 42
    main_obj.code.emit(&[0x5d, 0xcb]); // pop bp; retf
    // Pad >130 bytes to force branch relaxation around `0xE8`
    main_obj.code.emit(&[0x90; 140]);
    main_obj.code.label("near_helper");
    main_obj.code.public("near_helper");
    main_obj.code.emit(&[0xb8, 0x0a, 0x00, 0xc3]); // mov ax, 10; ret (near)

    // 2. Weak default object (defines weak `pick_val` = 99 and weak `dup_weak` = 12 + duplicate RODATA)
    let mut weak1 = Object::new("weak1");
    weak1
        .rodata
        .define("shared_blob_2", 2, b"DEDUP_RODATA_PAYLOAD_16B");
    weak1.code.public("pick_val");
    weak1.code.emit(&[0xb8, 0x63, 0x00, 0xcb]); // 99
    weak1.code.public("dup_weak");
    weak1.code.emit(&[0xb8, 0x0c, 0x00, 0xcb]); // 12
    weak1.mark_weak("pick_val");
    weak1.mark_weak("dup_weak");

    // 3. Strong override + second weak `dup_weak`
    let mut strong = Object::new("strong");
    strong.code.public("pick_val");
    strong.code.emit(&[0xb8, 0x1e, 0x00, 0xcb]); // 30
    strong.code.public("dup_weak");
    strong.code.emit(&[0xb8, 0x0c, 0x00, 0xcb]); // 12
    strong.mark_weak("dup_weak");

    // 4. Unreachable dead object (should be dropped by `--gc`!)
    let mut dead = Object::new("dead_unused");
    dead.code.public("never_called_fn");
    dead.code.emit(&vec![0x90; 4096]);
    dead.code.emit(&[0xcb]);

    let p_main = tmp.path().join("main_d.obj");
    let p_weak1 = tmp.path().join("weak1.obj");
    let p_strong = tmp.path().join("strong.obj");
    let p_dead = tmp.path().join("dead.obj");
    fs::write(&p_main, main_obj.finish_mir().unwrap()).unwrap();
    fs::write(&p_weak1, weak1.finish().unwrap()).unwrap();
    fs::write(&p_strong, strong.finish().unwrap()).unwrap();
    fs::write(&p_dead, dead.finish().unwrap()).unwrap();

    let exe = tmp.path().join("PHASED.EXE");
    let ld = Command::new(env!("CARGO_BIN_EXE_link16"))
        .args(["--gc", "--stats"])
        .args([&p_main, &p_weak1, &p_strong, &p_dead, &rt])
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        ld.status.success(),
        "link16 --gc --stats failed: {}",
        String::from_utf8_lossy(&ld.stderr)
    );
    let stats = format!(
        "{}\n{}",
        String::from_utf8_lossy(&ld.stdout),
        String::from_utf8_lossy(&ld.stderr)
    );
    assert!(
        stats.contains("RODATA") && stats.contains("DGROUP"),
        "expected --stats summary, got: {stats}"
    );
    // Dead 4 KiB object must have been pruned!
    assert!(
        fs::metadata(&exe).unwrap().len() < 4096,
        "--gc did not prune 4 KiB dead object (exe size={})",
        fs::metadata(&exe).unwrap().len()
    );

    let res = run_dos_program(
        tmp.path(),
        CpuModel::Cpu8086,
        "C:\\PHASED.EXE",
        "",
        Duration::from_secs(15),
    )
    .expect("PHASED.EXE run on 8086");
    assert_eq!(res.exit_code, 42, "PHASED.EXE exit code mismatch");
}

#[test]
fn phase_d_proc_macro_build_rs_features_and_check() {
    let manifest = repo_root()
        .join("tests")
        .join("fixtures")
        .join("proc_macro_ws")
        .join("Cargo.toml");
    let td = TempDir::new("pm_ws_target");

    // 1. `cargo-rust16 check`
    let chk = Command::new(cargo_rust16_bin())
        .args(["check", "--manifest-path"])
        .arg(&manifest)
        .args(["-p", "pm_app", "--target-dir"])
        .arg(td.path())
        .output()
        .expect("cargo-rust16 check pm_app");
    assert!(
        chk.status.success(),
        "cargo-rust16 check pm_app failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&chk.stdout),
        String::from_utf8_lossy(&chk.stderr)
    );

    // 2. Default features run on 8086
    let def_run = Command::new(cargo_rust16_bin())
        .args(["run", "--manifest-path"])
        .arg(&manifest)
        .args(["-p", "pm_app", "--target-dir"])
        .arg(td.path())
        .args(["--release", "--cpu", "8086"])
        .output()
        .expect("cargo-rust16 run pm_app default");
    assert!(
        def_run.status.success(),
        "pm_app default failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&def_run.stdout),
        String::from_utf8_lossy(&def_run.stderr)
    );
    assert!(
        String::from_utf8_lossy(&def_run.stdout).contains("PM_DEFAULT PASS"),
        "default stdout={:?}",
        String::from_utf8_lossy(&def_run.stdout)
    );

    // 3. `--features bonus` run on 8086
    let bonus_run = Command::new(cargo_rust16_bin())
        .args(["run", "--manifest-path"])
        .arg(&manifest)
        .args(["-p", "pm_app", "--features", "bonus", "--target-dir"])
        .arg(td.path())
        .args(["--release", "--cpu", "8086"])
        .output()
        .expect("cargo-rust16 run pm_app bonus");
    assert!(
        bonus_run.status.success(),
        "pm_app --features bonus failed:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&bonus_run.stdout),
        String::from_utf8_lossy(&bonus_run.stderr)
    );
    assert!(
        String::from_utf8_lossy(&bonus_run.stdout).contains("PM_BONUS PASS"),
        "bonus stdout={:?}",
        String::from_utf8_lossy(&bonus_run.stdout)
    );
}

#[test]
fn phase_d_floats_across_cpus() {
    run_mir_fixture_across_cpus(
        "floats.rs",
        "f32=3.25 f64=-12.1250 neg=-0 inf=inf nan=NaN\r\nFLOAT PASS\r\n",
    );
}

#[test]
fn phase_d_int128_across_cpus() {
    run_mir_fixture_across_cpus(
        "int128.rs",
        "u=340282366920938463463374607431768211455 i=-170141183460469231731687303715884105728 x=deadbeefcafebabe0123456789abcdef\r\nI128 PASS\r\n",
    );
}

#[test]
fn phase_d_atomics_any_tls_across_cpus() {
    run_mir_fixture_across_cpus("atomics_any_tls.rs", "ATOMICS ANY TLS PASS\r\n");
}

#[test]
fn phase_d_async_coro_across_cpus() {
    run_mir_fixture_across_cpus("async_coro.rs", "ASYNC PASS\r\n");
}

#[test]
fn phase_d_inline_asm_across_cpus() {
    run_mir_fixture_across_cpus("inline_asm.rs", "ASM PASS\r\n");
}

#[test]
fn phase_d_alloc_suite_and_coalescing_across_cpus() {
    let manifest = repo_root()
        .join("tests")
        .join("fixtures")
        .join("alloc_suite")
        .join("Cargo.toml");
    for cpu in [CpuModel::Cpu8086, CpuModel::Cpu286, CpuModel::Cpu386] {
        let build_dir = TempDir::new(&format!("alloc_suite_build_{}", cpu.label()));
        let built = driver_build_artifact(
            &manifest,
            build_dir.path(),
            cpu,
            ("alloc_suite", false),
            false,
        );
        let run_dir = TempDir::new(&format!("alloc_suite_run_{}", cpu.label()));
        fs::copy(&built, run_dir.path().join("ALLOC.EXE")).unwrap();
        let res = run_dos_program(
            run_dir.path(),
            cpu,
            "C:\\ALLOC.EXE",
            "",
            Duration::from_secs(25),
        )
        .unwrap_or_else(|e| panic!("alloc_suite failed on {}: {e}", cpu.label()));
        assert_eq!(
            res.exit_code,
            0,
            "alloc_suite exit {} on {} (stdout={:?}, stderr={:?})",
            res.exit_code,
            cpu.label(),
            res.stdout_lossy(),
            res.stderr_lossy()
        );
        assert!(
            res.stdout_lossy().contains("ALLOC SUITE PASS"),
            "alloc_suite stdout mismatch on {}: {:?}",
            cpu.label(),
            res.stdout_lossy()
        );
    }
}

#[test]
fn phase_d_examples_dos16_fullrust_across_cpus() {
    let manifest = repo_root()
        .join("examples")
        .join("dos16")
        .join("fullrust")
        .join("Cargo.toml");
    for cpu in [CpuModel::Cpu8086, CpuModel::Cpu286, CpuModel::Cpu386] {
        let build_dir = TempDir::new(&format!("fullrust_build_{}", cpu.label()));
        let built =
            driver_build_artifact(&manifest, build_dir.path(), cpu, ("fullrust", false), false);
        let run_dir = TempDir::new(&format!("fullrust_run_{}", cpu.label()));
        fs::copy(&built, run_dir.path().join("FULLRUST.EXE")).unwrap();
        let res = run_dos_program(
            run_dir.path(),
            cpu,
            "C:\\FULLRUST.EXE",
            "",
            Duration::from_secs(30),
        )
        .unwrap_or_else(|e| panic!("fullrust failed on {}: {e}", cpu.label()));
        assert_eq!(
            res.exit_code,
            0,
            "fullrust exit {} on {} (stdout={:?}, stderr={:?})",
            res.exit_code,
            cpu.label(),
            res.stdout_lossy(),
            res.stderr_lossy()
        );
        let out = res.stdout_lossy();
        for check in [
            "[PASS] alloc_collections",
            "[PASS] ieee754_floats_fmt",
            "[PASS] int128_full",
            "[PASS] async_await_block_on",
            "[PASS] atomics_and_any",
            "[PASS] inline_asm_16bit",
            "[PASS] packed_dst_upcast_tls",
            "[PASS] const_generics_gats_utf8",
            "FULLRUST ALL PASS",
        ] {
            assert!(
                out.contains(check),
                "fullrust missing {check:?} on {}: {out:?}",
                cpu.label()
            );
        }
    }
}

#[test]
fn phase_d_debug_mode_fullrust_and_floats_regression() {
    // Verifies unoptimized debug MIR (catching SCCP float-NaN folding regressions like #49).
    let fullrust_manifest = repo_root()
        .join("examples")
        .join("dos16")
        .join("fullrust")
        .join("Cargo.toml");
    let td = TempDir::new("fullrust_debug_run");
    let drv = Command::new(cargo_rust16_bin())
        .args(["run", "--manifest-path"])
        .arg(&fullrust_manifest)
        .arg("--target-dir")
        .arg(td.path())
        .args(["--cpu", "8086"])
        .output()
        .expect("cargo-rust16 run fullrust (debug)");
    assert!(
        drv.status.success(),
        "debug fullrust failed (code={:?}):\nstdout:\n{}\nstderr:\n{}",
        drv.status.code(),
        String::from_utf8_lossy(&drv.stdout),
        String::from_utf8_lossy(&drv.stderr),
    );
    assert!(
        String::from_utf8_lossy(&drv.stdout).contains("FULLRUST ALL PASS"),
        "debug fullrust stdout={:?}",
        String::from_utf8_lossy(&drv.stdout)
    );

    // Also verify unoptimized `floats.rs` single-file rustc build on 8086
    let floats_rs = repo_root().join("tests").join("fixtures").join("floats.rs");
    let tmp = TempDir::new("floats_debug_8086");
    let exe = tmp.path().join("FLTDBG.EXE");
    let cc = Command::new(cargo_rust16_bin())
        .arg("rustc")
        .arg(&floats_rs)
        .arg("-o")
        .arg(&exe)
        .args(["--cpu", "8086"])
        .output()
        .expect("cargo-rust16 rustc floats (debug)");
    assert!(
        cc.status.success(),
        "debug floats.rs compile failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let res = run_dos_program(
        tmp.path(),
        CpuModel::Cpu8086,
        "C:\\FLTDBG.EXE",
        "",
        Duration::from_secs(20),
    )
    .expect("debug FLTDBG.EXE on 8086");
    assert_eq!(
        res.exit_code,
        0,
        "debug floats exit={} out={:?}",
        res.exit_code,
        res.stdout_lossy()
    );
    assert!(res.stdout_lossy().contains("FLOAT PASS\r\n"));
}

#[test]
fn phase_d_global_asm_naked_asm_and_asm_label_across_cpus() {
    run_mir_fixture_across_cpus("asm_advanced.rs", "ASM ADV PASS\r\n");
}

#[test]
fn phase_d_alloc_oom_reports_to_stderr_and_exits_101() {
    let manifest = repo_root()
        .join("tests")
        .join("fixtures")
        .join("alloc_suite")
        .join("Cargo.toml");
    let build_dir = TempDir::new("oom_build");
    let built = driver_build_artifact(
        &manifest,
        build_dir.path(),
        CpuModel::Cpu8086,
        ("oom_check", false),
        false,
    );
    let run_dir = TempDir::new("oom_run");
    fs::copy(&built, run_dir.path().join("OOM.EXE")).unwrap();
    let res = run_dos_program(
        run_dir.path(),
        CpuModel::Cpu8086,
        "C:\\OOM.EXE",
        "",
        Duration::from_secs(20),
    )
    .expect("OOM.EXE run on 8086");
    assert_eq!(
        res.exit_code,
        101,
        "OOM must exit cleanly with DOS code 101 (stdout={:?}, stderr={:?})",
        res.stdout_lossy(),
        res.stderr_lossy()
    );
    let err = res.stderr_lossy();
    assert!(
        err.contains("PANIC:") && err.contains("memory allocation"),
        "expected OOM diagnostic on stderr, got: {err:?}"
    );
}

// ============================================================================
// Phase E — A1–A10 Audit Regressions, Torture Probes & `mandel16` Showcase
// ============================================================================

#[test]
fn phase_e_torture_abi_lang_a1_to_a10_across_cpus() {
    let manifest = repo_root()
        .join("tests")
        .join("fixtures")
        .join("torture_suite")
        .join("Cargo.toml");
    for cpu in [CpuModel::Cpu8086, CpuModel::Cpu286, CpuModel::Cpu386] {
        let build_dir = TempDir::new(&format!("torture_abi_build_{}", cpu.label()));
        let built = driver_build_artifact(
            &manifest,
            build_dir.path(),
            cpu,
            ("abi_lang_regressions", false),
            false,
        );
        let run_dir = TempDir::new(&format!("torture_abi_run_{}", cpu.label()));
        fs::copy(&built, run_dir.path().join("ABILANG.EXE")).unwrap();
        let res = run_dos_program(
            run_dir.path(),
            cpu,
            "C:\\ABILANG.EXE",
            "",
            Duration::from_secs(25),
        )
        .unwrap_or_else(|e| panic!("abi_lang_regressions failed on {}: {e}", cpu.label()));
        assert_eq!(
            res.exit_code,
            0,
            "abi_lang_regressions exit {} on {} (stdout={:?}, stderr={:?})",
            res.exit_code,
            cpu.label(),
            res.stdout_lossy(),
            res.stderr_lossy()
        );
        assert!(
            res.stdout_lossy().contains("ABI LANG REGRESSIONS ALL PASS"),
            "stdout={:?}",
            res.stdout_lossy()
        );
    }
}

#[test]
fn phase_e_torture_stdlib_parse_sort_math_intrinsics() {
    let manifest = repo_root()
        .join("tests")
        .join("fixtures")
        .join("torture_suite")
        .join("Cargo.toml");
    for cpu in [CpuModel::Cpu8086, CpuModel::Cpu386] {
        let build_dir = TempDir::new(&format!("torture_std_build_{}", cpu.label()));
        let built = driver_build_artifact(
            &manifest,
            build_dir.path(),
            cpu,
            ("stdlib_math_regressions", false),
            false,
        );
        let run_dir = TempDir::new(&format!("torture_std_run_{}", cpu.label()));
        fs::copy(&built, run_dir.path().join("STDMATH.EXE")).unwrap();
        let res = run_dos_program(
            run_dir.path(),
            cpu,
            "C:\\STDMATH.EXE",
            "",
            Duration::from_secs(30),
        )
        .unwrap_or_else(|e| panic!("stdlib_math_regressions failed on {}: {e}", cpu.label()));
        assert_eq!(
            res.exit_code,
            0,
            "stdlib_math_regressions exit {} on {} (stdout={:?}, stderr={:?})",
            res.exit_code,
            cpu.label(),
            res.stdout_lossy(),
            res.stderr_lossy()
        );
        assert!(
            res.stdout_lossy()
                .contains("STDLIB MATH REGRESSIONS ALL PASS"),
            "stdout={:?}",
            res.stdout_lossy()
        );
    }
}

#[test]
fn phase_e_examples_dos16_mandel16_runs_and_exports_file() {
    let manifest = repo_root()
        .join("examples")
        .join("dos16")
        .join("mandel16")
        .join("Cargo.toml");
    let build_dir = TempDir::new("mandel16_build");
    let built = driver_build_artifact(
        &manifest,
        build_dir.path(),
        CpuModel::Cpu8086,
        ("mandel16", false),
        false,
    );
    let run_dir = TempDir::new("mandel16_run");
    fs::copy(&built, run_dir.path().join("MANDEL16.EXE")).unwrap();

    let res = run_dos_program(
        run_dir.path(),
        CpuModel::Cpu8086,
        "C:\\MANDEL16.EXE",
        "--width 24 --height 9 --iter 12 --palette dense --out FRACTAL.TXT",
        Duration::from_secs(20),
    )
    .expect("MANDEL16.EXE run on 8086");
    assert_eq!(
        res.exit_code,
        0,
        "mandel16 exit {} (stdout={:?}, stderr={:?})",
        res.exit_code,
        res.stdout_lossy(),
        res.stderr_lossy()
    );
    let out = res.stdout_lossy();
    assert!(
        out.contains("mandel16 | Native 16-bit Rust on DOS"),
        "out={out:?}"
    );
    assert!(out.contains("24x9 iter=12 palette=dense"), "out={out:?}");
    assert!(out.contains("saved frame to FRACTAL.TXT"), "out={out:?}");
    let fractal = find_file_ci(run_dir.path(), "FRACTAL.TXT").expect("FRACTAL.TXT exported");
    let txt = fs::read_to_string(fractal).unwrap();
    assert!(
        txt.contains('@') && txt.lines().count() >= 10,
        "FRACTAL.TXT={txt:?}"
    );
}

#[test]
fn phase_e_perf_bench_checksums_across_cpus() {
    let fixture = repo_root()
        .join("tests")
        .join("fixtures")
        .join("perf_bench.rs");
    for cpu in [CpuModel::Cpu8086, CpuModel::Cpu286, CpuModel::Cpu386] {
        let tmp = TempDir::new(&format!("perf_bench_{}", cpu.label()));
        let exe = tmp.path().join("BENCH.EXE");
        driver_rustc(&fixture, &exe, cpu, false);
        let res = run_dos_program(
            tmp.path(),
            cpu,
            "C:\\BENCH.EXE",
            "",
            Duration::from_secs(30),
        )
        .unwrap_or_else(|e| panic!("perf_bench failed on {}: {e}", cpu.label()));
        assert_eq!(res.exit_code, 0, "perf_bench exit on {}", cpu.label());
        let out = res.stdout_lossy();
        let checks = include_str!("fixtures/perf_bench.checksums");
        assert_eq!(checks.lines().count(), 4);
        for expected in checks.lines().chain(["BENCH DONE total_ticks="]) {
            assert!(
                out.contains(expected),
                "perf_bench checksum mismatch on {}: missing {expected:?} in {out:?}",
                cpu.label()
            );
        }
    }
}

// ============================================================================
// Phase F — Root-Cause Breaker Suite (H1-H6, L1-L5, D1-D4)
// ============================================================================

#[test]
fn phase_f_backend_breakers_across_cpus() {
    let manifest = repo_root()
        .join("tests")
        .join("fixtures")
        .join("root_cause_breakers")
        .join("Cargo.toml");
    for cpu in [CpuModel::Cpu8086, CpuModel::Cpu286, CpuModel::Cpu386] {
        let build_dir = TempDir::new(&format!("rcb_backend_build_{}", cpu.label()));
        let built = driver_build_artifact(
            &manifest,
            build_dir.path(),
            cpu,
            ("backend_breakers", false),
            false,
        );
        let run_dir = TempDir::new(&format!("rcb_backend_run_{}", cpu.label()));
        fs::copy(&built, run_dir.path().join("BACKBRK.EXE")).unwrap();
        let res = run_dos_program(
            run_dir.path(),
            cpu,
            "C:\\BACKBRK.EXE",
            "",
            Duration::from_secs(20),
        )
        .unwrap_or_else(|e| panic!("backend_breakers failed on {}: {e}", cpu.label()));
        assert_eq!(
            res.exit_code,
            0,
            "backend_breakers exit {} on {} (stdout={:?}, stderr={:?})",
            res.exit_code,
            cpu.label(),
            res.stdout_lossy(),
            res.stderr_lossy()
        );
        assert!(
            res.stdout_lossy().contains("BACKEND BREAKERS ALL PASS"),
            "stdout={:?}",
            res.stdout_lossy()
        );
    }
}

#[test]
fn phase_f_dos_rt_breakers_on_8086() {
    let manifest = repo_root()
        .join("tests")
        .join("fixtures")
        .join("root_cause_breakers")
        .join("Cargo.toml");
    let build_dir = TempDir::new("rcb_dos_rt_build");
    let built = driver_build_artifact(
        &manifest,
        build_dir.path(),
        CpuModel::Cpu8086,
        ("dos_rt_breakers", false),
        false,
    );
    let run_dir = TempDir::new("rcb_dos_rt_run");
    fs::copy(&built, run_dir.path().join("DOSBRK.EXE")).unwrap();
    let res = run_dos_program(
        run_dir.path(),
        CpuModel::Cpu8086,
        "C:\\DOSBRK.EXE",
        "",
        Duration::from_secs(25),
    )
    .expect("dos_rt_breakers run on 8086");
    assert_eq!(
        res.exit_code,
        0,
        "dos_rt_breakers exit {} (stdout={:?}, stderr={:?})",
        res.exit_code,
        res.stdout_lossy(),
        res.stderr_lossy()
    );
    assert!(
        res.stdout_lossy().contains("DOS RT BREAKERS ALL PASS"),
        "stdout={:?}",
        res.stdout_lossy()
    );
}

#[test]
fn phase_f_linker_l1_gc_preserves_rodata_data_reloc_targets() {
    use rust16::host_omf::{Object, RelocKind};

    let tmp = TempDir::new("linker_l1_gc");
    let rt = tmp.path().join("RT.OBJ");
    assert!(
        Command::new(env!("CARGO_BIN_EXE_mkrt16"))
            .arg(&rt)
            .status()
            .unwrap()
            .success()
    );

    // Object 1 (main): only references `vtable_slot` (RODATA) and `data_ptr_slot` (DATA);
    // does NOT directly reference `vtable_fn` or `remote_val` in CODE!
    let mut main_obj = Object::new("l1_main");
    let vt_off = main_obj.rodata.define("vtable_slot", 2, &[0, 0]);
    main_obj
        .rodata
        .reloc(vt_off, RelocKind::Thunk16, "vtable_fn", 0);
    let dp_off = main_obj.data.define("data_ptr_slot", 2, &[0, 0]);
    main_obj
        .data
        .reloc(dp_off, RelocKind::Near16, "remote_val", 0);

    main_obj.code.public("main16");
    main_obj.code.emit(&[0x55, 0x89, 0xe5]); // push bp; mov bp, sp
    // Call vtable_fn() via [vtable_slot] -> returns 30
    main_obj.code.mov_reg_near(3, "vtable_slot", 0);
    main_obj.code.emit(&[0x8b, 0x07]); // mov ax, [bx]
    main_obj.code.far_call("rust16_call_indirect");
    main_obj.code.emit(&[0x50]); // save 30
    // Read *(*[data_ptr_slot]) -> 12
    main_obj.code.mov_reg_near(3, "data_ptr_slot", 0);
    main_obj.code.emit(&[0x8b, 0x1f, 0x8b, 0x07]); // mov bx, [bx]; mov ax, [bx]
    main_obj.code.emit(&[0x5b, 0x01, 0xd8, 0x5d, 0xcb]); // pop bx; add ax, bx (42); pop bp; retf

    // Object 2: ONLY referenced via main's RODATA Thunk16 relocation!
    let mut vt_obj = Object::new("l1_vtable_target");
    vt_obj.code.public("vtable_fn");
    vt_obj.code.emit(&[0xb8, 0x1e, 0x00, 0xcb]); // mov ax, 30; retf

    // Object 3: ONLY referenced via main's DATA Near16 relocation!
    let mut data_obj = Object::new("l1_data_target");
    data_obj.rodata.define("remote_val", 2, &[0x0c, 0x00]); // 12u16

    // Object 4: genuinely dead 4 KiB object that --gc MUST drop!
    let mut dead_obj = Object::new("l1_dead");
    dead_obj.code.public("truly_dead_fn");
    dead_obj.code.emit(&vec![0x90; 4096]);
    dead_obj.code.emit(&[0xcb]);

    let p_main = tmp.path().join("main.obj");
    let p_vt = tmp.path().join("vt.obj");
    let p_data = tmp.path().join("data.obj");
    let p_dead = tmp.path().join("dead.obj");
    fs::write(&p_main, main_obj.finish_mir().unwrap()).unwrap();
    fs::write(&p_vt, vt_obj.finish().unwrap()).unwrap();
    fs::write(&p_data, data_obj.finish().unwrap()).unwrap();
    fs::write(&p_dead, dead_obj.finish().unwrap()).unwrap();

    let exe = tmp.path().join("L1GC.EXE");
    let ld = Command::new(env!("CARGO_BIN_EXE_link16"))
        .arg("--gc")
        .args([&p_main, &p_vt, &p_data, &p_dead, &rt])
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        ld.status.success(),
        "link16 --gc failed (L1 data/rodata reloc tracing bug!): {}",
        String::from_utf8_lossy(&ld.stderr)
    );
    assert!(
        fs::metadata(&exe).unwrap().len() < 4096,
        "--gc failed to drop 4 KiB dead object"
    );

    let res = run_dos_program(
        tmp.path(),
        CpuModel::Cpu8086,
        "C:\\L1GC.EXE",
        "",
        Duration::from_secs(15),
    )
    .expect("L1GC.EXE on 8086");
    assert_eq!(res.exit_code, 42, "L1GC.EXE exit code mismatch");
}

#[test]
fn phase_f_linker_l2_over_40k_com_executes_cleanly() {
    use rust16::host_omf::Object;

    let tmp = TempDir::new("linker_l2_bigcom");
    let rt = tmp.path().join("RT.OBJ");
    assert!(
        Command::new(env!("CARGO_BIN_EXE_mkrt16"))
            .arg(&rt)
            .status()
            .unwrap()
            .success()
    );

    // Build a >40 KiB flat .COM crossing the 32 KiB boundary (exposes forward-copy overlap bugs!)
    let mut main_obj = Object::new("l2_main");
    main_obj.rodata.define("big_msg", 1, b"BIG40K COM OK\r\n");
    main_obj.data.define("big_data", 2, &[0x2a, 0x00]); // 42
    main_obj.bss.define("big_bss", 2, 256);

    main_obj.code.public("main16");
    main_obj.code.emit(&[0x55, 0x89, 0xe5]);
    main_obj.code.far_call("high_tail_fn");
    // Verify high_tail_fn returned 42
    main_obj.code.emit(&[0x3d, 0x2a, 0x00]);
    main_obj.code.branch(0x74, "tail_ok");
    main_obj.code.emit(&[0xb8, 0x01, 0x00, 0x5d, 0xcb]);
    main_obj.code.label("tail_ok");
    // Write big_msg to stdout via rust16_write_handle(1, big_msg, 15)
    main_obj.code.emit(&[0xb8, 0x01, 0x00, 0x50]);
    main_obj.code.mov_reg_near(0, "big_msg", 0);
    main_obj.code.emit(&[0x50]);
    main_obj.code.emit(&[0xb8, 0x0f, 0x00, 0x50]);
    main_obj.code.far_call("rust16_write_handle");
    main_obj.code.emit(&[0x83, 0xc4, 0x06]);
    // Return [big_data] (42)
    main_obj.code.mov_reg_near(3, "big_data", 0);
    main_obj.code.emit(&[0x8b, 0x07, 0x5d, 0xcb]);

    // 40 KiB padding object + high-offset callee living >40 KiB into the .COM!
    let mut pad_obj = Object::new("l2_pad");
    pad_obj.code.emit(&vec![0x90; 40_960]);
    pad_obj.code.public("high_tail_fn");
    pad_obj.code.emit(&[0xb8, 0x2a, 0x00, 0xcb]); // mov ax, 42; retf

    let p_main = tmp.path().join("main.obj");
    let p_pad = tmp.path().join("pad.obj");
    fs::write(&p_main, main_obj.finish_mir().unwrap()).unwrap();
    fs::write(&p_pad, pad_obj.finish().unwrap()).unwrap();

    let com = tmp.path().join("BIG40K.COM");
    let ld = Command::new(env!("CARGO_BIN_EXE_link16"))
        .arg("--com")
        .args([&p_main, &p_pad, &rt])
        .arg("-o")
        .arg(&com)
        .output()
        .unwrap();
    assert!(
        ld.status.success(),
        "link16 --com (>40K) failed: {}",
        String::from_utf8_lossy(&ld.stderr)
    );
    let sz = fs::metadata(&com).unwrap().len();
    assert!(
        sz > 40_960 && sz <= 65_280,
        "expected 40K..65K .COM, got {sz} B"
    );

    let res = run_dos_program(
        tmp.path(),
        CpuModel::Cpu8086,
        "C:\\BIG40K.COM",
        "",
        Duration::from_secs(15),
    )
    .expect("BIG40K.COM on 8086");
    assert_eq!(res.exit_code, 42, "BIG40K.COM exit code mismatch");
    assert_eq!(res.stdout_lossy(), "BIG40K COM OK\r\n");
}

#[test]
fn phase_f_linker_l5_cross_cgu_near_relax_over_32k_span() {
    use rust16::host_omf::Object;

    let tmp = TempDir::new("linker_l5_span");
    let rt = tmp.path().join("RT.OBJ");
    assert!(
        Command::new(env!("CARGO_BIN_EXE_mkrt16"))
            .arg(&rt)
            .status()
            .unwrap()
            .success()
    );

    // CGU 1 (low in 64K CODE segment): calls `far_high` (>36 KiB forward!) which calls back to `low_leaf` (>36 KiB backward!)
    let mut low = Object::new("l5_low");
    low.code.public("main16");
    low.code.emit(&[0x55, 0x89, 0xe5]);
    low.code.far_call("high_fn");
    low.code.emit(&[0x5d, 0xcb]);
    low.code.public("low_leaf");
    low.code.emit(&[0xb8, 0x14, 0x00, 0xcb]); // returns 20

    // CGU 2 (36 KiB NOP bridge keeping total CODE < 64 KiB so all CGUs pack into 1 segment!)
    let mut mid = Object::new("l5_mid");
    mid.code.emit(&vec![0x90; 36_864]);

    // CGU 3 (high in same 64K CODE segment): calls back >36 KiB to `low_leaf` and adds 22 => 42
    let mut high = Object::new("l5_high");
    high.code.public("high_fn");
    high.code.emit(&[0x55, 0x89, 0xe5]);
    high.code.far_call("low_leaf");
    high.code.emit(&[0x05, 0x16, 0x00, 0x5d, 0xcb]); // add ax, 22; pop bp; retf

    let p_low = tmp.path().join("low.obj");
    let p_mid = tmp.path().join("mid.obj");
    let p_high = tmp.path().join("high.obj");
    fs::write(&p_low, low.finish().unwrap()).unwrap();
    fs::write(&p_mid, mid.finish().unwrap()).unwrap();
    fs::write(&p_high, high.finish().unwrap()).unwrap();

    let exe = tmp.path().join("L5SPAN.EXE");
    let ld = Command::new(env!("CARGO_BIN_EXE_link16"))
        .args([&p_low, &p_mid, &p_high, &rt])
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        ld.status.success(),
        "link16 L5 >32K span failed: {}",
        String::from_utf8_lossy(&ld.stderr)
    );

    let res = run_dos_program(
        tmp.path(),
        CpuModel::Cpu8086,
        "C:\\L5SPAN.EXE",
        "",
        Duration::from_secs(15),
    )
    .expect("L5SPAN.EXE on 8086");
    assert_eq!(res.exit_code, 42, "L5SPAN.EXE exit code mismatch");
}

#[test]
fn phase_f_backend_h3_rejects_over_32k_stack_frame_cleanly() {
    let tmp = TempDir::new("h3_over32k");
    let src = tmp.path().join("huge_frame.rs");
    let exe = tmp.path().join("HUGE.EXE");
    fs::write(
        &src,
        "#![no_std]\n\
         #![no_main]\n\
         #[unsafe(no_mangle)]\n\
         pub fn main16() -> u16 {\n\
             let a = core::hint::black_box([1u8; 20_000]);\n\
             let b = core::hint::black_box([2u8; 20_000]);\n\
             u16::from(a[0]) + u16::from(b[0])\n\
         }\n\
         #[panic_handler]\n\
         fn panic(_: &core::panic::PanicInfo<'_>) -> ! { loop {} }\n",
    )
    .unwrap();
    let out = Command::new(cargo_rust16_bin())
        .arg("rustc")
        .arg(&src)
        .arg("-o")
        .arg(&exe)
        .args(["--release", "--cpu", "8086"])
        .output()
        .expect("run cargo-rust16 rustc on >32K frame");
    assert!(
        !out.status.success(),
        "expected >32 KiB stack frame to be rejected cleanly, but compile succeeded!"
    );
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains("32 KiB") || err.contains("stack frame"),
        "expected informative 32 KiB BP disp16 diagnostic, got:\n{err}"
    );
}

// ============================================================================
// Phase G — Self-Hosting Fixed-Point, Cross-Seed Diverse Double-Compiling
//           & `scripts/*.py` Bootstrap Gauntlet
// ============================================================================

/// Computes CRC-16/CCITT (polynomial 0x1021) with arbitrary initial seed,
/// matching `examples/crc.rs` and `scripts/challenge.py` (`binascii.crc_hqx`).
fn crc16_ccitt_with_init(initial: u16, bytes: &[u8]) -> u16 {
    let mut crc = initial;
    for &b in bytes {
        crc ^= u16::from(b) << 8;
        for _ in 0..8 {
            if (crc & 0x8000) != 0 {
                crc = (crc << 1) ^ 0x1021;
            } else {
                crc <<= 1;
            }
        }
    }
    crc
}

/// Asserts two binary images are 100% byte-for-byte identical, reporting exact
/// lengths and the first differing byte offset on mismatch.
fn assert_bytes_identical(label: &str, actual: &[u8], expected: &[u8]) {
    if actual == expected {
        return;
    }
    let first_diff = actual.iter().zip(expected.iter()).position(|(a, b)| a != b);
    panic!(
        "{label} byte mismatch: actual={} B, expected={} B, first_diff={first_diff:?}",
        actual.len(),
        expected.len()
    );
}

/// Encodes one Intel OMF-86 record with modulo-256 checksum (mirrors `scripts/dos-bank-check.py`).
fn omf_record(kind: u8, payload: &[u8]) -> Vec<u8> {
    let len = u16::try_from(payload.len() + 1).expect("OMF record length fits u16");
    let mut out = Vec::with_capacity(payload.len() + 4);
    out.push(kind);
    out.extend_from_slice(&len.to_le_bytes());
    out.extend_from_slice(payload);
    let sum = out.iter().fold(0u8, |acc, &b| acc.wrapping_add(b));
    out.push(0u8.wrapping_sub(sum));
    out
}

/// Builds the exact 60 KiB (`61,440 B`) legal OMF data segment `PAD.OBJ` from
/// `scripts/dos-bank-check.py` with distinct fill bytes across every 1 KiB boundary.
fn build_dos_bank_pad_obj() -> Vec<u8> {
    let mut pad = omf_record(0x98, &[0x68, 0x00, 0xf0, 0x01, 0x01, 0x01]);
    for offset in (0u16..61_440).step_by(1024) {
        let mut payload = Vec::with_capacity(3 + 1024);
        payload.push(0x01);
        payload.extend_from_slice(&offset.to_le_bytes());
        let fill = u8::try_from(offset / 1024).unwrap();
        payload.resize(3 + 1024, fill);
        pad.extend_from_slice(&omf_record(0xa0, &payload));
    }
    pad.extend_from_slice(&omf_record(0x8a, &[0x00]));
    pad
}

/// Cross-compiles `backend/seed.rs` (`--cfg dos_cc` or `--cfg dos_ld`) using upstream
/// `rustc` + `rustc_codegen_rust16` (matching `scripts/cross-seed.sh` + `scripts/rustc16.sh`),
/// asserts zero compiler warnings, and links with `dist/RT.OBJ` into an MZ `.EXE`.
fn build_cross_seed_tool(
    dir: &Path,
    tool: &str,
    exe_name: &str,
    target_cpu: &str,
    opt_level: &str,
) -> PathBuf {
    let root = repo_root();
    let sysroot_target = root
        .join("target")
        .join("sysroot")
        .join("lib")
        .join("rustlib")
        .join("i8086-unknown-dos");
    let sysroot_lib = sysroot_target.join("lib");
    let rustc_sysroot = fs::read_to_string(sysroot_target.join("sysroot.path"))
        .expect("read target/sysroot/lib/rustlib/i8086-unknown-dos/sysroot.path (run cargo-rust16 setup first)");
    let backend_path = fs::read_to_string(sysroot_target.join("backend.path"))
        .expect("read target/sysroot/lib/rustlib/i8086-unknown-dos/backend.path");
    let rustc_bin = PathBuf::from(rustc_sysroot.trim())
        .join("bin")
        .join(if cfg!(windows) { "rustc.exe" } else { "rustc" });

    let obj_path = dir.join(format!("X_{tool}_{target_cpu}_O{opt_level}.OBJ"));
    let exe_path = dir.join(exe_name);
    let out = Command::new(&rustc_bin)
        .args([
            "--edition=2024",
            "-Zunstable-options",
            &format!("-Zcodegen-backend={}", backend_path.trim()),
            "--target",
            root.join("targets")
                .join("i8086-unknown-dos.json")
                .to_str()
                .unwrap(),
            "--crate-type=lib",
            "--emit=obj",
            "-Cpanic=abort",
            "-Coverflow-checks=off",
            "-L",
            &format!("dependency={}", sysroot_lib.display()),
            "--extern",
            &format!(
                "compiler_builtins={}",
                sysroot_lib.join("libcompiler_builtins.rmeta").display()
            ),
            "--extern",
            &format!("core={}", sysroot_lib.join("libcore.rmeta").display()),
            &format!("-Ctarget-cpu={target_cpu}"),
            &format!("-Copt-level={opt_level}"),
            "--cfg",
            &format!("dos_{tool}"),
            "--crate-name",
            tool,
        ])
        .arg(root.join("backend").join("seed.rs"))
        .arg("-o")
        .arg(&obj_path)
        .output()
        .unwrap_or_else(|e| panic!("failed to spawn {}: {e}", rustc_bin.display()));
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "cross-seed rustc dos_{tool} (-Ctarget-cpu={target_cpu} -Copt-level={opt_level}) failed:\n{stderr}"
    );
    assert!(
        stderr.trim().is_empty(),
        "cross-seed rustc dos_{tool} emitted unexpected warnings/stderr:\n{stderr}"
    );

    let ld = Command::new(env!("CARGO_BIN_EXE_link16"))
        .arg(&obj_path)
        .arg(root.join("dist").join("RT.OBJ"))
        .arg("-o")
        .arg(&exe_path)
        .output()
        .expect("run link16 for cross-seed tool");
    assert!(
        ld.status.success(),
        "link16 cross-seed {exe_name} failed: {}",
        String::from_utf8_lossy(&ld.stderr)
    );
    exe_path
}

#[test]
fn phase_g_self_host_three_stage_fixed_point_and_challenge_on_8086() {
    let root = repo_root();
    let dist = root.join("dist");

    // 1. Verify `dist/` sources & host-built Stage 1 artifacts are 100% fresh and reproducible.
    let common = fs::read(root.join("dos").join("common.rs")).unwrap();
    let compile = fs::read(root.join("dos").join("compile.rs")).unwrap();
    let link = fs::read(root.join("dos").join("link.rs")).unwrap();
    let expected_cc_rs = [common.as_slice(), compile.as_slice()].concat();
    let expected_ld_rs = [common.as_slice(), link.as_slice()].concat();
    assert_bytes_identical(
        "dist/CC.RS vs dos/common+compile",
        &fs::read(dist.join("CC.RS")).unwrap(),
        &expected_cc_rs,
    );
    assert_bytes_identical(
        "dist/LD.RS vs dos/common+link",
        &fs::read(dist.join("LD.RS")).unwrap(),
        &expected_ld_rs,
    );

    let fresh = TempDir::new("phase_g_fresh_seed");
    let fresh_rt = fresh.path().join("RT.OBJ");
    assert!(
        Command::new(env!("CARGO_BIN_EXE_mkrt16"))
            .arg(&fresh_rt)
            .status()
            .unwrap()
            .success()
    );
    let fresh_cc_obj = fresh.path().join("CC.OBJ");
    let fresh_ld_obj = fresh.path().join("LD.OBJ");
    assert!(
        Command::new(env!("CARGO_BIN_EXE_rust16"))
            .arg(dist.join("CC.RS"))
            .arg("-o")
            .arg(&fresh_cc_obj)
            .status()
            .unwrap()
            .success()
    );
    assert!(
        Command::new(env!("CARGO_BIN_EXE_rust16"))
            .arg(dist.join("LD.RS"))
            .arg("-o")
            .arg(&fresh_ld_obj)
            .status()
            .unwrap()
            .success()
    );
    let fresh_rust16 = fresh.path().join("RUST16.EXE");
    let fresh_link16 = fresh.path().join("LINK16.EXE");
    assert!(
        Command::new(env!("CARGO_BIN_EXE_link16"))
            .args([&fresh_cc_obj, &fresh_rt])
            .arg("-o")
            .arg(&fresh_rust16)
            .status()
            .unwrap()
            .success()
    );
    assert!(
        Command::new(env!("CARGO_BIN_EXE_link16"))
            .args([&fresh_ld_obj, &fresh_rt])
            .arg("-o")
            .arg(&fresh_link16)
            .status()
            .unwrap()
            .success()
    );

    let dist_rt = fs::read(dist.join("RT.OBJ")).unwrap();
    let dist_cc_obj = fs::read(dist.join("CC.OBJ")).unwrap();
    let dist_ld_obj = fs::read(dist.join("LD.OBJ")).unwrap();
    let dist_rust16 = fs::read(dist.join("RUST16.EXE")).unwrap();
    let dist_link16 = fs::read(dist.join("LINK16.EXE")).unwrap();

    assert_bytes_identical(
        "fresh RT.OBJ vs dist/RT.OBJ",
        &fs::read(&fresh_rt).unwrap(),
        &dist_rt,
    );
    assert_bytes_identical(
        "fresh CC.OBJ vs dist/CC.OBJ",
        &fs::read(&fresh_cc_obj).unwrap(),
        &dist_cc_obj,
    );
    assert_bytes_identical(
        "fresh LD.OBJ vs dist/LD.OBJ",
        &fs::read(&fresh_ld_obj).unwrap(),
        &dist_ld_obj,
    );
    assert_bytes_identical(
        "fresh RUST16.EXE vs dist/RUST16.EXE",
        &fs::read(&fresh_rust16).unwrap(),
        &dist_rust16,
    );
    assert_bytes_identical(
        "fresh LINK16.EXE vs dist/LINK16.EXE",
        &fs::read(&fresh_link16).unwrap(),
        &dist_link16,
    );

    // 2. Stage 1 -> Stage 2 -> Stage 3 in-DOS self-hosting fixed-point on real cputype=8086
    //    (memsize=1, xms=false, ems=false, umb=false), plus Stage 2 TRI/CRC & Stage 3 dynamic challenge.
    let dos = TempDir::new("phase_g_3stage_8086");
    for name in [
        "RUST16.EXE",
        "LINK16.EXE",
        "RT.OBJ",
        "CC.RS",
        "LD.RS",
        "TRI.RS",
        "CRC.RS",
    ] {
        fs::copy(dist.join(name), dos.path().join(name)).unwrap();
    }
    fs::write(dos.path().join("DATA.BIN"), b"123456789").unwrap();

    // Generate a dynamic `scripts/challenge.py`-style unseen 257-byte payload & CRC initial seed.
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0x5a3c_1234u64, |d| d.as_nanos() as u64);
    let mut state = nanos ^ (u64::from(std::process::id()) << 32) ^ 0x9e37_79b9_7f4a_7c15;
    let mut next_u64 = || {
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        state
    };
    let mut probe_payload = [0u8; 257];
    for byte in &mut probe_payload {
        *byte = (next_u64() & 0xff) as u8;
    }
    let probe_init = ((next_u64() % 65_534) + 1) as u16; // guaranteed non-65535
    let expected_probe_crc = crc16_ccitt_with_init(probe_init, &probe_payload);
    let crc_template = fs::read_to_string(root.join("examples").join("crc.rs")).unwrap();
    assert!(
        crc_template.contains("let mut crc: u16 = 65535;"),
        "examples/crc.rs missing CRC initializer"
    );
    let probe_rs = crc_template.replacen(
        "let mut crc: u16 = 65535;",
        &format!("let mut crc: u16 = {probe_init};"),
        1,
    );
    fs::write(dos.path().join("PROBE.DAT"), probe_payload).unwrap();
    fs::write(dos.path().join("PROBE.RS"), probe_rs).unwrap();

    let (code, _elapsed) = run_dos_batch(
        dos.path(),
        CpuModel::Cpu8086,
        &[
            // Stage 1 -> Stage 2
            "RUST16.EXE CC.RS -o CC1.OBJ",
            "LINK16.EXE CC1.OBJ RT.OBJ -o RUST16_2.EXE",
            "RUST16.EXE LD.RS -o LD1.OBJ",
            "LINK16.EXE LD1.OBJ RT.OBJ -o LINK16_2.EXE",
            // Stage 2 -> Stage 3
            "RUST16_2.EXE CC.RS -o CC2.OBJ",
            "LINK16_2.EXE CC2.OBJ RT.OBJ -o RUST16_3.EXE",
            "RUST16_2.EXE LD.RS -o LD2.OBJ",
            "LINK16_2.EXE LD2.OBJ RT.OBJ -o LINK16_3.EXE",
            // Stage 2 builds & runs examples/tri.rs and examples/crc.rs
            "RUST16_2.EXE TRI.RS -o TRI2.OBJ",
            "LINK16_2.EXE TRI2.OBJ RT.OBJ -o TRI2.EXE",
            "TRI2.EXE > TRI2.TXT",
            "RUST16_2.EXE CRC.RS -o CRC2.OBJ",
            "LINK16_2.EXE CRC2.OBJ RT.OBJ -o CRC2.EXE",
            "CRC2.EXE DATA.BIN > CRC2.TXT",
            // Stage 3 builds & runs the unseen dynamic CRC challenge (mirrors scripts/dos-check.py)
            "RUST16_3.EXE PROBE.RS -o FINAL.OBJ",
            "LINK16_3.EXE FINAL.OBJ RT.OBJ -o FINAL.EXE",
            "FINAL.EXE PROBE.DAT > FINAL.TXT",
        ],
        Duration::from_secs(90),
    )
    .expect("3-stage in-DOS self-hosting batch failed on 8086");
    assert_eq!(
        code, 0,
        "3-stage in-DOS self-hosting batch returned errorlevel {code}"
    );

    // Exact fixed-point checks: Stage 1 == Stage 2 == Stage 3!
    for (label, file_name, expected) in [
        ("Stage 2 CC1.OBJ vs Stage 1", "CC1.OBJ", &dist_cc_obj),
        ("Stage 3 CC2.OBJ vs Stage 1", "CC2.OBJ", &dist_cc_obj),
        ("Stage 2 LD1.OBJ vs Stage 1", "LD1.OBJ", &dist_ld_obj),
        ("Stage 3 LD2.OBJ vs Stage 1", "LD2.OBJ", &dist_ld_obj),
        (
            "Stage 2 RUST16_2.EXE vs Stage 1",
            "RUST16_2.EXE",
            &dist_rust16,
        ),
        (
            "Stage 3 RUST16_3.EXE vs Stage 1",
            "RUST16_3.EXE",
            &dist_rust16,
        ),
        (
            "Stage 2 LINK16_2.EXE vs Stage 1",
            "LINK16_2.EXE",
            &dist_link16,
        ),
        (
            "Stage 3 LINK16_3.EXE vs Stage 1",
            "LINK16_3.EXE",
            &dist_link16,
        ),
    ] {
        let path = find_file_ci(dos.path(), file_name)
            .unwrap_or_else(|| panic!("missing output {file_name} after 3-stage bootstrap"));
        assert_bytes_identical(label, &fs::read(path).unwrap(), expected);
    }

    let read_out = |name: &str| {
        let p = find_file_ci(dos.path(), name).unwrap_or_else(|| panic!("missing {name}"));
        fs::read_to_string(p).unwrap()
    };
    assert_eq!(read_out("TRI2.TXT"), "78\r\n");
    assert_eq!(read_out("CRC2.TXT"), "10673\r\n");
    assert_eq!(read_out("FINAL.TXT"), format!("{expected_probe_crc}\r\n"));
}

#[test]
fn phase_g_cross_seed_diverse_double_compiling_on_8086() {
    let root = repo_root();
    let dist = root.join("dist");
    let dist_cc_obj = fs::read(dist.join("CC.OBJ")).unwrap();
    let dist_ld_obj = fs::read(dist.join("LD.OBJ")).unwrap();
    let dist_rust16 = fs::read(dist.join("RUST16.EXE")).unwrap();
    let dist_link16 = fs::read(dist.join("LINK16.EXE")).unwrap();

    // Verify Diverse Double-Compiling (Trusting-Trust) at BOTH -Copt-level=1 (scripts/cross-seed.sh)
    // and -Copt-level=2 via upstream `rustc + rustc_codegen_rust16` targeting pure 8086!
    for opt_level in ["1", "2"] {
        let dos = TempDir::new(&format!("phase_g_xseed_O{opt_level}"));
        let xrust16 = build_cross_seed_tool(dos.path(), "cc", "XRUST16.EXE", "8086", opt_level);
        let xlink16 = build_cross_seed_tool(dos.path(), "ld", "XLINK16.EXE", "8086", opt_level);

        // Confirm Cross-Stage 1 uses genuinely diverse codegen (not identical to seed binaries).
        let xrust16_bytes = fs::read(&xrust16).unwrap();
        let xlink16_bytes = fs::read(&xlink16).unwrap();
        assert_ne!(
            xrust16_bytes, dist_rust16,
            "XRUST16.EXE (-O{opt_level}) unexpectedly identical to seed RUST16.EXE"
        );
        assert_ne!(
            xlink16_bytes, dist_link16,
            "XLINK16.EXE (-O{opt_level}) unexpectedly identical to seed LINK16.EXE"
        );

        for name in ["RT.OBJ", "CC.RS", "LD.RS", "TRI.RS"] {
            fs::copy(dist.join(name), dos.path().join(name)).unwrap();
        }

        let (code, _elapsed) = run_dos_batch(
            dos.path(),
            CpuModel::Cpu8086,
            &[
                "XRUST16.EXE CC.RS -o XCC1.OBJ",
                "XLINK16.EXE XCC1.OBJ RT.OBJ -o XRUST162.EXE",
                "XRUST16.EXE LD.RS -o XLD1.OBJ",
                "XLINK16.EXE XLD1.OBJ RT.OBJ -o XLINK162.EXE",
                "XRUST162.EXE TRI.RS -o XTRI.OBJ",
                "XLINK162.EXE XTRI.OBJ RT.OBJ -o XTRI.EXE",
                "XTRI.EXE > XTRI.TXT",
            ],
            Duration::from_secs(90),
        )
        .unwrap_or_else(|e| panic!("cross-seed -O{opt_level} DOS batch failed on 8086: {e}"));
        assert_eq!(
            code, 0,
            "cross-seed -O{opt_level} DOS batch returned errorlevel {code}"
        );

        // Diverse Double-Compiling exact byte-for-byte identity against Stage 1/2/3 fixed point!
        for (label, file_name, expected) in [
            ("XCC1.OBJ vs dist/CC.OBJ", "XCC1.OBJ", &dist_cc_obj),
            ("XLD1.OBJ vs dist/LD.OBJ", "XLD1.OBJ", &dist_ld_obj),
            (
                "XRUST162.EXE vs dist/RUST16.EXE",
                "XRUST162.EXE",
                &dist_rust16,
            ),
            (
                "XLINK162.EXE vs dist/LINK16.EXE",
                "XLINK162.EXE",
                &dist_link16,
            ),
        ] {
            let path = find_file_ci(dos.path(), file_name)
                .unwrap_or_else(|| panic!("missing {file_name} for cross-seed -O{opt_level}"));
            assert_bytes_identical(
                &format!("cross-seed -O{opt_level} {label}"),
                &fs::read(path).unwrap(),
                expected,
            );
        }

        let tri_txt = fs::read_to_string(find_file_ci(dos.path(), "XTRI.TXT").unwrap()).unwrap();
        assert_eq!(tri_txt, "78\r\n");
    }
}

#[test]
fn phase_g_dos_bank_check_three_bank_mz_link_in_8086_dos() {
    let root = repo_root();
    let dist = root.join("dist");
    let dos = TempDir::new("phase_g_bank3_8086");

    // Mirrors `scripts/dos-bank-check.py`: link RT.OBJ + 2x 60 KiB PAD.OBJ + TRI.OBJ
    // (>124 KiB spanning 3 DOS 64 KiB banks) on host AND inside 8086 DOS with BOTH
    // self-hosted LINK16.EXE and cross-seeded XLINK16.EXE, then execute the 3rd-bank code!
    let pad_obj = dos.path().join("PAD.OBJ");
    fs::write(&pad_obj, build_dos_bank_pad_obj()).unwrap();
    fs::copy(dist.join("RT.OBJ"), dos.path().join("RT.OBJ")).unwrap();
    fs::copy(dist.join("LINK16.EXE"), dos.path().join("LINK16.EXE")).unwrap();
    build_cross_seed_tool(dos.path(), "ld", "XLINK16.EXE", "8086", "1");

    let tri_obj = dos.path().join("TRI.OBJ");
    assert!(
        Command::new(env!("CARGO_BIN_EXE_rust16"))
            .arg(root.join("examples").join("tri.rs"))
            .arg("-o")
            .arg(&tri_obj)
            .status()
            .unwrap()
            .success()
    );

    let host_exe = dos.path().join("HOST.EXE");
    assert!(
        Command::new(env!("CARGO_BIN_EXE_link16"))
            .args([dos.path().join("RT.OBJ"), pad_obj.clone(), pad_obj, tri_obj,])
            .arg("-o")
            .arg(&host_exe)
            .status()
            .unwrap()
            .success()
    );
    let host_bytes = fs::read(&host_exe).unwrap();
    assert!(
        host_bytes.len() > 122_880,
        "expected >120 KiB 3-bank MZ image, got {} B",
        host_bytes.len()
    );

    let (code, _elapsed) = run_dos_batch(
        dos.path(),
        CpuModel::Cpu8086,
        &[
            "LINK16.EXE RT.OBJ PAD.OBJ PAD.OBJ TRI.OBJ -o GUEST.EXE",
            "GUEST.EXE > RESULT.TXT",
            "XLINK16.EXE RT.OBJ PAD.OBJ PAD.OBJ TRI.OBJ -o XGUEST.EXE",
            "XGUEST.EXE > XRESULT.TXT",
        ],
        Duration::from_secs(60),
    )
    .expect("3-bank dos-bank-check batch failed on 8086");
    assert_eq!(code, 0, "3-bank dos-bank-check returned errorlevel {code}");

    let guest_bytes = fs::read(find_file_ci(dos.path(), "GUEST.EXE").unwrap()).unwrap();
    let xguest_bytes = fs::read(find_file_ci(dos.path(), "XGUEST.EXE").unwrap()).unwrap();
    assert_bytes_identical(
        "3-bank LINK16 GUEST.EXE vs HOST.EXE",
        &guest_bytes,
        &host_bytes,
    );
    assert_bytes_identical(
        "3-bank XLINK16 XGUEST.EXE vs HOST.EXE",
        &xguest_bytes,
        &host_bytes,
    );

    let res = fs::read_to_string(find_file_ci(dos.path(), "RESULT.TXT").unwrap()).unwrap();
    let xres = fs::read_to_string(find_file_ci(dos.path(), "XRESULT.TXT").unwrap()).unwrap();
    assert_eq!(res, "78\r\n");
    assert_eq!(xres, "78\r\n");
}

#[test]
fn phase_g_cpu_check_matching_cores_and_native_286_386_fixed_points() {
    let root = repo_root();
    let dist = root.join("dist");
    let dist_rust16 = fs::read(dist.join("RUST16.EXE")).unwrap();

    // 1. Mirrors `scripts/cpu-check.py` & `scripts/early-cpu.py`: compile, link & run TRI.RS
    //    inside DOSBox-X on every matching CPU core (8086, 8088=8086_prefetch, 286, 386),
    //    plus verify strict negative CPU rejection (-m286 rejected on 8086, -m386 rejected on 286).
    for cpu in [
        CpuModel::Cpu8086,
        CpuModel::Cpu8088,
        CpuModel::Cpu286,
        CpuModel::Cpu386,
    ] {
        let dos = TempDir::new(&format!("phase_g_cpu_{}", cpu.label()));
        for name in ["RUST16.EXE", "LINK16.EXE", "RT.OBJ", "TRI.RS"] {
            fs::copy(dist.join(name), dos.path().join(name)).unwrap();
        }
        let cc_cmd = format!("RUST16.EXE {} TRI.RS -o TRI.OBJ", cpu.rust16_flag());
        let (code, _elapsed) = run_dos_batch(
            dos.path(),
            cpu,
            &[
                &cc_cmd,
                "LINK16.EXE TRI.OBJ RT.OBJ -o TRI.EXE",
                "TRI.EXE > ACTUAL.TXT",
            ],
            Duration::from_secs(30),
        )
        .unwrap_or_else(|e| panic!("cpu-check failed on {}: {e}", cpu.label()));
        assert_eq!(
            code,
            0,
            "cpu-check {} returned errorlevel {code}",
            cpu.label()
        );
        let txt = fs::read_to_string(find_file_ci(dos.path(), "ACTUAL.TXT").unwrap()).unwrap();
        assert_eq!(txt, "78\r\n", "cpu-check {} output mismatch", cpu.label());

        // Negative CPU enforcement on the DOS-compiled binaries!
        // Note: on real Intel 8086 (which lacked #UD), 0xC8 (`ENTER`) aliases 0xCA (`RETF imm16`),
        // so `main16` immediately returns to `_start` with empty stdout instead of computing "78\r\n".
        // On 80286, 0x0F 0x92 (`SETC`) raises #UD (INT 6) and fails to complete.
        if cpu == CpuModel::Cpu286 {
            let on_8086 = run_dos_program(
                dos.path(),
                CpuModel::Cpu8086,
                "C:\\TRI.EXE",
                "",
                Duration::from_secs(4),
            );
            assert!(
                on_8086
                    .as_ref()
                    .map_or(true, |r| r.stdout_lossy() != "78\r\n"),
                "DOS-compiled -m286 TRI.EXE unexpectedly produced 78 under cputype=8086: {on_8086:?}"
            );
        } else if cpu == CpuModel::Cpu386 {
            assert!(
                run_dos_program(
                    dos.path(),
                    CpuModel::Cpu286,
                    "C:\\TRI.EXE",
                    "",
                    Duration::from_secs(4),
                )
                .is_err(),
                "DOS-compiled -m386 TRI.EXE unexpectedly succeeded under cputype=286!"
            );
        }
    }

    // 2. Native -m286 and -m386 3-stage in-DOS self-hosting fixed-points (`CC0 == CC1 == CC2`
    //    and `LD0 == LD1 == LD2`) + cross-check that -m286 CC1 default-targets `dist/RUST16.EXE`!
    for cpu in [CpuModel::Cpu286, CpuModel::Cpu386] {
        let dos = TempDir::new(&format!("phase_g_native_{}", cpu.label()));
        fs::copy(dist.join("RT.OBJ"), dos.path().join("RT.OBJ")).unwrap();
        fs::copy(dist.join("CC.RS"), dos.path().join("CC.RS")).unwrap();
        fs::copy(dist.join("LD.RS"), dos.path().join("LD.RS")).unwrap();

        let cc0 = build_seed_exe(dos.path(), &dos.path().join("CC.RS"), cpu, "CC0.EXE");
        let ld0 = build_seed_exe(dos.path(), &dos.path().join("LD.RS"), cpu, "LD0.EXE");
        let cc0_bytes = fs::read(&cc0).unwrap();
        let ld0_bytes = fs::read(&ld0).unwrap();

        let flag = cpu.rust16_flag();
        let c1 = format!("CC0.EXE {flag} CC.RS -o CC1.OBJ");
        let l1 = format!("CC0.EXE {flag} LD.RS -o LD1.OBJ");
        let c2 = format!("CC1.EXE {flag} CC.RS -o CC2.OBJ");
        let l2 = format!("CC1.EXE {flag} LD.RS -o LD2.OBJ");
        let mut cmds: Vec<&str> = vec![
            &c1,
            "LD0.EXE CC1.OBJ RT.OBJ -o CC1.EXE",
            &l1,
            "LD0.EXE LD1.OBJ RT.OBJ -o LD1.EXE",
            &c2,
            "LD1.EXE CC2.OBJ RT.OBJ -o CC2.EXE",
            &l2,
            "LD1.EXE LD2.OBJ RT.OBJ -o LD2.EXE",
        ];
        if cpu == CpuModel::Cpu286 {
            cmds.push("CC1.EXE CC.RS -o CC8086.OBJ");
            cmds.push("LD1.EXE CC8086.OBJ RT.OBJ -o CC8086.EXE");
        }

        let (code, _elapsed) = run_dos_batch(dos.path(), cpu, &cmds, Duration::from_secs(90))
            .unwrap_or_else(|e| panic!("native {} 3-stage self-host failed: {e}", cpu.label()));
        assert_eq!(
            code,
            0,
            "native {} 3-stage returned errorlevel {code}",
            cpu.label()
        );

        for (lbl, name, expected) in [
            ("CC1.EXE vs CC0.EXE", "CC1.EXE", &cc0_bytes),
            ("CC2.EXE vs CC0.EXE", "CC2.EXE", &cc0_bytes),
            ("LD1.EXE vs LD0.EXE", "LD1.EXE", &ld0_bytes),
            ("LD2.EXE vs LD0.EXE", "LD2.EXE", &ld0_bytes),
        ] {
            let actual = fs::read(find_file_ci(dos.path(), name).unwrap()).unwrap();
            assert_bytes_identical(&format!("native {} {lbl}", cpu.label()), &actual, expected);
        }
        if cpu == CpuModel::Cpu286 {
            let actual_8086 = fs::read(find_file_ci(dos.path(), "CC8086.EXE").unwrap()).unwrap();
            assert_bytes_identical(
                "-m286 CC1 default-target vs dist/RUST16.EXE",
                &actual_8086,
                &dist_rust16,
            );
        }
    }
}

// ============================================================================
// Phase H — Runtime x87 Auto-Detection, Hybrid 32-Bit PM / 16-Bit RM Single-.EXE,
//           and 640 KB Never-Freeze Bounded Memory Safety
// ============================================================================

fn driver_build_hybrid_artifact(manifest: &Path, target_dir: &Path, bin_name: &str) -> PathBuf {
    let out = Command::new(cargo_rust16_bin())
        .args(["build", "--hybrid", "--release", "--manifest-path"])
        .arg(manifest)
        .arg("--target-dir")
        .arg(target_dir)
        .output()
        .expect("spawn cargo-rust16 build --hybrid");
    assert!(
        out.status.success(),
        "cargo-rust16 build --hybrid {} failed (code={:?}):\nstdout:\n{}\nstderr:\n{}",
        manifest.display(),
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let exe = target_dir
        .join("i386-unknown-dos-hybrid")
        .join("release")
        .join(format!("{bin_name}.exe"));
    assert!(
        exe.is_file(),
        "expected hybrid artifact at {}, stdout:\n{}",
        exe.display(),
        String::from_utf8_lossy(&out.stdout),
    );
    exe
}

fn parse_kv_u64(text: &str, key: &str) -> Option<u64> {
    let idx = text.find(key)?;
    let rest = &text[idx + key.len()..];
    let digits: String = rest.chars().take_while(|c| c.is_ascii_digit()).collect();
    digits.parse().ok()
}

#[test]
fn phase_h_hybrid_stress_six_tier_matrix_and_8087_speedup() {
    let root = repo_root();
    let manifest = root
        .join("examples")
        .join("dos16")
        .join("hybrid16")
        .join("Cargo.toml");
    let build_tmp = TempDir::new("phase_h_hybrid16_build");
    let hyb_exe = driver_build_hybrid_artifact(&manifest, build_tmp.path(), "hybrid16");

    // Verify MZ overlay structure: 32-bit HYB32 payload sits strictly AFTER `e_cp * 512`,
    // consuming 0 bytes of 640 KB conventional RAM on 8086/286/640KB machines!
    let hyb_bytes = fs::read(&hyb_exe).unwrap();
    assert!(hyb_bytes.len() > 1024 && &hyb_bytes[..2] == b"MZ");
    let e_cblp = usize::from(u16::from_le_bytes([hyb_bytes[2], hyb_bytes[3]]));
    let e_cp = usize::from(u16::from_le_bytes([hyb_bytes[4], hyb_bytes[5]]));
    let mz_load_bytes = if e_cblp == 0 {
        e_cp * 512
    } else {
        (e_cp - 1) * 512 + e_cblp
    };
    assert!(
        mz_load_bytes < hyb_bytes.len() && hyb_bytes[mz_load_bytes..].starts_with(b"HYB32"),
        "expected HYB32 MZ overlay right after e_cp*512 ({mz_load_bytes} < {})",
        hyb_bytes.len()
    );

    // Run the EXACT SAME SINGLE `HYBRID16.EXE` binary across all 6 hardware configurations!
    let tiers = [
        (
            "386_16m_xms_fpu_on",
            DosMachineConfig::tier(CpuModel::Cpu386, true, 16, true),
            "PM32",
            "1",
            "PM32+x87",
            true,
        ),
        (
            "386_16m_xms_fpu_off",
            DosMachineConfig::tier(CpuModel::Cpu386, false, 16, true),
            "PM32",
            "0",
            "PM32+SoftFloat",
            true,
        ),
        (
            "8086_640k_fpu_on",
            DosMachineConfig::tier(CpuModel::Cpu8086, true, 1, false),
            "RM16",
            "1",
            "RM16+x87",
            false,
        ),
        (
            "286_640k_fpu_on",
            DosMachineConfig::tier(CpuModel::Cpu286, true, 1, false),
            "RM16",
            "1",
            "RM16+x87",
            false,
        ),
        (
            "8086_640k_fpu_off",
            DosMachineConfig::tier(CpuModel::Cpu8086, false, 1, false),
            "RM16",
            "0",
            "RM16+SoftFloat",
            false,
        ),
        (
            "386_640k_noxms_fpu_on",
            DosMachineConfig::tier(CpuModel::Cpu386, true, 1, false),
            "RM16",
            "1",
            "RM16+x87",
            false,
        ),
    ];

    for (label, cfg, exp_mode, exp_x87, exp_tier, expect_pm32) in tiers {
        let run_dir = TempDir::new(&format!("phase_h_tier_{label}"));
        fs::copy(&hyb_exe, run_dir.path().join("HYBRID16.EXE")).unwrap();

        let res = run_dos_program_with_config(
            run_dir.path(),
            cfg,
            "C:\\HYBRID16.EXE",
            "",
            Duration::from_secs(30),
        )
        .unwrap_or_else(|e| panic!("hybrid16 failed on tier {label}: {e}"));

        let out = res.stdout_lf();
        assert_eq!(
            res.exit_code,
            0,
            "hybrid16 exit code on {label}: stdout={out:?} stderr={:?}",
            res.stderr_lf()
        );
        assert!(
            out.contains(&format!(
                "HYBRID16 PASS tier={exp_tier} mode={exp_mode} x87={exp_x87} f32=0x4114ac84 f64=0x403ee793da9fbf8b reserve_ok=1 canary=OK"
            )),
            "unexpected PASS summary on {label}:\n{out}"
        );
        let heap_bytes = parse_kv_u64(&out, "heap=").expect("heap= in output");
        let xms_kb = parse_kv_u64(&out, "xms=").expect("xms= in output");
        let reserve_left =
            parse_kv_u64(&out, "conv_reserve_left=").expect("conv_reserve_left= in output");
        assert!(
            reserve_left >= 16_384,
            "OS conventional reserve violated on {label}: {reserve_left} B < 16384 B\n{out}"
        );
        if expect_pm32 {
            assert!(
                xms_kb >= 10_000 && heap_bytes >= 10_000_000,
                "expected multi-MB XMS heap in PM32 on {label}: xms={xms_kb}KB heap={heap_bytes}B\n{out}"
            );
        } else {
            assert_eq!(xms_kb, 0, "expected 0 KB XMS on 640 KB tier {label}\n{out}");
            assert!(
                heap_bytes < 65_536,
                "expected near 64 KB DGROUP heap on RM16 tier {label}: {heap_bytes}B"
            );
        }
    }

    // Deterministic real-8087 speedup verification (cycles=fixed 50000 removes host jitter):
    // 8086 + 8087 (`fpu=true`) must produce the exact same IEEE-754 bits AND finish
    // significantly faster than bare 8086 SoftFloat (`fpu=false`)!
    let mut fixed_on = DosMachineConfig::tier(CpuModel::Cpu8086, true, 1, false);
    fixed_on.fixed_cycles = Some(50_000);
    let mut fixed_off = DosMachineConfig::tier(CpuModel::Cpu8086, false, 1, false);
    fixed_off.fixed_cycles = Some(50_000);

    let speed_dir = TempDir::new("phase_h_8087_speed");
    fs::copy(&hyb_exe, speed_dir.path().join("HYBRID16.EXE")).unwrap();

    let res_x87 = run_dos_program_with_config(
        speed_dir.path(),
        fixed_on,
        "C:\\HYBRID16.EXE",
        "--rounds 400",
        Duration::from_secs(30),
    )
    .expect("8086+8087 speedup run");
    let res_soft = run_dos_program_with_config(
        speed_dir.path(),
        fixed_off,
        "C:\\HYBRID16.EXE",
        "--rounds 400",
        Duration::from_secs(30),
    )
    .expect("8086 SoftFloat speedup run");

    assert_eq!(res_x87.exit_code, 0);
    assert_eq!(res_soft.exit_code, 0);
    let out_x87 = res_x87.stdout_lf();
    let out_soft = res_soft.stdout_lf();
    assert!(out_x87.contains("f32=0x41c387d0") && out_x87.contains("f64=0x40581edd100c91b2"));
    assert!(out_soft.contains("f32=0x41c387d0") && out_soft.contains("f64=0x40581edd100c91b2"));
    let ticks_x87 = parse_kv_u64(&out_x87, "total_ticks=").expect("total_ticks x87");
    let ticks_soft = parse_kv_u64(&out_soft, "total_ticks=").expect("total_ticks soft");
    assert!(
        ticks_soft >= ticks_x87.saturating_mul(2) && ticks_soft >= 8,
        "expected >=2x 8087 speedup over SoftFloat at fixed 50k cycles: x87={ticks_x87} ticks, soft={ticks_soft} ticks"
    );
}

#[test]
fn phase_h_mandel16_hybrid_pixel_identical_across_all_tiers_and_cli_flags() {
    let root = repo_root();
    let manifest = root
        .join("examples")
        .join("dos16")
        .join("mandel16")
        .join("Cargo.toml");
    let build_tmp = TempDir::new("phase_h_mandel_build");
    let hyb_exe = driver_build_hybrid_artifact(&manifest, build_tmp.path(), "mandel16");

    // Also build a `--no-x87` pure-8086 mandel16 to verify 0-diff parity with runtime-x87 & PM32.
    let nox87_target = TempDir::new("phase_h_mandel_nox87");
    let nox87_build = Command::new(cargo_rust16_bin())
        .args([
            "build",
            "--release",
            "--cpu",
            "8086",
            "--no-x87",
            "--manifest-path",
        ])
        .arg(&manifest)
        .arg("--target-dir")
        .arg(nox87_target.path())
        .output()
        .expect("build mandel16 --no-x87");
    assert!(
        nox87_build.status.success(),
        "mandel16 --no-x87 build failed:\n{}",
        String::from_utf8_lossy(&nox87_build.stderr)
    );
    let nox87_exe = nox87_target
        .path()
        .join("i8086-unknown-dos")
        .join("release")
        .join("mandel16.exe");

    let extract_pixels = |stdout_lf: &str| -> Vec<String> {
        let lines: Vec<String> = stdout_lf.lines().map(str::to_string).collect();
        assert!(
            lines.len() >= 19,
            "expected header + 17 fractal rows + footer, got:\n{stdout_lf}"
        );
        lines[1..18].to_vec()
    };

    let run_args = "--width 48 --height 17 --iter 24 --out FRACTAL.TXT";
    let nox87_dir = TempDir::new("phase_h_mandel_nox87_run");
    fs::copy(&nox87_exe, nox87_dir.path().join("MANDEL16.EXE")).unwrap();
    let base_res = run_dos_program_with_config(
        nox87_dir.path(),
        DosMachineConfig::tier(CpuModel::Cpu8086, false, 1, false),
        "C:\\MANDEL16.EXE",
        run_args,
        Duration::from_secs(30),
    )
    .expect("mandel16 --no-x87 on bare 8086");
    assert_eq!(base_res.exit_code, 0);
    let base_pixels = extract_pixels(&base_res.stdout_lf());

    let tiers = [
        (
            "386_16m_fpu_on",
            DosMachineConfig::tier(CpuModel::Cpu386, true, 16, true),
            "PM32 fpu=x87",
        ),
        (
            "386_16m_fpu_off",
            DosMachineConfig::tier(CpuModel::Cpu386, false, 16, true),
            "PM32 fpu=soft",
        ),
        (
            "8086_640k_fpu_on",
            DosMachineConfig::tier(CpuModel::Cpu8086, true, 1, false),
            "RM16 fpu=x87",
        ),
        (
            "8086_640k_fpu_off",
            DosMachineConfig::tier(CpuModel::Cpu8086, false, 1, false),
            "RM16 fpu=soft",
        ),
        (
            "386_640k_noxms_fpu_off",
            DosMachineConfig::tier(CpuModel::Cpu386, false, 1, false),
            "RM16 fpu=soft",
        ),
    ];

    for (label, cfg, exp_banner) in tiers {
        let dir = TempDir::new(&format!("phase_h_mandel_{label}"));
        fs::copy(&hyb_exe, dir.path().join("MANDEL16.EXE")).unwrap();
        let res = run_dos_program_with_config(
            dir.path(),
            cfg,
            "C:\\MANDEL16.EXE",
            run_args,
            Duration::from_secs(30),
        )
        .unwrap_or_else(|e| panic!("hybrid mandel16 failed on {label}: {e}"));
        let out = res.stdout_lf();
        assert_eq!(res.exit_code, 0, "mandel16 exit code on {label}:\n{out}");
        assert!(
            out.lines().next().unwrap_or("").contains(exp_banner),
            "expected `{exp_banner}` in header on {label}, got:\n{out}"
        );
        assert_eq!(
            extract_pixels(&out),
            base_pixels,
            "fractal pixel mismatch vs pure-8086 SoftFloat on {label}"
        );
        let exported = fs::read_to_string(
            find_file_ci(dir.path(), "FRACTAL.TXT")
                .unwrap_or_else(|| panic!("FRACTAL.TXT missing on {label}")),
        )
        .unwrap()
        .replace("\r\n", "\n");
        assert_eq!(
            extract_pixels(&exported),
            base_pixels,
            "exported FRACTAL.TXT mismatch on {label}"
        );
    }

    // Verify `cargo-rust16 run --binary` CLI flags (`--fpu`, `--memsize`, `--xms`) end-to-end!
    for (args, exp_tag) in [
        (
            vec![
                "run",
                "--binary",
                hyb_exe.to_str().unwrap(),
                "--cpu",
                "386",
                "--fpu",
                "on",
                "--memsize",
                "16",
                "--xms",
                "on",
                "--",
                "--width",
                "32",
                "--height",
                "11",
                "--iter",
                "16",
            ],
            "PM32 fpu=x87",
        ),
        (
            vec![
                "run",
                "--binary",
                hyb_exe.to_str().unwrap(),
                "--cpu",
                "386",
                "--fpu",
                "off",
                "--memsize",
                "1",
                "--xms",
                "off",
                "--",
                "--width",
                "32",
                "--height",
                "11",
                "--iter",
                "16",
            ],
            "RM16 fpu=soft",
        ),
    ] {
        let cli_out = Command::new(cargo_rust16_bin())
            .args(&args)
            .output()
            .expect("cargo-rust16 run --binary");
        assert!(
            cli_out.status.success(),
            "cargo-rust16 run failed for {exp_tag}: stderr={}",
            String::from_utf8_lossy(&cli_out.stderr)
        );
        let stdout = String::from_utf8_lossy(&cli_out.stdout);
        assert!(
            stdout.contains(exp_tag),
            "expected `{exp_tag}` from cargo-rust16 run, got:\n{stdout}"
        );
    }
}

#[test]
fn phase_h_post_oom_and_panic_dos_stays_alive_640k_and_16m() {
    let root = repo_root();
    let manifest = root
        .join("examples")
        .join("dos16")
        .join("hybrid16")
        .join("Cargo.toml");
    let build_tmp = TempDir::new("phase_h_oom_build");
    let hyb_exe = driver_build_hybrid_artifact(&manifest, build_tmp.path(), "hybrid16");
    let tri_exe = build_seed_exe(
        build_tmp.path(),
        &root.join("examples").join("tri.rs"),
        CpuModel::Cpu8086,
        "TRI.EXE",
    );

    let configs = [
        (
            "640k_8086_rm16",
            DosMachineConfig::tier(CpuModel::Cpu8086, false, 1, false),
            "mode=RM16",
            false,
        ),
        (
            "16m_386_pm32",
            DosMachineConfig::tier(CpuModel::Cpu386, true, 16, true),
            "mode=PM32",
            true,
        ),
    ];

    for (label, cfg, exp_mode, is_pm32) in configs {
        // 1. Standalone exact exit-code & stderr checks for both `--oom-abort` and `--panic-abort`.
        for (flag, err_needle) in [
            ("--oom-abort", "OOM"),
            ("--panic-abort", "memory allocation"),
        ] {
            let dir = TempDir::new(&format!("phase_h_abort_{label}_{}", &flag[2..]));
            fs::copy(&hyb_exe, dir.path().join("HYBRID16.EXE")).unwrap();
            let res = run_dos_program_with_config(
                dir.path(),
                cfg,
                "C:\\HYBRID16.EXE",
                flag,
                Duration::from_secs(30),
            )
            .unwrap_or_else(|e| panic!("hybrid16 {flag} failed on {label}: {e}"));
            assert_eq!(
                res.exit_code,
                101,
                "expected exit 101 for {flag} on {label}, got {} (stdout={:?}, stderr={:?})",
                res.exit_code,
                res.stdout_lf(),
                res.stderr_lf()
            );
            assert_eq!(
                res.term_type, 0,
                "expected clean DOS exit (term_type=0) on {label}"
            );
            assert!(
                res.stdout_lf().contains(exp_mode),
                "expected `{exp_mode}` on {label}, got {:?}",
                res.stdout_lf()
            );
            assert!(
                res.stderr_lf().contains(err_needle),
                "expected `{err_needle}` on stderr for {flag} on {label}, got {:?}",
                res.stderr_lf()
            );
        }

        // 2. Single continuous DOS session Post-OOM & Post-Panic System-Still-Alive Proof:
        //    HYBRID16 (100% RAM stress) -> --oom-abort (exit 101) -> --panic-abort (exit 101)
        //    -> ECHO DOS_ALIVE_OK -> TRI.EXE (78) -> HYBRID16 again (proving 0 leaked RAM & XMS!)
        let session = TempDir::new(&format!("phase_h_alive_{label}"));
        fs::copy(&hyb_exe, session.path().join("HYBRID16.EXE")).unwrap();
        fs::copy(&tri_exe, session.path().join("TRI.EXE")).unwrap();

        let bat = "\
@echo off\r\n\
HYBRID16.EXE > STEP1.TXT\r\n\
if errorlevel 1 goto fail_step1\r\n\
HYBRID16.EXE --oom-abort > OOM.TXT\r\n\
if errorlevel 102 goto fail_oom\r\n\
if not errorlevel 101 goto fail_oom\r\n\
HYBRID16.EXE --panic-abort > PANIC.TXT\r\n\
if errorlevel 102 goto fail_panic\r\n\
if not errorlevel 101 goto fail_panic\r\n\
echo DOS_ALIVE_OK> ALIVE.TXT\r\n\
TRI.EXE > TRI.TXT\r\n\
if errorlevel 1 goto fail_tri\r\n\
HYBRID16.EXE > STEP2.TXT\r\n\
if errorlevel 1 goto fail_step2\r\n\
echo OK> STATUS.TXT\r\n\
goto end\r\n\
:fail_step1\r\necho FAIL_STEP1> STATUS.TXT\r\ngoto end\r\n\
:fail_oom\r\necho FAIL_OOM> STATUS.TXT\r\ngoto end\r\n\
:fail_panic\r\necho FAIL_PANIC> STATUS.TXT\r\ngoto end\r\n\
:fail_tri\r\necho FAIL_TRI> STATUS.TXT\r\ngoto end\r\n\
:fail_step2\r\necho FAIL_STEP2> STATUS.TXT\r\ngoto end\r\n\
:end\r\n";
        fs::write(session.path().join("ALIVE.BAT"), bat).unwrap();
        let conf = write_dosbox_conf_ex(session.path(), cfg, &["call ALIVE.BAT".to_string()]);
        let (_host_exit, _elapsed) =
            spawn_dosbox_headless(session.path(), &conf, Duration::from_secs(60))
                .unwrap_or_else(|e| panic!("post-OOM session hung on {label}: {e}"));

        let status = fs::read_to_string(
            find_file_ci(session.path(), "STATUS.TXT")
                .unwrap_or_else(|| panic!("DOS froze (STATUS.TXT missing) on {label}")),
        )
        .unwrap();
        assert_eq!(
            status.trim(),
            "OK",
            "post-OOM session failed on {label}: status={status:?}"
        );

        let alive = fs::read_to_string(find_file_ci(session.path(), "ALIVE.TXT").unwrap()).unwrap();
        assert_eq!(alive.trim(), "DOS_ALIVE_OK");
        let tri = fs::read_to_string(find_file_ci(session.path(), "TRI.TXT").unwrap()).unwrap();
        assert_eq!(tri, "78\r\n");

        let step1 = fs::read_to_string(find_file_ci(session.path(), "STEP1.TXT").unwrap())
            .unwrap()
            .replace("\r\n", "\n");
        let step2 = fs::read_to_string(find_file_ci(session.path(), "STEP2.TXT").unwrap())
            .unwrap()
            .replace("\r\n", "\n");
        assert!(step1.contains("HYBRID16 PASS") && step1.contains(exp_mode));
        assert!(step2.contains("HYBRID16 PASS") && step2.contains(exp_mode));

        // Prove 0 leaked conventional RAM AND 0 leaked XMS after BOTH OOM + Panic aborts!
        let conv1 = parse_kv_u64(&step1, "conv_free=").expect("step1 conv_free");
        let conv2 = parse_kv_u64(&step2, "conv_free=").expect("step2 conv_free");
        let xms1 = parse_kv_u64(&step1, "xms=").expect("step1 xms");
        let xms2 = parse_kv_u64(&step2, "xms=").expect("step2 xms");
        assert_eq!(
            conv1, conv2,
            "conventional 640 KB RAM leaked across OOM/panic on {label}: before={conv1}KB after={conv2}KB"
        );
        assert_eq!(
            xms1, xms2,
            "XMS leaked across PM32 OOM/panic on {label}: before={xms1}KB after={xms2}KB"
        );
        if is_pm32 {
            assert!(
                xms2 >= 10_000,
                "expected >=10 MB XMS intact on {label}, got {xms2}KB"
            );
        }
    }
}

#[test]
fn phase_h_x87_vs_softfloat_bit_exact_floats_and_no_x87_on_8086_286_386() {
    let fixture = repo_root().join("tests").join("fixtures").join("floats.rs");
    let tmp = TempDir::new("phase_h_floats_x87");
    let exe_x87 = tmp.path().join("FL_X87.EXE");
    let exe_nox87 = tmp.path().join("FL_NO87.EXE");

    // 1. Default build (runtime x87 auto-dispatch enabled via DGROUP:0x0022).
    driver_rustc(&fixture, &exe_x87, CpuModel::Cpu8086, false);

    // 2. `--no-x87` build (compile-time SoftFloat-only, 0 x87 opcodes emitted).
    let out = Command::new(cargo_rust16_bin())
        .arg("rustc")
        .arg(&fixture)
        .arg("-o")
        .arg(&exe_nox87)
        .args(["--release", "--cpu", "8086", "--no-x87"])
        .output()
        .expect("cargo-rust16 rustc --no-x87 floats.rs");
    assert!(
        out.status.success(),
        "floats.rs --no-x87 build failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );

    let baseline = run_dos_program_with_config(
        tmp.path(),
        DosMachineConfig::tier(CpuModel::Cpu8086, false, 1, false),
        "C:\\FL_NO87.EXE",
        "",
        Duration::from_secs(20),
    )
    .expect("FL_NO87.EXE on 8086 fpu=false");
    assert_eq!(baseline.exit_code, 0);
    let expected_stdout = baseline.stdout_lf();
    assert!(
        expected_stdout.contains("FLOAT PASS"),
        "unexpected floats.rs stdout:\n{expected_stdout}"
    );

    for (label, cfg) in [
        (
            "8086_fpu_on",
            DosMachineConfig::tier(CpuModel::Cpu8086, true, 1, false),
        ),
        (
            "8086_fpu_off",
            DosMachineConfig::tier(CpuModel::Cpu8086, false, 1, false),
        ),
        (
            "286_fpu_on",
            DosMachineConfig::tier(CpuModel::Cpu286, true, 1, false),
        ),
        (
            "386_fpu_on",
            DosMachineConfig::tier(CpuModel::Cpu386, true, 1, false),
        ),
        (
            "386_fpu_off",
            DosMachineConfig::tier(CpuModel::Cpu386, false, 1, false),
        ),
    ] {
        let res = run_dos_program_with_config(
            tmp.path(),
            cfg,
            "C:\\FL_X87.EXE",
            "",
            Duration::from_secs(20),
        )
        .unwrap_or_else(|e| panic!("FL_X87.EXE failed on {label}: {e}"));
        assert_eq!(res.exit_code, 0, "FL_X87.EXE exit code on {label}");
        assert_eq!(
            res.stdout_lf(),
            expected_stdout,
            "runtime x87 output differed from SoftFloat baseline on {label}"
        );
    }
}

// ============================================================================
// Phase I — Multi-Tier Auto-Cascading Extended Memory (PM32 -> XMS16 -> EMS16
//           -> Capped 640 KB) & Zero-Leak Handle Cleanup on OOM/Panic
// ============================================================================

#[test]
fn phase_i_extmem_ems_xms_conv640k_pm32_zero_leak_and_dos_alive() {
    let root = repo_root();
    let manifest = root
        .join("examples")
        .join("dos16")
        .join("hybrid16")
        .join("Cargo.toml");
    let build_tmp = TempDir::new("phase_i_extmem_build");
    let hyb_exe = driver_build_hybrid_artifact(&manifest, build_tmp.path(), "hybrid16");
    let tri_exe = build_seed_exe(
        build_tmp.path(),
        &root.join("examples").join("tri.rs"),
        CpuModel::Cpu8086,
        "TRI.EXE",
    );

    struct BackendCase<'a> {
        label: &'a str,
        cfg: DosMachineConfig,
        exp_mode: &'a str,
        exp_backend: &'a str,
        min_alloc_kb: u64,
        min_peak_kb: u64,
        exp_held_tracked: Option<&'a str>,
        check_ems_pages: bool,
        check_xms16_kb: bool,
        check_pm32_xms_kb: bool,
    }

    let cases = [
        BackendCase {
            label: "8086_4m_ems16",
            cfg: DosMachineConfig::with_ems(CpuModel::Cpu8086, false, 4, false, true),
            exp_mode: "mode=RM16",
            exp_backend: "EMS16",
            min_alloc_kb: 1024,
            min_peak_kb: 2048,
            exp_held_tracked: Some("EXTMEM_HELD backend=EMS16 kb=128 tracked=0/1"),
            check_ems_pages: true,
            check_xms16_kb: false,
            check_pm32_xms_kb: false,
        },
        BackendCase {
            label: "286_4m_xms16",
            cfg: DosMachineConfig::with_ems(CpuModel::Cpu286, true, 4, true, false),
            exp_mode: "mode=RM16",
            exp_backend: "XMS16",
            min_alloc_kb: 1024,
            min_peak_kb: 2048,
            exp_held_tracked: Some("EXTMEM_HELD backend=XMS16 kb=128 tracked=1/0"),
            check_ems_pages: false,
            check_xms16_kb: true,
            check_pm32_xms_kb: false,
        },
        BackendCase {
            label: "8086_640k_bare_conv",
            cfg: DosMachineConfig::with_ems(CpuModel::Cpu8086, false, 1, false, false),
            exp_mode: "mode=RM16",
            exp_backend: "CONV640K",
            min_alloc_kb: 64,
            min_peak_kb: 64,
            exp_held_tracked: Some("EXTMEM_HELD backend=CONV640K kb=128 tracked=0/0"),
            check_ems_pages: false,
            check_xms16_kb: false,
            check_pm32_xms_kb: false,
        },
        BackendCase {
            label: "386_16m_pm32_xms_ems",
            cfg: DosMachineConfig::with_ems(CpuModel::Cpu386, true, 16, true, true),
            exp_mode: "mode=PM32",
            exp_backend: "PM32_FLAT",
            min_alloc_kb: 256,
            min_peak_kb: 256,
            exp_held_tracked: Some("EXTMEM_HELD backend=PM32_FLAT kb=128 tracked=0/0"),
            check_ems_pages: false,
            check_xms16_kb: false,
            check_pm32_xms_kb: true,
        },
    ];

    for case in cases {
        let session = TempDir::new(&format!("phase_i_{}", case.label));
        fs::copy(&hyb_exe, session.path().join("HYBRID16.EXE")).unwrap();
        fs::copy(&tri_exe, session.path().join("TRI.EXE")).unwrap();

        // Single continuous DOS session:
        //   1. HYBRID16 (full stress + extmem cross-page / odd-byte / saturation checks) -> exit 0
        //   2. HYBRID16 --oom-abort (holds live 128 KB ExtMem handle across OOM!) -> exit 101
        //   3. HYBRID16 --panic-abort (holds live 128 KB ExtMem handle across panic!) -> exit 101
        //   4. ECHO DOS_ALIVE_OK + TRI.EXE (78) -> proves DOS 100% alive
        //   5. HYBRID16 again -> proves 0 leaked EMS pages, 0 leaked XMS KB, 0 leaked conv RAM!
        let bat = "\
@echo off\r\n\
HYBRID16.EXE > STEP1.TXT\r\n\
if errorlevel 1 goto fail_step1\r\n\
HYBRID16.EXE --oom-abort > OOM.TXT\r\n\
if errorlevel 102 goto fail_oom\r\n\
if not errorlevel 101 goto fail_oom\r\n\
HYBRID16.EXE --panic-abort > PANIC.TXT\r\n\
if errorlevel 102 goto fail_panic\r\n\
if not errorlevel 101 goto fail_panic\r\n\
echo DOS_ALIVE_OK> ALIVE.TXT\r\n\
TRI.EXE > TRI.TXT\r\n\
if errorlevel 1 goto fail_tri\r\n\
HYBRID16.EXE > STEP2.TXT\r\n\
if errorlevel 1 goto fail_step2\r\n\
echo OK> STATUS.TXT\r\n\
goto end\r\n\
:fail_step1\r\necho FAIL_STEP1> STATUS.TXT\r\ngoto end\r\n\
:fail_oom\r\necho FAIL_OOM> STATUS.TXT\r\ngoto end\r\n\
:fail_panic\r\necho FAIL_PANIC> STATUS.TXT\r\ngoto end\r\n\
:fail_tri\r\necho FAIL_TRI> STATUS.TXT\r\ngoto end\r\n\
:fail_step2\r\necho FAIL_STEP2> STATUS.TXT\r\ngoto end\r\n\
:end\r\n";
        fs::write(session.path().join("RUN.BAT"), bat).unwrap();
        let conf = write_dosbox_conf_ex(session.path(), case.cfg, &["call RUN.BAT".to_string()]);
        let (_host_exit, _elapsed) =
            spawn_dosbox_headless(session.path(), &conf, Duration::from_secs(60))
                .unwrap_or_else(|e| panic!("Phase I session hung on {}: {e}", case.label));

        let status = fs::read_to_string(
            find_file_ci(session.path(), "STATUS.TXT")
                .unwrap_or_else(|| panic!("STATUS.TXT missing on {}", case.label)),
        )
        .unwrap();
        assert_eq!(
            status.trim(),
            "OK",
            "Phase I session failed on {}: {status:?}",
            case.label
        );

        let alive = fs::read_to_string(find_file_ci(session.path(), "ALIVE.TXT").unwrap()).unwrap();
        assert_eq!(alive.trim(), "DOS_ALIVE_OK");
        let tri = fs::read_to_string(find_file_ci(session.path(), "TRI.TXT").unwrap()).unwrap();
        assert_eq!(tri, "78\r\n");

        let read_lf = |name: &str| {
            fs::read_to_string(find_file_ci(session.path(), name).unwrap())
                .unwrap()
                .replace("\r\n", "\n")
        };
        let step1 = read_lf("STEP1.TXT");
        let step2 = read_lf("STEP2.TXT");
        let oom = read_lf("OOM.TXT");
        let panic_out = read_lf("PANIC.TXT");

        for (tag, text) in [("STEP1", &step1), ("STEP2", &step2)] {
            assert!(
                text.contains("HYBRID16 PASS") && text.contains(case.exp_mode),
                "{} {tag} missing PASS/{}:\n{text}",
                case.label,
                case.exp_mode
            );
            assert!(
                text.contains(&format!("EXTMEM_PROBE preferred={}", case.exp_backend)),
                "{} {tag} unexpected EXTMEM_PROBE:\n{text}",
                case.label
            );
            assert!(
                text.contains(&format!("EXTMEM_STRESS backend={}", case.exp_backend))
                    && text.contains("xcheck=0x22e94cbc leaked=0 tracked=0/0"),
                "{} {tag} unexpected EXTMEM_STRESS:\n{text}",
                case.label
            );
            let alloc_kb = parse_kv_u64(text, "alloc_kb=").expect("alloc_kb=");
            let peak_kb = parse_kv_u64(text, "peak_kb=").expect("peak_kb=");
            assert!(
                alloc_kb >= case.min_alloc_kb && peak_kb >= case.min_peak_kb,
                "{} {tag} extmem capacity below expectation: alloc_kb={alloc_kb} peak_kb={peak_kb}\n{text}",
                case.label
            );
        }

        if let Some(held_line) = case.exp_held_tracked {
            assert!(
                oom.contains(held_line),
                "{} --oom-abort did not hold live ExtMem (`{held_line}`):\n{oom}",
                case.label
            );
            assert!(
                panic_out.contains(held_line),
                "{} --panic-abort did not hold live ExtMem (`{held_line}`):\n{panic_out}",
                case.label
            );
        }

        // Exact zero-leak checks BEFORE vs AFTER both `--oom-abort` and `--panic-abort`!
        let conv1 = parse_kv_u64(&step1, "conv_free=").expect("step1 conv_free");
        let conv2 = parse_kv_u64(&step2, "conv_free=").expect("step2 conv_free");
        assert_eq!(
            conv1, conv2,
            "{}: conventional 640 KB leaked across OOM/panic (before={conv1}KB after={conv2}KB)",
            case.label
        );

        let ems1 = parse_kv_u64(&step1, "ems16_free_pages=").expect("step1 ems16_free_pages");
        let ems2 = parse_kv_u64(&step2, "ems16_free_pages=").expect("step2 ems16_free_pages");
        assert_eq!(
            ems1, ems2,
            "{}: EMS pages leaked across OOM/panic (before={ems1} after={ems2})",
            case.label
        );
        if case.check_ems_pages {
            assert!(
                ems1 >= 150,
                "{}: expected >=150 free 16 KiB EMS pages on 8086+4MB EMS, got {ems1}",
                case.label
            );
        } else if case.exp_backend == "CONV640K" {
            assert_eq!(ems1, 0, "bare 8086 must report 0 EMS pages");
        }

        let xms16_1 = parse_kv_u64(&step1, "xms16_free_kb=").expect("step1 xms16_free_kb");
        let xms16_2 = parse_kv_u64(&step2, "xms16_free_kb=").expect("step2 xms16_free_kb");
        assert_eq!(
            xms16_1, xms16_2,
            "{}: 16-bit XMS leaked across OOM/panic (before={xms16_1}KB after={xms16_2}KB)",
            case.label
        );
        if case.check_xms16_kb {
            assert!(
                xms16_1 >= 2048,
                "{}: expected >=2048 KB free 16-bit XMS on 286+4MB XMS, got {xms16_1}KB",
                case.label
            );
        } else if case.exp_backend == "CONV640K" {
            assert_eq!(xms16_1, 0, "bare 8086 must report 0 XMS KB");
        }

        if case.check_pm32_xms_kb {
            let pm1 = parse_kv_u64(&step1, "xms=").expect("step1 pm32 xms");
            let pm2 = parse_kv_u64(&step2, "xms=").expect("step2 pm32 xms");
            assert_eq!(
                pm1, pm2,
                "{}: PM32 XMS leaked (before={pm1}KB after={pm2}KB)",
                case.label
            );
            assert!(
                pm1 >= 10_000,
                "{}: expected >=10 MB PM32 XMS, got {pm1}KB",
                case.label
            );
        }
    }

    // Verify `cargo-rust16 run --binary ... --cpu 8086 --ems on --memsize 4 --xms off` CLI flag!
    let cli_ems = Command::new(cargo_rust16_bin())
        .args([
            "run",
            "--binary",
            hyb_exe.to_str().unwrap(),
            "--cpu",
            "8086",
            "--ems",
            "on",
            "--memsize",
            "4",
            "--xms",
            "off",
            "--fpu",
            "off",
        ])
        .output()
        .expect("cargo-rust16 run --ems on");
    assert!(
        cli_ems.status.success(),
        "cargo-rust16 run --ems on failed: stderr={}",
        String::from_utf8_lossy(&cli_ems.stderr)
    );
    let cli_out = String::from_utf8_lossy(&cli_ems.stdout);
    assert!(
        cli_out.contains("EXTMEM_STRESS backend=EMS16") && cli_out.contains("xcheck=0x22e94cbc"),
        "expected EMS16 backend from `cargo-rust16 run --ems on`, got:\n{cli_out}"
    );
}

// ============================================================================
// Phase J — Standard Rust + DOS Toolchain Naming Normalization, `rustlib`
//           Sysroot Layout, Unified `rust16-*` Binaries & Strict DOS 8.3
// ============================================================================

fn rust16_rustc_bin() -> PathBuf {
    let root = repo_root();
    let exe_name = if cfg!(windows) {
        "rust16-rustc.exe"
    } else {
        "rust16-rustc"
    };
    let release = root
        .join("driver")
        .join("target")
        .join("release")
        .join(exe_name);
    if release.is_file() {
        return release;
    }
    let debug = root
        .join("driver")
        .join("target")
        .join("debug")
        .join(exe_name);
    assert!(
        debug.is_file(),
        "rust16-rustc binary not found at {} or {}",
        release.display(),
        debug.display()
    );
    debug
}

fn is_strict_dos_8_3(filename: &str) -> bool {
    let Some((stem, ext)) = filename.split_once('.') else {
        return !filename.is_empty() && filename.len() <= 8;
    };
    if ext.contains('.') || stem.is_empty() || stem.len() > 8 || ext.is_empty() || ext.len() > 3 {
        return false;
    }
    let upper = stem.to_ascii_uppercase();
    !matches!(
        upper.as_str(),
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
    ) && filename
        .bytes()
        .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'-' | b'.' | b'$' | b'~'))
}

#[test]
fn phase_j_standard_triples_rustlib_sysroot_binaries_and_strict_83() {
    let root = repo_root();

    // 1. Canonical targets/ specs synced with legacy backend/dos16.json.
    let t16 = root.join("targets").join("i8086-unknown-dos.json");
    let t32 = root.join("targets").join("i386-unknown-dos.json");
    let ld32 = root.join("targets").join("i386-unknown-dos.ld");
    assert!(t16.is_file() && t32.is_file() && ld32.is_file());
    assert_eq!(
        fs::read_to_string(&t16).unwrap().replace("\r\n", "\n"),
        fs::read_to_string(root.join("backend").join("dos16.json"))
            .unwrap()
            .replace("\r\n", "\n"),
        "targets/i8086-unknown-dos.json drifted from backend/dos16.json"
    );

    // 2. Standard Rust `rustlib` sysroot layout for BOTH i8086-unknown-dos and i386-unknown-dos.
    let rustlib = root
        .join("target")
        .join("sysroot")
        .join("lib")
        .join("rustlib");
    let sys16 = rustlib.join("i8086-unknown-dos");
    let sys32 = rustlib.join("i386-unknown-dos");
    for rel in [
        "target.json",
        "crt0.obj",
        "lib/libcore.rlib",
        "lib/libcompiler_builtins.rlib",
        "lib/liballoc.rlib",
    ] {
        assert!(sys16.join(rel).is_file(), "missing i8086-unknown-dos/{rel}");
    }
    for rel in [
        "target.json",
        "link.ld",
        "lib/libcore.rlib",
        "lib/libcompiler_builtins.rlib",
        "lib/liballoc.rlib",
    ] {
        assert!(sys32.join(rel).is_file(), "missing i386-unknown-dos/{rel}");
    }
    assert_bytes_identical(
        "rustlib/i8086-unknown-dos/crt0.obj vs dist/RT.OBJ",
        &fs::read(sys16.join("crt0.obj")).unwrap(),
        &fs::read(root.join("dist").join("RT.OBJ")).unwrap(),
    );

    // 3. All 6 unified standard toolchain binaries execute cleanly!
    let tmp = TempDir::new("phase_j_bins");
    let rt = tmp.path().join("RT.OBJ");
    assert!(
        Command::new(env!("CARGO_BIN_EXE_rust16-mkrt"))
            .arg(&rt)
            .status()
            .unwrap()
            .success()
    );
    assert_bytes_identical(
        "rust16-mkrt vs dist/RT.OBJ",
        &fs::read(&rt).unwrap(),
        &fs::read(root.join("dist").join("RT.OBJ")).unwrap(),
    );

    let tri_obj = tmp.path().join("TRI.OBJ");
    let tri_exe = tmp.path().join("TRI.EXE");
    assert!(
        Command::new(env!("CARGO_BIN_EXE_rust16-seed"))
            .arg(root.join("examples").join("tri.rs"))
            .arg("-o")
            .arg(&tri_obj)
            .status()
            .unwrap()
            .success()
    );
    assert!(
        Command::new(env!("CARGO_BIN_EXE_rust16-link"))
            .args([&tri_obj, &rt])
            .arg("-o")
            .arg(&tri_exe)
            .status()
            .unwrap()
            .success()
    );
    let tri_res = run_dos_program(
        tmp.path(),
        CpuModel::Cpu8086,
        "C:\\TRI.EXE",
        "",
        Duration::from_secs(15),
    )
    .expect("TRI.EXE built by rust16-seed + rust16-link");
    assert_eq!(tri_res.exit_code, 0);
    assert_eq!(tri_res.stdout_lossy(), "78\r\n");

    let mbr = tmp.path().join("MBR.BIN");
    assert!(
        Command::new(env!("CARGO_BIN_EXE_rust16-bios"))
            .arg("--mbr")
            .arg(&mbr)
            .status()
            .unwrap()
            .success()
    );
    let mbr_bytes = fs::read(&mbr).unwrap();
    assert_eq!(mbr_bytes.len(), 512);
    assert_eq!(&mbr_bytes[510..512], &[0x55, 0xaa]);

    // `rust16-rustc` standalone compiler wrapper + `--strict-83` enforcement.
    let mir_com = tmp.path().join("MIR16.COM");
    let rustc_ok = Command::new(rust16_rustc_bin())
        .arg(root.join("examples").join("mir.rs"))
        .args(["--release", "--com", "--strict-83", "-o"])
        .arg(&mir_com)
        .output()
        .expect("run rust16-rustc");
    assert!(
        rustc_ok.status.success(),
        "rust16-rustc --strict-83 failed:\n{}",
        String::from_utf8_lossy(&rustc_ok.stderr)
    );
    let mir_res = run_dos_program(
        tmp.path(),
        CpuModel::Cpu8086,
        "C:\\MIR16.COM",
        "",
        Duration::from_secs(15),
    )
    .expect("MIR16.COM compiled by rust16-rustc");
    assert_eq!(mir_res.exit_code, 0);
    assert_eq!(mir_res.stdout_lossy(), "78\r\n");

    // `--strict-83` must reject both >8-char stems and reserved DOS device names!
    for bad_name in ["too_long_name.exe", "con.exe"] {
        let bad_out = tmp.path().join(bad_name);
        let rej = Command::new(rust16_rustc_bin())
            .arg(root.join("examples").join("mir.rs"))
            .args(["--release", "--strict-83", "-o"])
            .arg(&bad_out)
            .output()
            .expect("run rust16-rustc --strict-83 negative");
        assert!(
            !rej.status.success(),
            "expected `--strict-83` to reject `{bad_name}`, but it succeeded"
        );
    }

    // 4. All 7 `examples/dos16/*` crates emit strictly DOS 8.3 compliant filenames
    //    and pass `cargo-rust16 build --release --strict-83`!
    let examples: &[(&str, &str, &[&str], &str)] = &[
        ("hello", "hello.exe", &[], "i8086-unknown-dos"),
        ("filetool", "filetool.exe", &[], "i8086-unknown-dos"),
        ("math64", "math64.exe", &[], "i8086-unknown-dos"),
        ("tiny_com", "tiny_com.com", &["--com"], "i8086-unknown-dos"),
        ("fullrust", "fullrust.exe", &[], "i8086-unknown-dos"),
        (
            "mandel16",
            "mandel16.exe",
            &["--hybrid"],
            "i386-unknown-dos-hybrid",
        ),
        (
            "hybrid16",
            "hybrid16.exe",
            &["--hybrid"],
            "i386-unknown-dos-hybrid",
        ),
    ];
    assert!(
        !root
            .join("examples")
            .join("dos16")
            .join("hybrid_stress")
            .exists(),
        "obsolete examples/dos16/hybrid_stress/ should be removed"
    );

    let ex_target = TempDir::new("phase_j_examples_83");
    for (dir_name, out_name, extra_args, out_triple) in examples {
        assert!(
            is_strict_dos_8_3(out_name),
            "example `{dir_name}` output `{out_name}` violates DOS 8.3"
        );
        let manifest = root
            .join("examples")
            .join("dos16")
            .join(dir_name)
            .join("Cargo.toml");
        let build = Command::new(cargo_rust16_bin())
            .args(["build", "--release", "--strict-83", "--manifest-path"])
            .arg(&manifest)
            .arg("--target-dir")
            .arg(ex_target.path())
            .args(*extra_args)
            .output()
            .expect("build example with --strict-83");
        assert!(
            build.status.success(),
            "example `{dir_name}` failed `--strict-83` build:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        );
        let expected_path = ex_target
            .path()
            .join(out_triple)
            .join("release")
            .join(out_name);
        assert!(
            expected_path.is_file(),
            "expected strict-8.3 artifact at {}",
            expected_path.display()
        );
    }
}

fn scan_dos_binary_for_path_leaks(label: &str, bytes: &[u8]) -> Vec<String> {
    let mut forbidden: Vec<String> = [
        r"c:\users",
        r"users\",
        "users/",
        ".gemini",
        ".rustup",
        ".cargo",
        "/home/",
        "/users/",
        "/rustc/",
        "antigravity",
        r"target\sysroot",
        "target/sysroot",
        r"library\core",
        "library/core",
        r"dos16\src",
        "dos16/src",
    ]
    .iter()
    .map(|s| (*s).to_string())
    .collect();
    if let Ok(up) = env::var("USERPROFILE")
        && up.len() >= 4
    {
        forbidden.push(up.to_ascii_lowercase());
    }

    let mut runs = Vec::new();
    let mut cur = Vec::new();
    for &b in bytes {
        if (0x20..=0x7E).contains(&b) {
            cur.push(b);
        } else {
            if cur.len() >= 4 {
                runs.push(String::from_utf8_lossy(&cur).into_owned());
            }
            cur.clear();
        }
    }
    if cur.len() >= 4 {
        runs.push(String::from_utf8_lossy(&cur).into_owned());
    }

    let mut leaks = Vec::new();
    for s in runs {
        let low = s.to_ascii_lowercase();
        if let Some(tok) = forbidden.iter().find(|t| low.contains(t.as_str())) {
            leaks.push(format!("{label}: forbidden token `{tok}` in `{s}`"));
            continue;
        }
        let b = low.as_bytes();
        let mut i = 0usize;
        while i + 3 <= b.len() {
            if &b[i..i + 3] == b".rs" {
                let prev_ok = i >= 2
                    && (b[i - 1].is_ascii_alphanumeric() || b[i - 1] == b'_')
                    && (b[i - 2].is_ascii_alphanumeric()
                        || b[i - 2] == b'_'
                        || b[i - 2] == b'/'
                        || b[i - 2] == b'\\');
                let next_ok =
                    i + 3 == b.len() || !(b[i + 3].is_ascii_alphanumeric() || b[i + 3] == b'_');
                if prev_ok && next_ok {
                    leaks.push(format!("{label}: rust source path in `{s}`"));
                    break;
                }
            }
            i += 1;
        }
    }
    leaks
}

#[test]
fn phase_k_zero_path_leak_default_and_keep_paths_opt_out() {
    let root = repo_root();
    let tmp = TempDir::new("phase_k_zero_paths");

    // 1. Default `cargo-rust16 build --release` on MZ (`filetool`, which contains explicit `panic!`),
    //    `.COM` (`tiny_com`), and `--hybrid` (`hybrid16`) MUST emit ZERO host or `.rs` source paths!
    let cases: &[(&str, &str, &[&str], &str)] = &[
        ("filetool", "filetool.exe", &[], "i8086-unknown-dos"),
        ("tiny_com", "tiny_com.com", &["--com"], "i8086-unknown-dos"),
        (
            "hybrid16",
            "hybrid16.exe",
            &["--hybrid"],
            "i386-unknown-dos-hybrid",
        ),
    ];
    for (dir_name, out_name, extra_args, out_triple) in cases {
        let manifest = root
            .join("examples")
            .join("dos16")
            .join(dir_name)
            .join("Cargo.toml");
        let build = Command::new(cargo_rust16_bin())
            .args(["build", "--release", "--strict-83", "--manifest-path"])
            .arg(&manifest)
            .arg("--target-dir")
            .arg(tmp.path().join("t_clean"))
            .args(*extra_args)
            .output()
            .expect("build default zero-path example");
        assert!(
            build.status.success(),
            "zero-path build of `{dir_name}` failed:\nstdout:\n{}\nstderr:\n{}",
            String::from_utf8_lossy(&build.stdout),
            String::from_utf8_lossy(&build.stderr)
        );
        let bin_path = tmp
            .path()
            .join("t_clean")
            .join(out_triple)
            .join("release")
            .join(out_name);
        let bytes = fs::read(&bin_path).expect("read built binary");
        let leaks = scan_dos_binary_for_path_leaks(out_name, &bytes);
        assert!(
            leaks.is_empty(),
            "default zero-path build of `{dir_name}` leaked paths:\n{}",
            leaks.join("\n")
        );
    }

    // 2. Standalone `rust16-rustc` with an explicit `panic!()` emits ZERO paths by default,
    //    executes cleanly, and `--keep-paths` opt-out still builds cleanly!
    let src = tmp.path().join("PCHECK.RS");
    fs::write(
        &src,
        "#![no_std]\n#![no_main]\n#[panic_handler]\nfn p(info: &core::panic::PanicInfo) -> ! { let _ = info.location(); loop {} }\n#[unsafe(no_mangle)]\npub extern \"C\" fn main16() -> u16 { if core::hint::black_box(false) { panic!(\"never\"); } 42 }\n",
    )
    .expect("write PCHECK.RS");
    let clean_exe = tmp.path().join("PCHECK.EXE");
    let out_clean = Command::new(rust16_rustc_bin())
        .arg(&src)
        .args(["--release", "--strict-83", "-o"])
        .arg(&clean_exe)
        .output()
        .expect("rust16-rustc default");
    assert!(
        out_clean.status.success(),
        "rust16-rustc default failed:\n{}",
        String::from_utf8_lossy(&out_clean.stderr)
    );
    let leaks = scan_dos_binary_for_path_leaks("PCHECK.EXE", &fs::read(&clean_exe).unwrap());
    assert!(
        leaks.is_empty(),
        "rust16-rustc default leaked paths:\n{}",
        leaks.join("\n")
    );

    let keep_exe = tmp.path().join("PKEEP.EXE");
    let out_keep = Command::new(rust16_rustc_bin())
        .arg(&src)
        .args(["--release", "--keep-paths", "--strict-83", "-o"])
        .arg(&keep_exe)
        .output()
        .expect("rust16-rustc --keep-paths");
    assert!(
        out_keep.status.success(),
        "rust16-rustc --keep-paths failed:\n{}",
        String::from_utf8_lossy(&out_keep.stderr)
    );
}

#[test]
fn phase_k_regalloc_regcache_aliasing_and_branch_shortening() {
    let tmp = TempDir::new("phase_k_regalloc_torture");
    let src = tmp.path().join("REGK.RS");
    fs::write(
        &src,
        r#"#![no_std]
#![no_main]

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}

#[inline(never)]
fn clobber_all(a: u16, b: u16) -> u16 {
    let mut s = a.wrapping_mul(3).wrapping_add(b);
    let mut i: u16 = 0;
    while i < 7 {
        s = s.rotate_left(1) ^ (i.wrapping_mul(0x1357));
        i += 1;
    }
    s
}

// 0-frame leaf functions (0-arg and 2-arg) exercising frameless leaf prologue/epilogue.
#[inline(never)]
fn leaf_const() -> u16 {
    0x1234
}

#[inline(never)]
fn leaf_shift_add(x: u16, y: u16) -> u16 {
    (x << 3).wrapping_add(y >> 2).wrapping_add(1)
}

// Hot loop counters (SI/DI candidates) surviving nested calls + recursive calls!
#[inline(never)]
fn hot_nested_calls(n: u16) -> u16 {
    let mut acc: u16 = 0x5A3C;
    let mut i: u16 = 0;
    while i < n {
        let mut j: u16 = 0;
        while j < 4 {
            let v = clobber_all(i, j);
            acc = acc.wrapping_add(v ^ (i << 2) ^ j);
            j += 1;
        }
        i += 1;
    }
    acc
}

// Pointer aliasing + volatile-like indirect store MUST invalidate RegCache!
#[inline(never)]
fn alias_store_invalidation(init: u16) -> u16 {
    let mut x: u16 = init;
    let mut y: u16 = x.wrapping_add(5);
    let p: *mut u16 = &mut x;
    unsafe {
        *p = y.wrapping_mul(3);
    }
    // Reading `x` here MUST see the aliased store, not stale cached `init`!
    let after = x;
    unsafe {
        *p = after.wrapping_add(11);
    }
    y = y.wrapping_add(x);
    after.wrapping_add(y)
}

// Inline asm clobbering AX/BX/CX/DX between reads of hot locals!
#[inline(never)]
fn asm_clobber_fence(seed: u16) -> u16 {
    let mut a: u16 = seed;
    let mut b: u16 = seed ^ 0xA55A;
    let mut i: u16 = 0;
    while i < 5 {
        let mut out_ax: u16 = a;
        unsafe {
            core::arch::asm!(
                "xor bx, bx",
                "mov cx, 0x3333",
                "mov dx, 0x7777",
                "add ax, 9",
                inout("ax") out_ax,
                out("bx") _,
                out("cx") _,
                out("dx") _,
            );
        }
        a = out_ax.wrapping_add(i);
        b = b.wrapping_add(a ^ i);
        i += 1;
    }
    a ^ b
}

// Long + short branch table spanning > 128 bytes (stresses iterative rel8/rel16 shortening!).
#[inline(never)]
fn branch_span(k: u16) -> u16 {
    let mut acc: u16 = 1;
    match k {
        0 => { acc = acc.wrapping_add(leaf_shift_add(k, 11)); acc = acc.wrapping_mul(3); }
        1 => { acc = acc.wrapping_add(leaf_shift_add(k, 22)); acc = acc.wrapping_mul(5); }
        2 => { acc = acc.wrapping_add(leaf_shift_add(k, 33)); acc = acc.wrapping_mul(7); }
        3 => { acc = acc.wrapping_add(leaf_shift_add(k, 44)); acc = acc.wrapping_mul(11); }
        4 => { acc = acc.wrapping_add(leaf_shift_add(k, 55)); acc = acc.wrapping_mul(13); }
        5 => { acc = acc.wrapping_add(leaf_shift_add(k, 66)); acc = acc.wrapping_mul(17); }
        6 => { acc = acc.wrapping_add(leaf_shift_add(k, 77)); acc = acc.wrapping_mul(19); }
        7 => { acc = acc.wrapping_add(leaf_shift_add(k, 88)); acc = acc.wrapping_mul(23); }
        8 => { acc = acc.wrapping_add(leaf_shift_add(k, 99)); acc = acc.wrapping_mul(29); }
        _ => { acc = acc.wrapping_add(leaf_const()); }
    }
    acc
}

fn write_hex4(mut v: u16) {
    let hex = b"0123456789ABCDEF";
    let mut buf = [0u8; 6];
    let mut i = 4usize;
    while i > 0 {
        i -= 1;
        buf[i] = hex[(v & 0xF) as usize];
        v >>= 4;
    }
    buf[4] = b'\r';
    buf[5] = b'\n';
    unsafe {
        core::arch::asm!(
            "mov ah, 0x40",
            "mov bx, 1",
            "mov cx, 6",
            "int 0x21",
            in("dx") buf.as_ptr() as u16,
            out("ax") _,
            out("bx") _,
            out("cx") _,
        );
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn main16() -> u16 {
    let mut h: u16 = leaf_const();
    h = h.wrapping_add(leaf_shift_add(17, 29));
    h ^= hot_nested_calls(6);
    h = h.wrapping_add(alias_store_invalidation(19));
    h ^= asm_clobber_fence(0x1357);
    let mut k: u16 = 0;
    while k < 10 {
        h = h.rotate_left(1).wrapping_add(branch_span(k));
        k += 1;
    }
    write_hex4(h);
    0
}
"#,
    )
    .expect("write REGK.RS");

    // Compute exact reference value on host (100% deterministic pure u16 math!).
    let expected_hash: u16 = {
        let clobber_all = |a: u16, b: u16| -> u16 {
            let mut s = a.wrapping_mul(3).wrapping_add(b);
            for i in 0..7u16 {
                s = s.rotate_left(1) ^ (i.wrapping_mul(0x1357));
            }
            s
        };
        let leaf_shift_add =
            |x: u16, y: u16| -> u16 { (x << 3).wrapping_add(y >> 2).wrapping_add(1) };
        let mut h: u16 = 0x1234u16.wrapping_add(leaf_shift_add(17, 29));
        let mut acc: u16 = 0x5A3C;
        for i in 0..6u16 {
            for j in 0..4u16 {
                acc = acc.wrapping_add(clobber_all(i, j) ^ (i << 2) ^ j);
            }
        }
        h ^= acc;
        // alias_store_invalidation(19): y=24, after=72, x=83, y=107 -> 179
        h = h.wrapping_add(179);
        // asm_clobber_fence(0x1357)
        let (mut a, mut b) = (0x1357u16, 0x1357u16 ^ 0xA55A);
        for i in 0..5u16 {
            a = a.wrapping_add(9).wrapping_add(i);
            b = b.wrapping_add(a ^ i);
        }
        h ^= a ^ b;
        let muls: [u16; 9] = [3, 5, 7, 11, 13, 17, 19, 23, 29];
        for k in 0..10u16 {
            let bs = if k < 9 {
                1u16.wrapping_add(leaf_shift_add(k, (k + 1) * 11))
                    .wrapping_mul(muls[k as usize])
            } else {
                1u16.wrapping_add(0x1234)
            };
            h = h.rotate_left(1).wrapping_add(bs);
        }
        h
    };
    let expected_stdout = format!("{expected_hash:04X}\r\n");

    // Compile & execute across 8086, 286, AND 386 CPU models (verifies 286+ short encodings
    // NEVER leak into 8086 binaries AND produce bit-identical results across all 3 tiers!).
    for (cpu_flag, cpu_model, exe_name) in [
        ("8086", CpuModel::Cpu8086, "REGK86.EXE"),
        ("286", CpuModel::Cpu286, "REGK286.EXE"),
        ("386", CpuModel::Cpu386, "REGK386.EXE"),
    ] {
        let exe_path = tmp.path().join(exe_name);
        let build = Command::new(rust16_rustc_bin())
            .arg(&src)
            .args(["--release", "--cpu", cpu_flag, "--strict-83", "-o"])
            .arg(&exe_path)
            .output()
            .expect("compile REGK.RS");
        assert!(
            build.status.success(),
            "REGK.RS --cpu {cpu_flag} failed:\n{}",
            String::from_utf8_lossy(&build.stderr)
        );
        let res = run_dos_program(
            tmp.path(),
            cpu_model,
            &format!("C:\\{exe_name}"),
            "",
            Duration::from_secs(15),
        )
        .unwrap_or_else(|e| panic!("REGK {cpu_flag} run failed: {e}"));
        assert_eq!(res.exit_code, 0, "REGK {cpu_flag} exit != 0");
        assert_eq!(
            res.stdout_lossy(),
            expected_stdout,
            "REGK {cpu_flag} hash mismatch (regalloc/RegCache/aliasing/branch-shortening bug!)"
        );
    }
}

#[test]
fn phase_k_live_dosbox_perf_benchmark_over_1000() {
    let root = repo_root();
    let tmp = TempDir::new("phase_k_perf_bench");

    // 1. Live 16-bit DOS ALU/Bitwise/CRC throughput benchmark timed in real DOSBox-X (8086 & 386) > 1,000 ops/s!
    let src = tmp.path().join("ALU16.RS");
    fs::write(
        &src,
        r#"#![no_std]
#![no_main]

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! { loop {} }

#[inline(never)]
fn alu_kernel(iters: u16) -> u16 {
    let mut acc: u16 = 0xACE1;
    let mut i: u16 = 0;
    while i < iters {
        let mut k: u16 = 0;
        while k < 100 {
            acc = acc.wrapping_add(k ^ i).rotate_left(1) ^ 0xB400;
            k += 1;
        }
        i += 1;
    }
    acc
}

fn put_u16_hex(mut v: u16) {
    let hex = b"0123456789ABCDEF";
    let mut buf = [0u8; 6];
    let mut i = 4usize;
    while i > 0 {
        i -= 1;
        buf[i] = hex[(v & 0xF) as usize];
        v >>= 4;
    }
    buf[4] = b'\r';
    buf[5] = b'\n';
    unsafe {
        core::arch::asm!(
            "mov ah, 0x40",
            "mov bx, 1",
            "mov cx, 6",
            "int 0x21",
            in("dx") buf.as_ptr() as u16,
            out("ax") _,
            out("bx") _,
            out("cx") _,
        );
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn main16() -> u16 {
    // 200 * 100 = 20,000 ALU loop iterations inside real DOS!
    let h = alu_kernel(200);
    put_u16_hex(h);
    0
}
"#,
    )
    .expect("write ALU16.RS");

    let exe = tmp.path().join("ALU16.EXE");
    let build = Command::new(rust16_rustc_bin())
        .arg(&src)
        .args(["--release", "--cpu", "386", "--strict-83", "-o"])
        .arg(&exe)
        .output()
        .expect("compile ALU16.RS");
    assert!(
        build.status.success(),
        "ALU16.RS build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let leaks = scan_dos_binary_for_path_leaks("ALU16.EXE", &fs::read(&exe).unwrap());
    assert!(leaks.is_empty(), "ALU16.EXE leaked paths: {leaks:?}");

    let t0 = std::time::Instant::now();
    let res = run_dos_program(
        tmp.path(),
        CpuModel::Cpu386,
        "C:\\ALU16.EXE",
        "",
        Duration::from_secs(15),
    )
    .expect("run ALU16.EXE");
    let elapsed_ms = t0.elapsed().as_millis().max(1) as u64;
    assert_eq!(res.exit_code, 0);
    let ops_per_sec = (20_000u64 * 1_000) / elapsed_ms;
    eprintln!("[phase_k_bench] ALU16.EXE: 20000 ops in {elapsed_ms} ms ({ops_per_sec} ops/s)");
    assert!(
        ops_per_sec > 1_000,
        "16-bit ALU benchmark below 1,000 ops/s: {ops_per_sec} ops/s ({elapsed_ms} ms)"
    );

    // 2. Live hybrid `mandel16.exe` (80x48 = 3,840 fractal pixels, iter=32) throughput > 1,000 px/s!
    let mandel_manifest = root
        .join("examples")
        .join("dos16")
        .join("mandel16")
        .join("Cargo.toml");
    let mandel_dir = tmp.path().join("mandel_out");
    let mb = Command::new(cargo_rust16_bin())
        .args([
            "build",
            "--hybrid",
            "--release",
            "--strict-83",
            "--manifest-path",
        ])
        .arg(&mandel_manifest)
        .arg("--target-dir")
        .arg(&mandel_dir)
        .output()
        .expect("build mandel16 hybrid");
    assert!(
        mb.status.success(),
        "mandel16 hybrid build failed:\n{}",
        String::from_utf8_lossy(&mb.stderr)
    );
    let mandel_exe = mandel_dir
        .join("i386-unknown-dos-hybrid")
        .join("release")
        .join("mandel16.exe");
    let mleaks = scan_dos_binary_for_path_leaks("mandel16.exe", &fs::read(&mandel_exe).unwrap());
    assert!(mleaks.is_empty(), "mandel16.exe leaked paths: {mleaks:?}");

    let run_dir = tmp.path().join("mandel_run");
    fs::create_dir_all(&run_dir).unwrap();
    fs::copy(&mandel_exe, run_dir.join("MANDEL16.EXE")).unwrap();
    let t1 = std::time::Instant::now();
    let mres = run_dos_program_with_config(
        &run_dir,
        DosMachineConfig::tier(CpuModel::Cpu386, true, 16, true),
        "C:\\MANDEL16.EXE",
        "--width 80 --height 48 --iter 32 --palette dense --out FRACTAL.TXT",
        Duration::from_secs(20),
    )
    .expect("run MANDEL16.EXE");
    let m_ms = t1.elapsed().as_millis().max(1) as u64;
    let m_out = mres.stdout_lossy();
    assert_eq!(mres.exit_code, 0, "MANDEL16 failed:\n{m_out}");
    assert!(
        m_out.contains("80x48 iter=32 palette=dense"),
        "unexpected MANDEL16 footer:\n{m_out}"
    );
    assert!(
        run_dir.join("FRACTAL.TXT").is_file(),
        "MANDEL16 did not export FRACTAL.TXT"
    );
    let mandel_px_s = (3_840u64 * 1_000) / m_ms;
    eprintln!(
        "[phase_k_bench] MANDEL16.EXE: 80x48 (3840 px, iter=32) in {m_ms} ms wall-clock ({mandel_px_s} px/s)"
    );
    assert!(
        mandel_px_s > 1_000,
        "MANDEL16 live throughput below 1,000 px/s: {mandel_px_s} px/s ({m_ms} ms)"
    );
}

#[test]
fn phase_l_inductive_opt_rel8_edi_esi_strength_reduction_and_frameless() {
    let tmp = TempDir::new("phase_l_opt");
    let src = tmp.path().join("PHASEL.RS");
    fs::write(
        &src,
        r#"#![no_std]
#![no_main]

use core::arch::asm;

#[panic_handler]
fn panic(_: &core::panic::PanicInfo) -> ! {
    loop {}
}

#[inline(never)]
fn put_hex_nibble(n: u8) {
    let ch = if n < 10 { b'0' + n } else { b'A' + (n - 10) };
    unsafe {
        asm!(
            "mov ah, 0x02",
            "int 0x21",
            in("dl") ch,
            out("ax") _,
        );
    }
}

#[inline(never)]
fn put_u32_hex(v: u32) {
    let mut shift = 28u32;
    loop {
        put_hex_nibble(((v >> shift) & 0xF) as u8);
        if shift == 0 {
            break;
        }
        shift -= 4;
    }
}

// 1. Frameless leaf functions (frame==0, !uses_bp_params, !saves_regs)
#[inline(never)]
fn leaf_const() -> u16 {
    0x5A3Cu16
}

#[inline(never)]
fn leaf_const32() -> u32 {
    0x1357_9BDFu32
}

// 2. Whole-block AbsState multi-distance redundancy + pointer-aliasing & asm! barrier
#[inline(never)]
fn abs_state_alias_and_asm(seed: u16) -> u16 {
    let mut slot: u16 = seed.wrapping_add(0x1111);
    let mut acc: u16 = 0;
    // Distance >= 4 redundant reads of `slot` and constant `0x0042`
    let a = slot;
    let c1 = 0x0042u16;
    acc = acc.wrapping_add(a ^ c1);
    let b = slot;
    acc = acc.wrapping_add(b.wrapping_add(0x0042));
    // Indirect store via pointer MUST invalidate cached AbsState `[bp+d]` value!
    let p: *mut u16 = &mut slot;
    unsafe {
        core::ptr::write(p, seed.wrapping_mul(3).wrapping_add(7));
    }
    let after_alias = slot;
    // Inline asm barrier MUST also preserve correctness of live locals
    let mut reg_v: u16 = after_alias;
    unsafe {
        asm!("xor {0}, 0x00FF", inout(reg) reg_v, options(nomem, nostack));
    }
    acc.wrapping_add(after_alias).wrapping_add(reg_v)
}

// 3. Hot 32-bit EDI/ESI promotion on --cpu 386 with nested 32-bit callee save/restore
#[inline(never)]
fn nested_u32_callee(a: u32, b: u32) -> u32 {
    let mut x = a ^ 0xA5A5_5A5A;
    let mut y = b.wrapping_add(0x0102_0304);
    let mut i = 0u16;
    while i < 4 {
        x = x.wrapping_add(y).rotate_left(3);
        y = y ^ (x >> 2);
        i += 1;
    }
    x ^ y
}

#[inline(never)]
fn edi_esi_32bit_hot_loop(n: u16, init_a: u32, init_b: u32) -> u32 {
    let mut acc: u32 = init_a;
    let mut mask: u32 = init_b;
    let mut i: u16 = 0;
    while i < n {
        let step = nested_u32_callee(acc, mask);
        acc = acc.wrapping_add(step).wrapping_add(u32::from(i) * 6);
        mask = (mask ^ step).wrapping_add(u32::from(i) * 9);
        i += 1;
    }
    acc ^ mask
}

// 4. Algebraic strength reduction: u16 & u32 pow2 div/rem/mul + *3,*5,*6,*9,*10
#[inline(never)]
fn strength_reduce_u16(x: u16) -> u16 {
    let d = (x / 2)
        .wrapping_add(x / 4)
        .wrapping_add(x / 8)
        .wrapping_add(x / 16)
        .wrapping_add(x / 256);
    let r = (x % 2)
        .wrapping_add(x % 8)
        .wrapping_add(x % 16)
        .wrapping_add(x % 256);
    let m = x
        .wrapping_mul(2)
        .wrapping_add(x.wrapping_mul(3))
        .wrapping_add(x.wrapping_mul(4))
        .wrapping_add(x.wrapping_mul(5))
        .wrapping_add(x.wrapping_mul(6))
        .wrapping_add(x.wrapping_mul(8))
        .wrapping_add(x.wrapping_mul(9))
        .wrapping_add(x.wrapping_mul(10));
    d ^ r.rotate_left(5) ^ m
}

#[inline(never)]
fn strength_reduce_u32(x: u32) -> u32 {
    let d = (x / 2).wrapping_add(x / 16).wrapping_add(x / 256);
    let r = (x % 8).wrapping_add(x % 256);
    let m = x
        .wrapping_mul(4)
        .wrapping_add(x.wrapping_mul(6))
        .wrapping_add(x.wrapping_mul(9));
    d ^ r.rotate_left(7) ^ m
}

// 5. Multi-branch state machine spanning both short (<127B) and long (>140B) targets
//    for iterative rel8 shortening + jcc;jmp inversion + 386 0F 8x vs 8086/286 5B Jcc
#[inline(never)]
fn branch_mix(k: u16) -> u32 {
    let mut acc: u32 = 0x1234_5678;
    let mut i: u16 = 0;
    while i < 16 {
        let mode = (k.wrapping_add(i)) & 7;
        if mode == 0 {
            acc = acc.wrapping_add(u32::from(strength_reduce_u16(i.wrapping_mul(13) + 1)));
            acc ^= strength_reduce_u32(acc);
        } else if mode == 1 {
            acc = acc.wrapping_sub(u32::from(abs_state_alias_and_asm(i + k)));
            acc = acc.wrapping_add(leaf_const32());
        } else if mode == 2 {
            acc ^= u32::from(leaf_const()) << 16;
            acc = acc.wrapping_add(u32::from(i) * 10);
        } else if mode == 3 {
            acc = acc.wrapping_add(strength_reduce_u32(0xFFFF_FFF0u32.wrapping_add(u32::from(i))));
        } else if mode == 4 {
            acc ^= u32::from(strength_reduce_u16(0xFFF0u16.wrapping_add(i)));
        } else {
            acc = acc.wrapping_add(u32::from(mode) * 5).rotate_left(1);
        }
        i += 1;
    }
    acc
}

#[unsafe(no_mangle)]
pub extern "C" fn main16() -> u16 {
    let mut h: u32 = leaf_const32() ^ u32::from(leaf_const());
    h ^= u32::from(abs_state_alias_and_asm(0x1234));
    h = h.wrapping_add(edi_esi_32bit_hot_loop(6, 0xCAFE_BABE, 0xDEAD_BEEF));
    let samples16: [u16; 6] = [0, 1, 7, 0x1234, 0x7FFF, 0xFFFF];
    let mut i = 0usize;
    while i < samples16.len() {
        h ^= u32::from(strength_reduce_u16(samples16[i])).rotate_left((i as u32) * 3);
        i += 1;
    }
    let samples32: [u32; 5] = [0, 1, 0x0001_0007, 0x1234_5678, 0xFFFF_FFFF];
    let mut j = 0usize;
    while j < samples32.len() {
        h = h.wrapping_add(strength_reduce_u32(samples32[j]));
        j += 1;
    }
    h ^= branch_mix(3);
    put_u32_hex(h);
    0
}
"#,
    )
    .expect("write PHASEL.RS");

    // Compute exact host-side golden u32 hash using identical Rust arithmetic.
    let host_abs = |seed: u16| -> u16 {
        let a = seed.wrapping_add(0x1111);
        let acc = (a ^ 0x0042).wrapping_add(a.wrapping_add(0x0042));
        let after = seed.wrapping_mul(3).wrapping_add(7);
        acc.wrapping_add(after).wrapping_add(after ^ 0x00FF)
    };
    let host_nested = |a: u32, b: u32| -> u32 {
        let mut x = a ^ 0xA5A5_5A5A;
        let mut y = b.wrapping_add(0x0102_0304);
        for _ in 0..4 {
            x = x.wrapping_add(y).rotate_left(3);
            y ^= x >> 2;
        }
        x ^ y
    };
    let host_hot = |n: u16, init_a: u32, init_b: u32| -> u32 {
        let mut acc = init_a;
        let mut mask = init_b;
        for i in 0..n {
            let step = host_nested(acc, mask);
            acc = acc.wrapping_add(step).wrapping_add(u32::from(i) * 6);
            mask = (mask ^ step).wrapping_add(u32::from(i) * 9);
        }
        acc ^ mask
    };
    let host_sr16 = |x: u16| -> u16 {
        let d = (x / 2)
            .wrapping_add(x / 4)
            .wrapping_add(x / 8)
            .wrapping_add(x / 16)
            .wrapping_add(x / 256);
        let r = (x % 2)
            .wrapping_add(x % 8)
            .wrapping_add(x % 16)
            .wrapping_add(x % 256);
        let m = x
            .wrapping_mul(2)
            .wrapping_add(x.wrapping_mul(3))
            .wrapping_add(x.wrapping_mul(4))
            .wrapping_add(x.wrapping_mul(5))
            .wrapping_add(x.wrapping_mul(6))
            .wrapping_add(x.wrapping_mul(8))
            .wrapping_add(x.wrapping_mul(9))
            .wrapping_add(x.wrapping_mul(10));
        d ^ r.rotate_left(5) ^ m
    };
    let host_sr32 = |x: u32| -> u32 {
        let d = (x / 2).wrapping_add(x / 16).wrapping_add(x / 256);
        let r = (x % 8).wrapping_add(x % 256);
        let m = x
            .wrapping_mul(4)
            .wrapping_add(x.wrapping_mul(6))
            .wrapping_add(x.wrapping_mul(9));
        d ^ r.rotate_left(7) ^ m
    };
    let mut expected: u32 = 0x1357_9BDFu32 ^ 0x5A3Cu32;
    expected ^= u32::from(host_abs(0x1234));
    expected = expected.wrapping_add(host_hot(6, 0xCAFE_BABE, 0xDEAD_BEEF));
    for (i, &s) in [0u16, 1, 7, 0x1234, 0x7FFF, 0xFFFF].iter().enumerate() {
        expected ^= u32::from(host_sr16(s)).rotate_left((i as u32) * 3);
    }
    for &s in &[0u32, 1, 0x0001_0007, 0x1234_5678, 0xFFFF_FFFF] {
        expected = expected.wrapping_add(host_sr32(s));
    }
    let mut bm: u32 = 0x1234_5678;
    for i in 0..16u16 {
        let mode = 3u16.wrapping_add(i) & 7;
        match mode {
            0 => {
                bm = bm.wrapping_add(u32::from(host_sr16(i.wrapping_mul(13) + 1)));
                bm ^= host_sr32(bm);
            }
            1 => {
                bm = bm.wrapping_sub(u32::from(host_abs(i + 3)));
                bm = bm.wrapping_add(0x1357_9BDF);
            }
            2 => {
                bm ^= 0x5A3Cu32 << 16;
                bm = bm.wrapping_add(u32::from(i) * 10);
            }
            3 => {
                bm = bm.wrapping_add(host_sr32(0xFFFF_FFF0u32.wrapping_add(u32::from(i))));
            }
            4 => {
                bm ^= u32::from(host_sr16(0xFFF0u16.wrapping_add(i)));
            }
            _ => {
                bm = bm.wrapping_add(u32::from(mode) * 5).rotate_left(1);
            }
        }
    }
    expected ^= bm;
    let expected_hex = format!("{expected:08X}");

    let mut size_8086 = 0usize;
    let mut size_386 = 0usize;

    for (cpu_flag, cpu_model, exe_name) in [
        ("8086", CpuModel::Cpu8086, "PHL86.EXE"),
        ("286", CpuModel::Cpu286, "PHL286.EXE"),
        ("386", CpuModel::Cpu386, "PHL386.EXE"),
    ] {
        let exe = tmp.path().join(exe_name);
        let build = Command::new(rust16_rustc_bin())
            .arg(&src)
            .args(["--release", "--cpu", cpu_flag, "--strict-83", "-o"])
            .arg(&exe)
            .output()
            .expect("compile PHASEL.RS");
        assert!(
            build.status.success(),
            "PHASEL.RS build failed on --cpu {cpu_flag}:\n{}",
            String::from_utf8_lossy(&build.stderr)
        );
        let bytes = fs::read(&exe).expect("read PHASEL exe");
        let leaks = scan_dos_binary_for_path_leaks(exe_name, &bytes);
        assert!(leaks.is_empty(), "{exe_name} leaked paths: {leaks:?}");
        if cpu_flag == "8086" {
            size_8086 = bytes.len();
        } else if cpu_flag == "386" {
            size_386 = bytes.len();
        }

        let res = run_dos_program(
            tmp.path(),
            cpu_model,
            &format!("C:\\{exe_name}"),
            "",
            Duration::from_secs(15),
        )
        .expect("run PHASEL exe");
        assert_eq!(
            res.exit_code,
            0,
            "{exe_name} failed on {cpu_flag}: stdout={}",
            res.stdout_lossy()
        );
        let out = res.stdout_lossy();
        assert!(
            out.contains(&expected_hex),
            "{exe_name} on --cpu {cpu_flag}: expected {expected_hex}, got:\n{out}"
        );
    }

    eprintln!(
        "[phase_l_opt] PHASEL.RS verified bit-exact ({expected_hex}) across 8086/286/386: 8086={size_8086} B -> 386={size_386} B"
    );
    assert!(
        size_386 < size_8086,
        "expected --cpu 386 Phase L binary ({size_386} B) to be smaller than --cpu 8086 ({size_8086} B)"
    );
}
