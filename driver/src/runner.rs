//! Headless DOSBox-X runner for executing 16-bit DOS `.EXE` and `.COM` binaries,
//! capturing stdout (handle 1), stderr (handle 2), verbatim command-line args,
//! and exact DOS exit codes (`0..255`) via a pure-8086 `RUNWRAP.COM` shim.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use crate::paths::{find_dosbox_x, resolve_abs};

static STAGING_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(Debug, Clone)]
pub struct RunOptions {
    pub binary: PathBuf,
    pub guest_args: Vec<String>,
    pub cwd: Option<PathBuf>,
    pub cpu: String,
    pub fpu: bool,
    pub memsize_mb: Option<u32>,
    pub xms: bool,
    pub ems: bool,
    pub timeout_secs: u64,
    pub dosbox_override: Option<PathBuf>,
}

#[derive(Debug, Clone, Copy)]
pub struct DosboxMachine<'a> {
    pub cpu: &'a str,
    pub fpu: bool,
    pub memsize_mb: Option<u32>,
    pub xms: bool,
    pub ems: bool,
}

#[derive(Debug, Clone)]
pub struct RunResult {
    pub exit_code: u8,
    pub stdout: Vec<u8>,
    pub stderr: Vec<u8>,
}

pub fn dosbox_cputype(cpu: &str) -> &'static str {
    match cpu {
        "8086" | "8088" => "8086",
        "186" | "286" => "286",
        "386" => "386_slow",
        _ => "8086",
    }
}

/// Detect whether a DOS binary should be launched as `.COM` (no `MZ`/`ZM` header or `.com` ext).
pub fn is_com_binary(path: &Path, bytes: &[u8]) -> bool {
    if path
        .extension()
        .and_then(|s| s.to_str())
        .is_some_and(|e| e.eq_ignore_ascii_case("com"))
    {
        return true;
    }
    !(bytes.len() >= 2 && (&bytes[..2] == b"MZ" || &bytes[..2] == b"ZM"))
}

pub fn format_guest_tail(args: &[String]) -> Result<Vec<u8>, String> {
    let mut tail = Vec::new();
    for arg in args {
        if arg.bytes().any(|b| matches!(b, 0 | b'\r' | b'\n')) {
            return Err("DOS guest argument cannot contain NUL, CR, or LF bytes".into());
        }
        tail.push(b' ');
        if arg.contains(' ') || arg.contains('\t') || arg.is_empty() {
            tail.push(b'"');
            tail.extend_from_slice(arg.as_bytes());
            tail.push(b'"');
        } else {
            tail.extend_from_slice(arg.as_bytes());
        }
    }
    if tail.len() > 126 {
        return Err(format!(
            "DOS PSP command-line tail exceeds 126 bytes ({} bytes)",
            tail.len()
        ));
    }
    Ok(tail)
}

#[path = "runwrap.rs"]
mod runwrap;
use runwrap::build_runwrap_com;

fn validate_mount_path(label: &str, path: &Path) -> Result<String, String> {
    let s = path.to_string_lossy();
    if s.contains('"') || s.contains('\r') || s.contains('\n') {
        return Err(format!(
            "{label} mount path `{s}` contains unsupported quote or newline characters"
        ));
    }
    // Strip redundant trailing separators (except filesystem/drive roots like `/` or `C:\`)
    // so `mount c "..."` never passes a trailing `\"` into DOSBox-X's command parser.
    let mut trimmed = s.as_ref();
    while trimmed.len() > 1 && (trimmed.ends_with('\\') || trimmed.ends_with('/')) {
        if trimmed.len() == 3 && trimmed.as_bytes()[1] == b':' {
            break;
        }
        trimmed = &trimmed[..trimmed.len() - 1];
    }
    Ok(trimmed.to_string())
}

pub fn generate_dosbox_conf(
    c_mount: &Path,
    d_mount: Option<&Path>,
    machine: DosboxMachine<'_>,
    wrapper_cmd: &str,
) -> Result<String, String> {
    let c_str = validate_mount_path("C:", c_mount)?;
    let cputype = dosbox_cputype(machine.cpu);
    let default_memsize = if machine.xms {
        16
    } else if machine.ems || cputype.starts_with("386") {
        4
    } else {
        1
    };
    let memsize = machine.memsize_mb.unwrap_or(default_memsize);
    if memsize == 0 {
        return Err("DOSBox-X --memsize must be >= 1 MB".into());
    }
    let fpu_str = if machine.fpu { "true" } else { "false" };
    let xms_str = if machine.xms { "true" } else { "false" };
    // On cputype=8086, DOSBox-X defaults to 20-bit address wrap (clamping RAM to 1 MB)
    // leaving 0 KB free EMS unless an ISA LIM EMS board (`ems=emsboard`) and
    // `memalias=24` are enabled under `[dosbox]`.
    let ems_str = if !machine.ems {
        "false"
    } else if cputype == "8086" {
        "emsboard"
    } else {
        "true"
    };
    let memalias_line = if cputype == "8086" && machine.ems {
        "memalias=24\n"
    } else {
        ""
    };
    let mut autoexec = format!("mount c \"{c_str}\"\n");
    if let Some(d) = d_mount {
        let d_str = validate_mount_path("D:", d)?;
        autoexec.push_str(&format!("mount d \"{d_str}\"\n"));
    }
    autoexec.push_str("c:\n");
    autoexec.push_str(&format!("{wrapper_cmd}\n"));
    autoexec.push_str("exit\n");

    Ok(format!(
        "\
[sdl]
output=surface
autolock=false

[dosbox]
memsize={memsize}
{memalias_line}machine=vgaonly
fastbioslogo=true
startbanner=false

[cpu]
core=normal
cputype={cputype}
fpu={fpu_str}
cycles=max

[mixer]
nosound=true

[midi]
mpu401=none
mididevice=none

[sblaster]
sbtype=none

[gus]
gus=false

[speaker]
pcspeaker=false

[pci]
voodoo=false

[serial]
serial1=disabled
serial2=disabled

[parallel]
parallel1=disabled

[dos]
xms={xms_str}
ems={ems_str}
umb=false

[autoexec]
{autoexec}"
    ))
}

struct TempDirGuard(PathBuf);

impl TempDirGuard {
    fn create(prefix: &str) -> Result<Self, String> {
        let seq = STAGING_SEQ.fetch_add(1, Ordering::Relaxed);
        let stamp = SystemTime::now()
            .duration_since(UNIX_EPOCH)
            .map(|d| d.as_nanos())
            .unwrap_or(0);
        let dir =
            std::env::temp_dir().join(format!("{prefix}_{}_{}_{}", std::process::id(), seq, stamp));
        fs::create_dir_all(&dir)
            .map_err(|e| format!("creating staging dir {}: {e}", dir.display()))?;
        Ok(Self(dir))
    }

    fn path(&self) -> &Path {
        &self.0
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

pub fn run_in_dosbox(opts: &RunOptions) -> Result<RunResult, String> {
    crate::builder::validate_cpu(&opts.cpu)?;
    let dosbox = find_dosbox_x(opts.dosbox_override.as_deref()).ok_or_else(|| {
        "DOSBox-X not found. Install DOSBox-X or set DOSBOX_X=/path/to/dosbox-x(.exe).".to_string()
    })?;

    let bin_path = resolve_abs(&opts.binary)?;
    let bin_bytes =
        fs::read(&bin_path).map_err(|e| format!("reading binary {}: {e}", bin_path.display()))?;
    let is_com = is_com_binary(&bin_path, &bin_bytes);
    let prog_name = if is_com { "PROG.COM" } else { "PROG.EXE" };

    let staging = TempDirGuard::create("rust16_run")?;
    run_staged(&dosbox, staging.path(), prog_name, &bin_bytes, opts)
}

fn run_staged(
    dosbox: &Path,
    staging: &Path,
    prog_name: &str,
    bin_bytes: &[u8],
    opts: &RunOptions,
) -> Result<RunResult, String> {
    fs::write(staging.join(prog_name), bin_bytes)
        .map_err(|e| format!("staging {prog_name}: {e}"))?;

    let tail = format_guest_tail(&opts.guest_args)?;
    let (c_mount, d_mount, wrapper_cmd, prog_dos, out_dos, err_dos, code_dos) = match &opts.cwd {
        Some(cwd) => {
            let abs_cwd = resolve_abs(cwd)?;
            if !abs_cwd.is_dir() {
                return Err(format!(
                    "--cwd directory does not exist: {}",
                    abs_cwd.display()
                ));
            }
            (
                abs_cwd,
                Some(staging),
                "D:\\RUNWRAP.COM",
                format!("D:\\{prog_name}"),
                "D:\\OUT.TXT",
                "D:\\ERR.TXT",
                "D:\\CODE.BIN",
            )
        }
        None => (
            staging.to_path_buf(),
            None,
            "RUNWRAP.COM",
            prog_name.to_string(),
            "OUT.TXT",
            "ERR.TXT",
            "CODE.BIN",
        ),
    };

    let (wrap_bytes, _) = build_runwrap_com(&prog_dos, out_dos, err_dos, code_dos, &tail)?;
    fs::write(staging.join("RUNWRAP.COM"), wrap_bytes)
        .map_err(|e| format!("writing RUNWRAP.COM: {e}"))?;

    let conf_path = staging.join("dosbox.conf");
    let machine = DosboxMachine {
        cpu: &opts.cpu,
        fpu: opts.fpu,
        memsize_mb: opts.memsize_mb,
        xms: opts.xms,
        ems: opts.ems,
    };
    let conf_text = generate_dosbox_conf(&c_mount, d_mount, machine, wrapper_cmd)?;
    fs::write(&conf_path, conf_text).map_err(|e| format!("writing dosbox.conf: {e}"))?;

    let mut cmd = Command::new(dosbox);
    cmd.env("SDL_VIDEODRIVER", "dummy")
        .env("SDL_AUDIODRIVER", "dummy")
        .arg("-conf")
        .arg(&conf_path)
        .args([
            "-fastlaunch",
            "-nogui",
            "-silent",
            "-nopromptfolder",
            "-nolog",
        ])
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());

    let mut child = cmd
        .spawn()
        .map_err(|e| format!("spawning DOSBox-X ({}): {e}", dosbox.display()))?;

    let deadline = Instant::now() + Duration::from_secs(opts.timeout_secs.max(1));
    loop {
        match child.try_wait() {
            Ok(Some(_status)) => break,
            Ok(None) => {
                if Instant::now() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    return Err(format!(
                        "DOSBox-X timed out after {}s running {}",
                        opts.timeout_secs,
                        opts.binary.display()
                    ));
                }
                thread::sleep(Duration::from_millis(20));
            }
            Err(e) => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(format!("waiting for DOSBox-X: {e}"));
            }
        }
    }

    let stdout = fs::read(staging.join("OUT.TXT")).unwrap_or_default();
    let stderr = fs::read(staging.join("ERR.TXT")).unwrap_or_default();
    let code_path = staging.join("CODE.BIN");
    let code_bytes = fs::read(&code_path).map_err(|e| {
        format!(
            "DOSBox-X exited without writing exit code ({}): {e} (guest may have crashed or halted)",
            code_path.display()
        )
    })?;
    if code_bytes.len() < 2 {
        return Err(format!("truncated CODE.BIN ({} bytes)", code_bytes.len()));
    }
    let exit_code = code_bytes[0];
    let term_status = code_bytes[1];
    if term_status == 0xFF {
        return Err(format!(
            "DOS INT 21h/4Bh EXEC failed to launch {} (DOS error code 0x{exit_code:02X})",
            opts.binary.display()
        ));
    }

    Ok(RunResult {
        exit_code,
        stdout,
        stderr,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn runwrap_data_boundaries_leave_verified_code_and_parameter_block_unchanged() {
        let (empty, code_len) = build_runwrap_com("", "", "", "", &[]).unwrap();
        let prog = "P".repeat(63);
        let path = "D".repeat(31);
        let tail = [b'T'; 127];
        for n in 0..=126 {
            let (image, len) = build_runwrap_com(&prog, &path, &path, &path, &tail[..n]).unwrap();
            assert_eq!(len, code_len);
            assert_eq!(image[..0x100], empty[..0x100]);
            assert_eq!(image[0x220..], empty[0x220..]);
            for (offset, s) in [
                (0x100, &prog),
                (0x140, &path),
                (0x160, &path),
                (0x180, &path),
            ] {
                assert_eq!(&image[offset..offset + s.len()], s.as_bytes());
                assert_eq!(image[offset + s.len()], 0);
            }
            assert_eq!(image[0x1a0], n as u8);
            assert_eq!(image[0x1a1..0x1a1 + n], tail[..n]);
            assert_eq!(image[0x1a1 + n], b'\r');
        }
        assert!(build_runwrap_com("", "", "", "", &tail).is_err());
        let long = "X".repeat(32);
        assert!(build_runwrap_com(&long.repeat(2), "", "", "", &[]).is_err());
        assert!(build_runwrap_com("", &long, "", "", &[]).is_err());
        assert!(build_runwrap_com("", "", &long, "", &[]).is_err());
        assert!(build_runwrap_com("", "", "", &long, &[]).is_err());
    }

    #[test]
    fn runwrap_com_layout_is_valid() {
        let (img, code_len) = build_runwrap_com(
            "D:\\PROG.EXE",
            "D:\\OUT.TXT",
            "D:\\ERR.TXT",
            "D:\\CODE.BIN",
            b" hello \"world\"",
        )
        .unwrap();
        assert_eq!(img.len(), 0x0240);
        assert!(code_len <= 0x100);
        assert_eq!(&img[code_len - 5..code_len], &[0xb8, 0, 0x4c, 0xcd, 0x21]);
        assert_eq!(&img[0x0100..0x010B], b"D:\\PROG.EXE");
        assert_eq!(img[0x010B], 0);
        assert_eq!(&img[0x0140..0x014A], b"D:\\OUT.TXT");
        assert_eq!(&img[0x0160..0x016A], b"D:\\ERR.TXT");
        assert_eq!(&img[0x0180..0x018B], b"D:\\CODE.BIN");
        assert_eq!(img[0x01A0], 14);
        assert_eq!(&img[0x01A1..0x01AF], b" hello \"world\"");
        assert_eq!(img[0x01AF], b'\r');
        // EPB command tail offset = 0x02A0
        assert_eq!(u16::from_le_bytes([img[0x0222], img[0x0223]]), 0x02A0);
    }

    #[test]
    fn detects_com_vs_mz_binary() {
        assert!(!is_com_binary(Path::new("foo.exe"), b"MZ\x90\x00"));
        assert!(is_com_binary(Path::new("foo.com"), b"\xb8\x00\x4c\xcd\x21"));
        assert!(is_com_binary(Path::new("foo.bin"), b"\xb8\x00\x4c\xcd\x21"));
    }

    #[test]
    fn guest_tail_and_mount_path_validation() {
        assert!(format_guest_tail(&["ok".into(), "with space".into()]).is_ok());
        assert!(format_guest_tail(&["bad\rarg".into()]).is_err());
        assert!(format_guest_tail(&["bad\narg".into()]).is_err());
        assert!(format_guest_tail(&["bad\0arg".into()]).is_err());

        let m8086 = DosboxMachine {
            cpu: "8086",
            fpu: false,
            memsize_mb: Some(1),
            xms: false,
            ems: false,
        };
        let conf = generate_dosbox_conf(
            Path::new(r"C:\My Projects\rust 16\"),
            Some(Path::new(r"C:\Temp Dir\stage")),
            m8086,
            "D:\\RUNWRAP.COM",
        )
        .unwrap();
        assert!(conf.contains("mount c \"C:\\My Projects\\rust 16\"\n"));
        assert!(conf.contains("mount d \"C:\\Temp Dir\\stage\"\n"));
        assert!(conf.contains("memsize=1\n"));
        assert!(conf.contains("fpu=false\n"));
        assert!(conf.contains("xms=false\n"));
        assert!(conf.contains("ems=false\n"));

        let m8086_ems = DosboxMachine {
            cpu: "8086",
            fpu: true,
            memsize_mb: None,
            xms: false,
            ems: true,
        };
        let conf_ems =
            generate_dosbox_conf(Path::new(r"C:\"), None, m8086_ems, "RUNWRAP.COM").unwrap();
        assert!(conf_ems.contains("memsize=4\n"));
        assert!(conf_ems.contains("memalias=24\n"));
        assert!(conf_ems.contains("cputype=8086\n"));
        assert!(conf_ems.contains("xms=false\n"));
        assert!(conf_ems.contains("ems=emsboard\n"));

        let m286_ems = DosboxMachine {
            cpu: "286",
            fpu: true,
            memsize_mb: Some(4),
            xms: false,
            ems: true,
        };
        let conf286_ems =
            generate_dosbox_conf(Path::new(r"C:\"), None, m286_ems, "RUNWRAP.COM").unwrap();
        assert!(conf286_ems.contains("memsize=4\n"));
        assert!(!conf286_ems.contains("memalias="));
        assert!(conf286_ems.contains("ems=true\n"));

        let m386_xms = DosboxMachine {
            cpu: "386",
            fpu: true,
            memsize_mb: None,
            xms: true,
            ems: false,
        };
        let conf386 =
            generate_dosbox_conf(Path::new(r"C:\"), None, m386_xms, "RUNWRAP.COM").unwrap();
        assert!(conf386.contains("mount c \"C:\\\"\n"));
        assert!(conf386.contains("memsize=16\n"));
        assert!(conf386.contains("cputype=386_slow\n"));
        assert!(conf386.contains("fpu=true\n"));
        assert!(conf386.contains("xms=true\n"));
        assert!(conf386.contains("ems=false\n"));

        let bad_mem = DosboxMachine {
            cpu: "386",
            fpu: true,
            memsize_mb: Some(0),
            xms: false,
            ems: false,
        };
        assert!(generate_dosbox_conf(Path::new(r"C:\"), None, bad_mem, "RUNWRAP.COM").is_err());

        assert!(
            generate_dosbox_conf(Path::new("C:\\bad\"dir"), None, m8086, "RUNWRAP.COM").is_err()
        );
        assert!(
            generate_dosbox_conf(Path::new("C:\\bad\ndir"), None, m8086, "RUNWRAP.COM").is_err()
        );
    }

    #[test]
    fn temp_dir_guard_unique_and_cleans_up() {
        let p1;
        let p2;
        {
            let g1 = TempDirGuard::create("rust16_test_uniq").unwrap();
            let g2 = TempDirGuard::create("rust16_test_uniq").unwrap();
            p1 = g1.path().to_path_buf();
            p2 = g2.path().to_path_buf();
            assert_ne!(p1, p2);
            assert!(p1.is_dir());
            assert!(p2.is_dir());
        }
        assert!(!p1.exists());
        assert!(!p2.exists());
    }
}
