//! Classic ASCII Mandelbrot fractal renderer for native 16-bit real-mode DOS.
//!
//! Demonstrates idiomatic Rust compiled by `rust16` to pure 8086 machine code:
//! operator overloading (`Add`, `Mul`), trait objects (`Box<dyn Palette>`),
//! heap collections (`Vec`, `String`, `format!`), `f32`/`f64` math,
//! cooperative `async fn`/`.await`, 16-bit inline `asm!`, typed `Result`/`?`
//! error handling, CLI argument parsing, and RAII DOS file I/O.
//!
//! Usage:
//!   MANDEL16 [--width N] [--height N] [--iter N] [--palette classic|dense] [--out FILE]
#![no_std]
#![no_main]

extern crate alloc;

use alloc::boxed::Box;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::arch::asm;
use core::fmt::{self, Write as _};
use core::ops::{Add, Mul};
use dos16::fs::{DosError, File};
use dos16::{env, fpu, heap, println, task, time};

dos16::entry!(main);

/// Real-mode segment registers read directly from the 8086 CPU.
#[derive(Clone, Copy, Debug)]
struct CpuSegments {
    cs: u16,
    ds: u16,
    ss: u16,
}

fn read_cpu_segments() -> CpuSegments {
    let (cs, ds, ss): (u16, u16, u16);
    unsafe {
        asm!(
            "mov ax, cs",
            "mov cx, ds",
            "mov dx, ss",
            out("ax") cs,
            out("cx") ds,
            out("dx") ss,
            options(nomem, nostack),
        );
    }
    CpuSegments { cs, ds, ss }
}

/// Complex number in single-precision IEEE-754 floating point.
#[derive(Clone, Copy, Debug, Default)]
struct Complex {
    re: f32,
    im: f32,
}

impl Complex {
    const fn new(re: f32, im: f32) -> Self {
        Self { re, im }
    }

    #[inline]
    fn norm_sq(self) -> f32 {
        fpu::f32_add(
            fpu::f32_mul(self.re, self.re),
            fpu::f32_mul(self.im, self.im),
        )
    }
}

impl Add for Complex {
    type Output = Self;

    #[inline]
    fn add(self, rhs: Self) -> Self {
        Self::new(fpu::f32_add(self.re, rhs.re), fpu::f32_add(self.im, rhs.im))
    }
}

impl Mul for Complex {
    type Output = Self;

    #[inline]
    fn mul(self, rhs: Self) -> Self {
        Self::new(
            fpu::f32_sub(fpu::f32_mul(self.re, rhs.re), fpu::f32_mul(self.im, rhs.im)),
            fpu::f32_add(fpu::f32_mul(self.re, rhs.im), fpu::f32_mul(self.im, rhs.re)),
        )
    }
}

/// Compute Mandelbrot escape iteration count, or `None` if `c` stays bounded.
fn escape_time(c: Complex, max_iter: u16) -> Option<u16> {
    let mut z = Complex::default();
    for iter in 0..max_iter {
        if z.norm_sq() > 4.0 {
            return Some(iter);
        }
        z = z * z + c;
    }
    None
}

/// Pluggable ASCII shading palette dispatched dynamically via `Box<dyn Palette>`.
trait Palette {
    fn name(&self) -> &'static str;
    fn sample(&self, escaped: Option<u16>, max_iter: u16) -> char;
}

struct ClassicPalette;
struct DensePalette;

impl Palette for ClassicPalette {
    fn name(&self) -> &'static str {
        "classic"
    }

    fn sample(&self, escaped: Option<u16>, max_iter: u16) -> char {
        const RAMP: &[u8] = b" .:-=+*#%";
        match escaped {
            None => '@',
            Some(iter) => {
                let idx = ((iter as usize) * RAMP.len()) / (max_iter as usize).max(1);
                RAMP[idx.min(RAMP.len() - 1)] as char
            }
        }
    }
}

impl Palette for DensePalette {
    fn name(&self) -> &'static str {
        "dense"
    }

    fn sample(&self, escaped: Option<u16>, max_iter: u16) -> char {
        const RAMP: &[u8] = b" .'`^\",:;Il!i~+_-?][}{1)(|/tfjrxnuvczXYUJCLQ0OZmwqpdbkhao*#MW&8%B$";
        match escaped {
            None => '@',
            Some(iter) => {
                let idx = ((iter as usize) * RAMP.len()) / (max_iter as usize).max(1);
                RAMP[idx.min(RAMP.len() - 1)] as char
            }
        }
    }
}

/// Application error supporting `?` propagation across CLI parsing and DOS I/O.
enum AppError {
    Usage(&'static str),
    Dos(DosError),
}

impl From<DosError> for AppError {
    fn from(err: DosError) -> Self {
        Self::Dos(err)
    }
}

impl fmt::Display for AppError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Usage(msg) => write!(f, "{msg}"),
            Self::Dos(err) => write!(f, "DOS I/O error: {err}"),
        }
    }
}

struct Config {
    width: usize,
    height: usize,
    max_iter: u16,
    center_x: f64,
    center_y: f64,
    span_x: f64,
    dense: bool,
    out_path: Option<String>,
}

impl Default for Config {
    fn default() -> Self {
        Self {
            width: 64,
            height: 21,
            max_iter: 24,
            center_x: -0.5,
            center_y: 0.0,
            span_x: 3.0,
            dense: false,
            out_path: None,
        }
    }
}

fn parse_u16(s: &str, err: &'static str) -> Result<u16, AppError> {
    s.parse::<u16>().map_err(|_| AppError::Usage(err))
}

fn parse_args() -> Result<Config, AppError> {
    let args = env::args();
    let mut cfg = Config::default();
    let mut i = 0usize;

    while i < args.len() {
        let flag = args.get(i).unwrap_or("");
        if flag.eq_ignore_ascii_case("--width") {
            let val = args
                .get(i + 1)
                .ok_or(AppError::Usage("missing value for --width"))?;
            let w = parse_u16(val, "invalid --width")? as usize;
            if !(16..=80).contains(&w) {
                return Err(AppError::Usage("--width must be between 16 and 80"));
            }
            cfg.width = w;
            i += 2;
        } else if flag.eq_ignore_ascii_case("--height") {
            let val = args
                .get(i + 1)
                .ok_or(AppError::Usage("missing value for --height"))?;
            let h = parse_u16(val, "invalid --height")? as usize;
            if !(8..=48).contains(&h) {
                return Err(AppError::Usage("--height must be between 8 and 48"));
            }
            cfg.height = h;
            i += 2;
        } else if flag.eq_ignore_ascii_case("--iter") {
            let val = args
                .get(i + 1)
                .ok_or(AppError::Usage("missing value for --iter"))?;
            let it = parse_u16(val, "invalid --iter")?;
            if !(4..=256).contains(&it) {
                return Err(AppError::Usage("--iter must be between 4 and 256"));
            }
            cfg.max_iter = it;
            i += 2;
        } else if flag.eq_ignore_ascii_case("--palette") {
            let val = args
                .get(i + 1)
                .ok_or(AppError::Usage("missing value for --palette"))?;
            if val.eq_ignore_ascii_case("classic") {
                cfg.dense = false;
            } else if val.eq_ignore_ascii_case("dense") {
                cfg.dense = true;
            } else {
                return Err(AppError::Usage("--palette must be 'classic' or 'dense'"));
            }
            i += 2;
        } else if flag.eq_ignore_ascii_case("--out") {
            let val = args
                .get(i + 1)
                .ok_or(AppError::Usage("missing value for --out"))?;
            cfg.out_path = Some(String::from(val));
            i += 2;
        } else {
            return Err(AppError::Usage(
                "usage: mandel16 [--width N] [--height N] [--iter N] [--palette classic|dense] [--out FILE]",
            ));
        }
    }

    Ok(cfg)
}

/// Cooperatively render the Mandelbrot frame scanline by scanline.
async fn render_frame(cfg: &Config, palette: &dyn Palette) -> Vec<String> {
    let re_min = (cfg.center_x - cfg.span_x * 0.5) as f32;
    let re_step = (cfg.span_x / (cfg.width - 1) as f64) as f32;
    let span_y = cfg.span_x * 0.78;
    let im_max = (cfg.center_y + span_y * 0.5) as f32;
    let im_step = (span_y / (cfg.height - 1) as f64) as f32;

    let mut rows = Vec::with_capacity(cfg.height);
    for row in 0..cfg.height {
        let im = im_max - (row as f32) * im_step;
        let line: String = (0..cfg.width)
            .map(|col| {
                let re = re_min + (col as f32) * re_step;
                let escaped = escape_time(Complex::new(re, im), cfg.max_iter);
                palette.sample(escaped, cfg.max_iter)
            })
            .collect();
        rows.push(line);
        task::yield_now().await;
    }
    rows
}

fn export_frame(path: &str, header: &str, rows: &[String], footer: &str) -> Result<(), AppError> {
    let mut file = File::create(path)?;
    let _ = write!(file, "{header}\r\n");
    for line in rows {
        let _ = write!(file, "{line}\r\n");
    }
    let _ = write!(file, "{footer}\r\n");
    // `file` closes automatically on Drop via INT 21h/3Eh.
    Ok(())
}

fn main() -> Result<(), AppError> {
    let cfg = parse_args()?;
    let (dos_major, dos_minor) = env::dos_version();
    let segs = read_cpu_segments();
    let palette: Box<dyn Palette> = if cfg.dense {
        Box::new(DensePalette)
    } else {
        Box::new(ClassicPalette)
    };

    let t0 = time::bios_ticks();
    let rows = task::block_on(render_frame(&cfg, palette.as_ref()));
    let ticks = time::bios_ticks().wrapping_sub(t0);
    let mem = heap::stats();

    let mode = env::runtime_mode().as_str();
    let fpu_label = if env::has_x87() { "x87" } else { "soft" };
    let header = format!(
        "mandel16 | Native 16-bit Rust on DOS {}.{:02} | CS={:04X} DS={:04X} SS={:04X} | {} fpu={}",
        dos_major, dos_minor, segs.cs, segs.ds, segs.ss, mode, fpu_label
    );
    let footer = format!(
        "viewport=({:.2}, {:.2}) span={:.2} | {}x{} iter={} palette={} | ticks={} | heap={}/{} B",
        cfg.center_x,
        cfg.center_y,
        cfg.span_x,
        cfg.width,
        cfg.height,
        cfg.max_iter,
        palette.name(),
        ticks,
        mem.used_bytes,
        mem.total_bytes
    );

    println!("{header}");
    for line in &rows {
        println!("{line}");
    }
    println!("{footer}");

    if let Some(ref path) = cfg.out_path {
        export_frame(path, &header, &rows, &footer)?;
        println!("saved frame to {path}");
    }

    Ok(())
}
