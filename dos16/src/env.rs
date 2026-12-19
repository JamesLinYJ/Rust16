//! DOS process environment: PSP command-line arguments, DOS version, current drive, and exit.

use crate::raw::{self, Regs16};

const MAX_ARGS: usize = 64;

/// Zero-allocation parsed DOS command-line arguments read from the PSP command tail.
///
/// Note that the DOS PSP tail (`PSP:0080..0100`) contains only arguments passed
/// after the executable name, so `args.get(0)` is the first command-line argument.
pub struct Args {
    buf: [u8; 128],
    spans: [(u8, u8); MAX_ARGS],
    count: u8,
}

impl Args {
    /// Parse arguments from a raw command-tail byte slice (excluding the length byte).
    ///
    /// Supports ASCII whitespace delimiters (`' '`, `'\t'`) and double-quoted
    /// arguments (`"hello world"`).
    pub fn parse_tail(tail: &[u8]) -> Self {
        let mut buf = [0u8; 128];
        let mut spans = [(0u8, 0u8); MAX_ARGS];
        let mut count = 0usize;

        // DOS PSP command tails terminate at the first CR, LF, or NUL within 127 bytes.
        let cap = tail.len().min(127);
        let mut end = 0usize;
        while end < cap && !matches!(tail[end], b'\r' | b'\n' | 0) {
            end += 1;
        }

        let mut i = 0usize;
        let mut out = 0usize;
        while i < end && count < MAX_ARGS {
            while i < end && matches!(tail[i], b' ' | b'\t') {
                i += 1;
            }
            if i >= end {
                break;
            }
            let start = out;
            let mut in_quotes = false;
            while i < end {
                let b = tail[i];
                if b == b'"' {
                    in_quotes = !in_quotes;
                    i += 1;
                    continue;
                }
                if !in_quotes && matches!(b, b' ' | b'\t') {
                    break;
                }
                if out < buf.len() {
                    buf[out] = b;
                    out += 1;
                }
                i += 1;
            }
            spans[count] = (start as u8, (out - start) as u8);
            count += 1;
        }

        Self {
            buf,
            spans,
            count: count as u8,
        }
    }

    /// Number of parsed arguments.
    #[inline]
    pub const fn len(&self) -> usize {
        self.count as usize
    }

    /// Returns `true` if no command-line arguments were provided.
    #[inline]
    pub const fn is_empty(&self) -> bool {
        self.count == 0
    }

    /// Get argument `index` as raw bytes.
    pub fn get_bytes(&self, index: usize) -> Option<&[u8]> {
        if index >= self.count as usize {
            return None;
        }
        let (start, len) = self.spans[index];
        let s = start as usize;
        let e = s + (len as usize);
        Some(&self.buf[s..e])
    }

    /// Get argument `index` as `&str` (returns `None` if out of bounds or invalid UTF-8).
    #[inline]
    pub fn get(&self, index: usize) -> Option<&str> {
        let bytes = self.get_bytes(index)?;
        core::str::from_utf8(bytes).ok()
    }

    /// Borrow an iterator yielding each valid UTF-8 argument as `&str`.
    #[inline]
    pub fn iter(&self) -> ArgsIter<'_> {
        ArgsIter { args: self, idx: 0 }
    }

    /// Borrow an exact-size iterator yielding each raw argument byte slice.
    #[inline]
    pub fn iter_bytes(&self) -> ArgsBytesIter<'_> {
        ArgsBytesIter { args: self, idx: 0 }
    }
}

/// Iterator over parsed [`Args`] yielding `&str` slices.
pub struct ArgsIter<'a> {
    args: &'a Args,
    idx: usize,
}

impl<'a> Iterator for ArgsIter<'a> {
    type Item = &'a str;

    fn next(&mut self) -> Option<Self::Item> {
        while self.idx < self.args.len() {
            let cur = self.idx;
            self.idx += 1;
            if let Some(s) = self.args.get(cur) {
                return Some(s);
            }
        }
        None
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.args.len().saturating_sub(self.idx);
        (0, Some(rem))
    }
}

/// Exact-size iterator over parsed [`Args`] yielding raw `&[u8]` slices.
pub struct ArgsBytesIter<'a> {
    args: &'a Args,
    idx: usize,
}

impl<'a> Iterator for ArgsBytesIter<'a> {
    type Item = &'a [u8];

    fn next(&mut self) -> Option<Self::Item> {
        if self.idx >= self.args.len() {
            return None;
        }
        let cur = self.idx;
        self.idx += 1;
        self.args.get_bytes(cur)
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let rem = self.args.len().saturating_sub(self.idx);
        (rem, Some(rem))
    }
}

impl ExactSizeIterator for ArgsBytesIter<'_> {}

impl<'a> IntoIterator for &'a Args {
    type Item = &'a str;
    type IntoIter = ArgsIter<'a>;

    #[inline]
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// CPU execution mode reported by the active `rust16` runtime.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RuntimeMode {
    /// 16-bit real-mode x86 (`8086` / `80186` / `80286` / `386+` RM fallback).
    RealMode16,
    /// 32-bit flat protected-mode `i386+` backed by XMS extended memory.
    ProtectedMode32,
}

impl RuntimeMode {
    /// Short human-readable label (`"RM16"` or `"PM32"`).
    #[inline]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::RealMode16 => "RM16",
            Self::ProtectedMode32 => "PM32",
        }
    }
}

/// Query whether this process is running in 32-bit protected mode or 16-bit real mode.
#[inline]
pub fn runtime_mode() -> RuntimeMode {
    if raw::is_pm32() {
        RuntimeMode::ProtectedMode32
    } else {
        RuntimeMode::RealMode16
    }
}

/// Query whether a hardware x87 FPU (`8087` / `287` / `387+`) was detected at startup.
#[inline]
pub fn has_x87() -> bool {
    raw::has_x87()
}

/// Read and parse the current DOS process's command-line arguments from the PSP.
pub fn args() -> Args {
    let mut raw_tail = [0u8; 128];
    let psp = raw::psp_seg();
    unsafe {
        raw::rm_read(psp, 0x0080, &mut raw_tail);
    }
    let len = (raw_tail[0] as usize).min(127);
    Args::parse_tail(&raw_tail[1..1 + len])
}

/// Query the MS-DOS / FreeDOS / DOSBox version `(major, minor)` via `INT 21h/30h`.
pub fn dos_version() -> (u8, u8) {
    let mut regs = Regs16::new();
    regs.ax = 0x3000;
    unsafe { raw::int21(&mut regs) };
    (regs.al(), regs.ah())
}

/// Query the current default drive index (`0 = A:`, `1 = B:`, `2 = C:`, ...) via `INT 21h/19h`.
pub fn current_drive() -> u8 {
    let mut regs = Regs16::new();
    regs.ax = 0x1900;
    unsafe { raw::int21(&mut regs) };
    regs.al()
}

/// Terminate the process immediately with DOS `ERRORLEVEL = code`, first
/// releasing any tracked 16-bit XMS/EMS handles so zero extended memory leaks.
#[inline]
pub fn exit(code: u8) -> ! {
    crate::extmem::release_all_handles();
    raw::exit(code)
}
