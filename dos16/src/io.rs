//! DOS handle I/O (`INT 21h/3Fh` & `40h`), `Stdout`/`Stderr`/`Stdin`,
//! [`DosError`], and `print!`/`println!`/`eprint!`/`eprintln!` macros.

use crate::raw::{self, Regs16};
use core::fmt;

/// Standard input DOS handle.
pub const STDIN_HANDLE: u16 = 0;
/// Standard output DOS handle.
pub const STDOUT_HANDLE: u16 = 1;
/// Standard error DOS handle.
pub const STDERR_HANDLE: u16 = 2;

/// DOS 2+ error code returned via `INT 21h` with `CF = 1`.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct DosError(pub u16);

impl DosError {
    pub const INVALID_FUNCTION: Self = Self(1);
    pub const FILE_NOT_FOUND: Self = Self(2);
    pub const PATH_NOT_FOUND: Self = Self(3);
    pub const TOO_MANY_OPEN_FILES: Self = Self(4);
    pub const ACCESS_DENIED: Self = Self(5);
    pub const INVALID_HANDLE: Self = Self(6);
    pub const OUT_OF_MEMORY: Self = Self(8);
    pub const INVALID_DRIVE: Self = Self(15);
    pub const NO_MORE_FILES: Self = Self(18);
    pub const WRITE_PROTECT: Self = Self(19);
    /// Path was empty, too long (`>= 128` bytes), or contained an interior NUL byte.
    pub const INVALID_PATH: Self = Self(0xFF01);
    /// `write_all` encountered a zero-byte write before completing the buffer.
    pub const WRITE_ZERO: Self = Self(0xFF02);

    /// Raw numeric DOS error code.
    #[inline]
    pub const fn code(self) -> u16 {
        self.0
    }

    /// Short human-readable description for common DOS error codes.
    pub const fn message(self) -> &'static str {
        match self.0 {
            1 => "invalid function",
            2 => "file not found",
            3 => "path not found",
            4 => "too many open files",
            5 => "access denied",
            6 => "invalid handle",
            8 => "insufficient memory",
            15 => "invalid drive",
            18 => "no more files",
            19 => "write protected",
            0xFF01 => "invalid path",
            0xFF02 => "write returned zero bytes",
            _ => "DOS error",
        }
    }
}

impl fmt::Display for DosError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} (code {})", self.message(), self.0)
    }
}

impl fmt::Debug for DosError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "DosError({}: {})", self.0, self.message())
    }
}

/// Write `buf` to a raw DOS file handle via `INT 21h/40h` (or the PM32 bounce
/// trampoline in 32-bit protected mode).
///
/// An empty buffer returns `Ok(0)` without invoking `INT 21h/40h` (which in DOS
/// would truncate the file at the current file pointer).
pub fn write_handle(handle: u16, buf: &[u8]) -> Result<usize, DosError> {
    if buf.is_empty() {
        return Ok(0);
    }
    #[cfg(all(target_pointer_width = "32", target_os = "none"))]
    {
        let ret = unsafe { raw::write_handle_raw_slice(handle, buf) };
        if ret < 0 {
            Err(DosError((-ret) as u16))
        } else {
            Ok(ret as usize)
        }
    }
    #[cfg(not(all(target_pointer_width = "32", target_os = "none")))]
    {
        let mut regs = Regs16::new();
        regs.ax = 0x4000;
        regs.bx = handle;
        regs.cx = buf.len().min(u16::MAX as usize) as u16;
        regs.dx = buf.as_ptr() as usize as u16;
        unsafe { raw::int21(&mut regs) };
        if regs.carry() {
            Err(DosError(regs.ax))
        } else {
            Ok(regs.ax as usize)
        }
    }
}

/// Write every byte in `buf` to a raw DOS handle.
pub fn write_handle_all(handle: u16, mut buf: &[u8]) -> Result<(), DosError> {
    while !buf.is_empty() {
        let n = write_handle(handle, buf)?;
        if n == 0 || n > buf.len() {
            return Err(DosError::WRITE_ZERO);
        }
        buf = &buf[n..];
    }
    Ok(())
}

/// Read up to `buf.len()` bytes from a raw DOS handle via `INT 21h/3Fh`
/// (automatically using the 4 KiB RM bounce buffer in 32-bit protected mode).
///
/// Returns `Ok(0)` on end-of-file.
pub fn read_handle(handle: u16, buf: &mut [u8]) -> Result<usize, DosError> {
    if buf.is_empty() {
        return Ok(0);
    }
    #[cfg(all(target_pointer_width = "32", target_os = "none"))]
    {
        let bounce_seg = raw::bounce_seg();
        let bounce_cap = raw::bounce_size().min(u16::MAX as usize);
        if bounce_cap == 0 {
            return Err(DosError::OUT_OF_MEMORY);
        }
        let chunk = buf.len().min(bounce_cap);
        let mut regs = Regs16::new();
        regs.ax = 0x3F00;
        regs.bx = handle;
        regs.cx = chunk as u16;
        regs.ds = bounce_seg;
        regs.dx = 0;
        unsafe { raw::int21(&mut regs) };
        if regs.carry() {
            return Err(DosError(regs.ax));
        }
        let n = (regs.ax as usize).min(chunk);
        unsafe { raw::rm_read(bounce_seg, 0, &mut buf[..n]) };
        Ok(n)
    }
    #[cfg(not(all(target_pointer_width = "32", target_os = "none")))]
    {
        let mut regs = Regs16::new();
        regs.ax = 0x3F00;
        regs.bx = handle;
        regs.cx = buf.len().min(u16::MAX as usize) as u16;
        regs.dx = buf.as_mut_ptr() as usize as u16;
        unsafe { raw::int21(&mut regs) };
        if regs.carry() {
            Err(DosError(regs.ax))
        } else {
            Ok(regs.ax as usize)
        }
    }
}

/// Write a UTF-8/ASCII string to `handle`, normalizing bare `\n` into `\r\n`
/// without doubling existing `\r\n` sequences.
fn write_str_dos_crlf(handle: u16, s: &str) -> Result<(), DosError> {
    let bytes = s.as_bytes();
    let mut start = 0usize;
    let mut i = 0usize;
    while i < bytes.len() {
        if bytes[i] == b'\n' && (i == 0 || bytes[i - 1] != b'\r') {
            if i > start {
                write_handle_all(handle, &bytes[start..i])?;
            }
            write_handle_all(handle, b"\r\n")?;
            start = i + 1;
        }
        i += 1;
    }
    if start < bytes.len() {
        write_handle_all(handle, &bytes[start..])?;
    }
    Ok(())
}

/// Handle to DOS standard output (file handle 1).
#[derive(Clone, Copy, Debug, Default)]
pub struct Stdout;

/// Handle to DOS standard error (file handle 2).
#[derive(Clone, Copy, Debug, Default)]
pub struct Stderr;

/// Handle to DOS standard input (file handle 0).
#[derive(Clone, Copy, Debug, Default)]
pub struct Stdin;

/// Acquire a handle to DOS standard output (handle 1).
#[inline]
pub const fn stdout() -> Stdout {
    Stdout
}

/// Acquire a handle to DOS standard error (handle 2).
#[inline]
pub const fn stderr() -> Stderr {
    Stderr
}

/// Acquire a handle to DOS standard input (handle 0).
#[inline]
pub const fn stdin() -> Stdin {
    Stdin
}

impl Stdout {
    /// Write raw bytes to stdout without newline translation.
    #[inline]
    pub fn write(&self, buf: &[u8]) -> Result<usize, DosError> {
        write_handle(STDOUT_HANDLE, buf)
    }

    /// Write all raw bytes to stdout without newline translation.
    #[inline]
    pub fn write_all(&self, buf: &[u8]) -> Result<(), DosError> {
        write_handle_all(STDOUT_HANDLE, buf)
    }

    /// Write text to stdout, normalizing bare `\n` to `\r\n`.
    #[inline]
    pub fn write_text(&self, s: &str) -> Result<(), DosError> {
        write_str_dos_crlf(STDOUT_HANDLE, s)
    }
}

impl fmt::Write for Stdout {
    #[inline]
    fn write_str(&mut self, s: &str) -> fmt::Result {
        write_str_dos_crlf(STDOUT_HANDLE, s).map_err(|_| fmt::Error)
    }
}

impl Stderr {
    /// Write raw bytes to stderr without newline translation.
    #[inline]
    pub fn write(&self, buf: &[u8]) -> Result<usize, DosError> {
        write_handle(STDERR_HANDLE, buf)
    }

    /// Write all raw bytes to stderr without newline translation.
    #[inline]
    pub fn write_all(&self, buf: &[u8]) -> Result<(), DosError> {
        write_handle_all(STDERR_HANDLE, buf)
    }

    /// Write text to stderr, normalizing bare `\n` to `\r\n`.
    #[inline]
    pub fn write_text(&self, s: &str) -> Result<(), DosError> {
        write_str_dos_crlf(STDERR_HANDLE, s)
    }
}

impl fmt::Write for Stderr {
    #[inline]
    fn write_str(&mut self, s: &str) -> fmt::Result {
        write_str_dos_crlf(STDERR_HANDLE, s).map_err(|_| fmt::Error)
    }
}

impl Stdin {
    /// Read up to `buf.len()` bytes from stdin (handle 0).
    #[inline]
    pub fn read(&self, buf: &mut [u8]) -> Result<usize, DosError> {
        read_handle(STDIN_HANDLE, buf)
    }
}

#[doc(hidden)]
pub fn _print(args: fmt::Arguments<'_>) {
    use fmt::Write;
    let _ = stdout().write_fmt(args);
}

#[doc(hidden)]
pub fn _print_nl() {
    let _ = write_handle_all(STDOUT_HANDLE, b"\r\n");
}

#[doc(hidden)]
pub fn _eprint(args: fmt::Arguments<'_>) {
    use fmt::Write;
    let _ = stderr().write_fmt(args);
}

#[doc(hidden)]
pub fn _eprint_nl() {
    let _ = write_handle_all(STDERR_HANDLE, b"\r\n");
}

/// Print formatted text to DOS stdout (handle 1).
#[macro_export]
macro_rules! print {
    ($($arg:tt)*) => {
        $crate::io::_print(core::format_args!($($arg)*))
    };
}

/// Print formatted text followed by a DOS CRLF newline (`\r\n`) to stdout (handle 1).
#[macro_export]
macro_rules! println {
    () => {
        $crate::io::_print_nl()
    };
    ($($arg:tt)*) => {{
        $crate::io::_print(core::format_args!($($arg)*));
        $crate::io::_print_nl();
    }};
}

/// Print formatted text to DOS stderr (handle 2).
#[macro_export]
macro_rules! eprint {
    ($($arg:tt)*) => {
        $crate::io::_eprint(core::format_args!($($arg)*))
    };
}

/// Print formatted text followed by a DOS CRLF newline (`\r\n`) to stderr (handle 2).
#[macro_export]
macro_rules! eprintln {
    () => {
        $crate::io::_eprint_nl()
    };
    ($($arg:tt)*) => {{
        $crate::io::_eprint(core::format_args!($($arg)*));
        $crate::io::_eprint_nl();
    }};
}
