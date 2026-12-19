//! DOS 2+ file and directory operations (`INT 21h/39h–56h`).
//!
//! [`File`] is a safe RAII wrapper around a DOS file handle that automatically
//! closes the handle in [`Drop`] via `INT 21h/3Eh`. [`read_dir`] iterates
//! matching entries using a stack-local DTA while saving and restoring DOS's
//! active DTA around each syscall.

pub use crate::io::DosError;
use crate::io::{read_handle, write_handle, write_handle_all};
use crate::raw::{self, Regs16};
use core::fmt;

/// Maximum DOS ASCIIZ path length including trailing NUL byte.
pub const MAX_PATH: usize = 128;

/// DOS file attribute bitflags.
pub const ATTR_READ_ONLY: u8 = 0x01;
pub const ATTR_HIDDEN: u8 = 0x02;
pub const ATTR_SYSTEM: u8 = 0x04;
pub const ATTR_VOLUME: u8 = 0x08;
pub const ATTR_DIRECTORY: u8 = 0x10;
pub const ATTR_ARCHIVE: u8 = 0x20;

/// Access mode for [`File::open_mode`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum OpenMode {
    ReadOnly = 0,
    WriteOnly = 1,
    ReadWrite = 2,
}

/// Seek origin and displacement for [`File::seek`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SeekFrom {
    Start(u32),
    End(i32),
    Current(i32),
}

/// Non-overlapping offsets inside the 4 KiB PM32 real-mode bounce buffer.
const BOUNCE_PATH0_OFF: u16 = 0x0000;
const BOUNCE_PATH1_OFF: u16 = 0x0080;
#[cfg(all(target_pointer_width = "32", target_os = "none"))]
const BOUNCE_DTA_OFF: u16 = 0x0100;

/// Validate and NUL-terminate `path` into `out`, returning `(rm_seg, rm_off)`
/// suitable for DOS `INT 21h`.
///
/// On 16-bit RM this points directly to `out` in `DGROUP`.
/// On 32-bit PM this stages the ASCIIZ path into `bounce_seg:bounce_off`.
fn stage_path(
    path: &str,
    out: &mut [u8; MAX_PATH],
    bounce_off: u16,
) -> Result<(u16, u16), DosError> {
    let bytes = path.as_bytes();
    if bytes.is_empty() || bytes.len() >= MAX_PATH {
        return Err(DosError::INVALID_PATH);
    }
    let mut i = 0usize;
    while i < bytes.len() {
        let b = bytes[i];
        if b == 0 {
            return Err(DosError::INVALID_PATH);
        }
        out[i] = b;
        i += 1;
    }
    out[bytes.len()] = 0;

    #[cfg(all(target_pointer_width = "32", target_os = "none"))]
    {
        let seg = raw::bounce_seg();
        unsafe { raw::rm_write(seg, bounce_off, &out[..=bytes.len()]) };
        Ok((seg, bounce_off))
    }
    #[cfg(not(all(target_pointer_width = "32", target_os = "none")))]
    {
        let _ = bounce_off;
        Ok((raw::ds_seg(), out.as_ptr() as usize as u16))
    }
}

/// An open DOS file handle, automatically closed on drop.
pub struct File {
    handle: u16,
}

impl File {
    /// Open an existing file for reading (`INT 21h/3Dh`, `AL = 0`).
    #[inline]
    pub fn open(path: &str) -> Result<Self, DosError> {
        Self::open_mode(path, OpenMode::ReadOnly)
    }

    /// Open an existing file with the specified [`OpenMode`] (`INT 21h/3Dh`).
    pub fn open_mode(path: &str, mode: OpenMode) -> Result<Self, DosError> {
        let mut buf = [0u8; MAX_PATH];
        let (seg, off) = stage_path(path, &mut buf, BOUNCE_PATH0_OFF)?;
        let mut regs = Regs16::new();
        regs.set_ax_bytes(0x3D, mode as u8);
        regs.ds = seg;
        regs.dx = off;
        unsafe { raw::int21(&mut regs) };
        if regs.carry() {
            Err(DosError(regs.ax))
        } else {
            Ok(Self { handle: regs.ax })
        }
    }

    /// Create a new file or truncate an existing file for reading/writing
    /// (`INT 21h/3Ch`, normal attributes).
    #[inline]
    pub fn create(path: &str) -> Result<Self, DosError> {
        Self::create_with_attr(path, 0)
    }

    /// Create or truncate a file with explicit DOS attribute flags (`INT 21h/3Ch`).
    pub fn create_with_attr(path: &str, attr: u16) -> Result<Self, DosError> {
        let mut buf = [0u8; MAX_PATH];
        let (seg, off) = stage_path(path, &mut buf, BOUNCE_PATH0_OFF)?;
        let mut regs = Regs16::new();
        regs.ax = 0x3C00;
        regs.cx = attr;
        regs.ds = seg;
        regs.dx = off;
        unsafe { raw::int21(&mut regs) };
        if regs.carry() {
            Err(DosError(regs.ax))
        } else {
            Ok(Self { handle: regs.ax })
        }
    }

    /// Open an existing file read/write, creating it if it does not exist.
    pub fn open_or_create(path: &str) -> Result<Self, DosError> {
        match Self::open_mode(path, OpenMode::ReadWrite) {
            Ok(file) => Ok(file),
            Err(DosError::FILE_NOT_FOUND) => Self::create(path),
            Err(e) => Err(e),
        }
    }

    /// Raw DOS 16-bit file handle.
    #[inline]
    pub const fn raw_handle(&self) -> u16 {
        self.handle
    }

    /// Read up to `buf.len()` bytes (`INT 21h/3Fh`). Returns `Ok(0)` at EOF.
    #[inline]
    pub fn read(&mut self, buf: &mut [u8]) -> Result<usize, DosError> {
        read_handle(self.handle, buf)
    }

    /// Repeatedly read until EOF or `buf` is filled, returning total bytes read.
    pub fn read_to_buf(&mut self, buf: &mut [u8]) -> Result<usize, DosError> {
        let mut total = 0usize;
        while total < buf.len() {
            let n = self.read(&mut buf[total..])?;
            if n == 0 {
                break;
            }
            total += n;
        }
        Ok(total)
    }

    /// Write up to `buf.len()` bytes (`INT 21h/40h`).
    #[inline]
    pub fn write(&mut self, buf: &[u8]) -> Result<usize, DosError> {
        write_handle(self.handle, buf)
    }

    /// Write the entire `buf` to the file.
    #[inline]
    pub fn write_all(&mut self, buf: &[u8]) -> Result<(), DosError> {
        write_handle_all(self.handle, buf)
    }

    /// Truncate (or extend) the file to the current file position (`INT 21h/40h`, `CX = 0`).
    pub fn truncate_at_pos(&mut self) -> Result<(), DosError> {
        let mut regs = Regs16::new();
        regs.ax = 0x4000;
        regs.bx = self.handle;
        regs.cx = 0;
        regs.dx = 0;
        unsafe { raw::int21(&mut regs) };
        if regs.carry() {
            Err(DosError(regs.ax))
        } else {
            Ok(())
        }
    }

    /// Seek to `pos` via `INT 21h/42h`, returning the new absolute offset from start.
    pub fn seek(&mut self, pos: SeekFrom) -> Result<u32, DosError> {
        let (origin, raw_off): (u8, u32) = match pos {
            SeekFrom::Start(n) => (0, n),
            SeekFrom::Current(n) => (1, n as u32),
            SeekFrom::End(n) => (2, n as u32),
        };
        let mut regs = Regs16::new();
        regs.set_ax_bytes(0x42, origin);
        regs.bx = self.handle;
        regs.cx = (raw_off >> 16) as u16;
        regs.dx = raw_off as u16;
        unsafe { raw::int21(&mut regs) };
        if regs.carry() {
            Err(DosError(regs.ax))
        } else {
            Ok(((regs.dx as u32) << 16) | (regs.ax as u32))
        }
    }

    /// Query the total byte length of the file without changing the current offset.
    pub fn file_size(&mut self) -> Result<u32, DosError> {
        let cur = self.seek(SeekFrom::Current(0))?;
        let end = self.seek(SeekFrom::End(0))?;
        self.seek(SeekFrom::Start(cur))?;
        Ok(end)
    }

    /// Close the file explicitly and surface any DOS close error.
    pub fn close(mut self) -> Result<(), DosError> {
        let handle = self.handle;
        self.handle = u16::MAX;
        close_handle(handle)
    }
}

fn close_handle(handle: u16) -> Result<(), DosError> {
    if handle == u16::MAX {
        return Ok(());
    }
    let mut regs = Regs16::new();
    regs.ax = 0x3E00;
    regs.bx = handle;
    unsafe { raw::int21(&mut regs) };
    if regs.carry() {
        Err(DosError(regs.ax))
    } else {
        Ok(())
    }
}

impl Drop for File {
    fn drop(&mut self) {
        if self.handle != u16::MAX {
            let _ = close_handle(self.handle);
            self.handle = u16::MAX;
        }
    }
}

impl fmt::Write for File {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        self.write_all(s.as_bytes()).map_err(|_| fmt::Error)
    }
}

/// Delete a file (`INT 21h/41h`).
pub fn remove_file(path: &str) -> Result<(), DosError> {
    let mut buf = [0u8; MAX_PATH];
    let (seg, off) = stage_path(path, &mut buf, BOUNCE_PATH0_OFF)?;
    let mut regs = Regs16::new();
    regs.ax = 0x4100;
    regs.ds = seg;
    regs.dx = off;
    unsafe { raw::int21(&mut regs) };
    if regs.carry() {
        Err(DosError(regs.ax))
    } else {
        Ok(())
    }
}

/// Rename or move a file (`INT 21h/56h`, `DS:DX = from`, `ES:DI = to`).
pub fn rename(from: &str, to: &str) -> Result<(), DosError> {
    let mut from_buf = [0u8; MAX_PATH];
    let mut to_buf = [0u8; MAX_PATH];
    let (from_seg, from_off) = stage_path(from, &mut from_buf, BOUNCE_PATH0_OFF)?;
    let (to_seg, to_off) = stage_path(to, &mut to_buf, BOUNCE_PATH1_OFF)?;
    let mut regs = Regs16::new();
    regs.ax = 0x5600;
    regs.ds = from_seg;
    regs.dx = from_off;
    regs.es = to_seg;
    regs.di = to_off;
    unsafe { raw::int21(&mut regs) };
    if regs.carry() {
        Err(DosError(regs.ax))
    } else {
        Ok(())
    }
}

/// Query DOS file attributes (`INT 21h/43h`, `AL = 0`).
pub fn attributes(path: &str) -> Result<u16, DosError> {
    let mut buf = [0u8; MAX_PATH];
    let (seg, off) = stage_path(path, &mut buf, BOUNCE_PATH0_OFF)?;
    let mut regs = Regs16::new();
    regs.ax = 0x4300;
    regs.ds = seg;
    regs.dx = off;
    unsafe { raw::int21(&mut regs) };
    if regs.carry() {
        Err(DosError(regs.ax))
    } else {
        Ok(regs.cx)
    }
}

/// Return `true` if `path` exists according to DOS `INT 21h/43h`.
#[inline]
pub fn exists(path: &str) -> bool {
    attributes(path).is_ok()
}

/// Create a directory (`INT 21h/39h`).
pub fn create_dir(path: &str) -> Result<(), DosError> {
    let mut buf = [0u8; MAX_PATH];
    let (seg, off) = stage_path(path, &mut buf, BOUNCE_PATH0_OFF)?;
    let mut regs = Regs16::new();
    regs.ax = 0x3900;
    regs.ds = seg;
    regs.dx = off;
    unsafe { raw::int21(&mut regs) };
    if regs.carry() {
        Err(DosError(regs.ax))
    } else {
        Ok(())
    }
}

/// Remove an empty directory (`INT 21h/3Ah`).
pub fn remove_dir(path: &str) -> Result<(), DosError> {
    let mut buf = [0u8; MAX_PATH];
    let (seg, off) = stage_path(path, &mut buf, BOUNCE_PATH0_OFF)?;
    let mut regs = Regs16::new();
    regs.ax = 0x3A00;
    regs.ds = seg;
    regs.dx = off;
    unsafe { raw::int21(&mut regs) };
    if regs.carry() {
        Err(DosError(regs.ax))
    } else {
        Ok(())
    }
}

/// Convenience helper: open `path` and read up to `buf.len()` bytes.
pub fn read_file(path: &str, buf: &mut [u8]) -> Result<usize, DosError> {
    let mut f = File::open(path)?;
    f.read_to_buf(buf)
}

/// Convenience helper: create/truncate `path` and write all bytes of `data`.
pub fn write_file(path: &str, data: &[u8]) -> Result<(), DosError> {
    let mut f = File::create(path)?;
    f.write_all(data)?;
    f.close()
}

/// A directory entry returned by [`read_dir`].
#[derive(Clone, Copy)]
pub struct DirEntry {
    name: [u8; 13],
    name_len: u8,
    attr: u8,
    time: u16,
    date: u16,
    size: u32,
}

impl DirEntry {
    fn from_dta(dta: &[u8; 43]) -> Self {
        let attr = dta[21];
        let time = u16::from_le_bytes([dta[22], dta[23]]);
        let date = u16::from_le_bytes([dta[24], dta[25]]);
        let size = u32::from_le_bytes([dta[26], dta[27], dta[28], dta[29]]);
        let mut name = [0u8; 13];
        let mut len = 0u8;
        let mut i = 0usize;
        while i < 13 {
            let b = dta[30 + i];
            if b == 0 {
                break;
            }
            name[i] = b;
            len += 1;
            i += 1;
        }
        Self {
            name,
            name_len: len,
            attr,
            time,
            date,
            size,
        }
    }

    /// Raw bytes of the 8.3 filename (without trailing NUL).
    #[inline]
    pub fn name_bytes(&self) -> &[u8] {
        &self.name[..self.name_len as usize]
    }

    /// Filename as `&str` (empty string if non-UTF-8 OEM bytes are present).
    #[inline]
    pub fn name(&self) -> &str {
        core::str::from_utf8(self.name_bytes()).unwrap_or("")
    }

    #[inline]
    pub const fn attributes(&self) -> u8 {
        self.attr
    }

    #[inline]
    pub const fn is_dir(&self) -> bool {
        (self.attr & ATTR_DIRECTORY) != 0
    }

    #[inline]
    pub const fn size(&self) -> u32 {
        self.size
    }

    /// Packed DOS time word (`HHHHHMMMMMMSSSSS`, 2-second granularity).
    #[inline]
    pub const fn dos_time(&self) -> u16 {
        self.time
    }

    /// Packed DOS date word (`YYYYYYYMMMMDDDDD`, year offset from 1980).
    #[inline]
    pub const fn dos_date(&self) -> u16 {
        self.date
    }
}

impl fmt::Debug for DirEntry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "DirEntry(name={:?}, size={}, attr={:#04x})",
            self.name(),
            self.size,
            self.attr
        )
    }
}

fn with_dta<R>(dta: &mut [u8; 43], op: impl FnOnce() -> R) -> R {
    let mut get = Regs16::new();
    get.ax = 0x2F00;
    unsafe { raw::int21(&mut get) };
    let old_seg = get.es;
    let old_off = get.bx;

    #[cfg(all(target_pointer_width = "32", target_os = "none"))]
    let (dta_seg, dta_off) = {
        let seg = raw::bounce_seg();
        unsafe { raw::rm_write(seg, BOUNCE_DTA_OFF, dta) };
        (seg, BOUNCE_DTA_OFF)
    };
    #[cfg(not(all(target_pointer_width = "32", target_os = "none")))]
    let (dta_seg, dta_off) = (raw::ds_seg(), dta.as_mut_ptr() as usize as u16);

    let mut set = Regs16::new();
    set.ax = 0x1A00;
    set.ds = dta_seg;
    set.dx = dta_off;
    unsafe { raw::int21(&mut set) };

    let res = op();

    #[cfg(all(target_pointer_width = "32", target_os = "none"))]
    unsafe {
        raw::rm_read(dta_seg, dta_off, dta);
    }

    if old_seg != 0 || old_off != 0 {
        let mut restore = Regs16::new();
        restore.ax = 0x1A00;
        restore.ds = old_seg;
        restore.dx = old_off;
        unsafe { raw::int21(&mut restore) };
    }
    res
}

/// Iterator over DOS directory entries matching a wildcard pattern (`INT 21h/4Eh` & `4Fh`).
pub struct ReadDir {
    dta: [u8; 43],
    first: Option<DirEntry>,
    done: bool,
}

/// Iterate files and subdirectories matching a DOS wildcard pattern (e.g. `"*.*"` or `"*.TXT"`).
#[inline]
pub fn read_dir(pattern: &str) -> Result<ReadDir, DosError> {
    read_dir_with_attr(
        pattern,
        (ATTR_READ_ONLY | ATTR_DIRECTORY | ATTR_ARCHIVE) as u16,
    )
}

/// Iterate directory entries matching `pattern` and DOS attribute mask `attr_mask`.
pub fn read_dir_with_attr(pattern: &str, attr_mask: u16) -> Result<ReadDir, DosError> {
    let mut pat_buf = [0u8; MAX_PATH];
    let (pat_seg, pat_off) = stage_path(pattern, &mut pat_buf, BOUNCE_PATH0_OFF)?;
    let mut dta = [0u8; 43];
    let status = with_dta(&mut dta, || {
        let mut regs = Regs16::new();
        regs.ax = 0x4E00;
        regs.cx = attr_mask;
        regs.ds = pat_seg;
        regs.dx = pat_off;
        unsafe { raw::int21(&mut regs) };
        if regs.carry() {
            Err(DosError(regs.ax))
        } else {
            Ok(())
        }
    });
    match status {
        Ok(()) => {
            let entry = DirEntry::from_dta(&dta);
            Ok(ReadDir {
                dta,
                first: Some(entry),
                done: false,
            })
        }
        Err(DosError::NO_MORE_FILES) | Err(DosError::FILE_NOT_FOUND) => Ok(ReadDir {
            dta,
            first: None,
            done: true,
        }),
        Err(e) => Err(e),
    }
}

impl Iterator for ReadDir {
    type Item = Result<DirEntry, DosError>;

    fn next(&mut self) -> Option<Self::Item> {
        if let Some(entry) = self.first.take() {
            return Some(Ok(entry));
        }
        if self.done {
            return None;
        }
        let status = with_dta(&mut self.dta, || {
            let mut regs = Regs16::new();
            regs.ax = 0x4F00;
            unsafe { raw::int21(&mut regs) };
            if regs.carry() {
                Err(DosError(regs.ax))
            } else {
                Ok(())
            }
        });
        match status {
            Ok(()) => Some(Ok(DirEntry::from_dta(&self.dta))),
            Err(DosError::NO_MORE_FILES) | Err(DosError::FILE_NOT_FOUND) => {
                self.done = true;
                None
            }
            Err(e) => {
                self.done = true;
                Some(Err(e))
            }
        }
    }
}
