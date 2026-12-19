//! MIR backend verification fixture: `core::fmt` (`format_args!`, `write!`,
//! decimal/hex/octal/binary/padding, 64-bit ints, `#[derive(Debug)]`).
#![no_std]
#![no_main]

use core::fmt::{self, Write};

unsafe extern "Rust" {
    fn putch(c: u16) -> u16;
}

fn write_bytes(s: &[u8]) {
    let mut i = 0;
    while i < s.len() {
        unsafe {
            putch(u16::from(s[i]));
        }
        i += 1;
    }
}

struct BufWriter {
    buf: [u8; 256],
    len: usize,
}

impl BufWriter {
    const fn new() -> Self {
        Self {
            buf: [0u8; 256],
            len: 0,
        }
    }
    fn as_bytes(&self) -> &[u8] {
        &self.buf[..self.len]
    }
}

impl Write for BufWriter {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        let bytes = s.as_bytes();
        let avail = self.buf.len() - self.len;
        if bytes.len() > avail {
            return Err(fmt::Error);
        }
        self.buf[self.len..self.len + bytes.len()].copy_from_slice(bytes);
        self.len += bytes.len();
        Ok(())
    }
}

#[derive(Debug)]
enum Mode {
    Real(u16),
    Flat { seg: u16, off: u16 },
}

#[unsafe(no_mangle)]
pub fn main16() -> u16 {
    let mut w = BufWriter::new();
    let r = write!(
        w,
        "dec={} neg={} hex={:04x} HEX={:#X} bin={:08b} pad={:>5} u64={} dbg={:?}/{:?}",
        12345u16,
        -9876i32,
        0x00ab_u16,
        0xbeef_u16,
        0x5au8,
        42u8,
        1_000_000_000_000u64,
        Mode::Real(16),
        Mode::Flat { seg: 0x100, off: 0 },
    );
    if r.is_err() {
        write_bytes(b"FMT ERR\r\n");
        return 1;
    }
    let expected = b"dec=12345 neg=-9876 hex=00ab HEX=0xBEEF bin=01011010 pad=   42 u64=1000000000000 dbg=Real(16)/Flat { seg: 256, off: 0 }";
    write_bytes(w.as_bytes());
    write_bytes(b"\r\n");
    if w.as_bytes() != expected {
        write_bytes(b"FMT MISMATCH\r\n");
        return 2;
    }
    write_bytes(b"FMT PASS\r\n");
    0
}

#[panic_handler]
fn panic(_: &core::panic::PanicInfo<'_>) -> ! {
    write_bytes(b"FMT PANIC\r\n");
    loop {}
}
