//! BIOS keyboard (`INT 16h`) and text-mode video (`INT 10h`) helpers.

use crate::raw::{self, Regs16};

/// A keystroke returned by BIOS `INT 16h`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Key {
    /// ASCII character code (`0` for extended/function keys).
    pub ascii: u8,
    /// PC keyboard hardware scan code.
    pub scan: u8,
}

/// Block until a key is pressed and return its ASCII and scan code (`INT 16h/00h`).
pub fn read_key() -> Key {
    let mut regs = Regs16::new();
    regs.ax = 0x0000;
    unsafe { raw::int16(&mut regs) };
    Key {
        ascii: regs.al(),
        scan: regs.ah(),
    }
}

/// Return `true` if a keystroke is waiting in the BIOS keyboard buffer (`INT 16h/01h`).
pub fn key_available() -> bool {
    let mut regs = Regs16::new();
    regs.ax = 0x0100;
    unsafe { raw::int16(&mut regs) };
    !regs.zero()
}

/// Non-blocking peek at the next waiting keystroke without consuming it (`INT 16h/01h`).
pub fn peek_key() -> Option<Key> {
    let mut regs = Regs16::new();
    regs.ax = 0x0100;
    unsafe { raw::int16(&mut regs) };
    if regs.zero() {
        None
    } else {
        Some(Key {
            ascii: regs.al(),
            scan: regs.ah(),
        })
    }
}

/// Position the text-mode cursor on video page 0 (`INT 10h/02h`).
pub fn set_cursor(row: u8, col: u8) {
    let mut regs = Regs16::new();
    regs.ax = 0x0200;
    regs.bx = 0x0000;
    regs.dx = ((row as u16) << 8) | (col as u16);
    unsafe { raw::int10(&mut regs) };
}

/// Read the current text-mode cursor `(row, col)` on video page 0 (`INT 10h/03h`).
pub fn get_cursor() -> (u8, u8) {
    let mut regs = Regs16::new();
    regs.ax = 0x0300;
    regs.bx = 0x0000;
    unsafe { raw::int10(&mut regs) };
    (regs.dh(), regs.dl())
}

/// Clear the standard 80×25 text screen to light-gray-on-black and home the cursor.
pub fn clear_screen() {
    let mut regs = Regs16::new();
    regs.ax = 0x0600; // scroll up 0 lines = clear window
    regs.bx = 0x0700; // attribute 0x07 (light gray on black)
    regs.cx = 0x0000; // top-left (0, 0)
    regs.dx = 0x184F; // bottom-right (24, 79)
    unsafe { raw::int10(&mut regs) };
    set_cursor(0, 0);
}

/// Emit a single character through BIOS teletype output (`INT 10h/0Eh`).
pub fn put_char_bios(ch: u8) {
    let mut regs = Regs16::new();
    regs.set_ax_bytes(0x0E, ch);
    regs.bx = 0x0007;
    unsafe { raw::int10(&mut regs) };
}

/// Set the BIOS video mode (`INT 10h/00h`, e.g. `0x03` = 80×25 color text, `0x13` = 320×200×256).
pub fn set_video_mode(mode: u8) {
    let mut regs = Regs16::new();
    regs.set_ax_bytes(0x00, mode);
    unsafe { raw::int10(&mut regs) };
}
