//! DOS system date/time (`INT 21h/2Ah`, `2Ch`) and BIOS tick counter (`INT 1Ah/00h`).

use crate::raw::{self, Regs16};

/// Calendar date returned by DOS `INT 21h/2Ah`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Date {
    /// Four-digit year (e.g., 1980..=2099).
    pub year: u16,
    /// Month (`1..=12`).
    pub month: u8,
    /// Day of month (`1..=31`).
    pub day: u8,
    /// Day of week (`0 = Sunday .. 6 = Saturday`).
    pub weekday: u8,
}

/// Time of day returned by DOS `INT 21h/2Ch`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Time {
    /// Hour (`0..=23`).
    pub hour: u8,
    /// Minute (`0..=59`).
    pub minute: u8,
    /// Second (`0..=59`).
    pub second: u8,
    /// Hundredths of a second (`0..=99`).
    pub hundredth: u8,
}

/// Query the current DOS system date (`INT 21h/2Ah`).
pub fn date() -> Date {
    let mut regs = Regs16::new();
    regs.ax = 0x2A00;
    unsafe { raw::int21(&mut regs) };
    Date {
        year: regs.cx,
        month: regs.dh(),
        day: regs.dl(),
        weekday: regs.al(),
    }
}

/// Query the current DOS system time (`INT 21h/2Ch`).
pub fn time() -> Time {
    let mut regs = Regs16::new();
    regs.ax = 0x2C00;
    unsafe { raw::int21(&mut regs) };
    Time {
        hour: regs.ch(),
        minute: regs.cl(),
        second: regs.dh(),
        hundredth: regs.dl(),
    }
}

/// Return the 32-bit BIOS timer tick count since midnight (~18.2 Hz) via `INT 1Ah/00h`.
pub fn bios_ticks() -> u32 {
    let mut regs = Regs16::new();
    regs.ax = 0x0000;
    unsafe { raw::int1a(&mut regs) };
    ((regs.cx as u32) << 16) | (regs.dx as u32)
}
