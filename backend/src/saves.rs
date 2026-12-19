//! Width-sensitive caller saves for the two allocatable index registers.
//! A wide resident in a disjoint region does not change a word save here.

use rust16::machine::Segment;

#[derive(Clone, Copy, Default, Debug, PartialEq, Eq)]
pub struct Saves {
    live: u8,
    wide: u8,
}

impl Saves {
    /// A word-only address calculation preserves the high half of ESI.
    pub fn index(used: bool) -> Self {
        let mut saves = Self::default();
        if used {
            saves.require(6, false);
        }
        saves
    }

    /// Register numbers are the x86 ModRM encodings. Multiple references
    /// to the same resident need a single save of the largest live width.
    pub fn require(&mut self, reg: u8, wide: bool) {
        assert!(matches!(reg, 6 | 7));
        self.live |= 1 << reg;
        if wide {
            self.wide |= 1 << reg;
        }
    }

    fn emit(self, code: &mut Segment, reg: u8, opcode: u8) {
        if self.live & (1 << reg) != 0 {
            if self.wide & (1 << reg) != 0 {
                code.emit(&[0x66]);
            }
            code.emit(&[opcode | reg]);
        }
    }

    pub fn push(self, code: &mut Segment) {
        self.emit(code, 7, 0x50);
        self.emit(code, 6, 0x50);
    }

    pub fn pop(self, code: &mut Segment) {
        self.emit(code, 6, 0x58);
        self.emit(code, 7, 0x58);
    }
}
