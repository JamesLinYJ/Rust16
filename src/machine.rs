//! One paragraph-aligned 16-bit code segment, with OMF external far/near/thunk references.
pub use crate::host_omf::{BssSection, DataSection, Object, Reloc, RelocKind};
use std::collections::HashMap;
pub mod relax;
#[derive(Default)]
pub struct Segment {
    pub bytes: Vec<u8>,
    pub publics: Vec<(String, usize)>,
    pub calls: Vec<(usize, String)>,
    pub relocs: Vec<Reloc>,
    label_ids: HashMap<String, usize>,
    positions: Vec<usize>,
    branches: Vec<relax::BranchEntry>,
}
impl Segment {
    pub fn emit(&mut self, bytes: &[u8]) {
        self.bytes.extend_from_slice(bytes);
    }
    pub fn word(&mut self, v: u16) {
        self.emit(&v.to_le_bytes());
    }
    /// Encode a 16-bit [BP+disp] operand, including [BP] as disp8=0.
    pub fn bp_operand(&mut self, opcode: u8, reg: u8, offset: i16) {
        if let Ok(short) = i8::try_from(offset) {
            self.emit(&[opcode, 0x46 | reg << 3, short as u8]);
        } else {
            self.emit(&[opcode, 0x86 | reg << 3]);
            self.word(offset as u16);
        }
    }
    /// Group 1 sign-extends imm8 before the same word operation.
    pub fn arithmetic_word(&mut self, modrm: u8, value: u16) {
        if let Ok(short) = i8::try_from(value as i16) {
            self.emit(&[0x83, modrm, short as u8]);
        } else {
            self.emit(&[0x81, modrm]);
            self.word(value);
        }
    }
    pub fn public(&mut self, name: &str) {
        self.publics.push((name.into(), self.bytes.len()));
    }
    // Branches store dense label IDs, including forward references. The
    // table is independent of the hash iteration order. An unresolved
    // label cannot coincide with any byte offset in a Vec.
    fn label_id(&mut self, name: &str) -> usize {
        if let Some(&id) = self.label_ids.get(name) {
            return id;
        }
        let id = self.positions.len();
        self.label_ids.insert(name.into(), id);
        self.positions.push(usize::MAX);
        id
    }

    fn check_labels(&self) -> Result<(), String> {
        if let Some(id) = self.positions.iter().position(|&p| p == usize::MAX) {
            let (name, _) = self.label_ids.iter().find(|&(_, &v)| v == id).unwrap();
            return Err(format!("unknown label {name}"));
        }
        Ok(())
    }

    pub fn label(&mut self, name: &str) {
        let id = self.label_id(name);
        assert_eq!(self.positions[id], usize::MAX, "duplicate label {name}");
        self.positions[id] = self.bytes.len();
    }

    pub fn label_offset(&self, name: &str) -> usize {
        let pos = self.positions[self.label_ids[name]];
        assert_ne!(pos, usize::MAX, "undefined label {name}");
        pos
    }

    pub fn relative(&mut self, opcode: u8, label: &str) {
        self.local_branch(opcode, None, label);
    }

    pub fn branch(&mut self, cc: u8, label: &str) {
        self.local_branch(0xe9, Some(cc), label);
    }

    fn local_branch(&mut self, opcode: u8, condition: Option<u8>, label: &str) {
        let target_label = self.label_id(label);
        let start = self.bytes.len();
        if let Some(cc) = condition {
            self.emit(&[cc ^ 1, 3]);
        }
        self.emit(&[opcode, 0, 0]);
        self.branches.push(relax::BranchEntry {
            start,
            end: self.bytes.len(),
            target_label,
            condition,
            relaxable: opcode == 0xe9,
        });
    }
    pub fn far_call(&mut self, name: &str) {
        self.emit(&[0x9a]);
        self.calls.push((self.bytes.len(), name.into()));
        self.emit(&[0; 4]);
    }
    /// Emits a 2-byte `Near16` relocation placeholder (offset within `DGROUP` + `addend`).
    pub fn near_reloc(&mut self, symbol: &str, addend: i16) {
        let offset = self.bytes.len();
        self.relocs.push(Reloc {
            offset,
            kind: RelocKind::Near16,
            symbol: symbol.into(),
            addend,
        });
        self.word(0);
    }
    /// Emits a 2-byte `Thunk16` relocation placeholder (non-zero offset in `THUNK` segment).
    pub fn thunk_reloc(&mut self, symbol: &str) {
        let offset = self.bytes.len();
        self.relocs.push(Reloc {
            offset,
            kind: RelocKind::Thunk16,
            symbol: symbol.into(),
            addend: 0,
        });
        self.word(0);
    }
    /// Emits a 2-byte `Seg16` relocation placeholder (segment paragraph with MZ/COM fixup).
    pub fn seg_reloc(&mut self, symbol: &str) {
        let offset = self.bytes.len();
        self.relocs.push(Reloc {
            offset,
            kind: RelocKind::Seg16,
            symbol: symbol.into(),
            addend: 0,
        });
        self.word(0);
    }
    /// Emits a 2-byte `CodeOff16` relocation placeholder (raw offset of a `CODE` symbol + `addend`).
    pub fn code_off_reloc(&mut self, symbol: &str, addend: i16) {
        let offset = self.bytes.len();
        self.relocs.push(Reloc {
            offset,
            kind: RelocKind::CodeOff16,
            symbol: symbol.into(),
            addend,
        });
        self.word(0);
    }
    /// Emits `MOV r16, offset symbol + addend` (`reg`: 0=AX, 1=CX, 2=DX, 3=BX, 6=SI, 7=DI).
    pub fn mov_reg_near(&mut self, reg: u8, symbol: &str, addend: i16) {
        self.emit(&[0xb8 | (reg & 7)]);
        self.near_reloc(symbol, addend);
    }
    /// Emits `MOV r16, thunk(symbol)` (`reg`: 0=AX, 1=CX, 2=DX, 3=BX, 6=SI, 7=DI).
    pub fn mov_reg_thunk(&mut self, reg: u8, symbol: &str) {
        self.emit(&[0xb8 | (reg & 7)]);
        self.thunk_reloc(symbol);
    }
    /// Emits `MOV r16, code_offset(symbol) + addend` (`reg`: 0=AX, 1=CX, 2=DX, 3=BX, 6=SI, 7=DI).
    pub fn mov_reg_code_off(&mut self, reg: u8, symbol: &str, addend: i16) {
        self.emit(&[0xb8 | (reg & 7)]);
        self.code_off_reloc(symbol, addend);
    }
    pub(crate) fn resolve_in_place(&mut self) -> Result<(), String> {
        self.fix_branches()
    }
    fn fix_branches(&mut self) -> Result<(), String> {
        self.check_labels()?;
        for b in self.branches.drain(..) {
            let target = self.positions[b.target_label];
            let delta = (target as u16).wrapping_sub(b.end as u16);
            self.bytes[b.end - 2..b.end].copy_from_slice(&delta.to_le_bytes());
        }
        Ok(())
    }
    pub fn resolve(mut self) -> Result<Vec<u8>, String> {
        self.fix_branches()?;
        Ok(self.bytes)
    }
    /// Relax MIR branches with known targets before packing OMF. Literal data
    /// and inline instruction sequences remain opaque. Only recorded label
    /// fixups and external relocations change position.
    /// Non-relaxable relative fixups (`0xE8` near CALL) stay fixed at 3 bytes
    /// with their target displacements accurately updated after relaxation.
    pub fn relax_branches(&mut self) -> Result<(), String> {
        self.relax_branches_for(86)
    }

    /// Keep the minimum supported encoding for each target CPU.
    pub fn relax_branches_for(&mut self, cpu: u16) -> Result<(), String> {
        if self.branches.is_empty() {
            return Ok(());
        }
        self.check_labels()?;
        relax::shorten_branches_and_invert(
            &mut self.bytes,
            &mut self.positions,
            &self.branches,
            &mut self.publics,
            &mut self.calls,
            &mut self.relocs,
            cpu,
        )?;
        self.branches.clear();
        Ok(())
    }
    pub fn finish_mir(mut self) -> Result<Vec<u8>, String> {
        self.relax_branches()?;
        self.finish()
    }
    pub fn finish(mut self) -> Result<Vec<u8>, String> {
        if !self.relocs.is_empty() {
            let mut obj = Object::new("M");
            obj.code = self;
            return obj.finish();
        }
        if self.bytes.len() > 59900 || self.calls.len() > 3900 {
            return Err("segment exceeds OMF writer limits".into());
        }
        self.fix_branches()?;
        super::compiler::pack(&self)
    }
}
