//! Extended host Intel OMF-86 encoder and decoder supporting CODE, RODATA, DATA,
//! BSS (DGROUP), near/far/segment/thunk relocations, and 255-byte symbol names.
//! Backwards-compatible with legacy single-CODE OMF modules emitted by `dos/compile.rs`.

use crate::machine::Segment;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

/// COMENT record class + payload marking an extended host OMF object.
pub const EXTENDED_COMENT_CLASS: u8 = 0xA1;
pub const EXTENDED_COMENT_MAGIC: &[u8] = b"RUST16\x01";

/// COMENT record class listing weak/COMDAT public symbol names (length-prefixed).
/// Legacy `dos/link.rs` ignores `COMENT` (0x88) records, preserving self-hosting compatibility.
pub const WEAK_COMENT_CLASS: u8 = 0xA2;

/// COMENT record class recording explicit power-of-two segment alignments (`> 2` bytes)
/// as `(seg_idx: omf_idx, align: u16)` entries so `#[repr(align(N))]` statics in
/// `RODATA`/`DATA`/`BSS` keep exact alignment across linked objects.
pub const SEG_ALIGN_COMENT_CLASS: u8 = 0xA3;

/// COMENT record class marking that every public symbol span `[off_i..off_{i+1})` inside
/// the object's `CODE` segment is an independently relocatable function with no cross-span
/// raw relative calls/jumps (enabling per-function GC, iterative Safe ICF, and 64 KiB bin packing).
pub const FUNC_SECTIONS_COMENT_CLASS: u8 = 0xA4;
pub const FUNC_SECTIONS_COMENT_MAGIC: &[u8] = b"R16FN";

/// Maximum size of a single 16-bit OMF segment (leaves room for paragraph rounding).
pub const MAX_SEGMENT_BYTES: usize = 65520;

/// Relocation kinds supported in CODE, RODATA, and DATA sections.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum RelocKind {
    /// 4-byte far pointer `(off16, seg16)` with MZ/COM segment relocation.
    Far32,
    /// 2-byte near offset within `DGROUP` plus optional signed byte `addend`.
    Near16,
    /// 2-byte non-zero offset within the linker-generated `THUNK` code segment.
    Thunk16,
    /// 2-byte segment paragraph with MZ/COM segment relocation.
    Seg16,
    /// 2-byte raw offset of a `CODE` symbol within its own code segment (+ optional signed `addend`).
    CodeOff16,
}

impl RelocKind {
    pub fn width(self) -> usize {
        match self {
            Self::Far32 => 4,
            Self::Near16 | Self::Thunk16 | Self::Seg16 | Self::CodeOff16 => 2,
        }
    }

    fn omf_loc_bits(self) -> u8 {
        match self {
            Self::Near16 => 1,
            Self::Seg16 => 2,
            Self::Far32 => 3,
            Self::Thunk16 => 5,
            Self::CodeOff16 => 6,
        }
    }

    fn from_omf_loc_bits(loc: u8) -> Option<Self> {
        match loc {
            1 => Some(Self::Near16),
            2 => Some(Self::Seg16),
            3 => Some(Self::Far32),
            5 => Some(Self::Thunk16),
            6 => Some(Self::CodeOff16),
            _ => None,
        }
    }
}

/// A relocation site inside a code or data section.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Reloc {
    pub offset: usize,
    pub kind: RelocKind,
    pub symbol: String,
    pub addend: i16,
}

impl Reloc {
    /// Check the original span before rebasing. A far pointer at offset zero
    /// must not borrow a 9A byte from the preceding packed function.
    pub(crate) fn is_direct_call(&self, seg: &ParsedSegment) -> bool {
        seg.kind == SectionKind::Code
            && self.kind == RelocKind::Far32
            && self.addend == 0
            && self.offset > 0
            && seg.data.get(self.offset - 1) == Some(&0x9a)
            && seg.data.len() - self.offset >= self.kind.width()
    }
}

/// Logical section classification within an OMF object.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum SectionKind {
    Code,
    Rodata,
    Data,
    Bss,
}

/// Initialized near data section (`RODATA` or `DATA`), merged into `DGROUP`.
#[derive(Debug, Default, Clone)]
pub struct DataSection {
    pub bytes: Vec<u8>,
    pub publics: Vec<(String, usize)>,
    pub relocs: Vec<Reloc>,
    /// Maximum requested power-of-two alignment of any item defined in this section.
    pub max_align: usize,
}

impl DataSection {
    /// Aligns cursor to `align` (clamped to `>= 1`), appends `bytes`, and returns
    /// the aligned start offset.
    pub fn append(&mut self, align: usize, bytes: &[u8]) -> usize {
        let align = align.max(1);
        self.max_align = self.max_align.max(align);
        let rem = self.bytes.len() % align;
        if rem != 0 {
            self.bytes.resize(self.bytes.len() + (align - rem), 0);
        }
        let offset = self.bytes.len();
        self.bytes.extend_from_slice(bytes);
        offset
    }

    /// Defines a public symbol at an explicit byte `offset` in this section.
    pub fn public(&mut self, name: &str, offset: usize) {
        self.publics.push((name.into(), offset));
    }

    /// Aligns cursor to `align`, defines public `name`, appends `bytes`, and
    /// returns the aligned start offset.
    pub fn define(&mut self, name: &str, align: usize, bytes: &[u8]) -> usize {
        let offset = self.append(align, bytes);
        self.publics.push((name.into(), offset));
        offset
    }

    /// Records a relocation at `offset` (relative to the start of this section).
    pub fn reloc(&mut self, offset: usize, kind: RelocKind, symbol: &str, addend: i16) {
        self.relocs.push(Reloc {
            offset,
            kind,
            symbol: symbol.into(),
            addend,
        });
    }

    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty() && self.publics.is_empty() && self.relocs.is_empty()
    }
}

/// Zero-initialized near data section (`BSS`), merged into `DGROUP` and zeroed at `_start`.
#[derive(Debug, Default, Clone)]
pub struct BssSection {
    pub size: usize,
    pub publics: Vec<(String, usize)>,
    /// Maximum requested power-of-two alignment of any item defined in this section.
    pub max_align: usize,
}

impl BssSection {
    /// Aligns cursor to `align` (clamped to `>= 1`), defines public `name`,
    /// reserves `len` zero bytes, and returns the aligned start offset.
    pub fn define(&mut self, name: &str, align: usize, len: usize) -> usize {
        let align = align.max(1);
        self.max_align = self.max_align.max(align);
        let rem = self.size % align;
        if rem != 0 {
            self.size += align - rem;
        }
        let offset = self.size;
        self.publics.push((name.into(), offset));
        self.size += len;
        offset
    }

    pub fn is_empty(&self) -> bool {
        self.size == 0 && self.publics.is_empty()
    }
}

/// Complete extended OMF object module containing CODE + near DGROUP sections.
#[derive(Default)]
pub struct Object {
    pub name: String,
    pub code: Segment,
    pub rodata: DataSection,
    pub data: DataSection,
    pub bss: BssSection,
    /// Public symbol names in this object that have weak/COMDAT linkage
    /// (overridden by any strong definition; deduplicated across objects).
    pub weak_publics: BTreeSet<String>,
    /// True when every public symbol span in `code` is an independently relocatable
    /// function (no intra-CGU raw relative calls/jumps crossing function boundaries).
    pub splittable_functions: bool,
}

impl Object {
    pub fn new(name: impl Into<String>) -> Self {
        Self {
            name: name.into(),
            ..Self::default()
        }
    }

    /// Marks a public symbol defined in any section of this object as weak/COMDAT.
    pub fn mark_weak(&mut self, name: &str) {
        self.weak_publics.insert(name.into());
    }

    /// Relaxes MIR branches in `code`, resolves internal labels, and encodes to extended OMF.
    pub fn finish_mir(mut self) -> Result<Vec<u8>, String> {
        self.code.relax_branches()?;
        self.finish()
    }

    /// Resolves internal labels in `code` (without branch relaxation) and encodes to extended OMF.
    pub fn finish(mut self) -> Result<Vec<u8>, String> {
        self.code.resolve_in_place()?;
        encode(&self)
    }
}

/// Structured OMF parse/validation error carrying a legacy-compatible exit code.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct OmfError {
    pub code: u16,
    pub message: String,
}

impl OmfError {
    pub fn new(code: u16, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl std::fmt::Display for OmfError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{}", self.message)
    }
}

/// Decoded OMF segment.
#[derive(Debug, Clone)]
pub struct ParsedSegment {
    pub kind: SectionKind,
    pub length: usize,
    pub align: usize,
    pub data: Vec<u8>,
    pub publics: Vec<(String, usize)>,
    pub relocs: Vec<Reloc>,
}

/// Decoded OMF module (legacy or extended).
#[derive(Debug, Clone)]
pub struct ParsedObject {
    pub source_name: String,
    pub module_name: String,
    pub is_extended: bool,
    pub splittable_functions: bool,
    pub segments: Vec<ParsedSegment>,
    pub weak_publics: BTreeSet<String>,
}

fn push_record(out: &mut Vec<u8>, kind: u8, payload: &[u8]) -> Result<(), String> {
    let rec_len = payload.len() + 1;
    let rec_len_u16 =
        u16::try_from(rec_len).map_err(|_| format!("OMF record 0x{kind:02x} exceeds 64 KiB"))?;
    let mut sum = kind
        .wrapping_add((rec_len_u16 & 0xff) as u8)
        .wrapping_add((rec_len_u16 >> 8) as u8);
    out.push(kind);
    out.extend_from_slice(&rec_len_u16.to_le_bytes());
    for &b in payload {
        sum = sum.wrapping_add(b);
        out.push(b);
    }
    out.push(0u8.wrapping_sub(sum));
    Ok(())
}

fn push_idx(buf: &mut Vec<u8>, v: usize) -> Result<(), String> {
    if v > 0x7fff {
        return Err(format!("OMF index {v} exceeds 32767"));
    }
    if v >= 128 {
        buf.push(0x80 | ((v >> 8) as u8));
    }
    buf.push((v & 0xff) as u8);
    Ok(())
}

fn push_name(buf: &mut Vec<u8>, name: &str) -> Result<(), String> {
    let bytes = name.as_bytes();
    if bytes.is_empty() || bytes.len() > 255 {
        return Err(format!(
            "invalid OMF symbol name length ({}) for '{name}'",
            bytes.len()
        ));
    }
    buf.push(bytes.len() as u8);
    buf.extend_from_slice(bytes);
    Ok(())
}

/// Strips any host directory prefix (Windows `\` / drive letter or Unix `/`) from a module name
/// and truncates to `<= 255` bytes on a valid UTF-8 boundary so OMF `THEADR` records never leak
/// host filesystem paths.
pub fn sanitize_theadr_name(raw: &str) -> &str {
    let base = raw
        .rsplit(['/', '\\'])
        .next()
        .unwrap_or("")
        .rsplit(':')
        .next()
        .unwrap_or("")
        .trim();
    if base.is_empty() || base == "." || base == ".." {
        return "M";
    }
    if base.len() <= 255 {
        return base;
    }
    let mut cut = 255;
    while cut > 0 && !base.is_char_boundary(cut) {
        cut -= 1;
    }
    if cut == 0 { "M" } else { &base[..cut] }
}

/// Encodes an `Object` (with `code` branches already resolved) into extended Intel OMF-86 bytes.
pub fn encode(obj: &Object) -> Result<Vec<u8>, String> {
    // Validate segment sizes.
    if obj.code.bytes.len() > MAX_SEGMENT_BYTES {
        return Err(format!(
            "CODE segment ({} bytes) exceeds 16-bit OMF limit ({MAX_SEGMENT_BYTES})",
            obj.code.bytes.len()
        ));
    }
    if obj.rodata.bytes.len() > MAX_SEGMENT_BYTES {
        return Err(format!(
            "RODATA segment ({} bytes) exceeds 16-bit OMF limit ({MAX_SEGMENT_BYTES})",
            obj.rodata.bytes.len()
        ));
    }
    if obj.data.bytes.len() > MAX_SEGMENT_BYTES {
        return Err(format!(
            "DATA segment ({} bytes) exceeds 16-bit OMF limit ({MAX_SEGMENT_BYTES})",
            obj.data.bytes.len()
        ));
    }
    if obj.bss.size > MAX_SEGMENT_BYTES {
        return Err(format!(
            "BSS segment ({} bytes) exceeds 16-bit OMF limit ({MAX_SEGMENT_BYTES})",
            obj.bss.size
        ));
    }

    // Validate duplicate public symbols within this object.
    let mut exported = BTreeSet::new();
    for (name, _) in obj
        .code
        .publics
        .iter()
        .chain(obj.rodata.publics.iter())
        .chain(obj.data.publics.iter())
        .chain(obj.bss.publics.iter())
    {
        if name.is_empty() || name.len() > 255 {
            return Err(format!("invalid OMF public symbol name '{name}'"));
        }
        if !exported.insert(name.as_str()) {
            return Err(format!("duplicate public symbol '{name}'"));
        }
    }

    // Collect combined CODE relocations (legacy `calls` + new `relocs`).
    let mut code_relocs: Vec<Reloc> =
        Vec::with_capacity(obj.code.calls.len() + obj.code.relocs.len());
    for (offset, symbol) in &obj.code.calls {
        code_relocs.push(Reloc {
            offset: *offset,
            kind: RelocKind::Far32,
            symbol: symbol.clone(),
            addend: 0,
        });
    }
    code_relocs.extend(obj.code.relocs.iter().cloned());

    // Collect unique external symbols in deterministic insertion order.
    let mut ext_map: BTreeMap<String, usize> = BTreeMap::new();
    let mut ext_list: Vec<String> = Vec::new();
    for rel in code_relocs
        .iter()
        .chain(obj.rodata.relocs.iter())
        .chain(obj.data.relocs.iter())
    {
        if rel.symbol.is_empty() || rel.symbol.len() > 255 {
            return Err(format!("invalid OMF external symbol name '{}'", rel.symbol));
        }
        if !ext_map.contains_key(&rel.symbol) {
            let idx = ext_list.len() + 1;
            ext_map.insert(rel.symbol.clone(), idx);
            ext_list.push(rel.symbol.clone());
        }
    }

    let mut out = Vec::new();

    // 1. THEADR (0x80) — strip any host directory prefix so `.obj` files never leak host paths.
    let mut payload = Vec::new();
    let mod_name = sanitize_theadr_name(&obj.name);
    push_name(&mut payload, mod_name)?;
    push_record(&mut out, 0x80, &payload)?;

    // 2. COMENT (0x88) marking extended RUST16 OMF
    payload.clear();
    payload.push(0x00); // type: purgeable=0, no-list=0
    payload.push(EXTENDED_COMENT_CLASS);
    payload.extend_from_slice(EXTENDED_COMENT_MAGIC);
    push_record(&mut out, 0x88, &payload)?;

    // 2a. Optional COMENT (0x88, class 0xA4) marking independently splittable CODE functions.
    if obj.splittable_functions {
        payload.clear();
        payload.push(0x00);
        payload.push(FUNC_SECTIONS_COMENT_CLASS);
        payload.extend_from_slice(FUNC_SECTIONS_COMENT_MAGIC);
        push_record(&mut out, 0x88, &payload)?;
    }

    // 2b. Optional COMENT (0x88, class 0xA2) listing weak/COMDAT public symbol names.
    if !obj.weak_publics.is_empty() {
        payload.clear();
        payload.push(0x00);
        payload.push(WEAK_COMENT_CLASS);
        for sym in &obj.weak_publics {
            if !exported.contains(sym.as_str()) {
                return Err(format!(
                    "weak symbol '{sym}' is not defined as a public in this object"
                ));
            }
            let entry_len = 1 + sym.len();
            if payload.len() > 2 && payload.len() + entry_len > 960 {
                push_record(&mut out, 0x88, &payload)?;
                payload.clear();
                payload.push(0x00);
                payload.push(WEAK_COMENT_CLASS);
            }
            push_name(&mut payload, sym)?;
        }
        if payload.len() > 2 {
            push_record(&mut out, 0x88, &payload)?;
        }
    }

    // 3. LNAMES (0x96): 1=CODE, 2=RODATA, 3=DATA, 4=BSS, 5=DGROUP
    payload.clear();
    for lname in ["CODE", "RODATA", "DATA", "BSS", "DGROUP"] {
        push_name(&mut payload, lname)?;
    }
    push_record(&mut out, 0x96, &payload)?;

    // 4. SEGDEF (0x98): assign 1-based segment indices.
    // Always emit CODE as seg 1 so every module has at least one segment.
    let mut next_seg = 1usize;
    let code_seg_idx = next_seg;
    next_seg += 1;
    emit_segdef(&mut out, 0x60, obj.code.bytes.len(), 1, 1)?;

    let mut dgroup_segs = Vec::new();
    let mut seg_aligns: Vec<(usize, usize)> = Vec::new();
    let rodata_seg_idx = if !obj.rodata.is_empty() {
        let idx = next_seg;
        next_seg += 1;
        emit_segdef(&mut out, 0x48, obj.rodata.bytes.len(), 2, 2)?;
        if obj.rodata.max_align > 2 {
            seg_aligns.push((idx, obj.rodata.max_align));
        }
        dgroup_segs.push(idx);
        Some(idx)
    } else {
        None
    };
    let data_seg_idx = if !obj.data.is_empty() {
        let idx = next_seg;
        next_seg += 1;
        emit_segdef(&mut out, 0x48, obj.data.bytes.len(), 3, 3)?;
        if obj.data.max_align > 2 {
            seg_aligns.push((idx, obj.data.max_align));
        }
        dgroup_segs.push(idx);
        Some(idx)
    } else {
        None
    };
    let bss_seg_idx = if !obj.bss.is_empty() {
        let idx = next_seg;
        next_seg += 1;
        emit_segdef(&mut out, 0x48, obj.bss.size, 4, 4)?;
        if obj.bss.max_align > 2 {
            seg_aligns.push((idx, obj.bss.max_align));
        }
        dgroup_segs.push(idx);
        Some(idx)
    } else {
        None
    };
    let _ = next_seg;

    // 4b. Emit COMENT (0x88, class 0xA3) for any DGROUP segment requiring alignment > 2 bytes.
    if !seg_aligns.is_empty() {
        payload.clear();
        payload.push(0x00);
        payload.push(SEG_ALIGN_COMENT_CLASS);
        for &(seg_idx, align) in &seg_aligns {
            if !align.is_power_of_two() || align > 32768 {
                return Err(format!(
                    "segment alignment {align} must be a power of two <= 32768"
                ));
            }
            let align_u16 = align as u16;
            push_idx(&mut payload, seg_idx)?;
            payload.extend_from_slice(&align_u16.to_le_bytes());
        }
        push_record(&mut out, 0x88, &payload)?;
    }

    // 5. GRPDEF (0x9A) for DGROUP if any near data/bss section is present.
    let has_dgroup = !dgroup_segs.is_empty();
    if has_dgroup {
        payload.clear();
        push_idx(&mut payload, 5)?; // "DGROUP"
        for seg_idx in &dgroup_segs {
            payload.push(0xff);
            push_idx(&mut payload, *seg_idx)?;
        }
        push_record(&mut out, 0x9a, &payload)?;
    }

    // 6. EXTDEF (0x8C) chunked to stay well under 1024-byte record limit.
    if !ext_list.is_empty() {
        payload.clear();
        for sym in &ext_list {
            let entry_size = 1 + sym.len() + 1;
            if !payload.is_empty() && payload.len() + entry_size > 960 {
                push_record(&mut out, 0x8c, &payload)?;
                payload.clear();
            }
            push_name(&mut payload, sym)?;
            push_idx(&mut payload, 0)?;
        }
        if !payload.is_empty() {
            push_record(&mut out, 0x8c, &payload)?;
        }
    }

    // 7. PUBDEF (0x90) per section.
    emit_pubdefs(
        &mut out,
        0,
        code_seg_idx,
        &obj.code.publics,
        obj.code.bytes.len(),
    )?;
    if let Some(seg) = rodata_seg_idx {
        emit_pubdefs(
            &mut out,
            1,
            seg,
            &obj.rodata.publics,
            obj.rodata.bytes.len(),
        )?;
    }
    if let Some(seg) = data_seg_idx {
        emit_pubdefs(&mut out, 1, seg, &obj.data.publics, obj.data.bytes.len())?;
    }
    if let Some(seg) = bss_seg_idx {
        emit_pubdefs(&mut out, 1, seg, &obj.bss.publics, obj.bss.size)?;
    }

    // 8. LEDATA (0xA0) + FIXUPP (0x9C) for initialized sections.
    emit_ledata_and_fixupp(
        &mut out,
        code_seg_idx,
        &obj.code.bytes,
        &mut code_relocs,
        &ext_map,
    )?;
    if let Some(seg) = rodata_seg_idx {
        let mut rels = obj.rodata.relocs.clone();
        emit_ledata_and_fixupp(&mut out, seg, &obj.rodata.bytes, &mut rels, &ext_map)?;
    }
    if let Some(seg) = data_seg_idx {
        let mut rels = obj.data.relocs.clone();
        emit_ledata_and_fixupp(&mut out, seg, &obj.data.bytes, &mut rels, &ext_map)?;
    }

    // 9. MODEND (0x8A)
    push_record(&mut out, 0x8a, &[0x00])?;
    Ok(out)
}

fn emit_segdef(
    out: &mut Vec<u8>,
    acbp: u8,
    len: usize,
    name_idx: usize,
    class_idx: usize,
) -> Result<(), String> {
    let mut payload = Vec::with_capacity(10);
    payload.push(acbp);
    payload.extend_from_slice(&(len as u16).to_le_bytes());
    push_idx(&mut payload, name_idx)?;
    push_idx(&mut payload, class_idx)?;
    push_idx(&mut payload, 1)?; // overlay index
    push_record(out, 0x98, &payload)
}

fn emit_pubdefs(
    out: &mut Vec<u8>,
    group_idx: usize,
    seg_idx: usize,
    publics: &[(String, usize)],
    seg_len: usize,
) -> Result<(), String> {
    if publics.is_empty() {
        return Ok(());
    }
    let mut payload = Vec::new();
    let start_header = |buf: &mut Vec<u8>| -> Result<(), String> {
        buf.clear();
        push_idx(buf, group_idx)?;
        push_idx(buf, seg_idx)?;
        Ok(())
    };
    start_header(&mut payload)?;
    let header_len = payload.len();
    for (name, offset) in publics {
        if *offset > seg_len {
            return Err(format!(
                "public symbol '{name}' offset ({offset}) exceeds segment length ({seg_len})"
            ));
        }
        let entry_len = 1 + name.len() + 2 + 1;
        if payload.len() > header_len && payload.len() + entry_len > 960 {
            push_record(out, 0x90, &payload)?;
            start_header(&mut payload)?;
        }
        push_name(&mut payload, name)?;
        payload.extend_from_slice(&(*offset as u16).to_le_bytes());
        push_idx(&mut payload, 0)?;
    }
    if payload.len() > header_len {
        push_record(out, 0x90, &payload)?;
    }
    Ok(())
}

fn emit_ledata_and_fixupp(
    out: &mut Vec<u8>,
    seg_idx: usize,
    bytes: &[u8],
    relocs: &mut [Reloc],
    ext_map: &BTreeMap<String, usize>,
) -> Result<(), String> {
    relocs.sort_by_key(|r| r.offset);
    for r in relocs.iter() {
        if r.offset + r.kind.width() > bytes.len() {
            return Err(format!(
                "relocation for '{}' at offset {} (width {}) exceeds section length {}",
                r.symbol,
                r.offset,
                r.kind.width(),
                bytes.len()
            ));
        }
    }

    let mut pos = 0usize;
    let mut r_idx = 0usize;
    while pos < bytes.len() {
        let mut chunk = (bytes.len() - pos).min(1000);
        // Never split a relocation across an LEDATA boundary.
        let mut scan = r_idx;
        while scan < relocs.len() && relocs[scan].offset < pos + chunk {
            let end = relocs[scan].offset + relocs[scan].kind.width();
            if end > pos + chunk {
                chunk = relocs[scan].offset - pos;
                break;
            }
            scan += 1;
        }
        assert!(chunk > 0, "relocation exceeds maximum LEDATA chunk");

        let mut ledata = Vec::with_capacity(4 + chunk);
        push_idx(&mut ledata, seg_idx)?;
        ledata.extend_from_slice(&(pos as u16).to_le_bytes());
        ledata.extend_from_slice(&bytes[pos..pos + chunk]);
        push_record(out, 0xa0, &ledata)?;

        // Emit one or more FIXUPP records for relocations inside [pos .. pos + chunk).
        let mut fixupp = Vec::new();
        while r_idx < relocs.len() && relocs[r_idx].offset < pos + chunk {
            let rel = &relocs[r_idx];
            let d = rel.offset - pos;
            let ext_idx = *ext_map
                .get(&rel.symbol)
                .ok_or_else(|| format!("internal error: unindexed external '{}'", rel.symbol))?;

            let mut entry = Vec::with_capacity(8);
            let loc = rel.kind.omf_loc_bits();
            entry.push(0xc0 | (loc << 2) | ((d >> 8) as u8));
            entry.push((d & 0xff) as u8);
            if rel.addend == 0 {
                entry.push(0x56);
                push_idx(&mut entry, ext_idx)?;
            } else {
                entry.push(0x52);
                push_idx(&mut entry, ext_idx)?;
                entry.extend_from_slice(&(rel.addend as u16).to_le_bytes());
            }

            if !fixupp.is_empty() && fixupp.len() + entry.len() > 900 {
                push_record(out, 0x9c, &fixupp)?;
                fixupp.clear();
            }
            fixupp.extend_from_slice(&entry);
            r_idx += 1;
        }
        if !fixupp.is_empty() {
            push_record(out, 0x9c, &fixupp)?;
        }

        pos += chunk;
    }
    Ok(())
}

/// Decodes either a legacy single-CODE OMF module or an extended host OMF module.
pub fn decode(bytes: &[u8], source_name: &str) -> Result<ParsedObject, OmfError> {
    let mut pos = 0usize;
    let mut done = false;
    let mut is_extended = false;
    let mut splittable_functions = false;
    let mut module_name = String::new();
    let mut lnames: Vec<String> = Vec::new();
    let mut segments: Vec<ParsedSegment> = Vec::new();
    let mut externs: Vec<String> = Vec::new();
    let mut weak_publics: BTreeSet<String> = BTreeSet::new();

    // Active LEDATA context for subsequent FIXUPP records.
    let mut last_ledata: Option<(usize, usize, usize)> = None; // (seg_vec_idx, offset, len)

    while pos < bytes.len() {
        if done || bytes.len() - pos < 4 {
            return Err(OmfError::new(
                50,
                format!("{source_name}: truncated or trailing OMF data at byte {pos}"),
            ));
        }
        let kind = bytes[pos];
        let rec_len = u16::from_le_bytes([bytes[pos + 1], bytes[pos + 2]]) as usize;
        if rec_len == 0 || rec_len > bytes.len() - pos - 3 {
            return Err(OmfError::new(
                50,
                format!(
                    "{source_name}: invalid OMF record 0x{kind:02x} length {rec_len} at byte {pos}"
                ),
            ));
        }
        let end = pos + 2 + rec_len; // index of checksum byte
        let sum = bytes[pos..=end]
            .iter()
            .fold(0u8, |acc, &b| acc.wrapping_add(b));
        if sum != 0 {
            return Err(OmfError::new(
                51,
                format!(
                    "{source_name}: OMF checksum mismatch in record 0x{kind:02x} at byte {pos}"
                ),
            ));
        }
        let payload = &bytes[pos + 3..end];
        let mut cursor = 0usize;

        match kind {
            0x80 => {
                // THEADR (sanitize to bare basename so decoded metadata never propagates host paths).
                let raw = read_name(payload, &mut cursor, source_name, pos)?;
                module_name = sanitize_theadr_name(&raw).to_string();
            }
            0x88 => {
                // COMENT
                if payload.len() >= 2
                    && payload[1] == EXTENDED_COMENT_CLASS
                    && &payload[2..] == EXTENDED_COMENT_MAGIC
                {
                    is_extended = true;
                } else if payload.len() >= 2
                    && payload[1] == FUNC_SECTIONS_COMENT_CLASS
                    && &payload[2..] == FUNC_SECTIONS_COMENT_MAGIC
                {
                    is_extended = true;
                    splittable_functions = true;
                } else if payload.len() >= 2 && payload[1] == WEAK_COMENT_CLASS {
                    is_extended = true;
                    cursor = 2;
                    while cursor < payload.len() {
                        let sym = read_name(payload, &mut cursor, source_name, pos)?;
                        weak_publics.insert(sym);
                    }
                } else if payload.len() >= 2 && payload[1] == SEG_ALIGN_COMENT_CLASS {
                    is_extended = true;
                    cursor = 2;
                    while cursor < payload.len() {
                        let seg_idx = read_idx(payload, &mut cursor, source_name, pos)?;
                        if cursor + 2 > payload.len() {
                            return Err(OmfError::new(
                                50,
                                format!("{source_name}: truncated SEG_ALIGN COMENT at byte {pos}"),
                            ));
                        }
                        let align =
                            u16::from_le_bytes([payload[cursor], payload[cursor + 1]]) as usize;
                        cursor += 2;
                        if seg_idx == 0 || seg_idx > segments.len() {
                            return Err(OmfError::new(
                                52,
                                format!(
                                    "{source_name}: SEG_ALIGN references invalid segment {seg_idx}"
                                ),
                            ));
                        }
                        if !align.is_power_of_two() || align > 32768 {
                            return Err(OmfError::new(
                                52,
                                format!(
                                    "{source_name}: invalid SEG_ALIGN alignment {align} (must be power of two <= 32768)"
                                ),
                            ));
                        }
                        if align > segments[seg_idx - 1].align {
                            segments[seg_idx - 1].align = align;
                        }
                    }
                }
            }
            0x96 => {
                // LNAMES
                while cursor < payload.len() {
                    let len = payload[cursor] as usize;
                    cursor += 1;
                    if cursor + len > payload.len() {
                        return Err(OmfError::new(
                            50,
                            format!("{source_name}: truncated LNAMES at byte {pos}"),
                        ));
                    }
                    let name = String::from_utf8_lossy(&payload[cursor..cursor + len]).into_owned();
                    cursor += len;
                    lnames.push(name);
                }
            }
            0x98 => {
                // SEGDEF
                if payload.len() < 6 {
                    return Err(OmfError::new(
                        52,
                        format!("{source_name}: truncated SEGDEF at byte {pos}"),
                    ));
                }
                let acbp = payload[0];
                // Bit 0 (P) must be 0 (16-bit), bit 1 (B) must be 0 (<64K).
                if (acbp & 0x03) != 0 {
                    return Err(OmfError::new(
                        52,
                        format!(
                            "{source_name}: unsupported 32-bit/64K SEGDEF attributes 0x{acbp:02x}"
                        ),
                    ));
                }
                let length = u16::from_le_bytes([payload[1], payload[2]]) as usize;
                cursor = 3;
                let name_idx = read_idx(payload, &mut cursor, source_name, pos)?;
                let class_idx = read_idx(payload, &mut cursor, source_name, pos)?;
                let _ovl_idx = read_idx(payload, &mut cursor, source_name, pos)?;

                let class_name = class_idx
                    .checked_sub(1)
                    .and_then(|i| lnames.get(i))
                    .map(|s| s.as_str())
                    .or_else(|| {
                        name_idx
                            .checked_sub(1)
                            .and_then(|i| lnames.get(i))
                            .map(|s| s.as_str())
                    })
                    .unwrap_or("CODE");

                let sec_kind = match class_name {
                    "RODATA" | "CONST" => {
                        is_extended = true;
                        SectionKind::Rodata
                    }
                    "DATA" => {
                        is_extended = true;
                        SectionKind::Data
                    }
                    "BSS" => {
                        is_extended = true;
                        SectionKind::Bss
                    }
                    "CODE" | "" => {
                        // Legacy single-CODE modules require paragraph alignment (align == 3).
                        let align = (acbp >> 5) & 0x07;
                        if align != 3 {
                            return Err(OmfError::new(
                                52,
                                format!(
                                    "{source_name}: CODE segment must be paragraph-aligned (got align={align})"
                                ),
                            ));
                        }
                        SectionKind::Code
                    }
                    other => {
                        return Err(OmfError::new(
                            52,
                            format!("{source_name}: unsupported OMF segment class '{other}'"),
                        ));
                    }
                };
                if length > MAX_SEGMENT_BYTES {
                    return Err(OmfError::new(
                        53,
                        format!(
                            "{source_name}: segment length {length} exceeds maximum {MAX_SEGMENT_BYTES}"
                        ),
                    ));
                }
                let seg_align = match (acbp >> 5) & 0x07 {
                    1 => 1,
                    2 => 2,
                    3 => 16,
                    4 => 256,
                    5 => 4,
                    _ => 1,
                };
                let data = if sec_kind == SectionKind::Bss {
                    Vec::new()
                } else {
                    vec![0u8; length]
                };
                segments.push(ParsedSegment {
                    kind: sec_kind,
                    length,
                    align: seg_align,
                    data,
                    publics: Vec::new(),
                    relocs: Vec::new(),
                });
            }
            0x9a => {
                // GRPDEF (DGROUP) — validated lightly, segment classes already identify DGROUP membership.
                is_extended = true;
                let _grp_name = read_idx(payload, &mut cursor, source_name, pos)?;
                while cursor < payload.len() {
                    if payload[cursor] != 0xff {
                        return Err(OmfError::new(
                            52,
                            format!(
                                "{source_name}: unsupported GRPDEF entry type 0x{:02x}",
                                payload[cursor]
                            ),
                        ));
                    }
                    cursor += 1;
                    let seg_idx = read_idx(payload, &mut cursor, source_name, pos)?;
                    if seg_idx == 0 || seg_idx > segments.len() {
                        return Err(OmfError::new(
                            52,
                            format!("{source_name}: GRPDEF references invalid segment {seg_idx}"),
                        ));
                    }
                }
            }
            0x8c => {
                // EXTDEF
                while cursor < payload.len() {
                    let sym = read_name(payload, &mut cursor, source_name, pos)?;
                    let _type_idx = read_idx(payload, &mut cursor, source_name, pos)?;
                    externs.push(sym);
                }
            }
            0x90 => {
                // PUBDEF
                let _group_idx = read_idx(payload, &mut cursor, source_name, pos)?;
                let seg_idx = read_idx(payload, &mut cursor, source_name, pos)?;
                if seg_idx == 0 || seg_idx > segments.len() {
                    return Err(OmfError::new(
                        52,
                        format!("{source_name}: PUBDEF references invalid segment {seg_idx}"),
                    ));
                }
                let seg = &mut segments[seg_idx - 1];
                while cursor < payload.len() {
                    let sym = read_name(payload, &mut cursor, source_name, pos)?;
                    if cursor + 2 > payload.len() {
                        return Err(OmfError::new(
                            50,
                            format!("{source_name}: truncated PUBDEF offset for '{sym}'"),
                        ));
                    }
                    let ofs = u16::from_le_bytes([payload[cursor], payload[cursor + 1]]) as usize;
                    cursor += 2;
                    let _type_idx = read_idx(payload, &mut cursor, source_name, pos)?;
                    if ofs > seg.length {
                        return Err(OmfError::new(
                            53,
                            format!(
                                "{source_name}: public '{sym}' offset {ofs} exceeds segment length {}",
                                seg.length
                            ),
                        ));
                    }
                    seg.publics.push((sym, ofs));
                }
            }
            0xa0 => {
                // LEDATA
                let seg_idx = read_idx(payload, &mut cursor, source_name, pos)?;
                if seg_idx == 0 || seg_idx > segments.len() {
                    return Err(OmfError::new(
                        52,
                        format!("{source_name}: LEDATA references invalid segment {seg_idx}"),
                    ));
                }
                if cursor + 2 > payload.len() {
                    return Err(OmfError::new(
                        50,
                        format!("{source_name}: truncated LEDATA offset at byte {pos}"),
                    ));
                }
                let ofs = u16::from_le_bytes([payload[cursor], payload[cursor + 1]]) as usize;
                cursor += 2;
                let chunk = &payload[cursor..];
                let seg = &mut segments[seg_idx - 1];
                if seg.kind == SectionKind::Bss {
                    return Err(OmfError::new(
                        52,
                        format!("{source_name}: LEDATA not allowed in BSS segment"),
                    ));
                }
                if ofs > seg.length || chunk.len() > seg.length - ofs {
                    return Err(OmfError::new(
                        53,
                        format!(
                            "{source_name}: LEDATA range {ofs}..{} exceeds segment length {}",
                            ofs + chunk.len(),
                            seg.length
                        ),
                    ));
                }
                seg.data[ofs..ofs + chunk.len()].copy_from_slice(chunk);
                last_ledata = Some((seg_idx - 1, ofs, chunk.len()));
            }
            0x9c => {
                // FIXUPP
                let (seg_vec_idx, ledata_ofs, ledata_len) = last_ledata.ok_or_else(|| {
                    OmfError::new(
                        55,
                        format!("{source_name}: FIXUPP without preceding LEDATA at byte {pos}"),
                    )
                })?;
                let seg = &mut segments[seg_vec_idx];
                while cursor < payload.len() {
                    if payload.len() - cursor < 4 {
                        return Err(OmfError::new(
                            55,
                            format!("{source_name}: truncated FIXUPP subrecord at byte {pos}"),
                        ));
                    }
                    let b0 = payload[cursor];
                    let b1 = payload[cursor + 1];
                    let fixdat = payload[cursor + 2];
                    cursor += 3;
                    if (b0 & 0xc0) != 0xc0 {
                        return Err(OmfError::new(
                            55,
                            format!(
                                "{source_name}: unsupported FIXUPP locat 0x{b0:02x} at byte {pos}"
                            ),
                        ));
                    }
                    let loc = (b0 >> 2) & 0x0f;
                    let rel_kind = RelocKind::from_omf_loc_bits(loc).ok_or_else(|| {
                        OmfError::new(
                            55,
                            format!("{source_name}: unsupported FIXUPP location kind {loc}"),
                        )
                    })?;
                    if rel_kind != RelocKind::Far32 {
                        is_extended = true;
                    }
                    let d = (((b0 & 0x03) as usize) << 8) | (b1 as usize);
                    if d > ledata_len || ledata_len - d < rel_kind.width() {
                        return Err(OmfError::new(
                            55,
                            format!(
                                "{source_name}: FIXUPP offset {d} (width {}) exceeds LEDATA chunk ({ledata_len})",
                                rel_kind.width()
                            ),
                        ));
                    }
                    let has_disp = match fixdat {
                        0x56 => false,
                        0x52 => {
                            is_extended = true;
                            true
                        }
                        _ => {
                            return Err(OmfError::new(
                                55,
                                format!("{source_name}: unsupported FIXUPP fixdat 0x{fixdat:02x}"),
                            ));
                        }
                    };
                    let ext_idx = read_idx(payload, &mut cursor, source_name, pos)?;
                    if ext_idx == 0 || ext_idx > externs.len() {
                        return Err(OmfError::new(
                            55,
                            format!(
                                "{source_name}: FIXUPP external index {ext_idx} out of range (1..={})",
                                externs.len()
                            ),
                        ));
                    }
                    let addend = if has_disp {
                        if cursor + 2 > payload.len() {
                            return Err(OmfError::new(
                                55,
                                format!(
                                    "{source_name}: truncated FIXUPP displacement at byte {pos}"
                                ),
                            ));
                        }
                        let raw = u16::from_le_bytes([payload[cursor], payload[cursor + 1]]);
                        cursor += 2;
                        raw as i16
                    } else {
                        0
                    };
                    seg.relocs.push(Reloc {
                        offset: ledata_ofs + d,
                        kind: rel_kind,
                        symbol: externs[ext_idx - 1].clone(),
                        addend,
                    });
                }
            }
            0x8a => {
                // MODEND
                done = true;
            }
            other => {
                return Err(OmfError::new(
                    57,
                    format!("{source_name}: unsupported OMF record 0x{other:02x} at byte {pos}"),
                ));
            }
        }
        pos = end + 1;
    }

    if !done || segments.is_empty() {
        return Err(OmfError::new(
            50,
            format!("{source_name}: missing MODEND or SEGDEF"),
        ));
    }

    Ok(ParsedObject {
        source_name: source_name.into(),
        module_name,
        is_extended,
        splittable_functions,
        segments,
        weak_publics,
    })
}

// ============================================================================
// Shared Atom Splitting, Fine-Grained GC & Iterative Safe ICF (MZ/COM & NE)
// ============================================================================

/// Controls Identical Code Folding (ICF) behavior in `host_link` and `win16_ne`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum IcfMode {
    /// Disable CODE ICF (RODATA deduplication still runs).
    None,
    /// Fold byte-identical pure/relocated functions whose addresses are NOT taken
    /// (including far pointer data) and are not protected entry/export roots.
    #[default]
    Safe,
    /// Fold all byte-identical functions (except protected entry roots), even if address-taken.
    All,
}

/// Summary statistics from `fold_identical_atoms`.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct IcfStats {
    pub folded_code_funcs: usize,
    pub folded_code_bytes: usize,
    pub folded_rodata_items: usize,
    pub folded_rodata_bytes: usize,
    pub dropped_weak_atoms: usize,
}

/// Tightest guaranteed power-of-two alignment for a span starting at `start`
/// inside a segment aligned to `seg_align`.
pub(crate) fn span_req_align(seg_align: usize, start: usize) -> usize {
    let seg_align = seg_align.max(1);
    if start == 0 {
        seg_align
    } else if seg_align.is_power_of_two() {
        seg_align
            .min(1usize << start.trailing_zeros().min(15))
            .max(1)
    } else if start.is_multiple_of(seg_align) {
        seg_align
    } else {
        1
    }
}

/// Groups a segment's publics into sorted contiguous spans `(start, end, Vec<name>)`.
fn segment_public_spans(seg: &ParsedSegment) -> Option<Vec<(usize, usize, Vec<String>)>> {
    if seg.publics.is_empty() {
        return None;
    }
    let mut sorted: Vec<(&str, usize)> =
        seg.publics.iter().map(|(n, o)| (n.as_str(), *o)).collect();
    sorted.sort_by_key(|&(_, o)| o);
    if sorted[0].1 != 0 || sorted.last().unwrap().1 > seg.length {
        return None;
    }
    let mut groups: Vec<(usize, usize, Vec<String>)> = Vec::new();
    let mut i = 0;
    while i < sorted.len() {
        let start = sorted[i].1;
        let mut names = Vec::new();
        while i < sorted.len() && sorted[i].1 == start {
            names.push(sorted[i].0.to_string());
            i += 1;
        }
        let end = if i < sorted.len() {
            sorted[i].1
        } else {
            seg.length
        };
        groups.push((start, end, names));
    }
    Some(groups)
}

/// Splits extended OMF objects into fine-grained single-function (`CODE` when
/// `splittable_functions == true`) and single-symbol (`RODATA`/`DATA`/`BSS`) atoms.
/// Legacy objects (`!is_extended`) and non-splittable segments pass through untouched.
pub fn split_into_atoms(objects: &[ParsedObject]) -> Vec<ParsedObject> {
    let mut sym_addend_bounds: HashMap<&str, (i16, i16)> = HashMap::new();
    for obj in objects {
        for seg in &obj.segments {
            for rel in &seg.relocs {
                sym_addend_bounds
                    .entry(rel.symbol.as_str())
                    .and_modify(|(lo, hi)| {
                        *lo = (*lo).min(rel.addend);
                        *hi = (*hi).max(rel.addend);
                    })
                    .or_insert((rel.addend, rel.addend));
            }
        }
    }

    let mut atoms = Vec::with_capacity(objects.len());

    for obj in objects {
        if !obj.is_extended {
            atoms.push(obj.clone());
            continue;
        }

        for seg in &obj.segments {
            let can_try_split = match seg.kind {
                SectionKind::Code => obj.splittable_functions,
                SectionKind::Rodata | SectionKind::Data | SectionKind::Bss => true,
            };

            let split_result = if can_try_split {
                try_split_segment(obj, seg, &sym_addend_bounds)
            } else {
                None
            };

            if let Some(mut split_atoms) = split_result {
                atoms.append(&mut split_atoms);
            } else {
                let seg_syms: BTreeSet<&str> =
                    seg.publics.iter().map(|(n, _)| n.as_str()).collect();
                let weak_publics = obj
                    .weak_publics
                    .iter()
                    .filter(|w| seg_syms.contains(w.as_str()))
                    .cloned()
                    .collect();
                atoms.push(ParsedObject {
                    source_name: obj.source_name.clone(),
                    module_name: obj.module_name.clone(),
                    is_extended: true,
                    splittable_functions: false,
                    segments: vec![seg.clone()],
                    weak_publics,
                });
            }
        }
    }

    atoms
}

fn try_split_segment(
    obj: &ParsedObject,
    seg: &ParsedSegment,
    sym_addend_bounds: &HashMap<&str, (i16, i16)>,
) -> Option<Vec<ParsedObject>> {
    let groups = segment_public_spans(seg)?;

    for (start, end, names) in &groups {
        let span_len = end - start;
        for name in names {
            if let Some(&(lo, hi)) = sym_addend_bounds.get(name.as_str())
                && (lo < 0 || (hi as usize) > span_len)
            {
                return None;
            }
        }
    }

    let mut span_relocs: Vec<Vec<Reloc>> = vec![Vec::new(); groups.len()];
    for rel in &seg.relocs {
        let rel_end = rel.offset + rel.kind.width();
        let idx = groups.partition_point(|&(start, _, _)| start <= rel.offset);
        if idx == 0 {
            return None;
        }
        let span_idx = idx - 1;
        let (start, end, _) = &groups[span_idx];
        if rel.offset < *start || rel_end > *end {
            return None;
        }
        span_relocs[span_idx].push(Reloc {
            offset: rel.offset - *start,
            kind: rel.kind,
            symbol: rel.symbol.clone(),
            addend: rel.addend,
        });
    }

    let mut out = Vec::with_capacity(groups.len());
    for ((start, end, names), relocs) in groups.into_iter().zip(span_relocs) {
        let span_len = end - start;
        let data = if seg.kind == SectionKind::Bss {
            Vec::new()
        } else {
            seg.data[start..end].to_vec()
        };
        let req_align = span_req_align(seg.align, start);
        let weak_publics: BTreeSet<String> = names
            .iter()
            .filter(|n| obj.weak_publics.contains(n.as_str()))
            .cloned()
            .collect();
        let publics: Vec<(String, usize)> = names.into_iter().map(|n| (n, 0)).collect();
        out.push(ParsedObject {
            source_name: obj.source_name.clone(),
            module_name: obj.module_name.clone(),
            is_extended: true,
            splittable_functions: seg.kind == SectionKind::Code && obj.splittable_functions,
            segments: vec![ParsedSegment {
                kind: seg.kind,
                length: span_len,
                align: req_align,
                data,
                publics,
                relocs,
            }],
            weak_publics,
        });
    }
    Some(out)
}

/// Compute reachability once for the public borrowed API and the owning linkers.
/// Only duplicate strong definitions need a list. Keep *all* of those for diagnostics.
fn reachable_atoms(atoms: &[ParsedObject], roots: &[&str]) -> Vec<bool> {
    use std::collections::hash_map::Entry;

    let mut providers = HashMap::with_capacity(atoms.len());
    let mut duplicates: HashMap<&str, Vec<usize>> = HashMap::new();
    for (idx, atom) in atoms.iter().enumerate() {
        for seg in &atom.segments {
            for (name, _) in &seg.publics {
                let weak = atom.weak_publics.contains(name);
                match providers.entry(name.as_str()) {
                    Entry::Vacant(e) => {
                        e.insert((idx, weak));
                    }
                    Entry::Occupied(mut e) if !weak => {
                        if e.get().1 {
                            e.insert((idx, false));
                        } else {
                            duplicates.entry(name).or_default().push(idx);
                        }
                    }
                    Entry::Occupied(_) => {}
                }
            }
        }
    }

    let mut keep = vec![false; atoms.len()];
    let mut queue = VecDeque::new();
    let mut enqueue = |sym: &str, queue: &mut VecDeque<usize>| {
        if let Some(&(idx, _)) = providers.get(sym) {
            if !keep[idx] {
                keep[idx] = true;
                queue.push_back(idx);
            }
            if let Some(others) = duplicates.get(sym) {
                for &other in others {
                    if !keep[other] {
                        keep[other] = true;
                        queue.push_back(other);
                    }
                }
            }
        }
    };
    for sym in roots {
        enqueue(sym, &mut queue);
    }
    while let Some(idx) = queue.pop_front() {
        for seg in &atoms[idx].segments {
            for rel in &seg.relocs {
                enqueue(&rel.symbol, &mut queue);
            }
        }
    }
    keep
}

/// Strong-preferring atom reachability garbage collection (BFS from `roots`).
pub fn gc_atoms<'a>(atoms: &'a [ParsedObject], roots: &[&str]) -> (Vec<&'a ParsedObject>, usize) {
    let keep = reachable_atoms(atoms, roots);
    let kept: Vec<_> = atoms
        .iter()
        .zip(keep)
        .filter_map(|(a, k)| k.then_some(a))
        .collect();
    let dropped = atoms.len() - kept.len();
    (kept, dropped)
}

/// Move retained atoms into ICF without cloning every body, symbol and relocation.
/// If no root was found, keep the original input for the linker's entry diagnostic.
pub(crate) fn gc_link_inputs(
    mut atoms: Vec<ParsedObject>,
    roots: &[&str],
) -> (Vec<ParsedObject>, usize) {
    let keep = reachable_atoms(&atoms, roots);
    let before = atoms.len();
    if keep.iter().any(|&k| k) {
        let mut keep = keep.into_iter();
        atoms.retain(|_| keep.next().unwrap());
    }
    let dropped = before - atoms.len();
    (atoms, dropped)
}

mod icf;
pub(crate) mod packing;
pub use icf::fold_identical_atoms;

fn read_idx(
    payload: &[u8],
    cursor: &mut usize,
    source: &str,
    rec_pos: usize,
) -> Result<usize, OmfError> {
    if *cursor >= payload.len() {
        return Err(OmfError::new(
            50,
            format!("{source}: truncated OMF index at byte {rec_pos}"),
        ));
    }
    let a = payload[*cursor] as usize;
    *cursor += 1;
    if a < 128 {
        return Ok(a);
    }
    if *cursor >= payload.len() {
        return Err(OmfError::new(
            50,
            format!("{source}: truncated 2-byte OMF index at byte {rec_pos}"),
        ));
    }
    let b = payload[*cursor] as usize;
    *cursor += 1;
    Ok(((a & 0x7f) << 8) | b)
}

fn read_name(
    payload: &[u8],
    cursor: &mut usize,
    source: &str,
    rec_pos: usize,
) -> Result<String, OmfError> {
    if *cursor >= payload.len() {
        return Err(OmfError::new(
            50,
            format!("{source}: truncated OMF name at byte {rec_pos}"),
        ));
    }
    let len = payload[*cursor] as usize;
    *cursor += 1;
    if len == 0 || *cursor + len > payload.len() {
        return Err(OmfError::new(
            50,
            format!("{source}: invalid OMF name length {len} at byte {rec_pos}"),
        ));
    }
    let name = String::from_utf8_lossy(&payload[*cursor..*cursor + len]).into_owned();
    *cursor += len;
    Ok(name)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roundtrip_extended_object_all_sections_relocs_and_long_symbols() {
        let mut obj = Object::new("test_mod");
        let long_sym = format!("_ZN{}", "a".repeat(190)); // > legacy 127-byte cap, <= 255
        obj.code.public("_start");
        obj.code.public(&long_sym);
        obj.code.mov_reg_near(0, "RO_STR", 3); // Near16 with positive addend
        obj.code.mov_reg_near(3, "DATA_VAR", -2); // Near16 with negative addend
        obj.code.mov_reg_thunk(0, &long_sym); // Thunk16
        obj.code.seg_reloc("BSS_BUF"); // Seg16
        obj.code.far_call("rust16_call_indirect"); // Far32
        obj.code.emit(&[0xcb]);

        let ro_ofs = obj.rodata.define("RO_STR", 2, b"hello world\0");
        assert_eq!(ro_ofs, 0);
        let vt_ofs = obj.rodata.define("VTABLE", 2, &[0, 0, 0, 0]);
        obj.rodata.reloc(vt_ofs, RelocKind::Thunk16, &long_sym, 0);
        obj.rodata.reloc(vt_ofs + 2, RelocKind::Near16, "RO_STR", 6);

        let d_ofs = obj.data.define("DATA_VAR", 2, &0x1234u16.to_le_bytes());
        assert_eq!(d_ofs, 0);
        let b_ofs = obj.bss.define("BSS_BUF", 2, 128);
        assert_eq!(b_ofs, 0);

        let encoded = obj.finish().expect("encode extended OMF");

        // Verify every OMF record checksum sums to 0 mod 256.
        let mut p = 0;
        while p < encoded.len() {
            let n = u16::from_le_bytes([encoded[p + 1], encoded[p + 2]]) as usize;
            let sum = encoded[p..p + 3 + n]
                .iter()
                .fold(0u8, |acc, &b| acc.wrapping_add(b));
            assert_eq!(sum, 0, "bad OMF checksum at byte {p}");
            p += 3 + n;
        }

        let parsed = decode(&encoded, "test.obj").expect("decode extended OMF");
        assert!(parsed.is_extended);
        assert_eq!(parsed.module_name, "test_mod");
        assert_eq!(parsed.segments.len(), 4);
        assert_eq!(parsed.segments[0].kind, SectionKind::Code);
        assert_eq!(parsed.segments[1].kind, SectionKind::Rodata);
        assert_eq!(parsed.segments[2].kind, SectionKind::Data);
        assert_eq!(parsed.segments[3].kind, SectionKind::Bss);
        assert_eq!(parsed.segments[3].length, 128);

        // Check relocations roundtripped with exact kinds and signed addends.
        let code_rels = &parsed.segments[0].relocs;
        assert_eq!(code_rels.len(), 5);
        assert_eq!(code_rels[0].kind, RelocKind::Near16);
        assert_eq!(code_rels[0].addend, 3);
        assert_eq!(code_rels[1].kind, RelocKind::Near16);
        assert_eq!(code_rels[1].addend, -2);
        assert_eq!(code_rels[2].kind, RelocKind::Thunk16);
        assert_eq!(code_rels[2].symbol, long_sym);
        assert_eq!(code_rels[3].kind, RelocKind::Seg16);
        assert_eq!(code_rels[4].kind, RelocKind::Far32);
        assert_eq!(code_rels[4].symbol, "rust16_call_indirect");
    }

    #[test]
    fn dense_fixupp_records_chunk_cleanly() {
        // 300 2-byte relocations inside one 600-byte RODATA table -> requires multiple FIXUPP records.
        let mut obj = Object::new("dense");
        obj.code.emit(&[0xcb]);
        let table_bytes = vec![0u8; 600];
        let base = obj.rodata.define("TABLE", 2, &table_bytes);
        for i in 0..300 {
            obj.rodata
                .reloc(base + i * 2, RelocKind::Near16, "TABLE", (i * 2) as i16);
        }
        let encoded = obj.finish().expect("encode dense relocs");
        let parsed = decode(&encoded, "dense.obj").expect("decode dense relocs");
        assert_eq!(parsed.segments[1].relocs.len(), 300);
        for (i, r) in parsed.segments[1].relocs.iter().enumerate() {
            assert_eq!(r.offset, i * 2);
            assert_eq!(r.addend, (i * 2) as i16);
        }
    }

    #[test]
    fn branch_relaxation_updates_near_and_thunk_reloc_offsets() {
        let mut obj = Object::new("relax");
        obj.code.branch(0x74, "target"); // shrinks from 5 bytes to 2 bytes!
        obj.code.emit(&[0x90; 10]);
        obj.code.label("target");
        obj.code.mov_reg_near(0, "SYM_A", 0);
        obj.code.mov_reg_thunk(3, "FN_B");
        obj.code.emit(&[0xcb]);
        let encoded = obj.finish_mir().expect("finish_mir");
        let parsed = decode(&encoded, "relax.obj").expect("decode");
        // After shrinking branch from 5 to 2: target is at 2 + 10 = 12.
        // mov ax, imm16 -> opcode at 12, imm16 at 13.
        // mov bx, imm16 -> opcode at 15, imm16 at 16.
        assert_eq!(parsed.segments[0].relocs[0].offset, 13);
        assert_eq!(parsed.segments[0].relocs[1].offset, 16);
    }

    #[test]
    fn decode_rejects_corrupt_checksum_with_code_51() {
        let mut obj = Object::new("bad");
        obj.code.emit(&[0xcb]);
        let mut bytes = obj.finish().unwrap();
        bytes[3] ^= 0x01;
        let err = decode(&bytes, "bad.obj").unwrap_err();
        assert_eq!(err.code, 51);
        assert!(err.message.contains("bad.obj"));
    }

    #[test]
    fn weak_publics_code_off16_and_near_call_relaxation() {
        let mut obj = Object::new("weak_and_e8");
        obj.code.public("entry");
        obj.code.public("weak_fn");
        obj.mark_weak("weak_fn");
        obj.code.branch(0x74, "after"); // shrinks 5 -> 2 bytes
        obj.code.relative(0xe8, "local_sub"); // fixed 3-byte CALL rel16!
        obj.code.label("after");
        obj.code.mov_reg_code_off(0, "weak_fn", 4);
        obj.code.emit(&[0xcb]);
        obj.code.label("local_sub");
        obj.code.emit(&[0xc3]);

        obj.rodata.define("WEAK_CONST", 2, &[1, 2]);
        obj.mark_weak("WEAK_CONST");

        let bytes = obj.finish_mir().expect("finish_mir with 0xE8 and weak");
        let parsed = decode(&bytes, "weak_and_e8.obj").expect("decode");
        assert!(parsed.is_extended);
        assert!(parsed.weak_publics.contains("weak_fn"));
        assert!(parsed.weak_publics.contains("WEAK_CONST"));
        assert!(!parsed.weak_publics.contains("entry"));

        // Verify 0xE8 CALL stayed 3 bytes at offset 2 and targets local_sub at offset 9 (delta = 9 - 5 = 4)!
        let code = &parsed.segments[0].data;
        assert_eq!(&code[0..2], &[0x74, 3]); // jz +3 (skips 3-byte call)
        assert_eq!(code[2], 0xe8);
        assert_eq!(i16::from_le_bytes([code[3], code[4]]), 4); // 5 + 4 = 9 == local_sub!
        assert_eq!(code[9], 0xc3);

        // Verify CodeOff16 relocation roundtripped cleanly with addend 4.
        assert_eq!(parsed.segments[0].relocs.len(), 1);
        assert_eq!(parsed.segments[0].relocs[0].kind, RelocKind::CodeOff16);
        assert_eq!(parsed.segments[0].relocs[0].offset, 6);
        assert_eq!(parsed.segments[0].relocs[0].addend, 4);
    }

    #[test]
    fn long_utf8_module_name_truncates_on_char_boundary_and_invalid_seg_align_is_rejected() {
        // 1. Multi-byte UTF-8 module name > 255 bytes must never panic on char boundary.
        let mut obj = Object::new("模".repeat(100)); // 300 UTF-8 bytes
        obj.code.public("_start");
        obj.code.emit(&[0xcb]);
        let bytes = obj.finish().expect("encode long UTF-8 module name");
        let parsed = decode(&bytes, "utf8.obj").expect("decode long UTF-8 module name");
        assert!(parsed.module_name.len() <= 255);
        assert_eq!(parsed.module_name.len() % 3, 0);

        // 2. Non-power-of-two segment alignment fails cleanly in encode and decode.
        let mut bad = Object::new("bad_align");
        bad.code.emit(&[0xcb]);
        bad.rodata.define("BAD", 3, &[1, 2, 3]);
        assert!(bad.finish().is_err());

        // Craft a valid OMF with SEG_ALIGN = 3 to test decoder rejection (code 52).
        let mut good = Object::new("ok_align");
        good.code.emit(&[0xcb]);
        good.rodata.define("OK", 16, &[0; 16]);
        let mut raw = good.finish().unwrap();
        // Locate COMENT 0xA3 record and mutate alignment 16 -> 3, fixing checksum.
        let mut p = 0;
        let mut patched = false;
        while p < raw.len() {
            let kind = raw[p];
            let rec_len = u16::from_le_bytes([raw[p + 1], raw[p + 2]]) as usize;
            let end = p + 2 + rec_len;
            if kind == 0x88 && rec_len >= 6 && raw[p + 4] == SEG_ALIGN_COMENT_CLASS {
                raw[p + 6] = 3;
                raw[p + 7] = 0;
                let sum = raw[p..end].iter().fold(0u8, |a, &b| a.wrapping_add(b));
                raw[end] = 0u8.wrapping_sub(sum);
                patched = true;
                break;
            }
            p = end + 1;
        }
        assert!(patched);
        let err = decode(&raw, "bad_align.obj").unwrap_err();
        assert_eq!(err.code, 52);
    }

    #[test]
    fn theadr_strips_host_directory_paths_on_encode_and_decode() {
        for (raw, expected) in [
            (r"C:\Users\SecretUser\.gemini\scratch\proj\cgu0.o", "cgu0.o"),
            ("/home/secret_user/rust16/src/main.rs", "main.rs"),
            (r"D:foo_mod", "foo_mod"),
            (r"C:\Users\SecretUser\", "M"),
            ("", "M"),
            ("..", "M"),
        ] {
            let mut obj = Object::new(raw);
            obj.code.public("entry");
            obj.code.emit(&[0xcb]);
            let bytes = obj.finish().expect("encode sanitized THEADR");
            // Raw OMF bytes must NEVER contain any host directory marker!
            for forbidden in [
                b"SecretUser".as_slice(),
                b"secret_user",
                b"Users",
                b"/home/",
                b".gemini",
            ] {
                assert!(
                    !bytes.windows(forbidden.len()).any(|w| w == forbidden),
                    "OMF leaked {:?} from raw module name '{}'",
                    std::str::from_utf8(forbidden),
                    raw
                );
            }
            let parsed = decode(&bytes, r"C:\Users\SecretUser\input.obj").expect("decode");
            assert_eq!(parsed.module_name, expected);
        }
    }

    #[test]
    fn coment_0xa4_splittable_functions_atom_gc_and_iterative_safe_icf() {
        let mut obj = Object::new("phase_k_atoms");
        obj.splittable_functions = true;

        // Entry calls wrap_a, wrap_b, rec_a, rec_b, and takes Thunk16 of addr_a & addr_b + vtables.
        obj.code.public("_start");
        obj.code.far_call("wrap_a");
        obj.code.far_call("wrap_b");
        obj.code.far_call("rec_a");
        obj.code.far_call("rec_b");
        obj.code.mov_reg_thunk(0, "addr_a");
        obj.code.mov_reg_thunk(3, "addr_b");
        obj.code.mov_reg_near(1, "VT_A", 0);
        obj.code.mov_reg_near(2, "VT_B", 0);
        obj.code.emit(&[0xcb]);

        // 2-level call tree duplicates: wrap_a -> leaf_a, wrap_b -> leaf_b!
        obj.code.public("wrap_a");
        obj.code.far_call("leaf_a");
        obj.code.emit(&[0xcb]);
        obj.code.public("wrap_b");
        obj.code.far_call("leaf_b");
        obj.code.emit(&[0xcb]);
        obj.code.public("leaf_a");
        obj.code.emit(&[0xb8, 7, 0, 0xcb]);
        obj.code.public("leaf_b");
        obj.code.emit(&[0xb8, 7, 0, 0xcb]);

        // Self-recursive identical functions!
        obj.code.public("rec_a");
        obj.code.far_call("rec_a");
        obj.code.emit(&[0x40, 0xcb]);
        obj.code.public("rec_b");
        obj.code.far_call("rec_b");
        obj.code.emit(&[0x40, 0xcb]);

        // Address-taken identical functions (must stay separate in Safe ICF, fold in All ICF!).
        obj.code.public("addr_a");
        obj.code.emit(&[0xb8, 9, 0, 0xcb]);
        obj.code.public("addr_b");
        obj.code.emit(&[0xb8, 9, 0, 0xcb]);

        // Dead unreachable function + dead RODATA inside the SAME CGU!
        obj.code.public("dead_fn");
        obj.code.mov_reg_near(0, "DEAD_RO", 0);
        obj.code.emit(&[0x90; 64]);
        obj.code.emit(&[0xcb]);

        let vt_a = obj.rodata.define("VT_A", 2, &[0, 0, 0x55, 0xAA]);
        obj.rodata.reloc(vt_a, RelocKind::Thunk16, "addr_a", 0);
        let vt_b = obj.rodata.define("VT_B", 2, &[0, 0, 0x55, 0xAA]);
        obj.rodata.reloc(vt_b, RelocKind::Thunk16, "addr_a", 0);
        obj.rodata.define("DEAD_RO", 2, &[0xDE; 128]);

        let raw = obj.finish().expect("encode COMENT 0xA4 object");
        let parsed = decode(&raw, "phase_k_atoms.obj").expect("decode");
        assert!(parsed.splittable_functions);

        let atoms = split_into_atoms(&[parsed]);
        let (kept_refs, dropped) = gc_atoms(&atoms, &["_start"]);
        assert_eq!(dropped, 2); // dead_fn + DEAD_RO dropped!
        let kept_owned: Vec<ParsedObject> = kept_refs.into_iter().cloned().collect();

        let prot: BTreeSet<String> = ["_start".into()].into_iter().collect();
        let (safe_atoms, safe_st) = fold_identical_atoms(kept_owned.clone(), IcfMode::Safe, &prot);
        // leaf_b -> leaf_a, wrap_b -> wrap_a (pass 2!), rec_b -> rec_a = 3 folded code funcs!
        // addr_b MUST NOT fold under Safe ICF! VT_B -> VT_A = 1 folded relocated RODATA item!
        assert_eq!(safe_st.folded_code_funcs, 3);
        assert_eq!(safe_st.folded_rodata_items, 1);
        assert_eq!(safe_st.folded_rodata_bytes, 4);
        assert!(
            safe_atoms
                .iter()
                .any(|a| a.segments[0].publics.iter().any(|(n, _)| n == "addr_a")
                    && !a.segments[0].publics.iter().any(|(n, _)| n == "addr_b"))
        );

        let (_all_atoms, all_st) = fold_identical_atoms(kept_owned, IcfMode::All, &prot);
        assert_eq!(all_st.folded_code_funcs, 4); // addr_b also folded under IcfMode::All!
    }
}
