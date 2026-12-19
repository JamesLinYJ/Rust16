//! Windows 3.1 386 Enhanced Mode 32-bit Ring-0 Linear Executable (`LE` / `DEV386` VxD)
//! linker and structural validator (`rust16-link --le`).
//!
//! Consumes an ELF32 binary linked with `--emit-relocs` (preserving `.symtab` and `.rel.*`),
//! a `.DEF` file (`EXETYPE DEV386`, `EXPORTS VDD_DDB @1`), and an optional `res_manifest.json`
//! (`version` -> Win16 `.RES` `VS_VERSION_INFO` at `winresoff`/`winreslen`), and emits an
//! authentic Windows 3.1 `.386` Virtual Device Driver (`VxD`).

use crate::host_link::LinkError;
use crate::win16_ne::{
    DefFile, NE_STUB_SIZE, VersionSpec, build_dos_mz_stub, build_win16_version_res_record,
    parse_def, parse_manifest_version,
};
use std::collections::{BTreeMap, HashMap};
use std::fs;
use std::path::Path;

pub const LE_MAGIC: &[u8; 2] = b"LE";
pub const LE_HEADER_SIZE: usize = 0xC4; // 196 bytes
pub const LE_PAGE_SIZE: usize = 4096;
pub const LE_CPU_386: u16 = 2;
pub const LE_OS_DEV386: u16 = 4;
pub const LE_MOD_FLAGS_VXD: u32 = 0x0002_0000;
pub const LE_DDK_VER_WIN31: u16 = 0x030A;

pub const LE_OBJ_READ: u32 = 0x0001;
pub const LE_OBJ_WRITE: u32 = 0x0002;
pub const LE_OBJ_EXEC: u32 = 0x0004;
pub const LE_OBJ_DISCARD: u32 = 0x0010;
pub const LE_OBJ_PRELOAD: u32 = 0x0040;
pub const LE_OBJ_BIGDEF: u32 = 0x2000;

pub const LE_FIXUP_SRC_OFF32: u8 = 0x07;
pub const LE_FIXUP_SRC_REL32: u8 = 0x08;
pub const LE_FIXUP_FLAG_INTERNAL: u8 = 0x00;
pub const LE_FIXUP_FLAG_OFF32: u8 = 0x10;

// ELF32 constants
const ET_REL: u16 = 1;
const ET_EXEC: u16 = 2;
const EM_386: u16 = 3;
const SHT_SYMTAB: u32 = 2;
const SHT_RELA: u32 = 4;
const SHT_NOBITS: u32 = 8;
const SHT_REL: u32 = 9;
const SHF_ALLOC: u32 = 0x2;
const R_386_NONE: u32 = 0;
const R_386_32: u32 = 1;
const R_386_PC32: u32 = 2;
const R_386_PLT32: u32 = 4;

#[derive(Debug, Clone, Default)]
pub struct LeLinkOptions {
    pub show_stats: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeLinkStats {
    pub module_name: String,
    pub object_count: usize,
    pub page_count: usize,
    pub export_count: usize,
    pub fixup_count: usize,
    pub devid: u16,
    pub winres_bytes: usize,
    pub output_bytes: usize,
}

impl std::fmt::Display for LeLinkStats {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "rust16-link LE '{}': {} objects, {} pages (4 KiB), {} exports, {} fixups, devid=0x{:04x}, winres={} B, output={} B",
            self.module_name,
            self.object_count,
            self.page_count,
            self.export_count,
            self.fixup_count,
            self.devid,
            self.winres_bytes,
            self.output_bytes
        )
    }
}

/// Links an ELF32 (`--emit-relocs`), `.DEF`, and optional `res_manifest.json` into a `.386` `LE` VxD.
pub fn link_le_files(
    elf_path: &str,
    def_path: &str,
    res_manifest_path: Option<&str>,
    output_path: &str,
    opts: &LeLinkOptions,
) -> Result<LeLinkStats, LinkError> {
    let elf_bytes = fs::read(elf_path)
        .map_err(|e| LinkError::new(11, format!("cannot read ELF32 '{elf_path}': {e}")))?;
    let def_text = fs::read_to_string(def_path)
        .map_err(|e| LinkError::new(11, format!("cannot read .DEF '{def_path}': {e}")))?;
    let def = parse_def(&def_text)?;
    let version = match res_manifest_path {
        Some(path) => parse_manifest_version(Path::new(path))?,
        None => None,
    };
    let (le_bytes, stats) = build_le_vxd(&elf_bytes, &def, version.as_ref(), opts)?;
    fs::write(Path::new(output_path), &le_bytes)
        .map_err(|e| LinkError::new(13, format!("cannot write LE output '{output_path}': {e}")))?;
    Ok(stats)
}

// ============================================================================
// 1. Minimal ELF32 + Relocation + Symbol Table Reader
// ============================================================================

struct ElfSection {
    name: String,
    sh_type: u32,
    sh_flags: u32,
    sh_addr: u32,
    sh_offset: usize,
    sh_size: usize,
    sh_link: u32,
    sh_info: u32,
    sh_addralign: usize,
}

struct ElfSymbol {
    name: String,
    st_value: u32,
    st_shndx: u16,
}

struct ElfReloc {
    target_sec_idx: usize,
    r_offset: u32,
    r_sym: usize,
    r_type: u32,
    r_addend: Option<i32>,
}

struct ParsedElf32<'a> {
    bytes: &'a [u8],
    e_type: u16,
    sections: Vec<ElfSection>,
    symbols: Vec<ElfSymbol>,
    relocs: Vec<ElfReloc>,
}

fn r_u16(b: &[u8], o: usize) -> Result<u16, LinkError> {
    if o + 2 > b.len() {
        return Err(LinkError::new(51, "truncated ELF32 u16"));
    }
    Ok(u16::from_le_bytes([b[o], b[o + 1]]))
}

fn r_u32(b: &[u8], o: usize) -> Result<u32, LinkError> {
    if o + 4 > b.len() {
        return Err(LinkError::new(51, "truncated ELF32 u32"));
    }
    Ok(u32::from_le_bytes([b[o], b[o + 1], b[o + 2], b[o + 3]]))
}

fn read_cstr(table: &[u8], offset: usize) -> String {
    if offset >= table.len() {
        return String::new();
    }
    let rest = &table[offset..];
    let end = rest.iter().position(|&c| c == 0).unwrap_or(rest.len());
    String::from_utf8_lossy(&rest[..end]).into_owned()
}

fn parse_elf32(bytes: &[u8]) -> Result<ParsedElf32<'_>, LinkError> {
    if bytes.len() < 52 || &bytes[0..4] != b"\x7fELF" {
        return Err(LinkError::new(51, "input is not an ELF binary"));
    }
    if bytes[4] != 1 || bytes[5] != 1 {
        return Err(LinkError::new(
            51,
            "input must be 32-bit little-endian ELF32",
        ));
    }
    let e_type = r_u16(bytes, 16)?;
    if e_type != ET_EXEC && e_type != ET_REL {
        return Err(LinkError::new(
            51,
            format!("unsupported ELF32 e_type {e_type} (expected ET_EXEC or ET_REL)"),
        ));
    }
    let e_machine = r_u16(bytes, 18)?;
    if e_machine != EM_386 {
        return Err(LinkError::new(
            51,
            format!("unsupported ELF32 e_machine {e_machine} (expected EM_386=3)"),
        ));
    }
    let e_shoff = r_u32(bytes, 32)? as usize;
    let e_shentsize = r_u16(bytes, 46)? as usize;
    let e_shnum = r_u16(bytes, 48)? as usize;
    let e_shstrndx = r_u16(bytes, 50)? as usize;
    if e_shoff == 0 || e_shentsize < 40 || e_shnum == 0 {
        return Err(LinkError::new(51, "ELF32 missing section headers"));
    }
    if e_shoff + e_shnum * e_shentsize > bytes.len() {
        return Err(LinkError::new(51, "truncated ELF32 section header table"));
    }

    // Read raw section header fields first to locate `.shstrtab`.
    let mut raw_secs = Vec::with_capacity(e_shnum);
    for i in 0..e_shnum {
        let p = e_shoff + i * e_shentsize;
        raw_secs.push((
            r_u32(bytes, p)? as usize,      // sh_name
            r_u32(bytes, p + 4)?,           // sh_type
            r_u32(bytes, p + 8)?,           // sh_flags
            r_u32(bytes, p + 12)?,          // sh_addr
            r_u32(bytes, p + 16)? as usize, // sh_offset
            r_u32(bytes, p + 20)? as usize, // sh_size
            r_u32(bytes, p + 24)?,          // sh_link
            r_u32(bytes, p + 28)?,          // sh_info
            r_u32(bytes, p + 32)? as usize, // sh_addralign
        ));
    }
    let shstrtab: &[u8] = if e_shstrndx < raw_secs.len() {
        let (_, _, _, _, off, sz, _, _, _) = raw_secs[e_shstrndx];
        if off + sz <= bytes.len() {
            &bytes[off..off + sz]
        } else {
            &[]
        }
    } else {
        &[]
    };

    let mut sections = Vec::with_capacity(e_shnum);
    for (sh_name, sh_type, sh_flags, sh_addr, sh_offset, sh_size, sh_link, sh_info, sh_addralign) in
        raw_secs
    {
        if sh_type != SHT_NOBITS && sh_size > 0 && sh_offset + sh_size > bytes.len() {
            return Err(LinkError::new(51, "ELF32 section data out of bounds"));
        }
        sections.push(ElfSection {
            name: read_cstr(shstrtab, sh_name),
            sh_type,
            sh_flags,
            sh_addr,
            sh_offset,
            sh_size,
            sh_link,
            sh_info,
            sh_addralign: sh_addralign.max(1),
        });
    }

    // Parse `.symtab` (SHT_SYMTAB).
    let mut symbols = Vec::new();
    let mut symtab_sec_idx = None;
    for (idx, sec) in sections.iter().enumerate() {
        if sec.sh_type == SHT_SYMTAB {
            symtab_sec_idx = Some(idx);
            let strtab_idx = sec.sh_link as usize;
            let strtab = sections
                .get(strtab_idx)
                .map(|s| &bytes[s.sh_offset..s.sh_offset + s.sh_size])
                .unwrap_or(&[]);
            let count = sec.sh_size / 16;
            for s in 0..count {
                let p = sec.sh_offset + s * 16;
                let st_name = r_u32(bytes, p)? as usize;
                let st_value = r_u32(bytes, p + 4)?;
                let st_shndx = r_u16(bytes, p + 14)?;
                symbols.push(ElfSymbol {
                    name: read_cstr(strtab, st_name),
                    st_value,
                    st_shndx,
                });
            }
            break;
        }
    }
    if symtab_sec_idx.is_none() {
        return Err(LinkError::new(
            51,
            "ELF32 missing SHT_SYMTAB (do not strip symbols; link with --emit-relocs)",
        ));
    }

    // Parse all SHT_REL and SHT_RELA sections referencing our symtab.
    let mut relocs = Vec::new();
    for sec in &sections {
        if sec.sh_type != SHT_REL && sec.sh_type != SHT_RELA {
            continue;
        }
        let target_sec_idx = sec.sh_info as usize;
        if target_sec_idx >= sections.len() {
            continue;
        }
        let ent_sz = if sec.sh_type == SHT_RELA { 12 } else { 8 };
        let count = sec.sh_size / ent_sz;
        for r in 0..count {
            let p = sec.sh_offset + r * ent_sz;
            let r_offset = r_u32(bytes, p)?;
            let r_info = r_u32(bytes, p + 4)?;
            let r_sym = (r_info >> 8) as usize;
            let r_type = r_info & 0xFF;
            let r_addend = if sec.sh_type == SHT_RELA {
                Some(r_u32(bytes, p + 8)? as i32)
            } else {
                None
            };
            relocs.push(ElfReloc {
                target_sec_idx,
                r_offset,
                r_sym,
                r_type,
                r_addend,
            });
        }
    }

    Ok(ParsedElf32 {
        bytes,
        e_type,
        sections,
        symbols,
        relocs,
    })
}

// ============================================================================
// 2. Win386 `LE` VxD Builder
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum VxdSlot {
    LText = 0, // Resident locked 32-bit code
    LData = 1, // Resident locked 32-bit data + DDB + BSS
    IText = 2, // Discardable init 32-bit code
    IData = 3, // Discardable init 32-bit data
    PText = 4, // Pageable 32-bit code
    PData = 5, // Pageable 32-bit data
}

impl VxdSlot {
    fn flags(self) -> u32 {
        match self {
            Self::LText => LE_OBJ_READ | LE_OBJ_EXEC | LE_OBJ_PRELOAD | LE_OBJ_BIGDEF,
            Self::LData => LE_OBJ_READ | LE_OBJ_WRITE | LE_OBJ_PRELOAD | LE_OBJ_BIGDEF,
            Self::IText => LE_OBJ_READ | LE_OBJ_EXEC | LE_OBJ_DISCARD | LE_OBJ_BIGDEF,
            Self::IData => LE_OBJ_READ | LE_OBJ_WRITE | LE_OBJ_DISCARD | LE_OBJ_BIGDEF,
            Self::PText => LE_OBJ_READ | LE_OBJ_EXEC | LE_OBJ_BIGDEF,
            Self::PData => LE_OBJ_READ | LE_OBJ_WRITE | LE_OBJ_BIGDEF,
        }
    }

    fn is_preload(self) -> bool {
        matches!(self, Self::LText | Self::LData)
    }
}

fn classify_vxd_section(name: &str) -> VxdSlot {
    if name == ".ltext"
        || name.starts_with(".ltext.")
        || name == ".text"
        || name.starts_with(".text.")
    {
        VxdSlot::LText
    } else if name == ".itext" || name.starts_with(".itext.") {
        VxdSlot::IText
    } else if name == ".idata" || name.starts_with(".idata.") {
        VxdSlot::IData
    } else if name == ".ptext" || name.starts_with(".ptext.") {
        VxdSlot::PText
    } else if name == ".pdata" || name.starts_with(".pdata.") {
        VxdSlot::PData
    } else {
        // `.ldata`, `.rodata*`, `.data*`, `.bss*`, etc. -> resident locked `_LDATA`.
        VxdSlot::LData
    }
}

fn align_up(v: usize, align: usize) -> usize {
    let a = align.max(1);
    (v + a - 1) & !(a - 1)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeFixup {
    pub src_type: u8,
    pub flags: u8,
    pub src_off: i16,
    pub target_obj: u8,
    pub target_off: u32,
}

struct BuiltLeObject {
    slot: VxdSlot,
    flags: u32,
    base_va: u32,
    vsize: u32,
    data: Vec<u8>,
    page_start: usize, // 0-based page index in mpages
    page_count: usize,
}

/// Core in-memory Win386 `LE` VxD builder.
pub fn build_le_vxd(
    elf_bytes: &[u8],
    def: &DefFile,
    version: Option<&VersionSpec>,
    _opts: &LeLinkOptions,
) -> Result<(Vec<u8>, LeLinkStats), LinkError> {
    let elf = parse_elf32(elf_bytes)?;

    // 1. Group allocatable ELF sections into canonical VxD slots.
    let mut slot_init_secs: BTreeMap<VxdSlot, Vec<usize>> = BTreeMap::new();
    let mut slot_bss_secs: BTreeMap<VxdSlot, Vec<usize>> = BTreeMap::new();
    for (idx, sec) in elf.sections.iter().enumerate() {
        if (sec.sh_flags & SHF_ALLOC) == 0 || sec.sh_size == 0 {
            continue;
        }
        let slot = classify_vxd_section(&sec.name);
        if sec.sh_type == SHT_NOBITS {
            slot_bss_secs.entry(slot).or_default().push(idx);
        } else {
            slot_init_secs.entry(slot).or_default().push(idx);
        }
    }

    let mut present_slots: Vec<VxdSlot> = Vec::new();
    for slot in [
        VxdSlot::LText,
        VxdSlot::LData,
        VxdSlot::IText,
        VxdSlot::IData,
        VxdSlot::PText,
        VxdSlot::PData,
    ] {
        if slot_init_secs.contains_key(&slot) || slot_bss_secs.contains_key(&slot) {
            present_slots.push(slot);
        }
    }
    if present_slots.is_empty() {
        return Err(LinkError::new(
            51,
            "ELF32 contains no allocatable code/data sections for LE VxD",
        ));
    }

    // 2. Pack each present slot into an LE Object (recording ELF section -> (obj_num, offset)).
    let mut sec_placement: HashMap<usize, (u8, u32)> = HashMap::new();
    let mut objects: Vec<BuiltLeObject> = Vec::with_capacity(present_slots.len());
    let mut total_pages: usize = 0;

    for (i, &slot) in present_slots.iter().enumerate() {
        let obj_num = (i + 1) as u8;
        let mut data: Vec<u8> = Vec::new();
        let mut first_va: Option<u32> = None;

        if let Some(secs) = slot_init_secs.get(&slot) {
            for &sec_idx in secs {
                let sec = &elf.sections[sec_idx];
                if first_va.is_none() {
                    first_va = Some(sec.sh_addr);
                }
                let align = sec.sh_addralign.min(LE_PAGE_SIZE);
                let off = align_up(data.len(), align);
                data.resize(off, 0);
                data.extend_from_slice(&elf.bytes[sec.sh_offset..sec.sh_offset + sec.sh_size]);
                sec_placement.insert(sec_idx, (obj_num, off as u32));
            }
        }
        let mut vsize = data.len();
        if let Some(secs) = slot_bss_secs.get(&slot) {
            for &sec_idx in secs {
                let sec = &elf.sections[sec_idx];
                if first_va.is_none() {
                    first_va = Some(sec.sh_addr);
                }
                let align = sec.sh_addralign.min(LE_PAGE_SIZE);
                let off = align_up(vsize, align);
                sec_placement.insert(sec_idx, (obj_num, off as u32));
                vsize = off + sec.sh_size;
            }
        }

        let page_count = data.len().div_ceil(LE_PAGE_SIZE);
        let page_start = total_pages;
        total_pages += page_count;

        objects.push(BuiltLeObject {
            slot,
            flags: slot.flags(),
            base_va: first_va.unwrap_or((obj_num as u32) * 0x0001_0000),
            vsize: vsize as u32,
            data,
            page_start,
            page_count,
        });
    }

    // Helper: map an ELF symbol index -> (obj_num, offset_in_object).
    let resolve_sym = |sym_idx: usize| -> Result<(u8, u32), LinkError> {
        let sym = elf.symbols.get(sym_idx).ok_or_else(|| {
            LinkError::new(
                55,
                format!("ELF32 relocation references invalid symbol #{sym_idx}"),
            )
        })?;
        let sec_idx = sym.st_shndx as usize;
        let Some(&(obj_num, sec_off)) = sec_placement.get(&sec_idx) else {
            return Err(LinkError::new(
                55,
                format!(
                    "ELF32 symbol '{}' (section #{sec_idx}) is undefined or non-allocatable",
                    sym.name
                ),
            ));
        };
        let sec = &elf.sections[sec_idx];
        let in_sec_off = if elf.e_type == ET_EXEC {
            sym.st_value.wrapping_sub(sec.sh_addr)
        } else {
            sym.st_value
        };
        Ok((obj_num, sec_off.wrapping_add(in_sec_off)))
    };

    // 3. Process ALL ELF32 relocations -> per-page LE fixups (and intra-object PC32 patches!).
    let mut page_fixups: Vec<Vec<LeFixup>> = vec![Vec::new(); total_pages];
    let mut total_fixups = 0usize;

    for rel in &elf.relocs {
        if rel.r_type == R_386_NONE {
            continue;
        }
        let Some(&(site_obj_num, site_sec_off)) = sec_placement.get(&rel.target_sec_idx) else {
            continue; // Relocation in debug/non-alloc section (e.g. .eh_frame/.debug_*).
        };
        let site_sec = &elf.sections[rel.target_sec_idx];
        let site_in_sec = if elf.e_type == ET_EXEC {
            rel.r_offset.wrapping_sub(site_sec.sh_addr)
        } else {
            rel.r_offset
        };
        let site_off = site_sec_off.wrapping_add(site_in_sec) as usize;
        let site_obj = &mut objects[(site_obj_num - 1) as usize];
        if site_off + 4 > site_obj.data.len() {
            return Err(LinkError::new(
                53,
                format!("ELF32 relocation at 0x{site_off:x} exceeds object #{site_obj_num} data"),
            ));
        }
        let raw_word = u32::from_le_bytes([
            site_obj.data[site_off],
            site_obj.data[site_off + 1],
            site_obj.data[site_off + 2],
            site_obj.data[site_off + 3],
        ]);
        let sym = &elf.symbols[rel.r_sym];
        let (target_obj_num, sym_obj_off) = resolve_sym(rel.r_sym)?;

        match rel.r_type {
            R_386_32 => {
                let addend = match rel.r_addend {
                    Some(a) => a as u32,
                    None if elf.e_type == ET_EXEC => raw_word.wrapping_sub(sym.st_value),
                    None => raw_word,
                };
                let target_off = sym_obj_off.wrapping_add(addend);
                // Store target_off in bytes (LE loader overwrites with target_obj_linear + target_off).
                site_obj.data[site_off..site_off + 4].copy_from_slice(&target_off.to_le_bytes());
                let page_rel = site_off / LE_PAGE_SIZE;
                let in_page = site_off % LE_PAGE_SIZE;
                let flags = LE_FIXUP_FLAG_INTERNAL
                    | if target_off > 0xFFFF {
                        LE_FIXUP_FLAG_OFF32
                    } else {
                        0
                    };
                let gpage = site_obj.page_start + page_rel;
                page_fixups[gpage].push(LeFixup {
                    src_type: LE_FIXUP_SRC_OFF32,
                    flags,
                    src_off: in_page as i16,
                    target_obj: target_obj_num,
                    target_off,
                });
                total_fixups += 1;
                // Handle 4-byte fixups crossing a 4 KiB page boundary per IBM/MS LE spec.
                if in_page > LE_PAGE_SIZE - 4 && page_rel + 1 < site_obj.page_count {
                    page_fixups[gpage + 1].push(LeFixup {
                        src_type: LE_FIXUP_SRC_OFF32,
                        flags,
                        src_off: (in_page as i32 - LE_PAGE_SIZE as i32) as i16,
                        target_obj: target_obj_num,
                        target_off,
                    });
                    total_fixups += 1;
                }
            }
            R_386_PC32 | R_386_PLT32 => {
                let addend = match rel.r_addend {
                    Some(a) => a as u32,
                    None if elf.e_type == ET_EXEC => {
                        let site_va = rel.r_offset;
                        raw_word.wrapping_add(site_va).wrapping_sub(sym.st_value)
                    }
                    None => raw_word,
                };
                if target_obj_num == site_obj_num {
                    // Intra-object PC-relative jump/call: patch directly with zero LE fixup!
                    let rel_val = sym_obj_off
                        .wrapping_add(addend)
                        .wrapping_sub(site_off as u32);
                    site_obj.data[site_off..site_off + 4].copy_from_slice(&rel_val.to_le_bytes());
                } else {
                    // Cross-object PC-relative: emit LE 32-bit self-relative fixup (src_type=0x08).
                    // LE spec computes `target_linear - (site_linear + 4)`, so add +4 to undo ELF's -4 addend.
                    let target_off = sym_obj_off.wrapping_add(addend).wrapping_add(4);
                    site_obj.data[site_off..site_off + 4].copy_from_slice(&0u32.to_le_bytes());
                    let page_rel = site_off / LE_PAGE_SIZE;
                    let in_page = site_off % LE_PAGE_SIZE;
                    let flags = LE_FIXUP_FLAG_INTERNAL
                        | if target_off > 0xFFFF {
                            LE_FIXUP_FLAG_OFF32
                        } else {
                            0
                        };
                    let gpage = site_obj.page_start + page_rel;
                    page_fixups[gpage].push(LeFixup {
                        src_type: LE_FIXUP_SRC_REL32,
                        flags,
                        src_off: in_page as i16,
                        target_obj: target_obj_num,
                        target_off,
                    });
                    total_fixups += 1;
                    if in_page > LE_PAGE_SIZE - 4 && page_rel + 1 < site_obj.page_count {
                        page_fixups[gpage + 1].push(LeFixup {
                            src_type: LE_FIXUP_SRC_REL32,
                            flags,
                            src_off: (in_page as i32 - LE_PAGE_SIZE as i32) as i16,
                            target_obj: target_obj_num,
                            target_off,
                        });
                        total_fixups += 1;
                    }
                }
            }
            other => {
                return Err(LinkError::new(
                    55,
                    format!("unsupported ELF32 i386 relocation type {other}"),
                ));
            }
        }
    }

    // 4. Resolve `.DEF` EXPORTS (e.g., `VDD_DDB @1`) from ELF32 `.symtab`.
    let mut sym_by_name: HashMap<&str, usize> = HashMap::new();
    for (idx, sym) in elf.symbols.iter().enumerate() {
        if !sym.name.is_empty() && sym.st_shndx != 0 {
            sym_by_name.insert(sym.name.as_str(), idx);
        }
    }

    let mut resolved_exports: Vec<(u16, &str, u8, u32)> = Vec::new();
    for exp in &def.exports {
        let sym_idx = sym_by_name
            .get(exp.internal_name.as_str())
            .or_else(|| sym_by_name.get(format!("_{}", exp.internal_name).as_str()))
            .copied()
            .ok_or_else(|| {
                LinkError::new(
                    55,
                    format!("undefined LE VxD export symbol '{}'", exp.internal_name),
                )
            })?;
        let (obj_num, off) = resolve_sym(sym_idx)?;
        resolved_exports.push((exp.ordinal, exp.export_name.as_str(), obj_num, off));
    }

    // Extract `devid` from `VDD_DDB` (+6: DDB_Req_Device_Number) if exported.
    let mut devid: u16 = 0;
    if let Some(&(_, _, ddb_obj, ddb_off)) = resolved_exports
        .iter()
        .find(|(ord, name, _, _)| *ord == 1 || name.eq_ignore_ascii_case("VDD_DDB"))
    {
        let obj = &objects[(ddb_obj - 1) as usize];
        let o = ddb_off as usize;
        if o + 8 <= obj.data.len() {
            devid = u16::from_le_bytes([obj.data[o + 6], obj.data[o + 7]]);
        }
    }

    // 5. Serialize LE tables!
    // 5a. Object Table (objcnt * 24 bytes)
    let mut objtab = Vec::with_capacity(objects.len() * 24);
    let mut preload_pages: u32 = 0;
    for obj in &objects {
        if obj.slot.is_preload() {
            preload_pages += obj.page_count as u32;
        }
        objtab.extend_from_slice(&obj.vsize.to_le_bytes());
        objtab.extend_from_slice(&obj.base_va.to_le_bytes());
        objtab.extend_from_slice(&obj.flags.to_le_bytes());
        objtab.extend_from_slice(&((obj.page_start + 1) as u32).to_le_bytes()); // 1-based
        objtab.extend_from_slice(&(obj.page_count as u32).to_le_bytes());
        objtab.extend_from_slice(&0u32.to_le_bytes()); // reserved
    }

    // 5b. Object Page Map Table (mpages * 4 bytes — 24-bit big-endian 1-based page index + flags=0)
    let mut objmap = Vec::with_capacity(total_pages * 4);
    for p in 1..=total_pages {
        objmap.push(((p >> 16) & 0xFF) as u8);
        objmap.push(((p >> 8) & 0xFF) as u8);
        objmap.push((p & 0xFF) as u8);
        objmap.push(0x00); // legal physical page
    }

    // 5c. Resident Name Table & Non-Resident Name Table
    let mod_upper = def.module_name.to_ascii_uppercase();
    let mut restab = Vec::new();
    restab.push(mod_upper.len().min(255) as u8);
    restab.extend_from_slice(&mod_upper.as_bytes()[..mod_upper.len().min(255)]);
    restab.extend_from_slice(&0u16.to_le_bytes());
    for &(ord, name, _, _) in &resolved_exports {
        let up = name.to_ascii_uppercase();
        restab.push(up.len().min(255) as u8);
        restab.extend_from_slice(&up.as_bytes()[..up.len().min(255)]);
        restab.extend_from_slice(&ord.to_le_bytes());
    }
    restab.push(0);

    let mut nrestab = Vec::new();
    if !def.description.is_empty() {
        let desc = def.description.as_bytes();
        let len = desc.len().min(255);
        nrestab.push(len as u8);
        nrestab.extend_from_slice(&desc[..len]);
        nrestab.extend_from_slice(&0u16.to_le_bytes());
        nrestab.push(0);
    }

    // 5d. LE Entry Table (32-bit Entry Bundles: type 0x03)
    let enttab = build_le_entry_table(&resolved_exports);

    // 5e. Fixup Page Table ((mpages + 1) * 4 bytes) & Fixup Record Table
    let mut fpagetab = Vec::with_capacity((total_pages + 1) * 4);
    let mut frectab = Vec::new();
    for fixups in &page_fixups {
        fpagetab.extend_from_slice(&(frectab.len() as u32).to_le_bytes());
        for fx in fixups {
            frectab.push(fx.src_type);
            frectab.push(fx.flags);
            frectab.extend_from_slice(&fx.src_off.to_le_bytes());
            frectab.push(fx.target_obj);
            if (fx.flags & LE_FIXUP_FLAG_OFF32) != 0 {
                frectab.extend_from_slice(&fx.target_off.to_le_bytes());
            } else {
                frectab.extend_from_slice(&(fx.target_off as u16).to_le_bytes());
            }
        }
    }
    fpagetab.extend_from_slice(&(frectab.len() as u32).to_le_bytes());

    let impmod: Vec<u8> = Vec::new();
    let impproc: Vec<u8> = vec![0];

    // 5f. Flatten Data Pages (each object's non-final pages padded to 4096 B; final file page exact length `last_page_size`).
    let mut data_pages: Vec<u8> = Vec::with_capacity(total_pages * LE_PAGE_SIZE);
    let mut last_page_size: u32 = 0;
    let mut pages_written = 0usize;
    for obj in &objects {
        if obj.page_count == 0 {
            continue;
        }
        for p in 0..obj.page_count {
            pages_written += 1;
            let start = p * LE_PAGE_SIZE;
            let end = (start + LE_PAGE_SIZE).min(obj.data.len());
            let slice = &obj.data[start..end];
            data_pages.extend_from_slice(slice);
            if pages_written == total_pages {
                last_page_size = slice.len() as u32;
                if last_page_size == 0 {
                    last_page_size = LE_PAGE_SIZE as u32;
                }
            } else if slice.len() < LE_PAGE_SIZE {
                data_pages.resize(data_pages.len() + (LE_PAGE_SIZE - slice.len()), 0);
            }
        }
    }

    // 5g. Optional Win16 `.RES` VS_VERSION_INFO payload!
    let winres_bytes = version
        .map(build_win16_version_res_record)
        .unwrap_or_default();

    // 6. Compute exact LE header offsets & assemble the `.386` binary!
    let le_off = NE_STUB_SIZE;
    let objtab_rel = LE_HEADER_SIZE;
    let objmap_rel = objtab_rel + objtab.len();
    let rsrctab_rel = objmap_rel + objmap.len();
    let restab_rel = rsrctab_rel; // 0 LE resources
    let enttab_rel = restab_rel + restab.len();
    let fpagetab_rel = enttab_rel + enttab.len();
    let frectab_rel = fpagetab_rel + fpagetab.len();
    let impmod_rel = frectab_rel + frectab.len();
    let impproc_rel = impmod_rel + impmod.len();
    let fixup_end_rel = impproc_rel + impproc.len();

    let loader_section_size = (fixup_end_rel - objtab_rel) as u32;
    let fixup_section_size = (fixup_end_rel - fpagetab_rel) as u32;

    let mut out = build_dos_mz_stub(le_off as u32);
    out.resize(le_off + LE_HEADER_SIZE, 0);
    out.extend_from_slice(&objtab);
    out.extend_from_slice(&objmap);
    out.extend_from_slice(&restab);
    out.extend_from_slice(&enttab);
    out.extend_from_slice(&fpagetab);
    out.extend_from_slice(&frectab);
    out.extend_from_slice(&impmod);
    out.extend_from_slice(&impproc);

    let nrestab_abs = if nrestab.is_empty() {
        0u32
    } else {
        let pos = out.len() as u32;
        out.extend_from_slice(&nrestab);
        pos
    };

    // Align Data Pages to 4 KiB page boundary (canonical Windows 3.1 `LINK386` layout).
    let datapage_abs = align_up(out.len(), LE_PAGE_SIZE);
    out.resize(datapage_abs, 0);
    out.extend_from_slice(&data_pages);

    let (winres_abs, winres_len) = if winres_bytes.is_empty() {
        (0u32, 0u32)
    } else {
        let pos = out.len() as u32;
        out.extend_from_slice(&winres_bytes);
        (pos, winres_bytes.len() as u32)
    };

    // Fill 196-byte (`0xC4`) LE header!
    let mut hdr = [0u8; LE_HEADER_SIZE];
    hdr[0..2].copy_from_slice(LE_MAGIC);
    hdr[2] = 0; // byte order LE
    hdr[3] = 0; // word order LE
    hdr[4..8].copy_from_slice(&0u32.to_le_bytes()); // format_level
    hdr[8..10].copy_from_slice(&LE_CPU_386.to_le_bytes());
    hdr[10..12].copy_from_slice(&LE_OS_DEV386.to_le_bytes());
    hdr[12..16].copy_from_slice(&0u32.to_le_bytes()); // module_version
    hdr[16..20].copy_from_slice(&LE_MOD_FLAGS_VXD.to_le_bytes());
    hdr[20..24].copy_from_slice(&(total_pages as u32).to_le_bytes());
    // start_obj, eip, stack_obj, esp = 0 (offsets 24..40)
    hdr[40..44].copy_from_slice(&(LE_PAGE_SIZE as u32).to_le_bytes());
    hdr[44..48].copy_from_slice(&last_page_size.to_le_bytes());
    hdr[48..52].copy_from_slice(&fixup_section_size.to_le_bytes());
    hdr[56..60].copy_from_slice(&loader_section_size.to_le_bytes());
    hdr[64..68].copy_from_slice(&(objtab_rel as u32).to_le_bytes());
    hdr[68..72].copy_from_slice(&(objects.len() as u32).to_le_bytes());
    hdr[72..76].copy_from_slice(&(objmap_rel as u32).to_le_bytes());
    hdr[80..84].copy_from_slice(&(rsrctab_rel as u32).to_le_bytes());
    hdr[88..92].copy_from_slice(&(restab_rel as u32).to_le_bytes());
    hdr[92..96].copy_from_slice(&(enttab_rel as u32).to_le_bytes());
    hdr[104..108].copy_from_slice(&(fpagetab_rel as u32).to_le_bytes());
    hdr[108..112].copy_from_slice(&(frectab_rel as u32).to_le_bytes());
    hdr[112..116].copy_from_slice(&(impmod_rel as u32).to_le_bytes());
    hdr[120..124].copy_from_slice(&(impproc_rel as u32).to_le_bytes());
    hdr[128..132].copy_from_slice(&(datapage_abs as u32).to_le_bytes());
    hdr[132..136].copy_from_slice(&preload_pages.to_le_bytes());
    hdr[136..140].copy_from_slice(&nrestab_abs.to_le_bytes());
    hdr[140..144].copy_from_slice(&(nrestab.len() as u32).to_le_bytes());
    hdr[184..188].copy_from_slice(&winres_abs.to_le_bytes());
    hdr[188..192].copy_from_slice(&winres_len.to_le_bytes());
    hdr[192..194].copy_from_slice(&devid.to_le_bytes());
    hdr[194..196].copy_from_slice(&LE_DDK_VER_WIN31.to_le_bytes());

    out[le_off..le_off + LE_HEADER_SIZE].copy_from_slice(&hdr);

    let stats = LeLinkStats {
        module_name: mod_upper,
        object_count: objects.len(),
        page_count: total_pages,
        export_count: resolved_exports.len(),
        fixup_count: total_fixups,
        devid,
        winres_bytes: winres_bytes.len(),
        output_bytes: out.len(),
    };
    Ok((out, stats))
}

fn build_le_entry_table(exports: &[(u16, &str, u8, u32)]) -> Vec<u8> {
    if exports.is_empty() {
        return vec![0];
    }
    let mut by_ord: BTreeMap<u16, (u8, u32)> = BTreeMap::new();
    for &(ord, _, obj_num, off) in exports {
        by_ord.insert(ord, (obj_num, off));
    }
    let max_ord = *by_ord.keys().next_back().unwrap();
    let mut ent = Vec::new();
    let mut cur: u16 = 1;
    while cur <= max_ord {
        if !by_ord.contains_key(&cur) {
            let mut gap = 0usize;
            while cur <= max_ord && !by_ord.contains_key(&cur) && gap < 255 {
                gap += 1;
                cur += 1;
            }
            ent.push(gap as u8);
            ent.push(0x00); // unused bundle
            continue;
        }
        let (first_obj, _) = by_ord[&cur];
        let mut group = Vec::new();
        while cur <= max_ord && group.len() < 255 {
            let Some(&(obj_num, off)) = by_ord.get(&cur) else {
                break;
            };
            if obj_num != first_obj {
                break;
            }
            group.push(off);
            cur += 1;
        }
        // LE 32-bit Entry Bundle: [count: u8, type=0x03, obj: u16, count * (flags: u8, off: u32)]
        ent.push(group.len() as u8);
        ent.push(0x03);
        ent.extend_from_slice(&u16::from(first_obj).to_le_bytes());
        for off in group {
            ent.push(0x01); // EXPORTED
            ent.extend_from_slice(&off.to_le_bytes());
        }
    }
    ent.push(0); // End of Entry Table
    ent
}

// ============================================================================
// 3. Win386 `LE` Parser & Structural Validator (`LeFile::parse`)
// ============================================================================

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedLeObject {
    pub obj_num: u8,
    pub vsize: u32,
    pub base: u32,
    pub flags: u32,
    pub pagemap: u32,
    pub mapsize: u32,
    pub data: Vec<u8>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParsedLeEntry {
    pub ordinal: u16,
    pub obj_num: u8,
    pub flags: u8,
    pub offset: u32,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeFile {
    pub lfanew: usize,
    pub cpu_type: u16,
    pub os_type: u16,
    pub module_flags: u32,
    pub mpages: u32,
    pub pagesize: u32,
    pub last_page_size: u32,
    pub datapage: usize,
    pub devid: u16,
    pub ddkver: u16,
    pub module_name: String,
    pub description: String,
    pub objects: Vec<ParsedLeObject>,
    pub page_map: Vec<(u32, u8)>,
    pub resident_names: Vec<(String, u16)>,
    pub nonresident_names: Vec<(String, u16)>,
    pub entries: Vec<ParsedLeEntry>,
    pub page_fixups: Vec<Vec<LeFixup>>,
    pub winres: Vec<u8>,
}

impl LeFile {
    /// Parses and validates a Windows 3.1 `LE` (`DEV386` VxD) image.
    pub fn parse(bytes: &[u8]) -> Result<Self, LinkError> {
        if bytes.len() < 64 || &bytes[0..2] != b"MZ" {
            return Err(LinkError::new(51, "not an MZ/LE binary"));
        }
        let lfarlc = u16::from_le_bytes([bytes[24], bytes[25]]);
        if lfarlc < 0x40 {
            return Err(LinkError::new(51, "MZ stub e_lfarlc < 0x40 (no LE header)"));
        }
        let lfanew = r_u32(bytes, 60)? as usize;
        if lfanew + LE_HEADER_SIZE > bytes.len() || &bytes[lfanew..lfanew + 2] != LE_MAGIC {
            return Err(LinkError::new(51, "missing or truncated LE header"));
        }
        let h = &bytes[lfanew..lfanew + LE_HEADER_SIZE];
        let u16_at = |o: usize| u16::from_le_bytes([h[o], h[o + 1]]);
        let u32_at = |o: usize| u32::from_le_bytes([h[o], h[o + 1], h[o + 2], h[o + 3]]);

        let cpu_type = u16_at(8);
        let os_type = u16_at(10);
        let module_flags = u32_at(16);
        let mpages = u32_at(20);
        let pagesize = u32_at(40);
        let last_page_size = u32_at(44);
        let objtab_rel = u32_at(64) as usize;
        let objcnt = u32_at(68) as usize;
        let objmap_rel = u32_at(72) as usize;
        let restab_rel = u32_at(88) as usize;
        let enttab_rel = u32_at(92) as usize;
        let fpagetab_rel = u32_at(104) as usize;
        let frectab_rel = u32_at(108) as usize;
        let datapage = u32_at(128) as usize;
        let nrestab_abs = u32_at(136) as usize;
        let cbnrestab = u32_at(140) as usize;
        let winresoff = u32_at(184) as usize;
        let winreslen = u32_at(188) as usize;
        let devid = u16_at(192);
        let ddkver = u16_at(194);

        if pagesize != LE_PAGE_SIZE as u32 {
            return Err(LinkError::new(
                51,
                format!("unexpected LE pagesize {pagesize} (expected 4096)"),
            ));
        }

        // Parse Page Map Table (mpages * 4 bytes).
        let map_start = lfanew + objmap_rel;
        if map_start + (mpages as usize) * 4 > bytes.len() {
            return Err(LinkError::new(51, "truncated LE Object Page Map Table"));
        }
        let mut page_map = Vec::with_capacity(mpages as usize);
        for i in 0..mpages as usize {
            let p = map_start + i * 4;
            let page_num =
                ((bytes[p] as u32) << 16) | ((bytes[p + 1] as u32) << 8) | (bytes[p + 2] as u32);
            let flags = bytes[p + 3];
            page_map.push((page_num, flags));
        }

        // Parse Object Table & reconstruct each object's initialized data pages.
        let obj_start = lfanew + objtab_rel;
        if obj_start + objcnt * 24 > bytes.len() {
            return Err(LinkError::new(51, "truncated LE Object Table"));
        }
        let mut objects = Vec::with_capacity(objcnt);
        for i in 0..objcnt {
            let p = obj_start + i * 24;
            let vsize = r_u32(bytes, p)?;
            let base = r_u32(bytes, p + 4)?;
            let flags = r_u32(bytes, p + 8)?;
            let pagemap = r_u32(bytes, p + 12)?;
            let mapsize = r_u32(bytes, p + 16)?;
            let mut data = Vec::new();
            for j in 0..mapsize {
                let idx = (pagemap.saturating_sub(1) + j) as usize;
                let &(phys_page, _) = page_map.get(idx).ok_or_else(|| {
                    LinkError::new(
                        51,
                        format!("LE object #{} pagemap index {idx} out of range", i + 1),
                    )
                })?;
                if phys_page == 0 || phys_page > mpages {
                    return Err(LinkError::new(
                        51,
                        format!("invalid LE physical page {phys_page}"),
                    ));
                }
                let file_off = datapage + ((phys_page - 1) as usize) * LE_PAGE_SIZE;
                let plen = if phys_page == mpages {
                    last_page_size as usize
                } else {
                    LE_PAGE_SIZE
                };
                if file_off + plen > bytes.len() {
                    return Err(LinkError::new(51, "LE data page out of bounds"));
                }
                data.extend_from_slice(&bytes[file_off..file_off + plen]);
            }
            if data.len() > vsize as usize {
                data.truncate(vsize as usize);
            }
            objects.push(ParsedLeObject {
                obj_num: (i + 1) as u8,
                vsize,
                base,
                flags,
                pagemap,
                mapsize,
                data,
            });
        }

        // Parse Resident & Non-Resident Name Tables.
        let resident_names = parse_le_name_table(bytes, lfanew + restab_rel, None)?;
        let module_name = resident_names
            .iter()
            .find(|(_, ord)| *ord == 0)
            .map(|(n, _)| n.clone())
            .unwrap_or_default();
        let nonresident_names = if nrestab_abs != 0 && cbnrestab > 0 {
            parse_le_name_table(bytes, nrestab_abs, Some(cbnrestab))?
        } else {
            Vec::new()
        };
        let description = nonresident_names
            .iter()
            .find(|(_, ord)| *ord == 0)
            .map(|(n, _)| n.clone())
            .unwrap_or_default();

        // Parse Entry Table.
        let entries = parse_le_entry_table(bytes, lfanew + enttab_rel, lfanew + fpagetab_rel)?;

        // Parse Fixup Page Table & Fixup Record Table.
        let fp_start = lfanew + fpagetab_rel;
        let fr_start = lfanew + frectab_rel;
        if fp_start + (mpages as usize + 1) * 4 > bytes.len() {
            return Err(LinkError::new(51, "truncated LE Fixup Page Table"));
        }
        let mut page_offsets = Vec::with_capacity(mpages as usize + 1);
        for i in 0..=mpages as usize {
            page_offsets.push(r_u32(bytes, fp_start + i * 4)? as usize);
        }
        let mut page_fixups = Vec::with_capacity(mpages as usize);
        for p in 0..mpages as usize {
            let start = fr_start + page_offsets[p];
            let end = fr_start + page_offsets[p + 1];
            if start > end || end > bytes.len() {
                return Err(LinkError::new(51, "LE fixup record range out of bounds"));
            }
            let mut cur = start;
            let mut fx_list = Vec::new();
            while cur < end {
                if cur + 5 > end {
                    return Err(LinkError::new(51, "truncated LE fixup record"));
                }
                let src_type = bytes[cur];
                let flags = bytes[cur + 1];
                let src_off = i16::from_le_bytes([bytes[cur + 2], bytes[cur + 3]]);
                let target_obj = bytes[cur + 4];
                cur += 5;
                let target_off = if (flags & LE_FIXUP_FLAG_OFF32) != 0 {
                    if cur + 4 > end {
                        return Err(LinkError::new(51, "truncated LE 32-bit fixup offset"));
                    }
                    let v = r_u32(bytes, cur)?;
                    cur += 4;
                    v
                } else {
                    if cur + 2 > end {
                        return Err(LinkError::new(51, "truncated LE 16-bit fixup offset"));
                    }
                    let v = u32::from(r_u16(bytes, cur)?);
                    cur += 2;
                    v
                };
                fx_list.push(LeFixup {
                    src_type,
                    flags,
                    src_off,
                    target_obj,
                    target_off,
                });
            }
            page_fixups.push(fx_list);
        }

        let winres = if winresoff != 0 && winreslen > 0 {
            if winresoff + winreslen > bytes.len() {
                return Err(LinkError::new(51, "LE winres section out of bounds"));
            }
            bytes[winresoff..winresoff + winreslen].to_vec()
        } else {
            Vec::new()
        };

        Ok(Self {
            lfanew,
            cpu_type,
            os_type,
            module_flags,
            mpages,
            pagesize,
            last_page_size,
            datapage,
            devid,
            ddkver,
            module_name,
            description,
            objects,
            page_map,
            resident_names,
            nonresident_names,
            entries,
            page_fixups,
            winres,
        })
    }

    /// Looks up an exported ordinal (e.g. `@1` for `VDD_DDB`) in the LE Entry Table.
    pub fn find_export_ordinal(&self, ordinal: u16) -> Option<&ParsedLeEntry> {
        self.entries.iter().find(|e| e.ordinal == ordinal)
    }

    /// Simulates Win386 VMM Ring-0 relocation of all LE objects to caller-chosen linear bases
    /// (`object_bases.len() == self.objects.len()`), returning relocated flat memory per object.
    pub fn relocate_to_linear(&self, object_bases: &[u32]) -> Result<Vec<Vec<u8>>, LinkError> {
        if object_bases.len() != self.objects.len() {
            return Err(LinkError::new(
                43,
                "object_bases length must match LE object count",
            ));
        }
        let mut images: Vec<Vec<u8>> = self
            .objects
            .iter()
            .map(|o| {
                let mut buf = o.data.clone();
                buf.resize(o.vsize as usize, 0);
                buf
            })
            .collect();

        for (obj_idx, obj) in self.objects.iter().enumerate() {
            let site_base = object_bases[obj_idx];
            for p in 0..obj.mapsize as usize {
                let gpage = (obj.pagemap as usize - 1) + p;
                for fx in &self.page_fixups[gpage] {
                    let t_idx = fx
                        .target_obj
                        .checked_sub(1)
                        .ok_or_else(|| LinkError::new(51, "LE fixup target_obj == 0"))?
                        as usize;
                    let target_base = *object_bases
                        .get(t_idx)
                        .ok_or_else(|| LinkError::new(51, "LE fixup target_obj out of range"))?;
                    let target_linear = target_base.wrapping_add(fx.target_off);
                    let site_in_obj = (p * LE_PAGE_SIZE) as i32 + i32::from(fx.src_off);
                    if site_in_obj < 0 || (site_in_obj as usize) + 4 > images[obj_idx].len() {
                        continue; // Second half of a cross-page fixup already applied on first page.
                    }
                    let pos = site_in_obj as usize;
                    let patched = match fx.src_type {
                        LE_FIXUP_SRC_OFF32 => target_linear,
                        LE_FIXUP_SRC_REL32 => {
                            let next_ip = site_base.wrapping_add(pos as u32).wrapping_add(4);
                            target_linear.wrapping_sub(next_ip)
                        }
                        other => {
                            return Err(LinkError::new(
                                51,
                                format!("unsupported LE fixup src_type 0x{other:02x}"),
                            ));
                        }
                    };
                    images[obj_idx][pos..pos + 4].copy_from_slice(&patched.to_le_bytes());
                }
            }
        }
        Ok(images)
    }
}

fn parse_le_name_table(
    bytes: &[u8],
    start: usize,
    max_len: Option<usize>,
) -> Result<Vec<(String, u16)>, LinkError> {
    let limit = max_len.map_or(bytes.len(), |n| (start + n).min(bytes.len()));
    let mut pos = start;
    let mut out = Vec::new();
    while pos < limit {
        let len = bytes[pos] as usize;
        pos += 1;
        if len == 0 {
            break;
        }
        if pos + len + 2 > limit {
            return Err(LinkError::new(51, "truncated LE name table entry"));
        }
        let name = String::from_utf8_lossy(&bytes[pos..pos + len]).into_owned();
        pos += len;
        let ord = u16::from_le_bytes([bytes[pos], bytes[pos + 1]]);
        pos += 2;
        out.push((name, ord));
    }
    Ok(out)
}

fn parse_le_entry_table(
    bytes: &[u8],
    start: usize,
    end: usize,
) -> Result<Vec<ParsedLeEntry>, LinkError> {
    if start > end || end > bytes.len() {
        return Err(LinkError::new(51, "truncated LE Entry Table"));
    }
    let mut pos = start;
    let mut ordinal: u16 = 1;
    let mut out = Vec::new();
    while pos < end {
        let count = bytes[pos] as usize;
        pos += 1;
        if count == 0 {
            break;
        }
        if pos >= end {
            return Err(LinkError::new(51, "truncated LE entry bundle type"));
        }
        let btype = bytes[pos];
        pos += 1;
        match btype {
            0x00 => {
                ordinal = ordinal.saturating_add(count as u16);
            }
            0x03 => {
                if pos + 2 > end {
                    return Err(LinkError::new(51, "truncated LE 32-bit entry bundle obj"));
                }
                let obj_num = u16::from_le_bytes([bytes[pos], bytes[pos + 1]]) as u8;
                pos += 2;
                for _ in 0..count {
                    if pos + 5 > end {
                        return Err(LinkError::new(51, "truncated LE 32-bit entry"));
                    }
                    let flags = bytes[pos];
                    let offset = r_u32(bytes, pos + 1)?;
                    out.push(ParsedLeEntry {
                        ordinal,
                        obj_num,
                        flags,
                        offset,
                    });
                    ordinal = ordinal.saturating_add(1);
                    pos += 5;
                }
            }
            other => {
                return Err(LinkError::new(
                    51,
                    format!("unsupported LE entry bundle type 0x{other:02x}"),
                ));
            }
        }
    }
    Ok(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Synthesizes a valid linked ELF32 (`ET_EXEC` with `--emit-relocs`) containing:
    /// - `.ltext` (`VDD_Control`, `VDD_PM_API`, intra-object `call`, cross-object `call` into `.itext`)
    /// - `.ldata` (80-byte `VDD_DDB` with `devid=0x000A` and `R_386_32` relocs to `VDD_Control` & `VDD_PM_API`)
    /// - `.bss` (`SHT_NOBITS`, 256 bytes)
    /// - `.itext` (`VDD_Sys_Critical_Init`, discardable)
    fn build_synthetic_vxd_elf32() -> Vec<u8> {
        // Section indices:
        // 0: NULL
        // 1: .ltext  (VA 0x00001000)
        // 2: .ldata  (VA 0x00002000)
        // 3: .bss    (VA 0x00002100, NOBITS 256 B)
        // 4: .itext  (VA 0x00003000)
        // 5: .rel.ltext (info=1)
        // 6: .rel.ldata (info=2)
        // 7: .symtab (link=8)
        // 8: .strtab
        // 9: .shstrtab
        let ltext_va = 0x0000_1000u32;
        let ldata_va = 0x0000_2000u32;
        let bss_va = 0x0000_2100u32;
        let itext_va = 0x0000_3000u32;

        // .ltext:
        //   0x00: VDD_Control: call VDD_PM_API (intra-obj PC32 @ +1); call VDD_Init (cross-obj PC32 @ +6); ret
        //   0x10: VDD_PM_API: clc; ret
        let mut ltext = vec![0x90u8; 0x14];
        ltext[0] = 0xE8; // call rel32 to 0x1010 (next ip 0x1005 -> disp = +0x0B)
        ltext[1..5].copy_from_slice(&0x0000_000Bu32.to_le_bytes());
        ltext[5] = 0xE8; // call rel32 to 0x3000 (next ip 0x100A -> disp = 0x3000 - 0x100A = 0x1FF6)
        ltext[6..10].copy_from_slice(&(itext_va - (ltext_va + 10)).to_le_bytes());
        ltext[10] = 0xC3;
        ltext[0x10] = 0xF8; // clc
        ltext[0x11] = 0xC3; // ret

        // .ldata: 80-byte VxD_Desc_Block (`VDD_DDB`) at offset 0:
        //   +4: DDB_SDK_Version = 0x030A
        //   +6: DDB_Req_Device_Number = 0x000A (VDD_Device_ID)
        //   +12..20: "VDD     "
        //   +24: DDB_Control_Proc -> R_386_32 VDD_Control (0x1000)
        //   +32: DDB_PM_API_Proc  -> R_386_32 VDD_PM_API (0x1010)
        let mut ldata = vec![0u8; 80];
        ldata[4..6].copy_from_slice(&0x030Au16.to_le_bytes());
        ldata[6..8].copy_from_slice(&0x000Au16.to_le_bytes());
        ldata[12..20].copy_from_slice(b"VDD     ");
        ldata[24..28].copy_from_slice(&ltext_va.to_le_bytes());
        ldata[32..36].copy_from_slice(&(ltext_va + 0x10).to_le_bytes());

        // .itext: `VDD_Init` at offset 0: xor eax, eax; ret
        let itext = vec![0x31, 0xC0, 0xC3, 0x90];

        // Strings
        let mut strtab = vec![0u8];
        let add_str = |tbl: &mut Vec<u8>, s: &str| -> u32 {
            let off = tbl.len() as u32;
            tbl.extend_from_slice(s.as_bytes());
            tbl.push(0);
            off
        };
        let n_ctl = add_str(&mut strtab, "VDD_Control");
        let n_pm = add_str(&mut strtab, "VDD_PM_API");
        let n_ddb = add_str(&mut strtab, "VDD_DDB");
        let n_init = add_str(&mut strtab, "VDD_Init");

        let mut shstrtab = vec![0u8];
        let sn_ltext = add_str(&mut shstrtab, ".ltext");
        let sn_ldata = add_str(&mut shstrtab, ".ldata");
        let sn_bss = add_str(&mut shstrtab, ".bss");
        let sn_itext = add_str(&mut shstrtab, ".itext");
        let sn_rel_ltext = add_str(&mut shstrtab, ".rel.ltext");
        let sn_rel_ldata = add_str(&mut shstrtab, ".rel.ldata");
        let sn_symtab = add_str(&mut shstrtab, ".symtab");
        let sn_strtab = add_str(&mut shstrtab, ".strtab");
        let sn_shstrtab = add_str(&mut shstrtab, ".shstrtab");

        // .symtab: 0=NULL, 1=VDD_Control, 2=VDD_PM_API, 3=VDD_DDB, 4=VDD_Init
        let mut symtab = vec![0u8; 16];
        let push_sym = |tbl: &mut Vec<u8>, name: u32, val: u32, shndx: u16| {
            tbl.extend_from_slice(&name.to_le_bytes());
            tbl.extend_from_slice(&val.to_le_bytes());
            tbl.extend_from_slice(&0u32.to_le_bytes()); // size
            tbl.push(0x10); // STB_GLOBAL
            tbl.push(0);
            tbl.extend_from_slice(&shndx.to_le_bytes());
        };
        push_sym(&mut symtab, n_ctl, ltext_va, 1);
        push_sym(&mut symtab, n_pm, ltext_va + 0x10, 1);
        push_sym(&mut symtab, n_ddb, ldata_va, 2);
        push_sym(&mut symtab, n_init, itext_va, 4);

        // .rel.ltext: PC32 @ 0x1001 -> sym 2 (VDD_PM_API), PLT32 @ 0x1006 -> sym 4 (VDD_Init)
        let mut rel_ltext = Vec::new();
        rel_ltext.extend_from_slice(&(ltext_va + 1).to_le_bytes());
        rel_ltext.extend_from_slice(&((2u32 << 8) | R_386_PC32).to_le_bytes());
        rel_ltext.extend_from_slice(&(ltext_va + 6).to_le_bytes());
        rel_ltext.extend_from_slice(&((4u32 << 8) | R_386_PLT32).to_le_bytes());

        // .rel.ldata: R_386_32 @ 0x2000+24 -> sym 1, R_386_32 @ 0x2000+32 -> sym 2
        let mut rel_ldata = Vec::new();
        rel_ldata.extend_from_slice(&(ldata_va + 24).to_le_bytes());
        rel_ldata.extend_from_slice(&((1u32 << 8) | R_386_32).to_le_bytes());
        rel_ldata.extend_from_slice(&(ldata_va + 32).to_le_bytes());
        rel_ldata.extend_from_slice(&((2u32 << 8) | R_386_32).to_le_bytes());

        let mut elf = vec![0u8; 52];
        let mut append_sec = |data: &[u8]| -> usize {
            let off = align_up(elf.len(), 4);
            elf.resize(off, 0);
            elf.extend_from_slice(data);
            off
        };
        let off_ltext = append_sec(&ltext);
        let off_ldata = append_sec(&ldata);
        let off_itext = append_sec(&itext);
        let off_rel_ltext = append_sec(&rel_ltext);
        let off_rel_ldata = append_sec(&rel_ldata);
        let off_symtab = append_sec(&symtab);
        let off_strtab = append_sec(&strtab);
        let off_shstrtab = append_sec(&shstrtab);

        let shoff = align_up(elf.len(), 4);
        elf.resize(shoff, 0);
        let mut push_shdr = |name: u32,
                             stype: u32,
                             flags: u32,
                             addr: u32,
                             off: usize,
                             sz: usize,
                             link: u32,
                             info: u32,
                             align: u32| {
            elf.extend_from_slice(&name.to_le_bytes());
            elf.extend_from_slice(&stype.to_le_bytes());
            elf.extend_from_slice(&flags.to_le_bytes());
            elf.extend_from_slice(&addr.to_le_bytes());
            elf.extend_from_slice(&(off as u32).to_le_bytes());
            elf.extend_from_slice(&(sz as u32).to_le_bytes());
            elf.extend_from_slice(&link.to_le_bytes());
            elf.extend_from_slice(&info.to_le_bytes());
            elf.extend_from_slice(&align.to_le_bytes());
            elf.extend_from_slice(&0u32.to_le_bytes());
        };
        push_shdr(0, 0, 0, 0, 0, 0, 0, 0, 0);
        push_shdr(
            sn_ltext,
            1,
            SHF_ALLOC | 4,
            ltext_va,
            off_ltext,
            ltext.len(),
            0,
            0,
            16,
        );
        push_shdr(
            sn_ldata,
            1,
            SHF_ALLOC | 1,
            ldata_va,
            off_ldata,
            ldata.len(),
            0,
            0,
            16,
        );
        push_shdr(sn_bss, SHT_NOBITS, SHF_ALLOC | 1, bss_va, 0, 256, 0, 0, 16);
        push_shdr(
            sn_itext,
            1,
            SHF_ALLOC | 4,
            itext_va,
            off_itext,
            itext.len(),
            0,
            0,
            16,
        );
        push_shdr(
            sn_rel_ltext,
            SHT_REL,
            0,
            0,
            off_rel_ltext,
            rel_ltext.len(),
            7,
            1,
            4,
        );
        push_shdr(
            sn_rel_ldata,
            SHT_REL,
            0,
            0,
            off_rel_ldata,
            rel_ldata.len(),
            7,
            2,
            4,
        );
        push_shdr(
            sn_symtab,
            SHT_SYMTAB,
            0,
            0,
            off_symtab,
            symtab.len(),
            8,
            1,
            4,
        );
        push_shdr(sn_strtab, 3, 0, 0, off_strtab, strtab.len(), 0, 0, 1);
        push_shdr(sn_shstrtab, 3, 0, 0, off_shstrtab, shstrtab.len(), 0, 0, 1);

        // ELF32 header
        elf[0..4].copy_from_slice(b"\x7fELF");
        elf[4] = 1; // 32-bit
        elf[5] = 1; // LE
        elf[6] = 1; // EV_CURRENT
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        elf[18..20].copy_from_slice(&EM_386.to_le_bytes());
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[32..36].copy_from_slice(&(shoff as u32).to_le_bytes());
        elf[40..42].copy_from_slice(&52u16.to_le_bytes());
        elf[46..48].copy_from_slice(&40u16.to_le_bytes());
        elf[48..50].copy_from_slice(&10u16.to_le_bytes());
        elf[50..52].copy_from_slice(&9u16.to_le_bytes());
        elf
    }

    #[test]
    fn build_le_vxd_roundtrips_and_relocates_ring0_ddb_and_cross_object_calls() {
        let elf = build_synthetic_vxd_elf32();
        let def = parse_def(
            "LIBRARY VDDVGA\nDESCRIPTION 'VBESVGA Virtual Device (Rust16)'\nEXETYPE DEV386\n\
             EXPORTS\n VDD_DDB @1\n",
        )
        .unwrap();
        let ver = VersionSpec {
            file_version: [0, 99, 0, 0],
            product_version: [0, 99, 0, 0],
            file_flags_mask: 0x3F,
            file_flags: 0,
            file_os: 0x0001_0001,
            file_type: 5, // VFT_VXD
            file_subtype: 0,
            lang: 0x0409,
            codepage: 1252,
            strings: vec![
                ("InternalName".into(), "VDDVGA".into()),
                ("FileDescription".into(), "Rust16 Ring-0 VxD".into()),
            ],
        };

        let (le_bytes, stats) =
            build_le_vxd(&elf, &def, Some(&ver), &LeLinkOptions::default()).expect("build LE VxD");
        assert_eq!(stats.module_name, "VDDVGA");
        assert_eq!(stats.object_count, 3); // _LTEXT, _LDATA (+BSS), _ITEXT
        assert_eq!(stats.page_count, 3);
        assert_eq!(stats.export_count, 1);
        assert_eq!(stats.fixup_count, 3); // 2 R_386_32 in _LDATA + 1 cross-obj R_386_PC32 in _LTEXT (intra-obj PC32 resolved directly!)
        assert_eq!(stats.devid, 0x000A);
        assert!(stats.winres_bytes > 52);

        let parsed = LeFile::parse(&le_bytes).expect("parse LE VxD");
        assert_eq!(parsed.cpu_type, LE_CPU_386);
        assert_eq!(parsed.os_type, LE_OS_DEV386);
        assert_eq!(parsed.module_flags, LE_MOD_FLAGS_VXD);
        assert_eq!(parsed.devid, 0x000A);
        assert_eq!(parsed.ddkver, LE_DDK_VER_WIN31);
        assert_eq!(parsed.module_name, "VDDVGA");
        assert_eq!(parsed.description, "VBESVGA Virtual Device (Rust16)");
        assert_eq!(parsed.objects.len(), 3);
        assert_eq!(parsed.objects[0].flags, VxdSlot::LText.flags());
        assert_eq!(parsed.objects[1].flags, VxdSlot::LData.flags());
        assert!(parsed.objects[1].vsize >= 80 + 256); // .ldata + .bss!
        assert_eq!(parsed.objects[2].flags, VxdSlot::IText.flags());

        // Verify `VDD_DDB @1` in Entry Table points to Object 2 (`_LDATA`) offset 0!
        let ddb_ent = parsed.find_export_ordinal(1).expect("VDD_DDB @1");
        assert_eq!(ddb_ent.obj_num, 2);
        assert_eq!(ddb_ent.offset, 0);

        // Verify Win16 `.RES` VS_VERSION_INFO record attached at `winresoff`!
        assert_eq!(parsed.winres[0], 0xFF);
        assert_eq!(u16::from_le_bytes([parsed.winres[1], parsed.winres[2]]), 16); // RT_VERSION

        // Simulate Win386 VMM Ring-0 relocation to arbitrary disjoint linear addresses!
        let bases = [0xC001_0000u32, 0xC005_0000u32, 0xC009_0000u32];
        let mem = parsed.relocate_to_linear(&bases).expect("relocate LE VxD");

        // Check `VDD_DDB.DDB_Control_Proc` (+24) == 0xC001_0000 and `DDB_PM_API_Proc` (+32) == 0xC001_0010!
        let ctl_ptr = u32::from_le_bytes(mem[1][24..28].try_into().unwrap());
        let pm_ptr = u32::from_le_bytes(mem[1][32..36].try_into().unwrap());
        assert_eq!(ctl_ptr, 0xC001_0000);
        assert_eq!(pm_ptr, 0xC001_0010);

        // Check intra-object `call VDD_PM_API` at `_LTEXT+1` still lands on `0xC001_0010`!
        let disp1 = i32::from_le_bytes(mem[0][1..5].try_into().unwrap());
        assert_eq!((0xC001_0005u32 as i64 + disp1 as i64) as u32, 0xC001_0010);

        // Check cross-object `call VDD_Init` at `_LTEXT+6` lands on `0xC009_0000` (`_ITEXT`)!
        let disp2 = i32::from_le_bytes(mem[0][6..10].try_into().unwrap());
        assert_eq!((0xC001_000Au32 as i64 + disp2 as i64) as u32, 0xC009_0000);
    }

    #[test]
    fn le_vxd_handles_multi_page_object_and_cross_page_boundary_fixup() {
        // Place a 4-byte R_386_32 fixup at offset 4094 inside a 4200-byte `.ltext` object (spans page 0 -> page 1!).
        let ltext_va = 0x0000_1000u32;
        let ldata_va = 0x0000_3000u32;
        let mut ltext = vec![0x90u8; 4200];
        ltext[4094..4098].copy_from_slice(&(ldata_va + 8).to_le_bytes());
        let mut ldata = vec![0u8; 80];
        ldata[6..8].copy_from_slice(&0x000Au16.to_le_bytes());

        let mut strtab = vec![0u8];
        let add_s = |t: &mut Vec<u8>, s: &str| -> u32 {
            let o = t.len() as u32;
            t.extend_from_slice(s.as_bytes());
            t.push(0);
            o
        };
        let n_ddb = add_s(&mut strtab, "VDD_DDB");
        let mut shstrtab = vec![0u8];
        let sn_ltext = add_s(&mut shstrtab, ".ltext");
        let sn_ldata = add_s(&mut shstrtab, ".ldata");
        let sn_rel = add_s(&mut shstrtab, ".rel.ltext");
        let sn_sym = add_s(&mut shstrtab, ".symtab");
        let sn_str = add_s(&mut shstrtab, ".strtab");
        let sn_shstr = add_s(&mut shstrtab, ".shstrtab");

        let mut symtab = vec![0u8; 16];
        symtab.extend_from_slice(&n_ddb.to_le_bytes());
        symtab.extend_from_slice(&ldata_va.to_le_bytes());
        symtab.extend_from_slice(&0u32.to_le_bytes());
        symtab.push(0x10);
        symtab.push(0);
        symtab.extend_from_slice(&2u16.to_le_bytes());

        let mut rel = Vec::new();
        rel.extend_from_slice(&(ltext_va + 4094).to_le_bytes());
        rel.extend_from_slice(&((1u32 << 8) | R_386_32).to_le_bytes());

        let mut elf = vec![0u8; 52];
        let mut app = |d: &[u8]| -> usize {
            let o = align_up(elf.len(), 4);
            elf.resize(o, 0);
            elf.extend_from_slice(d);
            o
        };
        let o_lt = app(&ltext);
        let o_ld = app(&ldata);
        let o_rl = app(&rel);
        let o_sy = app(&symtab);
        let o_st = app(&strtab);
        let o_sh = app(&shstrtab);
        let shoff = align_up(elf.len(), 4);
        elf.resize(shoff, 0);
        let mut psh = |n: u32, t: u32, f: u32, a: u32, o: usize, sz: usize, l: u32, info: u32| {
            for w in [n, t, f, a, o as u32, sz as u32, l, info, 4, 0] {
                elf.extend_from_slice(&w.to_le_bytes());
            }
        };
        psh(0, 0, 0, 0, 0, 0, 0, 0);
        psh(
            sn_ltext,
            1,
            SHF_ALLOC | 4,
            ltext_va,
            o_lt,
            ltext.len(),
            0,
            0,
        );
        psh(
            sn_ldata,
            1,
            SHF_ALLOC | 1,
            ldata_va,
            o_ld,
            ldata.len(),
            0,
            0,
        );
        psh(sn_rel, SHT_REL, 0, 0, o_rl, rel.len(), 4, 1);
        psh(sn_sym, SHT_SYMTAB, 0, 0, o_sy, symtab.len(), 5, 1);
        psh(sn_str, 3, 0, 0, o_st, strtab.len(), 0, 0);
        psh(sn_shstr, 3, 0, 0, o_sh, shstrtab.len(), 0, 0);

        elf[0..4].copy_from_slice(b"\x7fELF");
        elf[4] = 1;
        elf[5] = 1;
        elf[6] = 1;
        elf[16..18].copy_from_slice(&ET_EXEC.to_le_bytes());
        elf[18..20].copy_from_slice(&EM_386.to_le_bytes());
        elf[20..24].copy_from_slice(&1u32.to_le_bytes());
        elf[32..36].copy_from_slice(&(shoff as u32).to_le_bytes());
        elf[40..42].copy_from_slice(&52u16.to_le_bytes());
        elf[46..48].copy_from_slice(&40u16.to_le_bytes());
        elf[48..50].copy_from_slice(&7u16.to_le_bytes());
        elf[50..52].copy_from_slice(&6u16.to_le_bytes());

        let def = parse_def("LIBRARY BIGVXD\nEXETYPE DEV386\nEXPORTS\n VDD_DDB @1\n").unwrap();
        let (le_bytes, stats) =
            build_le_vxd(&elf, &def, None, &LeLinkOptions::default()).expect("build multipage LE");
        assert_eq!(stats.page_count, 3); // 2 pages for _LTEXT (4200 B) + 1 page for _LDATA
        let parsed = LeFile::parse(&le_bytes).expect("parse multipage LE");
        assert_eq!(parsed.page_fixups[0].len(), 1);
        assert_eq!(parsed.page_fixups[0][0].src_off, 4094);
        assert_eq!(parsed.page_fixups[1].len(), 1);
        assert_eq!(parsed.page_fixups[1][0].src_off, -2);

        let mem = parsed
            .relocate_to_linear(&[0xC100_0000, 0xC200_0000])
            .expect("relocate multipage LE");
        let patched = u32::from_le_bytes(mem[0][4094..4098].try_into().unwrap());
        assert_eq!(patched, 0xC200_0008);
    }
}
