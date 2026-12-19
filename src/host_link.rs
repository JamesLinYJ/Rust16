//! Host-native OMF-86 linker producing DOS MZ `.EXE` and flat `.COM` binaries.
//! Supports multi-segment CODE up to DOS conventional memory, merged 64 KiB DGROUP
//! (`RODATA` + `DATA` + `BSS` + stack, starting at `0x0500` when legacy `rust16_literal`
//! is unused for +2,816 B extra headroom), automatic `THUNK` trampolines for 16-bit
//! indirect function pointers/vtables, weak/COMDAT symbols, `--gc` reachable-object
//! pruning, cross-object reloc-free `RODATA` deduplication, `--stats` reporting, and
//! detailed symbol/file diagnostics.
//! Preserves exact legacy `dos/link.rs` limits and byte layout when linking legacy-only
//! objects so existing toolchain tests stay byte-compatible.

use crate::host_omf::packing::{Fixup, Image, place_code};
use crate::host_omf::{self, ParsedObject, Reloc, RelocKind, SectionKind};
pub use crate::host_omf::{IcfMode, IcfStats};
use crate::machine::Segment;
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};
use std::fs;
use std::path::Path;

/// Legacy `dos/link.rs` image limit: 3 banks * 60 KiB = 184,320 bytes = 11,520 paragraphs.
const LEGACY_MAX_PARAS: usize = 11_520;
const LEGACY_MAX_RELOCS: usize = 4_000;

/// Extended host linker conventional memory budget (paragraphs: ~600 KiB).
const EXTENDED_MAX_TOTAL_PARAS: usize = 38_400;

/// Maximum DOS `.COM` file size (`0xFE00` = 65,024 bytes):
/// leaves 256 B for PSP (`0x0000..0x00FF`) plus at least 256 B of initial DOS
/// `.COM` stack (`0xFF00..0xFFFF`) for `EXEC` + `INT 21h/4Ah` + IRQs before the
/// stub switches `SS:SP` to `DGROUP`.
pub const MAX_COM_BYTES: usize = 65_024;

/// Fixed DGROUP offsets shared with `src/runtime.rs`.
pub const DGROUP_STACK_TOP_OFFSET: usize = 0x04DC;
/// End offset (`copy_end`) of initialized DGROUP prefix copied by `RT.OBJ` in split-DGROUP mode.
pub const DGROUP_COPY_END_OFFSET: usize = 0x04DE;
pub const DGROUP_CTRL_OFFSET: usize = 0x04E0;
pub const DGROUP_CTRL_MAGIC: &[u8; 8] = b"RUST16\x01\x00";
pub const DGROUP_CTRL_END: usize = 0x0500;
/// Compact DGROUP data start when `rust16_literal` is unreferenced (+2,816 B headroom).
pub const DGROUP_COMPACT_DATA_BASE: usize = 0x0500;
/// Legacy DGROUP data start when `rust16_literal` (at `0x0500..0x0FFE`) is referenced.
pub const DGROUP_DATA_BASE: usize = 0x1000;
pub const DGROUP_DEFAULT_STACK_TOP: u16 = 0xFFFE;
/// Default stack top for split 16 KiB pure-load-module MZ executables.
pub const DGROUP_SPLIT_16K_STACK_TOP: u16 = 0x4000;

/// Fixed `DS = SS` segment and disjoint near-data windows for `bios-loader` / `bios-kernel`
/// (`src/firmware.rs` `KERNEL_STACK = 0x3900`).
pub const FIRMWARE_KERNEL_STACK_SEG: u16 = 0x3900;
pub const FIRMWARE_LOADER_DATA_BASE: usize = 0x0500;
pub const FIRMWARE_LOADER_DATA_LIMIT: usize = 0x0A00;
pub const FIRMWARE_KERNEL_DATA_BASE: usize = 0x0A00;
pub const FIRMWARE_KERNEL_DATA_LIMIT: usize = 0x1000;

/// Bits in `DGROUP:0x04EE` control flags word.
pub const CTRL_FLAG_COM: u16 = 1 << 0;
pub const CTRL_FLAG_NO_LEGACY_LITERALS: u16 = 1 << 1;

/// Magic linker-synthesized THUNK symbols and runtime/firmware init patch symbols.
pub const SYM_CALL_INDIRECT: &str = "rust16_call_indirect";
pub const SYM_THUNK_SEG: &str = "__rust16_thunk_seg";
pub const SYM_FW_INIT_SEG: &str = "rust16_fw_init_seg";
pub const SYM_RT_INIT_SEG: &str = "rust16_rt_init_seg";
const SYM_LEGACY_LITERAL: &str = "rust16_literal";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OutputFormat {
    MzExe,
    Com,
}

#[derive(Debug, Clone)]
pub struct LinkOptions {
    pub format: OutputFormat,
    /// Minimum stack bytes reserved above `bss_end` in `DGROUP` (default: 4096).
    pub min_stack: usize,
    /// Optional explicit stack top offset in `DGROUP` (must be even; default `0xFFFE`).
    pub stack_top: Option<u16>,
    /// Force extended linking mode (64 KiB DGROUP, >180 KiB code) even on legacy-only inputs.
    pub force_extended: bool,
    /// Emit a split pure-load-module MZ `.EXE` (`dgroup_file_paras = 0`, `SS = payload_paras`,
    /// default 16 KiB `minalloc = maxalloc = 1024`, `SP = 0x4000`, init block copied by `RT.OBJ`).
    pub split_dgroup: bool,
    /// Drop unreachable objects/functions/data not transitively reachable from entry roots.
    pub gc: bool,
    /// Identical Code Folding (ICF) mode (`Safe` by default; `None` disables CODE ICF).
    pub icf: IcfMode,
    /// Print section & DGROUP size summary to stderr on link success.
    pub show_stats: bool,
    /// Print top 10 largest CODE and DGROUP symbols alongside stats.
    pub show_stats_top: bool,
}

impl Default for LinkOptions {
    fn default() -> Self {
        Self {
            format: OutputFormat::MzExe,
            min_stack: 4096,
            stack_top: None,
            force_extended: false,
            split_dgroup: false,
            gc: false,
            icf: IcfMode::Safe,
            show_stats: false,
            show_stats_top: false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinkError {
    pub code: u16,
    pub message: String,
}

impl LinkError {
    pub fn new(code: u16, message: impl Into<String>) -> Self {
        Self {
            code,
            message: message.into(),
        }
    }
}

impl std::fmt::Display for LinkError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "link16 error {}: {}", self.code, self.message)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum SymbolLoc {
    Code { para: u16, offset: u16 },
    Dgroup { offset: u16 },
}

#[derive(Debug, Clone)]
struct SymEntry {
    loc: SymbolLoc,
    source_name: String,
    is_weak: bool,
}

struct PlacedCode<'a> {
    para: u16,
    data: Vec<u8>,
    relocs: Vec<Fixup<'a>>,
}

/// Links OMF object files on disk and writes the output binary atomically on success
/// (leaving any pre-existing output file untouched on error).
pub fn link_files(
    inputs: &[String],
    output: &str,
    opts: &LinkOptions,
) -> Result<LinkStats, LinkError> {
    if inputs.is_empty() {
        return Err(LinkError::new(43, "no input object files specified"));
    }
    let mut parsed = Vec::with_capacity(inputs.len());
    for path in inputs {
        let bytes = fs::read(path)
            .map_err(|e| LinkError::new(11, format!("cannot read object '{path}': {e}")))?;
        let obj = host_omf::decode(&bytes, path).map_err(|e| LinkError::new(e.code, e.message))?;
        parsed.push(obj);
    }
    let (image, stats) = link_objects(&parsed, opts)?;
    fs::write(Path::new(output), &image)
        .map_err(|e| LinkError::new(13, format!("cannot write output '{output}': {e}")))?;
    Ok(stats)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LinkStats {
    pub extended: bool,
    pub code_bytes: usize,
    pub code_segments: usize,
    pub relaxed_calls: usize,
    pub thunk_count: usize,
    pub rodata_bytes: usize,
    pub rodata_dedup_saved: usize,
    pub data_bytes: usize,
    pub bss_bytes: usize,
    pub dgroup_data_base: usize,
    pub bss_end: usize,
    pub stack_top: u16,
    pub gc_dropped_objects: usize,
    pub icf_code_funcs: usize,
    pub icf_code_bytes: usize,
    pub reloc_count: usize,
    pub output_bytes: usize,
    pub top_code: Vec<(usize, String)>,
    pub top_dgroup: Vec<(usize, &'static str, String)>,
}

impl LinkStats {
    /// Formats top 10 largest CODE and DGROUP symbols (for `--stats-top`).
    pub fn format_top(&self) -> String {
        let mut out = String::new();
        if !self.top_code.is_empty() {
            let items: Vec<String> = self
                .top_code
                .iter()
                .map(|(sz, nm)| format!("{nm}={sz}B"))
                .collect();
            out.push_str(&format!("link16 top CODE: {}\n", items.join(", ")));
        }
        if !self.top_dgroup.is_empty() {
            let items: Vec<String> = self
                .top_dgroup
                .iter()
                .map(|(sz, sec, nm)| format!("{sec} {nm}={sz}B"))
                .collect();
            out.push_str(&format!("link16 top DGROUP: {}\n", items.join(", ")));
        }
        out
    }
}

impl std::fmt::Display for LinkStats {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let free_near = (self.stack_top as usize).saturating_sub(self.bss_end);
        write!(
            f,
            "link16 stats: CODE={} B ({} segs, relaxed_calls={}, icf_folded={} fns / {} B), THUNK={} entries, RODATA={} B (dedup saved {} B), DATA={} B, BSS={} B, \
             DGROUP base=0x{:04x} bss_end=0x{:04x}/{:04x} (free heap+stack={} B), gc_dropped={}, relocs={}, output={} B",
            self.code_bytes,
            self.code_segments,
            self.relaxed_calls,
            self.icf_code_funcs,
            self.icf_code_bytes,
            self.thunk_count,
            self.rodata_bytes,
            self.rodata_dedup_saved,
            self.data_bytes,
            self.bss_bytes,
            self.dgroup_data_base,
            self.bss_end,
            self.stack_top,
            free_near,
            self.gc_dropped_objects,
            self.reloc_count,
            self.output_bytes
        )
    }
}

/// Links decoded OMF objects in memory and returns the linked `.EXE` or `.COM` bytes.
pub fn link_objects(
    objects: &[ParsedObject],
    opts: &LinkOptions,
) -> Result<(Vec<u8>, LinkStats), LinkError> {
    let extended = opts.force_extended
        || opts.split_dgroup
        || opts.format == OutputFormat::Com
        || opts.gc
        || objects.iter().any(|o| o.is_extended);

    if !extended {
        return link_legacy(objects);
    }
    link_extended(objects, opts)
}

/// Filters `objects` down to those transitively reachable from `_start` (and `main16`),
/// respecting strong > weak symbol precedence and the exact section pass order
/// (`CODE` -> `RODATA` -> `DATA` -> `BSS`) used by `link_extended`.
/// Traces relocations across ALL sections (`CODE`, `RODATA`, `DATA`) so functions and
/// statics reachable through vtables or static pointer tables are never dropped.
/// Returns `(kept_refs, dropped_count)`.
fn gc_objects<'a>(objects: &'a [ParsedObject]) -> (Vec<&'a ParsedObject>, usize) {
    let mut def_map: BTreeMap<&str, (usize, bool)> = BTreeMap::new();
    for kind in [
        SectionKind::Code,
        SectionKind::Rodata,
        SectionKind::Data,
        SectionKind::Bss,
    ] {
        for (idx, obj) in objects.iter().enumerate() {
            for seg in &obj.segments {
                if seg.kind != kind {
                    continue;
                }
                for (name, _) in &seg.publics {
                    let is_weak = obj.weak_publics.contains(name);
                    match def_map.get(name.as_str()) {
                        None => {
                            def_map.insert(name.as_str(), (idx, is_weak));
                        }
                        Some(&(_, prev_weak)) if prev_weak && !is_weak => {
                            def_map.insert(name.as_str(), (idx, false));
                        }
                        _ => {}
                    }
                }
            }
        }
    }

    let mut reachable: BTreeSet<usize> = BTreeSet::new();
    let mut queue: VecDeque<&str> = VecDeque::new();
    for root in ["_start", "main16"] {
        if def_map.contains_key(root) {
            queue.push_back(root);
        }
    }

    while let Some(sym) = queue.pop_front() {
        let Some(&(obj_idx, _)) = def_map.get(sym) else {
            continue;
        };
        if !reachable.insert(obj_idx) {
            continue;
        }
        for seg in &objects[obj_idx].segments {
            for rel in &seg.relocs {
                if rel.symbol != SYM_CALL_INDIRECT && rel.symbol != SYM_THUNK_SEG {
                    queue.push_back(rel.symbol.as_str());
                }
            }
        }
    }

    if reachable.is_empty() {
        // Missing entry point: keep all objects so standard missing `_start` diagnostic fires.
        return (objects.iter().collect(), 0);
    }

    let kept: Vec<&'a ParsedObject> = objects
        .iter()
        .enumerate()
        .filter(|(i, _)| reachable.contains(i))
        .map(|(_, o)| o)
        .collect();
    let dropped = objects.len() - kept.len();
    (kept, dropped)
}

/// Legacy single-CODE-segment MZ link matching `dos/link.rs` layout and exit codes exactly,
/// while reporting full symbol/file diagnostics.
fn link_legacy(objects: &[ParsedObject]) -> Result<(Vec<u8>, LinkStats), LinkError> {
    let mut symtab: BTreeMap<String, SymEntry> = BTreeMap::new();
    let mut placed: Vec<PlacedCode> = Vec::new();
    let mut next_para = 0usize;

    for obj in objects {
        if obj.segments.len() != 1 || obj.segments[0].kind != SectionKind::Code {
            return Err(LinkError::new(
                52,
                format!(
                    "{}: expected single CODE segment in legacy object",
                    obj.source_name
                ),
            ));
        }
        let seg = &obj.segments[0];
        let paras = seg.length.div_ceil(16);
        if seg.length > 65000 || next_para + paras > LEGACY_MAX_PARAS {
            return Err(LinkError::new(
                53,
                format!(
                    "{}: legacy MZ image exceeds 180 KiB (11520 paragraphs; reached {} paragraphs)",
                    obj.source_name,
                    next_para + paras
                ),
            ));
        }
        let para = next_para as u16;
        for (name, ofs) in &seg.publics {
            insert_public(
                &mut symtab,
                name,
                SymbolLoc::Code {
                    para,
                    offset: *ofs as u16,
                },
                &obj.source_name,
                false,
            )?;
        }
        let mut padded = seg.data.clone();
        padded.resize(paras * 16, 0);
        let relocs = seg
            .relocs
            .iter()
            .map(|r| Fixup::at(&obj.source_name, r, r.offset))
            .collect();
        placed.push(PlacedCode {
            para,
            data: padded,
            relocs,
        });
        next_para += paras;
    }

    let entry = match symtab.get("_start") {
        Some(SymEntry {
            loc: SymbolLoc::Code { para, offset },
            ..
        }) => (*para, *offset),
        _ => {
            return Err(LinkError::new(
                58,
                "missing entry point symbol '_start' (link RT.OBJ or firmware object)",
            ));
        }
    };

    let mut mz_relocs: Vec<(u16, u16)> = Vec::new();
    let mut missing: Vec<(String, String)> = Vec::new();

    for seg in &mut placed {
        for &Fixup {
            source: src_name,
            rel,
            ..
        } in &seg.relocs
        {
            if rel.kind != RelocKind::Far32 || rel.addend != 0 {
                return Err(LinkError::new(
                    55,
                    format!(
                        "{src_name}: unsupported fixup kind {:?} in legacy mode",
                        rel.kind
                    ),
                ));
            }
            match symtab.get(&rel.symbol) {
                Some(SymEntry {
                    loc: SymbolLoc::Code { para, offset },
                    ..
                }) => {
                    let at = rel.offset;
                    seg.data[at..at + 2].copy_from_slice(&offset.to_le_bytes());
                    seg.data[at + 2..at + 4].copy_from_slice(&para.to_le_bytes());
                    if mz_relocs.len() >= LEGACY_MAX_RELOCS {
                        return Err(LinkError::new(
                            53,
                            format!("legacy MZ relocation count exceeds {LEGACY_MAX_RELOCS}"),
                        ));
                    }
                    mz_relocs.push(((at + 2) as u16, seg.para));
                }
                _ => {
                    missing.push((rel.symbol.clone(), src_name.into()));
                }
            }
        }
    }

    if !missing.is_empty() {
        return Err(format_undefined_error(&missing));
    }

    let img_paras = next_para as u16;
    let hdr_paras = (28 + mz_relocs.len() * 4).div_ceil(16) as u16;
    let total_paras = hdr_paras as usize + img_paras as usize;
    let mut out = vec![0u8; hdr_paras as usize * 16];
    write_u16(&mut out, 0, 0x5A4D); // "MZ"
    write_u16(&mut out, 2, ((total_paras % 32) * 16) as u16);
    write_u16(&mut out, 4, total_paras.div_ceil(32) as u16);
    write_u16(&mut out, 6, mz_relocs.len() as u16);
    write_u16(&mut out, 8, hdr_paras);
    write_u16(&mut out, 10, 1024); // minalloc: 16 KiB
    write_u16(&mut out, 12, 1024); // maxalloc: 16 KiB
    write_u16(&mut out, 14, img_paras); // SS
    write_u16(&mut out, 16, 16384); // SP
    write_u16(&mut out, 20, entry.1); // IP
    write_u16(&mut out, 22, entry.0); // CS
    write_u16(&mut out, 24, 28); // reloc table offset
    for (i, &(ofs, seg)) in mz_relocs.iter().enumerate() {
        write_u16(&mut out, 28 + i * 4, ofs);
        write_u16(&mut out, 28 + i * 4 + 2, seg);
    }
    let mut code_bytes = 0usize;
    for seg in &placed {
        code_bytes += seg.data.len();
        out.extend_from_slice(&seg.data);
    }
    let stats = LinkStats {
        extended: false,
        code_bytes,
        code_segments: placed.len(),
        relaxed_calls: 0,
        thunk_count: 0,
        rodata_bytes: 0,
        rodata_dedup_saved: 0,
        data_bytes: 0,
        bss_bytes: 0,
        dgroup_data_base: DGROUP_DATA_BASE,
        bss_end: DGROUP_DATA_BASE,
        stack_top: 16384,
        gc_dropped_objects: 0,
        icf_code_funcs: 0,
        icf_code_bytes: 0,
        reloc_count: mz_relocs.len(),
        output_bytes: out.len(),
        top_code: Vec::new(),
        top_dgroup: Vec::new(),
    };
    Ok((out, stats))
}

/// Extended link supporting multi-segment CODE (up to ~600 KiB), merged 64 KiB DGROUP
/// (`RODATA` + `DATA` + `BSS` + stack), compact `0x0500` `DGROUP` base when `rust16_literal`
/// is unreferenced, weak/COMDAT symbols, `--gc` object pruning, cross-object reloc-free
/// `RODATA` deduplication, `THUNK` trampolines, and MZ `.EXE` or `.COM` output.
fn link_extended(
    objects: &[ParsedObject],
    opts: &LinkOptions,
) -> Result<(Vec<u8>, LinkStats), LinkError> {
    let any_splittable = objects.iter().any(|o| o.splittable_functions);
    let owned_atoms: Vec<ParsedObject>;
    let (active_objects, gc_dropped_objects, icf_stats): (Vec<&ParsedObject>, usize, IcfStats) =
        if any_splittable {
            let split = host_omf::split_into_atoms(objects);
            let (after_gc, dropped): (Vec<ParsedObject>, usize) = if opts.gc {
                let roots = [
                    "_start",
                    "main16",
                    "bind_resident_io",
                    "dos16_bind_mux",
                    SYM_RT_INIT_SEG,
                    SYM_FW_INIT_SEG,
                    "edit_heap",
                    "dos_data_segment",
                ];
                host_omf::gc_link_inputs(split, &roots)
            } else {
                (split, 0)
            };
            let protected: BTreeSet<String> = [
                "_start",
                "main16",
                "bind_resident_io",
                "dos16_bind_mux",
                SYM_RT_INIT_SEG,
                SYM_FW_INIT_SEG,
                "rust16_abort",
            ]
            .into_iter()
            .map(String::from)
            .collect();
            let (folded, icf_st) = host_omf::fold_identical_atoms(after_gc, opts.icf, &protected);
            owned_atoms = folded;
            (owned_atoms.iter().collect(), dropped, icf_st)
        } else if opts.gc {
            let (kept, dropped) = gc_objects(objects);
            (kept, dropped, IcfStats::default())
        } else {
            (objects.iter().collect(), 0, IcfStats::default())
        };

    let mut symtab: BTreeMap<String, SymEntry> = BTreeMap::new();
    let mut placed_code: Vec<PlacedCode> = Vec::new();
    let mut next_para = 0usize;

    let has_pub = |sym: &str| {
        active_objects.iter().any(|obj| {
            obj.segments
                .iter()
                .any(|seg| seg.publics.iter().any(|(n, _)| n == sym))
        })
    };
    let has_reloc = |sym: &str| {
        active_objects.iter().any(|obj| {
            obj.segments
                .iter()
                .any(|seg| seg.relocs.iter().any(|r| r.symbol == sym))
        })
    };

    // Detect if any active object references legacy `rust16_literal` (at DS:0500..0FFE).
    // When unused, reclaim +2,816 B of DGROUP by starting RODATA at 0x0500!
    let uses_legacy_literals = has_reloc(SYM_LEGACY_LITERAL);

    // Detect `bios-loader` (`bind_resident_io`) / `bios-kernel` (`dos16_bind_mux`) firmware mode,
    // which shares fixed `DS = SS = 0x3900` across IO.SYS (`0x0500..0x0A00`) and MSDOS.SYS (`0x0A00..0x1000`).
    let is_fw_loader = has_pub("bind_resident_io") && has_pub(SYM_FW_INIT_SEG);
    let is_fw_kernel = has_pub("dos16_bind_mux") && has_pub(SYM_FW_INIT_SEG);
    let firmware_mode: Option<(usize, bool)> = if is_fw_kernel {
        Some((FIRMWARE_KERNEL_DATA_LIMIT, true))
    } else if is_fw_loader {
        let limit = if uses_legacy_literals {
            DGROUP_DATA_BASE
        } else {
            FIRMWARE_LOADER_DATA_LIMIT
        };
        Some((limit, false))
    } else {
        None
    };

    if firmware_mode.is_some() && opts.split_dgroup {
        return Err(LinkError::new(
            43,
            "--split-dgroup cannot be combined with BIOS firmware objects",
        ));
    }

    let data_base = match firmware_mode {
        Some((_, true)) => FIRMWARE_KERNEL_DATA_BASE,
        Some((_, false)) if !uses_legacy_literals => FIRMWARE_LOADER_DATA_BASE,
        Some((_, false)) => DGROUP_DATA_BASE,
        None if uses_legacy_literals => DGROUP_DATA_BASE,
        None => DGROUP_COMPACT_DATA_BASE,
    };

    // Place code before assigning paragraph bases. Borrow public names from
    // the inputs until the final symbol table needs them.
    #[derive(Default)]
    struct CodeBin<'a> {
        data: Vec<u8>,
        publics: Vec<(&'a str, usize, &'a str, bool)>,
        relocs: Vec<Fixup<'a>>,
    }
    let mut code_bins = Vec::<CodeBin<'_>>::new();
    let mut code_contributors = Vec::new();
    for piece in place_code(
        &active_objects,
        Image::Mz,
        any_splittable && firmware_mode.is_none(),
    ) {
        let (obj, seg) = (piece.obj, piece.seg);
        record_code_contributors(&seg.publics, seg.length, &mut code_contributors);
        if piece.bin == code_bins.len() {
            code_bins.push(CodeBin::default());
        }
        let bin = &mut code_bins[piece.bin];
        bin.data.resize(piece.offset, 0);
        bin.data.extend_from_slice(&seg.data);
        for (name, ofs) in &seg.publics {
            bin.publics.push((
                name,
                piece.offset + ofs,
                &obj.source_name,
                obj.weak_publics.contains(name),
            ));
        }
        bin.relocs.extend(piece.fixups());
    }

    for mut bin in code_bins {
        let paras = bin.data.len().div_ceil(16);
        if next_para + paras > EXTENDED_MAX_TOTAL_PARAS {
            return Err(LinkError::new(
                53,
                format!(
                    "CODE segments exceed DOS conventional memory ({} paragraphs)",
                    next_para + paras
                ),
            ));
        }
        let para = next_para as u16;
        for (name, ofs, src, is_weak) in bin.publics {
            insert_public(
                &mut symtab,
                name,
                SymbolLoc::Code {
                    para,
                    offset: ofs as u16,
                },
                src,
                is_weak,
            )?;
        }
        bin.data.resize(paras * 16, 0);
        placed_code.push(PlacedCode {
            para,
            data: bin.data,
            relocs: bin.relocs,
        });
        next_para += paras;
    }
    let code_end_para = next_para;

    // 2. Merge RODATA, DATA, and BSS into DGROUP starting at `data_base`.
    let mut has_init_data = false;
    for obj in &active_objects {
        for seg in &obj.segments {
            if matches!(seg.kind, SectionKind::Rodata | SectionKind::Data) && seg.length > 0 {
                has_init_data = true;
            }
        }
    }

    let mut dgroup_bytes = if has_init_data {
        vec![0u8; data_base]
    } else {
        vec![0u8; DGROUP_CTRL_END]
    };
    let mut dgroup_relocs: Vec<Fixup<'_>> = Vec::new();
    // Track symbol sizes for informative DGROUP overflow diagnostics.
    let mut dgroup_contributors: Vec<(usize, &'static str, String)> = Vec::new();

    // Place RODATA with per-span deduplication for BOTH reloc-free AND relocated immutable items,
    // preserving exact over-alignment (`seg.align > 2`) for every span whose offset is `seg.align`-aligned!
    type RodataRelocKey<'a> = Vec<(usize, RelocKind, &'a str, i16)>;
    let rodata_start = data_base;
    let mut cursor = data_base;
    let mut rodata_dedup_saved = icf_stats.folded_rodata_bytes;
    // Key: (bytes, normalized_relocs) -> (placed_offset, guaranteed_power_of_two_align)
    let mut rodata_dedup: HashMap<(&[u8], RodataRelocKey), (u16, usize)> = HashMap::new();

    // Precompute per-symbol addend bounds across all relocations so we never split
    // a RODATA segment if any relocation indexes across adjacent symbol boundaries.
    let mut rodata_addend_bounds: HashMap<&str, (i16, i16)> = HashMap::new();
    for obj in &active_objects {
        for seg in &obj.segments {
            for rel in &seg.relocs {
                rodata_addend_bounds
                    .entry(rel.symbol.as_str())
                    .and_modify(|(lo, hi)| {
                        *lo = (*lo).min(rel.addend);
                        *hi = (*hi).max(rel.addend);
                    })
                    .or_insert((rel.addend, rel.addend));
            }
        }
    }

    for obj in &active_objects {
        for seg in &obj.segments {
            if seg.kind != SectionKind::Rodata {
                continue;
            }
            if !seg.publics.is_empty() && seg.length > 0 {
                let mut sorted: Vec<(&str, usize)> =
                    seg.publics.iter().map(|(n, o)| (n.as_str(), *o)).collect();
                sorted.sort_by_key(|&(_, o)| o);
                if sorted[0].1 == 0 {
                    let mut groups: Vec<(usize, usize, Vec<&str>)> = Vec::new();
                    let mut i = 0;
                    while i < sorted.len() {
                        let start = sorted[i].1;
                        let mut names = Vec::new();
                        while i < sorted.len() && sorted[i].1 == start {
                            names.push(sorted[i].0);
                            i += 1;
                        }
                        let end = if i < sorted.len() {
                            sorted[i].1
                        } else {
                            seg.length
                        };
                        groups.push((start, end, names));
                    }

                    let mut span_relocs: Vec<Vec<&Reloc>> = vec![Vec::new(); groups.len()];
                    let mut relocs_clean = true;
                    for &(start, end, ref names) in &groups {
                        let span_len = end - start;
                        for &name in names {
                            if let Some(&(lo, hi)) = rodata_addend_bounds.get(name)
                                && (lo < 0 || (hi as usize) > span_len)
                            {
                                relocs_clean = false;
                                break;
                            }
                        }
                        if !relocs_clean {
                            break;
                        }
                    }
                    if relocs_clean {
                        for rel in &seg.relocs {
                            let rel_end = rel.offset + rel.kind.width();
                            let idx = groups.partition_point(|&(start, _, _)| start <= rel.offset);
                            if idx == 0 {
                                relocs_clean = false;
                                break;
                            }
                            let si = idx - 1;
                            if rel.offset < groups[si].0 || rel_end > groups[si].1 {
                                relocs_clean = false;
                                break;
                            }
                            span_relocs[si].push(rel);
                        }
                    }

                    if relocs_clean {
                        for ((start, end, names), rels) in groups.into_iter().zip(span_relocs) {
                            let span = &seg.data[start..end];
                            let req_align = host_omf::span_req_align(seg.align, start);
                            let all_shadowed_weak = names
                                .iter()
                                .all(|&n| obj.weak_publics.contains(n) && symtab.contains_key(n));
                            if all_shadowed_weak {
                                rodata_dedup_saved += span.len();
                                continue;
                            }
                            let mut rkey: RodataRelocKey = rels
                                .iter()
                                .map(|r| (r.offset - start, r.kind, r.symbol.as_str(), r.addend))
                                .collect();
                            rkey.sort();

                            let entry =
                                (!span.is_empty()).then(|| rodata_dedup.entry((span, rkey)));
                            let existing = match &entry {
                                Some(std::collections::hash_map::Entry::Occupied(e))
                                    if e.get().1 >= req_align =>
                                {
                                    Some(e.get().0)
                                }
                                _ => None,
                            };
                            let target_off = if let Some(hit) = existing {
                                rodata_dedup_saved += span.len();
                                hit as usize
                            } else {
                                cursor = align_up(cursor, req_align);
                                let place_off = cursor;
                                if place_off + span.len() > 0xFFFF {
                                    return Err(LinkError::new(
                                        53,
                                        format!(
                                            "{}: RODATA symbol '{}' exceeds 64 KiB DGROUP",
                                            obj.source_name, names[0]
                                        ),
                                    ));
                                }
                                if has_init_data {
                                    dgroup_bytes.resize(place_off, 0);
                                    dgroup_bytes.extend_from_slice(span);
                                }
                                for rel in rels {
                                    dgroup_relocs.push(Fixup::at(
                                        &obj.source_name,
                                        rel,
                                        place_off + (rel.offset - start),
                                    ));
                                }
                                cursor += span.len();
                                if let Some(entry) = entry {
                                    let actual_align = 1usize << place_off.trailing_zeros().min(15);
                                    // A missed entry had strictly weaker alignment.
                                    entry.insert_entry((place_off as u16, actual_align));
                                    dgroup_contributors.push((
                                        span.len(),
                                        "RODATA",
                                        names[0].to_string(),
                                    ));
                                }
                                place_off
                            };

                            for name in names {
                                let is_weak = obj.weak_publics.contains(name);
                                insert_public(
                                    &mut symtab,
                                    name,
                                    SymbolLoc::Dgroup {
                                        offset: target_off as u16,
                                    },
                                    &obj.source_name,
                                    is_weak,
                                )?;
                            }
                        }
                        continue;
                    }
                }
            }

            // Fallback: contiguous segment placement (preserves all inner relocs/addends and over-alignment).
            cursor = align_up(cursor, seg.align.max(2));
            if has_init_data {
                dgroup_bytes.resize(cursor, 0);
                dgroup_bytes.extend_from_slice(&seg.data);
            }
            record_section_contributors(
                &seg.publics,
                seg.length,
                "RODATA",
                &mut dgroup_contributors,
            );
            for (name, ofs) in &seg.publics {
                let abs = cursor + *ofs;
                if abs > 0xFFFF {
                    return Err(LinkError::new(
                        53,
                        format!(
                            "{}: RODATA symbol '{name}' exceeds 64 KiB DGROUP",
                            obj.source_name
                        ),
                    ));
                }
                let is_weak = obj.weak_publics.contains(name);
                insert_public(
                    &mut symtab,
                    name,
                    SymbolLoc::Dgroup { offset: abs as u16 },
                    &obj.source_name,
                    is_weak,
                )?;
            }
            for rel in &seg.relocs {
                dgroup_relocs.push(Fixup::at(&obj.source_name, rel, cursor + rel.offset));
            }
            cursor += seg.length;
        }
    }
    let rodata_bytes = cursor - rodata_start;

    // Place DATA.
    let data_start = cursor;
    for obj in &active_objects {
        for seg in &obj.segments {
            if seg.kind != SectionKind::Data {
                continue;
            }
            cursor = align_up(cursor, seg.align.max(2));
            if has_init_data {
                dgroup_bytes.resize(cursor, 0);
                dgroup_bytes.extend_from_slice(&seg.data);
            }
            record_section_contributors(&seg.publics, seg.length, "DATA", &mut dgroup_contributors);
            for (name, ofs) in &seg.publics {
                let abs = cursor + *ofs;
                if abs > 0xFFFF {
                    return Err(LinkError::new(
                        53,
                        format!(
                            "{}: DATA symbol '{name}' exceeds 64 KiB DGROUP",
                            obj.source_name
                        ),
                    ));
                }
                let is_weak = obj.weak_publics.contains(name);
                insert_public(
                    &mut symtab,
                    name,
                    SymbolLoc::Dgroup { offset: abs as u16 },
                    &obj.source_name,
                    is_weak,
                )?;
            }
            for rel in &seg.relocs {
                dgroup_relocs.push(Fixup::at(&obj.source_name, rel, cursor + rel.offset));
            }
            cursor += seg.length;
        }
    }
    let data_end = cursor;
    let data_bytes = data_end - data_start;

    // Place BSS (not stored in file; zeroed at startup by `_start`).
    let bss_start = cursor;
    for obj in &active_objects {
        for seg in &obj.segments {
            if seg.kind != SectionKind::Bss {
                continue;
            }
            cursor = align_up(cursor, seg.align.max(2));
            record_section_contributors(&seg.publics, seg.length, "BSS", &mut dgroup_contributors);
            for (name, ofs) in &seg.publics {
                let abs = cursor + *ofs;
                if abs > 0xFFFF {
                    return Err(LinkError::new(
                        53,
                        format!(
                            "{}: BSS symbol '{name}' exceeds 64 KiB DGROUP",
                            obj.source_name
                        ),
                    ));
                }
                let is_weak = obj.weak_publics.contains(name);
                insert_public(
                    &mut symtab,
                    name,
                    SymbolLoc::Dgroup { offset: abs as u16 },
                    &obj.source_name,
                    is_weak,
                )?;
            }
            cursor += seg.length;
        }
    }
    let bss_end = align_up(cursor, 2);
    let bss_bytes = bss_end - bss_start;

    let split_dgroup = if firmware_mode.is_some() {
        false
    } else if opts.split_dgroup {
        if opts.format == OutputFormat::Com {
            return Err(LinkError::new(
                43,
                "--split-dgroup cannot be combined with --com",
            ));
        }
        if !symtab.contains_key(SYM_RT_INIT_SEG) {
            return Err(LinkError::new(
                58,
                "--split-dgroup requires RT.OBJ exporting 'rust16_rt_init_seg'",
            ));
        }
        true
    } else {
        opts.format == OutputFormat::MzExe
            && opts.stack_top.is_none()
            && bss_end.saturating_add(opts.min_stack) <= DGROUP_SPLIT_16K_STACK_TOP as usize
            && symtab.contains_key(SYM_RT_INIT_SEG)
            && (has_pub("edit_heap") || has_pub("dos_data_segment"))
            && !has_reloc("rust16_stack_top")
            && !has_reloc("rust16_bss_end")
            && !has_reloc("__rust_alloc")
    };

    let stack_top = if let Some((fw_limit, is_kernel)) = firmware_mode {
        if bss_end > fw_limit {
            dgroup_contributors.sort_by_key(|a| std::cmp::Reverse(a.0));
            let top_list: Vec<String> = dgroup_contributors
                .iter()
                .take(10)
                .map(|(sz, sec, nm)| format!("{sec} {nm}={sz}B"))
                .collect();
            let top_note = if top_list.is_empty() {
                String::new()
            } else {
                format!("; top symbols: {}", top_list.join(", "))
            };
            let role = if is_kernel {
                "bios-kernel"
            } else {
                "bios-loader"
            };
            return Err(LinkError::new(
                53,
                format!(
                    "{role} firmware DGROUP overflow: RODATA ({rodata_bytes} B) + DATA ({data_bytes} B) + BSS ({bss_bytes} B) \
                     at 0x{data_base:04x}..0x{bss_end:04x} exceeds 0x{fw_limit:04x} window in 0x3900{top_note}"
                ),
            ));
        }
        DGROUP_SPLIT_16K_STACK_TOP
    } else {
        let default_sp = if split_dgroup {
            DGROUP_SPLIT_16K_STACK_TOP
        } else {
            DGROUP_DEFAULT_STACK_TOP
        };
        let sp = opts.stack_top.unwrap_or(default_sp) & !1;
        if bss_end.saturating_add(opts.min_stack) > sp as usize {
            dgroup_contributors.sort_by_key(|a| std::cmp::Reverse(a.0));
            let top_list: Vec<String> = dgroup_contributors
                .iter()
                .take(10)
                .map(|(sz, sec, nm)| format!("{sec} {nm}={sz}B"))
                .collect();
            let top_note = if top_list.is_empty() {
                String::new()
            } else {
                format!("; top symbols: {}", top_list.join(", "))
            };
            return Err(LinkError::new(
                53,
                format!(
                    "DGROUP overflow: RODATA ({rodata_bytes} B) + DATA ({data_bytes} B) + BSS ({bss_bytes} B) \
                     + runtime ({data_base} B) + min stack ({} B) exceeds {sp} B near segment{top_note}",
                    opts.min_stack
                ),
            ));
        }
        sp
    };

    // 3. Collect Thunk16 targets and synthesize THUNK segment if needed.
    let mut thunk_syms: Vec<(String, String)> = Vec::new();
    let mut thunk_seen: BTreeSet<String> = BTreeSet::new();
    let mut uses_thunk_helper = false;

    for seg in &placed_code {
        for &Fixup {
            source: src_name,
            rel,
            ..
        } in &seg.relocs
        {
            if rel.kind == RelocKind::Thunk16 && thunk_seen.insert(rel.symbol.clone()) {
                thunk_syms.push((rel.symbol.clone(), src_name.into()));
            }
            if rel.symbol == SYM_CALL_INDIRECT || rel.symbol == SYM_THUNK_SEG {
                uses_thunk_helper = true;
            }
        }
    }
    for dr in &dgroup_relocs {
        if dr.rel.kind == RelocKind::Thunk16 && thunk_seen.insert(dr.rel.symbol.clone()) {
            thunk_syms.push((dr.rel.symbol.clone(), dr.source.into()));
        }
        if dr.rel.symbol == SYM_CALL_INDIRECT || dr.rel.symbol == SYM_THUNK_SEG {
            uses_thunk_helper = true;
        }
    }

    let mut mz_relocs: Vec<(u16, u16)> = Vec::new();
    let mut missing: Vec<(String, String)> = Vec::new();
    let mut thunk_offsets: BTreeMap<String, u16> = BTreeMap::new();
    let mut thunk_bytes: Vec<u8> = Vec::new();
    let thunk_para = code_end_para as u16;

    if !thunk_syms.is_empty() || uses_thunk_helper {
        // THUNK:0000 => rust16_call_indirect: JMP AX (FF E0)
        // THUNK:0002 => __rust16_thunk_seg:   MOV AX, CS; RETF (8C C8 CB)
        // THUNK:0005 => NOP (90) -> trampolines start at even non-zero offset 6!
        thunk_bytes.extend_from_slice(&[0xff, 0xe0, 0x8c, 0xc8, 0xcb, 0x90]);
        if !symtab.contains_key(SYM_CALL_INDIRECT) {
            symtab.insert(
                SYM_CALL_INDIRECT.into(),
                SymEntry {
                    loc: SymbolLoc::Code {
                        para: thunk_para,
                        offset: 0,
                    },
                    source_name: "<linker THUNK>".into(),
                    is_weak: false,
                },
            );
        }
        if !symtab.contains_key(SYM_THUNK_SEG) {
            symtab.insert(
                SYM_THUNK_SEG.into(),
                SymEntry {
                    loc: SymbolLoc::Code {
                        para: thunk_para,
                        offset: 2,
                    },
                    source_name: "<linker THUNK>".into(),
                    is_weak: false,
                },
            );
        }
        for (sym, src) in &thunk_syms {
            match symtab.get(sym) {
                Some(SymEntry {
                    loc: SymbolLoc::Code { para, offset },
                    ..
                }) => {
                    let tramp_ofs = thunk_bytes.len();
                    if tramp_ofs + 5 > host_omf::MAX_SEGMENT_BYTES {
                        return Err(LinkError::new(
                            53,
                            format!(
                                "THUNK segment overflow ({} address-taken functions)",
                                thunk_syms.len()
                            ),
                        ));
                    }
                    thunk_offsets.insert(sym.clone(), tramp_ofs as u16);
                    thunk_bytes.push(0xea); // JMP FAR seg:off
                    thunk_bytes.extend_from_slice(&offset.to_le_bytes());
                    thunk_bytes.extend_from_slice(&para.to_le_bytes());
                    mz_relocs.push(((tramp_ofs + 3) as u16, thunk_para));
                }
                Some(SymEntry {
                    loc: SymbolLoc::Dgroup { .. },
                    source_name: def_src,
                    ..
                }) => {
                    return Err(LinkError::new(
                        55,
                        format!(
                            "{src}: Thunk16 relocation references DGROUP data symbol '{sym}' (defined in '{def_src}'), expected CODE function"
                        ),
                    ));
                }
                None => {
                    missing.push((sym.clone(), src.clone()));
                }
            }
        }
    }

    let thunk_paras = thunk_bytes.len().div_ceil(16);
    thunk_bytes.resize(thunk_paras * 16, 0);

    // 4. Finalize DGROUP layout (Standard, Firmware 0x3900 init block, or Split-16K pure-load-module).
    let dgroup_total_paras = (stack_top as usize).max(bss_end).div_ceil(16).min(4096);
    let mut ctrl_flags: u16 = 0;
    if opts.format == OutputFormat::Com {
        ctrl_flags |= CTRL_FLAG_COM;
    }
    if !uses_legacy_literals || matches!(firmware_mode, Some((_, true))) {
        ctrl_flags |= CTRL_FLAG_NO_LEGACY_LITERALS;
    }

    let (
        dgroup_para,
        dgroup_file_paras,
        tail_bytes,
        data_reloc_para,
        data_reloc_shift,
        fw_dgroup_seg,
    ): (u16, usize, Vec<u8>, u16, isize, Option<u16>) = if let Some((_, _is_kernel)) = firmware_mode
    {
        let init_para = (code_end_para + thunk_paras) as u16;
        let init_data_len = if has_init_data {
            data_end.saturating_sub(data_base)
        } else {
            0
        };
        let init_paras = (8 + init_data_len).div_ceil(16);
        let dgroup_para_usize = code_end_para + thunk_paras + init_paras;
        if dgroup_para_usize + dgroup_total_paras > EXTENDED_MAX_TOTAL_PARAS {
            return Err(LinkError::new(
                53,
                format!(
                    "linked firmware exceeds DOS conventional memory budget ({} KiB total RAM needed)",
                    (dgroup_para_usize + dgroup_total_paras) * 16 / 1024
                ),
            ));
        }
        let mut init_bytes = vec![0u8; init_paras * 16];
        write_u16(&mut init_bytes, 0, data_base as u16);
        write_u16(&mut init_bytes, 2, data_end as u16);
        write_u16(&mut init_bytes, 4, bss_end as u16);
        write_u16(&mut init_bytes, 6, ctrl_flags);
        if init_data_len > 0 {
            init_bytes[8..8 + init_data_len]
                .copy_from_slice(&dgroup_bytes[data_base..data_base + init_data_len]);
        }
        patch_code_seg_word(
            &mut placed_code,
            &symtab,
            SYM_FW_INIT_SEG,
            init_para,
            &mut mz_relocs,
        )?;
        (
            dgroup_para_usize as u16,
            0,
            init_bytes,
            init_para,
            8 - data_base as isize,
            Some(FIRMWARE_KERNEL_STACK_SEG),
        )
    } else if split_dgroup {
        let copy_end = dgroup_bytes.len();
        write_u16(&mut dgroup_bytes, DGROUP_STACK_TOP_OFFSET, stack_top);
        write_u16(&mut dgroup_bytes, DGROUP_COPY_END_OFFSET, copy_end as u16);
        dgroup_bytes[DGROUP_CTRL_OFFSET..DGROUP_CTRL_OFFSET + 8].copy_from_slice(DGROUP_CTRL_MAGIC);
        write_u16(&mut dgroup_bytes, DGROUP_CTRL_OFFSET + 8, data_end as u16);
        write_u16(&mut dgroup_bytes, DGROUP_CTRL_OFFSET + 10, bss_end as u16);
        let init_para = (code_end_para + thunk_paras) as u16;
        if thunk_paras > 0 {
            write_u16(&mut dgroup_bytes, DGROUP_CTRL_OFFSET + 12, thunk_para);
            mz_relocs.push((
                (DGROUP_CTRL_OFFSET + 12 - DGROUP_STACK_TOP_OFFSET) as u16,
                init_para,
            ));
        } else {
            write_u16(&mut dgroup_bytes, DGROUP_CTRL_OFFSET + 12, 0);
        }
        write_u16(&mut dgroup_bytes, DGROUP_CTRL_OFFSET + 14, ctrl_flags);

        let mut init_bytes = dgroup_bytes[DGROUP_STACK_TOP_OFFSET..].to_vec();
        let init_paras = init_bytes.len().div_ceil(16);
        init_bytes.resize(init_paras * 16, 0);
        let ss_para_usize = code_end_para + thunk_paras + init_paras;
        if ss_para_usize + dgroup_total_paras > EXTENDED_MAX_TOTAL_PARAS {
            return Err(LinkError::new(
                53,
                format!(
                    "linked program exceeds DOS conventional memory budget ({} KiB total RAM needed)",
                    (ss_para_usize + dgroup_total_paras) * 16 / 1024
                ),
            ));
        }
        patch_code_seg_word(
            &mut placed_code,
            &symtab,
            SYM_RT_INIT_SEG,
            init_para,
            &mut mz_relocs,
        )?;
        (
            ss_para_usize as u16,
            0,
            init_bytes,
            init_para,
            -(DGROUP_STACK_TOP_OFFSET as isize),
            None,
        )
    } else {
        let dgroup_para_usize = code_end_para + thunk_paras;
        if dgroup_para_usize + dgroup_total_paras > EXTENDED_MAX_TOTAL_PARAS {
            return Err(LinkError::new(
                53,
                format!(
                    "linked program exceeds DOS conventional memory budget ({} KiB total RAM needed)",
                    (dgroup_para_usize + dgroup_total_paras) * 16 / 1024
                ),
            ));
        }
        let dgroup_para = dgroup_para_usize as u16;
        let copy_end = dgroup_bytes.len();
        let dgroup_file_paras = copy_end.div_ceil(16);
        dgroup_bytes.resize(dgroup_file_paras * 16, 0);

        // Record stack_top at DGROUP:0x04DC and control block at DGROUP:0x04E0..0x04F0.
        write_u16(&mut dgroup_bytes, DGROUP_STACK_TOP_OFFSET, stack_top);
        write_u16(&mut dgroup_bytes, DGROUP_COPY_END_OFFSET, copy_end as u16);
        dgroup_bytes[DGROUP_CTRL_OFFSET..DGROUP_CTRL_OFFSET + 8].copy_from_slice(DGROUP_CTRL_MAGIC);
        write_u16(&mut dgroup_bytes, DGROUP_CTRL_OFFSET + 8, data_end as u16);
        write_u16(&mut dgroup_bytes, DGROUP_CTRL_OFFSET + 10, bss_end as u16);
        if thunk_paras > 0 {
            write_u16(&mut dgroup_bytes, DGROUP_CTRL_OFFSET + 12, thunk_para);
            mz_relocs.push(((DGROUP_CTRL_OFFSET + 12) as u16, dgroup_para));
        } else {
            write_u16(&mut dgroup_bytes, DGROUP_CTRL_OFFSET + 12, 0);
        }
        write_u16(&mut dgroup_bytes, DGROUP_CTRL_OFFSET + 14, ctrl_flags);
        (
            dgroup_para,
            dgroup_file_paras,
            dgroup_bytes,
            dgroup_para,
            0,
            None,
        )
    };
    let mut tail_bytes = tail_bytes;

    // 5. Apply all CODE and DGROUP relocations (relaxing same-segment CALL FAR -> 90 0E E8 rel16).
    let mut relaxed_calls = 0usize;
    for seg in &mut placed_code {
        for &fixup in &seg.relocs {
            apply_reloc(
                &mut seg.data,
                seg.para,
                fixup,
                dgroup_para,
                fw_dgroup_seg,
                &symtab,
                &thunk_offsets,
                &mut mz_relocs,
                &mut relaxed_calls,
                &mut missing,
            )?;
        }
    }
    for mut fixup in dgroup_relocs {
        fixup.at = (fixup.at as isize + data_reloc_shift) as usize;
        apply_reloc(
            &mut tail_bytes,
            data_reloc_para,
            fixup,
            dgroup_para,
            fw_dgroup_seg,
            &symtab,
            &thunk_offsets,
            &mut mz_relocs,
            &mut relaxed_calls,
            &mut missing,
        )?;
    }

    if !missing.is_empty() {
        return Err(format_undefined_error(&missing));
    }

    // 6. Verify `_start` entry point.
    let entry = match symtab.get("_start") {
        Some(SymEntry {
            loc: SymbolLoc::Code { para, offset },
            ..
        }) => (*para, *offset),
        _ => {
            return Err(LinkError::new(
                58,
                "missing entry point symbol '_start' (link RT.OBJ or firmware object)",
            ));
        }
    };

    // Assemble payload image (CODE + THUNK + DGROUP initialized prefix / init block).
    let mut code_bytes = 0usize;
    let mut payload = Vec::with_capacity((code_end_para + thunk_paras) * 16 + tail_bytes.len());
    for seg in &placed_code {
        code_bytes += seg.data.len();
        payload.extend_from_slice(&seg.data);
    }
    payload.extend_from_slice(&thunk_bytes);
    payload.extend_from_slice(&tail_bytes);

    let out = match opts.format {
        OutputFormat::MzExe => emit_mz(
            &payload,
            dgroup_para,
            dgroup_file_paras,
            dgroup_total_paras,
            stack_top,
            entry,
            &mz_relocs,
        )?,
        OutputFormat::Com => emit_com(
            &payload,
            dgroup_para,
            dgroup_total_paras,
            stack_top,
            entry,
            &mz_relocs,
        )?,
    };

    code_contributors.sort_by_key(|a| std::cmp::Reverse(a.0));
    code_contributors.truncate(10);
    dgroup_contributors.sort_by_key(|a| std::cmp::Reverse(a.0));
    dgroup_contributors.truncate(10);

    let stats = LinkStats {
        extended: true,
        code_bytes,
        code_segments: placed_code.len(),
        relaxed_calls,
        thunk_count: thunk_offsets.len(),
        rodata_bytes,
        rodata_dedup_saved,
        data_bytes,
        bss_bytes,
        dgroup_data_base: data_base,
        bss_end,
        stack_top,
        gc_dropped_objects,
        icf_code_funcs: icf_stats.folded_code_funcs,
        icf_code_bytes: icf_stats.folded_code_bytes,
        reloc_count: mz_relocs.len(),
        output_bytes: out.len(),
        top_code: code_contributors,
        top_dgroup: dgroup_contributors,
    };
    Ok((out, stats))
}

fn record_code_contributors(
    publics: &[(String, usize)],
    seg_len: usize,
    out: &mut Vec<(usize, String)>,
) {
    if publics.is_empty() {
        return;
    }
    let mut sorted: Vec<(&str, usize)> = publics.iter().map(|(n, o)| (n.as_str(), *o)).collect();
    sorted.sort_by_key(|&(_, o)| o);
    for i in 0..sorted.len() {
        let start = sorted[i].1;
        let end = sorted.get(i + 1).map(|&(_, o)| o).unwrap_or(seg_len);
        let sz = end.saturating_sub(start);
        if sz > 0 {
            out.push((sz, sorted[i].0.to_string()));
        }
    }
}

fn record_section_contributors(
    publics: &[(String, usize)],
    seg_len: usize,
    section: &'static str,
    out: &mut Vec<(usize, &'static str, String)>,
) {
    if publics.is_empty() {
        return;
    }
    let mut sorted: Vec<(&str, usize)> = publics.iter().map(|(n, o)| (n.as_str(), *o)).collect();
    sorted.sort_by_key(|&(_, o)| o);
    for i in 0..sorted.len() {
        let start = sorted[i].1;
        let end = sorted.get(i + 1).map(|&(_, o)| o).unwrap_or(seg_len);
        let sz = end.saturating_sub(start);
        if sz > 0 {
            out.push((sz, section, sorted[i].0.to_string()));
        }
    }
}

fn patch_code_seg_word(
    placed_code: &mut [PlacedCode],
    symtab: &BTreeMap<String, SymEntry>,
    sym: &str,
    para_val: u16,
    mz_relocs: &mut Vec<(u16, u16)>,
) -> Result<(), LinkError> {
    let Some(SymEntry {
        loc: SymbolLoc::Code { para, offset },
        ..
    }) = symtab.get(sym)
    else {
        return Err(LinkError::new(
            58,
            format!("missing runtime init patch symbol '{sym}'"),
        ));
    };
    let seg = placed_code
        .iter_mut()
        .find(|s| s.para == *para)
        .ok_or_else(|| {
            LinkError::new(
                50,
                format!("internal error: missing CODE segment for '{sym}'"),
            )
        })?;
    let at = *offset as usize;
    if at + 2 > seg.data.len() {
        return Err(LinkError::new(
            50,
            format!("internal error: '{sym}' patch offset {at} out of bounds"),
        ));
    }
    write_u16(&mut seg.data, at, para_val);
    mz_relocs.push((*offset, *para));
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn apply_reloc(
    buf: &mut [u8],
    loc_para: u16,
    fixup: Fixup<'_>,
    dgroup_para: u16,
    fw_dgroup_seg: Option<u16>,
    symtab: &BTreeMap<String, SymEntry>,
    thunk_offsets: &BTreeMap<String, u16>,
    mz_relocs: &mut Vec<(u16, u16)>,
    relaxed_calls: &mut usize,
    missing: &mut Vec<(String, String)>,
) -> Result<(), LinkError> {
    let Fixup {
        source: source_name,
        rel,
        at,
        direct,
    } = fixup;
    let Some(entry) = symtab.get(&rel.symbol) else {
        missing.push((rel.symbol.clone(), source_name.into()));
        return Ok(());
    };
    let loc = entry.loc;
    let def_src = &entry.source_name;
    match rel.kind {
        RelocKind::Far32 => match loc {
            SymbolLoc::Code { para, offset } => {
                if direct && para == loc_para && buf[at - 1] == 0x9a {
                    // Same-segment CALL FAR (9A off seg) -> reloc-free NOP; PUSH CS; CALL rel16
                    // (90 0E E8 rel16). Preserves exact RETF frame [SP+0]=at+4, [SP+2]=CS,
                    // 0 flags/regs modified, eliminates 4-byte MZ/COM relocation entry.
                    buf[at - 1] = 0x90;
                    buf[at] = 0x0e;
                    buf[at + 1] = 0xe8;
                    let rel16 = offset.wrapping_sub((at + 4) as u16);
                    write_u16(buf, at + 2, rel16);
                    *relaxed_calls += 1;
                } else {
                    let final_off = offset.wrapping_add(rel.addend as u16);
                    write_u16(buf, at, final_off);
                    write_u16(buf, at + 2, para);
                    mz_relocs.push(((at + 2) as u16, loc_para));
                }
            }
            SymbolLoc::Dgroup { offset } => {
                let final_off = offset.wrapping_add(rel.addend as u16);
                write_u16(buf, at, final_off);
                if let Some(fixed_seg) = fw_dgroup_seg {
                    write_u16(buf, at + 2, fixed_seg);
                } else {
                    write_u16(buf, at + 2, dgroup_para);
                    mz_relocs.push(((at + 2) as u16, loc_para));
                }
            }
        },
        RelocKind::Near16 => match loc {
            SymbolLoc::Dgroup { offset } => {
                let final_off = offset.wrapping_add(rel.addend as u16);
                write_u16(buf, at, final_off);
            }
            SymbolLoc::Code { .. } => {
                return Err(LinkError::new(
                    55,
                    format!(
                        "{source_name}: Near16 relocation references CODE symbol '{}' (defined in '{def_src}'); use Thunk16 for function pointers, CodeOff16 for raw code offsets, or Far32 for calls",
                        rel.symbol
                    ),
                ));
            }
        },
        RelocKind::CodeOff16 => match loc {
            SymbolLoc::Code { offset, .. } => {
                let final_off = offset.wrapping_add(rel.addend as u16);
                write_u16(buf, at, final_off);
            }
            SymbolLoc::Dgroup { .. } => {
                return Err(LinkError::new(
                    55,
                    format!(
                        "{source_name}: CodeOff16 relocation references DGROUP symbol '{}' (defined in '{def_src}'); use Near16 for data offsets",
                        rel.symbol
                    ),
                ));
            }
        },
        RelocKind::Thunk16 => {
            if rel.addend != 0 {
                return Err(LinkError::new(
                    55,
                    format!(
                        "{source_name}: Thunk16 relocation for '{}' cannot have non-zero addend ({})",
                        rel.symbol, rel.addend
                    ),
                ));
            }
            if let Some(&thunk_ofs) = thunk_offsets.get(&rel.symbol) {
                write_u16(buf, at, thunk_ofs);
            }
        }
        RelocKind::Seg16 => {
            if rel.addend != 0 {
                return Err(LinkError::new(
                    55,
                    format!(
                        "{source_name}: Seg16 relocation for '{}' cannot have non-zero addend ({})",
                        rel.symbol, rel.addend
                    ),
                ));
            }
            match loc {
                SymbolLoc::Code { para, .. } => {
                    write_u16(buf, at, para);
                    mz_relocs.push((at as u16, loc_para));
                }
                SymbolLoc::Dgroup { .. } => {
                    if let Some(fixed_seg) = fw_dgroup_seg {
                        write_u16(buf, at, fixed_seg);
                    } else {
                        write_u16(buf, at, dgroup_para);
                        mz_relocs.push((at as u16, loc_para));
                    }
                }
            }
        }
    }
    Ok(())
}

fn emit_mz(
    payload: &[u8],
    dgroup_para: u16,
    dgroup_file_paras: usize,
    dgroup_total_paras: usize,
    stack_top: u16,
    entry: (u16, u16),
    mz_relocs: &[(u16, u16)],
) -> Result<Vec<u8>, LinkError> {
    let reloc_count = u16::try_from(mz_relocs.len()).map_err(|_| {
        LinkError::new(
            53,
            format!("MZ relocation count ({}) exceeds 65535", mz_relocs.len()),
        )
    })?;
    let hdr_bytes_raw = 28 + mz_relocs.len() * 4;
    let hdr_paras_usize = hdr_bytes_raw.div_ceil(16);
    let hdr_paras = u16::try_from(hdr_paras_usize)
        .map_err(|_| LinkError::new(53, "MZ header exceeds 65535 paragraphs"))?;
    let total_bytes = hdr_paras_usize * 16 + payload.len();
    let pages = total_bytes.div_ceil(512);
    let last_page_bytes = (total_bytes % 512) as u16;
    let extra_paras = dgroup_total_paras.saturating_sub(dgroup_file_paras) as u16;

    let mut out = vec![0u8; hdr_paras_usize * 16];
    write_u16(&mut out, 0, 0x5A4D); // "MZ"
    write_u16(&mut out, 2, last_page_bytes);
    write_u16(&mut out, 4, pages as u16);
    write_u16(&mut out, 6, reloc_count);
    write_u16(&mut out, 8, hdr_paras);
    write_u16(&mut out, 10, extra_paras); // minalloc -> full 64 KiB DGROUP
    write_u16(&mut out, 12, extra_paras); // maxalloc -> keep rest of conventional RAM free
    write_u16(&mut out, 14, dgroup_para); // SS
    write_u16(&mut out, 16, stack_top); // SP
    write_u16(&mut out, 20, entry.1); // IP
    write_u16(&mut out, 22, entry.0); // CS
    write_u16(&mut out, 24, 28); // reloc table offset
    for (i, &(ofs, seg)) in mz_relocs.iter().enumerate() {
        write_u16(&mut out, 28 + i * 4, ofs);
        write_u16(&mut out, 28 + i * 4 + 2, seg);
    }
    out.extend_from_slice(payload);
    Ok(out)
}

/// Emits a flat self-relocating DOS `.COM` file (`ORG 0x100`) that sets up the exact same
/// `DGROUP` (`SS = DS`, `SP = stack_top`), `PSP` (`DS = ES = PSP` on `_start` entry), and
/// relocated `Far32`/`Seg16` segments as the MZ loader. Pure 8086 instructions.
fn emit_com(
    payload: &[u8],
    dgroup_para: u16,
    dgroup_total_paras: usize,
    stack_top: u16,
    entry: (u16, u16),
    mz_relocs: &[(u16, u16)],
) -> Result<Vec<u8>, LinkError> {
    let reloc_count = u16::try_from(mz_relocs.len())
        .map_err(|_| LinkError::new(53, "COM relocation count exceeds 65535"))?;

    // Build pure-8086 bootstrap stub with symbolic branch targets.
    let mut s = Segment::default();
    s.emit(&[0xfc]); // cld
    // Shrink PSP memory block to (payload_para_offset + dgroup_para + 0x1000) paragraphs.
    s.emit(&[0xbb]);
    let needed_paras_imm = s.bytes.len();
    s.word(0);
    s.emit(&[0xb4, 0x4a, 0xcd, 0x21]); // mov ah, 4Ah; int 21h
    s.branch(0x73, "mem_ok"); // jnc mem_ok
    s.emit(&[0xb8, 0x08, 0x4c, 0xcd, 0x21]); // mov ax, 4C08h; int 21h
    s.label("mem_ok");
    // DX = CS + payload_para_offset (= base_seg, equivalent to MZ LOAD_SEG)
    s.emit(&[0x8c, 0xca, 0x81, 0xc2]); // mov dx, cs; add dx, imm16
    let payload_para_imm = s.bytes.len();
    s.word(0);
    // Relocate table at DS:reloc_table_off (DS = CS = PSP)
    s.emit(&[0xbe]); // mov si, imm16
    let reloc_off_imm = s.bytes.len();
    s.word(0);
    s.emit(&[0xb9]); // mov cx, reloc_count
    s.word(reloc_count);
    s.emit(&[0x09, 0xc9]); // or cx, cx
    s.branch(0x74, "reloc_done"); // jz reloc_done
    s.label("reloc_loop");
    s.emit(&[
        0xad, // lodsw           ; AX = off
        0x89, 0xc3, // mov bx, ax      ; BX = off
        0xad, // lodsw           ; AX = seg
        0x01, 0xd0, // add ax, dx      ; AX = base_seg + seg
        0x8e, 0xc0, // mov es, ax      ; ES = base_seg + seg
        0x26, 0x01, 0x17, // add es:[bx], dx ; relocate segment word
        0x49, // dec cx
    ]);
    s.branch(0x75, "reloc_loop"); // jnz reloc_loop
    s.label("reloc_done");
    // Switch SS:SP to DGROUP, push far entry (base_seg + entry.0):entry.1, DS=ES=PSP, RETF.
    s.emit(&[0x89, 0xd0, 0x05]); // mov ax, dx; add ax, dgroup_para
    s.word(dgroup_para);
    s.emit(&[0xfa, 0x8e, 0xd0, 0xbc]); // cli; mov ss, ax; mov sp, stack_top
    s.word(stack_top);
    s.emit(&[0xfb]); // sti
    s.emit(&[0x89, 0xd0, 0x05]); // mov ax, dx; add ax, entry_para
    s.word(entry.0);
    s.emit(&[0x50, 0xb8]); // push ax; mov ax, entry_off
    s.word(entry.1);
    s.emit(&[0x50, 0x8c, 0xc8, 0x8e, 0xd8, 0x8e, 0xc0, 0xcb]); // push ax; mov ax,cs; mov ds,ax; mov es,ax; retf

    let mut stub = s
        .resolve()
        .map_err(|e| LinkError::new(50, format!("internal COM stub error: {e}")))?;

    let reloc_table_off = 0x0100usize + stub.len();
    let header_raw = stub.len() + mz_relocs.len() * 4;
    let header_padded = align_up(header_raw, 16);
    let total_bytes = header_padded + payload.len();
    if total_bytes > MAX_COM_BYTES {
        return Err(LinkError::new(
            53,
            format!(
                "COM output ({total_bytes} bytes) exceeds {MAX_COM_BYTES}-byte DOS .COM limit (relink as MZ .EXE without --com)"
            ),
        ));
    }

    let payload_para_offset = (0x0100 + header_padded) / 16;
    // Keep at least 0x1000 paragraphs so INT 21h/4Ah never shrinks below active PSP:FFFE COM stack.
    let needed_paras =
        (payload_para_offset + dgroup_para as usize + dgroup_total_paras).max(0x1000);
    let needed_paras_u16 = u16::try_from(needed_paras)
        .map_err(|_| LinkError::new(53, "COM memory footprint exceeds 1 MiB"))?;

    write_u16(&mut stub, needed_paras_imm, needed_paras_u16);
    write_u16(&mut stub, payload_para_imm, payload_para_offset as u16);
    write_u16(&mut stub, reloc_off_imm, reloc_table_off as u16);

    let mut out = Vec::with_capacity(total_bytes);
    out.extend_from_slice(&stub);
    for &(ofs, seg) in mz_relocs {
        out.extend_from_slice(&ofs.to_le_bytes());
        out.extend_from_slice(&seg.to_le_bytes());
    }
    out.resize(header_padded, 0);
    out.extend_from_slice(payload);
    Ok(out)
}

fn insert_public(
    symtab: &mut BTreeMap<String, SymEntry>,
    name: &str,
    loc: SymbolLoc,
    source_name: &str,
    is_weak: bool,
) -> Result<(), LinkError> {
    if let Some(prev) = symtab.get(name) {
        match (prev.is_weak, is_weak) {
            (false, false) => {
                return Err(LinkError::new(
                    54,
                    format!(
                        "duplicate public symbol '{name}' (defined in '{}' and '{source_name}')",
                        prev.source_name
                    ),
                ));
            }
            (false, true) => {
                // Existing strong definition wins over incoming weak definition.
                return Ok(());
            }
            (true, true) => {
                // First weak/COMDAT definition wins (deduplicated).
                return Ok(());
            }
            (true, false) => {
                // Incoming strong definition overrides previous weak definition.
            }
        }
    }
    symtab.insert(
        name.into(),
        SymEntry {
            loc,
            source_name: source_name.into(),
            is_weak,
        },
    );
    Ok(())
}

fn format_undefined_error(missing: &[(String, String)]) -> LinkError {
    let mut by_sym: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for (sym, src) in missing {
        by_sym.entry(sym.as_str()).or_default().insert(src.as_str());
    }
    let details: Vec<String> = by_sym
        .into_iter()
        .map(|(sym, srcs)| {
            let list: Vec<&str> = srcs.into_iter().collect();
            format!("'{sym}' (referenced by {})", list.join(", "))
        })
        .collect();
    LinkError::new(56, format!("undefined symbol(s): {}", details.join("; ")))
}

fn align_up(v: usize, align: usize) -> usize {
    let rem = v % align;
    if rem == 0 { v } else { v + (align - rem) }
}

fn write_u16(buf: &mut [u8], at: usize, val: u16) {
    buf[at..at + 2].copy_from_slice(&val.to_le_bytes());
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host_omf::{Object, RelocKind};

    fn parse(bytes: &[u8], name: &str) -> ParsedObject {
        host_omf::decode(bytes, name).expect("decode test OMF")
    }

    #[test]
    fn extended_mz_links_compact_dgroup_rodata_data_bss_thunks_and_over_180k_code() {
        // 5 x 48 KiB code pads (= 240 KiB > legacy 180 KiB limit) + main + callee objects.
        let mut objects = Vec::new();
        for i in 0..5 {
            let mut pad = Object::new(format!("pad{i}"));
            pad.code.emit(&vec![0x90; 48 * 1024]);
            objects.push(parse(&pad.finish().unwrap(), &format!("pad{i}.obj")));
        }

        let mut callee = Object::new("callee");
        callee.code.public("target_fn");
        callee.code.emit(&[0xb8, 0x2a, 0x00, 0xcb]); // mov ax, 42; retf
        let msg_ofs = callee.rodata.define("MSG", 2, b"HI!");
        assert_eq!(msg_ofs, 0);
        callee.data.define("COUNTER", 2, &0x55AAu16.to_le_bytes());
        callee.bss.define("ZERO_BUF", 2, 256);
        objects.push(parse(&callee.finish().unwrap(), "callee.obj"));

        let mut entry = Object::new("entry");
        entry.code.public("_start");
        entry.code.mov_reg_near(0, "MSG", 1); // Near16 with addend +1
        entry.code.mov_reg_near(3, "ZERO_BUF", 0);
        entry.code.mov_reg_thunk(0, "target_fn");
        entry.code.mov_reg_code_off(1, "target_fn", 2); // CodeOff16 with addend +2
        entry.code.far_call(SYM_CALL_INDIRECT);
        entry.code.emit(&[0xcb]);
        // Vtable in RODATA containing Thunk16 + Near16.
        let vt = entry.rodata.define("VTABLE", 2, &[0; 4]);
        entry.rodata.reloc(vt, RelocKind::Thunk16, "target_fn", 0);
        entry.rodata.reloc(vt + 2, RelocKind::Near16, "COUNTER", 0);
        objects.push(parse(&entry.finish().unwrap(), "entry.obj"));

        let (mz, stats) =
            link_objects(&objects, &LinkOptions::default()).expect("link >180 KiB extended MZ");
        assert!(stats.extended);
        assert!(stats.code_bytes > 240 * 1024);
        assert_eq!(stats.thunk_count, 1);
        assert_eq!(stats.dgroup_data_base, DGROUP_COMPACT_DATA_BASE); // 0x0500!
        assert_eq!(&mz[..2], b"MZ");

        let w = |i: usize| u16::from_le_bytes([mz[i], mz[i + 1]]);
        let reloc_cnt = w(6) as usize;
        let hdr_bytes = w(8) as usize * 16;
        let minalloc = w(10);
        let maxalloc = w(12);
        let ss = w(14) as usize;
        let sp = w(16);
        assert_eq!(minalloc, maxalloc);
        assert_eq!(sp, DGROUP_DEFAULT_STACK_TOP);
        assert!(reloc_cnt >= 3);

        // Verify THUNK segment layout right before DGROUP.
        let thunk_base = hdr_bytes + (ss - 1) * 16;
        assert_eq!(
            &mz[thunk_base..thunk_base + 6],
            &[0xff, 0xe0, 0x8c, 0xc8, 0xcb, 0x90]
        );
        assert_eq!(mz[thunk_base + 6], 0xea);

        // Verify DGROUP stack_top at 0x04DC and control block at 0x04E0.
        let dg = hdr_bytes + ss * 16;
        assert_eq!(
            u16::from_le_bytes([mz[dg + 0x04dc], mz[dg + 0x04dd]]),
            DGROUP_DEFAULT_STACK_TOP
        );
        assert_eq!(
            &mz[dg + DGROUP_CTRL_OFFSET..dg + DGROUP_CTRL_OFFSET + 8],
            DGROUP_CTRL_MAGIC
        );
        let data_end = u16::from_le_bytes([mz[dg + 0x04e8], mz[dg + 0x04e9]]) as usize;
        let bss_end = u16::from_le_bytes([mz[dg + 0x04ea], mz[dg + 0x04eb]]) as usize;
        let ctrl_flags = u16::from_le_bytes([mz[dg + 0x04ee], mz[dg + 0x04ef]]);
        assert_eq!(
            ctrl_flags & CTRL_FLAG_NO_LEGACY_LITERALS,
            CTRL_FLAG_NO_LEGACY_LITERALS
        );
        assert_eq!(bss_end - data_end, 256);

        // Verify RODATA & DATA bytes landed compactly at 0x0500+!
        assert_eq!(&mz[dg + 0x0500..dg + 0x0503], b"HI!");
        // VTABLE (aligned to 2 after 3-byte "HI!" -> offset 0x0504):
        assert_eq!(u16::from_le_bytes([mz[dg + 0x0504], mz[dg + 0x0505]]), 6);
        assert_eq!(
            u16::from_le_bytes([mz[dg + 0x0506], mz[dg + 0x0507]]),
            0x0508
        );
        assert_eq!(
            u16::from_le_bytes([mz[dg + 0x0508], mz[dg + 0x0509]]),
            0x55AA
        );
    }

    #[test]
    fn legacy_literal_reference_preserves_0x1000_dgroup_base() {
        let rt = parse(&crate::runtime::object().unwrap(), "RT.OBJ");
        let mut app = Object::new("uses_lit");
        app.code.public("main16");
        app.code.far_call("rust16_literal");
        app.code.emit(&[0x31, 0xc0, 0xcb]);
        app.rodata.define("EXTRA", 2, b"ABCD");
        let (mz, stats) = link_objects(
            &[rt, parse(&app.finish().unwrap(), "lit.obj")],
            &LinkOptions::default(),
        )
        .expect("link with rust16_literal");
        assert_eq!(stats.dgroup_data_base, DGROUP_DATA_BASE);
        let hdr_bytes = u16::from_le_bytes([mz[8], mz[9]]) as usize * 16;
        let ss = u16::from_le_bytes([mz[14], mz[15]]) as usize;
        let dg = hdr_bytes + ss * 16;
        let ctrl_flags = u16::from_le_bytes([mz[dg + 0x04ee], mz[dg + 0x04ef]]);
        assert_eq!(ctrl_flags & CTRL_FLAG_NO_LEGACY_LITERALS, 0);
        assert_eq!(&mz[dg + 0x1000..dg + 0x1004], b"ABCD");
    }

    #[test]
    fn weak_comdat_override_gc_and_rodata_dedup() {
        // Object 1: weak default OOM + shared RODATA string
        let mut o1 = Object::new("defaults");
        o1.code.public("oom_handler");
        o1.mark_weak("oom_handler");
        o1.code.emit(&[0xb8, 1, 0, 0xcb]); // returns 1
        o1.rodata.define("STR_A", 2, b"SHARED_CONSTANT_STRING!");
        o1.rodata.define("WEAK_DUP", 2, &[0x11, 0x22]);
        o1.mark_weak("WEAK_DUP");

        // Object 2: strong override of oom_handler + duplicate weak + identical RODATA string!
        let mut o2 = Object::new("app");
        o2.code.public("_start");
        o2.code.far_call("oom_handler");
        o2.code.mov_reg_near(0, "STR_A", 0);
        o2.code.mov_reg_near(3, "STR_B", 0);
        o2.code.emit(&[0xcb]);
        o2.code.public("oom_handler"); // STRONG override!
        o2.code.emit(&[0xb8, 99, 0, 0xcb]); // returns 99
        o2.rodata.define("STR_B", 2, b"SHARED_CONSTANT_STRING!");
        o2.rodata.define("WEAK_DUP", 2, &[0x33, 0x44]);
        o2.mark_weak("WEAK_DUP");

        // Object 3: completely unreachable library object (should be dropped by --gc!)
        let mut o3 = Object::new("dead_lib");
        o3.code.public("never_called");
        o3.code.emit(&vec![0x90; 4096]);
        o3.rodata.define("DEAD_STR", 2, &vec![0xaa; 512]);

        let objs = [
            parse(&o1.finish().unwrap(), "defaults.obj"),
            parse(&o2.finish().unwrap(), "app.obj"),
            parse(&o3.finish().unwrap(), "dead_lib.obj"),
        ];

        let opts = LinkOptions {
            gc: true,
            ..Default::default()
        };
        let (mz, stats) = link_objects(&objs, &opts).expect("link with weak + gc + dedup");
        assert_eq!(stats.gc_dropped_objects, 1);
        assert!(stats.code_bytes < 4096); // dead_lib dropped!
        // STR_B deduplicated against STR_A (23 bytes) + WEAK_DUP shadowed (2 bytes) = 25 B saved!
        assert!(
            stats.rodata_dedup_saved >= 23,
            "expected dedup savings, got {}",
            stats.rodata_dedup_saved
        );
        assert_eq!(stats.rodata_bytes, 23 + 1 + 2); // 23B string + 1B align + 2B WEAK_DUP (not 46B+!)

        // Verify `_start` relaxed the same-segment call to STRONG `oom_handler` (returning 99 = 0x63)
        // into `90 0E E8 rel16` (0 MZ relocs!), and loaded identical DGROUP offset for STR_A and STR_B!
        assert_eq!(stats.relaxed_calls, 1);
        assert_eq!(stats.reloc_count, 0);
        let hdr_bytes = u16::from_le_bytes([mz[8], mz[9]]) as usize * 16;
        let entry_ip = u16::from_le_bytes([mz[20], mz[21]]) as usize;
        let entry_cs = u16::from_le_bytes([mz[22], mz[23]]) as usize;
        let entry_at = hdr_bytes + entry_cs * 16 + entry_ip;
        // _start: relaxed call (5B: 90 0E E8 lo hi), mov ax, STR_A (3B), mov bx, STR_B (3B)
        assert_eq!(&mz[entry_at..entry_at + 3], &[0x90, 0x0e, 0xe8]);
        let rel16 = i16::from_le_bytes([mz[entry_at + 3], mz[entry_at + 4]]);
        let target_ip = (entry_ip as u16).wrapping_add(5).wrapping_add(rel16 as u16) as usize;
        let target_at = hdr_bytes + entry_cs * 16 + target_ip;
        assert_eq!(&mz[target_at..target_at + 4], &[0xb8, 99, 0, 0xcb]);
        let str_a_off = u16::from_le_bytes([mz[entry_at + 6], mz[entry_at + 7]]);
        let str_b_off = u16::from_le_bytes([mz[entry_at + 9], mz[entry_at + 10]]);
        assert_eq!(
            str_a_off, str_b_off,
            "deduplicated RODATA strings should share offset"
        );
    }

    #[test]
    fn cross_cgu_packing_relaxes_calls_in_same_segment_and_keeps_far_calls_across_segments() {
        let rt = parse(&crate::runtime::object().unwrap(), "RT.OBJ");
        let mut cgu0 = Object::new("cgu0");
        cgu0.code.public("main16");
        cgu0.code.far_call("helper_same_seg");
        cgu0.code.far_call("helper_far_seg");
        cgu0.code.far_call("rust16_ds");
        cgu0.code.emit(&[0xcb]);

        let mut cgu1 = Object::new("cgu1");
        cgu1.code.public("helper_same_seg");
        cgu1.code.emit(&[0xb8, 1, 0, 0xcb]);

        let mut pad = Object::new("pad");
        pad.code.emit(&vec![0x90; 64_500]);

        let mut cgu2 = Object::new("cgu2");
        cgu2.code.public("helper_far_seg");
        cgu2.code.emit(&[0xb8, 2, 0, 0xcb]);

        let objs = [
            rt,
            parse(&cgu0.finish().unwrap(), "cgu0.obj"),
            parse(&cgu1.finish().unwrap(), "cgu1.obj"),
            parse(&pad.finish().unwrap(), "pad.obj"),
            parse(&cgu2.finish().unwrap(), "cgu2.obj"),
        ];
        let (_mz, stats) = link_objects(&objs, &LinkOptions::default()).expect("link cross-cgu");
        // RT.OBJ + cgu0 + cgu1 pack into Group 0 (same CS=0):
        //   RT._start -> main16 (relaxed)
        //   main16 -> helper_same_seg (relaxed)
        //   main16 -> rust16_ds (relaxed)
        //   RT.literals -> rust16_abort (relaxed!)
        // While main16 -> helper_far_seg crosses into Group 1 (stays CALL FAR with 1 MZ reloc)!
        assert_eq!(stats.code_segments, 2);
        assert!(
            stats.relaxed_calls >= 3,
            "expected >=3 relaxed calls, got {}",
            stats.relaxed_calls
        );
        assert_eq!(
            stats.reloc_count, 1,
            "only cross-segment call to helper_far_seg should need MZ reloc"
        );
        assert!(!stats.top_code.is_empty());
        assert!(stats.format_top().contains("link16 top CODE:"));
    }

    #[test]
    fn com_output_builds_and_enforces_65024_limit() {
        let rt = parse(&crate::runtime::object().unwrap(), "RT.OBJ");
        let mut app = Object::new("tiny");
        app.code.public("main16");
        app.code.emit(&[0x31, 0xc0, 0xcb]); // xor ax,ax; retf
        app.rodata.define("GREET", 1, b"OK");
        let app_obj = parse(&app.finish().unwrap(), "tiny.obj");

        let opts = LinkOptions {
            format: OutputFormat::Com,
            ..Default::default()
        };
        let (com, stats) = link_objects(&[rt.clone(), app_obj], &opts).expect("link --com");
        assert!(com.len() <= MAX_COM_BYTES);
        assert_eq!(com[0], 0xfc); // starts with CLD in COM stub
        assert_eq!(stats.rodata_bytes, 2);
        assert_eq!(stats.dgroup_data_base, DGROUP_COMPACT_DATA_BASE);

        // Exceeding 65,024 bytes (0xFE00, leaving >=256 B initial DOS COM stack) must fail with code 53.
        let mut big1 = Object::new("big1");
        big1.code.public("main16");
        big1.code.emit(&vec![0x90; 40_000]);
        let mut big2 = Object::new("big2");
        big2.code.emit(&vec![0x90; 25_000]);
        let err = link_objects(
            &[
                rt,
                parse(&big1.finish().unwrap(), "big1.obj"),
                parse(&big2.finish().unwrap(), "big2.obj"),
            ],
            &opts,
        )
        .unwrap_err();
        assert_eq!(err.code, 53);
        assert!(err.message.contains("65024"));
    }

    #[test]
    fn linker_diagnostics_name_missing_and_duplicate_symbols_and_dgroup_overflow() {
        // 1. Undefined symbol names exact symbol + referencing object.
        let mut u = Object::new("caller");
        u.code.public("_start");
        u.code.far_call("missing_helper_xyz");
        u.code.emit(&[0xcb]);
        let err = link_objects(
            &[parse(&u.finish().unwrap(), "caller.obj")],
            &LinkOptions::default(),
        )
        .unwrap_err();
        assert_eq!(err.code, 56);
        assert!(err.message.contains("missing_helper_xyz"));
        assert!(err.message.contains("caller.obj"));

        // 2. Duplicate strong symbol names exact symbol + both objects.
        let mut d1 = Object::new("a");
        d1.code.public("_start");
        d1.code.public("dup_sym");
        d1.code.emit(&[0xcb]);
        let mut d2 = Object::new("b");
        d2.code.public("dup_sym");
        d2.code.emit(&[0xcb]);
        let err = link_objects(
            &[
                parse(&d1.finish().unwrap(), "first.obj"),
                parse(&d2.finish().unwrap(), "second.obj"),
            ],
            &LinkOptions::default(),
        )
        .unwrap_err();
        assert_eq!(err.code, 54);
        assert!(err.message.contains("dup_sym"));
        assert!(err.message.contains("first.obj"));
        assert!(err.message.contains("second.obj"));

        // 3. DGROUP overflow fails cleanly with code 53 and lists top symbol contributor.
        let mut ov = Object::new("ov");
        ov.code.public("_start");
        ov.code.emit(&[0xcb]);
        ov.bss.define("HUGE_TABLE", 2, 62_000);
        let err = link_objects(
            &[parse(&ov.finish().unwrap(), "ov.obj")],
            &LinkOptions::default(),
        )
        .unwrap_err();
        assert_eq!(err.code, 53);
        assert!(err.message.contains("DGROUP overflow"));
        assert!(err.message.contains("HUGE_TABLE"));
    }

    #[test]
    fn over_aligned_rodata_data_and_bss_preserve_exact_alignment() {
        // Object 1 has odd/small RODATA, DATA, BSS forcing non-16-byte section tails.
        let mut o1 = Object::new("odd_prefix");
        o1.code.public("_start");
        o1.code.mov_reg_near(0, "RO_ALIGN16", 0);
        o1.code.mov_reg_near(1, "RO_ALIGN64", 0);
        o1.code.mov_reg_near(2, "DATA_ALIGN32", 0);
        o1.code.mov_reg_near(3, "BSS_ALIGN64", 0);
        o1.code.mov_reg_near(6, "BSS_ALIGN512", 0);
        o1.code.emit(&[0xcb]);
        o1.rodata.define("SMALL_RO", 1, b"abc"); // 3 bytes -> ends at 0x0503
        o1.data.define("SMALL_DATA", 1, &[1, 2, 3, 4, 5]); // 5 bytes
        o1.bss.define("SMALL_BSS", 1, 7); // 7 bytes

        // Object 2 has over-aligned RODATA (16 & 64), DATA (32), and BSS (64 & 512).
        let mut o2 = Object::new("aligned_statics");
        o2.rodata.define("RO_TINY", 1, &[0xaa]);
        o2.rodata.define("RO_ALIGN16", 16, &[0x11; 16]);
        o2.rodata.define("RO_ALIGN64", 64, &[0x22; 16]);
        o2.data.define("DATA_TINY", 1, &[0xbb]);
        o2.data.define("DATA_ALIGN32", 32, &[0x33; 8]);
        o2.bss.define("BSS_TINY", 1, 3);
        o2.bss.define("BSS_ALIGN64", 64, 16);
        o2.bss.define("BSS_ALIGN512", 512, 16);

        let p1 = parse(&o1.finish().unwrap(), "o1.obj");
        let p2 = parse(&o2.finish().unwrap(), "o2.obj");
        assert_eq!(p2.segments[1].align, 64);
        assert_eq!(p2.segments[2].align, 32);
        assert_eq!(p2.segments[3].align, 512);

        let (mz, _stats) = link_objects(&[p1, p2], &LinkOptions::default()).expect("link aligned");
        let hdr_bytes = u16::from_le_bytes([mz[8], mz[9]]) as usize * 16;
        let entry_ip = u16::from_le_bytes([mz[20], mz[21]]) as usize;
        let entry_cs = u16::from_le_bytes([mz[22], mz[23]]) as usize;
        let at = hdr_bytes + entry_cs * 16 + entry_ip;

        // Read resolved Near16 immediates from the five `mov r16, imm16` instructions!
        let ro16 = u16::from_le_bytes([mz[at + 1], mz[at + 2]]);
        let ro64 = u16::from_le_bytes([mz[at + 4], mz[at + 5]]);
        let data32 = u16::from_le_bytes([mz[at + 7], mz[at + 8]]);
        let bss64 = u16::from_le_bytes([mz[at + 10], mz[at + 11]]);
        let bss512 = u16::from_le_bytes([mz[at + 13], mz[at + 14]]);

        assert_eq!(
            ro16 % 16,
            0,
            "RO_ALIGN16 offset 0x{ro16:04x} not 16-byte aligned"
        );
        assert_eq!(
            ro64 % 64,
            0,
            "RO_ALIGN64 offset 0x{ro64:04x} not 64-byte aligned"
        );
        assert_eq!(
            data32 % 32,
            0,
            "DATA_ALIGN32 offset 0x{data32:04x} not 32-byte aligned"
        );
        assert_eq!(
            bss64 % 64,
            0,
            "BSS_ALIGN64 offset 0x{bss64:04x} not 64-byte aligned"
        );
        assert_eq!(
            bss512 % 512,
            0,
            "BSS_ALIGN512 offset 0x{bss512:04x} not 512-byte aligned"
        );

        // Verify bytes actually sit at those aligned offsets in DGROUP.
        let ss = u16::from_le_bytes([mz[14], mz[15]]) as usize;
        let dg = hdr_bytes + ss * 16;
        assert_eq!(
            &mz[dg + ro16 as usize..dg + ro16 as usize + 16],
            &[0x11; 16]
        );
        assert_eq!(
            &mz[dg + ro64 as usize..dg + ro64 as usize + 16],
            &[0x22; 16]
        );
        assert_eq!(
            &mz[dg + data32 as usize..dg + data32 as usize + 8],
            &[0x33; 8]
        );
    }

    fn find_dosbox_x() -> Option<std::path::PathBuf> {
        let mut candidates = Vec::new();
        if let Ok(p) = std::env::var("DOSBOX_X") {
            candidates.push(std::path::PathBuf::from(p));
        }
        if let Ok(local) = std::env::var("LOCALAPPDATA") {
            candidates.push(
                std::path::PathBuf::from(local)
                    .join("Programs\\DOSBox-X\\bin\\x64\\Release SDL2\\dosbox-x.exe"),
            );
        }
        candidates.into_iter().find(|p| p.is_file())
    }

    #[test]
    fn live_8086_dosbox_verifies_extended_mz_and_com_dgroup_thunk_and_rt_hooks() {
        let Some(dosbox) = find_dosbox_x() else {
            return; // DOSBox-X unavailable on this host
        };

        // Object 1: callee in its own CODE segment + RODATA + DATA + BSS.
        let mut callee = Object::new("callee");
        callee.code.public("callee_fn");
        callee
            .code
            .emit(&[0x55, 0x89, 0xe5, 0x8b, 0x46, 6, 0x05, 10, 0, 0x5d, 0xcb]);
        callee.rodata.define("MSG", 2, b"LINK16_8086_OK\r\n");
        callee.data.define("INIT_WORD", 2, &0x1234u16.to_le_bytes());
        callee.data.define("ODD_TAIL", 1, &[0x77]); // makes data_end odd -> tests odd BSS byte zeroing!
        callee.bss.define("ZERO_BLOCK", 2, 65);

        // Object 2: main16 exercising compact 0x0500 RODATA (confirming literals::init didn't clobber [0x0500]!),
        // DATA, BSS zeroing, Thunk16 + rust16_call_indirect, rust16_psp_seg, rust16_ds,
        // rust16_bss_end, rust16_stack_top, rust16_far_poke16/peek16/copy, rust16_int21,
        // and rust16_write_handle.
        let mut main = Object::new("main");
        main.code.public("main16");
        main.code.emit(&[0x55, 0x89, 0xe5, 0x83, 0xec, 24]);

        // 0. Check compact RODATA at 0x0500 wasn't overwritten by legacy literals::init!
        main.code.mov_reg_near(3, "MSG", 0);
        main.code.emit(&[0x81, 0xfb, 0x00, 0x05]); // cmp bx, 0x0500
        main.code.branch(0x75, "fail1");
        main.code.emit(&[0x81, 0x3f, b'L', b'I']); // cmp word ptr [bx], "LI"
        main.code.branch(0x75, "fail1");

        // 1. Check DATA INIT_WORD == 0x1234
        main.code.mov_reg_near(3, "INIT_WORD", 0);
        main.code.emit(&[0x81, 0x3f, 0x34, 0x12]);
        main.code.branch(0x75, "fail1");

        // 2. Check BSS ZERO_BLOCK[0] == 0 and ZERO_BLOCK[62] == 0
        main.code.mov_reg_near(3, "ZERO_BLOCK", 0);
        main.code.emit(&[0x83, 0x3f, 0x00]);
        main.code.branch(0x75, "fail2");
        main.code.emit(&[0x83, 0x7f, 62, 0x00]);
        main.code.branch(0x75, "fail2");

        // 3. Check Thunk16 indirect call: callee_fn(32) == 42 via rust16_call_indirect
        main.code.emit(&[0xb8, 32, 0, 0x50]);
        main.code.mov_reg_thunk(0, "callee_fn");
        main.code.far_call(SYM_CALL_INDIRECT);
        main.code.emit(&[0x83, 0xc4, 2, 0x3d, 42, 0]);
        main.code.branch(0x75, "fail3");

        // 4. Check rust16_psp_seg != 0, rust16_bss_end >= 0x0540, rust16_stack_top == 0xFFFE
        main.code.far_call("rust16_psp_seg");
        main.code.emit(&[0x09, 0xc0]);
        main.code.branch(0x74, "fail4");
        main.code.far_call("rust16_bss_end");
        main.code.emit(&[0x3d, 0x40, 0x05]); // cmp ax, 0x0540
        main.code.branch(0x72, "fail5");
        main.code.far_call("rust16_stack_top");
        main.code.emit(&[0x3d, 0xfe, 0xff]); // cmp ax, 0xFFFE
        main.code.branch(0x75, "fail5");

        // 5. Check rust16_ds, far_poke16, far_peek16, far_copy with Near16 addend +4
        main.code.far_call("rust16_ds");
        main.code.emit(&[0x89, 0x46, 0xea]);
        main.code.emit(&[0x50]);
        main.code.mov_reg_near(0, "ZERO_BLOCK", 0);
        main.code.emit(&[0x50, 0xb8, 0xef, 0xbe, 0x50]);
        main.code.far_call("rust16_far_poke16");
        main.code.emit(&[0x83, 0xc4, 6]);
        main.code.emit(&[0xff, 0x76, 0xea]);
        main.code.mov_reg_near(0, "ZERO_BLOCK", 0);
        main.code.emit(&[0x50]);
        main.code.far_call("rust16_far_peek16");
        main.code.emit(&[0x83, 0xc4, 4, 0x3d, 0xef, 0xbe]);
        main.code.branch(0x75, "fail6");
        // far_copy(ds, ZERO_BLOCK+4, ds, ZERO_BLOCK, 3) -> tests odd-length rep movsw + movsb!
        // First poke byte 0x5A at ZERO_BLOCK+2 so all 3 copied bytes (0xEF, 0xBE, 0x5A) are verified!
        main.code.emit(&[0xff, 0x76, 0xea]);
        main.code.mov_reg_near(0, "ZERO_BLOCK", 2);
        main.code.emit(&[0x50, 0xb8, 0x5a, 0, 0x50]);
        main.code.far_call("rust16_far_poke8");
        main.code.emit(&[0x83, 0xc4, 6]);
        main.code.emit(&[0xff, 0x76, 0xea]);
        main.code.mov_reg_near(0, "ZERO_BLOCK", 4);
        main.code.emit(&[0x50, 0xff, 0x76, 0xea]);
        main.code.mov_reg_near(0, "ZERO_BLOCK", 0);
        main.code.emit(&[0x50, 0xb8, 3, 0, 0x50]); // odd length = 3!
        main.code.far_call("rust16_far_copy");
        main.code.emit(&[0x83, 0xc4, 10]);
        main.code.mov_reg_near(3, "ZERO_BLOCK", 4);
        main.code.emit(&[0x81, 0x3f, 0xef, 0xbe]);
        main.code.branch(0x75, "fail7");
        main.code.emit(&[0x80, 0x7f, 2, 0x5a]); // cmp byte ptr [bx+2], 0x5A
        main.code.branch(0x75, "fail7");

        // 6. Check rust16_int21: Get DOS Version + invalid handle CF=1
        main.code.emit(&[
            0x1e, 0x07, 0x8d, 0x7e, 0xec, 0xb9, 10, 0, 0x31, 0xc0, 0xf3, 0xab, 0xc7, 0x46, 0xec,
            0x00, 0x30, 0x8d, 0x46, 0xec, 0x50,
        ]);
        main.code.far_call("rust16_int21");
        main.code.emit(&[0x83, 0xc4, 2, 0x80, 0x7e, 0xec, 2]);
        main.code.branch(0x72, "fail8");

        main.code.emit(&[
            0xc7, 0x46, 0xec, 0x00, 0x3e, 0xc7, 0x46, 0xee, 99, 0, 0x8d, 0x46, 0xec, 0x50,
        ]);
        main.code.far_call("rust16_int21");
        main.code.emit(&[0x83, 0xc4, 2, 0xf7, 0x46, 0xfe, 1, 0]);
        main.code.branch(0x74, "fail9");

        // 7. Write MSG to stdout via rust16_write_handle(1, MSG, 16)
        main.code.emit(&[0xb8, 1, 0, 0x50]);
        main.code.mov_reg_near(0, "MSG", 0);
        main.code.emit(&[0x50, 0xb8, 16, 0, 0x50]);
        main.code.far_call("rust16_write_handle");
        main.code.emit(&[0x83, 0xc4, 6, 0x3d, 16, 0]);
        main.code.branch(0x75, "fail10");

        // 8. Also test a near CALL (0xE8) relaxed through finish_mir!
        main.code.relative(0xe8, "near_helper");
        main.code.relative(0xe9, "ret");
        main.code.label("near_helper");
        main.code.emit(&[0xb8, 42, 0, 0xc3]); // mov ax, 42; ret (near!)

        for (lbl, code) in [
            ("fail1", 1u8),
            ("fail2", 2),
            ("fail3", 3),
            ("fail4", 4),
            ("fail5", 5),
            ("fail6", 6),
            ("fail7", 7),
            ("fail8", 8),
            ("fail9", 9),
            ("fail10", 10),
        ] {
            main.code.label(lbl);
            main.code.emit(&[0xb8, code, 0]);
            main.code.relative(0xe9, "ret");
        }
        main.code.label("ret");
        main.code.emit(&[0x89, 0xec, 0x5d, 0xcb]);

        let rt = parse(&crate::runtime::object().unwrap(), "RT.OBJ");
        let o_callee = parse(&callee.finish_mir().unwrap(), "callee.obj");
        let o_main = parse(&main.finish_mir().unwrap(), "main.obj");

        for (fmt, filename) in [
            (OutputFormat::MzExe, "TEST.EXE"),
            (OutputFormat::Com, "TEST.COM"),
        ] {
            let (bin, _) = link_objects(
                &[rt.clone(), o_callee.clone(), o_main.clone()],
                &LinkOptions {
                    format: fmt,
                    ..Default::default()
                },
            )
            .unwrap_or_else(|e| panic!("link {filename}: {e}"));

            let dir = std::env::temp_dir().join(format!(
                "rust16-dosbox-{}-{}",
                std::process::id(),
                filename
            ));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).unwrap();
            fs::write(dir.join(filename), &bin).unwrap();
            fs::write(
                dir.join("RUN.BAT"),
                format!(
                    "@echo off\r\n{filename} > OUT.TXT\r\nif errorlevel 43 goto bad\r\nif errorlevel 42 goto ok\r\n:bad\r\necho BAD>CODE.TXT\r\ngoto end\r\n:ok\r\necho 42>CODE.TXT\r\n:end\r\n"
                ),
            )
            .unwrap();
            let conf = dir.join("dosbox.conf");
            fs::write(
                &conf,
                format!(
                    "[sdl]\noutput=surface\nautolock=false\n[dosbox]\nmemsize=1\nmachine=vgaonly\nfastbioslogo=true\nstartbanner=false\n[cpu]\ncore=normal\ncputype=8086\ncycles=max\n[mixer]\nnosound=true\n[dos]\nxms=false\nems=false\numb=false\n[autoexec]\nmount c \"{}\"\nc:\ncall RUN.BAT\nexit\n",
                    dir.display()
                ),
            )
            .unwrap();

            let status = std::process::Command::new(&dosbox)
                .args([
                    "-conf",
                    conf.to_str().unwrap(),
                    "-fastlaunch",
                    "-nogui",
                    "-silent",
                    "-nopromptfolder",
                    "-nolog",
                ])
                .env("SDL_VIDEODRIVER", "dummy")
                .env("SDL_AUDIODRIVER", "dummy")
                .status()
                .expect("launch dosbox-x");
            assert!(status.success(), "{filename}: dosbox-x exited {status}");
            let out = fs::read_to_string(dir.join("OUT.TXT")).unwrap_or_default();
            let code = fs::read_to_string(dir.join("CODE.TXT")).unwrap_or_default();
            let _ = fs::remove_dir_all(&dir);
            assert_eq!(
                out, "LINK16_8086_OK\r\n",
                "{filename}: unexpected stdout (code={code:?})"
            );
            assert_eq!(code.trim(), "42", "{filename}: unexpected exit code");
        }
    }

    #[test]
    fn gc_traces_rodata_and_data_relocs_and_preserves_bind_resident_io() {
        // L1: CODE -> DATA (Near16) -> RODATA vtable (Thunk16) -> CODE method, while dead_obj is dropped.
        let mut entry = Object::new("entry");
        entry.code.public("_start");
        entry.code.mov_reg_near(0, "GLOBAL_PTR", 0);
        entry.code.far_call(SYM_CALL_INDIRECT);
        entry.code.emit(&[0xcb]);

        let mut data_obj = Object::new("data_obj");
        let gp = data_obj.data.define("GLOBAL_PTR", 2, &[0, 0]);
        data_obj.data.reloc(gp, RelocKind::Near16, "VTABLE_RO", 0);

        let mut ro_obj = Object::new("ro_obj");
        let vt = ro_obj.rodata.define("VTABLE_RO", 2, &[0, 0]);
        ro_obj
            .rodata
            .reloc(vt, RelocKind::Thunk16, "vtable_method", 0);

        let mut method_obj = Object::new("method_obj");
        method_obj.code.public("vtable_method");
        method_obj.code.emit(&[0xb8, 7, 0, 0xcb]);

        let mut dead_obj = Object::new("dead_obj");
        dead_obj.code.public("unreachable_fn");
        dead_obj.code.emit(&[0x90; 1024]);

        let objs = [
            parse(&entry.finish().unwrap(), "entry.obj"),
            parse(&data_obj.finish().unwrap(), "data_obj.obj"),
            parse(&ro_obj.finish().unwrap(), "ro_obj.obj"),
            parse(&method_obj.finish().unwrap(), "method_obj.obj"),
            parse(&dead_obj.finish().unwrap(), "dead_obj.obj"),
        ];
        let (_mz, stats) = link_objects(
            &objs,
            &LinkOptions {
                gc: true,
                ..Default::default()
            },
        )
        .expect("--gc must retain objects reachable via DATA and RODATA relocations");
        assert_eq!(stats.gc_dropped_objects, 1);
        assert_eq!(stats.thunk_count, 1);

        // Huge --min-stack must cleanly fail with DGROUP overflow (never panic/wrap!).
        let err = link_objects(
            &objs,
            &LinkOptions {
                min_stack: usize::MAX,
                ..Default::default()
            },
        )
        .unwrap_err();
        assert_eq!(err.code, 53);
        assert!(err.message.contains("DGROUP overflow"));

        // L5 safety: firmware `--loader` (`bind_resident_io`) must NEVER relax its CALL FAR io_dispatch!
        let fw = parse(&crate::firmware::object(false).unwrap(), "loader.obj");
        let mut io_obj = Object::new("io");
        io_obj.code.public("main16");
        io_obj.code.emit(&[0xcb]);
        io_obj.code.public("io_dispatch");
        io_obj.code.emit(&[0xcb]);
        let (_fw_mz, fw_stats) = link_objects(
            &[fw, parse(&io_obj.finish().unwrap(), "io.obj")],
            &LinkOptions::default(),
        )
        .expect("link firmware loader in extended mode");
        assert_eq!(
            fw_stats.relaxed_calls, 0,
            "bind_resident_io CALL FAR must never be relaxed"
        );
    }

    #[test]
    fn live_8086_dosbox_verifies_l2_big_com_l3_int10_bp_clobber_l4_zero_write_and_l5_over_32k_relax()
     {
        let Some(dosbox) = find_dosbox_x() else {
            return;
        };

        // L2 (>44 KiB COM), L3 (INT 10h/1130h ES:BP clobber), L4 (rust16_write_handle len=0 non-truncation),
        // and L5 (cross-CGU 90 0E E8 rel16 across >36 KiB forward AND backward span)!
        let mut cgu_early = Object::new("early");
        cgu_early.code.public("early_fn");
        // returns 20
        cgu_early.code.emit(&[0xb8, 20, 0, 0xcb]);
        cgu_early.code.public("main16");
        cgu_early.code.emit(&[0x55, 0x89, 0xe5, 0x83, 0xec, 24]);

        // 1. L5: Forward >36 KiB relaxed call to late_fn (which calls back >36 KiB to early_fn -> 20 + 22 = 42!)
        cgu_early.code.far_call("late_fn");
        cgu_early.code.emit(&[0x3d, 42, 0]);
        cgu_early.code.branch(0x75, "f1");

        // 2. L3: INT 10h AX=1130h BH=06h (Get VGA 8x16 Font Ptr -> clobbers ES & BP!).
        // Verify caller BP survives AND regs.es != 0 (VGA ROM font segment returned cleanly).
        cgu_early.code.emit(&[
            0x1e, 0x07, // push ds; pop es
            0x8d, 0x7e, 0xe8, // lea di, [bp-24] (Regs16 buffer)
            0xb9, 10, 0, // mov cx, 10
            0x31, 0xc0, 0xf3, 0xab, // xor ax,ax; rep stosw
            0xc7, 0x46, 0xe8, 0x30, 0x11, // regs.ax = 0x1130
            0xc7, 0x46, 0xea, 0x00, 0x06, // regs.bx = 0x0600 (BH=6)
            0xc7, 0x46, 0xf4, 0x34, 0x12, // regs.bp = 0x1234 sentinel
            0x8d, 0x46, 0xe8, 0x50, // lea ax, [bp-24]; push ax
        ]);
        cgu_early.code.far_call("rust16_int10");
        cgu_early.code.emit(&[
            0x83, 0xc4, 2, // add sp, 2
            0x8b, 0x46, 0xf8, // mov ax, regs.es (offset +16 -> bp-24+16 = bp-8 = 0xf8)
            0x09, 0xc0, // or ax, ax
        ]);
        cgu_early.code.branch(0x74, "f2"); // ES must be non-zero VGA BIOS segment!

        // 3. L4: Create TEST.BIN, write 10 bytes, seek to offset 3, call rust16_write_handle(h, buf, 0),
        // seek to EOF (4202h) and confirm file size is STILL 10 (NOT truncated to 3!).
        // Create file: INT 21h AH=3Ch CX=0 DS:DX=FNAME
        cgu_early.code.mov_reg_near(2, "FNAME", 0);
        cgu_early.code.emit(&[0x31, 0xc9, 0xb4, 0x3c, 0xcd, 0x21]);
        cgu_early.code.branch(0x72, "f3");
        cgu_early.code.emit(&[0x89, 0x46, 0xfe]); // [bp-2] = handle
        // Write 10 bytes via rust16_write_handle(handle, PAYLOAD, 10)
        cgu_early.code.emit(&[0x50]); // push handle
        cgu_early.code.mov_reg_near(0, "PAYLOAD", 0);
        cgu_early.code.emit(&[0x50, 0xb8, 10, 0, 0x50]);
        cgu_early.code.far_call("rust16_write_handle");
        cgu_early.code.emit(&[0x83, 0xc4, 6, 0x3d, 10, 0]);
        cgu_early.code.branch(0x75, "f4");
        // Seek to offset 3: INT 21h AX=4200h BX=handle CX=0 DX=3
        cgu_early.code.emit(&[
            0x8b, 0x5e, 0xfe, 0x31, 0xc9, 0xba, 3, 0, 0xb8, 0, 0x42, 0xcd, 0x21,
        ]);
        cgu_early.code.branch(0x72, "f5");
        // Call rust16_write_handle(handle, PAYLOAD, 0) -> MUST return 0 and NOT truncate!
        cgu_early.code.emit(&[0xff, 0x76, 0xfe]);
        cgu_early.code.mov_reg_near(0, "PAYLOAD", 0);
        cgu_early.code.emit(&[0x50, 0x31, 0xc0, 0x50]);
        cgu_early.code.far_call("rust16_write_handle");
        cgu_early.code.emit(&[0x83, 0xc4, 6, 0x09, 0xc0]);
        cgu_early.code.branch(0x75, "f6");
        // Seek to EOF: INT 21h AX=4202h BX=handle CX=0 DX=0 -> AX must still be 10!
        cgu_early.code.emit(&[
            0x8b, 0x5e, 0xfe, 0x31, 0xc9, 0x31, 0xd2, 0xb8, 2, 0x42, 0xcd, 0x21,
        ]);
        cgu_early.code.branch(0x72, "f7");
        cgu_early
            .code
            .emit(&[0x50, 0x8b, 0x5e, 0xfe, 0xb4, 0x3e, 0xcd, 0x21, 0x58]); // close handle
        cgu_early.code.emit(&[0x3d, 10, 0]);
        cgu_early.code.branch(0x75, "f8");

        // All checks passed -> return 42!
        cgu_early.code.emit(&[0xb8, 42, 0]);
        cgu_early.code.relative(0xe9, "done");
        for (lbl, code) in [
            ("f1", 1u8),
            ("f2", 2),
            ("f3", 3),
            ("f4", 4),
            ("f5", 5),
            ("f6", 6),
            ("f7", 7),
            ("f8", 8),
        ] {
            cgu_early.code.label(lbl);
            cgu_early.code.emit(&[0xb8, code, 0]);
            cgu_early.code.relative(0xe9, "done");
        }
        cgu_early.code.label("done");
        cgu_early.code.emit(&[0x89, 0xec, 0x5d, 0xcb]);
        cgu_early.rodata.define("FNAME", 1, b"L4TEST.BIN\0");
        cgu_early.rodata.define("PAYLOAD", 1, b"0123456789");

        // 42 KiB pad -> forces >42 KiB COM file AND >42 KiB same-segment call distance!
        let mut pad = Object::new("pad42k");
        pad.code.emit(&vec![0x90; 42_000]);

        let mut cgu_late = Object::new("late");
        cgu_late.code.public("late_fn");
        // Calls back >42 KiB to early_fn (returns 20), adds 22 -> returns 42!
        cgu_late.code.far_call("early_fn");
        cgu_late.code.emit(&[0x05, 22, 0, 0xcb]);

        let rt = parse(&crate::runtime::object().unwrap(), "RT.OBJ");
        let objs = [
            rt,
            parse(&cgu_early.finish_mir().unwrap(), "early.obj"),
            parse(&pad.finish().unwrap(), "pad42k.obj"),
            parse(&cgu_late.finish().unwrap(), "late.obj"),
        ];

        for (fmt, filename) in [
            (OutputFormat::MzExe, "BIGTEST.EXE"),
            (OutputFormat::Com, "BIGTEST.COM"),
        ] {
            let (bin, stats) = link_objects(
                &objs,
                &LinkOptions {
                    format: fmt,
                    ..Default::default()
                },
            )
            .unwrap_or_else(|e| panic!("link {filename}: {e}"));
            assert_eq!(
                stats.code_segments, 1,
                "{filename}: all CGUs should pack in 1 64 KiB seg"
            );
            assert!(
                stats.relaxed_calls >= 3,
                "{filename}: expected >=3 relaxed calls"
            );
            if fmt == OutputFormat::Com {
                assert!(bin.len() > 42_000 && bin.len() <= MAX_COM_BYTES);
            }

            let dir = std::env::temp_dir().join(format!(
                "rust16-l2345-{}-{}",
                std::process::id(),
                filename
            ));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).unwrap();
            fs::write(dir.join(filename), &bin).unwrap();
            fs::write(
                dir.join("RUN.BAT"),
                format!(
                    "@echo off\r\n{filename}\r\nif errorlevel 43 goto bad\r\nif errorlevel 42 goto ok\r\n:bad\r\necho BAD>CODE.TXT\r\ngoto end\r\n:ok\r\necho 42>CODE.TXT\r\n:end\r\n"
                ),
            )
            .unwrap();
            let conf = dir.join("dosbox.conf");
            fs::write(
                &conf,
                format!(
                    "[sdl]\noutput=surface\nautolock=false\n[dosbox]\nmemsize=1\nmachine=vgaonly\nfastbioslogo=true\nstartbanner=false\n[cpu]\ncore=normal\ncputype=8086\ncycles=max\n[mixer]\nnosound=true\n[dos]\nxms=false\nems=false\numb=false\n[autoexec]\nmount c \"{}\"\nc:\ncall RUN.BAT\nexit\n",
                    dir.display()
                ),
            )
            .unwrap();

            let status = std::process::Command::new(&dosbox)
                .args([
                    "-conf",
                    conf.to_str().unwrap(),
                    "-fastlaunch",
                    "-nogui",
                    "-silent",
                    "-nopromptfolder",
                    "-nolog",
                ])
                .env("SDL_VIDEODRIVER", "dummy")
                .env("SDL_AUDIODRIVER", "dummy")
                .status()
                .expect("launch dosbox-x");
            assert!(status.success(), "{filename}: dosbox-x exited {status}");
            let code = fs::read_to_string(dir.join("CODE.TXT")).unwrap_or_default();
            let _ = fs::remove_dir_all(&dir);
            assert_eq!(
                code.trim(),
                "42",
                "{filename}: L2/L3/L4/L5 DOSBox-X test failed"
            );
        }
    }

    #[test]
    fn firmware_loader_and_kernel_partition_0x3900_and_emit_compact_init_block() {
        // 1. bios-loader (0x0500..0x0A00)
        let fw_loader = parse(&crate::firmware::object(false).unwrap(), "fw_loader.obj");
        let mut loader_app = Object::new("io_sys");
        loader_app.code.public("main16");
        loader_app.code.mov_reg_near(0, "LDR_MSG", 0);
        loader_app.code.seg_reloc("LDR_MSG"); // Seg16 targeting DGROUP -> constant 0x3900, 0 MZ reloc!
        loader_app.code.emit(&[0xcb]);
        loader_app.code.public("io_dispatch");
        loader_app.code.emit(&[0xcb]);
        let msg_ofs = loader_app.rodata.define("LDR_MSG", 2, b"IOSYS!");
        let vt_ofs = loader_app.rodata.define("LDR_VT", 2, &[0; 4]);
        loader_app
            .rodata
            .reloc(vt_ofs, RelocKind::Thunk16, "io_dispatch", 0);
        loader_app
            .rodata
            .reloc(vt_ofs + 2, RelocKind::Near16, "LDR_MSG", 0);
        let _ = msg_ofs;
        loader_app.bss.define("LDR_BSS", 2, 64);

        let (mz_ldr, st_ldr) = link_objects(
            &[
                fw_loader.clone(),
                parse(&loader_app.finish().unwrap(), "io_sys.obj"),
            ],
            &LinkOptions::default(),
        )
        .expect("link bios-loader");
        let w = |buf: &[u8], i: usize| u16::from_le_bytes([buf[i], buf[i + 1]]);
        assert_eq!(w(&mz_ldr, 22), 0, "bios-loader CS must be 0");
        assert_eq!(w(&mz_ldr, 20), 0, "bios-loader IP must be 0");
        assert_eq!(st_ldr.dgroup_data_base, FIRMWARE_LOADER_DATA_BASE);
        assert!(st_ldr.bss_end <= FIRMWARE_LOADER_DATA_LIMIT);
        let hdr_ldr = w(&mz_ldr, 8) as usize * 16;
        let ss_ldr = w(&mz_ldr, 14) as usize;
        assert_eq!((mz_ldr.len() - hdr_ldr) / 16, ss_ldr);

        // Verify bios-loader overflow past 0x0A00 fails cleanly with code 53.
        let mut ldr_ov = Object::new("ldr_ov");
        ldr_ov.code.public("main16");
        ldr_ov.code.emit(&[0xcb]);
        ldr_ov.code.public("io_dispatch");
        ldr_ov.code.emit(&[0xcb]);
        ldr_ov.bss.define("TOO_BIG", 2, 0x0600); // 0x0500 + 0x0600 = 0x0B00 > 0x0A00
        let err = link_objects(
            &[fw_loader, parse(&ldr_ov.finish().unwrap(), "ldr_ov.obj")],
            &LinkOptions::default(),
        )
        .unwrap_err();
        assert_eq!(err.code, 53);
        assert!(err.message.contains("bios-loader"));

        // 2. bios-kernel (0x0A00..0x1000 — disjoint from bios-loader and below READBACK 0x3A00:0000!)
        let fw_kernel = parse(&crate::firmware::object(true).unwrap(), "fw_kernel.obj");
        let mut kern_app = Object::new("msdos_sys");
        kern_app.code.public("main16");
        kern_app.code.mov_reg_near(0, "KERN_MSG", 0);
        kern_app.code.emit(&[0xcb]);
        kern_app.code.public("dos16_service");
        kern_app.code.emit(&[0xcb]);
        kern_app.code.public("dos16_mux");
        kern_app.code.emit(&[0xcb]);
        kern_app.rodata.define("KERN_MSG", 2, b"MSDOS!");
        kern_app.bss.define("KERN_BSS", 2, 128);

        let (mz_k, st_k) = link_objects(
            &[
                fw_kernel.clone(),
                parse(&kern_app.finish().unwrap(), "msdos_sys.obj"),
            ],
            &LinkOptions::default(),
        )
        .expect("link bios-kernel");
        assert_eq!(w(&mz_k, 22), 0, "bios-kernel CS must be 0");
        assert_eq!(w(&mz_k, 20), 0, "bios-kernel IP must be 0");
        assert_eq!(st_k.dgroup_data_base, FIRMWARE_KERNEL_DATA_BASE);
        assert!(st_k.bss_end <= FIRMWARE_KERNEL_DATA_LIMIT);

        // Verify bios-kernel overflow past 0x1000 fails cleanly with code 53.
        let mut k_ov = Object::new("k_ov");
        k_ov.code.public("main16");
        k_ov.code.emit(&[0xcb]);
        k_ov.code.public("dos16_service");
        k_ov.code.emit(&[0xcb]);
        k_ov.code.public("dos16_mux");
        k_ov.code.emit(&[0xcb]);
        k_ov.bss.define("TOO_BIG_K", 2, 0x0700); // 0x0A00 + 0x0700 = 0x1100 > 0x1000
        let err = link_objects(
            &[fw_kernel, parse(&k_ov.finish().unwrap(), "k_ov.obj")],
            &LinkOptions::default(),
        )
        .unwrap_err();
        assert_eq!(err.code, 53);
        assert!(err.message.contains("bios-kernel"));
    }

    #[test]
    fn split_16k_dgroup_mode_and_stack_top_extra_paras_and_live_edit_heap_on_8086() {
        let rt = parse(&crate::runtime::object().unwrap(), "RT.OBJ");
        let dos_io = parse(&crate::firmware::utilities().unwrap(), "dos_io.obj");

        // Program referencing edit_heap() -> triggers auto-split 16K MZ matching DOS-RS Mz::rust_transient()!
        let mut app = Object::new("split_app");
        app.code.public("callee_ok");
        app.code.emit(&[0xb8, 42, 0, 0xcb]); // returns 42
        app.code.public("main16");
        app.code.emit(&[0x55, 0x89, 0xe5]);
        // 1. Check RODATA at 0x0500 copied from split init block
        app.code.mov_reg_near(3, "SPLIT_RO", 0);
        app.code.emit(&[0x81, 0x3f, b'S', b'P']); // cmp word [bx], "SP"
        app.code.branch(0x75, "bad1");
        // 2. Check odd-length DATA copied (including trailing byte 0x5A)
        app.code.mov_reg_near(3, "SPLIT_DATA", 0);
        app.code.emit(&[0x81, 0x3f, 0x34, 0x12]); // cmp word [bx], 0x1234
        app.code.branch(0x75, "bad2");
        app.code.emit(&[0x80, 0x7f, 2, 0x5a]); // cmp byte [bx+2], 0x5A
        app.code.branch(0x75, "bad2");
        // 3. Check odd-length BSS zeroed
        app.code.mov_reg_near(3, "SPLIT_BSS", 0);
        app.code.emit(&[0x80, 0x3f, 0x00]);
        app.code.branch(0x75, "bad3");
        app.code.emit(&[0x80, 0x7f, 32, 0x00]);
        app.code.branch(0x75, "bad3");
        // 4. Check RODATA vtable Thunk16 indirect call returns 42
        app.code.mov_reg_near(3, "SPLIT_VT", 0);
        app.code.emit(&[0x8b, 0x07]); // mov ax, [bx]
        app.code.far_call(SYM_CALL_INDIRECT);
        app.code.emit(&[0x3d, 42, 0]);
        app.code.branch(0x75, "bad4");
        // 5. Check edit_heap() == SS + expected_paras (0x0400 in Split-16K, 0x1000 in Standard-64K!)
        // Read expected_paras from DS:04DC (stack_top): div_ceil(stack_top, 16)
        app.code.far_call("edit_heap");
        app.code.emit(&[
            0x8c, 0xd2, // mov dx, ss
            0x29, 0xd0, // sub ax, dx -> delta paras above SS
            0x8b, 0x1e, 0xdc, 0x04, // mov bx, [0x04dc] ; stack_top
            0x81, 0xfb, 0x00, 0x40, // cmp bx, 0x4000
        ]);
        app.code.branch(0x75, "expect_64k");
        app.code.emit(&[0x3d, 0x00, 0x04]); // cmp ax, 0x0400
        app.code.branch(0x75, "bad5");
        app.code.relative(0xe9, "ok");
        app.code.label("expect_64k");
        app.code.emit(&[0x3d, 0x00, 0x10]); // cmp ax, 0x1000
        app.code.branch(0x75, "bad5");
        app.code.label("ok");
        app.code.emit(&[0xb8, 42, 0, 0x5d, 0xcb]);
        for (lbl, c) in [
            ("bad1", 1u8),
            ("bad2", 2),
            ("bad3", 3),
            ("bad4", 4),
            ("bad5", 5),
        ] {
            app.code.label(lbl);
            app.code.emit(&[0xb8, c, 0, 0x5d, 0xcb]);
        }
        app.rodata.define("SPLIT_RO", 2, b"SPLIT_OK");
        let vt = app.rodata.define("SPLIT_VT", 2, &[0; 2]);
        app.rodata.reloc(vt, RelocKind::Thunk16, "callee_ok", 0);
        app.data.define("SPLIT_DATA", 2, &[0x34, 0x12, 0x5a]); // odd 3 bytes!
        app.bss.define("SPLIT_BSS", 1, 33); // odd 33 bytes!

        let app_parsed = parse(&app.finish_mir().unwrap(), "split_app.obj");
        let objs = [rt.clone(), dos_io.clone(), app_parsed.clone()];

        // Auto-split MZ check: MUST satisfy all 7 clauses of DOS-RS Mz::rust_transient()!
        let (mz_split, st_split) =
            link_objects(&objs, &LinkOptions::default()).expect("auto-split link");
        let w = |buf: &[u8], i: usize| u16::from_le_bytes([buf[i], buf[i + 1]]);
        let hdr = w(&mz_split, 8) as usize * 16;
        let payload_len = mz_split.len() - hdr;
        assert_eq!(w(&mz_split, 22), 0, "split CS == 0");
        assert_eq!(w(&mz_split, 20), 0, "split IP == 0");
        assert_eq!(w(&mz_split, 10), 1024, "split minalloc == 1024");
        assert_eq!(w(&mz_split, 12), 1024, "split maxalloc == 1024");
        assert_eq!(w(&mz_split, 16), 0x4000, "split SP == 0x4000");
        assert_eq!(
            payload_len.div_ceil(16),
            w(&mz_split, 14) as usize,
            "payload paras == SS"
        );
        assert_eq!(st_split.stack_top, 0x4000);

        // Explicit --stack-top 0xFFFE disables auto-split (Standard 64K mode -> edit_heap returns SS+0x1000).
        let (mz_64k, st_64k) = link_objects(
            &objs,
            &LinkOptions {
                stack_top: Some(0xFFFE),
                ..Default::default()
            },
        )
        .expect("standard 64k link");
        assert_eq!(w(&mz_64k, 16), 0xFFFE);
        assert_eq!(st_64k.stack_top, 0xFFFE);

        // Explicit --stack-top 0x4000 (without auto-split) must size minalloc/maxalloc to 1024 - dgroup_file_paras!
        let mut plain = Object::new("plain");
        plain.code.public("main16");
        plain.code.emit(&[0x31, 0xc0, 0xcb]);
        plain.rodata.define("P", 2, b"HI");
        let (mz_16k_std, _) = link_objects(
            &[rt, parse(&plain.finish().unwrap(), "plain.obj")],
            &LinkOptions {
                stack_top: Some(0x4000),
                ..Default::default()
            },
        )
        .expect("std --stack-top 0x4000");
        let min_16k = w(&mz_16k_std, 10) as usize;
        assert_eq!(min_16k, w(&mz_16k_std, 12) as usize);
        assert!(
            min_16k < 1024 && min_16k > 800,
            "expected 1024 - dgroup_file_paras, got {min_16k}"
        );

        // Live 8086 DOSBox-X verification of BOTH Split-16K MZ and Standard-64K MZ!
        let Some(dosbox) = find_dosbox_x() else {
            return;
        };
        for (name, bin) in [("SPLIT16K.EXE", mz_split), ("STD64K.EXE", mz_64k)] {
            let dir =
                std::env::temp_dir().join(format!("rust16-split-{}-{}", std::process::id(), name));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).unwrap();
            fs::write(dir.join(name), &bin).unwrap();
            fs::write(
                dir.join("RUN.BAT"),
                format!(
                    "@echo off\r\n{name}\r\nif errorlevel 43 goto bad\r\nif errorlevel 42 goto ok\r\n:bad\r\necho BAD>CODE.TXT\r\ngoto end\r\n:ok\r\necho 42>CODE.TXT\r\n:end\r\n"
                ),
            )
            .unwrap();
            let conf = dir.join("dosbox.conf");
            fs::write(
                &conf,
                format!(
                    "[sdl]\noutput=surface\nautolock=false\n[dosbox]\nmemsize=1\nmachine=vgaonly\nfastbioslogo=true\nstartbanner=false\n[cpu]\ncore=normal\ncputype=8086\ncycles=max\n[mixer]\nnosound=true\n[dos]\nxms=false\nems=false\numb=false\n[autoexec]\nmount c \"{}\"\nc:\ncall RUN.BAT\nexit\n",
                    dir.display()
                ),
            )
            .unwrap();
            let status = std::process::Command::new(&dosbox)
                .args([
                    "-conf",
                    conf.to_str().unwrap(),
                    "-fastlaunch",
                    "-nogui",
                    "-silent",
                    "-nopromptfolder",
                    "-nolog",
                ])
                .env("SDL_VIDEODRIVER", "dummy")
                .env("SDL_AUDIODRIVER", "dummy")
                .status()
                .expect("launch dosbox-x");
            assert!(status.success(), "{name}: dosbox-x exited {status}");
            let code = fs::read_to_string(dir.join("CODE.TXT")).unwrap_or_default();
            let _ = fs::remove_dir_all(&dir);
            assert_eq!(
                code.trim(),
                "42",
                "{name}: live 8086 Split16k/edit_heap test failed"
            );
        }
    }

    #[test]
    fn phase_k_per_function_gc_safe_icf_relocated_rodata_dedup_and_64k_bin_packing() {
        let mut obj = Object::new("cgu_k");
        obj.splittable_functions = true;

        obj.code.public("_start");
        obj.code.far_call("dup_wrap_1");
        obj.code.far_call("dup_wrap_2");
        obj.code.mov_reg_thunk(0, "cb_1");
        obj.code.mov_reg_thunk(3, "cb_2");
        obj.code.mov_reg_near(1, "VT_1", 0);
        obj.code.mov_reg_near(2, "VT_2", 0);
        obj.code.emit(&[0xcb]);

        // Duplicate 2-level call chains (40 bytes each) -> must fold!
        for (w, l) in [("dup_wrap_1", "dup_leaf_1"), ("dup_wrap_2", "dup_leaf_2")] {
            obj.code.public(w);
            obj.code.far_call(l);
            obj.code.emit(&[0x90; 16]);
            obj.code.emit(&[0xcb]);
            obj.code.public(l);
            obj.code.emit(&[0xb8, 42, 0]);
            obj.code.emit(&[0x90; 16]);
            obj.code.emit(&[0xcb]);
        }

        // Address-taken identical callbacks -> distinct in Safe ICF, folded in All ICF!
        for cb in ["cb_1", "cb_2"] {
            obj.code.public(cb);
            obj.code.emit(&[0xb8, 1, 0, 0xcb]);
        }

        // Massive 12 KiB dead function + 2 KiB dead RODATA in the SAME CGU!
        obj.code.public("huge_dead_fn");
        obj.code.mov_reg_near(0, "HUGE_DEAD_RO", 0);
        obj.code.emit(&vec![0x90; 12_000]);
        obj.code.emit(&[0xcb]);

        let v1 = obj.rodata.define("VT_1", 2, &[0, 0, 0x12, 0x34]);
        obj.rodata.reloc(v1, RelocKind::Thunk16, "cb_1", 0);
        let v2 = obj.rodata.define("VT_2", 2, &[0, 0, 0x12, 0x34]);
        obj.rodata.reloc(v2, RelocKind::Thunk16, "cb_1", 0);
        obj.rodata.define("HUGE_DEAD_RO", 2, &vec![0xAA; 2048]);

        let parsed = parse(&obj.finish().unwrap(), "cgu_k.obj");

        // Safe ICF + GC
        let (_mz_safe, st_safe) = link_objects(
            std::slice::from_ref(&parsed),
            &LinkOptions {
                gc: true,
                icf: IcfMode::Safe,
                ..Default::default()
            },
        )
        .expect("Phase K Safe ICF + per-function GC link");
        assert_eq!(st_safe.gc_dropped_objects, 2); // huge_dead_fn + HUGE_DEAD_RO
        assert!(
            st_safe.code_bytes < 512,
            "dead 12 KiB function must be stripped, got {}",
            st_safe.code_bytes
        );
        assert_eq!(st_safe.icf_code_funcs, 2); // dup_leaf_2 + dup_wrap_2 folded!
        assert_eq!(st_safe.thunk_count, 2); // cb_1 & cb_2 remain distinct in Safe ICF!
        assert_eq!(st_safe.rodata_bytes, 4); // VT_2 deduped into VT_1, HUGE_DEAD_RO stripped!
        assert!(st_safe.rodata_dedup_saved >= 4);
        assert_eq!(st_safe.relaxed_calls, 3); // all 3 intra-seg calls relaxed!
        assert_eq!(st_safe.reloc_count, 3); // 2 THUNK JMP FAR entries + 1 DGROUP ctrl thunk_para!

        // All ICF + GC (also folds cb_2 into cb_1!)
        let (_mz_all, st_all) = link_objects(
            std::slice::from_ref(&parsed),
            &LinkOptions {
                gc: true,
                icf: IcfMode::All,
                ..Default::default()
            },
        )
        .expect("Phase K All ICF link");
        assert_eq!(st_all.icf_code_funcs, 3);
    }
}
