//! Hybrid 32-Bit Protected Mode + 16-Bit Real Mode Fat MZ `.EXE` builder (`link16 --hybrid`).
//!
//! Layout on disk:
//! - Standard DOS MZ load module: `[pure-8086 launcher + 16-bit prog16 reloc table + prog16 payload]`
//!   padded to a 512-byte page boundary (`e_cp * 512`, `e_cblp = 0`, `e_crlc = 0`).
//!   On 8086 / 286 / 640 KB machines, DOS loads ONLY this image into conventional RAM
//!   (0 bytes of the 32-bit payload ever enter 640 KB RAM!).
//! - MZ overlay starting at exact byte offset `e_cp * 512`:
//!   `HYB32` 32-byte header + flat 32-bit `prog32` image (extracted from ELF32 or raw `.bin`).
//!
//! Runtime behavior:
//! 1. Pure-8086 CPU check (`FLAGS` bits 12..15): if `< 386`, falls back immediately to `prog16`.
//! 2. Checks Ring-0 real mode (`SMSW AX; TEST AL, 1`), XMS 2.0 (`INT 2Fh/4300h` -> `4310h`),
//!    available XMS >= `min_needed_kb + xms_reserve_kb`, opens own `.EXE` via PSP env `argv[0]`,
//!    verifies `HYB32` overlay header, allocates & locks XMS (`09h`/`0Ch`), enables local A20 (`05h`),
//!    and streams `prog32` via a 4 KiB RM bounce buffer into XMS offset `0x0000_1000`.
//!    On ANY failure at any step, releases all acquired resources and cleanly falls back to `prog16`!
//! 3. Probes x87 (non-wait `FNINIT`/`FNSTSW`/`FNSTCW`, loading exception-masked CW `0x037F`),
//!    writes `Dos32BootInfo` at flat VA `0x0000_0800` and PM32->RM16 trampolines at `0x0000_0900`,
//!    enters 32-bit Protected Mode (`CS=0x08`, `DS=ES=SS=0x10` base=`xms_base`, `FS=GS=0x18` 4 GiB flat),
//!    zeroes `.bss`, sets `ESP = stack_top` (`64 KiB` stack), and calls `_start32(0x0000_0800)`.
//! 4. On return or `(boot_info.exit)(code)`: switches PM32->RM16, restores real-mode IVT `0000:03FF`
//!    and `IF=1`, disables local A20 (`06h`), unlocks (`0Dh`) & frees (`0Ah`) XMS, and exits via
//!    `INT 21h/4Ch AL=code`, leaving DOS 100% alive.

use crate::host_link::LinkError;
use crate::machine::Segment;
use std::collections::BTreeMap;
use std::fs;
use std::path::Path;

/// Fixed flat VA of `Dos32BootInfo` in 32-bit Protected Mode (`DS = SS = 0x10`).
pub const DOS32_BOOT_INFO_ADDR: u32 = 0x0000_0800;
/// Fixed flat VA of the PM32->RM16 service trampolines (`CS = 0x08`).
pub const DOS32_TRAMP_BASE_ADDR: u32 = 0x0000_0900;
/// Fixed flat VA where `prog32` is loaded and `_start32` begins by default.
pub const DOS32_ENTRY_ADDR: u32 = 0x0000_1000;
/// Magic `u32` at `Dos32BootInfo.magic` (`b"D32\x01"` little-endian).
pub const DOS32_BOOT_MAGIC: u32 = 0x0132_3344;
/// Size of `Dos32BootInfo` in bytes (`0x70` = 112 bytes).
pub const DOS32_BOOT_INFO_SIZE: usize = 0x70;
/// 8-byte MZ overlay magic header.
pub const HYBRID_OVERLAY_MAGIC: &[u8; 8] = b"HYB32\x00\x01\x00";
/// Default XMS KiB left unallocated for DOS/HIMEM/SMARTDRV.
pub const DEFAULT_XMS_RESERVE_KB: u16 = 64;
/// 32-bit stack size (64 KiB).
pub const PM32_STACK_SIZE: u32 = 65_536;
/// Guard gap between `heap_end` and `stack_bottom` (4 KiB).
pub const PM32_STACK_GUARD: u32 = 4_096;
/// Conventional-memory RM bounce buffer size (4 KiB).
pub const BOUNCE_SIZE: u32 = 4_096;
/// Minimum conventional scratch paragraphs after `prog16` (`0x1800` B = 4 KiB bounce + 2 KiB RM stack).
const SCRATCH_MIN_PARAS: usize = 0x180;
const RM_STACK_TOP: u16 = 0x1800;

/// Options controlling `build_hybrid` / `link16 --hybrid`.
#[derive(Debug, Clone)]
pub struct HybridOptions {
    /// Explicit `.bss` size when `<prog32>` is a raw flat `.bin` (ignored for ELF32 inputs).
    pub bss32: u32,
    /// Minimum XMS KiB kept free for DOS/HIMEM/SMARTDRV (default: 64 KiB).
    pub xms_reserve_kb: u16,
}

impl Default for HybridOptions {
    fn default() -> Self {
        Self {
            bss32: 0,
            xms_reserve_kb: DEFAULT_XMS_RESERVE_KB,
        }
    }
}

/// Summary statistics from building a hybrid fat MZ `.EXE`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct HybridStats {
    pub prog16_bytes: usize,
    pub prog32_bytes: usize,
    pub prog32_bss: u32,
    pub prog32_entry: u32,
    pub overlay_offset: usize,
    pub output_bytes: usize,
}

impl std::fmt::Display for HybridStats {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "link16 hybrid: prog16={} B, prog32={} B (bss={} B, entry=0x{:08x}), overlay_at=0x{:x}, output={} B",
            self.prog16_bytes,
            self.prog32_bytes,
            self.prog32_bss,
            self.prog32_entry,
            self.overlay_offset,
            self.output_bytes
        )
    }
}

/// Links an existing 16-bit MZ `.EXE` and a 32-bit ELF32/flat binary into a single hybrid fat MZ `.EXE`.
pub fn link_hybrid_files(
    prog16_path: &str,
    prog32_path: &str,
    output_path: &str,
    opts: &HybridOptions,
) -> Result<HybridStats, LinkError> {
    let prog16 = fs::read(prog16_path)
        .map_err(|e| LinkError::new(11, format!("cannot read 16-bit MZ '{prog16_path}': {e}")))?;
    let prog32 = fs::read(prog32_path).map_err(|e| {
        LinkError::new(11, format!("cannot read 32-bit image '{prog32_path}': {e}"))
    })?;
    let (out, stats) = build_hybrid(&prog16, &prog32, opts)?;
    fs::write(Path::new(output_path), &out).map_err(|e| {
        LinkError::new(
            13,
            format!("cannot write hybrid output '{output_path}': {e}"),
        )
    })?;
    Ok(stats)
}

// ============================================================================
// Fixed Launcher Data Offsets (relative to DS = CS = LOAD_SEG)
// ============================================================================
const OFF_CFG_PROG16_PARA: u16 = 0x0004;
const OFF_CFG_RELOC_PARA: u16 = 0x0006;
const OFF_CFG_RELOC_COUNT: u16 = 0x0008;
const OFF_CFG_PROG16_CS: u16 = 0x000A;
const OFF_CFG_PROG16_IP: u16 = 0x000C;
const OFF_CFG_PROG16_SS: u16 = 0x000E;
const OFF_CFG_PROG16_SP: u16 = 0x0010;
const OFF_CFG_PROG16_MCB_PARAS: u16 = 0x0012;
const OFF_CFG_SCRATCH_PARA: u16 = 0x0014;
const OFF_CFG_OVERLAY_OFF: u16 = 0x0016; // u32 (0x16..0x1A)
const OFF_CFG_XMS_RESERVE_KB: u16 = 0x001A;
const OFF_CFG_TRAMP_OFF: u16 = 0x001C;
const OFF_CFG_TRAMP_LEN: u16 = 0x001E;

const OFF_PSP_SEG: u16 = 0x0020;
const OFF_LOAD_SEG: u16 = 0x0022;
const OFF_BOUNCE_SEG: u16 = 0x0024;
const OFF_FILE_HANDLE: u16 = 0x0026;
const OFF_XMS_ENTRY: u16 = 0x0028; // u32 far ptr (off16, seg16)
const OFF_XMS_HANDLE: u16 = 0x002C;
const OFF_XMS_LOCKED: u16 = 0x002E;
const OFF_A20_ENABLED: u16 = 0x002F;
const OFF_XMS_KB: u16 = 0x0030;
const OFF_CONV_FREE_KB: u16 = 0x0032;
const OFF_XMS_BASE: u16 = 0x0034; // u32
const OFF_HAS_X87: u16 = 0x0038;
const OFF_X87_SCRATCH: u16 = 0x003A;
const OFF_ENTRY_VA: u16 = 0x003C; // u32
const OFF_PROG32_SIZE: u16 = 0x0040; // u32
const OFF_BSS_SIZE: u16 = 0x0044; // u32
const OFF_BSS_END: u16 = 0x0048; // u32
const OFF_HEAP_BASE: u16 = 0x004C; // u32
const OFF_HEAP_END: u16 = 0x0050; // u32
const OFF_STACK_TOP: u16 = 0x0054; // u32
const OFF_STACK_BOTTOM: u16 = 0x0058; // u32
const OFF_RM_LINEAR: u16 = 0x005C; // u32

// PM32 <-> RM16 Call Gate Shared Mailbox
const OFF_SAVED_ESP: u16 = 0x0060; // u32
const OFF_CUR_XMS_OFF: u16 = 0x0064; // u32 (overlay streaming cursor)
const OFF_GATE_OP: u16 = 0x0068; // u16: 0=exit, 1=int21, 2=int10, 3=int16, 4=int1a
const OFF_GATE_ARG: u16 = 0x006A; // u16: exit code
const OFF_GATE_REGS: u16 = 0x006C; // 20 bytes: Regs16 (0x6C..0x80)

// XMS 2.0 Extended Memory Move struct (16 bytes: 0x80..0x90)
const OFF_XMS_EMM: u16 = 0x0080;

// GDT (6 descriptors * 8 bytes = 48 bytes: 0x90..0xC0), GDTR (0xC0..0xC6), RM IDTR (0xC8..0xCE)
const OFF_GDT: u16 = 0x0090;
const OFF_GDTR: u16 = 0x00C0;
const OFF_RM_IDTR: u16 = 0x00C8;
const OFF_STREAM_REM: u16 = 0x00D0; // u32 remaining bytes while streaming overlay
const OFF_TRAMP_PATCH_RM: u16 = 0x00D4; // u16 offset of rm_linear patch inside trampoline
const OFF_TRAMP_PATCH_BOUNCE: u16 = 0x00D6; // u16 offset of bounce_linear patch inside trampoline
const OFF_TRAMP_PATCH_BOUNCE_SEG: u16 = 0x00D8; // u16 offset of bounce_seg patch inside trampoline
const OFF_LAUNCHER_CODE_START: usize = 0x00E0;

// ============================================================================
// Parsed Inputs
// ============================================================================
struct ParsedMz16 {
    cs: u16,
    ip: u16,
    ss: u16,
    sp: u16,
    minalloc: u16,
    relocs: Vec<(u16, u16)>,
    payload: Vec<u8>,
}

struct ParsedProg32 {
    entry_va: u32,
    flat_bytes: Vec<u8>,
    bss_size: u32,
}

fn read_u16(b: &[u8], at: usize) -> u16 {
    u16::from_le_bytes([b[at], b[at + 1]])
}

fn read_u32(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes([b[at], b[at + 1], b[at + 2], b[at + 3]])
}

fn write_u16(b: &mut [u8], at: usize, v: u16) {
    b[at..at + 2].copy_from_slice(&v.to_le_bytes());
}

fn write_u32(b: &mut [u8], at: usize, v: u32) {
    b[at..at + 4].copy_from_slice(&v.to_le_bytes());
}

fn align_up(v: usize, a: usize) -> usize {
    let r = v % a;
    if r == 0 { v } else { v + (a - r) }
}

fn parse_prog16_mz(bytes: &[u8]) -> Result<ParsedMz16, LinkError> {
    if bytes.len() < 28 || &bytes[0..2] != b"MZ" {
        return Err(LinkError::new(
            52,
            "hybrid 16-bit input is not a valid DOS MZ executable",
        ));
    }
    let last_page = read_u16(bytes, 2) as usize;
    let pages = read_u16(bytes, 4) as usize;
    let reloc_count = read_u16(bytes, 6) as usize;
    let hdr_paras = read_u16(bytes, 8) as usize;
    let minalloc = read_u16(bytes, 10);
    let ss = read_u16(bytes, 14);
    let sp = read_u16(bytes, 16);
    let ip = read_u16(bytes, 20);
    let cs = read_u16(bytes, 22);
    let reloc_off = read_u16(bytes, 24) as usize;

    if pages == 0 || last_page > 511 || hdr_paras < 2 {
        return Err(LinkError::new(
            52,
            "hybrid 16-bit input has invalid MZ header",
        ));
    }
    let image_end = (pages - 1) * 512 + if last_page == 0 { 512 } else { last_page };
    let hdr_bytes = hdr_paras * 16;
    if hdr_bytes > image_end || image_end > bytes.len() {
        return Err(LinkError::new(
            52,
            "hybrid 16-bit MZ image length exceeds file size",
        ));
    }
    if reloc_count > 0 && (reloc_off < 28 || reloc_off + reloc_count * 4 > hdr_bytes) {
        return Err(LinkError::new(
            52,
            "hybrid 16-bit MZ relocation table out of header bounds",
        ));
    }
    let mut relocs = Vec::with_capacity(reloc_count);
    for i in 0..reloc_count {
        let ofs = read_u16(bytes, reloc_off + i * 4);
        let seg = read_u16(bytes, reloc_off + i * 4 + 2);
        relocs.push((ofs, seg));
    }
    let mut payload = bytes[hdr_bytes..image_end].to_vec();
    let padded_len = align_up(payload.len(), 16);
    payload.resize(padded_len, 0);

    Ok(ParsedMz16 {
        cs,
        ip,
        ss,
        sp,
        minalloc,
        relocs,
        payload,
    })
}

fn parse_prog32_elf_or_bin(bytes: &[u8], fallback_bss: u32) -> Result<ParsedProg32, LinkError> {
    if bytes.is_empty() {
        return Err(LinkError::new(52, "hybrid 32-bit input image is empty"));
    }
    if bytes.len() >= 52 && &bytes[0..4] == b"\x7fELF" {
        if bytes[4] != 1 || bytes[5] != 1 {
            return Err(LinkError::new(
                52,
                "hybrid 32-bit ELF must be 32-bit little-endian (ELFCLASS32/ELFDATA2LSB)",
            ));
        }
        let e_machine = read_u16(bytes, 18);
        if e_machine != 3 {
            return Err(LinkError::new(
                52,
                format!("hybrid 32-bit ELF must target EM_386 (3), got {e_machine}"),
            ));
        }
        let e_entry = read_u32(bytes, 24);
        let e_phoff = read_u32(bytes, 28) as usize;
        let e_phentsize = read_u16(bytes, 42) as usize;
        let e_phnum = read_u16(bytes, 44) as usize;
        if e_phentsize < 32 || e_phoff + e_phentsize * e_phnum > bytes.len() {
            return Err(LinkError::new(
                52,
                "hybrid 32-bit ELF program headers out of bounds",
            ));
        }

        let mut loads: Vec<(u32, usize, usize, u32)> = Vec::new();
        let mut max_filesz_end: u32 = DOS32_ENTRY_ADDR;
        let mut max_memsz_end: u32 = DOS32_ENTRY_ADDR;
        for i in 0..e_phnum {
            let ph = e_phoff + i * e_phentsize;
            let p_type = read_u32(bytes, ph);
            if p_type != 1 {
                continue; // PT_LOAD only
            }
            let p_offset = read_u32(bytes, ph + 4) as usize;
            let p_vaddr = read_u32(bytes, ph + 8);
            let p_filesz = read_u32(bytes, ph + 16) as usize;
            let p_memsz = read_u32(bytes, ph + 20);
            if p_memsz == 0 {
                continue;
            }
            if p_vaddr < DOS32_ENTRY_ADDR {
                return Err(LinkError::new(
                    52,
                    format!(
                        "hybrid 32-bit ELF PT_LOAD vaddr 0x{p_vaddr:08x} is below 0x{DOS32_ENTRY_ADDR:08x}"
                    ),
                ));
            }
            if p_offset.saturating_add(p_filesz) > bytes.len() {
                return Err(LinkError::new(
                    52,
                    "hybrid 32-bit ELF PT_LOAD slice exceeds file size",
                ));
            }
            let filesz_end = p_vaddr
                .checked_add(p_filesz as u32)
                .ok_or_else(|| LinkError::new(52, "hybrid 32-bit ELF filesz overflow"))?;
            let memsz_end = p_vaddr
                .checked_add(p_memsz)
                .ok_or_else(|| LinkError::new(52, "hybrid 32-bit ELF memsz overflow"))?;
            if filesz_end > max_filesz_end {
                max_filesz_end = filesz_end;
            }
            if memsz_end > max_memsz_end {
                max_memsz_end = memsz_end;
            }
            loads.push((p_vaddr, p_offset, p_filesz, p_memsz));
        }
        if loads.is_empty() || max_filesz_end <= DOS32_ENTRY_ADDR {
            return Err(LinkError::new(
                52,
                "hybrid 32-bit ELF contains no PT_LOAD segments",
            ));
        }
        if e_entry < DOS32_ENTRY_ADDR || e_entry >= max_filesz_end {
            return Err(LinkError::new(
                52,
                format!(
                    "hybrid 32-bit ELF entry 0x{e_entry:08x} outside loaded range 0x{DOS32_ENTRY_ADDR:08x}..0x{max_filesz_end:08x}"
                ),
            ));
        }
        let flat_len = (max_filesz_end - DOS32_ENTRY_ADDR) as usize;
        let mut flat_bytes = vec![0u8; flat_len];
        for (vaddr, foff, fsz, _) in loads {
            if fsz > 0 {
                let dst = (vaddr - DOS32_ENTRY_ADDR) as usize;
                flat_bytes[dst..dst + fsz].copy_from_slice(&bytes[foff..foff + fsz]);
            }
        }
        let bss_size = max_memsz_end.saturating_sub(max_filesz_end);
        Ok(ParsedProg32 {
            entry_va: e_entry,
            flat_bytes,
            bss_size,
        })
    } else {
        Ok(ParsedProg32 {
            entry_va: DOS32_ENTRY_ADDR,
            flat_bytes: bytes.to_vec(),
            bss_size: fallback_bss,
        })
    }
}

// ============================================================================
// Tiny 32-Bit Assembler for PM32->RM16 Service Trampolines (Loaded at 0x0000_0900)
// ============================================================================
#[derive(Default)]
struct Asm32 {
    bytes: Vec<u8>,
    labels: BTreeMap<String, usize>,
    fixups: Vec<(usize, String)>, // rel32 fixups (for E8/E9/0F 8x)
}

impl Asm32 {
    fn emit(&mut self, b: &[u8]) {
        self.bytes.extend_from_slice(b);
    }
    fn u16(&mut self, v: u16) {
        self.emit(&v.to_le_bytes());
    }
    fn u32(&mut self, v: u32) {
        self.emit(&v.to_le_bytes());
    }
    fn label(&mut self, name: &str) {
        assert!(self.labels.insert(name.into(), self.bytes.len()).is_none());
    }
    fn call(&mut self, target: &str) {
        self.emit(&[0xe8]);
        self.fixups.push((self.bytes.len(), target.into()));
        self.u32(0);
    }
    fn jmp(&mut self, target: &str) {
        self.emit(&[0xe9]);
        self.fixups.push((self.bytes.len(), target.into()));
        self.u32(0);
    }
    fn jcc(&mut self, cc: u8, target: &str) {
        self.emit(&[0x0f, 0x80 | (cc & 0x0f)]);
        self.fixups.push((self.bytes.len(), target.into()));
        self.u32(0);
    }
    fn resolve(mut self) -> Result<(Vec<u8>, BTreeMap<String, usize>), LinkError> {
        for (at, name) in self.fixups {
            let dest = *self.labels.get(&name).ok_or_else(|| {
                LinkError::new(50, format!("internal PM32 unknown label '{name}'"))
            })?;
            let rel = (dest as isize - (at + 4) as isize) as i32;
            self.bytes[at..at + 4].copy_from_slice(&rel.to_le_bytes());
        }
        Ok((self.bytes, self.labels))
    }
}

struct TrampolineBlob {
    bytes: Vec<u8>,
    entry_va: u32,
    resume_va: u32,
    fn_vas: [u32; 13],
    patch_rm_off: u16,
    patch_bounce_off: u16,
    patch_bounce_seg_off: u16,
    pm16_far_jmp_off_patch: usize, // offset inside trampoline where pm16_to_rm u32 offset is stored
}

/// Builds the 32-bit Protected Mode entry + 13 `extern "C"` DOS service trampolines
/// loaded at flat VA `DOS32_TRAMP_BASE_ADDR` (`0x0000_0900`).
fn build_pm32_trampolines() -> Result<TrampolineBlob, LinkError> {
    let mut a = Asm32::default();

    // Fixed 12-byte header at 0x0000_0900 (patched at runtime by RM16 launcher before copying to XMS):
    //   +0x00 (u32): rm_linear      (= LOAD_SEG << 4)
    //   +0x04 (u32): bounce_linear  (= BOUNCE_SEG << 4)
    //   +0x08 (u16): bounce_seg     (= BOUNCE_SEG)
    //   +0x0A (u16): 0
    let patch_rm_off = 0u16;
    a.u32(0);
    let patch_bounce_off = 4u16;
    a.u32(0);
    let patch_bounce_seg_off = 8u16;
    a.u16(0);
    a.u16(0);

    let va_rm_linear = DOS32_TRAMP_BASE_ADDR + u32::from(patch_rm_off);
    let va_bounce_linear = DOS32_TRAMP_BASE_ADDR + u32::from(patch_bounce_off);
    let va_bounce_seg = DOS32_TRAMP_BASE_ADDR + u32::from(patch_bounce_seg_off);

    // ------------------------------------------------------------------
    // 1. pm32_entry: initial entry from RM16 (`66 EA <entry_va> 08 00`).
    // ------------------------------------------------------------------
    a.label("pm32_entry");
    a.emit(&[
        0x66, 0xb8, 0x10, 0x00, // mov ax, 0x10
        0x8e, 0xd8, // mov ds, ax
        0x8e, 0xc0, // mov es, ax
        0x8e, 0xd0, // mov ss, ax
        0x66, 0xb8, 0x18, 0x00, // mov ax, 0x18
        0x8e, 0xe0, // mov fs, ax
        0x8e, 0xe8, // mov gs, ax
        0xfc, // cld
    ]);
    // Zero `.bss`: [0x1000 + prog32_size .. bss_end)
    a.emit(&[0x8b, 0x3d]); // mov edi, [DOS32_BOOT_INFO_ADDR + 0x0C] ; prog32_size
    a.u32(DOS32_BOOT_INFO_ADDR + 0x0C);
    a.emit(&[0x81, 0xc7]); // add edi, DOS32_ENTRY_ADDR
    a.u32(DOS32_ENTRY_ADDR);
    a.emit(&[0x8b, 0x0d]); // mov ecx, [DOS32_BOOT_INFO_ADDR + 0x10] ; bss_end
    a.u32(DOS32_BOOT_INFO_ADDR + 0x10);
    a.emit(&[0x29, 0xf9]); // sub ecx, edi
    a.jcc(0x06, "bss_done"); // jbe bss_done
    a.emit(&[
        0x31, 0xc0, // xor eax, eax
        0x89, 0xca, // mov edx, ecx
        0xc1, 0xe9, 0x02, // shr ecx, 2
        0xf3, 0xab, // rep stosd
        0x89, 0xd1, // mov ecx, edx
        0x83, 0xe1, 0x03, // and ecx, 3
        0xf3, 0xaa, // rep stosb
    ]);
    a.label("bss_done");
    // Set 32-bit stack pointer ESP = boot_info.stack_top
    a.emit(&[0x8b, 0x25]); // mov esp, [DOS32_BOOT_INFO_ADDR + 0x1C]
    a.u32(DOS32_BOOT_INFO_ADDR + 0x1C);
    // Call _start32(0x0000_0800) via cdecl!
    a.emit(&[0x68]); // push imm32
    a.u32(DOS32_BOOT_INFO_ADDR);
    a.emit(&[0xff, 0x15]); // call dword ptr [DOS32_BOOT_INFO_ADDR + 0x08] ; entry_va
    a.u32(DOS32_BOOT_INFO_ADDR + 0x08);
    // If _start32 returns exit code in EAX, invoke pm32_exit(EAX)!
    a.emit(&[0x50]); // push eax
    a.call("fn_exit");

    // ------------------------------------------------------------------
    // 2. Internal RM Call Gate: EAX = op (0=exit, 1..4=int), EDX = arg.
    //    Saves & restores all 32-bit callee-saved regs (EBP, ESI, EDI, EBX)
    //    across RM16 mode switch so DOS/BIOS clobbers never corrupt PM32 state.
    // ------------------------------------------------------------------
    a.label("pm32_rm_gate");
    a.emit(&[0x55, 0x56, 0x57, 0x53]); // push ebp; push esi; push edi; push ebx
    a.emit(&[0x8b, 0x1d]); // mov ebx, [va_rm_linear]
    a.u32(va_rm_linear);
    // fs:[ebx + OFF_GATE_OP] = ax; fs:[ebx + OFF_GATE_ARG] = dx; fs:[ebx + OFF_SAVED_ESP] = esp
    a.emit(&[0x64, 0x66, 0x89, 0x43, OFF_GATE_OP as u8]);
    a.emit(&[0x64, 0x66, 0x89, 0x53, OFF_GATE_ARG as u8]);
    a.emit(&[0x64, 0x89, 0x63, OFF_SAVED_ESP as u8]);
    a.emit(&[0xfa]); // cli
    // JMP FAR 0x20 : <pm16_to_rm_off: u32>
    a.emit(&[0xea]);
    let pm16_far_jmp_off_patch = a.bytes.len();
    a.u32(0); // patched once RM16 launcher builds `pm16_to_rm` offset!
    a.u16(0x0020);

    a.label("pm32_resume");
    a.emit(&[
        0x66, 0xb8, 0x10, 0x00, // mov ax, 0x10
        0x8e, 0xd8, // mov ds, ax
        0x8e, 0xc0, // mov es, ax
        0x8e, 0xd0, // mov ss, ax
        0x66, 0xb8, 0x18, 0x00, // mov ax, 0x18
        0x8e, 0xe0, // mov fs, ax
        0x8e, 0xe8, // mov gs, ax
        0xfc, // cld
    ]);
    a.emit(&[0x8b, 0x1d]); // mov ebx, [va_rm_linear]
    a.u32(va_rm_linear);
    a.emit(&[0x64, 0x8b, 0x63, OFF_SAVED_ESP as u8]); // mov esp, fs:[ebx + OFF_SAVED_ESP]
    a.emit(&[0x5b, 0x5f, 0x5e, 0x5d, 0xc3]); // pop ebx; pop edi; pop esi; pop ebp; ret

    // ------------------------------------------------------------------
    // 3. Common int_dispatch(regs: *mut Regs16, op in AL) -> copies 20 B
    //    between DS:[regs] and FS:[rm_linear + OFF_GATE_REGS].
    // ------------------------------------------------------------------
    for (lbl, op) in [
        ("fn_int21", 1u8),
        ("fn_int10", 2u8),
        ("fn_int16", 3u8),
        ("fn_int1a", 4u8),
    ] {
        a.label(lbl);
        a.emit(&[0xb0, op]); // mov al, op
        a.jmp("int_common");
    }

    a.label("int_common");
    a.emit(&[
        0x55, 0x89, 0xe5, // push ebp; mov ebp, esp
        0x53, 0x56, 0x57, // push ebx; push esi; push edi
        0x0f, 0xb6, 0xc0, // movzx eax, al
        0x50, // push eax (save op)
        0x8b, 0x75, 0x08, // mov esi, [ebp + 8] ; regs ptr
    ]);
    a.emit(&[0x8b, 0x1d]); // mov ebx, [va_rm_linear]
    a.u32(va_rm_linear);
    // Copy 5 dwords (20 bytes) DS:[esi] -> FS:[ebx + OFF_GATE_REGS]
    for i in 0..5u8 {
        let src_off = i * 4;
        let dst_off = (OFF_GATE_REGS as u8) + src_off;
        a.emit(&[0x8b, 0x46, src_off]); // mov eax, [esi + src_off]
        a.emit(&[0x64, 0x89, 0x43, dst_off]); // mov fs:[ebx + dst_off], eax
    }
    a.emit(&[0x58, 0x31, 0xd2]); // pop eax (op); xor edx, edx
    a.call("pm32_rm_gate");
    a.emit(&[0x8b, 0x75, 0x08]); // mov esi, [ebp + 8] ; regs ptr
    a.emit(&[0x8b, 0x1d]); // mov ebx, [va_rm_linear]
    a.u32(va_rm_linear);
    // Copy 5 dwords back FS:[ebx + OFF_GATE_REGS] -> DS:[esi]
    for i in 0..5u8 {
        let off = i * 4;
        let src_off = (OFF_GATE_REGS as u8) + off;
        a.emit(&[0x64, 0x8b, 0x43, src_off]); // mov eax, fs:[ebx + src_off]
        a.emit(&[0x89, 0x46, off]); // mov [esi + off], eax
    }
    a.emit(&[0x5f, 0x5e, 0x5b, 0x5d, 0xc3]); // pop edi; pop esi; pop ebx; pop ebp; ret

    // ------------------------------------------------------------------
    // 4. write_handle(handle: u32, ptr: *const u8, len: u32) -> i32
    //    Guards len == 0 -> 0; chunks flat32 ptr through 4 KiB RM bounce buf.
    // ------------------------------------------------------------------
    a.label("fn_write_handle");
    a.emit(&[
        0x55, 0x89, 0xe5, // push ebp; mov ebp, esp
        0x53, 0x56, 0x57, // push ebx; push esi; push edi
        0x8b, 0x4d, 0x10, // mov ecx, [ebp + 16] ; len
        0x31, 0xc0, // xor eax, eax
        0x85, 0xc9, // test ecx, ecx
    ]);
    a.jcc(0x04, "wh_done"); // jz wh_done (len == 0 -> return 0 without calling DOS!)
    a.emit(&[
        0x8b, 0x75, 0x0c, // mov esi, [ebp + 12] ; ptr
        0x31, 0xff, // xor edi, edi        ; total_written = 0
    ]);
    a.label("wh_loop");
    a.emit(&[
        0x89, 0xca, // mov edx, ecx
        0x81, 0xfa, 0x00, 0x10, 0, 0, // cmp edx, 4096
    ]);
    a.jcc(0x06, "wh_len_ok"); // jbe wh_len_ok
    a.emit(&[0xba, 0x00, 0x10, 0, 0]); // mov edx, 4096
    a.label("wh_len_ok");
    // Copy EDX bytes DS:[esi] -> ES(0x18):[bounce_linear], advancing ESI by EDX.
    a.emit(&[
        0x51, 0x52, 0x57, 0x06, // push ecx; push edx; push edi; push es
        0x66, 0xb8, 0x18, 0x00, // mov ax, 0x18
        0x8e, 0xc0, // mov es, ax
    ]);
    a.emit(&[0x8b, 0x3d]); // mov edi, [va_bounce_linear]
    a.u32(va_bounce_linear);
    a.emit(&[
        0x89, 0xd1, // mov ecx, edx
        0xfc, // cld
        0xf3, 0xa4, // rep movsb
        0x07, 0x5f, 0x5a, 0x59, // pop es; pop edi; pop edx; pop ecx
    ]);
    // Populate mailbox Regs16 for INT 21h AH=40h BX=handle CX=chunk DX=0 DS=ES=bounce_seg
    a.emit(&[0x8b, 0x1d]); // mov ebx, [va_rm_linear]
    a.u32(va_rm_linear);
    a.emit(&[
        0x64,
        0x66,
        0xc7,
        0x43,
        OFF_GATE_REGS as u8,
        0x00,
        0x40, // ax = 0x4000
        0x66,
        0x8b,
        0x45,
        0x08, // ax = handle (low 16)
        0x64,
        0x66,
        0x89,
        0x43,
        (OFF_GATE_REGS + 2) as u8, // bx = handle
        0x64,
        0x66,
        0x89,
        0x53,
        (OFF_GATE_REGS + 4) as u8, // cx = chunk
        0x64,
        0x66,
        0xc7,
        0x43,
        (OFF_GATE_REGS + 6) as u8,
        0,
        0, // dx = 0
    ]);
    a.emit(&[0x66, 0xa1]); // mov ax, [va_bounce_seg]
    a.u32(va_bounce_seg);
    a.emit(&[
        0x64,
        0x66,
        0x89,
        0x43,
        (OFF_GATE_REGS + 14) as u8, // ds = bounce_seg
        0x64,
        0x66,
        0x89,
        0x43,
        (OFF_GATE_REGS + 16) as u8, // es = bounce_seg
        0x64,
        0x66,
        0xc7,
        0x43,
        (OFF_GATE_REGS + 18) as u8,
        0,
        0, // flags = 0
    ]);
    a.emit(&[
        0x51, 0x52, // push ecx; push edx
        0xb8, 1, 0, 0, 0, // mov eax, 1 (int21)
        0x31, 0xd2, // xor edx, edx
    ]);
    a.call("pm32_rm_gate");
    a.emit(&[0x5a, 0x59]); // pop edx; pop ecx
    a.emit(&[0x8b, 0x1d]); // mov ebx, [va_rm_linear]
    a.u32(va_rm_linear);
    a.emit(&[
        0x64,
        0x0f,
        0xb7,
        0x43,
        OFF_GATE_REGS as u8, // movzx eax, word fs:[ebx+REGS+0] (ax)
        0x64,
        0xf6,
        0x43,
        (OFF_GATE_REGS + 18) as u8,
        0x01, // test byte fs:[ebx+REGS+18], 1 (CF)
    ]);
    a.jcc(0x05, "wh_err"); // jnz wh_err
    a.emit(&[
        0x01, 0xc7, // add edi, eax (total_written += written)
        0x39, 0xd0, // cmp eax, edx
    ]);
    a.jcc(0x02, "wh_ret_total"); // jb wh_ret_total (short write)
    a.emit(&[0x29, 0xd1]); // sub ecx, edx
    a.jcc(0x05, "wh_loop"); // jnz wh_loop
    a.label("wh_ret_total");
    a.emit(&[0x89, 0xf8]); // mov eax, edi
    a.jmp("wh_done");
    a.label("wh_err");
    a.emit(&[0xf7, 0xd8]); // neg eax
    a.label("wh_done");
    a.emit(&[0x5f, 0x5e, 0x5b, 0x5d, 0xc3]);

    // ------------------------------------------------------------------
    // 5. Direct Zero-Mode-Switch RM Memory Helpers (via selector 0x18)
    // ------------------------------------------------------------------
    // far_peek8(seg: u32, off: u32) -> u32
    a.label("fn_far_peek8");
    a.emit(&[
        0x8b, 0x44, 0x24, 0x04, // mov eax, [esp+4] ; seg
        0xc1, 0xe0, 0x04, // shl eax, 4
        0x03, 0x44, 0x24, 0x08, // add eax, [esp+8] ; off
        0x64, 0x0f, 0xb6, 0x00, // movzx eax, byte ptr fs:[eax]
        0xc3, // ret
    ]);

    // far_poke8(seg: u32, off: u32, val: u32)
    a.label("fn_far_poke8");
    a.emit(&[
        0x8b, 0x44, 0x24, 0x04, // mov eax, [esp+4] ; seg
        0xc1, 0xe0, 0x04, // shl eax, 4
        0x03, 0x44, 0x24, 0x08, // add eax, [esp+8] ; off
        0x8a, 0x54, 0x24, 0x0c, // mov dl, [esp+12] ; val
        0x64, 0x88, 0x10, // mov fs:[eax], dl
        0xc3, // ret
    ]);

    // far_peek16(seg: u32, off: u32) -> u32
    a.label("fn_far_peek16");
    a.emit(&[
        0x8b, 0x44, 0x24, 0x04, // mov eax, [esp+4]
        0xc1, 0xe0, 0x04, // shl eax, 4
        0x03, 0x44, 0x24, 0x08, // add eax, [esp+8]
        0x64, 0x0f, 0xb7, 0x00, // movzx eax, word ptr fs:[eax]
        0xc3, // ret
    ]);

    // far_poke16(seg: u32, off: u32, val: u32)
    a.label("fn_far_poke16");
    a.emit(&[
        0x8b, 0x44, 0x24, 0x04, // mov eax, [esp+4]
        0xc1, 0xe0, 0x04, // shl eax, 4
        0x03, 0x44, 0x24, 0x08, // add eax, [esp+8]
        0x66, 0x8b, 0x54, 0x24, 0x0c, // mov dx, [esp+12]
        0x64, 0x66, 0x89, 0x10, // mov fs:[eax], dx
        0xc3, // ret
    ]);

    // far_copy(dst_seg, dst_off, src_seg, src_off, len)  [RM -> RM]
    a.label("fn_far_copy");
    a.emit(&[
        0x55, 0x89, 0xe5, // push ebp; mov ebp, esp
        0x56, 0x57, 0x1e, 0x06, // push esi; push edi; push ds; push es
        0x8b, 0x7d, 0x08, // mov edi, [ebp+8]  ; dst_seg
        0xc1, 0xe7, 0x04, // shl edi, 4
        0x03, 0x7d, 0x0c, // add edi, [ebp+12] ; dst_off
        0x8b, 0x75, 0x10, // mov esi, [ebp+16] ; src_seg
        0xc1, 0xe6, 0x04, // shl esi, 4
        0x03, 0x75, 0x14, // add esi, [ebp+20] ; src_off
        0x8b, 0x4d, 0x18, // mov ecx, [ebp+24] ; len
        0x66, 0xb8, 0x18, 0x00, // mov ax, 0x18
        0x8e, 0xd8, 0x8e, 0xc0, // mov ds, ax; mov es, ax
        0xfc, 0xf3, 0xa4, // cld; rep movsb
        0x07, 0x1f, 0x5f, 0x5e, // pop es; pop ds; pop edi; pop esi
        0x5d, 0xc3, // pop ebp; ret
    ]);

    // rm_read(src_seg, src_off, dst_flat32, len)  [RM -> flat32]
    a.label("fn_rm_read");
    a.emit(&[
        0x55, 0x89, 0xe5, // push ebp; mov ebp, esp
        0x56, 0x57, 0x1e, // push esi; push edi; push ds
        0x8b, 0x75, 0x08, // mov esi, [ebp+8]  ; src_seg
        0xc1, 0xe6, 0x04, // shl esi, 4
        0x03, 0x75, 0x0c, // add esi, [ebp+12] ; src_off
        0x8b, 0x7d, 0x10, // mov edi, [ebp+16] ; dst_flat32 (in ES=0x10!)
        0x8b, 0x4d, 0x14, // mov ecx, [ebp+20] ; len
        0x66, 0xb8, 0x18, 0x00, // mov ax, 0x18
        0x8e, 0xd8, // mov ds, ax
        0xfc, 0xf3, 0xa4, // cld; rep movsb
        0x1f, 0x5f, 0x5e, // pop ds; pop edi; pop esi
        0x5d, 0xc3, // pop ebp; ret
    ]);

    // rm_write(dst_seg, dst_off, src_flat32, len)  [flat32 -> RM]
    a.label("fn_rm_write");
    a.emit(&[
        0x55, 0x89, 0xe5, // push ebp; mov ebp, esp
        0x56, 0x57, 0x06, // push esi; push edi; push es
        0x8b, 0x7d, 0x08, // mov edi, [ebp+8]  ; dst_seg
        0xc1, 0xe7, 0x04, // shl edi, 4
        0x03, 0x7d, 0x0c, // add edi, [ebp+12] ; dst_off
        0x8b, 0x75, 0x10, // mov esi, [ebp+16] ; src_flat32 (in DS=0x10!)
        0x8b, 0x4d, 0x14, // mov ecx, [ebp+20] ; len
        0x66, 0xb8, 0x18, 0x00, // mov ax, 0x18
        0x8e, 0xc0, // mov es, ax
        0xfc, 0xf3, 0xa4, // cld; rep movsb
        0x07, 0x5f, 0x5e, // pop es; pop edi; pop esi
        0x5d, 0xc3, // pop ebp; ret
    ]);

    // ------------------------------------------------------------------
    // 6. exit(code: u32) -> ! (PM32 -> RM16 -> A20 off -> XMS free -> INT 21h/4Ch)
    // ------------------------------------------------------------------
    a.label("fn_exit");
    a.emit(&[
        0x8b, 0x54, 0x24, 0x04, // mov edx, [esp + 4] ; code
        0x81, 0xe2, 0xff, 0, 0, 0, // and edx, 0xFF
        0x31, 0xc0, // xor eax, eax (op = 0 -> exit)
    ]);
    a.call("pm32_rm_gate");
    a.emit(&[0xf4, 0xeb, 0xfd]); // hlt; jmp -3 (unreachable)

    let (mut bytes, labels) = a.resolve()?;
    // Pad to even length so XMS AH=0Bh move always transfers an even byte count!
    if bytes.len() % 2 != 0 {
        bytes.push(0x90);
    }
    if bytes.len() > (DOS32_ENTRY_ADDR - DOS32_TRAMP_BASE_ADDR) as usize {
        return Err(LinkError::new(
            50,
            format!(
                "internal PM32 trampoline ({} B) exceeds 0x700-byte window",
                bytes.len()
            ),
        ));
    }

    let va = |name: &str| DOS32_TRAMP_BASE_ADDR + labels[name] as u32;
    let fn_vas = [
        va("fn_int21"),
        va("fn_int10"),
        va("fn_int16"),
        va("fn_int1a"),
        va("fn_write_handle"),
        va("fn_far_peek8"),
        va("fn_far_poke8"),
        va("fn_far_peek16"),
        va("fn_far_poke16"),
        va("fn_far_copy"),
        va("fn_rm_read"),
        va("fn_rm_write"),
        va("fn_exit"),
    ];

    Ok(TrampolineBlob {
        bytes,
        entry_va: va("pm32_entry"),
        resume_va: va("pm32_resume"),
        fn_vas,
        patch_rm_off,
        patch_bounce_off,
        patch_bounce_seg_off,
        pm16_far_jmp_off_patch,
    })
}

// ============================================================================
// Pure-8086 Hybrid Launcher + 386 XMS/PM32 Extender Builder
// ============================================================================
struct LauncherBlob {
    bytes: Vec<u8>,
    tramp_off: u16,
    tramp_len: u16,
}

fn build_launcher(mut tramp: TrampolineBlob) -> Result<LauncherBlob, LinkError> {
    let mut s = Segment::default();

    // Offset 0x0000: jump over fixed config/data block [0x0004..0x00E0) to launcher entry.
    s.relative(0xe9, "launcher_entry");
    assert!(s.bytes.len() <= OFF_LAUNCHER_CODE_START);
    s.bytes.resize(OFF_LAUNCHER_CODE_START, 0);

    // Pre-populate static RM IDTR (limit=0x03FF, base=0x0000_0000).
    write_u16(&mut s.bytes, OFF_RM_IDTR as usize, 0x03FF);
    write_u32(&mut s.bytes, OFF_RM_IDTR as usize + 2, 0);
    // Pre-populate static GDTR limit (47 = 6*8 - 1).
    write_u16(&mut s.bytes, OFF_GDTR as usize, 47);
    // Pre-populate closed file handle sentinel (0xFFFF).
    write_u16(&mut s.bytes, OFF_FILE_HANDLE as usize, 0xFFFF);
    // Pre-populate trampoline patch offsets.
    write_u16(
        &mut s.bytes,
        OFF_TRAMP_PATCH_RM as usize,
        tramp.patch_rm_off,
    );
    write_u16(
        &mut s.bytes,
        OFF_TRAMP_PATCH_BOUNCE as usize,
        tramp.patch_bounce_off,
    );
    write_u16(
        &mut s.bytes,
        OFF_TRAMP_PATCH_BOUNCE_SEG as usize,
        tramp.patch_bounce_seg_off,
    );

    // ------------------------------------------------------------------
    // 1. PURE-8086 ENTRY (0 186/286/386 opcodes until 386+ confirmed!)
    //    On entry: DS = ES = PSP, CS = LOAD_SEG, SS = LOAD_SEG + scratch_para, SP = 0x1800.
    // ------------------------------------------------------------------
    s.label("launcher_entry");
    s.emit(&[
        0xfc, // cld
        0x8c, 0xda, // mov dx, ds       ; DX = PSP
        0x8c, 0xc8, // mov ax, cs       ; AX = LOAD_SEG
        0x8e, 0xd8, // mov ds, ax       ; DS = LOAD_SEG
        0x8e, 0xc0, // mov es, ax       ; ES = LOAD_SEG
        0x89, 0x16, // mov [OFF_PSP_SEG], dx
    ]);
    s.word(OFF_PSP_SEG);
    s.emit(&[0xa3]); // mov [OFF_LOAD_SEG], ax
    s.word(OFF_LOAD_SEG);
    // BOUNCE_SEG = LOAD_SEG + [OFF_CFG_SCRATCH_PARA]
    s.emit(&[0x03, 0x06]); // add ax, [OFF_CFG_SCRATCH_PARA]
    s.word(OFF_CFG_SCRATCH_PARA);
    s.emit(&[0xa3]); // mov [OFF_BOUNCE_SEG], ax
    s.word(OFF_BOUNCE_SEG);

    // Pure-8086 CPU >= 386 probe (identical to formally-verified `firmware.rs` `bios_cpu`):
    //   8086/8088: FLAGS bits 12..15 stuck 1 -> fallback16
    //   80286 RM : FLAGS bits 12..15 stuck 0 -> fallback16
    //   80386+ RM: FLAGS bits 12..14 toggleable!
    s.emit(&[
        0x9c, // pushf
        0x59, // pop cx           ; save original FLAGS
        0x89, 0xc8, // mov ax, cx
        0x25, 0xff, 0x0f, // and ax, 0x0FFF
        0x50, 0x9d, // push ax; popf
        0x9c, 0x58, // pushf; pop ax
        0xa9, 0x00, 0xf0, // test ax, 0xF000
    ]);
    s.branch(0x75, "cpu_not_386"); // jnz -> 8086/8088!
    s.emit(&[
        0x89, 0xc8, // mov ax, cx
        0x0d, 0x00, 0x70, // or ax, 0x7000
        0x50, 0x9d, // push ax; popf
        0x9c, 0x58, // pushf; pop ax
        0xa9, 0x00, 0x70, // test ax, 0x7000
    ]);
    s.branch(0x74, "cpu_not_386"); // jz -> 80286!
    s.emit(&[0x51, 0x9d]); // push cx; popf (restore original FLAGS!)
    s.relative(0xe9, "cpu_is_386");

    s.label("cpu_not_386");
    s.emit(&[0x51, 0x9d]); // restore FLAGS
    s.relative(0xe9, "fallback16");

    // ------------------------------------------------------------------
    // 2. PURE-8086 FALLBACK TO IN-MEMORY 16-BIT `prog16`!
    //    Reaches here on 8086/286, V86, no XMS, 640 KB-only 386, or any overlay/XMS error.
    //    NOTE: Must remain 100% pure 8086!
    // ------------------------------------------------------------------
    s.label("fallback16");
    // Release any resources acquired before fallback (all guarded by flags -> 0-cost on 8086!).
    s.relative(0xe8, "cleanup_resources");
    // DX = prog16_seg = LOAD_SEG + [OFF_CFG_PROG16_PARA]
    s.emit(&[0x8b, 0x16]); // mov dx, [OFF_LOAD_SEG]
    s.word(OFF_LOAD_SEG);
    s.emit(&[0x03, 0x16]); // add dx, [OFF_CFG_PROG16_PARA]
    s.word(OFF_CFG_PROG16_PARA);
    // Relocate prog16 in place from (LOAD_SEG + [OFF_CFG_RELOC_PARA]):0000
    s.emit(&[0x8b, 0x0e]); // mov cx, [OFF_CFG_RELOC_COUNT]
    s.word(OFF_CFG_RELOC_COUNT);
    s.emit(&[0x09, 0xc9]); // or cx, cx
    s.branch(0x74, "fb_reloc_done");
    s.emit(&[0x1e]); // push ds (save LOAD_SEG)
    s.emit(&[0xa1]); // mov ax, [OFF_LOAD_SEG]
    s.word(OFF_LOAD_SEG);
    s.emit(&[0x03, 0x06]); // add ax, [OFF_CFG_RELOC_PARA]
    s.word(OFF_CFG_RELOC_PARA);
    s.emit(&[0x8e, 0xd8, 0x31, 0xf6]); // mov ds, ax; xor si, si
    s.label("fb_reloc_loop");
    s.emit(&[
        0xad, // lodsw           ; AX = off
        0x89, 0xc3, // mov bx, ax      ; BX = off
        0xad, // lodsw           ; AX = seg
        0x01, 0xd0, // add ax, dx      ; AX = prog16_seg + seg
        0x8e, 0xc0, // mov es, ax
        0x26, 0x01, 0x17, // add es:[bx], dx ; relocate word!
        0x49, // dec cx
    ]);
    s.branch(0x75, "fb_reloc_loop");
    s.emit(&[0x1f]); // pop ds (restore LOAD_SEG)
    s.label("fb_reloc_done");
    // Switch SS:SP to prog16's own stack BEFORE shrinking MCB!
    s.emit(&[0x89, 0xd0, 0x03, 0x06]); // mov ax, dx; add ax, [OFF_CFG_PROG16_SS]
    s.word(OFF_CFG_PROG16_SS);
    s.emit(&[0x8b, 0x1e]); // mov bx, [OFF_CFG_PROG16_SP]
    s.word(OFF_CFG_PROG16_SP);
    s.emit(&[0xfa, 0x8e, 0xd0, 0x89, 0xdc, 0xfb]); // cli; mov ss, ax; mov sp, bx; sti
    // Shrink MCB to exact prog16 footprint (`OFF_CFG_PROG16_MCB_PARAS`), keeping 640 KB RAM free!
    s.emit(&[0x8e, 0x06]); // mov es, [OFF_PSP_SEG]
    s.word(OFF_PSP_SEG);
    s.emit(&[0x8b, 0x1e]); // mov bx, [OFF_CFG_PROG16_MCB_PARAS]
    s.word(OFF_CFG_PROG16_MCB_PARAS);
    s.emit(&[0xb4, 0x4a, 0xcd, 0x21]); // mov ah, 4Ah; int 21h
    // Push far entry (prog16_seg + prog16_cs):prog16_ip, set DS = ES = PSP, RETF!
    s.emit(&[0x89, 0xd0, 0x03, 0x06]); // mov ax, dx; add ax, [OFF_CFG_PROG16_CS]
    s.word(OFF_CFG_PROG16_CS);
    s.emit(&[0x50]); // push ax
    s.emit(&[0xff, 0x36]); // push word [OFF_CFG_PROG16_IP]
    s.word(OFF_CFG_PROG16_IP);
    s.emit(&[0xa1]); // mov ax, [OFF_PSP_SEG]
    s.word(OFF_PSP_SEG);
    s.emit(&[0x8e, 0xd8, 0x8e, 0xc0, 0xcb]); // mov ds, ax; mov es, ax; retf

    // ------------------------------------------------------------------
    // Pure-8086 Cleanup Subroutine (safe even on 8086 when nothing was acquired!)
    // ------------------------------------------------------------------
    s.label("cleanup_resources");
    s.emit(&[0x8b, 0x1e]); // mov bx, [OFF_FILE_HANDLE]
    s.word(OFF_FILE_HANDLE);
    s.emit(&[0x83, 0xfb, 0xff]); // cmp bx, -1
    s.branch(0x74, "cl_no_file");
    s.emit(&[0xb4, 0x3e, 0xcd, 0x21]); // mov ah, 3Eh; int 21h
    s.emit(&[0xc7, 0x06]); // mov word [OFF_FILE_HANDLE], 0xFFFF
    s.word(OFF_FILE_HANDLE);
    s.word(0xFFFF);
    s.label("cl_no_file");
    s.emit(&[0x80, 0x3e]); // cmp byte [OFF_A20_ENABLED], 0
    s.word(OFF_A20_ENABLED);
    s.emit(&[0x00]);
    s.branch(0x74, "cl_no_a20");
    s.emit(&[0xb4, 0x06, 0xff, 0x1e]); // mov ah, 06h; call far [OFF_XMS_ENTRY]
    s.word(OFF_XMS_ENTRY);
    s.emit(&[0xc6, 0x06]); // mov byte [OFF_A20_ENABLED], 0
    s.word(OFF_A20_ENABLED);
    s.emit(&[0x00]);
    s.label("cl_no_a20");
    s.emit(&[0x80, 0x3e]); // cmp byte [OFF_XMS_LOCKED], 0
    s.word(OFF_XMS_LOCKED);
    s.emit(&[0x00]);
    s.branch(0x74, "cl_no_lock");
    s.emit(&[0x8b, 0x16]); // mov dx, [OFF_XMS_HANDLE]
    s.word(OFF_XMS_HANDLE);
    s.emit(&[0xb4, 0x0d, 0xff, 0x1e]); // mov ah, 0Dh; call far [OFF_XMS_ENTRY]
    s.word(OFF_XMS_ENTRY);
    s.emit(&[0xc6, 0x06]); // mov byte [OFF_XMS_LOCKED], 0
    s.word(OFF_XMS_LOCKED);
    s.emit(&[0x00]);
    s.label("cl_no_lock");
    s.emit(&[0x8b, 0x16]); // mov dx, [OFF_XMS_HANDLE]
    s.word(OFF_XMS_HANDLE);
    s.emit(&[0x09, 0xd2]); // or dx, dx
    s.branch(0x74, "cl_done");
    s.emit(&[0xb4, 0x0a, 0xff, 0x1e]); // mov ah, 0Ah; call far [OFF_XMS_ENTRY]
    s.word(OFF_XMS_ENTRY);
    s.emit(&[0xc7, 0x06]); // mov word [OFF_XMS_HANDLE], 0
    s.word(OFF_XMS_HANDLE);
    s.word(0);
    s.label("cl_done");
    s.emit(&[0xc3]); // ret

    // ------------------------------------------------------------------
    // 3. 386+ PATH: Check Ring-0 Real Mode (`CR0.PE == 0`) & XMS 2.0
    // ------------------------------------------------------------------
    s.label("cpu_is_386");
    s.emit(&[0x0f, 0x01, 0xe0, 0xa8, 0x01]); // smsw ax; test al, 1
    s.branch(0x75, "fallback16"); // V86 / already in PM -> clean fallback to prog16!

    // Check XMS 2.0 driver via INT 2Fh AX=4300h -> AL == 0x80
    s.emit(&[0xb8, 0x00, 0x43, 0xcd, 0x2f, 0x3c, 0x80]);
    s.branch(0x75, "fallback16"); // No XMS (e.g. 640 KB machine!) -> fallback16!
    // Fetch XMS entry point ES:BX via INT 2Fh AX=4310h
    s.emit(&[0xb8, 0x10, 0x43, 0xcd, 0x2f]);
    s.emit(&[0x89, 0x1e]); // mov [OFF_XMS_ENTRY], bx
    s.word(OFF_XMS_ENTRY);
    s.emit(&[0x8c, 0x06]); // mov [OFF_XMS_ENTRY+2], es
    s.word(OFF_XMS_ENTRY + 2);
    s.emit(&[0x1e, 0x07]); // push ds; pop es (restore ES = LOAD_SEG)

    // Open our own .EXE via PSP:[0x002C] environment argv[0]
    s.emit(&[0x8e, 0x06]); // mov es, [OFF_PSP_SEG]
    s.word(OFF_PSP_SEG);
    s.emit(&[0x26, 0xa1, 0x2c, 0x00, 0x09, 0xc0]); // mov ax, es:[0x2C]; or ax, ax
    s.branch(0x74, "env_fail");
    s.emit(&[0x1e, 0x8e, 0xd8, 0x31, 0xf6, 0xb9, 0x00, 0x80]); // push ds; mov ds, ax; xor si,si; mov cx,0x8000
    s.label("env_scan");
    s.emit(&[0xac, 0x08, 0xc0]); // lodsb; or al, al
    s.branch(0x75, "env_next");
    s.emit(&[0x80, 0x3c, 0x00]); // cmp byte ptr [si], 0
    s.branch(0x74, "env_end");
    s.label("env_next");
    s.emit(&[0x49]); // dec cx
    s.branch(0x75, "env_scan");
    s.emit(&[0x1f]); // pop ds
    s.label("env_fail");
    s.emit(&[0x1e, 0x07]); // restore ES = DS
    s.relative(0xe9, "fallback16");

    s.label("env_end");
    s.emit(&[0x46, 0xad, 0x09, 0xc0]); // inc si; lodsw; or ax, ax
    s.branch(0x75, "env_open");
    s.emit(&[0x1f, 0x1e, 0x07]); // pop ds; restore es
    s.relative(0xe9, "fallback16");

    s.label("env_open");
    // DS:SI = ASCIIZ path of own .EXE! Open read-only (INT 21h AX=3D00h).
    s.emit(&[0x89, 0xf2, 0xb8, 0x00, 0x3d, 0xcd, 0x21, 0x1f, 0x1e, 0x07]); // mov dx,si; open; pop ds; es=ds
    s.branch(0x72, "fallback16");
    s.emit(&[0xa3]); // mov [OFF_FILE_HANDLE], ax
    s.word(OFF_FILE_HANDLE);

    // Seek to overlay offset (`OFF_CFG_OVERLAY_OFF`: u32 -> CX:DX)
    s.emit(&[0x89, 0xc3]); // mov bx, ax (handle)
    s.emit(&[0x8b, 0x16]); // mov dx, [OFF_CFG_OVERLAY_OFF]
    s.word(OFF_CFG_OVERLAY_OFF);
    s.emit(&[0x8b, 0x0e]); // mov cx, [OFF_CFG_OVERLAY_OFF + 2]
    s.word(OFF_CFG_OVERLAY_OFF + 2);
    s.emit(&[0xb8, 0x00, 0x42, 0xcd, 0x21]); // INT 21h AX=4200h (SEEK_SET)
    s.branch(0x72, "fallback16");

    // Read 32-byte HYB32 overlay header into bounce_seg:0000
    s.emit(&[0x1e, 0x8e, 0x1e]); // push ds; mov ds, [OFF_BOUNCE_SEG]
    s.word(OFF_BOUNCE_SEG);
    s.emit(&[0x31, 0xd2, 0xb9, 32, 0, 0xb4, 0x3f, 0xcd, 0x21, 0x1f]); // read 32 bytes; pop ds
    s.branch(0x72, "fallback16");
    s.emit(&[0x3d, 32, 0]);
    s.branch(0x75, "fallback16");

    // Verify HYB32 magic ("HYB32\x00\x01\x00") in bounce_seg:0000..0008
    s.emit(&[0x8e, 0x06]); // mov es, [OFF_BOUNCE_SEG]
    s.word(OFF_BOUNCE_SEG);
    for (ofs, word) in [
        (0u16, u16::from_le_bytes(*b"HY")),
        (2u16, u16::from_le_bytes(*b"B3")),
        (4u16, u16::from_le_bytes(*b"2\0")),
        (6u16, u16::from_le_bytes([1, 0])),
    ] {
        s.emit(&[0x26, 0x81, 0x3e]);
        s.word(ofs);
        s.word(word);
        s.branch(0x75, "fallback16");
    }
    // Extract entry_va (+8), prog32_size (+12), bss_size (+16) using 32-bit operand overrides (386 confirmed!)
    s.emit(&[0x66, 0x26, 0xa1, 8, 0, 0x66, 0xa3]); // mov eax, es:[8]; mov [OFF_ENTRY_VA], eax
    s.word(OFF_ENTRY_VA);
    s.emit(&[0x66, 0x26, 0xa1, 12, 0, 0x66, 0xa3]); // mov eax, es:[12]; mov [OFF_PROG32_SIZE], eax
    s.word(OFF_PROG32_SIZE);
    s.emit(&[0x66, 0x26, 0xa1, 16, 0, 0x66, 0xa3]); // mov eax, es:[16]; mov [OFF_BSS_SIZE], eax
    s.word(OFF_BSS_SIZE);
    s.emit(&[0x1e, 0x07]); // restore ES = DS

    // Compute bss_end = 0x1000 + prog32_size + bss_size, heap_base = align_up(bss_end, 4096)
    s.emit(&[0x66, 0xa1]); // mov eax, [OFF_PROG32_SIZE]
    s.word(OFF_PROG32_SIZE);
    s.emit(&[0x66, 0x05]); // add eax, 0x1000
    s.emit(&DOS32_ENTRY_ADDR.to_le_bytes());
    s.emit(&[0x66, 0x03, 0x06]); // add eax, [OFF_BSS_SIZE]
    s.word(OFF_BSS_SIZE);
    s.emit(&[0x66, 0xa3]); // mov [OFF_BSS_END], eax
    s.word(OFF_BSS_END);
    // heap_base = (bss_end + 4095) & !4095
    s.emit(&[
        0x66, 0x05, 0xff, 0x0f, 0, 0, 0x66, 0x25, 0x00, 0xf0, 0xff, 0xff, 0x66, 0xa3,
    ]);
    s.word(OFF_HEAP_BASE);
    // min_needed_kb = (heap_base + 65536 (stack) + 4096 (guard) + 65536 (min heap)) >> 10
    s.emit(&[0x66, 0x05]);
    s.emit(&(PM32_STACK_SIZE + PM32_STACK_GUARD + 65_536).to_le_bytes());
    s.emit(&[0x66, 0xc1, 0xe8, 10]); // shr eax, 10 -> EAX = min_needed_kb
    s.emit(&[0x66, 0x3d, 0x00, 0xf0, 0, 0]); // cmp eax, 61440 (sanity < 60 MiB)
    s.branch(0x73, "fallback16");
    s.emit(&[0x89, 0xc3]); // mov bx, ax (BX = min_needed_kb)

    // Query free XMS (AH = 0x08 -> AX = largest free block KiB)
    s.emit(&[0x53, 0xb4, 0x08, 0xff, 0x1e]); // push bx; mov ah, 08h; call far [OFF_XMS_ENTRY]
    s.word(OFF_XMS_ENTRY);
    s.emit(&[0x5b]); // pop bx (BX = min_needed_kb)
    // Subtract xms_reserve_kb from AX (leaving safety headroom for DOS/HIMEM/SMARTDRV)
    s.emit(&[0x2b, 0x06]); // sub ax, [OFF_CFG_XMS_RESERVE_KB]
    s.word(OFF_CFG_XMS_RESERVE_KB);
    s.branch(0x72, "fallback16"); // carry => not enough XMS!
    s.emit(&[0x25, 0xfc, 0xff]); // and ax, 0xFFFC (exact 4 KiB multiple for G=1 GDT limit!)
    s.emit(&[0x39, 0xd8]); // cmp ax, bx (alloc_kb >= min_needed_kb?)
    s.branch(0x72, "fallback16");
    s.emit(&[0xa3]); // mov [OFF_XMS_KB], ax
    s.word(OFF_XMS_KB);

    // Allocate XMS block (AH = 0x09, DX = alloc_kb -> AX=1, DX=handle)
    s.emit(&[0x89, 0xc2, 0xb4, 0x09, 0xff, 0x1e]);
    s.word(OFF_XMS_ENTRY);
    s.emit(&[0x3d, 1, 0]);
    s.branch(0x75, "fallback16");
    s.emit(&[0x89, 0x16]); // mov [OFF_XMS_HANDLE], dx
    s.word(OFF_XMS_HANDLE);

    // Lock XMS handle (AH = 0x0C, DX = handle -> AX=1, DX:BX = 32-bit phys base)
    s.emit(&[0xb4, 0x0c, 0xff, 0x1e]);
    s.word(OFF_XMS_ENTRY);
    s.emit(&[0x3d, 1, 0]);
    s.branch(0x75, "fallback16");
    s.emit(&[0x89, 0x1e]); // mov [OFF_XMS_BASE], bx
    s.word(OFF_XMS_BASE);
    s.emit(&[0x89, 0x16]); // mov [OFF_XMS_BASE+2], dx
    s.word(OFF_XMS_BASE + 2);
    s.emit(&[0xc6, 0x06]); // mov byte [OFF_XMS_LOCKED], 1
    s.word(OFF_XMS_LOCKED);
    s.emit(&[0x01]);

    // Local Enable A20 (AH = 0x05 -> AX=1)
    s.emit(&[0xb4, 0x05, 0xff, 0x1e]);
    s.word(OFF_XMS_ENTRY);
    s.emit(&[0x3d, 1, 0]);
    s.branch(0x75, "fallback16");
    s.emit(&[0xc6, 0x06]); // mov byte [OFF_A20_ENABLED], 1
    s.word(OFF_A20_ENABLED);
    s.emit(&[0x01]);

    // Compute stack_top = alloc_kb << 10, stack_bottom = stack_top - 65536, heap_end = stack_bottom - 4096
    s.emit(&[0x66, 0x0f, 0xb7, 0x06]); // movzx eax, word [OFF_XMS_KB]
    s.word(OFF_XMS_KB);
    s.emit(&[0x66, 0xc1, 0xe0, 10, 0x66, 0xa3]); // shl eax, 10; mov [OFF_STACK_TOP], eax
    s.word(OFF_STACK_TOP);
    s.emit(&[0x66, 0x2d]); // sub eax, PM32_STACK_SIZE
    s.emit(&PM32_STACK_SIZE.to_le_bytes());
    s.emit(&[0x66, 0xa3]); // mov [OFF_STACK_BOTTOM], eax
    s.word(OFF_STACK_BOTTOM);
    s.emit(&[0x66, 0x2d]); // sub eax, PM32_STACK_GUARD
    s.emit(&PM32_STACK_GUARD.to_le_bytes());
    s.emit(&[0x66, 0xa3]); // mov [OFF_HEAP_END], eax
    s.word(OFF_HEAP_END);

    // ------------------------------------------------------------------
    // 4. Stream `prog32` from open file handle into XMS at `0x0000_1000`
    // ------------------------------------------------------------------
    s.emit(&[0x66, 0xa1]); // mov eax, [OFF_PROG32_SIZE]
    s.word(OFF_PROG32_SIZE);
    s.emit(&[0x66, 0xa3]); // mov [OFF_STREAM_REM], eax
    s.word(OFF_STREAM_REM);
    s.emit(&[0x66, 0xc7, 0x06]); // mov dword [OFF_CUR_XMS_OFF], DOS32_ENTRY_ADDR
    s.word(OFF_CUR_XMS_OFF);
    s.emit(&DOS32_ENTRY_ADDR.to_le_bytes());

    s.label("stream_loop");
    s.emit(&[0x66, 0xa1]); // mov eax, [OFF_STREAM_REM]
    s.word(OFF_STREAM_REM);
    s.emit(&[0x66, 0x85, 0xc0]); // test eax, eax
    s.branch(0x74, "stream_done");
    // CX = min(rem, 4096)
    s.emit(&[0x66, 0x3d, 0x00, 0x10, 0, 0]); // cmp eax, 4096
    s.branch(0x76, "stream_len_ok");
    s.emit(&[0xb8, 0x00, 0x10]); // mov ax, 4096
    s.label("stream_len_ok");
    s.emit(&[0x89, 0xc1]); // mov cx, ax (chunk len <= 4096)
    // Read CX bytes into bounce_seg:0000
    s.emit(&[0x51]); // push cx
    s.emit(&[0x8b, 0x1e]); // mov bx, [OFF_FILE_HANDLE]
    s.word(OFF_FILE_HANDLE);
    s.emit(&[0x1e, 0x8e, 0x1e]); // push ds; mov ds, [OFF_BOUNCE_SEG]
    s.word(OFF_BOUNCE_SEG);
    s.emit(&[0x31, 0xd2, 0xb4, 0x3f, 0xcd, 0x21, 0x1f]); // xor dx,dx; read; pop ds
    s.emit(&[0x59]); // pop cx
    s.branch(0x72, "fallback16");
    s.emit(&[0x39, 0xc8]); // cmp ax, cx
    s.branch(0x75, "fallback16");

    // XMS Move (AH = 0x0B): round length up to even if odd last chunk
    s.emit(&[0x51]); // push cx (save exact chunk)
    s.emit(&[0x89, 0xc8, 0x40, 0x24, 0xfe]); // mov ax, cx; inc ax; and al, 0xFE (even!)
    s.emit(&[0x66, 0x0f, 0xb7, 0xc0, 0x66, 0xa3]); // movzx eax, ax; mov [OFF_XMS_EMM+0], eax
    s.word(OFF_XMS_EMM);
    s.emit(&[0xc7, 0x06]); // src_handle = 0
    s.word(OFF_XMS_EMM + 4);
    s.word(0);
    s.emit(&[0xc7, 0x06]); // src_off = 0
    s.word(OFF_XMS_EMM + 6);
    s.word(0);
    s.emit(&[0xa1]); // mov ax, [OFF_BOUNCE_SEG]; mov [OFF_XMS_EMM+8], ax
    s.word(OFF_BOUNCE_SEG);
    s.emit(&[0xa3]);
    s.word(OFF_XMS_EMM + 8);
    s.emit(&[0xa1]); // dst_handle = [OFF_XMS_HANDLE]
    s.word(OFF_XMS_HANDLE);
    s.emit(&[0xa3]);
    s.word(OFF_XMS_EMM + 10);
    s.emit(&[0x66, 0xa1]); // dst_off = [OFF_CUR_XMS_OFF]
    s.word(OFF_CUR_XMS_OFF);
    s.emit(&[0x66, 0xa3]);
    s.word(OFF_XMS_EMM + 12);
    s.emit(&[0xbe]); // mov si, OFF_XMS_EMM
    s.word(OFF_XMS_EMM);
    s.emit(&[0xb4, 0x0b, 0xff, 0x1e]); // mov ah, 0Bh; call far [OFF_XMS_ENTRY]
    s.word(OFF_XMS_ENTRY);
    s.emit(&[0x59]); // pop cx
    s.emit(&[0x3d, 1, 0]);
    s.branch(0x75, "fallback16");

    // Advance CUR_XMS_OFF += cx, STREAM_REM -= cx
    s.emit(&[0x66, 0x0f, 0xb7, 0xc1]); // movzx eax, cx
    s.emit(&[0x66, 0x01, 0x06]); // add [OFF_CUR_XMS_OFF], eax
    s.word(OFF_CUR_XMS_OFF);
    s.emit(&[0x66, 0x29, 0x06]); // sub [OFF_STREAM_REM], eax
    s.word(OFF_STREAM_REM);
    s.relative(0xe9, "stream_loop");

    s.label("stream_done");
    // Close our .EXE file handle cleanly now that prog32 is in XMS!
    s.emit(&[0x8b, 0x1e]);
    s.word(OFF_FILE_HANDLE);
    s.emit(&[0xb4, 0x3e, 0xcd, 0x21]);
    s.emit(&[0xc7, 0x06]);
    s.word(OFF_FILE_HANDLE);
    s.word(0xFFFF);

    // ------------------------------------------------------------------
    // 5. Probe x87 (non-wait -> CW 0x037F), query free conv RAM,
    //    populate GDT + Dos32BootInfo + patched PM32 trampolines in XMS!
    // ------------------------------------------------------------------
    s.emit(&[0xc6, 0x06]); // mov byte [OFF_HAS_X87], 0
    s.word(OFF_HAS_X87);
    s.emit(&[0x00]);
    s.emit(&[0xc7, 0x06]); // mov word [OFF_X87_SCRATCH], 0x5A5A
    s.word(OFF_X87_SCRATCH);
    s.word(0x5A5A);
    s.emit(&[0xdb, 0xe3, 0x90, 0x90, 0x90, 0x90, 0xdd, 0x3e]); // fninit; nops; fnstsw [scratch]
    s.word(OFF_X87_SCRATCH);
    s.emit(&[0x90, 0x90, 0x90, 0x90, 0x80, 0x3e]); // cmp byte [scratch], 0
    s.word(OFF_X87_SCRATCH);
    s.emit(&[0x00]);
    s.branch(0x75, "h_x87_done");
    s.emit(&[0xd9, 0x3e]); // fnstcw [scratch]
    s.word(OFF_X87_SCRATCH);
    s.emit(&[0x90, 0x90, 0x90, 0x90, 0xa1]);
    s.word(OFF_X87_SCRATCH);
    s.emit(&[0x25, 0x3f, 0x10, 0x3d, 0x3f, 0x00]); // and ax, 0x103F; cmp ax, 0x003F
    s.branch(0x75, "h_x87_done");
    s.emit(&[0xc7, 0x06]); // mov word [scratch], 0x037F
    s.word(OFF_X87_SCRATCH);
    s.word(0x037F);
    s.emit(&[0xd9, 0x2e]); // fldcw [scratch]
    s.word(OFF_X87_SCRATCH);
    s.emit(&[0xc6, 0x06]); // mov byte [OFF_HAS_X87], 1
    s.word(OFF_HAS_X87);
    s.emit(&[0x01]);
    s.label("h_x87_done");

    // Shrink conventional MCB to just launcher + scratch (freeing rest of 640 KB RAM!)
    s.emit(&[0x8e, 0x06]); // mov es, [OFF_PSP_SEG]
    s.word(OFF_PSP_SEG);
    s.emit(&[0x8b, 0x1e]); // mov bx, [OFF_CFG_SCRATCH_PARA]
    s.word(OFF_CFG_SCRATCH_PARA);
    s.emit(&[0x81, 0xc3]); // add bx, 16 + SCRATCH_MIN_PARAS
    s.word((16 + SCRATCH_MIN_PARAS) as u16);
    s.emit(&[0xb4, 0x4a, 0xcd, 0x21]); // INT 21h/4Ah

    // Query free conventional RAM (INT 21h/48h BX=0xFFFF -> BX = largest free paras)
    s.emit(&[0xbb, 0xff, 0xff, 0xb4, 0x48, 0xcd, 0x21]);
    s.emit(&[0xc1, 0xeb, 6, 0x89, 0x1e]); // shr bx, 6 (paras -> KiB); mov [OFF_CONV_FREE_KB], bx
    s.word(OFF_CONV_FREE_KB);

    // Compute rm_linear = (LOAD_SEG as u32) << 4
    s.emit(&[0x66, 0x0f, 0xb7, 0x06]); // movzx eax, word [OFF_LOAD_SEG]
    s.word(OFF_LOAD_SEG);
    s.emit(&[0x66, 0xc1, 0xe0, 4, 0x66, 0xa3]); // shl eax, 4; mov [OFF_RM_LINEAR], eax
    s.word(OFF_RM_LINEAR);
    // GDTR base = rm_linear + OFF_GDT
    s.emit(&[0x66, 0x05]);
    s.emit(&u32::from(OFF_GDT).to_le_bytes());
    s.emit(&[0x66, 0xa3]);
    s.word(OFF_GDTR + 2);

    // Patch trampoline header in-place inside LOAD_SEG before copying trampoline to XMS!
    //   tramp[+0] = rm_linear, tramp[+4] = bounce_seg << 4, tramp[+8] = bounce_seg
    s.emit(&[0x8b, 0x1e]); // mov bx, [OFF_CFG_TRAMP_OFF]
    s.word(OFF_CFG_TRAMP_OFF);
    s.emit(&[0x66, 0xa1]); // mov eax, [OFF_RM_LINEAR]
    s.word(OFF_RM_LINEAR);
    s.emit(&[0x66, 0x89, 0x07]); // mov [bx+0], eax
    s.emit(&[0x66, 0x0f, 0xb7, 0x06]); // movzx eax, word [OFF_BOUNCE_SEG]
    s.word(OFF_BOUNCE_SEG);
    s.emit(&[0x89, 0x47, 8]); // mov [bx+8], ax (bounce_seg)
    s.emit(&[0x66, 0xc1, 0xe0, 4, 0x66, 0x89, 0x47, 4]); // shl eax, 4; mov [bx+4], eax

    // Copy PM32 trampoline blob from LOAD_SEG:[OFF_CFG_TRAMP_OFF] -> XMS:0x0000_0900
    s.emit(&[0x66, 0x0f, 0xb7, 0x06]); // movzx eax, word [OFF_CFG_TRAMP_LEN]
    s.word(OFF_CFG_TRAMP_LEN);
    s.emit(&[0x66, 0xa3]);
    s.word(OFF_XMS_EMM);
    s.emit(&[0xc7, 0x06]); // src_handle = 0
    s.word(OFF_XMS_EMM + 4);
    s.word(0);
    s.emit(&[0xa1]); // src_off = [OFF_CFG_TRAMP_OFF]
    s.word(OFF_CFG_TRAMP_OFF);
    s.emit(&[0xa3]);
    s.word(OFF_XMS_EMM + 6);
    s.emit(&[0xa1]); // src_seg = [OFF_LOAD_SEG]
    s.word(OFF_LOAD_SEG);
    s.emit(&[0xa3]);
    s.word(OFF_XMS_EMM + 8);
    s.emit(&[0xa1]); // dst_handle = [OFF_XMS_HANDLE]
    s.word(OFF_XMS_HANDLE);
    s.emit(&[0xa3]);
    s.word(OFF_XMS_EMM + 10);
    s.emit(&[0x66, 0xc7, 0x06]); // dst_off = DOS32_TRAMP_BASE_ADDR (0x900)
    s.word(OFF_XMS_EMM + 12);
    s.emit(&DOS32_TRAMP_BASE_ADDR.to_le_bytes());
    s.emit(&[0xbe]);
    s.word(OFF_XMS_EMM);
    s.emit(&[0xb4, 0x0b, 0xff, 0x1e]);
    s.word(OFF_XMS_ENTRY);
    s.emit(&[0x3d, 1, 0]);
    s.branch(0x75, "fallback16");

    // Populate Dos32BootInfo (112 B) in bounce_seg:0000 and move to XMS:0x0000_0800!
    s.emit(&[0x8e, 0x06]); // mov es, [OFF_BOUNCE_SEG]
    s.word(OFF_BOUNCE_SEG);
    s.emit(&[
        0x31,
        0xff,
        0x31,
        0xc0,
        0xb9,
        (DOS32_BOOT_INFO_SIZE / 2) as u8,
        0,
        0xf3,
        0xab,
    ]);
    // Write fixed constants & runtime fields into ES:0000..0070
    let emit_es_u32_imm = |s: &mut Segment, ofs: u16, val: u32| {
        s.emit(&[0x66, 0x26, 0xc7, 0x06]);
        s.word(ofs);
        s.emit(&val.to_le_bytes());
    };
    let emit_es_u32_from = |s: &mut Segment, dst_ofs: u16, src_ofs: u16| {
        s.emit(&[0x66, 0xa1]);
        s.word(src_ofs);
        s.emit(&[0x66, 0x26, 0xa3]);
        s.word(dst_ofs);
    };
    emit_es_u32_imm(&mut s, 0x00, DOS32_BOOT_MAGIC);
    emit_es_u32_imm(&mut s, 0x04, 1); // version = 1
    emit_es_u32_from(&mut s, 0x08, OFF_ENTRY_VA);
    emit_es_u32_from(&mut s, 0x0C, OFF_PROG32_SIZE);
    emit_es_u32_from(&mut s, 0x10, OFF_BSS_END);
    emit_es_u32_from(&mut s, 0x14, OFF_HEAP_BASE);
    emit_es_u32_from(&mut s, 0x18, OFF_HEAP_END);
    emit_es_u32_from(&mut s, 0x1C, OFF_STACK_TOP);
    emit_es_u32_from(&mut s, 0x20, OFF_STACK_BOTTOM);
    emit_es_u32_from(&mut s, 0x24, OFF_XMS_BASE);
    // +0x28: xms_kb (u32), +0x2C: conv_free_kb (u32)
    s.emit(&[0x66, 0x0f, 0xb7, 0x06]);
    s.word(OFF_XMS_KB);
    s.emit(&[0x66, 0x26, 0xa3, 0x28, 0]);
    s.emit(&[0x66, 0x0f, 0xb7, 0x06]);
    s.word(OFF_CONV_FREE_KB);
    s.emit(&[0x66, 0x26, 0xa3, 0x2c, 0]);
    // +0x30: psp_seg (u16), +0x32: bounce_seg (u16), +0x34: bounce_size (u32)
    s.emit(&[0xa1]);
    s.word(OFF_PSP_SEG);
    s.emit(&[0x26, 0xa3, 0x30, 0]);
    s.emit(&[0xa1]);
    s.word(OFF_BOUNCE_SEG);
    s.emit(&[0x26, 0xa3, 0x32, 0]);
    emit_es_u32_imm(&mut s, 0x34, BOUNCE_SIZE);
    // +0x38: has_x87 (u8), +0x39: is_pm32 = 1 (u8)
    s.emit(&[0xa0]);
    s.word(OFF_HAS_X87);
    s.emit(&[0x26, 0xa2, 0x38, 0, 0x26, 0xc6, 0x06, 0x39, 0, 1]);
    // +0x3C..+0x6C: 13 trampoline function VAs
    for (idx, &fn_va) in tramp.fn_vas.iter().enumerate() {
        emit_es_u32_imm(&mut s, 0x3C + (idx as u16) * 4, fn_va);
    }
    s.emit(&[0x1e, 0x07]); // restore ES = DS

    // Move Dos32BootInfo (112 B) bounce_seg:0000 -> XMS:0x0000_0800
    s.emit(&[0x66, 0xc7, 0x06]);
    s.word(OFF_XMS_EMM);
    s.emit(&(DOS32_BOOT_INFO_SIZE as u32).to_le_bytes());
    s.emit(&[0xc7, 0x06]);
    s.word(OFF_XMS_EMM + 4);
    s.word(0);
    s.emit(&[0xc7, 0x06]);
    s.word(OFF_XMS_EMM + 6);
    s.word(0);
    s.emit(&[0xa1]);
    s.word(OFF_BOUNCE_SEG);
    s.emit(&[0xa3]);
    s.word(OFF_XMS_EMM + 8);
    s.emit(&[0xa1]);
    s.word(OFF_XMS_HANDLE);
    s.emit(&[0xa3]);
    s.word(OFF_XMS_EMM + 10);
    s.emit(&[0x66, 0xc7, 0x06]);
    s.word(OFF_XMS_EMM + 12);
    s.emit(&DOS32_BOOT_INFO_ADDR.to_le_bytes());
    s.emit(&[0xbe]);
    s.word(OFF_XMS_EMM);
    s.emit(&[0xb4, 0x0b, 0xff, 0x1e]);
    s.word(OFF_XMS_ENTRY);
    s.emit(&[0x3d, 1, 0]);
    s.branch(0x75, "fallback16");

    // ------------------------------------------------------------------
    // 6. Build 6-Entry GDT at OFF_GDT (`0x0090`)
    //    0x00: null
    //    0x08: 32-bit Code (base = xms_base, limit = (xms_kb >> 2) - 1, G=1 D=1, 0x9A)
    //    0x10: 32-bit Data (base = xms_base, limit = (xms_kb >> 2) - 1, G=1 B=1, 0x92)
    //    0x18: 32-bit 4 GiB flat Data (base = 0, limit = 0xFFFFF, G=1 B=1, 0x92)
    //    0x20: 16-bit RM-compat Code (base = rm_linear, limit = 0xFFFF, G=0 D=0, 0x9A)
    //    0x28: 16-bit RM-compat Data (base = rm_linear, limit = 0xFFFF, G=0 B=0, 0x92)
    // ------------------------------------------------------------------
    // Static descriptor 0x18 (4 GiB zero-based flat data): FF FF 00 00 00 92 CF 00
    s.bytes[OFF_GDT as usize + 0x18..OFF_GDT as usize + 0x20]
        .copy_from_slice(&[0xff, 0xff, 0x00, 0x00, 0x00, 0x92, 0xcf, 0x00]);
    // Fill 0x08 & 0x10 dynamically: limit_pages = (xms_kb >> 2) - 1 (always <= 0x3FFF < 64K!)
    s.emit(&[0xa1]); // mov ax, [OFF_XMS_KB]
    s.word(OFF_XMS_KB);
    s.emit(&[0xc1, 0xe8, 2, 0x48]); // shr ax, 2; dec ax (AX = limit_low16; high 4 bits = 0)
    // Descriptor 0x08 & 0x10 limit[0..15]
    s.emit(&[0xa3]);
    s.word(OFF_GDT + 0x08);
    s.emit(&[0xa3]);
    s.word(OFF_GDT + 0x10);
    // Base = [OFF_XMS_BASE] (EAX -> base_lo16 in AX, base_mid8 in DL, base_hi8 in DH)
    s.emit(&[0xa1]);
    s.word(OFF_XMS_BASE);
    s.emit(&[0x8b, 0x16]);
    s.word(OFF_XMS_BASE + 2);
    for (desc_off, access) in [(OFF_GDT + 0x08, 0x9Au8), (OFF_GDT + 0x10, 0x92u8)] {
        s.emit(&[0xa3]); // base[0..15]
        s.word(desc_off + 2);
        s.emit(&[0x88, 0x16]); // base[16..23] = DL
        s.word(desc_off + 4);
        s.emit(&[0xc6, 0x06]); // access
        s.word(desc_off + 5);
        s.emit(&[access]);
        s.emit(&[0xc6, 0x06]); // gran = 0xC0 (G=1, D/B=1, limit[16..19]=0)
        s.word(desc_off + 6);
        s.emit(&[0xc0]);
        s.emit(&[0x88, 0x36]); // base[24..31] = DH
        s.word(desc_off + 7);
    }
    // Fill 0x20 & 0x28 dynamically: base = [OFF_RM_LINEAR], limit = 0xFFFF, gran = 0x00
    s.emit(&[0xa1]);
    s.word(OFF_RM_LINEAR);
    s.emit(&[0x8b, 0x16]);
    s.word(OFF_RM_LINEAR + 2);
    for (desc_off, access) in [(OFF_GDT + 0x20, 0x9Au8), (OFF_GDT + 0x28, 0x92u8)] {
        s.emit(&[0xc7, 0x06]); // limit = 0xFFFF
        s.word(desc_off);
        s.word(0xFFFF);
        s.emit(&[0xa3]); // base[0..15]
        s.word(desc_off + 2);
        s.emit(&[0x88, 0x16]); // base[16..23] = DL
        s.word(desc_off + 4);
        s.emit(&[0xc6, 0x06]); // access
        s.word(desc_off + 5);
        s.emit(&[access]);
        s.emit(&[0xc6, 0x06]); // gran = 0x00 (16-bit byte-granular)
        s.word(desc_off + 6);
        s.emit(&[0x00]);
        s.emit(&[0x88, 0x36]); // base[24..31] = DH
        s.word(desc_off + 7);
    }

    // Patch the real-mode reentry far-jump segment word with [OFF_LOAD_SEG]!
    // (Patched below once `rm_reentry_jmp_seg` offset is known!)
    s.emit(&[0xa1]);
    s.word(OFF_LOAD_SEG);
    s.emit(&[0xa3]);
    let patch_rm_jmp_seg_target = s.bytes.len();
    s.word(0);

    // ------------------------------------------------------------------
    // 7. Enter 32-Bit Protected Mode (Initial Launch -> `pm32_entry`)!
    // ------------------------------------------------------------------
    s.emit(&[
        0xfa, // cli
        0x66, 0x0f, 0x01, 0x16, // lgdt [OFF_GDTR] (32-bit base!)
    ]);
    s.word(OFF_GDTR);
    s.emit(&[
        0x0f, 0x20, 0xc0, // mov eax, cr0
        0x0c, 0x01, // or al, 1 (PE = 1)
        0x0f, 0x22, 0xc0, // mov cr0, eax
        0x66, 0xea, // jmp far dword 0x0008 : pm32_entry_va
    ]);
    s.emit(&tramp.entry_va.to_le_bytes());
    s.word(0x0008);

    // ------------------------------------------------------------------
    // 8. 16-Bit Protected Mode -> Real Mode Transition (`0x20:pm16_to_rm`)
    // ------------------------------------------------------------------
    let pm16_to_rm_off = s.bytes.len() as u32;
    s.label("pm16_to_rm");
    s.emit(&[
        0xb8, 0x28, 0x00, // mov ax, 0x28 (16-bit RM-compat data, base=rm_linear, limit=64K)
        0x8e, 0xd8, // mov ds, ax
        0x8e, 0xc0, // mov es, ax
        0x8e, 0xe0, // mov fs, ax
        0x8e, 0xe8, // mov gs, ax
        0x8e, 0xd0, // mov ss, ax
        0x66, 0x0f, 0x01, 0x1e, // lidt [OFF_RM_IDTR] (0000:03FF)
    ]);
    s.word(OFF_RM_IDTR);
    s.emit(&[
        0x0f, 0x20, 0xc0, // mov eax, cr0
        0x24, 0xfe, // and al, 0xFE (PE = 0!)
        0x0f, 0x22, 0xc0, // mov cr0, eax
        0xea, // jmp far LOAD_SEG : rm_reentry
    ]);
    let rm_reentry_jmp_off = s.bytes.len();
    s.word(0); // patched to rm_reentry
    let rm_reentry_jmp_seg = s.bytes.len();
    s.word(0); // patched at runtime to LOAD_SEG!

    // ------------------------------------------------------------------
    // 9. Real Mode Service Dispatcher (`rm_reentry`)
    // ------------------------------------------------------------------
    let rm_reentry_pos = s.bytes.len() as u16;
    s.label("rm_reentry");
    s.emit(&[
        0x8c, 0xc8, // mov ax, cs (= LOAD_SEG)
        0x8e, 0xd8, // mov ds, ax
        0x8e, 0xc0, // mov es, ax
        0x8e, 0xe0, // mov fs, ax
        0x8e, 0xe8, // mov gs, ax
        0x8b, 0x16, // mov dx, [OFF_BOUNCE_SEG]
    ]);
    s.word(OFF_BOUNCE_SEG);
    s.emit(&[0x8e, 0xd2, 0xbc]); // mov ss, dx; mov sp, RM_STACK_TOP (IF still 0!)
    s.word(RM_STACK_TOP);
    s.emit(&[0xfc, 0xfb]); // cld; sti!

    // Dispatch [OFF_GATE_OP]: 0=exit, 1=int21, 2=int10, 3=int16, 4=int1a
    s.emit(&[0xa1]);
    s.word(OFF_GATE_OP);
    s.emit(&[0x09, 0xc0]);
    s.branch(0x74, "rm_do_exit");
    s.emit(&[0x3d, 1, 0]);
    s.branch(0x74, "rm_do_int21");
    s.emit(&[0x3d, 2, 0]);
    s.branch(0x74, "rm_do_int10");
    s.emit(&[0x3d, 3, 0]);
    s.branch(0x74, "rm_do_int16");
    s.emit(&[0x3d, 4, 0]);
    s.branch(0x74, "rm_do_int1a");
    s.relative(0xe9, "rm_return_pm32");

    // Clean Exit from PM32 -> RM16 -> A20 off -> XMS unlock+free -> INT 21h/4Ch!
    s.label("rm_do_exit");
    s.relative(0xe8, "cleanup_resources");
    s.emit(&[0xa0]); // mov al, byte [OFF_GATE_ARG]
    s.word(OFF_GATE_ARG);
    s.emit(&[0xb4, 0x4c, 0xcd, 0x21]); // mov ah, 4Ch; int 21h

    // Emit 4 interrupt dispatchers matching RT.OBJ semantics (0 DS/ES -> BOUNCE_SEG!)
    for (lbl, vec) in [
        ("rm_do_int21", 0x21u8),
        ("rm_do_int10", 0x10u8),
        ("rm_do_int16", 0x16u8),
        ("rm_do_int1a", 0x1au8),
    ] {
        s.label(lbl);
        emit_rm_gate_int(&mut s, vec);
        s.relative(0xe9, "rm_return_pm32");
    }

    // Re-enter 32-bit Protected Mode -> `0x08:pm32_resume_va`!
    s.label("rm_return_pm32");
    s.emit(&[
        0xfa, // cli
        0x66, 0x0f, 0x01, 0x16, // lgdt [OFF_GDTR]
    ]);
    s.word(OFF_GDTR);
    s.emit(&[
        0x0f, 0x20, 0xc0, // mov eax, cr0
        0x0c, 0x01, // or al, 1
        0x0f, 0x22, 0xc0, // mov cr0, eax
        0x66, 0xea, // jmp far dword 0x0008 : pm32_resume_va
    ]);
    s.emit(&tramp.resume_va.to_le_bytes());
    s.word(0x0008);

    // Patch trampoline's `pm16_to_rm` far-jump target now that `pm16_to_rm_off` is known!
    write_u32(
        &mut tramp.bytes,
        tramp.pm16_far_jmp_off_patch,
        pm16_to_rm_off,
    );

    // Patch RM reentry offset & runtime seg patch target in launcher before resolving branches!
    write_u16(&mut s.bytes, rm_reentry_jmp_off, rm_reentry_pos);
    write_u16(
        &mut s.bytes,
        patch_rm_jmp_seg_target,
        rm_reentry_jmp_seg as u16,
    );

    // Resolve all internal 16-bit branches in launcher!
    let mut launcher = s
        .resolve()
        .map_err(|e| LinkError::new(50, format!("internal hybrid launcher error: {e}")))?;

    // Append the PM32 trampoline binary blob right after launcher code (2-byte aligned).
    if launcher.len() % 2 != 0 {
        launcher.push(0x90);
    }
    let tramp_off = u16::try_from(launcher.len())
        .map_err(|_| LinkError::new(50, "hybrid launcher exceeds 64 KiB"))?;
    let tramp_len = tramp.bytes.len() as u16;
    launcher.extend_from_slice(&tramp.bytes);

    Ok(LauncherBlob {
        bytes: launcher,
        tramp_off,
        tramp_len,
    })
}

/// Emits RM16 interrupt execution on `DS:[OFF_GATE_REGS]` (with `DS == LOAD_SEG`, `SS == BOUNCE_SEG`),
/// defaulting `regs.ds == 0` / `regs.es == 0` to `BOUNCE_SEG`, capturing `FLAGS` immediately via
/// `PUSHF`, storing ALL returned regs (`AX..DI, BP, DS, ES, FLAGS`) back into `LOAD_SEG:[OFF_GATE_REGS]`,
/// and restoring `DS = ES = LOAD_SEG`, `CLD`! Survives `BP`/`ES`/`DS` clobbering cleanly.
fn emit_rm_gate_int(s: &mut Segment, vector: u8) {
    // Save LOAD_SEG on stack (at SS:SP) so we can reload it after INT clobbers DS/BP/ES!
    s.emit(&[0x1e]); // push ds (LOAD_SEG)
    // Load target DS (default BOUNCE_SEG if 0) and push for pop ds right before INT.
    s.emit(&[0xa1]);
    s.word(OFF_GATE_REGS + 14);
    s.emit(&[0x09, 0xc0, 0x75, 0x03, 0xa1]);
    s.word(OFF_BOUNCE_SEG);
    s.emit(&[0x50]); // push target_ds
    // Load target ES (default BOUNCE_SEG if 0).
    s.emit(&[0xa1]);
    s.word(OFF_GATE_REGS + 16);
    s.emit(&[0x09, 0xc0, 0x75, 0x03, 0xa1]);
    s.word(OFF_BOUNCE_SEG);
    s.emit(&[0x8e, 0xc0]); // mov es, ax
    // Load AX, BX, CX, DX, DI, BP, SI from LOAD_SEG:[OFF_GATE_REGS]
    s.emit(&[0xa1]);
    s.word(OFF_GATE_REGS);
    s.emit(&[0x8b, 0x1e]);
    s.word(OFF_GATE_REGS + 2);
    s.emit(&[0x8b, 0x0e]);
    s.word(OFF_GATE_REGS + 4);
    s.emit(&[0x8b, 0x16]);
    s.word(OFF_GATE_REGS + 6);
    s.emit(&[0x8b, 0x3e]);
    s.word(OFF_GATE_REGS + 10);
    s.emit(&[0x8b, 0x2e]);
    s.word(OFF_GATE_REGS + 12);
    s.emit(&[0x8b, 0x36]);
    s.word(OFF_GATE_REGS + 8);
    s.emit(&[0x1f, 0xcd, vector]); // pop ds; int vector
    // Immediately capture FLAGS, DS, BP, SI on stack!
    s.emit(&[
        0x9c, // pushf
        0x1e, // push ds (ret DS)
        0x55, // push bp (ret BP)
        0x56, // push si (ret SI)
        0x89, 0xe5, // mov bp, sp
        // [bp+0]=ret SI, [bp+2]=ret BP, [bp+4]=ret DS, [bp+6]=ret FLAGS, [bp+8]=saved LOAD_SEG
        0x8e, 0x5e, 8, // mov ds, [bp+8] ; restore DS = LOAD_SEG!
    ]);
    s.emit(&[0xa3]);
    s.word(OFF_GATE_REGS);
    s.emit(&[0x89, 0x1e]);
    s.word(OFF_GATE_REGS + 2);
    s.emit(&[0x89, 0x0e]);
    s.word(OFF_GATE_REGS + 4);
    s.emit(&[0x89, 0x16]);
    s.word(OFF_GATE_REGS + 6);
    s.emit(&[0x8b, 0x46, 0, 0xa3]); // ret SI
    s.word(OFF_GATE_REGS + 8);
    s.emit(&[0x89, 0x3e]); // ret DI
    s.word(OFF_GATE_REGS + 10);
    s.emit(&[0x8b, 0x46, 2, 0xa3]); // ret BP
    s.word(OFF_GATE_REGS + 12);
    s.emit(&[0x8b, 0x46, 4, 0xa3]); // ret DS
    s.word(OFF_GATE_REGS + 14);
    s.emit(&[0x8c, 0x06]); // ret ES
    s.word(OFF_GATE_REGS + 16);
    s.emit(&[0x8b, 0x46, 6, 0xa3]); // ret FLAGS
    s.word(OFF_GATE_REGS + 18);
    s.emit(&[
        0x83, 0xc4, 8,    // add sp, 8 (pop ret SI, BP, DS, FLAGS)
        0x1f, // pop ds (LOAD_SEG)
        0x1e, 0x07, // push ds; pop es (ES = LOAD_SEG)
        0xfc, // cld
    ]);
}

// ============================================================================
// Public Hybrid Fat MZ Builder
// ============================================================================

/// Builds a single hybrid fat MZ `.EXE` combining `prog16_mz` (16-bit fallback) and
/// `prog32_img` (32-bit ELF32 or raw flat `.bin` stored as a zero-640KB-overhead MZ overlay).
pub fn build_hybrid(
    prog16_mz: &[u8],
    prog32_img: &[u8],
    opts: &HybridOptions,
) -> Result<(Vec<u8>, HybridStats), LinkError> {
    let p16 = parse_prog16_mz(prog16_mz)?;
    let p32 = parse_prog32_elf_or_bin(prog32_img, opts.bss32)?;

    let tramp = build_pm32_trampolines()?;
    let mut launcher = build_launcher(tramp)?;

    let stub_paras = launcher.bytes.len().div_ceil(16);
    launcher.bytes.resize(stub_paras * 16, 0);

    let reloc_bytes_len = p16.relocs.len() * 4;
    let reloc_paras = reloc_bytes_len.div_ceil(16);
    let reloc_para = stub_paras;
    let prog16_para = reloc_para + reloc_paras;
    let prog16_payload_paras = p16.payload.len() / 16;

    // Outer MZ header = 32 bytes (2 paras), 0 relocations.
    let hdr_bytes = 32usize;
    let raw_load_bytes = (prog16_para + prog16_payload_paras) * 16;
    let overlay_offset = align_up(hdr_bytes + raw_load_bytes, 512);
    let load_module_bytes = overlay_offset - hdr_bytes;
    let scratch_para = load_module_bytes / 16;

    let prog16_mcb_paras = 16usize + prog16_para + prog16_payload_paras + p16.minalloc as usize;
    let outer_extra_paras = (p16.minalloc as usize).max(SCRATCH_MIN_PARAS);

    let to_u16 = |v: usize, what: &str| -> Result<u16, LinkError> {
        u16::try_from(v).map_err(|_| LinkError::new(53, format!("hybrid {what} ({v}) exceeds u16")))
    };
    let prog16_para_u16 = to_u16(prog16_para, "prog16_para")?;
    let reloc_para_u16 = to_u16(reloc_para, "reloc_para")?;
    let reloc_count_u16 = to_u16(p16.relocs.len(), "reloc_count")?;
    let prog16_mcb_u16 = to_u16(prog16_mcb_paras, "prog16_mcb_paras")?;
    let scratch_para_u16 = to_u16(scratch_para, "scratch_para")?;
    let outer_extra_u16 = to_u16(outer_extra_paras, "outer_extra_paras")?;
    let outer_pages_u16 = to_u16(overlay_offset / 512, "outer_pages")?;

    // Write hybrid launcher configuration header into launcher[0x0004..0x0020].
    write_u16(
        &mut launcher.bytes,
        OFF_CFG_PROG16_PARA as usize,
        prog16_para_u16,
    );
    write_u16(
        &mut launcher.bytes,
        OFF_CFG_RELOC_PARA as usize,
        reloc_para_u16,
    );
    write_u16(
        &mut launcher.bytes,
        OFF_CFG_RELOC_COUNT as usize,
        reloc_count_u16,
    );
    write_u16(&mut launcher.bytes, OFF_CFG_PROG16_CS as usize, p16.cs);
    write_u16(&mut launcher.bytes, OFF_CFG_PROG16_IP as usize, p16.ip);
    write_u16(&mut launcher.bytes, OFF_CFG_PROG16_SS as usize, p16.ss);
    write_u16(&mut launcher.bytes, OFF_CFG_PROG16_SP as usize, p16.sp);
    write_u16(
        &mut launcher.bytes,
        OFF_CFG_PROG16_MCB_PARAS as usize,
        prog16_mcb_u16,
    );
    write_u16(
        &mut launcher.bytes,
        OFF_CFG_SCRATCH_PARA as usize,
        scratch_para_u16,
    );
    write_u32(
        &mut launcher.bytes,
        OFF_CFG_OVERLAY_OFF as usize,
        overlay_offset as u32,
    );
    write_u16(
        &mut launcher.bytes,
        OFF_CFG_XMS_RESERVE_KB as usize,
        opts.xms_reserve_kb,
    );
    write_u16(
        &mut launcher.bytes,
        OFF_CFG_TRAMP_OFF as usize,
        launcher.tramp_off,
    );
    write_u16(
        &mut launcher.bytes,
        OFF_CFG_TRAMP_LEN as usize,
        launcher.tramp_len,
    );

    // Assemble final hybrid fat MZ file:
    //   [32 B MZ hdr] + [launcher] + [prog16 relocs] + [prog16 payload] + [pad to 512 B]
    //   + [32 B HYB32 overlay hdr] + [prog32 flat bytes]
    let total_out = overlay_offset + 32 + p32.flat_bytes.len();
    let mut out = Vec::with_capacity(total_out);

    // Outer MZ header (32 bytes, 0 relocs)
    let mut mz_hdr = [0u8; 32];
    write_u16(&mut mz_hdr, 0, 0x5A4D); // "MZ"
    write_u16(&mut mz_hdr, 2, 0); // e_cblp = 0 (exact multiple of 512 B)
    write_u16(&mut mz_hdr, 4, outer_pages_u16); // e_cp
    write_u16(&mut mz_hdr, 6, 0); // e_crlc = 0
    write_u16(&mut mz_hdr, 8, 2); // e_cparhdr = 2 (32 bytes)
    write_u16(&mut mz_hdr, 10, outer_extra_u16); // e_minalloc
    write_u16(&mut mz_hdr, 12, outer_extra_u16); // e_maxalloc
    write_u16(&mut mz_hdr, 14, scratch_para_u16); // e_ss
    write_u16(&mut mz_hdr, 16, RM_STACK_TOP); // e_sp
    write_u16(&mut mz_hdr, 20, 0); // e_ip = 0
    write_u16(&mut mz_hdr, 22, 0); // e_cs = 0
    write_u16(&mut mz_hdr, 24, 28); // e_lfarlc
    out.extend_from_slice(&mz_hdr);

    // Launcher + prog16 reloc table + prog16 payload + pad to overlay_offset
    out.extend_from_slice(&launcher.bytes);
    for &(ofs, seg) in &p16.relocs {
        out.extend_from_slice(&ofs.to_le_bytes());
        out.extend_from_slice(&seg.to_le_bytes());
    }
    out.resize(hdr_bytes + prog16_para * 16, 0);
    out.extend_from_slice(&p16.payload);
    out.resize(overlay_offset, 0);

    // 32-byte HYB32 overlay header + raw prog32 bytes
    let mut ov_hdr = [0u8; 32];
    ov_hdr[0..8].copy_from_slice(HYBRID_OVERLAY_MAGIC);
    write_u32(&mut ov_hdr, 8, p32.entry_va);
    write_u32(&mut ov_hdr, 12, p32.flat_bytes.len() as u32);
    write_u32(&mut ov_hdr, 16, p32.bss_size);
    out.extend_from_slice(&ov_hdr);
    out.extend_from_slice(&p32.flat_bytes);

    let stats = HybridStats {
        prog16_bytes: p16.payload.len(),
        prog32_bytes: p32.flat_bytes.len(),
        prog32_bss: p32.bss_size,
        prog32_entry: p32.entry_va,
        overlay_offset,
        output_bytes: out.len(),
    };
    Ok((out, stats))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host_link::{LinkOptions, link_objects};
    use crate::host_omf::{self, Object};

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

    fn build_test_prog16() -> Vec<u8> {
        // 16-bit program that calls rust16_has_x87(), rust16_is_pm32(), writes
        // "RM16:X87=1\r\n" or "RM16:X87=0\r\n" to stdout, and exits with 16 + has_x87!
        let rt = host_omf::decode(&crate::runtime::object().unwrap(), "RT.OBJ").unwrap();
        let mut app = Object::new("p16");
        app.code.public("main16");
        app.code.emit(&[0x55, 0x89, 0xe5]);
        // Confirm rust16_is_pm32() == 0
        app.code.far_call("rust16_is_pm32");
        app.code.emit(&[0x09, 0xc0]);
        app.code.branch(0x75, "bad");
        // Query rust16_has_x87()
        app.code.far_call("rust16_has_x87");
        app.code.emit(&[0x50]); // save has_x87 on stack
        app.code.emit(&[0x09, 0xc0]);
        app.code.branch(0x74, "no_fpu");
        // Write "RM16:X87=1\r\n"
        app.code.emit(&[0xb8, 1, 0, 0x50]);
        app.code.mov_reg_near(0, "MSG_FPU", 0);
        app.code.emit(&[0x50, 0xb8, 12, 0, 0x50]);
        app.code.far_call("rust16_write_handle");
        app.code.emit(&[0x83, 0xc4, 6]);
        app.code.relative(0xe9, "ret_ok");
        app.code.label("no_fpu");
        app.code.emit(&[0xb8, 1, 0, 0x50]);
        app.code.mov_reg_near(0, "MSG_NOFPU", 0);
        app.code.emit(&[0x50, 0xb8, 12, 0, 0x50]);
        app.code.far_call("rust16_write_handle");
        app.code.emit(&[0x83, 0xc4, 6]);
        app.code.label("ret_ok");
        app.code.emit(&[0x58, 0x05, 16, 0, 0x5d, 0xcb]); // pop ax; add ax, 16; pop bp; retf
        app.code.label("bad");
        app.code.emit(&[0xb8, 99, 0, 0x5d, 0xcb]);
        app.rodata.define("MSG_FPU", 1, b"RM16:X87=1\r\n");
        app.rodata.define("MSG_NOFPU", 1, b"RM16:X87=0\r\n");

        let obj = host_omf::decode(&app.finish_mir().unwrap(), "p16.obj").unwrap();
        link_objects(&[rt, obj], &LinkOptions::default()).unwrap().0
    }

    fn build_test_prog32_raw() -> (Vec<u8>, u32) {
        // Hand-assembled >10 KiB odd-length (10,003 B) 32-bit flat payload at VA 0x0000_1000
        // with 64 bytes of .bss! Live-verifies:
        //   1. [esp+4] == 0x0000_0800 & boot_info.magic == DOS32_BOOT_MAGIC
        //   2. boot_info.is_pm32 == 1, boot_info.heap_end > boot_info.heap_base
        //   3. Multi-chunk odd-length overlay streaming: tail sentinel byte at VA 0x3712 == 0xA5!
        //   4. .bss dword at VA 0x0000_3720 is zeroed!
        //   5. far_poke16/far_peek16 + rm_write/far_copy/rm_read round-trip on bounce_seg!
        //   6. int21 (AH=30h DOS version >= 2, CF=0) AND int10 (AX=1130h BH=06h ES:BP clobber)!
        //   7. write_handle(1, msg, 0) == 0 (L4 guard) + write_handle(1, msg, 12) stdout!
        //   8. Clean boot_info.exit(32 + has_x87) restoring RM16/A20/XMS!
        let mut a = Asm32::default();
        // Reserve 32 bytes on stack for Regs16 (at [ebp-24]) + scratch buffer (at [ebp-32])
        a.emit(&[
            0x55, 0x89, 0xe5, // push ebp; mov ebp, esp
            0x83, 0xec, 32, // sub esp, 32
            0x8b, 0x75, 0x08, // mov esi, [ebp+8] ; boot_info
            0x81, 0xfe, 0x00, 0x08, 0, 0, // cmp esi, 0x0800
        ]);
        a.jcc(0x05, "fail1");
        a.emit(&[0x81, 0x3e]); // cmp dword [esi+0], DOS32_BOOT_MAGIC
        a.u32(DOS32_BOOT_MAGIC);
        a.jcc(0x05, "fail2");
        // Check is_pm32 == 1
        a.emit(&[0x80, 0x7e, 0x39, 1]);
        a.jcc(0x05, "fail3");
        // Check heap_end > heap_base
        a.emit(&[0x8b, 0x46, 0x18, 0x3b, 0x46, 0x14]);
        a.jcc(0x06, "fail4");
        // Check multi-chunk odd-length tail sentinel at 0x1000 + 10002 = 0x3712 == 0xA5
        // and BSS dword at 0x3720 == 0!
        a.emit(&[0x80, 0x3d]);
        a.u32(0x0000_3712);
        a.emit(&[0xa5]);
        a.jcc(0x05, "fail5");
        a.emit(&[0x83, 0x3d]);
        a.u32(0x0000_3720);
        a.emit(&[0x00]);
        a.jcc(0x05, "fail5");
        // Check far_poke16 / far_peek16 / rm_write / far_copy / rm_read on bounce_seg
        a.emit(&[0x0f, 0xb7, 0x5e, 0x32]); // movzx ebx, word [esi+0x32] ; bounce_seg
        a.emit(&[
            0x68, 0xef, 0xbe, 0, 0, // push 0xBEEF
            0x68, 0x00, 0x01, 0, 0,    // push 0x100
            0x53, // push ebx
            0xff, 0x56, 0x5c, // call far_poke16
            0x83, 0xc4, 12, 0x68, 0x00, 0x01, 0, 0, 0x53, 0xff, 0x56, 0x58, // call far_peek16
            0x83, 0xc4, 8, 0x3d, 0xef, 0xbe, 0, 0,
        ]);
        a.jcc(0x05, "fail6");
        // rm_write(bounce_seg, 0x120, &0x11223344, 4) -> far_copy(0x120 -> 0x130, 4) -> rm_read(0x130 -> [ebp-32], 4)
        a.emit(&[
            0xc7, 0x45, 0xe0, 0x44, 0x33, 0x22, 0x11, // [ebp-32] = 0x11223344
            0x6a, 4, 0x8d, 0x45, 0xe0, 0x50, // push &mut [ebp-32]
            0x68, 0x20, 0x01, 0, 0,    // push 0x120
            0x53, // push bounce_seg
            0xff, 0x56, 0x68, // call rm_write
            0x83, 0xc4, 16, 0x6a, 4, 0x68, 0x20, 0x01, 0, 0,    // src_off = 0x120
            0x53, // src_seg = bounce_seg
            0x68, 0x30, 0x01, 0, 0,    // dst_off = 0x130
            0x53, // dst_seg = bounce_seg
            0xff, 0x56, 0x60, // call far_copy
            0x83, 0xc4, 20, 0xc7, 0x45, 0xe0, 0, 0, 0, 0, // clear [ebp-32]
            0x6a, 4, 0x8d, 0x45, 0xe0, 0x50, 0x68, 0x30, 0x01, 0, 0, 0x53, 0xff, 0x56,
            0x64, // call rm_read
            0x83, 0xc4, 16, 0x81, 0x7d, 0xe0, 0x44, 0x33, 0x22, 0x11,
        ]);
        a.jcc(0x05, "fail6");
        // Check int21(AH=30h Get DOS Version -> AL >= 2) preserving EBP/ESI/EBX!
        a.emit(&[
            0xc7, 0x45, 0xe8, 0x00, 0x30, 0, 0, // regs.ax = 0x3000, bx = 0
            0xc7, 0x45, 0xec, 0, 0, 0, 0, 0xc7, 0x45, 0xf0, 0, 0, 0, 0, 0xc7, 0x45, 0xf4, 0, 0, 0,
            0, 0xc7, 0x45, 0xf8, 0, 0, 0, 0, 0x8d, 0x45, 0xe8, 0x50, // push &regs
            0xff, 0x56, 0x3c, // call int21
            0x83, 0xc4, 4, 0x80, 0x7d, 0xe8, 2, // cmp byte regs.al, 2
        ]);
        a.jcc(0x02, "fail9"); // jb fail9
        // Check int10(AX=1130h BH=06h VGA ROM font -> clobbers ES & BP; must return ES != 0 & preserve EBP!)
        a.emit(&[
            0xc7, 0x45, 0xe8, 0x30, 0x11, 0x00, 0x06, // ax=0x1130, bx=0x0600
            0xc7, 0x45, 0xf8, 0, 0, 0, 0, // es=0, flags=0
            0x8d, 0x45, 0xe8, 0x50, 0xff, 0x56, 0x40, // call int10
            0x83, 0xc4, 4, 0x66, 0x83, 0x7d, 0xf8, 0, // cmp word regs.es, 0
        ]);
        a.jcc(0x04, "fail10"); // je fail10
        // Check write_handle(1, msg, 0) == 0
        a.emit(&[
            0x6a, 0x00, 0x68, 0x80, 0x12, 0, 0, 0x6a, 0x01, 0xff, 0x56, 0x4c, 0x83, 0xc4, 12, 0x85,
            0xc0,
        ]);
        a.jcc(0x05, "fail7");
        // Pick message based on has_x87 ([esi+0x38])
        a.emit(&[
            0x0f, 0xb6, 0x5e, 0x38, // movzx ebx, byte [esi+0x38] ; has_x87
            0xb8, 0x80, 0x12, 0, 0, // "PM32:X87=0\r\n"
            0x85, 0xdb,
        ]);
        a.jcc(0x04, "do_write");
        a.emit(&[0xb8, 0x90, 0x12, 0, 0]); // "PM32:X87=1\r\n"
        a.label("do_write");
        a.emit(&[
            0x6a, 12, 0x50, 0x6a, 1, 0xff, 0x56, 0x4c, 0x83, 0xc4, 12, 0x83, 0xf8, 12,
        ]);
        a.jcc(0x05, "fail8");
        // Exit with 32 + has_x87 via boot_info.exit!
        a.emit(&[0x8d, 0x43, 32, 0x50, 0xff, 0x56, 0x6c]);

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
            a.label(lbl);
            a.emit(&[0x6a, code, 0xff, 0x56, 0x6c]);
        }

        let (mut bytes, _) = a.resolve().unwrap();
        assert!(
            bytes.len() <= 0x280,
            "test prog32 code {} > 0x280",
            bytes.len()
        );
        bytes.resize(0x280, 0x90);
        bytes.extend_from_slice(b"PM32:X87=0\r\n");
        bytes.resize(0x290, 0);
        bytes.extend_from_slice(b"PM32:X87=1\r\n");
        // Pad to 10,003 bytes (odd, >2x 4 KiB chunks!) with tail sentinel 0xA5 at offset 10002 (VA 0x3712)!
        bytes.resize(10_003, 0xCC);
        bytes[10_002] = 0xA5;
        // BSS = 64 bytes -> 0x3713..0x3753 (includes dword at 0x3720!)
        (bytes, 64)
    }

    #[test]
    fn hybrid_fat_mz_header_keeps_prog32_in_overlay_and_parses_elf32() {
        let p16 = build_test_prog16();
        let (p32_raw, bss32) = build_test_prog32_raw();
        let (fat, stats) = build_hybrid(
            &p16,
            &p32_raw,
            &HybridOptions {
                bss32,
                ..Default::default()
            },
        )
        .expect("build hybrid");
        assert_eq!(&fat[0..2], b"MZ");
        assert_eq!(read_u16(&fat, 2), 0); // e_cblp == 0
        assert_eq!(read_u16(&fat, 6), 0); // 0 outer MZ relocs
        let mz_end = read_u16(&fat, 4) as usize * 512;
        assert_eq!(mz_end, stats.overlay_offset);
        assert_eq!(&fat[mz_end..mz_end + 8], HYBRID_OVERLAY_MAGIC);
        assert_eq!(read_u32(&fat, mz_end + 8), DOS32_ENTRY_ADDR);
        assert_eq!(read_u32(&fat, mz_end + 12), p32_raw.len() as u32);
        assert_eq!(read_u32(&fat, mz_end + 16), bss32);
        assert_eq!(&fat[mz_end + 32..], p32_raw.as_slice());

        // Also test ELF32 parser with PT_LOAD + SHT_NOBITS (.bss = memsz - filesz)!
        let mut elf = vec![0u8; 52 + 32 + p32_raw.len()];
        elf[0..4].copy_from_slice(b"\x7fELF");
        elf[4] = 1; // ELFCLASS32
        elf[5] = 1; // ELFDATA2LSB
        write_u16(&mut elf, 18, 3); // EM_386
        write_u32(&mut elf, 24, DOS32_ENTRY_ADDR); // e_entry
        write_u32(&mut elf, 28, 52); // e_phoff
        write_u16(&mut elf, 42, 32); // e_phentsize
        write_u16(&mut elf, 44, 1); // e_phnum
        write_u32(&mut elf, 52, 1); // PT_LOAD
        write_u32(&mut elf, 56, 84); // p_offset
        write_u32(&mut elf, 60, DOS32_ENTRY_ADDR); // p_vaddr
        write_u32(&mut elf, 68, p32_raw.len() as u32); // p_filesz
        write_u32(&mut elf, 72, p32_raw.len() as u32 + 128); // p_memsz (+128B bss)
        elf[84..].copy_from_slice(&p32_raw);

        let (_fat_elf, st_elf) =
            build_hybrid(&p16, &elf, &HybridOptions::default()).expect("ELF32 hybrid");
        assert_eq!(st_elf.prog32_bytes, p32_raw.len());
        assert_eq!(st_elf.prog32_bss, 128);
        assert_eq!(st_elf.prog32_entry, DOS32_ENTRY_ADDR);
    }

    #[test]
    fn live_dosbox_verifies_single_hybrid_exe_across_all_5_hardware_tiers_and_dos_alive() {
        let Some(dosbox) = find_dosbox_x() else {
            return;
        };
        let p16 = build_test_prog16();
        let (p32_raw, bss32) = build_test_prog32_raw();
        let (fat, _) = build_hybrid(
            &p16,
            &p32_raw,
            &HybridOptions {
                bss32,
                ..Default::default()
            },
        )
        .expect("build hybrid fat exe");

        // All 7 hardware tiers running the EXACT SAME single HYBRID.EXE binary TWICE in a row
        // (proving zero XMS/A20/handle leaks and DOS 100% alive after every run)!
        let cases: &[(&str, &str, u32, bool, bool, &str, &str)] = &[
            (
                "8086_640k_nofpu",
                "8086",
                1,
                false,
                false,
                "RM16:X87=0\r\n",
                "16",
            ),
            (
                "8086_640k_fpu",
                "8086",
                1,
                false,
                true,
                "RM16:X87=1\r\n",
                "17",
            ),
            (
                "286_640k_nofpu",
                "286",
                1,
                false,
                false,
                "RM16:X87=0\r\n",
                "16",
            ),
            (
                "286_640k_fpu",
                "286",
                1,
                false,
                true,
                "RM16:X87=1\r\n",
                "17",
            ),
            (
                "386_640k_noxms",
                "386",
                1,
                false,
                true,
                "RM16:X87=1\r\n",
                "17",
            ),
            (
                "386_16mb_nofpu",
                "386",
                16,
                true,
                false,
                "PM32:X87=0\r\n",
                "32",
            ),
            (
                "386_16mb_fpu",
                "386",
                16,
                true,
                true,
                "PM32:X87=1\r\n",
                "33",
            ),
        ];

        for &(tag, cpu, mem_mb, xms, fpu, want_out, want_code) in cases {
            let dir = std::env::temp_dir().join(format!("rust16-hyb-{}-{tag}", std::process::id()));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).unwrap();
            fs::write(dir.join("HYBRID.EXE"), &fat).unwrap();
            let want_num: u8 = want_code.parse().unwrap();
            fs::write(
                dir.join("RUN.BAT"),
                format!(
                    "@echo off\r\n\
                     HYBRID.EXE > OUT1.TXT\r\n\
                     if errorlevel {} goto bad\r\n\
                     if not errorlevel {} goto bad\r\n\
                     HYBRID.EXE > OUT2.TXT\r\n\
                     if errorlevel {} goto bad\r\n\
                     if errorlevel {} goto ok\r\n\
                     :bad\r\necho BAD>CODE.TXT\r\ngoto alive\r\n\
                     :ok\r\necho {want_num}>CODE.TXT\r\n\
                     :alive\r\necho DOS_ALIVE>ALIVE.TXT\r\n",
                    want_num + 1,
                    want_num,
                    want_num + 1,
                    want_num
                ),
            )
            .unwrap();
            let conf = dir.join("dosbox.conf");
            fs::write(
                &conf,
                format!(
                    "[sdl]\noutput=surface\nautolock=false\n\
                     [dosbox]\nmemsize={mem_mb}\nmachine=vgaonly\nfastbioslogo=true\nstartbanner=false\n\
                     [cpu]\ncore=normal\ncputype={cpu}\nfpu={}\ncycles=max\n\
                     [mixer]\nnosound=true\n\
                     [dos]\nxms={}\nems=false\numb=false\n\
                     [autoexec]\nmount c \"{}\"\nc:\ncall RUN.BAT\nexit\n",
                    if fpu { "true" } else { "false" },
                    if xms { "true" } else { "false" },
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
            assert!(status.success(), "{tag}: dosbox-x exited {status}");
            let out1 = fs::read_to_string(dir.join("OUT1.TXT")).unwrap_or_default();
            let out2 = fs::read_to_string(dir.join("OUT2.TXT")).unwrap_or_default();
            let code = fs::read_to_string(dir.join("CODE.TXT")).unwrap_or_default();
            let alive = fs::read_to_string(dir.join("ALIVE.TXT")).unwrap_or_default();
            let _ = fs::remove_dir_all(&dir);
            assert_eq!(
                out1, want_out,
                "{tag}: unexpected run1 stdout (code={code:?}, alive={alive:?})"
            );
            assert_eq!(
                out2, want_out,
                "{tag}: unexpected run2 stdout (XMS/A20 leak?)"
            );
            assert_eq!(code.trim(), want_code, "{tag}: unexpected exit code");
            assert_eq!(
                alive.trim(),
                "DOS_ALIVE",
                "{tag}: DOS did not stay alive after HYBRID.EXE!"
            );
        }
    }
}
