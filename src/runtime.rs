//! DOS 2+ services, sharing a stack/data segment. Far-call arguments are
//! pushed left to right. BP, SP, SS and DS survive a call. AX holds its result.
use crate::machine::Segment;
pub fn object() -> Result<Vec<u8>, String> {
    let mut s = Segment::default();
    s.public("_start");
    // Save the PSP, switch DS and ES to the stack, clear bank/argv tables,
    // and store the saved PSP segment at DS:0020.
    s.emit(&[
        0xfc, 0x1e, 0x16, 0x1f, 0x16, 0x07, 0x31, 0xff, 0x31, 0xc0, 0xb9, 0xc0, 0, 0xf3, 0xab,
        0x07, 0x8c, 0x06, 0x20, 0,
    ]);
    // Copy and split the counted PSP command tail. argv[1] starts at DS:0082.
    s.emit(&[
        0x31, 0xc9, 0x26, 0x8a, 0x0e, 0x80, 0, 0xbe, 0x81, 0, 0xbf, 0, 1, 0xbb, 0x80, 0, 0x31, 0xd2,
    ]);
    s.label("scan");
    s.emit(&[0x09, 0xc9]);
    s.branch(0x74, "run");
    s.emit(&[0x26, 0xac, 0x49, 0x3c, 0x20]);
    s.branch(0x76, "space");
    s.emit(&[0x09, 0xd2]);
    s.branch(0x75, "copy");
    s.emit(&[0x83, 0xc3, 2, 0x81, 0xfb, 0xfe, 0]);
    s.branch(0x77, "bad_arg");
    s.emit(&[0x89, 0x3f, 0x42]);
    s.label("copy");
    s.emit(&[0x88, 0x05, 0x47]);
    s.relative(0xe9, "scan");
    s.label("space");
    s.emit(&[0x31, 0xd2, 0xc6, 0x05, 0, 0x47]);
    s.relative(0xe9, "scan");
    s.label("run");
    // Optional split-DGROUP init block patched by host_link.rs (pure-load-module
    // 16 KiB MZ executables where SS=DS is an unbacked segment). Legacy and standard
    // extended links leave AX = 0 (unpatched).
    s.emit(&[0xb8]); // mov ax, imm16
    s.public("rust16_rt_init_seg");
    s.word(0);
    s.emit(&[0x09, 0xc0]); // or ax, ax
    s.branch(0x74, "split/done"); // jz split/done
    // Copy DGROUP[0x04DC .. copy_end) from AX:0000 -> SS:04DC (copy_end at AX:0002),
    // then restore DS = SS and fall into the standard DS:04E0 magic check + BSS zeroing.
    s.emit(&[
        0x16, 0x07, // push ss; pop es (ES was PSP from argv scan!)
        0x8e, 0xd8, // mov ds, ax      ; DS = init_seg
        0xbf, 0xdc, 0x04, // mov di, 0x04dc  ; dst = DGROUP:0x04DC
        0x8b, 0x0e, 0x02, 0x00, // mov cx, [2]     ; copy_end (at 0x04DE - 0x04DC = 2)
        0x29, 0xf9, // sub cx, di      ; cx = copy_end - 0x04DC
    ]);
    s.branch(0x76, "split/restore"); // jbe split/restore
    s.emit(&[
        0x31, 0xf6, // xor si, si
        0xd1, 0xe9, // shr cx, 1
        0xf3, 0xa5, // rep movsw (DF == 0 from _start)
        0x73, 0x01, // jnc +1
        0xa4, // movsb
    ]);
    s.label("split/restore");
    s.emit(&[0x16, 0x1f]); // push ss; pop ds
    s.label("split/done");
    // If linked with the extended host linker (magic "RUST16\x01\x00" at DS:04E0),
    // zero DGROUP BSS bytes [data_end .. bss_end) using word-wide REP STOSW (+ odd byte),
    // and skip legacy literal pool initialization at DS:0500 when
    // CTRL_FLAG_NO_LEGACY_LITERALS (bit 1 of DS:04EE) is set.
    emit_ctrl_magic_check(&mut s, "init/legacy");
    s.emit(&[0x8b, 0x3e, 0xe8, 0x04, 0x8b, 0x0e, 0xea, 0x04, 0x29, 0xf9]); // mov di,[04E8]; mov cx,[04EA]; sub cx,di
    s.branch(0x76, "bss/done"); // jbe bss/done
    s.emit(&[
        0x1e, 0x07, // push ds; pop es
        0x31, 0xc0, // xor ax, ax
        0xd1, 0xe9, // shr cx, 1       (CX = words, CF = odd trailing byte)
        0xf3, 0xab, // rep stosw       (preserves CF)
        0x73, 0x01, // jnc +1
        0xaa, // stosb
    ]);
    s.label("bss/done");
    s.emit(&[0xf7, 0x06, 0xee, 0x04, 0x02, 0x00]); // test word ptr [0x04EE], 2
    s.branch(0x75, "lit/done"); // jnz lit/done
    s.label("init/legacy");
    crate::literals::init(&mut s);
    s.label("lit/done");
    // Non-wait 8087 / 287 / 387 FPU probe (no 0x9B WAIT prefix so bare 8086 never hangs!).
    // If present, loads exception-masked CW 0x037F (IM..PM all 1) and sets DGROUP:0022 = 1.
    s.emit(&[
        0xc6, 0x06, 0x22, 0x00, 0x00, // mov byte ptr [0x0022], 0
        0xc7, 0x06, 0x24, 0x00, 0x5a, 0x5a, // mov word ptr [0x0024], 0x5A5A
        0xdb, 0xe3, // fninit
        0x90, 0x90, 0x90, 0x90, // settle delay for 8087 bus
        0xdd, 0x3e, 0x24, 0x00, // fnstsw [0x0024]
        0x90, 0x90, 0x90, 0x90, // settle delay
        0x80, 0x3e, 0x24, 0x00, 0x00, // cmp byte ptr [0x0024], 0
    ]);
    s.branch(0x75, "x87/done");
    s.emit(&[
        0xd9, 0x3e, 0x24, 0x00, // fnstcw [0x0024]
        0x90, 0x90, 0x90, 0x90, // settle delay
        0xa1, 0x24, 0x00, // mov ax, [0x0024]
        0x25, 0x3f, 0x10, // and ax, 0x103F
        0x3d, 0x3f, 0x00, // cmp ax, 0x003F
    ]);
    s.branch(0x75, "x87/done");
    s.emit(&[
        0xc7, 0x06, 0x24, 0x00, 0x7f, 0x03, // mov word ptr [0x0024], 0x037F
        0xd9, 0x2e, 0x24, 0x00, // fldcw [0x0024]
        0xc6, 0x06, 0x22, 0x00, 0x01, // mov byte ptr [0x0022], 1
    ]);
    s.label("x87/done");
    s.far_call("main16");
    s.emit(&[0xb4, 0x4c, 0xcd, 0x21]);
    s.label("bad_arg");
    s.emit(&[0xb8, 10, 0x4c, 0xcd, 0x21]);
    s.label("bad_io");
    s.emit(&[0xb8, 11, 0x4c, 0xcd, 0x21]);
    s.label("bad_bank");
    s.emit(&[0xb8, 12, 0x4c, 0xcd, 0x21]);
    // AX = bank ID. ES = allocated segment. DX = largest legal byte offset.
    s.label("bank");
    s.emit(&[0x83, 0xf8, 11]);
    s.branch(0x73, "bad_bank");
    s.emit(&[
        0x89, 0xc6, 0xd1, 0xe6, 0xbb, 0, 4, 0xba, 0xff, 0x3f, 0x83, 0xf8, 1,
    ]);
    s.branch(0x76, "large");
    s.emit(&[0x83, 0xf8, 6]);
    s.branch(0x74, "large");
    s.emit(&[0x83, 0xf8, 10]);
    s.branch(0x75, "lookup");
    s.label("large");
    s.emit(&[0xbb, 0, 0x10, 0xba, 0xff, 0xff]);
    s.label("lookup");
    s.emit(&[0x8b, 0x04, 0x09, 0xc0]);
    s.branch(0x75, "have");
    s.emit(&[0xb4, 0x48, 0xcd, 0x21]);
    s.branch(0x72, "bad_bank");
    s.emit(&[
        0x89, 0x04, 0x8e, 0xc0, 0x89, 0xd9, 0xd1, 0xe1, 0xd1, 0xe1, 0xd1, 0xe1, 0x31, 0xc0, 0x31,
        0xff, 0xf3, 0xab, 0xc3,
    ]);
    s.label("have");
    s.emit(&[0x8e, 0xc0, 0xc3]);
    for (name, store) in [("fetch", false), ("save", true)] {
        frame(&mut s, name);
        s.emit(&[0x8b, 0x46, if store { 10 } else { 8 }]);
        s.relative(0xe8, "bank");
        s.emit(&[0x8b, 0x5e, if store { 8 } else { 6 }, 0x39, 0xd3]);
        s.branch(0x77, "bad_bank");
        if store {
            s.emit(&[0x8b, 0x46, 6, 0x26, 0x88, 7]);
        } else {
            s.emit(&[0x31, 0xc0, 0x26, 0x8a, 7]);
        }
        s.emit(&[0x5d, 0xcb]);
    }
    // Return the requested argument pointer in SI, or zero when absent.
    s.label("argv");
    s.emit(&[0x31, 0xf6, 0x83, 0xf8, 63]);
    s.branch(0x77, "argv_end");
    s.emit(&[0x89, 0xc3, 0xd1, 0xe3, 0x8b, 0xb7, 0x80, 0]);
    s.label("argv_end");
    s.emit(&[0xc3]);
    frame(&mut s, "arg");
    s.emit(&[0x8b, 0x46, 8]);
    s.relative(0xe8, "argv");
    s.emit(&[0x31, 0xc0, 0x09, 0xf6]);
    s.branch(0x74, "arg_end");
    s.emit(&[0x8b, 0x4e, 6]);
    s.label("arg_char");
    s.emit(&[0xac, 0x08, 0xc0]);
    s.branch(0x74, "arg_end");
    s.emit(&[0x09, 0xc9]);
    s.branch(0x74, "arg_end");
    s.emit(&[0x49]);
    s.relative(0xe9, "arg_char");
    s.label("arg_end");
    s.emit(&[0x5d, 0xcb]);
    for (name, write) in [("input", false), ("output", true), ("append", true)] {
        frame(&mut s, name);
        s.emit(&[0x8b, 0x46, if write { 8 } else { 6 }]);
        s.relative(0xe8, "bank");
        // Keep the bank limit in DI across filename lookup and DOS open.
        s.emit(&[0x89, 0xd7]);
        if write {
            s.emit(&[0x8b, 0x4e, 6, 0x49, 0x83, 0x7e, 6, 0]);
            s.branch(0x74, &format!("{name}/size_ok"));
            s.emit(&[0x39, 0xf9]);
            s.branch(0x77, "bad_bank");
            s.label(&format!("{name}/size_ok"));
        }
        s.emit(&[0x8b, 0x46, if write { 10 } else { 8 }]);
        s.relative(0xe8, "argv");
        s.emit(&[0x89, 0xf2, 0x09, 0xd2]);
        s.branch(0x74, "bad_arg");
        if name == "append" {
            s.emit(&[0xb8, 2, 0x3d]);
        } else if write {
            s.emit(&[0x31, 0xc9, 0xb4, 0x3c]);
        } else {
            s.emit(&[0xb8, 0, 0x3d]);
        }
        s.emit(&[0xcd, 0x21]);
        s.branch(0x72, "bad_io");
        s.emit(&[0x89, 0xc3]);
        if name == "append" {
            s.emit(&[0xb8, 2, 0x42, 0x31, 0xc9, 0x31, 0xd2, 0xcd, 0x21]);
            s.branch(0x72, "bad_io");
        }
        s.emit(&[0x1e, 0x06, 0x1f, 0x31, 0xd2]);
        if write {
            s.emit(&[0x8b, 0x4e, 6, 0xb4, 0x40]);
        } else {
            s.emit(&[0x89, 0xf9, 0xb4, 0x3f]);
        }
        s.emit(&[0xcd, 0x21, 0x1f]);
        s.branch(0x72, "bad_io");
        if write {
            s.emit(&[0x39, 0xc8]);
            s.branch(0x75, "bad_io");
        } else {
            s.emit(&[0x39, 0xc8]);
            s.branch(0x74, "bad_io");
            s.emit(&[0x89, 0xc7, 0x26, 0xc6, 5, 0]);
        }
        s.emit(&[0x50, 0xb4, 0x3e, 0xcd, 0x21]);
        s.branch(0x72, "bad_io");
        s.emit(&[0x58]);
        if write {
            s.emit(&[0x31, 0xc0]);
        }
        s.emit(&[0x5d, 0xcb]);
    }
    frame(&mut s, "putch");
    s.emit(&[
        0x8b, 0x56, 6, 0xb4, 2, 0xcd, 0x21, 0x8b, 0x46, 6, 0x5d, 0xcb,
    ]);
    frame(&mut s, "fail");
    s.emit(&[0x8b, 0x46, 6, 0xb4, 0x4c, 0xcd, 0x21]);
    s.public("rust16_abort");
    s.emit(&[0xb8, 1, 0x4c, 0xcd, 0x21]);
    emit_dos16_hooks(&mut s);
    crate::literals::emit(&mut s);
    s.finish()
}

fn emit_ctrl_magic_check(s: &mut Segment, fail_label: &str) {
    // Compare DS:04E0..04E7 against "RUST16\x01\x00" (4 words).
    for (ofs, word) in [
        (0x04e0u16, u16::from_le_bytes(*b"RU")),
        (0x04e2u16, u16::from_le_bytes(*b"ST")),
        (0x04e4u16, u16::from_le_bytes(*b"16")),
        (0x04e6u16, u16::from_le_bytes([1, 0])),
    ] {
        s.emit(&[0x81, 0x3e]);
        s.word(ofs);
        s.word(word);
        s.branch(0x75, fail_label);
    }
}

/// Emits pure-8086 DOS/BIOS interrupt dispatchers, introspection helpers, and
/// far memory accessors conforming to the `rust16` far-call stack-arg ABI.
fn emit_dos16_hooks(s: &mut Segment) {
    for (name, vector) in [
        ("rust16_int21", 0x21u8),
        ("rust16_int10", 0x10u8),
        ("rust16_int16", 0x16u8),
        ("rust16_int1a", 0x1au8),
        ("rust16_int2f", 0x2fu8),
        ("rust16_int67", 0x67u8),
    ] {
        emit_int(s, name, vector);
    }
    emit_far_call_regs(s);

    // rust16_psp_seg() -> u16
    s.public("rust16_psp_seg");
    s.emit(&[0xa1, 0x20, 0x00, 0xcb]);

    // rust16_has_x87() -> u8 (1 if 8087/287/387 detected & CW=0x037F loaded, else 0)
    s.public("rust16_has_x87");
    s.emit(&[0x31, 0xc0, 0xa0, 0x22, 0x00, 0xcb]);

    // rust16_is_pm32() -> u8 (always 0 in 16-bit real mode)
    s.public("rust16_is_pm32");
    s.emit(&[0x31, 0xc0, 0xcb]);

    // rust16_ds() -> u16
    s.public("rust16_ds");
    s.emit(&[0x8c, 0xd8, 0xcb]);

    // rust16_sp() -> u16
    s.public("rust16_sp");
    s.emit(&[0x89, 0xe0, 0xcb]);

    // rust16_bss_end() -> u16
    s.public("rust16_bss_end");
    emit_ctrl_magic_check(s, "bss_end/legacy");
    s.emit(&[0xa1, 0xea, 0x04, 0xcb]);
    s.label("bss_end/legacy");
    s.emit(&[0xb8, 0x00, 0x10, 0xcb]);

    // rust16_stack_top() -> u16
    // Reads configured DGROUP stack top from DS:04DC when linked in extended mode,
    // or returns legacy 16 KiB stack top (0x4000) otherwise.
    s.public("rust16_stack_top");
    emit_ctrl_magic_check(s, "stack_top/legacy");
    s.emit(&[0xa1, 0xdc, 0x04, 0xcb]);
    s.label("stack_top/legacy");
    s.emit(&[0xb8, 0x00, 0x40, 0xcb]);

    // rust16_exit(code: u8) -> !
    frame(s, "rust16_exit");
    s.emit(&[0x8a, 0x46, 6, 0xb4, 0x4c, 0xcd, 0x21]);

    // rust16_write_handle(handle: u16, ptr: *const u8, len: u16) -> i16
    // Returns bytes written (>= 0) on success, or -dos_error (< 0) on carry.
    // Guards len == 0 so DOS INT 21h/40h with CX=0 never truncates a disk file!
    frame(s, "rust16_write_handle");
    s.emit(&[
        0x31, 0xc0, // xor ax, ax      ; default return 0
        0x8b, 0x4e, 6, // mov cx, [bp+6]  ; len
        0x09, 0xc9, // or cx, cx       ; len == 0?
        0x74, 0x0e, // jz +14          ; skip INT 21h/40h (CX=0 truncates!)
        0x8b, 0x5e, 10, // mov bx, [bp+10] ; handle
        0x8b, 0x56, 8, // mov dx, [bp+8]  ; near ptr in DS
        0xb4, 0x40, // mov ah, 0x40
        0xcd, 0x21, // int 0x21
        0x73, 0x02, // jnc +2
        0xf7, 0xd8, // neg ax
        0x5d, 0xcb, // pop bp; retf
    ]);

    // rust16_far_peek8(seg: u16, off: u16) -> u8
    frame(s, "rust16_far_peek8");
    s.emit(&[
        0x8e, 0x46, 8, // mov es, [bp+8]
        0x8b, 0x5e, 6, // mov bx, [bp+6]
        0x31, 0xc0, // xor ax, ax
        0x26, 0x8a, 7, // mov al, es:[bx]
        0x5d, 0xcb,
    ]);

    // rust16_far_poke8(seg: u16, off: u16, val: u8)
    frame(s, "rust16_far_poke8");
    s.emit(&[
        0x8e, 0x46, 10, // mov es, [bp+10]
        0x8b, 0x5e, 8, // mov bx, [bp+8]
        0x8a, 0x46, 6, // mov al, [bp+6]
        0x26, 0x88, 7, // mov es:[bx], al
        0x5d, 0xcb,
    ]);

    // rust16_far_peek16(seg: u16, off: u16) -> u16
    frame(s, "rust16_far_peek16");
    s.emit(&[
        0x8e, 0x46, 8, // mov es, [bp+8]
        0x8b, 0x5e, 6, // mov bx, [bp+6]
        0x26, 0x8b, 7, // mov ax, es:[bx]
        0x5d, 0xcb,
    ]);

    // rust16_far_poke16(seg: u16, off: u16, val: u16)
    frame(s, "rust16_far_poke16");
    s.emit(&[
        0x8e, 0x46, 10, // mov es, [bp+10]
        0x8b, 0x5e, 8, // mov bx, [bp+8]
        0x8b, 0x46, 6, // mov ax, [bp+6]
        0x26, 0x89, 7, // mov es:[bx], ax
        0x5d, 0xcb,
    ]);

    // rust16_far_copy(dst_seg, dst_off, src_seg, src_off, len)
    // Uses word-wide REP MOVSW (+ odd trailing byte) for 2x throughput on 16-bit bus.
    frame(s, "rust16_far_copy");
    s.emit(&[
        0x56, 0x57, 0x1e, 0x06, // push si; push di; push ds; push es
        0x8e, 0x46, 14, // mov es, [bp+14] ; dst_seg
        0x8b, 0x7e, 12, // mov di, [bp+12] ; dst_off
        0x8b, 0x76, 8, // mov si, [bp+8]  ; src_off
        0x8b, 0x4e, 6, // mov cx, [bp+6]  ; len
        0x8e, 0x5e, 10,   // mov ds, [bp+10] ; src_seg
        0xfc, // cld
        0xd1, 0xe9, // shr cx, 1       ; CX = words, CF = odd trailing byte
        0xf3, 0xa5, // rep movsw       ; preserves CF
        0x73, 0x01, // jnc +1
        0xa4, // movsb
        0x07, 0x1f, 0x5f, 0x5e, // pop es; pop ds; pop di; pop si
        0x5d, 0xcb, // pop bp; retf
    ]);
}

/// Emits `fn rust16_intXX(regs: *mut Regs16)`:
/// Loads AX, BX, CX, DX, SI, DI, BP, DS (0 -> SS), ES (0 -> SS) from `*regs`,
/// executes `INT vector`, immediately captures FLAGS via `pushf`, writes all
/// returned registers + FLAGS back into `*regs`, and restores DS=SS, ES, BP, SI, DI, DF=0.
fn emit_int(s: &mut Segment, name: &str, vector: u8) {
    frame(s, name);
    s.emit(&[
        0x56, 0x57, 0x1e, 0x06, // push si; push di; push ds; push es
        0x8b, 0x76, 6, // mov si, [bp+6] ; regs near ptr (in SS)
        0x56, 0x55, // push si; push bp
        // Target DS (default SS if 0) pushed for pop ds just before INT.
        0x36, 0x8b, 0x44, 14, // mov ax, ss:[si+14]
        0x09, 0xc0, // or ax, ax
        0x75, 0x02, // jnz +2
        0x8c, 0xd0, // mov ax, ss
        0x50, // push ax
        // Target ES (default SS if 0).
        0x36, 0x8b, 0x44, 16, // mov ax, ss:[si+16]
        0x09, 0xc0, // or ax, ax
        0x75, 0x02, // jnz +2
        0x8c, 0xd0, // mov ax, ss
        0x8e, 0xc0, // mov es, ax
        // General registers.
        0x36, 0x8b, 0x04, // mov ax, ss:[si+0]
        0x36, 0x8b, 0x5c, 2, // mov bx, ss:[si+2]
        0x36, 0x8b, 0x4c, 4, // mov cx, ss:[si+4]
        0x36, 0x8b, 0x54, 6, // mov dx, ss:[si+6]
        0x36, 0x8b, 0x7c, 10, // mov di, ss:[si+10]
        0x36, 0x8b, 0x6c, 12, // mov bp, ss:[si+12]
        0x36, 0x8b, 0x74, 8,    // mov si, ss:[si+8]
        0x1f, // pop ds
        0xcd, vector, // int vector
        // Capture returned FLAGS immediately before any flag-modifying op!
        0x9c, // pushf
        0x1e, // push ds
        0x55, // push bp
        0x56, // push si
        0x89, 0xe5, // mov bp, sp
        // [bp+0]=ret SI, [bp+2]=ret BP, [bp+4]=ret DS, [bp+6]=ret FLAGS,
        // [bp+8]=saved frame BP, [bp+10]=saved regs ptr.
        0x8b, 0x76, 10, // mov si, [bp+10]
        0x36, 0x89, 0x04, // mov ss:[si+0], ax
        0x36, 0x89, 0x5c, 2, // mov ss:[si+2], bx
        0x36, 0x89, 0x4c, 4, // mov ss:[si+4], cx
        0x36, 0x89, 0x54, 6, // mov ss:[si+6], dx
        0x8b, 0x46, 0, // mov ax, [bp+0] ; ret SI
        0x36, 0x89, 0x44, 8, // mov ss:[si+8], ax
        0x36, 0x89, 0x7c, 10, // mov ss:[si+10], di
        0x8b, 0x46, 2, // mov ax, [bp+2] ; ret BP
        0x36, 0x89, 0x44, 12, // mov ss:[si+12], ax
        0x8b, 0x46, 4, // mov ax, [bp+4] ; ret DS
        0x36, 0x89, 0x44, 14, // mov ss:[si+14], ax
        0x36, 0x8c, 0x44, 16, // mov ss:[si+16], es
        0x8b, 0x46, 6, // mov ax, [bp+6] ; ret FLAGS
        0x36, 0x89, 0x44, 18, // mov ss:[si+18], ax
        0x83, 0xc4, 8,    // add sp, 8
        0x5d, // pop bp
        0x83, 0xc4, 2, // add sp, 2
        0x07, 0x1f, 0x5f, 0x5e, // pop es; pop ds; pop di; pop si
        0xfc, // cld
        0x5d, 0xcb, // pop bp; retf
    ]);
}

/// Emits `fn rust16_far_call_regs(entry_seg: u16, entry_off: u16, regs: *mut Regs16)`:
/// Pure-8086 far-call trampoline (e.g. for 16-bit XMS `CALL FAR [xms_entry]`).
/// Loads ALL 9 registers (`AX..DI`, `BP`, `DS` (0 -> SS), `ES` (0 -> SS)) from `*regs`,
/// dispatches via position-independent `PUSH CS; PUSH ret_ip; PUSH entry_seg; PUSH entry_off; RETF`,
/// immediately captures `FLAGS` on callee `RETF` via `pushf`, stores all returned registers +
/// `FLAGS` back into `*regs`, and restores caller `DS=SS`, `ES`, `BP`, `SI`, `DI`, `DF=0`.
fn emit_far_call_regs(s: &mut Segment) {
    frame(s, "rust16_far_call_regs");
    s.emit(&[
        0x56, 0x57, 0x1e, 0x06, // push si; push di; push ds; push es
        0x8b, 0x76, 6, // mov si, [bp+6] ; regs near ptr (in SS)
        0x56, 0x55, // push si; push bp
        // Build far return frame [CS, fcr/ret] + far call target [entry_seg, entry_off] on stack.
        0xe8, 0x00, 0x00, // call $+3 -> pushes pic_pos
    ]);
    let pic_pos = s.bytes.len();
    s.emit(&[
        0x58, // pop ax        ; AX = pic_pos
        0x05, // add ax, delta ; AX = ret_pos (patched below)
    ]);
    let delta_imm = s.bytes.len();
    s.word(0);
    s.emit(&[
        0x0e, // push cs           ; return CS for callee RETF
        0x50, // push ax           ; return IP (fcr/ret) for callee RETF
        0xff, 0x76, 10, // push word [bp+10] ; entry_seg
        0xff, 0x76, 8, // push word [bp+8]  ; entry_off
        // Target DS (default SS if 0) pushed for pop ds just before RETF dispatch.
        0x36, 0x8b, 0x44, 14, // mov ax, ss:[si+14]
        0x09, 0xc0, // or ax, ax
        0x75, 0x02, // jnz +2
        0x8c, 0xd0, // mov ax, ss
        0x50, // push ax
        // Target ES (default SS if 0).
        0x36, 0x8b, 0x44, 16, // mov ax, ss:[si+16]
        0x09, 0xc0, // or ax, ax
        0x75, 0x02, // jnz +2
        0x8c, 0xd0, // mov ax, ss
        0x8e, 0xc0, // mov es, ax
        // General registers (including BP & SI!).
        0x36, 0x8b, 0x04, // mov ax, ss:[si+0]
        0x36, 0x8b, 0x5c, 2, // mov bx, ss:[si+2]
        0x36, 0x8b, 0x4c, 4, // mov cx, ss:[si+4]
        0x36, 0x8b, 0x54, 6, // mov dx, ss:[si+6]
        0x36, 0x8b, 0x7c, 10, // mov di, ss:[si+10]
        0x36, 0x8b, 0x6c, 12, // mov bp, ss:[si+12]
        0x36, 0x8b, 0x74, 8,    // mov si, ss:[si+8]
        0x1f, // pop ds
        0xcb, // retf -> jumps to entry_seg:entry_off!
    ]);
    let ret_pos = s.bytes.len();
    let delta = (ret_pos - pic_pos) as u16;
    s.bytes[delta_imm..delta_imm + 2].copy_from_slice(&delta.to_le_bytes());
    // Callee RETF returns right here with [SP+0]=saved frame BP, [SP+2]=saved regs ptr!
    s.emit(&[
        0x9c, // pushf
        0x1e, // push ds
        0x55, // push bp
        0x56, // push si
        0x89, 0xe5, // mov bp, sp
        // [bp+0]=ret SI, [bp+2]=ret BP, [bp+4]=ret DS, [bp+6]=ret FLAGS,
        // [bp+8]=saved frame BP, [bp+10]=saved regs ptr.
        0x8b, 0x76, 10, // mov si, [bp+10]
        0x36, 0x89, 0x04, // mov ss:[si+0], ax
        0x36, 0x89, 0x5c, 2, // mov ss:[si+2], bx
        0x36, 0x89, 0x4c, 4, // mov ss:[si+4], cx
        0x36, 0x89, 0x54, 6, // mov ss:[si+6], dx
        0x8b, 0x46, 0, // mov ax, [bp+0] ; ret SI
        0x36, 0x89, 0x44, 8, // mov ss:[si+8], ax
        0x36, 0x89, 0x7c, 10, // mov ss:[si+10], di
        0x8b, 0x46, 2, // mov ax, [bp+2] ; ret BP
        0x36, 0x89, 0x44, 12, // mov ss:[si+12], ax
        0x8b, 0x46, 4, // mov ax, [bp+4] ; ret DS
        0x36, 0x89, 0x44, 14, // mov ss:[si+14], ax
        0x36, 0x8c, 0x44, 16, // mov ss:[si+16], es
        0x8b, 0x46, 6, // mov ax, [bp+6] ; ret FLAGS
        0x36, 0x89, 0x44, 18, // mov ss:[si+18], ax
        0x83, 0xc4, 8,    // add sp, 8
        0x5d, // pop bp
        0x83, 0xc4, 2, // add sp, 2
        0x07, 0x1f, 0x5f, 0x5e, // pop es; pop ds; pop di; pop si
        0xfc, // cld
        0x5d, 0xcb, // pop bp; retf
    ]);
}
fn frame(s: &mut Segment, name: &str) {
    s.public(name);
    s.emit(&[0x55, 0x89, 0xe5]);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::host_omf;
    use std::collections::BTreeSet;

    #[test]
    fn rt_obj_exports_legacy_and_dos16_symbols_in_single_legacy_omf_segment() {
        let rt_bytes = object().expect("encode RT.OBJ");
        let parsed = host_omf::decode(&rt_bytes, "RT.OBJ").expect("decode RT.OBJ");
        // Must remain a single non-extended CODE segment with 0 new EXTDEFs and 0 0x9B WAIT bytes
        // so self-hosted dos/link.rs can link it and 8086 machines without an 8087 never hang!
        assert!(!parsed.is_extended);
        assert_eq!(parsed.segments.len(), 1);
        assert_eq!(parsed.segments[0].kind, host_omf::SectionKind::Code);
        assert!(
            !parsed.segments[0].data.contains(&0x9b),
            "RT.OBJ CODE must contain zero 0x9B WAIT bytes"
        );
        let ext_targets: BTreeSet<&str> = parsed.segments[0]
            .relocs
            .iter()
            .map(|r| r.symbol.as_str())
            .collect();
        assert_eq!(
            ext_targets,
            BTreeSet::from(["main16", "rust16_abort"]),
            "RT.OBJ must not introduce unexpected EXTDEF dependencies"
        );

        let exports: BTreeSet<&str> = parsed.segments[0]
            .publics
            .iter()
            .map(|(n, _)| n.as_str())
            .collect();
        for required in [
            // Legacy dos/*.rs runtime symbols
            "_start",
            "fetch",
            "save",
            "arg",
            "input",
            "output",
            "append",
            "putch",
            "fail",
            "rust16_abort",
            "rust16_literal",
            "rust16_rt_init_seg",
            // New dos16 runtime hooks
            "rust16_int21",
            "rust16_int10",
            "rust16_int16",
            "rust16_int1a",
            "rust16_int2f",
            "rust16_int67",
            "rust16_far_call_regs",
            "rust16_psp_seg",
            "rust16_has_x87",
            "rust16_is_pm32",
            "rust16_ds",
            "rust16_sp",
            "rust16_bss_end",
            "rust16_stack_top",
            "rust16_exit",
            "rust16_write_handle",
            "rust16_far_peek8",
            "rust16_far_poke8",
            "rust16_far_peek16",
            "rust16_far_poke16",
            "rust16_far_copy",
        ] {
            assert!(
                exports.contains(required),
                "RT.OBJ missing symbol '{required}'"
            );
        }
    }

    #[test]
    fn legacy_dos_linker_still_links_updated_rt_obj() {
        let dir = std::env::temp_dir().join(format!("rust16-rt-legacy-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let rt = dir.join("rt.obj");
        let app = dir.join("app.obj");
        let exe = dir.join("app.exe");
        std::fs::write(&rt, object().unwrap()).unwrap();
        let mut seg = Segment::default();
        seg.public("main16");
        seg.emit(&[0x31, 0xc0, 0xcb]); // xor ax, ax; retf
        std::fs::write(&app, seg.finish().unwrap()).unwrap();
        let rc = crate::run(
            vec![
                "link16".into(),
                app.to_string_lossy().into_owned(),
                rt.to_string_lossy().into_owned(),
                "-o".into(),
                exe.to_string_lossy().into_owned(),
            ],
            false,
        );
        assert_eq!(rc, 0);
        assert_eq!(&std::fs::read(&exe).unwrap()[..2], b"MZ");
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn live_dosbox_verifies_int2f_far_call_regs_xms_and_int67_ems() {
        let Some(dosbox) = [
            std::env::var("DOSBOX_X").ok().map(std::path::PathBuf::from),
            std::env::var("LOCALAPPDATA").ok().map(|l| {
                std::path::PathBuf::from(l)
                    .join("Programs\\DOSBox-X\\bin\\x64\\Release SDL2\\dosbox-x.exe")
            }),
        ]
        .into_iter()
        .flatten()
        .find(|p| p.is_file()) else {
            return;
        };

        use crate::host_link::{LinkOptions, link_objects};
        use crate::host_omf::Object;

        let rt = host_omf::decode(&object().unwrap(), "RT.OBJ").unwrap();

        // 1. Live 286 + 4MB XMS test: rust16_int2f(4300h -> AL=0x80, 4310h -> ES:BX)
        //    + rust16_far_call_regs(ES, BX, &regs) calling XMS AH=08h (query free > 0),
        //    AH=09h (alloc 64 KB -> AX=1, DX=handle), AH=0Ah (free handle -> AX=1)!
        let mut xms_app = Object::new("xms_test");
        xms_app.code.public("main16");
        xms_app.code.emit(&[0x55, 0x89, 0xe5, 0x83, 0xec, 28]); // [bp-20..bp]=Regs16, [bp-24]=off, [bp-22]=seg, [bp-26]=handle
        // Zero Regs16 at [bp-20]
        xms_app.code.emit(&[
            0x1e, 0x07, 0x8d, 0x7e, 0xec, 0xb9, 10, 0, 0x31, 0xc0, 0xf3, 0xab, 0xc7, 0x46, 0xec,
            0x00, 0x43, // regs.ax = 0x4300
            0x8d, 0x46, 0xec, 0x50,
        ]);
        xms_app.code.far_call("rust16_int2f");
        xms_app.code.emit(&[0x83, 0xc4, 2, 0x80, 0x7e, 0xec, 0x80]); // regs.al == 0x80?
        xms_app.code.branch(0x75, "x_f1");
        // INT 2Fh AX=4310h -> ES:BX
        xms_app
            .code
            .emit(&[0xc7, 0x46, 0xec, 0x10, 0x43, 0x8d, 0x46, 0xec, 0x50]);
        xms_app.code.far_call("rust16_int2f");
        xms_app.code.emit(&[
            0x83, 0xc4, 2, 0x8b, 0x46, 0xee, 0x89, 0x46,
            0xe8, // [bp-24] = entry_off (regs.bx)
            0x8b, 0x46, 0xfc, 0x89, 0x46, 0xea, // [bp-22] = entry_seg (regs.es)
        ]);
        // XMS AH=08h (query free KB -> AX > 0)
        xms_app.code.emit(&[
            0xc7, 0x46, 0xec, 0x00, 0x08, // regs.ax = 0x0800
            0xc7, 0x46, 0xfa, 0, 0, // regs.ds = 0 -> SS
            0xc7, 0x46, 0xfc, 0, 0, // regs.es = 0 -> SS
            0xff, 0x76, 0xea, // push entry_seg
            0xff, 0x76, 0xe8, // push entry_off
            0x8d, 0x46, 0xec, 0x50, // push &regs
        ]);
        xms_app.code.far_call("rust16_far_call_regs");
        xms_app.code.emit(&[0x83, 0xc4, 6, 0x83, 0x7e, 0xec, 0]);
        xms_app.code.branch(0x74, "x_f2");
        // XMS AH=09h DX=64 (alloc 64 KB -> AX=1, DX=handle)
        xms_app.code.emit(&[
            0xc7, 0x46, 0xec, 0x00, 0x09, 0xc7, 0x46, 0xf2, 64, 0, // regs.dx = 64
            0xc7, 0x46, 0xfa, 0, 0, 0xc7, 0x46, 0xfc, 0, 0, 0xff, 0x76, 0xea, 0xff, 0x76, 0xe8,
            0x8d, 0x46, 0xec, 0x50,
        ]);
        xms_app.code.far_call("rust16_far_call_regs");
        xms_app.code.emit(&[0x83, 0xc4, 6, 0x83, 0x7e, 0xec, 1]);
        xms_app.code.branch(0x75, "x_f3");
        xms_app.code.emit(&[0x8b, 0x46, 0xf2, 0x89, 0x46, 0xe6]); // [bp-26] = handle
        // XMS AH=0Ah DX=handle (free -> AX=1)
        xms_app.code.emit(&[
            0xc7, 0x46, 0xec, 0x00, 0x0a, 0x8b, 0x46, 0xe6, 0x89, 0x46, 0xf2, 0xc7, 0x46, 0xfa, 0,
            0, 0xc7, 0x46, 0xfc, 0, 0, 0xff, 0x76, 0xea, 0xff, 0x76, 0xe8, 0x8d, 0x46, 0xec, 0x50,
        ]);
        xms_app.code.far_call("rust16_far_call_regs");
        xms_app.code.emit(&[0x83, 0xc4, 6, 0x83, 0x7e, 0xec, 1]);
        xms_app.code.branch(0x75, "x_f4");
        // Verify rust16_far_call_regs survives full BP/DS/ES/SI/DI clobber + CF=1 capture.
        xms_app.code.emit(&[
            0xeb, 27, // jmp short after_clobber (+27)
            // clobber_callee (27 bytes): clobbers AX..DI, BP, DS, ES and sets CF=1!
            0xb8, 0x11, 0x11, // mov ax, 0x1111
            0xbb, 0x22, 0x22, // mov bx, 0x2222
            0xb9, 0x33, 0x33, // mov cx, 0x3333
            0xba, 0x44, 0x44, // mov dx, 0x4444
            0xbe, 0x55, 0x55, // mov si, 0x5555
            0xbf, 0x66, 0x66, // mov di, 0x6666
            0xbd, 0x77, 0x77, // mov bp, 0x7777
            0x8e, 0xd8, // mov ds, ax
            0x8e, 0xc3, // mov es, bx
            0xf9, // stc
            0xcb, // retf
            // after_clobber: compute exact runtime IP of clobber_callee = ($+3) - 30
            0xe8, 0x00, 0x00, // call $+3
            0x58, // pop ax
            0x2d, 30, 0,    // sub ax, 30
            0x0e, // push cs  (entry_seg)
            0x50, // push ax  (entry_off)
            0x8d, 0x46, 0xec, 0x50, // push &regs
        ]);
        xms_app.code.far_call("rust16_far_call_regs");
        xms_app.code.emit(&[
            0x83, 0xc4, 6, 0x8c, 0xd8, 0x8c, 0xd3, 0x39,
            0xd8, // mov ax, ds; mov bx, ss; cmp ax, bx
        ]);
        xms_app.code.branch(0x75, "x_f5");
        xms_app.code.emit(&[0x81, 0x7e, 0xec, 0x11, 0x11]); // regs.ax == 0x1111
        xms_app.code.branch(0x75, "x_f5");
        xms_app.code.emit(&[0x81, 0x7e, 0xf8, 0x77, 0x77]); // regs.bp == 0x7777
        xms_app.code.branch(0x75, "x_f5");
        xms_app.code.emit(&[0x81, 0x7e, 0xfa, 0x11, 0x11]); // regs.ds == 0x1111
        xms_app.code.branch(0x75, "x_f5");
        xms_app.code.emit(&[0x81, 0x7e, 0xfc, 0x22, 0x22]); // regs.es == 0x2222
        xms_app.code.branch(0x75, "x_f5");
        xms_app.code.emit(&[0xf7, 0x46, 0xfe, 0x01, 0x00]); // regs.flags & 1 (CF) == 1
        xms_app.code.branch(0x74, "x_f5");
        xms_app.code.emit(&[0xb8, 42, 0, 0x89, 0xec, 0x5d, 0xcb]);
        for (l, c) in [
            ("x_f1", 1u8),
            ("x_f2", 2),
            ("x_f3", 3),
            ("x_f4", 4),
            ("x_f5", 5),
        ] {
            xms_app.code.label(l);
            xms_app.code.emit(&[0xb8, c, 0, 0x89, 0xec, 0x5d, 0xcb]);
        }
        let xms_mz = link_objects(
            &[
                rt.clone(),
                host_omf::decode(&xms_app.finish_mir().unwrap(), "xms.obj").unwrap(),
            ],
            &LinkOptions::default(),
        )
        .unwrap()
        .0;

        // 2. Live 8086 + 4MB EMS test (ems=emsboard, memalias=24):
        //    rust16_int67(40h status, 41h frame, 42h free, 43h alloc 1 page, 44h map page 0)
        //    + far_poke16/far_peek16 round-trip in the EMS page frame + 45h free handle!
        let mut ems_app = Object::new("ems_test");
        ems_app.code.public("main16");
        ems_app.code.emit(&[
            0x55, 0x89, 0xe5, 0x83, 0xec,
            24, // [bp-20..bp]=Regs16, [bp-22]=frame_seg, [bp-24]=handle
            0x1e, 0x07, 0x8d, 0x7e, 0xec, 0xb9, 10, 0, 0x31, 0xc0, 0xf3, 0xab, 0xc7, 0x46, 0xec,
            0x00, 0x40, // regs.ax = 0x4000 (Get Status)
            0x8d, 0x46, 0xec, 0x50,
        ]);
        ems_app.code.far_call("rust16_int67");
        ems_app.code.emit(&[0x83, 0xc4, 2, 0x80, 0x7e, 0xed, 0]); // regs.ah == 0?
        ems_app.code.branch(0x75, "e_f1");
        ems_app.code.emit(&[
            0xc7, 0x46, 0xec, 0x00, 0x41, // regs.ax = 0x4100 (Get Page Frame)
            0x8d, 0x46, 0xec, 0x50,
        ]);
        ems_app.code.far_call("rust16_int67");
        ems_app.code.emit(&[0x83, 0xc4, 2, 0x80, 0x7e, 0xed, 0]);
        ems_app.code.branch(0x75, "e_f2");
        ems_app.code.emit(&[0x83, 0x7e, 0xee, 0]); // regs.bx (frame seg) != 0?
        ems_app.code.branch(0x74, "e_f2");
        ems_app.code.emit(&[0x8b, 0x46, 0xee, 0x89, 0x46, 0xea]); // [bp-22] = frame_seg
        ems_app.code.emit(&[
            0xc7, 0x46, 0xec, 0x00, 0x42, // regs.ax = 0x4200 (Get Unallocated Pages)
            0x8d, 0x46, 0xec, 0x50,
        ]);
        ems_app.code.far_call("rust16_int67");
        ems_app.code.emit(&[0x83, 0xc4, 2, 0x80, 0x7e, 0xed, 0]);
        ems_app.code.branch(0x75, "e_f3");
        ems_app.code.emit(&[0x83, 0x7e, 0xee, 0]); // regs.bx (free pages) > 0?
        ems_app.code.branch(0x74, "e_f3");
        // AH=43h BX=1 (Allocate 1 logical 16 KB page -> DX=handle)
        ems_app.code.emit(&[
            0xc7, 0x46, 0xec, 0x00, 0x43, 0xc7, 0x46, 0xee, 0x01, 0x00, 0x8d, 0x46, 0xec, 0x50,
        ]);
        ems_app.code.far_call("rust16_int67");
        ems_app.code.emit(&[0x83, 0xc4, 2, 0x80, 0x7e, 0xed, 0]);
        ems_app.code.branch(0x75, "e_f4");
        ems_app.code.emit(&[0x8b, 0x46, 0xf2, 0x89, 0x46, 0xe8]); // [bp-24] = handle
        // AH=44h AL=0 BX=0 DX=handle (Map logical page 0 into physical page 0)
        ems_app.code.emit(&[
            0xc7, 0x46, 0xec, 0x00, 0x44, 0xc7, 0x46, 0xee, 0x00, 0x00, 0x8b, 0x46, 0xe8, 0x89,
            0x46, 0xf2, 0x8d, 0x46, 0xec, 0x50,
        ]);
        ems_app.code.far_call("rust16_int67");
        ems_app.code.emit(&[0x83, 0xc4, 2, 0x80, 0x7e, 0xed, 0]);
        ems_app.code.branch(0x75, "e_f5");
        // Write 0xA55A to frame_seg:0000 and read it back via far_poke16/far_peek16
        ems_app.code.emit(&[
            0xff, 0x76, 0xea, // push frame_seg
            0x31, 0xc0, 0x50, // push 0
            0xb8, 0x5a, 0xa5, 0x50, // push 0xA55A
        ]);
        ems_app.code.far_call("rust16_far_poke16");
        ems_app.code.emit(&[
            0x83, 0xc4, 6, 0xff, 0x76, 0xea, // push frame_seg
            0x31, 0xc0, 0x50, // push 0
        ]);
        ems_app.code.far_call("rust16_far_peek16");
        ems_app.code.emit(&[0x83, 0xc4, 4, 0x3d, 0x5a, 0xa5]); // cmp ax, 0xA55A
        ems_app.code.branch(0x75, "e_f6");
        // AH=45h DX=handle (Release EMS handle)
        ems_app.code.emit(&[
            0xc7, 0x46, 0xec, 0x00, 0x45, 0x8b, 0x46, 0xe8, 0x89, 0x46, 0xf2, 0x8d, 0x46, 0xec,
            0x50,
        ]);
        ems_app.code.far_call("rust16_int67");
        ems_app.code.emit(&[0x83, 0xc4, 2, 0x80, 0x7e, 0xed, 0]);
        ems_app.code.branch(0x75, "e_f7");
        ems_app.code.emit(&[0xb8, 42, 0, 0x89, 0xec, 0x5d, 0xcb]);
        for (l, c) in [
            ("e_f1", 1u8),
            ("e_f2", 2),
            ("e_f3", 3),
            ("e_f4", 4),
            ("e_f5", 5),
            ("e_f6", 6),
            ("e_f7", 7),
        ] {
            ems_app.code.label(l);
            ems_app.code.emit(&[0xb8, c, 0, 0x89, 0xec, 0x5d, 0xcb]);
        }
        let ems_mz = link_objects(
            &[
                rt,
                host_omf::decode(&ems_app.finish_mir().unwrap(), "ems.obj").unwrap(),
            ],
            &LinkOptions::default(),
        )
        .unwrap()
        .0;

        for (tag, cpu, memalias, xms, ems, exe_bytes) in [
            ("286_xms", "286", 0u32, "true", "false", xms_mz),
            ("8086_ems", "8086", 24u32, "false", "emsboard", ems_mz),
        ] {
            let dir = std::env::temp_dir().join(format!("rust16-rt-{}-{tag}", std::process::id()));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            std::fs::write(dir.join("TEST.EXE"), &exe_bytes).unwrap();
            std::fs::write(
                dir.join("RUN.BAT"),
                "@echo off\r\nTEST.EXE\r\nif errorlevel 43 goto bad\r\nif errorlevel 42 goto ok\r\nif errorlevel 7 goto f7\r\nif errorlevel 6 goto f6\r\nif errorlevel 5 goto f5\r\nif errorlevel 4 goto f4\r\nif errorlevel 3 goto f3\r\nif errorlevel 2 goto f2\r\nif errorlevel 1 goto f1\r\necho ZERO>CODE.TXT\r\ngoto end\r\n:f1\r\necho E1>CODE.TXT\r\ngoto end\r\n:f2\r\necho E2>CODE.TXT\r\ngoto end\r\n:f3\r\necho E3>CODE.TXT\r\ngoto end\r\n:f4\r\necho E4>CODE.TXT\r\ngoto end\r\n:f5\r\necho E5>CODE.TXT\r\ngoto end\r\n:f6\r\necho E6>CODE.TXT\r\ngoto end\r\n:f7\r\necho E7>CODE.TXT\r\ngoto end\r\n:bad\r\necho BAD>CODE.TXT\r\ngoto end\r\n:ok\r\necho 42>CODE.TXT\r\n:end\r\n",
            )
            .unwrap();
            let conf = dir.join("dosbox.conf");
            std::fs::write(
                &conf,
                format!(
                    "[sdl]\noutput=surface\nautolock=false\n\
                     [dosbox]\nmemsize=4\nmemalias={memalias}\nmachine=vgaonly\nfastbioslogo=true\nstartbanner=false\n\
                     [cpu]\ncore=normal\ncputype={cpu}\ncycles=max\n\
                     [mixer]\nnosound=true\n\
                     [dos]\nxms={xms}\nems={ems}\numb=false\n\
                     [autoexec]\nmount c \"{}\"\nc:\ncall RUN.BAT\nexit\n",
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
            let code = std::fs::read_to_string(dir.join("CODE.TXT")).unwrap_or_default();
            let _ = std::fs::remove_dir_all(&dir);
            assert_eq!(
                code.trim(),
                "42",
                "{tag}: live XMS/EMS RT.OBJ hook test failed"
            );
        }
    }
}
