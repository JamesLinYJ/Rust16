//! DOS execution wrapper shared with the instruction-level verifier.

/// Return the image and the length of its executable prefix for the byte audit.
/// Build a pure-8086 `RUNWRAP.COM` image (ORG 0x100, 1 KiB total footprint) that:
/// 1. Shrinks its own MCB to 0x40 paragraphs (1 KiB) via `INT 21h/4Ah`.
/// 2. Redirects DOS handle 1 (stdout) to `out_path` and handle 2 (stderr) to `err_path` via `45h`/`3Ch`/`46h`.
/// 3. Executes `prog_path` with verbatim `cmd_tail` via `INT 21h/4Bh` (`AL=00`).
/// 4. Captures exact `INT 21h/4Dh` return code (`AL`) + termination status (`AH`) and writes `[AL, AH]` to `code_path`.
/// 5. Restores original handles 1 & 2 so DOS flushes both files before exiting.
pub fn build_runwrap_com(
    prog_path: &str,
    out_path: &str,
    err_path: &str,
    code_path: &str,
    cmd_tail: &[u8],
) -> Result<(Vec<u8>, usize), String> {
    if prog_path.len() >= 64
        || out_path.len() >= 32
        || err_path.len() >= 32
        || code_path.len() >= 32
    {
        return Err("DOS staging path too long for RUNWRAP.COM buffer".into());
    }
    if cmd_tail.len() > 126 {
        return Err("DOS command tail exceeds 126 bytes".into());
    }

    // Image spans offsets 0x0100..0x0340 (0x0240 = 576 bytes); stack lives at 0x0340..0x03FE.
    let mut img = vec![0u8; 0x0240];
    let mut pc: usize = 0; // relative to 0x0100
    let emit = |img: &mut Vec<u8>, pc: &mut usize, bytes: &[u8]| {
        img[*pc..*pc + bytes.len()].copy_from_slice(bytes);
        *pc += bytes.len();
    };

    // 1. mov sp, 0x03FE; mov ah, 0x4A; mov bx, 0x0040; int 0x21
    emit(&mut img, &mut pc, &[0xBC, 0xFE, 0x03]);
    emit(
        &mut img,
        &mut pc,
        &[0xB4, 0x4A, 0xBB, 0x40, 0x00, 0xCD, 0x21],
    );

    // 2. Save original stdout (1) -> [0x0334] and stderr (2) -> [0x0336]
    emit(
        &mut img,
        &mut pc,
        &[0xB4, 0x45, 0xBB, 0x01, 0x00, 0xCD, 0x21, 0xA3, 0x34, 0x03],
    );
    emit(
        &mut img,
        &mut pc,
        &[0xB4, 0x45, 0xBB, 0x02, 0x00, 0xCD, 0x21, 0xA3, 0x36, 0x03],
    );

    // 3. Create OUT.TXT (0x0240), DUP2 -> 1, close temp handle
    emit(
        &mut img,
        &mut pc,
        &[0xB4, 0x3C, 0x31, 0xC9, 0xBA, 0x40, 0x02, 0xCD, 0x21],
    );
    emit(&mut img, &mut pc, &[0x72, 0x00]); // jc exec_fail (patched below)
    let jc_out = pc - 1;
    emit(
        &mut img,
        &mut pc,
        &[0x89, 0xC3, 0xB4, 0x46, 0xB9, 0x01, 0x00, 0xCD, 0x21],
    );
    emit(&mut img, &mut pc, &[0xB4, 0x3E, 0xCD, 0x21]);

    // 4. Create ERR.TXT (0x0260), DUP2 -> 2, close temp handle
    emit(
        &mut img,
        &mut pc,
        &[0xB4, 0x3C, 0x31, 0xC9, 0xBA, 0x60, 0x02, 0xCD, 0x21],
    );
    emit(&mut img, &mut pc, &[0x72, 0x00]); // jc exec_fail (patched below)
    let jc_err = pc - 1;
    emit(
        &mut img,
        &mut pc,
        &[0x89, 0xC3, 0xB4, 0x46, 0xB9, 0x02, 0x00, 0xCD, 0x21],
    );
    emit(&mut img, &mut pc, &[0xB4, 0x3E, 0xCD, 0x21]);

    // 5. Populate EPB segments (CS) at 0x0324, 0x0328, 0x032C and save SS:SP at 0x0330..0x0333
    emit(&mut img, &mut pc, &[0x8C, 0xC8]); // mov ax, cs
    emit(&mut img, &mut pc, &[0xA3, 0x24, 0x03]); // mov [0x0324], ax
    emit(&mut img, &mut pc, &[0xA3, 0x28, 0x03]); // mov [0x0328], ax
    emit(&mut img, &mut pc, &[0xA3, 0x2C, 0x03]); // mov [0x032C], ax
    emit(&mut img, &mut pc, &[0x8C, 0x16, 0x30, 0x03]); // mov [0x0330], ss
    emit(&mut img, &mut pc, &[0x89, 0x26, 0x32, 0x03]); // mov [0x0332], sp

    // 6. EXEC child: mov ax, 0x4B00; mov dx, 0x0200; mov bx, 0x0320; int 0x21
    emit(
        &mut img,
        &mut pc,
        &[
            0xB8, 0x00, 0x4B, 0xBA, 0x00, 0x02, 0xBB, 0x20, 0x03, 0xCD, 0x21,
        ],
    );

    // 7. Restore SS:SP and DS=ES=CS without touching CF
    emit(&mut img, &mut pc, &[0xFA]); // cli
    emit(&mut img, &mut pc, &[0x2E, 0x8E, 0x16, 0x30, 0x03]); // mov ss, [cs:0x0330]
    emit(&mut img, &mut pc, &[0x2E, 0x8B, 0x26, 0x32, 0x03]); // mov sp, [cs:0x0332]
    emit(&mut img, &mut pc, &[0xFB]); // sti
    emit(&mut img, &mut pc, &[0x0E, 0x1F, 0x0E, 0x07]); // push cs; pop ds; push cs; pop es
    emit(&mut img, &mut pc, &[0x72, 0x00]); // jc exec_fail (patched below)
    let jc_exec = pc - 1;

    // 8. Query child return code: mov ah, 0x4D; int 0x21; save AL->[0x0338], AH->[0x0339]
    emit(&mut img, &mut pc, &[0xB4, 0x4D, 0xCD, 0x21]);
    emit(&mut img, &mut pc, &[0xA2, 0x38, 0x03]); // mov [0x0338], al
    emit(&mut img, &mut pc, &[0x88, 0x26, 0x39, 0x03]); // mov [0x0339], ah
    emit(&mut img, &mut pc, &[0xEB, 0x00]); // jmp short restore_and_write
    let jmp_restore = pc - 1;

    // exec_fail: save AL -> [0x0338], 0xFF -> [0x0339]
    let exec_fail_pc = pc;
    emit(&mut img, &mut pc, &[0xA2, 0x38, 0x03]); // mov [0x0338], al
    emit(&mut img, &mut pc, &[0xC6, 0x06, 0x39, 0x03, 0xFF]); // mov byte [0x0339], 0xFF

    // restore_and_write: restore handles 1 and 2, close duplicates
    let restore_pc = pc;
    emit(
        &mut img,
        &mut pc,
        &[
            0xB4, 0x46, 0x8B, 0x1E, 0x34, 0x03, 0xB9, 0x01, 0x00, 0xCD, 0x21,
        ],
    );
    emit(&mut img, &mut pc, &[0xB4, 0x3E, 0xCD, 0x21]);
    emit(
        &mut img,
        &mut pc,
        &[
            0xB4, 0x46, 0x8B, 0x1E, 0x36, 0x03, 0xB9, 0x02, 0x00, 0xCD, 0x21,
        ],
    );
    emit(&mut img, &mut pc, &[0xB4, 0x3E, 0xCD, 0x21]);

    // Write 2-byte CODE.BIN (0x0280) from [0x0338..0x033A]
    emit(
        &mut img,
        &mut pc,
        &[0xB4, 0x3C, 0x31, 0xC9, 0xBA, 0x80, 0x02, 0xCD, 0x21],
    );
    emit(&mut img, &mut pc, &[0x72, 0x00]); // jc done_exit
    let jc_code = pc - 1;
    emit(
        &mut img,
        &mut pc,
        &[
            0x89, 0xC3, 0xB4, 0x40, 0xB9, 0x02, 0x00, 0xBA, 0x38, 0x03, 0xCD, 0x21,
        ],
    );
    emit(&mut img, &mut pc, &[0xB4, 0x3E, 0xCD, 0x21]);

    // done_exit: mov ax, 0x4C00; int 0x21
    let done_pc = pc;
    emit(&mut img, &mut pc, &[0xB8, 0x00, 0x4C, 0xCD, 0x21]);

    assert!(pc <= 0x0100, "RUNWRAP code exceeded 256 bytes ({pc})");

    // Patch short relative branches
    let patch_rel8 = |img: &mut Vec<u8>, slot: usize, target: usize| -> Result<(), String> {
        let rel = (target as isize) - ((slot + 1) as isize);
        let byte = i8::try_from(rel)
            .map_err(|_| format!("RUNWRAP branch displacement out of range: {rel}"))?;
        img[slot] = byte as u8;
        Ok(())
    };
    patch_rel8(&mut img, jc_out, exec_fail_pc)?;
    patch_rel8(&mut img, jc_err, exec_fail_pc)?;
    patch_rel8(&mut img, jc_exec, exec_fail_pc)?;
    patch_rel8(&mut img, jmp_restore, restore_pc)?;
    patch_rel8(&mut img, jc_code, done_pc)?;

    // Populate fixed data block (offsets relative to 0x0100: subtract 0x0100)
    img[0x0100..0x0100 + prog_path.len()].copy_from_slice(prog_path.as_bytes());
    img[0x0140..0x0140 + out_path.len()].copy_from_slice(out_path.as_bytes());
    img[0x0160..0x0160 + err_path.len()].copy_from_slice(err_path.as_bytes());
    img[0x0180..0x0180 + code_path.len()].copy_from_slice(code_path.as_bytes());

    // PSP command tail at 0x02A0 (file offset 0x01A0): [len, bytes..., 0x0D]
    img[0x01A0] = cmd_tail.len() as u8;
    img[0x01A1..0x01A1 + cmd_tail.len()].copy_from_slice(cmd_tail);
    img[0x01A1 + cmd_tail.len()] = b'\r';

    // EPB at 0x0320 (file offset 0x0220): env=0, cmd_off=0x02A0, fcb1_off=0x005C, fcb2_off=0x006C
    img[0x0220..0x0222].copy_from_slice(&0u16.to_le_bytes());
    img[0x0222..0x0224].copy_from_slice(&0x02A0u16.to_le_bytes());
    img[0x0226..0x0228].copy_from_slice(&0x005Cu16.to_le_bytes());
    img[0x022A..0x022C].copy_from_slice(&0x006Cu16.to_le_bytes());

    Ok((img, pc))
}
