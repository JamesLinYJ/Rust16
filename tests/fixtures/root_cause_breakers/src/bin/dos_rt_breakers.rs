//! Phase F Root-Cause Breaker Suite — Runtime & dos16 (L3, L4, D1, D2, D3, D4):
//!   L3: INT 10h/AX=1130h ES:BP-clobbering BIOS call via raw::int10 preserves caller BP/DS=SS
//!   L4 + D2: File::write(&[]) and rust16_write_handle(h, p, 0) do NOT truncate non-empty file
//!   D1: Moved ReadDir + simultaneous interleaved ReadDir iterators (no dangling stack DTA!)
//!   D3: FreeListHeap 1..3-byte odd-remainder alloc/realloc/free churn => 0 leaked bytes
//!   D4: env::Args::parse_tail max 126B tail, tabs, unclosed quotes
#![no_std]
#![no_main]

extern crate alloc;

use alloc::vec::Vec;
use core::hint::black_box;
use dos16::fs::{self, DosError, File, OpenMode, ReadDir, SeekFrom};
use dos16::{env, heap, println, raw};

unsafe extern "C" {
    fn rust16_write_handle(handle: u16, ptr: *const u8, len: u16) -> i16;
}

dos16::entry!(main);

// --- L3: BIOS INT 10h/1130h modifies ES:BP — must return it in regs AND preserve caller BP/DS=SS ---
#[inline(never)]
fn test_l3_bios_bp_clobber() -> bool {
    let canary_a = black_box(0x1357u16);
    let canary_b = black_box(0x2468u16);
    let ds_before = raw::ds_seg();

    let mut regs = raw::Regs16::zeroed();
    regs.ax = 0x1130; // VGA BIOS: Get Font Information (returns ES:BP = ROM font ptr, CX = bytes/char)
    regs.bx = 0x0600; // BH = 6 (ROM 8x16 font)
    regs.bp = 0xDEAD;
    regs.es = 0xBEEF;
    unsafe {
        raw::int10(&mut regs);
    }

    let ds_after = raw::ds_seg();
    // Caller locals & DS=SS must survive intact; BIOS must have updated ES/BP/CX (not left 0xBEEF/0xDEAD)
    let ok = canary_a == 0x1357
        && canary_b == 0x2468
        && ds_before == ds_after
        && regs.es != 0xBEEF
        && regs.cx >= 8;
    if !ok {
        println!(
            "L3 fail: canaries=({:x},{:x}) ds=({:x},{:x}) es={:x} bp={:x} cx={}",
            canary_a, canary_b, ds_before, ds_after, regs.es, regs.bp, regs.cx
        );
    }
    ok
}

// --- L4 + D2: File::write(&[]) and rust16_write_handle(h, p, 0) must NOT truncate ---
#[inline(never)]
fn test_l4_d2_zero_write_non_truncation() -> bool {
    let path = "ZWRITE.TMP";
    let _ = fs::remove_file(path);
    let res: Result<bool, DosError> = (|| {
        {
            let mut f = File::create(path)?;
            f.write_all(b"0123456789")?;
        }
        {
            let mut f = File::open_mode(path, OpenMode::ReadWrite)?;
            f.seek(SeekFrom::Start(3))?;
            // 1. Safe File::write(&[]) must return Ok(0) and NOT truncate at pos 3!
            let n = f.write(&[])?;
            if n != 0 {
                return Ok(false);
            }
        }
        // 2. Direct RT.OBJ rust16_write_handle(h, ptr, 0) must ALSO return 0 and NOT truncate!
        {
            let name_z = b"ZWRITE.TMP\0";
            let mut regs = raw::Regs16::new();
            regs.ax = 0x3D02; // open read-write
            regs.dx = name_z.as_ptr() as usize as u16;
            unsafe {
                raw::int21(&mut regs);
            }
            if regs.carry() {
                return Err(DosError(regs.ax));
            }
            let h = regs.ax;
            // Seek to offset 3
            let mut sregs = raw::Regs16::new();
            sregs.ax = 0x4200;
            sregs.bx = h;
            sregs.cx = 0;
            sregs.dx = 3;
            unsafe {
                raw::int21(&mut sregs);
            }
            let dummy = [0u8; 1];
            let raw_n = unsafe { rust16_write_handle(h, dummy.as_ptr(), 0) };
            let mut cregs = raw::Regs16::new();
            cregs.ax = 0x3E00;
            cregs.bx = h;
            unsafe {
                raw::int21(&mut cregs);
            }
            if raw_n != 0 {
                return Ok(false);
            }
        }
        // Reopen and verify ALL 10 bytes are still intact!
        let mut buf = [0u8; 16];
        let n = {
            let mut f = File::open(path)?;
            if f.file_size()? != 10 {
                return Ok(false);
            }
            f.read_to_buf(&mut buf)?
        };
        if n != 10 || &buf[..10] != b"0123456789" {
            return Ok(false);
        }
        // 3. Explicit truncate_at_pos() MUST still truncate cleanly to 3 bytes!
        {
            let mut f = File::open_mode(path, OpenMode::ReadWrite)?;
            f.seek(SeekFrom::Start(3))?;
            f.truncate_at_pos()?;
        }
        let trunc_len = File::open(path)?.file_size()?;
        fs::remove_file(path)?;
        Ok(trunc_len == 3)
    })();
    match res {
        Ok(true) => true,
        other => {
            println!("L4/D2 fail: {:?}", other);
            let _ = fs::remove_file(path);
            false
        }
    }
}

// --- D1: Moved ReadDir + simultaneous interleaved ReadDir iterators ---
#[inline(never)]
fn open_dir_moved(pattern: &str) -> Result<ReadDir, DosError> {
    // Returning ReadDir by value moves it off this stack frame; also scribble stack space!
    let _pad = black_box([0xAAu8; 64]);
    fs::read_dir(pattern)
}

#[inline(never)]
fn scribble_stack() -> u16 {
    let mut junk = [0x55u8; 128];
    for (i, b) in junk.iter_mut().enumerate() {
        *b = (i as u8).wrapping_mul(37);
    }
    u16::from(black_box(junk[63]))
}

#[inline(never)]
fn test_d1_moved_and_interleaved_readdir() -> bool {
    let files = ["AA_1.TMP", "AA_2.TMP", "AA_3.TMP", "BB_1.TMP", "BB_2.TMP"];
    for f in &files {
        let _ = fs::remove_file(f);
        if fs::write_file(f, f.as_bytes()).is_err() {
            println!("D1 setup write fail: {}", f);
            return false;
        }
    }

    let ok = (|| -> Result<bool, DosError> {
        let mut it_a = open_dir_moved("AA_*.TMP")?;
        let _ = scribble_stack();
        let mut it_b = open_dir_moved("BB_*.TMP")?;
        let _ = scribble_stack();

        let mut count_a = 0u8;
        let mut count_b = 0u8;
        let mut done_a = false;
        let mut done_b = false;

        // Interleave stepping BOTH iterators alternately!
        while !done_a || !done_b {
            if !done_a {
                match it_a.next() {
                    Some(Ok(e)) => {
                        if !e.name().starts_with("AA_") {
                            println!("D1 wrong A entry: {}", e.name());
                            return Ok(false);
                        }
                        count_a += 1;
                    }
                    Some(Err(e)) => return Err(e),
                    None => done_a = true,
                }
            }
            let _ = scribble_stack();
            if !done_b {
                match it_b.next() {
                    Some(Ok(e)) => {
                        if !e.name().starts_with("BB_") {
                            println!("D1 wrong B entry: {}", e.name());
                            return Ok(false);
                        }
                        count_b += 1;
                    }
                    Some(Err(e)) => return Err(e),
                    None => done_b = true,
                }
            }
        }
        Ok(count_a == 3 && count_b == 2)
    })();

    for f in &files {
        let _ = fs::remove_file(f);
    }
    match ok {
        Ok(true) => true,
        other => {
            println!("D1 fail: {:?}", other);
            false
        }
    }
}

// --- D3: FreeListHeap 1..3-byte odd-remainder absorption => exact 0 leaked bytes ---
#[inline(never)]
fn test_d3_heap_odd_remainder_conservation() -> bool {
    // Warm up lazy heap initialization first, then capture baseline stats.
    {
        let warmup: Vec<u8> = Vec::with_capacity(16);
        drop(black_box(warmup));
    }
    let before = heap::stats();
    let odd_sizes: [usize; 11] = [1, 2, 3, 5, 7, 9, 13, 17, 33, 65, 129];

    for round in 0u16..40 {
        let mut live: Vec<Vec<u8>> = Vec::with_capacity(12);
        for (idx, &sz) in odd_sizes.iter().enumerate() {
            let mut v = Vec::with_capacity(sz);
            v.resize(sz, ((round as usize + idx) & 0xff) as u8);
            live.push(v);
        }
        // Trigger shrink_to_fit (in-place shrink with 1..3B remainders!) and reserve (in-place grow!)
        for (idx, v) in live.iter_mut().enumerate() {
            if idx % 2 == 0 {
                v.push(0xAA);
                v.push(0xBB);
            } else if v.len() > 2 {
                v.truncate(v.len() - 1);
                v.shrink_to_fit();
            }
        }
        // Drop in alternating orders
        if round % 2 == 0 {
            while let Some(v) = live.pop() {
                drop(v);
            }
        } else {
            drop(live);
        }
    }

    // Also exercise raw GlobalAlloc::realloc with 1..3-byte remainders (< HDR_SIZE = 4)
    unsafe {
        use alloc::alloc::{Layout, alloc, dealloc, realloc};
        for rem in [1usize, 2, 3, 5, 6, 7] {
            let l1 = Layout::from_size_align_unchecked(100, 1);
            let p = alloc(l1);
            let p2 = realloc(p, l1, 100 - rem);
            let _ = black_box(p2);
            dealloc(p2, Layout::from_size_align_unchecked(100 - rem, 1));
        }
        for tail in [1usize, 2, 3] {
            let la = Layout::from_size_align_unchecked(32, 2);
            let lb = Layout::from_size_align_unchecked(32, 2);
            let lc = Layout::from_size_align_unchecked(32, 2);
            let pa = alloc(la);
            let pb = alloc(lb);
            let pc = alloc(lc);
            dealloc(pb, lb);
            let pa2 = realloc(pa, la, 32 + 32 - tail);
            dealloc(pa2, Layout::from_size_align_unchecked(32 + 32 - tail, 2));
            dealloc(pc, lc);
        }
    }

    let after = heap::stats();
    let ok = after.used_bytes == before.used_bytes
        && after.free_bytes == before.free_bytes
        && after.free_blocks == before.free_blocks;
    if !ok {
        println!(
            "D3 leak/fragment fail: before=(used={} free={} blocks={}) after=(used={} free={} blocks={})",
            before.used_bytes,
            before.free_bytes,
            before.free_blocks,
            after.used_bytes,
            after.free_bytes,
            after.free_blocks
        );
    }
    ok
}

// --- D4: env::Args::parse_tail edge cases (126B max, tabs, empty quotes, unclosed quote) ---
#[inline(never)]
fn test_d4_env_args_edges() -> bool {
    let p1 = env::Args::parse_tail(b"\tfirst\t\"two\twords\"\t\"\"\t\"unclosed tail\r");
    let ok1 = p1.len() == 4
        && p1.get(0) == Some("first")
        && p1.get(1) == Some("two\twords")
        && p1.get(2) == Some("")
        && p1.get(3) == Some("unclosed tail");

    // 126-byte tail (max PSP command tail length before CR)
    let mut long_tail = [b'a'; 127];
    long_tail[60] = b' ';
    long_tail[126] = b'\r';
    let p2 = env::Args::parse_tail(&long_tail);
    let ok2 =
        p2.len() == 2 && p2.get(0).map(str::len) == Some(60) && p2.get(1).map(str::len) == Some(65);

    // Post-CR trailing garbage in PSP tail MUST be ignored; 63 single-char args in 126B must all parse!
    let p3 = env::Args::parse_tail(b"alpha beta\rSTALE_GARBAGE\0MORE");
    let ok3 = p3.len() == 2 && p3.get(0) == Some("alpha") && p3.get(1) == Some("beta");

    let mut many = [b' '; 126];
    let mut i = 0usize;
    while i < 126 {
        many[i] = b'x';
        i += 2;
    }
    let p4 = env::Args::parse_tail(&many);
    let ok4 = p4.len() == 63 && p4.get(0) == Some("x") && p4.get(62) == Some("x");

    // NearArena must reject non-power-of-two alignments (3, 6), accept 0 (byte align), & DosBlock::alloc(0) must err
    let mut backing = [0u8; 32];
    let mut arena = dos16::mem::NearArena::from_slice(&mut backing);
    let ok5 = arena.alloc_bytes(4, 3).is_none()
        && arena.alloc_bytes(4, 6).is_none()
        && arena.alloc_bytes(4, 0).is_some()
        && dos16::mem::DosBlock::alloc(0).is_err();

    if !ok1 || !ok2 || !ok3 || !ok4 || !ok5 {
        println!(
            "D4 fail: ok1={} ok2={} ok3={} ok4={} ok5={} p1.len={} p2.len={} p3.len={} p4.len={}",
            ok1,
            ok2,
            ok3,
            ok4,
            ok5,
            p1.len(),
            p2.len(),
            p3.len(),
            p4.len()
        );
    }
    ok1 && ok2 && ok3 && ok4 && ok5
}

fn main() -> u8 {
    let checks: [(&str, bool); 5] = [
        ("l3_bios_bp_clobber", test_l3_bios_bp_clobber()),
        (
            "l4_d2_zero_write_non_trunc",
            test_l4_d2_zero_write_non_truncation(),
        ),
        (
            "d1_moved_interleaved_readdir",
            test_d1_moved_and_interleaved_readdir(),
        ),
        (
            "d3_heap_odd_remainder",
            test_d3_heap_odd_remainder_conservation(),
        ),
        ("d4_env_args_edges", test_d4_env_args_edges()),
    ];
    let mut fails = 0u8;
    for (name, ok) in checks {
        if ok {
            println!("[PASS] {}", name);
        } else {
            println!("[FAIL] {}", name);
            fails += 1;
        }
    }
    if fails == 0 {
        println!("DOS RT BREAKERS ALL PASS");
    }
    fails
}
