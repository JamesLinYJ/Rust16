//! `hybrid16`: single-binary hybrid 32-bit PM (`i386-unknown-dos`) / 16-bit RM
//! (`i8086-unknown-dos`) + runtime x87 auto-detect + multi-tier auto-cascading
//! extended/expanded memory (`PM32_FLAT -> XMS16 -> EMS16 -> CONV640K`) +
//! never-freeze bounded memory safety showcase.
//!
//! Compile ONE DOS 8.3 executable (`HYBRID16.EXE`) via
//! `cargo-rust16 build --hybrid --release` and run it unchanged across all
//! hardware & memory tiers:
//!   - 386+ with XMS + x87    (`PM32+x87`,       `ExtMem = PM32_FLAT`)
//!   - 386+ with XMS, no FPU  (`PM32+SoftFloat`, `ExtMem = PM32_FLAT`)
//!   - 286/386 RM16 + XMS     (`RM16+x87/soft`,  `ExtMem = XMS16`)
//!   - 8086/286 RM16 + EMS    (`RM16+x87/soft`,  `ExtMem = EMS16`)
//!   - 8086 bare 640 KB       (`RM16+x87/soft`,  `ExtMem = CONV640K`)
//!
//! Usage:
//!   HYBRID16.EXE              Run full tier, FPU, heap, 640 KB reserve, and ExtMem stress suite
//!   HYBRID16.EXE --oom-abort  Hold live ExtMem handle, saturate heap, zero-alloc OOM abort (exit 101)
//!   HYBRID16.EXE --panic-abort Hold live ExtMem handle, trigger infallible alloc panic (exit 101)
//!   HYBRID16.EXE --rounds N   Override float benchmark round count (default 120)
#![no_std]
#![no_main]

extern crate alloc;

use alloc::vec::Vec;
use core::hint::black_box;
use dos16::env::{self, RuntimeMode};
use dos16::extmem::{
    self, EMS_PAGE_SIZE, EMS_RESERVE_PAGES, EmsBlock, ExtMem, ExtMemBackend, ExtMemError,
    XMS_RESERVE_KB, XmsBlock,
};
use dos16::mem::{self, DosBlock, DosError, DosPool, SYSTEM_RESERVE_PARAS};
use dos16::{fpu, heap, println, time};

dos16::entry!(main);

fn hardware_tier_label(mode: RuntimeMode, x87: bool) -> &'static str {
    match (mode, x87) {
        (RuntimeMode::ProtectedMode32, true) => "PM32+x87",
        (RuntimeMode::ProtectedMode32, false) => "PM32+SoftFloat",
        (RuntimeMode::RealMode16, true) => "RM16+x87",
        (RuntimeMode::RealMode16, false) => "RM16+SoftFloat",
    }
}

/// Pure `f32` arithmetic kernel (`+`, `-`, `*`, `/`) exercising hardware x87 vs SoftFloat.
///
/// All intermediate values remain well-conditioned normals in `[0.5, 16.0]`, producing
/// an identical IEEE-754 bit pattern across all 4 hardware tiers.
#[inline(never)]
fn bench_f32_arith(rounds: u16) -> u32 {
    let mut acc = black_box(1.25f32);
    let mut r = 0u16;
    while r < rounds {
        let mut x = fpu::f32_add(1.5f32, fpu::f32_mul(r as f32, 0.015625f32));
        let mut k = 0u16;
        while k < 32 {
            let num = fpu::f32_add(fpu::f32_mul(x, x), 2.5f32);
            let den = fpu::f32_add(x, 1.25f32);
            let q = fpu::f32_div(num, den);
            acc = fpu::f32_add(fpu::f32_mul(acc, 0.75f32), q);
            x = fpu::f32_sub(x, 0.03125f32);
            if x < 0.75f32 {
                x = fpu::f32_add(x, 1.5f32);
            }
            k += 1;
        }
        r += 1;
    }
    acc.to_bits()
}

/// Pure `f64` arithmetic kernel (`+`, `-`, `*`, `/`) exercising hardware x87 vs SoftFloat.
#[inline(never)]
fn bench_f64_arith(rounds: u16) -> u64 {
    let mut acc = black_box(2.5f64);
    let mut r = 0u16;
    while r < rounds {
        let mut x = fpu::f64_add(1.25f64, fpu::f64_mul(r as f64, 0.03125f64));
        let mut k = 0u16;
        while k < 24 {
            let num = fpu::f64_add(fpu::f64_mul(x, x), 3.25f64);
            let den = fpu::f64_add(x, 1.5f64);
            let q = fpu::f64_div(num, den);
            acc = fpu::f64_add(fpu::f64_mul(acc, 0.875f64), q);
            x = fpu::f64_sub(x, 0.03125f64);
            if x < 0.75f64 {
                x = fpu::f64_add(x, 1.5f64);
            }
            k += 1;
        }
        r += 1;
    }
    acc.to_bits()
}

/// Verify bit-exact `sqrt` and masked x87 exception behavior (zero-divide & NaN never trap).
#[inline(never)]
fn verify_fpu_edges() -> bool {
    let s32_144 = fpu::f32_sqrt(black_box(144.0f32));
    let s32_2 = fpu::f32_sqrt(black_box(2.0f32));
    let s64_2 = fpu::f64_sqrt(black_box(2.0f64));
    if s32_144.to_bits() != 12.0f32.to_bits() {
        return false;
    }
    if s32_2.to_bits() != 0x3FB5_04F3 {
        return false;
    }
    if s64_2.to_bits() != 0x3FF6_A09E_667F_3BCD {
        return false;
    }

    // Masked x87 exceptions: must return +/-inf and NaN without triggering IRQ13/NMI.
    let inf32 = fpu::f32_div(black_box(1.0f32), black_box(0.0f32));
    let nan32_div = fpu::f32_div(black_box(0.0f32), black_box(0.0f32));
    let nan32_sqrt = fpu::f32_sqrt(black_box(-1.0f32));
    let inf64 = fpu::f64_div(black_box(1.0f64), black_box(0.0f64));
    let nan64_sqrt = fpu::f64_sqrt(black_box(-4.0f64));

    inf32.is_infinite()
        && inf32.is_sign_positive()
        && nan32_div.is_nan()
        && nan32_sqrt.is_nan()
        && inf64.is_infinite()
        && inf64.is_sign_positive()
        && nan64_sqrt.is_nan()
}

#[cfg(target_pointer_width = "16")]
const MAX_HEAP_STEP: usize = 4096;
#[cfg(not(target_pointer_width = "16"))]
const MAX_HEAP_STEP: usize = 1_048_576;

/// Saturate the managed near/XMS heap to 100% via `try_reserve_exact`, verify canary
/// and live stack headroom at peak pressure, then free all chunks and confirm 0 leaks.
#[inline(never)]
fn stress_heap_pressure() -> Result<(usize, usize), u8> {
    let before = heap::stats();
    if before.total_bytes == 0 || !heap::canary_intact() {
        return Err(2);
    }

    let mut chunks: Vec<Vec<u8>> = Vec::new();
    let _ = chunks.try_reserve(128);

    // Choose adaptive chunk steps so both 40 KiB RM16 heaps and 15 MiB PM32 heaps
    // saturate quickly without spending thousands of small iterations.
    let big_step = (before.free_bytes / 12).clamp(2048, MAX_HEAP_STEP);
    let steps = [big_step, big_step / 4, 4096, 1024, 256, 64];
    let mut hit_oom_cleanly = false;

    for &step in &steps {
        if step < 64 {
            continue;
        }
        loop {
            if chunks.len() == chunks.capacity() && chunks.try_reserve(16).is_err() {
                hit_oom_cleanly = true;
                break;
            }
            let mut v: Vec<u8> = Vec::new();
            if v.try_reserve_exact(step).is_err() {
                hit_oom_cleanly = true;
                break;
            }
            let tag = ((chunks.len() as u8).wrapping_mul(37)) ^ 0xA5;
            v.resize(step, 0);
            v[0] = tag;
            v[step - 1] = !tag;
            chunks.push(v);
        }
    }

    // Confirm an oversized request fails cleanly instead of corrupting the stack.
    let mut probe: Vec<u8> = Vec::new();
    if probe
        .try_reserve_exact(before.total_bytes.saturating_add(1024))
        .is_ok()
    {
        return Err(3);
    }
    if !hit_oom_cleanly {
        return Err(4);
    }

    let peak_stats = heap::stats();
    let peak_info = mem::system_memory_info();
    if !peak_info.canary_intact || peak_info.stack_headroom_bytes < heap::STACK_GUARD_BYTES {
        return Err(5);
    }

    // Verify sentinel bytes across every allocated chunk before releasing.
    for (idx, v) in chunks.iter().enumerate() {
        let tag = ((idx as u8).wrapping_mul(37)) ^ 0xA5;
        if v.first().copied() != Some(tag) || v.last().copied() != Some(!tag) {
            return Err(6);
        }
    }
    let chunk_count = chunks.len();
    drop(chunks);

    let after = heap::stats();
    if after.used_bytes != before.used_bytes || !heap::canary_intact() {
        return Err(7);
    }
    Ok((peak_stats.used_bytes, chunk_count))
}

/// Saturate DOS conventional memory up to 100% of the safe ceiling while keeping at
/// least `SYSTEM_RESERVE_PARAS` (16 KiB) free for DOS/`COMMAND.COM`, then release all blocks.
#[inline(never)]
fn stress_conventional_640k() -> Result<(u32, u16), u8> {
    let conv_before = mem::free_conventional_paras();
    let mut pool: DosPool<64> = DosPool::with_default_reserve();

    for &step_paras in &[2048u16, 512, 128, 32, 16] {
        loop {
            match pool.alloc(step_paras) {
                Ok(slot) => {
                    if let Some(blk) = pool.get_mut(slot) {
                        let pattern = [0x5Au8, (slot as u8).wrapping_add(1), 0xA5, 0x3C];
                        let mut verify = [0u8; 4];
                        if !blk.write(0, &pattern) || !blk.read(0, &mut verify) || verify != pattern
                        {
                            return Err(10);
                        }
                    }
                }
                Err(DosError::OUT_OF_MEMORY) => break,
                Err(_) => return Err(11),
            }
        }
    }

    let peak_kb = pool.allocated_bytes() / 1024;
    let conv_at_peak = mem::free_conventional_paras();

    // Critical anti-freeze invariant: DOS free conventional memory NEVER drops below
    // `SYSTEM_RESERVE_PARAS` (when the machine started with at least that much free).
    if conv_before >= SYSTEM_RESERVE_PARAS && conv_at_peak < SYSTEM_RESERVE_PARAS {
        return Err(12);
    }

    // Attempting to allocate into the OS reserve must fail cleanly with OUT_OF_MEMORY.
    if conv_at_peak > 0 && DosBlock::alloc_capped(conv_at_peak, SYSTEM_RESERVE_PARAS).is_ok() {
        return Err(13);
    }

    pool.clear();
    let conv_after = mem::free_conventional_paras();
    if conv_after < conv_before.saturating_sub(4) {
        return Err(14);
    }

    Ok((peak_kb, conv_at_peak))
}

/// Update an FNV-1a 32-bit hash over `bytes`.
fn fnv1a_update(mut h: u32, bytes: &[u8]) -> u32 {
    for &b in bytes {
        h ^= b as u32;
        h = h.wrapping_mul(0x0100_0193);
    }
    h
}

/// Exercise `ExtMem` across whichever highest memory tier is installed
/// (`PM32_FLAT -> XMS16 -> EMS16 -> CONV640K`): multi-MB / >64 KiB cross-page &
/// odd-offset/odd-length read/write verification, saturation reserve backpressure,
/// and strict zero-leak verification.
#[inline(never)]
fn stress_extmem() -> Result<(ExtMemBackend, u32, u32, u32), u8> {
    let p_before = extmem::probe();
    let max_avail = ExtMem::max_available_bytes();
    if max_avail < 4096 {
        return Err(1);
    }

    // Choose a substantial multi-MB / >64 KiB target matching the active tier.
    let target_bytes: u32 = match p_before.preferred_backend {
        ExtMemBackend::Pm32Flat => max_avail.min(262_144),
        ExtMemBackend::Xms16 => ((p_before.xms_safe_kb as u32) * 1024).min(1_572_864),
        ExtMemBackend::Ems16 => {
            ((p_before.ems_safe_pages as u32) * (EMS_PAGE_SIZE as u32)).min(1_572_864)
        }
        ExtMemBackend::Conv640K => p_before.conv_safe_bytes.min(98_304),
    };
    if target_bytes < 4096 {
        return Err(2);
    }

    let mut blk = ExtMem::alloc_best(target_bytes).map_err(|_| 3u8)?;
    let backend = blk.backend();
    let len = blk.len();

    // Seed sentinel guard bytes around odd-move regions to prove zero neighbor corruption.
    let guard_init = [0xAAu8; 64];
    blk.write(0, &guard_init).map_err(|_| 4u8)?;
    let tail_base = len - 64;
    blk.write(tail_base, &guard_init).map_err(|_| 4u8)?;

    // Test offsets spanning: start, odd offset + odd len, 16 KiB EMS page boundary,
    // 64 KiB segment boundary, high >1 MiB offset (when multi-MB), and final odd bytes.
    let mut hash = 0x811C_9DC5u32;
    let test_spans: [(u32, usize); 6] = [
        (1, 13),                            // odd start + odd len (guards byte 0 & 14)
        (16_380.min(len - 32), 29),         // crosses 16 KiB EMS page 0 -> page 1
        (65_530.min(len - 32), 27),         // crosses 64 KiB boundary (page 3 -> 4 / seg wrap)
        ((len / 2).saturating_sub(17), 35), // mid-block odd offset + odd len
        (len - 19, 17),                     // near-tail odd offset + odd len
        (len - 1, 1),                       // single final odd byte at `len - 1`
    ];

    for (span_idx, &(off, sz)) in test_spans.iter().enumerate() {
        if off + (sz as u32) > len {
            continue;
        }
        let mut wbuf = [0u8; 64];
        let mut rbuf = [0u8; 64];
        let mut j = 0usize;
        while j < sz {
            wbuf[j] =
                ((span_idx as u8).wrapping_mul(41)).wrapping_add((j as u8).wrapping_mul(7)) ^ 0x5C;
            j += 1;
        }
        blk.write(off, &wbuf[..sz]).map_err(|_| 5u8)?;
        blk.read(off, &mut rbuf[..sz]).map_err(|_| 6u8)?;
        if rbuf[..sz] != wbuf[..sz] {
            return Err(7);
        }
        hash = fnv1a_update(hash, &rbuf[..sz]);
    }

    // Confirm neighboring sentinel bytes around the odd write at `[1..14)` stayed untouched.
    let mut edge_check = [0u8; 16];
    blk.read(0, &mut edge_check).map_err(|_| 8u8)?;
    if edge_check[0] != 0xAA || edge_check[14] != 0xAA || edge_check[15] != 0xAA {
        return Err(9);
    }

    // Out-of-bounds access must fail cleanly with OutOfBounds.
    let mut oob = [0u8; 4];
    if blk.read(len - 2, &mut oob) != Err(ExtMemError::OutOfBounds) {
        return Err(10);
    }

    // Saturation & reserve backpressure check on XMS16 / EMS16 tiers.
    let mut peak_kb = blk.capacity_bytes() / 1024;
    match backend {
        ExtMemBackend::Xms16 => {
            if let Some(info_mid) = extmem::xms_detect() {
                let rem_kb = info_mid.safe_alloc_kb();
                let ballast = if rem_kb > 0 {
                    Some(XmsBlock::alloc_capped(rem_kb, XMS_RESERVE_KB).map_err(|_| 11u8)?)
                } else {
                    None
                };
                if let Some(ref b) = ballast {
                    peak_kb += b.kb() as u32;
                }
                let info_peak = extmem::xms_detect().ok_or(12u8)?;
                if p_before.xms_free_kb >= XMS_RESERVE_KB
                    && info_peak.largest_free_kb < XMS_RESERVE_KB
                {
                    return Err(13);
                }
                if XmsBlock::alloc_capped(1, XMS_RESERVE_KB).is_ok() {
                    return Err(14);
                }
                drop(ballast);
            }
        }
        ExtMemBackend::Ems16 => {
            if let Some(info_mid) = extmem::ems_detect() {
                let rem_pages = info_mid.safe_alloc_pages();
                let ballast = if rem_pages > 0 {
                    Some(EmsBlock::alloc_capped(rem_pages, EMS_RESERVE_PAGES).map_err(|_| 15u8)?)
                } else {
                    None
                };
                if let Some(ref b) = ballast {
                    peak_kb += (b.pages() as u32) * ((EMS_PAGE_SIZE / 1024) as u32);
                }
                let info_peak = extmem::ems_detect().ok_or(16u8)?;
                if p_before.ems_free_pages >= EMS_RESERVE_PAGES
                    && info_peak.free_pages < EMS_RESERVE_PAGES
                {
                    return Err(17);
                }
                if EmsBlock::alloc_capped(1, EMS_RESERVE_PAGES).is_ok() {
                    return Err(18);
                }
                drop(ballast);
            }
        }
        ExtMemBackend::Pm32Flat | ExtMemBackend::Conv640K => {}
    }

    let alloc_kb = len / 1024;
    drop(blk);

    // Confirm zero leaked handles & full tier capacity restoration.
    let (tx, te) = extmem::tracked_handle_counts();
    if tx != 0 || te != 0 {
        return Err(19);
    }
    let p_after = extmem::probe();
    if p_before.xms_present && p_after.xms_free_kb < p_before.xms_free_kb {
        return Err(20);
    }
    if p_before.ems_present && p_after.ems_free_pages < p_before.ems_free_pages {
        return Err(21);
    }

    Ok((backend, alloc_kb, peak_kb, hash))
}

fn print_extmem_probe() {
    let p = extmem::probe();
    let max_kb = ExtMem::max_available_bytes() / 1024;
    println!(
        "EXTMEM_PROBE preferred={} max_kb={} xms16_free_kb={} ems16_free_pages={} conv_free_kb={}",
        p.preferred_backend.as_str(),
        max_kb,
        p.xms_free_kb,
        p.ems_free_pages,
        ((p.conv_free_paras as u32) * 16) / 1024
    );
}

/// Hold a live `ExtMem` block (live XMS16/EMS16 handle when present!) across an
/// un-unwound OOM/panic abort to prove `extmem::release_all_handles()` frees 100%
/// of XMS/EMS handles even when `Drop` never runs.
fn hold_live_extmem_for_abort() -> Option<ExtMem> {
    let max_avail = ExtMem::max_available_bytes();
    let want = max_avail.min(131_072);
    if want < 4096 {
        return None;
    }
    if let Ok(blk) = ExtMem::alloc_best(want) {
        let (tx, te) = extmem::tracked_handle_counts();
        println!(
            "EXTMEM_HELD backend={} kb={} tracked={}/{}",
            blk.backend().as_str(),
            blk.capacity_bytes() / 1024,
            tx,
            te
        );
        Some(blk)
    } else {
        None
    }
}

fn run_oom_abort(tier: &str, mode: RuntimeMode, x87: bool) -> ! {
    println!(
        "HYBRID16 mode={} x87={} tier={} action=oom-abort",
        mode.as_str(),
        u8::from(x87),
        tier
    );
    print_extmem_probe();
    let held_ext = hold_live_extmem_for_abort();

    // Fill real heap memory to 100% first so the OOM occurs under authentic full-RAM pressure.
    let initial = heap::stats();
    let step = (initial.free_bytes / 8).clamp(1024, MAX_HEAP_STEP);
    let mut ballast: Vec<Vec<u8>> = Vec::new();
    let _ = ballast.try_reserve(64);
    loop {
        if ballast.len() == ballast.capacity() && ballast.try_reserve(8).is_err() {
            break;
        }
        let mut chunk: Vec<u8> = Vec::new();
        if chunk.try_reserve_exact(step).is_err() {
            break;
        }
        chunk.resize(step, 0xCC);
        ballast.push(chunk);
    }

    // Keep `held_ext` live (no Drop!) across `oom_abort` to prove zero-leak emergency cleanup.
    black_box(&held_ext);
    if !heap::canary_intact() {
        heap::emergency_abort(b"FATAL: canary corrupted prior to OOM abort\r\n");
    }
    let req = initial.total_bytes.saturating_add(4096);
    heap::oom_abort(req, 1)
}

fn run_panic_abort(tier: &str, mode: RuntimeMode, x87: bool) -> ! {
    println!(
        "HYBRID16 mode={} x87={} tier={} action=panic-abort",
        mode.as_str(),
        u8::from(x87),
        tier
    );
    print_extmem_probe();
    let held_ext = hold_live_extmem_for_abort();

    // Saturate the heap first so `Vec::with_capacity(4096)` genuinely hits
    // `GlobalAlloc::alloc -> null -> handle_alloc_error -> #[panic_handler] -> exit(101)`
    // on both 16-bit RM and 32-bit PM, while `held_ext` stays live (no Drop!).
    let initial = heap::stats();
    let step = (initial.free_bytes / 8).clamp(1024, MAX_HEAP_STEP);
    let mut ballast: Vec<Vec<u8>> = Vec::new();
    let _ = ballast.try_reserve(64);
    for &sz in &[step, 1024usize, 256] {
        loop {
            if ballast.len() == ballast.capacity() && ballast.try_reserve(8).is_err() {
                break;
            }
            let mut chunk: Vec<u8> = Vec::new();
            if chunk.try_reserve_exact(sz).is_err() {
                break;
            }
            chunk.resize(sz, 0xDD);
            ballast.push(chunk);
        }
    }
    let v: Vec<u8> = Vec::with_capacity(black_box(4096));
    black_box((held_ext, ballast, v));
    heap::emergency_abort(b"FATAL: unreachable after infallible OOM\r\n")
}

fn main() -> u8 {
    let mode = env::runtime_mode();
    let x87 = env::has_x87();
    let tier = hardware_tier_label(mode, x87);
    let args = env::args();

    let mut rounds: u16 = 120;
    let mut i = 0usize;
    while i < args.len() {
        let arg = args.get(i).unwrap_or("");
        if arg.eq_ignore_ascii_case("--oom-abort") {
            run_oom_abort(tier, mode, x87);
        } else if arg.eq_ignore_ascii_case("--panic-abort") {
            run_panic_abort(tier, mode, x87);
        } else if arg.eq_ignore_ascii_case("--rounds") {
            if let Some(val) = args.get(i + 1)
                && let Ok(n) = val.parse::<u16>()
                && n > 0
            {
                rounds = n;
            }
            i += 2;
            continue;
        }
        i += 1;
    }

    let (dos_major, dos_minor) = env::dos_version();
    let info = mem::system_memory_info();
    println!(
        "HYBRID16 dos={}.{:02} mode={} x87={} tier={} heap={}B conv_free={}KB xms={}KB headroom={}B canary={}",
        dos_major,
        dos_minor,
        mode.as_str(),
        u8::from(x87),
        tier,
        info.heap_total_bytes,
        info.conv_free_kb,
        info.xms_kb,
        info.stack_headroom_bytes,
        if info.canary_intact { "OK" } else { "BAD" }
    );
    print_extmem_probe();

    if !info.canary_intact {
        println!("FAIL: initial heap canary corrupted");
        return 1;
    }

    if !verify_fpu_edges() {
        println!("FAIL: FPU sqrt / masked-exception edge verification failed");
        return 2;
    }

    let t0 = time::bios_ticks();
    let f32_bits = bench_f32_arith(black_box(rounds));
    let dt_f32 = time::bios_ticks().wrapping_sub(t0);

    let t1 = time::bios_ticks();
    let f64_bits = bench_f64_arith(black_box(rounds));
    let dt_f64 = time::bios_ticks().wrapping_sub(t1);

    println!(
        "FPU_BENCH f32=0x{:08x} f32_ticks={} f64=0x{:016x} f64_ticks={} total_ticks={}",
        f32_bits,
        dt_f32,
        f64_bits,
        dt_f64,
        dt_f32.wrapping_add(dt_f64)
    );

    let (heap_peak, heap_chunks) = match stress_heap_pressure() {
        Ok(v) => v,
        Err(code) => {
            println!("FAIL: heap pressure stress failed (code={code})");
            return 20 + code;
        }
    };

    let (conv_peak_kb, conv_reserve_paras) = match stress_conventional_640k() {
        Ok(v) => v,
        Err(code) => {
            println!("FAIL: 640KB conventional reserve stress failed (code={code})");
            return 40 + code;
        }
    };

    let (ext_backend, ext_alloc_kb, ext_peak_kb, ext_hash) = match stress_extmem() {
        Ok(v) => v,
        Err(code) => {
            println!("FAIL: extmem stress failed (code={code})");
            return 70 + code;
        }
    };

    let final_info = mem::system_memory_info();
    if !final_info.canary_intact {
        println!("FAIL: final heap canary corrupted");
        return 60;
    }

    println!(
        "MEM_STRESS heap_peak={}B chunks={} conv_peak={}KB conv_reserve_left={}B canary=OK",
        heap_peak,
        heap_chunks,
        conv_peak_kb,
        (conv_reserve_paras as u32) * 16
    );
    let (tx, te) = extmem::tracked_handle_counts();
    println!(
        "EXTMEM_STRESS backend={} alloc_kb={} peak_kb={} xcheck=0x{:08x} leaked=0 tracked={}/{}",
        ext_backend.as_str(),
        ext_alloc_kb,
        ext_peak_kb,
        ext_hash,
        tx,
        te
    );
    println!(
        "HYBRID16 PASS tier={} mode={} x87={} f32=0x{:08x} f64=0x{:016x} reserve_ok=1 canary=OK",
        tier,
        mode.as_str(),
        u8::from(x87),
        f32_bits,
        f64_bits
    );
    0
}
