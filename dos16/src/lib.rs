//! Standard library for native 16-bit real-mode and 32-bit protected-mode x86 DOS
//! programs compiled with `rust16`.
//!
//! Provides idiomatic `#![no_std]` wrappers over DOS 2+ (`INT 21h`) and BIOS
//! (`INT 10h`, `INT 16h`, `INT 1Ah`) services, formatted console I/O (`print!`,
//! `println!`, `eprint!`, `eprintln!`), RAII file I/O with `Drop` auto-close,
//! directory iteration, zero-allocation PSP command-line argument parsing,
//! real-time clock helpers, far-memory access, OS-reserve-bounded conventional
//! and stack-guarded heap allocators, and runtime-dispatched x87 math helpers.
#![cfg_attr(not(test), no_std)]

#[cfg(feature = "alloc")]
pub extern crate alloc;

pub mod console;
pub mod env;
pub mod extmem;
pub mod fpu;
pub mod fs;
pub mod heap;
pub mod io;
pub mod mem;
pub mod raw;
pub mod task;
pub mod time;

pub use io::DosError;

#[cfg(all(feature = "alloc", not(test)))]
#[global_allocator]
static __DOS16_GLOBAL_ALLOC: heap::DosAllocator = heap::DosAllocator::new();

#[cfg(all(feature = "alloc", not(test)))]
pub(crate) fn global_heap_stats() -> heap::HeapStats {
    __DOS16_GLOBAL_ALLOC.stats()
}

#[cfg(all(feature = "alloc", not(test)))]
pub(crate) fn global_heap_end() -> usize {
    __DOS16_GLOBAL_ALLOC.heap_end()
}

#[cfg(all(feature = "alloc", not(test)))]
pub(crate) fn global_heap_canary_intact() -> bool {
    __DOS16_GLOBAL_ALLOC.canary_intact()
}

/// Return types accepted by [`entry!`]-wrapped `main` functions.
pub trait Termination {
    /// Convert the return value into an 8-bit DOS process exit status (`ERRORLEVEL`).
    fn report(self) -> u8;
}

impl Termination for () {
    #[inline]
    fn report(self) -> u8 {
        0
    }
}

impl Termination for u8 {
    #[inline]
    fn report(self) -> u8 {
        self
    }
}

impl Termination for u16 {
    #[inline]
    fn report(self) -> u8 {
        self as u8
    }
}

impl Termination for i32 {
    #[inline]
    fn report(self) -> u8 {
        self as u8
    }
}

impl<T: Termination, E: core::fmt::Display> Termination for Result<T, E> {
    fn report(self) -> u8 {
        match self {
            Ok(v) => v.report(),
            Err(e) => {
                use core::fmt::Write;
                let mut err = io::stderr();
                let _ = writeln!(err, "Error: {}", e);
                1
            }
        }
    }
}

/// Define the DOS program entry point (`main16` in 16-bit RM, `_start32` in
/// 32-bit PM `--hybrid`) backed by an idiomatic Rust function.
///
/// The target function may return `()`, `u8`, `u16`, `i32`, or `Result<T, E>` where
/// `T: Termination` and `E: core::fmt::Display`.
///
/// # Example
/// ```ignore
/// #![no_std]
/// #![no_main]
/// dos16::entry!(main);
/// fn main() -> u8 {
///     dos16::println!("Hello, DOS!");
///     0
/// }
/// ```
#[macro_export]
macro_rules! entry {
    ($main:path) => {
        #[cfg(not(all(target_pointer_width = "32", target_os = "none")))]
        #[unsafe(no_mangle)]
        pub extern "C" fn main16() -> u16 {
            let code = $crate::Termination::report($main()) as u16;
            $crate::extmem::release_all_handles();
            code
        }

        #[cfg(all(target_pointer_width = "32", target_os = "none"))]
        #[unsafe(link_section = ".text.entry")]
        #[unsafe(no_mangle)]
        pub extern "C" fn _start32(_boot_info: *const $crate::raw::Dos32BootInfo) -> u32 {
            let code = $crate::Termination::report($main()) as u32;
            $crate::extmem::release_all_handles();
            code
        }
    };
}

#[cfg(all(feature = "default-panic", not(test)))]
static IN_PANIC: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);

#[cfg(all(feature = "default-panic", not(test)))]
#[panic_handler]
fn panic(info: &core::panic::PanicInfo<'_>) -> ! {
    use core::fmt::Write;
    use core::sync::atomic::Ordering;

    // Always release tracked 16-bit XMS/EMS handles first (idempotent, zero-alloc).
    extmem::release_all_handles();

    // Re-entrancy guard: if formatting or an inner handler panics recursively,
    // immediately take the zero-allocation emergency stderr + exit(101) path.
    if IN_PANIC.swap(true, Ordering::SeqCst) {
        heap::emergency_abort(b"FATAL: recursive panic/OOM\r\n");
    }
    let mut err = io::stderr();
    let _ = writeln!(err, "PANIC: {}", info);
    raw::exit(101)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn regs16_layout_and_helpers() {
        assert_eq!(core::mem::size_of::<raw::Regs16>(), 20);
        let mut r = raw::Regs16::zeroed();
        r.set_ax_bytes(0x3D, 0x02);
        assert_eq!(r.ax, 0x3D02);
        assert_eq!(r.ah(), 0x3D);
        assert_eq!(r.al(), 0x02);
        r.flags = raw::Regs16::CF | raw::Regs16::ZF;
        assert!(r.carry());
        assert!(r.zero());
    }

    #[test]
    fn args_parse_tail_whitespace_and_quotes() {
        let parsed = env::Args::parse_tail(b"  wc  \"hello world\"  foo=\"bar baz\" \"\"  end\r\n");
        assert_eq!(parsed.len(), 5);
        assert_eq!(parsed.get(0), Some("wc"));
        assert_eq!(parsed.get(1), Some("hello world"));
        assert_eq!(parsed.get(2), Some("foo=bar baz"));
        assert_eq!(parsed.get(3), Some(""));
        assert_eq!(parsed.get(4), Some("end"));
        assert_eq!(parsed.get(5), None);
        let mut it = parsed.iter();
        assert_eq!(it.next(), Some("wc"));
        assert_eq!(it.next(), Some("hello world"));
        assert_eq!(it.count(), 3);
    }

    #[test]
    fn args_parse_empty() {
        assert!(env::Args::parse_tail(b"").is_empty());
        assert!(env::Args::parse_tail(b"   \t \r").is_empty());
    }

    #[test]
    fn near_arena_slice_allocation() {
        let mut backing = [0u8; 64];
        let mut arena = mem::NearArena::from_slice(&mut backing);
        let a = arena.alloc_bytes(3, 1).unwrap();
        a.copy_from_slice(&[1, 2, 3]);
        let before = arena.used();
        // Non-power-of-two alignments must be rejected cleanly without corrupting `pos`.
        assert!(arena.alloc_bytes(4, 3).is_none());
        assert!(arena.alloc_bytes(4, 6).is_none());
        assert_eq!(arena.used(), before);
        let v = arena.alloc_val(0x1234u16).unwrap();
        assert_eq!(*v, 0x1234);
        assert!(arena.used() >= 5);
        assert!(arena.alloc_bytes(128, 1).is_none());
    }

    #[test]
    fn args_parse_psp_edge_cases() {
        // Embedded CR stops parsing immediately (ignores stale PSP bytes after CR).
        let embedded = env::Args::parse_tail(b" alpha beta\rstale_garbage");
        assert_eq!(embedded.len(), 2);
        assert_eq!(embedded.get(0), Some("alpha"));
        assert_eq!(embedded.get(1), Some("beta"));

        // Tabs outside/inside quotes and unclosed quote.
        let quoted = env::Args::parse_tail(b"\tfirst\t\"a\tb\"\t\"unclosed tail");
        assert_eq!(quoted.len(), 3);
        assert_eq!(quoted.get(0), Some("first"));
        assert_eq!(quoted.get(1), Some("a\tb"));
        assert_eq!(quoted.get(2), Some("unclosed tail"));

        // Max 127-byte PSP tail with 64 single-char arguments ("a b a b ...").
        let mut max_many = [b' '; 127];
        for i in 0..64 {
            max_many[i * 2] = b'a' + (i as u8 % 26);
        }
        let parsed_many = env::Args::parse_tail(&max_many);
        assert_eq!(parsed_many.len(), 64);
        assert_eq!(parsed_many.get(0), Some("a"));
        assert_eq!(parsed_many.get(63), Some("l"));

        // Max 127-byte single contiguous argument (also truncates inputs > 127 bytes).
        let max_one = [b'x'; 140];
        let parsed_one = env::Args::parse_tail(&max_one);
        assert_eq!(parsed_one.len(), 1);
        assert_eq!(parsed_one.get(0).unwrap().len(), 127);

        // Invalid UTF-8 OEM bytes: iter_bytes is exact, iter skips invalid UTF-8 honestly.
        let oem = env::Args::parse_tail(&[b'o', b'k', b' ', 0x82, 0xFF, b' ', b'z']);
        assert_eq!(oem.len(), 3);
        assert_eq!(oem.iter_bytes().len(), 3);
        assert_eq!(oem.iter_bytes().nth(1), Some(&[0x82, 0xFF][..]));
        let utf8_args: Vec<&str> = oem.iter().collect();
        assert_eq!(utf8_args, vec!["ok", "z"]);
    }

    #[test]
    fn free_list_heap_tiny_remainder_absorption_conserves_bytes() {
        use core::alloc::Layout;
        let mut backing = vec![0u8; 2048];
        let mut heap = heap::FreeListHeap::empty();
        unsafe { heap.init(backing.as_mut_ptr() as usize, backing.len()) };
        let initial = heap.stats();

        let assert_conserved = |h: &heap::FreeListHeap| {
            let s = h.stats();
            assert_eq!(
                s.used_bytes + s.free_bytes,
                initial.total_bytes,
                "byte conservation violated: {:?}",
                s
            );
        };

        // Sweep sizes 1..=64 and alignments 1..=32 to force < MIN_BLOCK_SIZE prefix/suffix splits.
        for align in [1usize, 2, 4, 8, 16, 32] {
            let mut live = Vec::new();
            for sz in 1usize..=48 {
                let layout = Layout::from_size_align(sz, align).unwrap();
                let p = heap.alloc(layout);
                if p.is_null() {
                    break;
                }
                assert_eq!((p as usize) % align, 0);
                assert_conserved(&heap);
                live.push((p, layout));
            }
            // In-place shrink & grow by tiny deltas (1..7 bytes) to hit < MIN_BLOCK_SIZE remainders.
            for (p, layout) in &mut live {
                let shrunk = layout.size().saturating_sub(3).max(1);
                let np = unsafe { heap.realloc(*p, *layout, shrunk) };
                assert!(!np.is_null());
                *p = np;
                *layout = Layout::from_size_align(shrunk, layout.align()).unwrap();
                assert_conserved(&heap);
            }
            for (p, layout) in live {
                unsafe { heap.dealloc(p, layout) };
                assert_conserved(&heap);
            }
            let done = heap.stats();
            assert_eq!(done.used_bytes, 0);
            assert_eq!(done.free_bytes, initial.total_bytes);
            assert_eq!(done.free_blocks, 1);
        }
    }

    #[test]
    fn dos_error_formatting() {
        assert_eq!(DosError::FILE_NOT_FOUND.code(), 2);
        assert_eq!(DosError::FILE_NOT_FOUND.message(), "file not found");
        assert_eq!(
            format!("{}", DosError::ACCESS_DENIED),
            "access denied (code 5)"
        );
    }

    #[test]
    fn free_list_heap_alignments_coalescing_and_oom() {
        use core::alloc::Layout;
        let mut backing = vec![0u8; 8192];
        let mut heap = heap::FreeListHeap::empty();
        unsafe { heap.init(backing.as_mut_ptr() as usize, backing.len()) };
        let initial = heap.stats();
        assert!(initial.total_bytes >= 8000);
        assert_eq!(initial.used_bytes, 0);
        assert_eq!(initial.free_bytes, initial.total_bytes);
        assert_eq!(initial.free_blocks, 1);

        // Zero-sized allocation returns non-null aligned pointer without consuming bytes.
        let zst_layout = Layout::from_size_align(0, 16).unwrap();
        let z = heap.alloc(zst_layout);
        assert!(!z.is_null());
        assert_eq!((z as usize) % 16, 0);
        assert_eq!(heap.stats().used_bytes, 0);
        unsafe { heap.dealloc(z, zst_layout) };

        // Arbitrary alignments 1..=64.
        let mut ptrs = Vec::new();
        for &align in &[1usize, 2, 4, 8, 16, 32, 64] {
            let layout = Layout::from_size_align(37, align).unwrap();
            let p = heap.alloc(layout);
            assert!(!p.is_null(), "alloc failed for align {align}");
            assert_eq!((p as usize) % align, 0);
            unsafe { core::ptr::write_bytes(p, align as u8, 37) };
            ptrs.push((p, layout, align as u8));
        }
        // Verify data integrity, then free out of order (middle, first, last...) to test both forward & backward coalescing.
        for &(p, _, byte) in &ptrs {
            let slice = unsafe { core::slice::from_raw_parts(p, 37) };
            assert!(slice.iter().all(|&b| b == byte));
        }
        for idx in [3, 1, 5, 0, 2, 6, 4] {
            let (p, layout, _) = ptrs[idx];
            unsafe { heap.dealloc(p, layout) };
        }
        let after = heap.stats();
        assert_eq!(after.used_bytes, 0);
        assert_eq!(after.free_bytes, initial.total_bytes);
        assert_eq!(
            after.free_blocks, 1,
            "expected full coalescing back to 1 block"
        );

        // OOM returns null cleanly.
        assert!(
            heap.alloc(Layout::from_size_align(16384, 8).unwrap())
                .is_null()
        );
    }

    #[test]
    fn free_list_heap_realloc_and_churn() {
        use core::alloc::Layout;
        let mut backing = vec![0u8; 4096];
        let mut heap = heap::FreeListHeap::empty();
        unsafe { heap.init(backing.as_mut_ptr() as usize, backing.len()) };
        let initial = heap.stats();

        // In-place grow + shrink + move.
        let l1 = Layout::from_size_align(24, 8).unwrap();
        let p1 = heap.alloc(l1);
        assert!(!p1.is_null());
        unsafe {
            for i in 0..24 {
                *p1.add(i) = (i as u8).wrapping_mul(3);
            }
        }
        // Grow in place (free space immediately follows p1).
        let p2 = unsafe { heap.realloc(p1, l1, 120) };
        assert_eq!(p2, p1, "expected in-place growth");
        for i in 0..24 {
            assert_eq!(unsafe { *p2.add(i) }, (i as u8).wrapping_mul(3));
        }
        // Place a blocker after p2, then shrink p2 and grow past blocker (forces move).
        let l2 = Layout::from_size_align(120, 8).unwrap();
        let blocker_l = Layout::from_size_align(32, 8).unwrap();
        let blocker = heap.alloc(blocker_l);
        assert!(!blocker.is_null());
        let p3 = unsafe { heap.realloc(p2, l2, 32) };
        assert_eq!(p3, p2);
        let l3 = Layout::from_size_align(32, 8).unwrap();
        let p4 = unsafe { heap.realloc(p3, l3, 256) };
        assert!(!p4.is_null());
        for i in 0..24 {
            assert_eq!(unsafe { *p4.add(i) }, (i as u8).wrapping_mul(3));
        }
        unsafe {
            heap.dealloc(blocker, blocker_l);
            heap.dealloc(p4, Layout::from_size_align(256, 8).unwrap());
        }

        // 250-cycle alloc/free churn stress test verifying zero fragmentation leak.
        for round in 0..250usize {
            let mut live = Vec::new();
            for k in 0..8usize {
                let sz = 16 + ((round * 17 + k * 29) % 160);
                let align = 1usize << ((round + k) % 5);
                let layout = Layout::from_size_align(sz, align).unwrap();
                let p = heap.alloc(layout);
                assert!(!p.is_null(), "churn OOM at round {round} k {k}");
                assert_eq!((p as usize) % align, 0);
                unsafe { core::ptr::write_bytes(p, (round ^ k) as u8, sz) };
                live.push((p, layout));
            }
            for (p, layout) in live.into_iter().rev() {
                unsafe { heap.dealloc(p, layout) };
            }
        }
        let final_stats = heap.stats();
        assert_eq!(final_stats.used_bytes, 0);
        assert_eq!(final_stats.free_bytes, initial.total_bytes);
        assert_eq!(final_stats.free_blocks, 1);
    }

    #[test]
    fn task_block_on_and_yield() {
        async fn compute(base: u32) -> u32 {
            let mut acc = base;
            task::yield_now().await;
            acc += 10;
            task::yield_now().await;
            acc * 2
        }
        assert_eq!(task::block_on(compute(11)), 42);
        assert_eq!(task::block_on_bounded(compute(11), 2), None);
        assert_eq!(task::block_on_bounded(compute(11), 3), Some(42));
    }

    #[test]
    fn dos32_boot_info_abi_layout() {
        use core::mem::{offset_of, size_of};
        use raw::Dos32BootInfo;

        assert_eq!(size_of::<Dos32BootInfo>(), 0x70);
        assert_eq!(offset_of!(Dos32BootInfo, magic), 0x00);
        assert_eq!(offset_of!(Dos32BootInfo, version), 0x04);
        assert_eq!(offset_of!(Dos32BootInfo, entry_va), 0x08);
        assert_eq!(offset_of!(Dos32BootInfo, prog32_size), 0x0C);
        assert_eq!(offset_of!(Dos32BootInfo, bss_end), 0x10);
        assert_eq!(offset_of!(Dos32BootInfo, heap_base), 0x14);
        assert_eq!(offset_of!(Dos32BootInfo, heap_end), 0x18);
        assert_eq!(offset_of!(Dos32BootInfo, stack_top), 0x1C);
        assert_eq!(offset_of!(Dos32BootInfo, stack_bottom), 0x20);
        assert_eq!(offset_of!(Dos32BootInfo, xms_base_phys), 0x24);
        assert_eq!(offset_of!(Dos32BootInfo, xms_kb), 0x28);
        assert_eq!(offset_of!(Dos32BootInfo, conv_free_kb), 0x2C);
        assert_eq!(offset_of!(Dos32BootInfo, psp_seg), 0x30);
        assert_eq!(offset_of!(Dos32BootInfo, bounce_seg), 0x32);
        assert_eq!(offset_of!(Dos32BootInfo, bounce_size), 0x34);
        assert_eq!(offset_of!(Dos32BootInfo, has_x87), 0x38);
        assert_eq!(offset_of!(Dos32BootInfo, is_pm32), 0x39);
        assert_eq!(offset_of!(Dos32BootInfo, _reserved), 0x3A);
        assert_eq!(offset_of!(Dos32BootInfo, int21_fn), 0x3C);
        assert_eq!(offset_of!(Dos32BootInfo, int10_fn), 0x40);
        assert_eq!(offset_of!(Dos32BootInfo, int16_fn), 0x44);
        assert_eq!(offset_of!(Dos32BootInfo, int1a_fn), 0x48);
        assert_eq!(offset_of!(Dos32BootInfo, write_handle_fn), 0x4C);
        assert_eq!(offset_of!(Dos32BootInfo, far_peek8_fn), 0x50);
        assert_eq!(offset_of!(Dos32BootInfo, far_poke8_fn), 0x54);
        assert_eq!(offset_of!(Dos32BootInfo, far_peek16_fn), 0x58);
        assert_eq!(offset_of!(Dos32BootInfo, far_poke16_fn), 0x5C);
        assert_eq!(offset_of!(Dos32BootInfo, far_copy_fn), 0x60);
        assert_eq!(offset_of!(Dos32BootInfo, rm_read_fn), 0x64);
        assert_eq!(offset_of!(Dos32BootInfo, rm_write_fn), 0x68);
        assert_eq!(offset_of!(Dos32BootInfo, exit_fn), 0x6C);
    }

    #[test]
    fn free_list_heap_canary_and_live_sp_watermark() {
        use core::alloc::Layout;

        let mut backing = vec![0u8; 2048];
        let mut heap = heap::FreeListHeap::empty();
        unsafe { heap.init_with_canary(backing.as_mut_ptr() as usize, backing.len()) };

        assert!(heap.is_initialized());
        assert!(heap.check_canary());
        assert_eq!(heap.canary_addr(), heap.heap_end());
        assert!(heap.heap_end() > heap.heap_start());

        // Enforce a dynamic live-SP watermark strictly below heap_end.
        let watermark = heap.heap_start() + 512;
        let layout_ok = Layout::from_size_align(256, 8).unwrap();
        let p1 = heap.alloc_bounded(layout_ok, watermark);
        assert!(!p1.is_null());
        assert!((p1 as usize) + 256 <= watermark);

        // Requesting another 384 bytes would cross `watermark` even though total free > 1500 B.
        let layout_over = Layout::from_size_align(384, 8).unwrap();
        assert!(heap.alloc_bounded(layout_over, watermark).is_null());

        // Realloc in-place must also refuse crossing `watermark`.
        assert!(unsafe { heap.realloc_bounded(p1, layout_ok, 600, watermark) }.is_null());

        // Once watermark rises back to heap_end, the same realloc succeeds.
        let p2 = unsafe { heap.realloc_bounded(p1, layout_ok, 600, heap.heap_end()) };
        assert!(!p2.is_null());
        unsafe { heap.dealloc(p2, Layout::from_size_align(600, 8).unwrap()) };
        assert!(heap.check_canary());

        // Corrupting a single byte in the canary guard band must be detected immediately.
        let canary_ptr = heap.canary_addr() as *mut u8;
        unsafe {
            let orig = core::ptr::read_volatile(canary_ptr.add(7));
            core::ptr::write_volatile(canary_ptr.add(7), orig ^ 0xFF);
        }
        assert!(!heap.check_canary());
    }

    #[test]
    fn capped_conventional_alloc_math_and_oom_formatting() {
        // Exact boundary and overflow-free behavior for OS reserve cap.
        assert_eq!(mem::max_capped_alloc_paras(4096, 1024), 3072);
        assert_eq!(mem::max_capped_alloc_paras(512, 1024), 0);
        assert!(!mem::capped_alloc_allowed(4096, 0, 1024));
        assert!(mem::capped_alloc_allowed(4096, 3072, 1024));
        assert!(!mem::capped_alloc_allowed(4096, 3073, 1024));
        assert!(!mem::capped_alloc_allowed(u16::MAX, u16::MAX, 1));
        assert!(mem::capped_alloc_allowed(u16::MAX, u16::MAX - 1024, 1024));
        assert!(!mem::capped_alloc_allowed(1024, 1, 1024));

        // Zero-alloc decimal integer formatter used by `oom_abort`.
        for val in [0usize, 1, 9, 10, 4096, 65535, usize::MAX] {
            let mut buf = [0u8; 32];
            let mut pos = 0usize;
            heap::push_usize_dec(&mut buf, &mut pos, val);
            assert_eq!(core::str::from_utf8(&buf[..pos]).unwrap(), format!("{val}"));
        }
    }

    #[test]
    fn soft_sqrt_matches_ieee754_exact() {
        let f32_cases: &[f32] = &[
            0.0,
            -0.0,
            1.0,
            2.0,
            3.0,
            4.0,
            0.25,
            0.5,
            123_456.79,
            1e-30,
            1e30,
            f32::MIN_POSITIVE,
            f32::from_bits(1),           // smallest positive subnormal
            f32::from_bits(0x007F_FFFF), // largest subnormal
            f32::MAX,
            f32::INFINITY,
            f32::NEG_INFINITY,
            -1.0,
            f32::NAN,
        ];
        for &x in f32_cases {
            let got = fpu::soft_sqrt_f32(x);
            let want = x.sqrt();
            if want.is_nan() {
                assert!(got.is_nan(), "f32 sqrt({x}) expected NaN, got {got}");
            } else {
                assert_eq!(
                    got.to_bits(),
                    want.to_bits(),
                    "f32 sqrt({x}) mismatch: got={got} ({:#010x}) want={want} ({:#010x})",
                    got.to_bits(),
                    want.to_bits()
                );
            }
        }

        let f64_cases: &[f64] = &[
            0.0,
            -0.0,
            1.0,
            2.0,
            3.0,
            4.0,
            0.25,
            0.5,
            987654321.1234567,
            1e-200,
            1e200,
            f64::MIN_POSITIVE,
            f64::from_bits(1),
            f64::from_bits(0x000F_FFFF_FFFF_FFFF),
            f64::MAX,
            f64::INFINITY,
            f64::NEG_INFINITY,
            -42.0,
            f64::NAN,
        ];
        for &x in f64_cases {
            let got = fpu::soft_sqrt_f64(x);
            let want = x.sqrt();
            if want.is_nan() {
                assert!(got.is_nan(), "f64 sqrt({x}) expected NaN, got {got}");
            } else {
                assert_eq!(
                    got.to_bits(),
                    want.to_bits(),
                    "f64 sqrt({x}) mismatch: got={got} ({:#018x}) want={want} ({:#018x})",
                    got.to_bits(),
                    want.to_bits()
                );
            }
        }
        // Also verify 512 pseudo-random f32 and f64 bit patterns (normal + subnormal).
        let mut rng = 0x9E37_79B9_7F4A_7C15u64;
        for _ in 0..512 {
            rng = rng
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            let x32 = f32::from_bits((rng as u32) & 0x7FFF_FFFF);
            let g32 = fpu::soft_sqrt_f32(x32);
            let w32 = x32.sqrt();
            if w32.is_nan() {
                assert!(g32.is_nan());
            } else {
                assert_eq!(g32.to_bits(), w32.to_bits());
            }
            let x64 = f64::from_bits(rng & 0x7FFF_FFFF_FFFF_FFFF);
            let g64 = fpu::soft_sqrt_f64(x64);
            let w64 = x64.sqrt();
            if w64.is_nan() {
                assert!(g64.is_nan());
            } else {
                assert_eq!(g64.to_bits(), w64.to_bits());
            }
        }
    }

    #[test]
    fn extmem_emb_move_layout_and_ems_chunking() {
        use core::mem::{offset_of, size_of};
        use extmem::EmbMoveStruct;

        assert_eq!(size_of::<EmbMoveStruct>(), 16);
        assert_eq!(offset_of!(EmbMoveStruct, length), 0x00);
        assert_eq!(offset_of!(EmbMoveStruct, src_handle), 0x04);
        assert_eq!(offset_of!(EmbMoveStruct, src_offset), 0x06);
        assert_eq!(offset_of!(EmbMoveStruct, dst_handle), 0x0A);
        assert_eq!(offset_of!(EmbMoveStruct, dst_offset), 0x0C);

        // IVT validity rejects null segment (including 0000:0000 on bare 8086).
        assert!(!extmem::ems_ivt_valid(0, 0));
        assert!(!extmem::ems_ivt_valid(0, 0x1234));
        assert!(extmem::ems_ivt_valid(0xC800, 0x0000));

        // Verify EMS 16 KiB cross-page chunking covers arbitrary spans exactly.
        let mut fake_ems = vec![0u8; 4 * extmem::EMS_PAGE_SIZE];
        for (idx, byte) in fake_ems.iter_mut().enumerate() {
            *byte = ((idx * 37) ^ (idx >> 8)) as u8;
        }
        for &(off, len) in &[
            (0u32, 1usize),
            (16_383, 2),      // straddles page 0 -> page 1 by 1 byte
            (16_383, 16_386), // spans pages 0, 1, and 2
            (32_768, 32_768), // exact 2-page transfer
            (65_535, 1),      // final byte of page 3
        ] {
            let mut out = Vec::with_capacity(len);
            let mut done = 0usize;
            while done < len {
                let (page, in_page, chunk) = extmem::ems_chunk_step(off + done as u32, len - done);
                assert!(chunk > 0);
                assert!((in_page as usize) + chunk <= extmem::EMS_PAGE_SIZE);
                let base = (page as usize) * extmem::EMS_PAGE_SIZE + (in_page as usize);
                out.extend_from_slice(&fake_ems[base..base + chunk]);
                done += chunk;
            }
            assert_eq!(out.as_slice(), &fake_ems[off as usize..off as usize + len]);
        }
    }

    #[test]
    fn extmem_xms_odd_plan_roundtrip_and_neighbor_preservation() {
        // Exhaustively simulate XMS even-only 2-byte-staged read & write over a 64-byte block.
        const BLOCK_LEN: usize = 64;
        for off in 0..BLOCK_LEN {
            for len in 0..=(BLOCK_LEN - off) {
                let mut xms_mem: [u8; BLOCK_LEN] =
                    core::array::from_fn(|i| (i as u8).wrapping_mul(3) ^ 0x5A);
                let orig = xms_mem;
                let payload: Vec<u8> = (0..len).map(|i| (i as u8).wrapping_add(0xC0)).collect();

                // Simulate XmsBlock::write using plan_xms_move (strictly even offset & even length!).
                let plan = extmem::plan_xms_move(off as u32, len);
                if let Some(even_off) = plan.lead_even_off {
                    let e = even_off as usize;
                    assert_eq!(e % 2, 0);
                    assert!(e + 2 <= BLOCK_LEN);
                    let mut pair = [xms_mem[e], xms_mem[e + 1]];
                    pair[1] = payload[0];
                    xms_mem[e..e + 2].copy_from_slice(&pair);
                }
                if plan.bulk_len > 0 {
                    let b = plan.bulk_off as usize;
                    assert_eq!(b % 2, 0);
                    assert_eq!(plan.bulk_len % 2, 0);
                    assert!(b + plan.bulk_len <= BLOCK_LEN);
                    let s = plan.bulk_slice_start;
                    xms_mem[b..b + plan.bulk_len].copy_from_slice(&payload[s..s + plan.bulk_len]);
                }
                if let Some(even_off) = plan.tail_even_off {
                    let e = even_off as usize;
                    assert_eq!(e % 2, 0);
                    assert!(e + 2 <= BLOCK_LEN);
                    let mut pair = [xms_mem[e], xms_mem[e + 1]];
                    pair[0] = payload[plan.tail_slice_idx];
                    xms_mem[e..e + 2].copy_from_slice(&pair);
                }

                // Every byte outside [off .. off + len) MUST be untouched; inside MUST match payload.
                assert_eq!(&xms_mem[..off], &orig[..off]);
                assert_eq!(&xms_mem[off..off + len], payload.as_slice());
                assert_eq!(&xms_mem[off + len..], &orig[off + len..]);

                // Simulate XmsBlock::read using plan_xms_move.
                let mut readback = vec![0u8; len];
                if let Some(even_off) = plan.lead_even_off {
                    let e = even_off as usize;
                    readback[0] = xms_mem[e + 1];
                }
                if plan.bulk_len > 0 {
                    let b = plan.bulk_off as usize;
                    let s = plan.bulk_slice_start;
                    readback[s..s + plan.bulk_len].copy_from_slice(&xms_mem[b..b + plan.bulk_len]);
                }
                if let Some(even_off) = plan.tail_even_off {
                    let e = even_off as usize;
                    readback[plan.tail_slice_idx] = xms_mem[e];
                }
                assert_eq!(readback, payload);
            }
        }
    }

    #[test]
    fn extmem_cascade_selection_and_handle_table() {
        use extmem::ExtMemBackend;

        // 4-tier cascade: PM32 -> XMS16 -> EMS16 -> Conv640K -> None.
        assert_eq!(extmem::select_backend(1000, 1000, 1000, 1000, 0), None);
        assert_eq!(
            extmem::select_backend(1024, 2048, 4096, 512, 1024),
            Some(ExtMemBackend::Pm32Flat)
        );
        assert_eq!(
            extmem::select_backend(512, 2048, 4096, 512, 1024),
            Some(ExtMemBackend::Xms16)
        );
        assert_eq!(
            extmem::select_backend(0, 512, 4096, 1024, 1024),
            Some(ExtMemBackend::Ems16)
        );
        assert_eq!(
            extmem::select_backend(0, 0, 512, 1024, 1024),
            Some(ExtMemBackend::Conv640K)
        );
        assert_eq!(extmem::select_backend(0, 0, 0, 512, 1024), None);

        // Fixed zero-alloc handle registry supports 16 handles, removal, and idempotent drain.
        let mut tbl = extmem::HandleTable::new();
        assert!(tbl.is_empty());
        assert!(tbl.has_free_slot());
        for h in 1u16..=16 {
            assert!(tbl.insert(h));
        }
        assert!(!tbl.has_free_slot());
        assert!(!tbl.insert(99));
        assert_eq!(tbl.len(), 16);
        assert!(tbl.remove(7));
        assert!(!tbl.remove(7));
        assert!(tbl.has_free_slot());
        assert!(tbl.insert(77));
        let mut drained = Vec::new();
        while let Some(h) = tbl.pop_any() {
            drained.push(h);
        }
        assert_eq!(drained.len(), 16);
        assert!(tbl.is_empty());
        assert_eq!(tbl.pop_any(), None);
    }
}
