//! Encoding and optimality oracles independent of the production planner.
#[path = "../backend/src/argument.rs"]
mod argument;
use rust16::machine::Segment;

fn frame_bytes(base: i16, words: i16, dword: bool) -> usize {
    // Recursive enumeration of all ordered compositions into 1s and 2s.
    if words == 0 {
        return 0;
    }
    (1..=if dword { words.min(2) } else { 1 })
        .map(|k| {
            let at = base + 2 * (words - k);
            2 + k as usize
                + usize::from(!(-128..128).contains(&at))
                + frame_bytes(base, words - k, dword)
        })
        .min()
        .unwrap()
}

#[test]
fn frame_uses_only_exact_high_to_low_slices_and_shortest_pushes() {
    let mut code = Segment::default();
    code.emit(&[0x90]);
    for cpu in [86, 186, 286, 386] {
        for base in (-168i16..=144).chain([-32768, 32738, 32760, 32762, 32763, 32767]) {
            let limit = if cpu == 386 { 32 } else { 16 };
            for bytes in 0..=36 {
                let valid = (6..=limit).contains(&bytes)
                    && bytes % 2 == 0
                    && base.checked_add(bytes - 1).is_some();
                let cost = valid.then(|| frame_bytes(base, bytes / 2, cpu == 386));
                for speed in [false, true] {
                    code.bytes.truncate(1);
                    let emitted = argument::frame(&mut code, cpu, speed, base, bytes as u64);
                    let budget = 15 + usize::from(!(-128..128).contains(&base));
                    assert_eq!(emitted, cost.is_some_and(|c| speed || c <= budget));
                    assert_eq!(code.bytes[0], 0x90);
                    if !emitted {
                        assert_eq!(code.bytes.len(), 1);
                        continue;
                    }
                    assert_eq!(code.bytes.len() - 1, cost.unwrap());
                    let mut input = &code.bytes[1..];
                    let mut left = bytes;
                    while !input.is_empty() {
                        let wide = input[0] == 0x66;
                        if wide {
                            assert_eq!(cpu, 386);
                            input = &input[1..];
                        }
                        left -= if wide { 4 } else { 2 };
                        let (disp, n) = match input {
                            [0xff, 0x76, x, ..] => (i16::from(*x as i8), 3),
                            [0xff, 0xb6, x, y, ..] => (i16::from_le_bytes([*x, *y]), 4),
                            _ => panic!("unexpected {input:x?}"),
                        };
                        assert!(left >= 0);
                        assert_eq!(disp, base + left);
                        input = &input[n..];
                    }
                    assert_eq!(left, 0);
                }
            }
        }
    }
}

// Reference shortest path. Explore complete sequences without sharing
// subproblems, carrying concrete register contents rather than source indices.
fn enumerate(
    bits: u128,
    n: u32,
    cpu: u16,
    speed: bool,
    reg: Option<(u32, bool)>,
) -> (usize, usize) {
    if n == 0 {
        return (0, 0);
    }
    let mut best = (usize::MAX, usize::MAX);
    for width in [16u32, 32] {
        if width > n || (width == 32 && cpu != 386) {
            continue;
        }
        let wide = width == 32;
        let mask = if wide { u32::MAX } else { 65535 };
        let value = ((bits >> (n - width)) as u32) & mask;
        let mut follow = |len: usize, steps: usize, next| {
            let (b, k) = enumerate(bits, n - width, cpu, speed, next);
            let c = (b + len, k + steps);
            if if speed {
                (c.1, c.0) < (best.1, best.0)
            } else {
                c < best
            } {
                best = c;
            }
        };
        let prefix = usize::from(wide);
        if cpu >= 186 {
            let short = (value as i8 as i32 as u32) & mask == value;
            follow(
                prefix + 1 + if short { 1 } else { (width / 8) as usize },
                1,
                reg,
            );
        }
        let mut len = if value == 0 {
            2
        } else {
            1 + (width / 8) as usize
        };
        if let Some((old, full)) = reg
            && (full || !wide)
        {
            let diff = value.wrapping_sub(old) & mask;
            let changed = (value ^ old) & mask;
            if diff == 0 {
                len = 0;
            } else if diff == 1 || diff == mask {
                len = 1;
            } else if !wide && (changed & 0xff == 0 || changed & 0xff00 == 0) {
                len = 2;
            }
        }
        let load = len != 0;
        follow(
            1 + prefix + len + if load { prefix } else { 0 },
            1 + usize::from(load),
            if load { Some((value, wide)) } else { reg },
        );
    }
    best
}

// Decode only legal candidate instructions, starting with arbitrary EAX.
// Reconstruct the complete argument and check the instruction count.
fn decode(mut b: &[u8], cpu: u16, initial: u32) -> (u128, usize, usize) {
    let (mut ax, mut value, mut bytes, mut steps) = (initial, 0u128, 0, 0);
    while !b.is_empty() {
        steps += 1;
        let wide = b[0] == 0x66;
        if wide {
            assert_eq!(cpu, 386);
            b = &b[1..];
        }
        let mask = if wide { u32::MAX } else { 65535 };
        let width = if wide { 4 } else { 2 };
        let op = b[0];
        b = &b[1..];
        let mut imm = || {
            let mut d = [0u8; 4];
            d[..width].copy_from_slice(&b[..width]);
            b = &b[width..];
            u32::from_le_bytes(d)
        };
        let mut push = None;
        let old = ax;
        match op {
            0x68 if cpu >= 186 => push = Some(imm()),
            0x6a if cpu >= 186 => {
                push = Some(b[0] as i8 as i32 as u32);
                b = &b[1..];
            }
            0x50 => push = Some(ax),
            0x40 => ax = ax.wrapping_add(1),
            0x48 => ax = ax.wrapping_sub(1),
            0x31 => {
                assert_eq!(b[0], 0xc0);
                b = &b[1..];
                ax = 0;
            }
            0xb8 => ax = imm(),
            0xb0 | 0xb4 if !wide => {
                let shift = if op == 0xb0 { 0 } else { 8 };
                ax = (ax & !(255 << shift)) | (u32::from(b[0]) << shift);
                b = &b[1..];
            }
            _ => panic!("{cpu}: {op:02x}"),
        }
        ax = (ax & mask) | (old & !mask);
        if let Some(x) = push {
            value = (value << (8 * width)) | u128::from(x & mask);
            bytes += width;
        }
    }
    (value, bytes, steps)
}

#[test]
fn literal_matches_full_search_and_decodes_independently_of_initial_eax() {
    let mut code = Segment::default();
    let alphabet = [0u128, 1, 0xffff, 0x80ff, 0x00ff];
    let mut seed = 0xa325_87ef_7711_5793_8055_9288_aa55_7801u128;
    for bytes in [8usize, 16] {
        for k in 0..704 {
            seed ^= seed << 23;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            let mut v = k;
            let mut x = 0u128;
            for i in 0..4 {
                x |= alphabet[v % 5] << (16 * i);
                v /= 5;
            }
            if bytes == 16 {
                x |= (if k % 2 == 0 {
                    x
                } else {
                    x.rotate_left(16) ^ (seed & 0xffff)
                }) << 64;
            }
            if k >= 625 {
                x = seed >> (128 - 8 * bytes);
            }
            for cpu in [86, 186, 386] {
                for speed in [false, true] {
                    let (len, count) = enumerate(x, 8 * bytes as u32, cpu, speed, None);
                    code.bytes.clear();
                    code.emit(&[0x90]);
                    let ok = argument::literal(&mut code, cpu, speed, x, bytes as u64);
                    assert_eq!(ok, len <= 15 || (speed && count <= 10));
                    assert_eq!(code.bytes[0], 0x90);
                    if !ok {
                        assert_eq!(code.bytes.len(), 1);
                        continue;
                    }
                    let b = &code.bytes[1..];
                    assert_eq!(b.len(), len);
                    for initial in [0, u32::MAX, 0x1256_ab09] {
                        assert_eq!(decode(b, cpu, initial), (x, bytes, count), "{cpu}: {b:x?}");
                    }
                }
            }
        }
    }
    for n in [0, 4, 6, 7, 9, 12, 15, 17, 32, u64::MAX] {
        let before = code.bytes.clone();
        assert!(!argument::literal(&mut code, 386, true, 0, n));
        assert_eq!(before, code.bytes);
    }
}
