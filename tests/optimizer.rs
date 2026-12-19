//! Compiler algorithms which can be exercised without loading rustc_private.
#[path = "../backend/src/storage.rs"]
mod storage;

#[path = "../backend/src/flow.rs"]
mod flow;

#[allow(dead_code)]
#[path = "../backend/src/peephole.rs"]
mod peephole;

use peephole::{frame_bytes, optimize_exit, optimize_tail};
use rust16::machine::{Reloc, RelocKind, Segment};
use storage::{Lifetimes, members};

#[path = "../backend/src/integer.rs"]
mod integer;

#[path = "../backend/src/address.rs"]
mod address;

#[allow(dead_code)]
#[path = "../backend/src/helpers.rs"]
mod helpers;

#[test]
fn wide_division_entries_survive_omf_splitting_and_independent_gc() {
    use helpers::Helper::*;
    use rust16::host_omf::{Object, decode, gc_atoms, split_into_atoms};

    for (q, r, body, old_lengths) in [
        (Udiv64, Urem64, "__r16_udivrem64", [170, 170]),
        (Sdiv64, Srem64, "__r16_sdivrem64", [284, 281]),
        (Udiv128, Urem128, "__r16_udivrem128", [317, 317]),
        (Sdiv128, Srem128, "__r16_sdivrem128", [515, 512]),
    ] {
        let mut separate = 0;
        for (h, limit) in [q, r].into_iter().zip(old_lengths) {
            let mut s = Segment::default();
            helpers::emit_all(&[h].into_iter().collect(), &mut s);
            s.relax_branches().unwrap();
            assert_eq!(s.publics, [(h.symbol().to_string(), 0)]);
            assert!(s.bytes.len() <= limit, "{h:?} grew to {}", s.bytes.len());
            separate += s.bytes.len();
        }
        let mut obj = Object::new("shared-divmod");
        obj.splittable_functions = true;
        helpers::emit_all(&[q, r].into_iter().collect(), &mut obj.code);
        obj.code.relax_branches().unwrap();
        assert!(obj.code.bytes.len() < separate);
        let parsed = decode(&obj.finish().unwrap(), "div.obj").unwrap();
        let atoms = split_into_atoms(&[parsed]);
        assert_eq!(atoms.len(), 3);
        for roots in [
            vec![q.symbol()],
            vec![r.symbol()],
            vec![q.symbol(), r.symbol()],
        ] {
            let (kept, dropped) = gc_atoms(&atoms, &roots);
            assert_eq!(dropped, 2 - roots.len());
            let mut seen = Vec::new();
            for atom in kept {
                assert_eq!(atom.segments.len(), 1);
                let seg = &atom.segments[0];
                let [(name, 0)] = seg.publics.as_slice() else {
                    panic!("bad entry")
                };
                seen.push(name.as_str());
                let [reloc] = seg.relocs.as_slice() else {
                    panic!("missing edge")
                };
                assert_eq!(reloc.kind, RelocKind::Far32);
                assert_eq!(reloc.addend, 0);
                if name == body {
                    assert_eq!(reloc.symbol, "rust16_abort");
                    assert_eq!(seg.data[reloc.offset - 1], 0x9a);
                } else {
                    assert!(roots.contains(&name.as_str()));
                    assert_eq!(reloc.symbol, body);
                    assert_eq!(reloc.offset, 4);
                    assert_eq!(seg.data[3], 0xea);
                    assert_eq!(seg.data.len(), 8);
                }
            }
            assert!(seen.contains(&body));
            assert!(roots.iter().all(|name| seen.contains(name)));
        }
    }
}

#[test]
fn shared_labels_can_retry_missing_symbols_and_keep_fixed_calls() {
    let mut s = Segment::default();
    s.label("top");
    s.relative(0xe8, "later");
    s.branch(0x74, "later");
    let unpatched = s.bytes.clone();
    assert!(s.relax_branches().unwrap_err().contains("later"));
    assert_eq!(s.bytes, unpatched);
    s.label("later");
    s.relative(0xe9, "top");
    s.relax_branches().unwrap();
    assert_eq!(s.bytes, [0xe8, 0, 0, 0xeb, 0xfb]);
    assert_eq!(s.label_offset("later"), 3);
    s.relative(0xe8, "later");
    s.relax_branches().unwrap();
    assert_eq!(s.bytes[5..], [0xe8, 0xfb, 0xff]);
}

#[test]
fn coupled_rel8_edges_must_be_selected_together() {
    use rust16::machine::relax::{BranchEntry, shorten_branches_and_invert};
    for cpu in [86, 186, 286, 386] {
        let mut code = vec![0x90; 134];
        let mut targets = [0, 134];
        let edges = [
            BranchEntry {
                start: 0,
                end: 5,
                target_label: 1,
                condition: Some(0x74),
                relaxable: true,
            },
            BranchEntry {
                start: 129,
                end: 134,
                target_label: 0,
                condition: Some(0x75),
                relaxable: true,
            },
        ];
        shorten_branches_and_invert(
            &mut code,
            &mut targets,
            &edges,
            &mut [],
            &mut [],
            &mut [],
            cpu,
        )
        .unwrap();
        assert_eq!(targets, [0, 128]);
        assert_eq!(&code[..2], &[0x74, 126]);
        assert_eq!(&code[126..], &[0x75, 128]);
        assert_eq!(&code[2..126], &[0x90; 124]);

        let mut seg = Segment::default();
        seg.label("top");
        seg.branch(0x74, "end");
        seg.emit(&[0x90; 124]);
        seg.branch(0x75, "top");
        seg.label("end");
        seg.relax_branches().unwrap();
        assert_eq!(seg.bytes, code);
    }
}

#[test]
fn empty_chains_and_long_widening_cascades_are_iterative() {
    let mut empty = Segment::default();
    for _ in 0..12000 {
        empty.branch(0x75, "end");
    }
    empty.label("end");
    empty.relative(0xe9, "end");
    empty.relax_branches().unwrap();
    assert_eq!(empty.label_offset("end"), 0);
    assert_eq!(empty.bytes, [0xeb, 0xfe]); // Back to itself is a loop.

    // The last branch widens. Each predecessor crosses exactly one
    // branch, so synchronous iteration would need 920 passes.
    let n = 920;
    let mut chain = Segment::default();
    for i in 0..n {
        if i >= 2 {
            chain.label(&format!("L{}", i - 2));
        }
        chain.branch(0x74, &format!("L{i}"));
        chain.emit(&[0x90; 62]);
    }
    chain.label(&format!("L{}", n - 2));
    chain.emit(&[0x90; 70]);
    chain.label(&format!("L{}", n - 1));
    chain.relax_branches().unwrap();
    assert_eq!(chain.bytes.len(), 67 * n + 70);
    for i in 0..n {
        let at = i * 67;
        assert_eq!(chain.bytes[at..at + 3], [0x75, 3, 0xe9]);
        let d = u16::from_le_bytes([chain.bytes[at + 3], chain.bytes[at + 4]]);
        assert_eq!(
            at + 5 + usize::from(d),
            chain.label_offset(&format!("L{i}"))
        );
    }
}

#[test]
fn branch_validation_is_atomic_and_middle_entries_block_inversion() {
    use rust16::machine::relax::{BranchEntry, shorten_branches_and_invert};
    for case in 0..14 {
        let mut bytes = vec![0x90; 40];
        bytes[21] = 0x9a;
        let mut targets = [16, 36];
        let mut branches = [
            BranchEntry {
                start: 8,
                end: 13,
                target_label: 0,
                condition: Some(0x74),
                relaxable: true,
            },
            BranchEntry {
                start: 13,
                end: 16,
                target_label: 1,
                condition: None,
                relaxable: true,
            },
        ];
        let mut symbols = [("middle".into(), 13)];
        let mut calls = [(22, "far".into())];
        let mut relocs = [Reloc {
            offset: 29,
            kind: RelocKind::Near16,
            symbol: "foo".into(),
            addend: 1,
        }];
        match case {
            0 => targets[0] = 9,
            1 => targets[1] = 41,
            2 => symbols[0].1 = 14,
            3 => calls[0].0 = 6,
            4 => relocs[0].offset = 7,
            5 => relocs[0].offset = usize::MAX,
            6 => branches[1].target_label = 9,
            7 => branches[1].condition = Some(0x60),
            8 => branches[1].start = 12,
            9 => branches[0].end = 4,
            10 => branches[1].relaxable = false,
            11 => calls[0].0 = 16, // opcode inside a placeholder
            12 => calls[0].0 = 0,
            _ => {}
        }
        let before = (
            bytes.clone(),
            targets,
            symbols.clone(),
            calls.clone(),
            relocs.clone(),
        );
        let result = shorten_branches_and_invert(
            &mut bytes,
            &mut targets,
            &branches,
            &mut symbols,
            &mut calls,
            &mut relocs,
            86,
        );
        if case == 13 {
            result.unwrap();
            assert_eq!(symbols[0].1, 10);
            assert_eq!(&bytes[8..12], &[0x74, 2, 0xeb, 20]);
            assert_eq!(calls[0].0, 18);
            assert_eq!(relocs[0].offset, 25);
        } else {
            assert!(result.is_err(), "case {case}");
            assert_eq!((bytes, targets, symbols, calls, relocs), before);
        }
    }
}

#[test]
fn all_word_displacements_encode_the_expected_base_and_shortest_form() {
    use address::MemBase::*;
    let mut out = Segment::default();
    for d in i16::MIN..=i16::MAX {
        for (base, rm) in [
            (Bp(d), 6),
            (Reg(3, d), 7),
            (Reg(6, d), 4),
            (Reg(7, d), 5),
            (Indexed(6, d), 0),
            (Indexed(7, d), 1),
        ] {
            out.bytes.clear();
            base.emit(&mut out, 0x8b, 2, 0);
            let bytes = &out.bytes;
            assert_eq!(bytes[0], 0x8b);
            assert_eq!(bytes[1] & 63, 16 | rm);
            if d == 0 && rm != 6 {
                assert_eq!((bytes[1] >> 6, bytes.len()), (0, 2));
            } else if (-128..=127).contains(&d) {
                assert_eq!((bytes[1] >> 6, bytes.len()), (1, 3));
                assert_eq!(i16::from(bytes[2] as i8), d);
            } else {
                assert_eq!((bytes[1] >> 6, bytes.len()), (2, 4));
                assert_eq!(i16::from_le_bytes([bytes[2], bytes[3]]), d);
            }
        }
    }
    assert_eq!(Bp(i16::MAX).offset_by(1), None);
    assert_eq!(
        Indexed(6, i16::MAX).offset_by(1),
        Some(Indexed(6, i16::MIN))
    );
}

#[test]
fn slice_suffix_is_folded_into_the_access_displacement() {
    use address::{MemBase::Reg, from_end};
    let mut out = Segment::default();
    for cpu in [86, 186, 286, 386] {
        let limit = if cpu < 186 { 4 } else { 3 };
        for stride in [0, 1, 2, 3, 4, 5, 65535] {
            for suffix in 0..=u16::MAX {
                out.bytes.clear();
                let base = from_end(&mut out, u64::from(suffix), stride, cpu);
                if !(1..=limit).contains(&stride) {
                    assert!(base.is_none());
                    assert!(out.bytes.is_empty());
                    continue;
                }
                let expected = (65536 - u64::from(suffix)) * stride;
                assert_eq!(base, Some(Reg(3, expected as i16)));
                assert_eq!(out.bytes.len(), 2 * stride as usize);
                assert!(
                    out.bytes
                        .as_chunks::<2>()
                        .0
                        .iter()
                        .all(|&add| add == [0x01, 0xd3])
                );
            }
        }
    }
}

#[test]
fn scaled_pointer_and_scalar_load_scratch_are_distinct() {
    use address::{Index, add_private_word_index, before_load, pointer_offset};
    let mut out = Segment::default();
    for r in 0..=7 {
        assert_eq!(
            Index::resident(r),
            match r {
                6 => Some(Index::Si),
                7 => Some(Index::Di),
                _ => None,
            }
        );
    }
    for cpu in [86, 186, 286, 386] {
        for arg in [
            Index::Si,
            Index::Di,
            Index::Cx,
            Index::Stack(-129),
            Index::Stack(127),
        ] {
            for n in [
                0, 1, 2, 3, 4, 5, 7, 8, 9, 15, 16, 31, 128, 256, 16384, 32768, 65535,
            ] {
                for speed in [false, true] {
                    out.bytes.clear();
                    pointer_offset(&mut out, arg, n, cpu, speed);
                    let mut pc = 0;
                    while pc < out.bytes.len() {
                        let op = out.bytes[pc];
                        assert!(!matches!(op, 0x50..=0x5f | 0x66 | 0x67));
                        if cpu == 86 {
                            assert!(!matches!(op, 0x69 | 0x6b | 0xc1));
                        }
                        pc += peephole::decode_insn_len(&out.bytes, pc).unwrap();
                    }
                    assert_eq!(pc, out.bytes.len());
                }
                out.bytes.clear();
                if !before_load(&mut out, arg, n, cpu) {
                    assert!(out.bytes.is_empty());
                    assert!(cpu == 86 && !matches!(n, 0..=4 | 8 | 16));
                }
            }
        }
    }
    out.bytes.clear();
    add_private_word_index(&mut out, -128);
    assert_eq!(out.bytes, [0x03, 0x5e, 0x80, 0x03, 0x5e, 0x80]);
}

#[test]
fn folded_indices_decline_unsupported_inputs_without_partial_code() {
    use address::MemBase::*;
    let mut out = Segment::default();
    for reg in 0..8 {
        for stride in [0, 1, 2, 3, 4, 5, 8, 0xffff, 0x10000] {
            out.bytes.clear();
            let folded = Bp(-20).indexed(&mut out, reg, stride);
            assert_eq!(
                folded.is_some(),
                matches!(reg, 6 | 7) && (1..=4).contains(&stride)
            );
            if folded.is_none() {
                assert!(out.bytes.is_empty());
            }
            for cpu in [86, 186, 286, 386] {
                out.bytes.clear();
                let ok = address::add_to_pointer(&mut out, reg, stride, cpu);
                assert_eq!(
                    ok,
                    matches!(reg, 1 | 6 | 7)
                        && (1..=if cpu == 86 { 4 } else { 3 }).contains(&stride)
                );
                if !ok {
                    assert!(out.bytes.is_empty());
                }
            }
        }
    }
}

#[path = "../backend/src/product.rs"]
mod product;

#[test]
fn every_bounded_product_chain_has_a_shortest_encoding() {
    use product::{Form, LIMIT};
    use std::collections::BTreeMap;
    fn enumerate(c: u32, depth: u8, mask: u32, table: &mut BTreeMap<u32, u8>) -> usize {
        let distance = table.entry(c & mask).or_insert(depth);
        *distance = (*distance).min(depth);
        if depth == LIMIT {
            return 1;
        }
        let mut count = 1;
        for next in [c.wrapping_mul(2), c.wrapping_add(1), c.wrapping_sub(1)] {
            count += enumerate(next, depth + 1, mask, table);
        }
        count
    }
    for (form, mask) in [
        (Form::Byte, 255u32),
        (Form::Word, 65535),
        (Form::Pair, u32::MAX),
        (Form::Index, 65535),
    ] {
        let mut oracle = BTreeMap::new();
        let count = enumerate(1, 0, mask, &mut oracle);
        assert_eq!(count, (3usize.pow(u32::from(LIMIT) + 1) - 1) / 2);
        for (&c, &distance) in &oracle {
            let plan = form.shortest(c).expect("missed an attainable coefficient");
            assert_eq!(plan.len(), distance, "{form:?} {c}");
            assert_eq!(plan.coefficient() & mask, c);
            let size = form.size(plan);
            let mut code = Segment::default();
            assert!(!form.try_emit(&mut code, c, size - 1));
            assert!(code.bytes.is_empty());
            assert!(form.try_emit(&mut code, c, size));
            assert_eq!(code.bytes.len(), size);
            validate(&code);
        }
        for v in 0..=mask.min(65535) {
            assert_eq!(form.shortest(v).is_some(), oracle.contains_key(&v));
        }
        // A matching low projection alone does not authorize a lowering.
        for v in [1025, 0x1_0001, 0xffff_0403, 0x8000_0003, u32::MAX] {
            assert_eq!(form.shortest(v).is_some(), oracle.contains_key(&v));
        }
        eprintln!(
            "[product] {form:?}: {count} paths, {} coefficients",
            oracle.len()
        );
    }
}

#[test]
fn constant_products_select_valid_encodings_for_all_low_words() {
    for immediate in [false, true] {
        for speed in [false, true] {
            for v in 0u16..=u16::MAX {
                let mut code = Segment::default();
                if v < 256 {
                    product::narrow(&mut code, v, true, immediate, speed);
                    validate(&code);
                    if immediate {
                        assert_eq!(code.bytes, [0x6b, 0xc0, v as u8]);
                    }
                    code.bytes.clear();
                }
                product::narrow(&mut code, v, false, immediate, speed);
                validate(&code);
                code.bytes.clear();
                for n in [
                    u32::from(v),
                    u32::from(v) << 16,
                    (u32::from(v) << 16) | 1,
                    0xffff_0000 | u32::from(v),
                    0x0001_0000 | u32::from(v),
                ] {
                    product::pair(&mut code, n, immediate, speed);
                    validate(&code);
                    code.bytes.clear();
                }
            }
        }
    }
}

#[test]
fn high_product_corrections_obey_encoding_budgets() {
    use product::{high_correction, pair_cost, pair_fallback};
    for immediate in [false, true] {
        for hi in 0u16..=u16::MAX {
            let mut code = Segment::default();
            high_correction(&mut code, hi, immediate);
            validate(&code);
            assert!(code.bytes.len() <= if immediate { 6 } else { 14 });
        }
        for lo in [2, 127, 128, 0xff7f, 0xff80, 0xfffe] {
            for hi in [0, 1, 2, 127, 128, 0xff7f, 0xff80, 0xffff] {
                let mut code = Segment::default();
                pair_fallback(&mut code, lo, hi, immediate);
                let expected = pair_cost(lo, hi, immediate);
                assert_eq!(code.bytes.len(), expected.bytes);
                let mut pc = 0;
                let mut count = 0;
                let mut muls = 0;
                while pc < code.bytes.len() {
                    if matches!(code.bytes[pc], 0x69 | 0x6b | 0xf7) {
                        muls += 1;
                    }
                    count += 1;
                    pc += peephole::decode_insn_len(&code.bytes, pc).unwrap();
                }
                assert_eq!(count, expected.instructions);
                assert_eq!(muls, expected.multiplies);
                for speed in [false, true] {
                    let limit = expected.budget(product::Form::Pair, speed);
                    let premium = if speed { muls } else { 0 };
                    assert!(limit <= expected.bytes + 2 * premium);
                    assert!(limit / 2 <= count + premium);
                }
                validate(&code);
            }
        }
    }
}

#[test]
fn arithmetic_templates_decode_and_preserve_instruction_boundaries() {
    fn check(bytes: &[u8]) {
        let mut pc = 0;
        while pc < bytes.len() {
            let n = peephole::decode_insn_len(bytes, pc).expect("arithmetic instruction");
            assert!(n > 0);
            pc += n;
        }
        assert_eq!(pc, bytes.len());
    }
    for signed in [false, true] {
        use integer::{CheckedOp, CheckedRhs};
        let mut mult = Segment::default();
        integer::word_product(&mut mult, -128, 128, signed);
        check(&mult.bytes);
        for width in [1, 2, 4] {
            for op in [CheckedOp::Add, CheckedOp::Sub, CheckedOp::Mul] {
                if width == 4 && op == CheckedOp::Mul {
                    continue;
                }
                let reg = if width == 4 {
                    CheckedRhs::Pair
                } else {
                    CheckedRhs::Register(1)
                };
                for rhs in [
                    reg,
                    CheckedRhs::Frame(-8),
                    CheckedRhs::Frame(256),
                    CheckedRhs::Imm(!0),
                ] {
                    let mut s = Segment::default();
                    let cc = integer::checked(&mut s, width, signed, op, rhs);
                    check(&s.bytes);
                    assert!(matches!(cc, 0 | 2));
                    assert_eq!(integer::overflow_to_cl(cc, true), &[0x0f, 0x90 | cc, 0xc1]);
                    assert!(!integer::overflow_to_cl(cc, false).is_empty());
                }
            }
        }
    }
    for wide in [false, true] {
        check(if wide {
            integer::MUL32
        } else {
            integer::MUL32_WORD
        });
        for rem in [false, true] {
            let mut code = Segment::default();
            integer::div32_word(&mut code, rem);
            check(&code.bytes);
            for k in 1..=15 {
                if !wide || rem {
                    let mut biased = Segment::default();
                    integer::signed_bias(&mut biased, (1 << k) - 1, wide, rem);
                    check(&biased.bytes);
                }
            }
        }
    }
}

fn validate(code: &Segment) {
    let mut pc = 0;
    let mut boundaries = vec![0];
    let mut branches = Vec::new();
    while pc < code.bytes.len() {
        let op = code.bytes[pc];
        // LOOP and JCXZ are intentionally opaque to the peephole pass.
        let length = if matches!(op, 0xe2 | 0xe3) {
            2
        } else {
            peephole::decode_insn_len(&code.bytes, pc).expect("valid arithmetic instruction")
        };
        if matches!(op, 0x70..=0x7f | 0xe2 | 0xe3 | 0xeb) {
            let delta = isize::from(code.bytes[pc + 1] as i8);
            branches.push((pc + length).checked_add_signed(delta).unwrap());
        }
        pc += length;
        boundaries.push(pc);
    }
    assert_eq!(pc, code.bytes.len());
    for target in branches {
        assert!(
            boundaries.contains(&target),
            "{target} in {:02x?}",
            code.bytes
        );
    }
}

#[path = "../backend/src/wide.rs"]
mod wide;

#[test]
fn constant_products_quotients_and_remainders_respect_frame_aliases_and_signs() {
    use wide::{ScaleOp::*, Wide};
    for words in [4, 8] {
        let bits = words * 16;
        let max = u128::MAX >> (128 - bits);
        for cpu in [86, 186, 286, 386] {
            let wide = Wide::new(words, cpu);
            for speed in [false, true] {
                for op in [Mul, Div, Rem] {
                    assert_eq!(wide.scale(op, false, 0, speed).is_some(), op == Mul);
                    let minus_one = wide.scale(op, true, max, speed).unwrap();
                    if op != Mul {
                        let mut code = Segment::default();
                        minus_one.emit_div_flag(&mut code, -130, 125);
                        validate(&code);
                        assert!(code.bytes.windows(3).any(|w| w == [0x35, 0, 0x80]));
                        for (signed, d) in [(true, 1), (false, 1), (false, 37 << 16)] {
                            let safe = wide.scale(op, signed, d, speed).unwrap();
                            let mut code = Segment::default();
                            safe.emit_div_flag(&mut code, 127, -33);
                            validate(&code);
                            assert_eq!(&code.bytes, &[0xc6, 0x46, 0x7f, 0]);
                        }
                    }
                    assert_eq!(wide.scale(op, false, max, speed).is_some(), op == Mul);
                    assert!(wide.scale(op, false, 0x1_0001, speed).is_none());
                    if words == 4 {
                        assert!(wide.scale(op, false, 1 << 64, speed).is_none());
                    }
                    for n in 0..bits {
                        let c = 1u128 << n;
                        assert_eq!(
                            wide.scale(op, true, c, speed).is_some(),
                            op == Mul || c == 1
                        );
                        let plan = wide.scale(op, false, c, speed).unwrap();
                        for (src, dst) in [(-130, 190), (125, -128), (-16, -16)] {
                            if plan.can_store(dst, src) {
                                let mut code = Segment::default();
                                plan.emit(&mut code, dst, src);
                                validate(&code);
                            }
                        }
                    }
                    for k in 0..words {
                        let c = 0x8103_u128 << (16 * k);
                        let plan = wide.scale(op, false, c, speed).unwrap();
                        assert_eq!(plan.looped(), !speed && words - k > 2);
                        for delta in -17i16..=17 {
                            let src = -129;
                            let dst = src + delta;
                            let alias_ok = delta == 0 && (k == 0 || op == Rem);
                            let ok = delta.abs() >= words * 2 || alias_ok;
                            assert_eq!(plan.can_store(dst, src), ok);
                            if ok {
                                let mut code = Segment::default();
                                plan.emit(&mut code, dst, src);
                                assert_eq!(&code.bytes[..3], &[0xbb, 3, 0x81]);
                                validate(&code);
                            }
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn wide_arithmetic_never_streams_partial_overlaps() {
    use wide::{Op, Value, Wide};
    let a = Value::Frame(-32);
    let b = Value::Frame(192);
    for words in [4, 8] {
        for cpu in [86, 386] {
            let wide = Wide::new(words, cpu);
            for source in [-32, 192] {
                for delta in -24i16..=24 {
                    assert_eq!(
                        wide.safe_destination(source + delta, a, b),
                        delta == 0 || delta.abs() >= 2 * words
                    );
                }
            }
            let mut push = Segment::default();
            wide.push(&mut push, -32);
            validate(&push);
            let mut pc = 0;
            let mut bytes = 0;
            while pc < push.bytes.len() {
                let size = if push.bytes[pc] == 0x66 { 4 } else { 2 };
                assert_eq!(size, if cpu == 386 { 4 } else { 2 });
                bytes += size;
                let len = peephole::decode_insn_len(&push.bytes, pc).unwrap();
                assert_eq!(
                    push.bytes[pc + len - 1] as i8 as i16,
                    -32 + 2 * words - bytes
                );
                pc += len;
            }
            assert_eq!(bytes, 2 * words);
            for dst in [-32, 192, -176] {
                for op in [Op::Add, Op::Sub, Op::And, Op::Or, Op::Xor] {
                    for (x, y) in [
                        (a, b),
                        (b, a),
                        (a, a),
                        (a, Value::Imm(0)),
                        (Value::Imm(0), a),
                        (Value::Imm(!0), b),
                        (a, Value::Imm(0x0080_ff80_ff7f_007f_ffff_0000_33ff_fffe)),
                    ] {
                        let mut code = Segment::default();
                        wide.binary(&mut code, op, dst, x, y);
                        validate(&code);
                        let mut pc = 0;
                        while pc < code.bytes.len() {
                            assert_eq!(code.bytes[pc] == 0x66, cpu == 386);
                            pc += peephole::decode_insn_len(&code.bytes, pc).unwrap();
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn fixed_wide_shifts_keep_the_isa_and_decoder_in_sync() {
    use wide::{Shift, Wide};
    for words in [4, 8] {
        let bits = words as u8 * 16;
        for cpu in [86, 186, 286, 386] {
            for op in [Shift::Left, Shift::Logical, Shift::Arithmetic] {
                for n in 0..bits {
                    for (src, dst) in [(-134, -134), (-128, 128), (127, -17), (0, 0)] {
                        let mut code = Segment::default();
                        let ok = Wide::new(words, cpu).fixed_shift(&mut code, dst, src, op, n);
                        assert_eq!(ok, cpu == 386 || n == 1 || n % 16 == 0 || n >= bits - 16);
                        assert_eq!(code.bytes.is_empty(), !ok || (n == 0 && src == dst));
                        validate(&code);
                        let mut pc = 0;
                        while pc < code.bytes.len() {
                            assert_eq!(code.bytes[pc] == 0x66, cpu == 386);
                            pc += peephole::decode_insn_len(&code.bytes, pc).unwrap();
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn saturation_and_selection_branches_stay_within_their_templates() {
    for width in [1, 2, 4] {
        for signed in [false, true] {
            for direction in [false, true] {
                let mut code = Segment::default();
                integer::saturate(&mut code, width, signed, direction);
                validate(&code);
                assert_eq!(code.bytes[0], if signed { 0x71 } else { 0x73 });
                let mut code = Segment::default();
                integer::minmax(&mut code, width, signed, direction);
                validate(&code);
            }
        }
    }
}

#[test]
fn word_permutations_and_dword_rotations_cover_all_counts() {
    use integer::{WordTurn, rotate64_386};
    for words in [4, 8] {
        let bits = words * 16;
        for left in [false, true] {
            for n in 0..=255 {
                let plan = WordTurn::new(words, left, n);
                assert!(plan.steps <= 8 && (0..words).contains(&plan.first));
                for bit in 0..bits {
                    let moved = (bit - 16 * plan.first).rem_euclid(bits);
                    let shift = i16::from(plan.steps);
                    let dst = (moved + if plan.left { shift } else { -shift }).rem_euclid(bits);
                    let x = 1u128 << bit;
                    let expected = match (words, left) {
                        (4, true) => (x as u64).rotate_left(n.into()) as u128,
                        (4, false) => (x as u64).rotate_right(n.into()) as u128,
                        (_, true) => x.rotate_left(n.into()),
                        (_, false) => x.rotate_right(n.into()),
                    };
                    assert_eq!(1u128 << dst, expected);
                }
                let mut fixed = Segment::default();
                rotate64_386(&mut fixed, left, Some(n));
                let swap = n & 32 != 0;
                assert_eq!(fixed.bytes.starts_with(&[0x66, 0x92]), swap);
                let body = &fixed.bytes[usize::from(swap) * 2..];
                if n & 31 == 0 {
                    assert!(body.is_empty());
                } else {
                    let op = if left { 0xa4 } else { 0xac };
                    assert_eq!(
                        body,
                        &[
                            0x66,
                            0x89,
                            0xc3,
                            0x66,
                            0x0f,
                            op,
                            0xd0,
                            n & 31,
                            0x66,
                            0x0f,
                            op,
                            0xda,
                            n & 31
                        ]
                    );
                }
            }
            let mut dynamic = Segment::default();
            rotate64_386(&mut dynamic, left, None);
            assert_eq!(&dynamic.bytes[..7], &[0xf6, 0xc1, 32, 0x74, 2, 0x66, 0x92]);
            let op = if left { 0xa5 } else { 0xad };
            assert_eq!(
                &dynamic.bytes[7..],
                &[0x66, 0x89, 0xc3, 0x66, 0x0f, op, 0xd0, 0x66, 0x0f, op, 0xda]
            );
        }
    }
}

#[test]
fn register_bit_templates_use_valid_branches_and_target_encodings() {
    use integer::BitOp;
    for width in [1u64, 2, 4] {
        for op in [
            BitOp::Leading,
            BitOp::Trailing,
            BitOp::Population,
            BitOp::Reverse,
        ] {
            let mut code = Segment::default();
            op.emit(&mut code, width);
            validate(&code);
            if matches!(op, BitOp::Leading | BitOp::Trailing) {
                let mut scan = Segment::default();
                op.scan_386(&mut scan, width);
                let mut expected = match width {
                    1 => vec![0x30, 0xe4],
                    2 => vec![],
                    _ => vec![0x66],
                };
                expected.extend([0x0f, if op == BitOp::Leading { 0xbd } else { 0xbc }, 0xc0]);
                assert!(scan.bytes.starts_with(&expected));
                scan.bytes.drain(..expected.len());
                validate(&scan);
            }
        }
        for left in [false, true] {
            for cpu in [86, 88, 186, 286, 386] {
                for count in (0..=255).map(Some).chain([None]) {
                    let emit = |speed, n| {
                        let mut code = Segment::default();
                        let grouped = integer::rotate(&mut code, width, left, n, cpu, speed);
                        validate(&code);
                        if width != 4 || cpu == 386 {
                            assert!(!grouped);
                            assert!(code.bytes.len() <= 5);
                        }
                        code.bytes
                    };
                    let n = count.map(|v| v & (8 * width - 1) as u8);
                    assert_eq!(emit(false, count), emit(false, n));
                    assert_eq!(emit(true, count), emit(true, n));
                    assert!(emit(false, n).len() <= emit(true, n).len());
                }
            }
        }
    }
}

#[test]
fn scalar_shift_policies_keep_all_branches_on_instruction_boundaries() {
    use integer::Shift32;
    for (left, signed) in [(true, false), (false, true), (false, false)] {
        let kind = Shift32::new(left, signed);
        for speed in [false, true] {
            let mut code = Segment::default();
            kind.variable(&mut code, speed);
            validate(&code);
        }
        for immediate in [false, true] {
            for n in 0..32 {
                let emit = |unroll, min_size| {
                    let mut code = Segment::default();
                    kind.fixed(
                        &mut code,
                        n,
                        immediate,
                        kind.loop_needed(n, unroll, min_size),
                    );
                    validate(&code);
                    code.bytes.len()
                };
                let smallest = emit(2, true);
                for unroll in [2, 4, 7] {
                    assert!(smallest <= emit(unroll, false));
                }
            }
        }
    }
}

#[test]
fn signed_word_division_short_branches_stay_within_the_instruction_stream() {
    for rem in [true, false] {
        let code = integer::signed_word_division(rem);
        let target = |start: usize| start + 2 + code[start + 1] as usize;
        let special = code.len() - 2;
        assert_eq!(target(3), special);
        assert_eq!(target(8), if rem { special } else { code.len() });
        assert_eq!(target(special - 2), code.len());
    }
}

#[test]
fn unsigned_envelopes_preserve_width_and_all_ambiguous_checks() {
    use integer::{Interval, Op::*, Width};
    let p = Interval::point;
    for bytes in [1, 2, 4, 8, 16] {
        let w = Width::new(bytes).unwrap();
        let full = w.domain();
        let max = u128::MAX >> (128 - 8 * bytes);
        let top = (max >> 1) + 1;
        assert_eq!(full, Interval { lo: 0, hi: max });
        assert_eq!(full.singleton(), None);
        assert_eq!(w.project(p(top)), p(top));
        assert_eq!(w.project(Interval { lo: 1, hi: 0 }), full);
        if max < u128::MAX {
            assert_eq!(
                w.project(Interval {
                    lo: max,
                    hi: max + 1
                }),
                full
            );
            assert_eq!(w.infer(And, p(0), p(max + 1)), None);
        }
        assert_eq!(
            w.infer(Or, full, p(top)),
            Some(Interval { lo: top, hi: max })
        );
        assert_eq!(w.infer(Xor, p(0), p(0)), Some(p(0)));
        assert_eq!(w.infer(And, full, p(63)), Some(Interval { lo: 0, hi: 63 }));
        let inside = Interval { lo: 3, hi: 19 };
        assert!(!w.certifies(Eq, full, inside, 0));
        assert!(!w.certifies(Ne, full, inside, 1));
        assert!(w.certifies(Lt, inside, p(20), 1));
        assert!(!w.certifies(Lt, inside, p(19), 1));
        assert!(!w.certifies(And, p(0), p(0), 0));
        let masked = w.infer(Rem, full, p(64)).unwrap();
        assert_eq!(
            w.infer(Lt, masked, p(64)).and_then(Interval::singleton),
            Some(1)
        );
        assert_eq!(w.infer(Lt, masked, p(63)), None);
        assert_eq!(w.infer(Eq, masked, p(0)), None);
        assert_eq!(w.infer(Ne, masked, p(64)), Some(p(1)));
        assert_eq!(w.infer(Ge, full, p(0)), Some(p(1)));
        assert_eq!(w.infer(Gt, full, p(max)), Some(p(0)));
        assert_eq!(w.infer(Le, p(0), full), Some(p(1)));
        assert_eq!(w.infer(Div, full, masked), None);
        assert_eq!(w.infer(Rem, full, masked), None);
        assert_eq!(w.infer(Add, p(max), p(1)), None);
        assert_eq!(w.infer(Sub, masked, p(1)), None);
        assert_eq!(w.infer(Mul, p(top), p(2)), None);
        assert_eq!(w.infer(Shl, p(top), p(1)), None);
        assert_eq!(w.infer(Shr, full, p(u128::from(bytes * 8))), None);
        assert_eq!(
            w.infer(Shl, p(1), p(u128::from(bytes * 8 - 1))),
            Some(p(top))
        );
    }
}

#[test]
fn all_byte_pairs_and_wide_integer_boundaries_match_native_rust() {
    use integer::{Op::*, Width};

    macro_rules! check {
        ($x:expr, $y:expr, $u:ty, $i:ty) => {{
            let w = Width::new(u64::from(<$u>::BITS) / 8).unwrap();
            let x: $u = $x;
            let y: $u = $y;
            let (a, b) = (x as $i, y as $i);
            let unsigned = |r: $u| u128::from(r);
            let signed = |r: $i| u128::from(r as $u);
            let fold = |op, sign| w.fold(op, sign, unsigned(x), unsigned(y));
            for (op, expected) in [
                (Add, x.wrapping_add(y)),
                (Sub, x.wrapping_sub(y)),
                (Mul, x.wrapping_mul(y)),
                (And, x & y),
                (Or, x | y),
                (Xor, x ^ y),
                (Shl, x.wrapping_shl(y as u32)),
            ] {
                assert_eq!(fold(op, false), Some(unsigned(expected)));
                assert_eq!(fold(op, true), Some(unsigned(expected)));
            }
            assert_eq!(fold(Shr, false), Some(unsigned(x.wrapping_shr(y as u32))));
            assert_eq!(fold(Shr, true), Some(signed(a.wrapping_shr(y as u32))));
            assert_eq!(fold(Div, false), x.checked_div(y).map(unsigned));
            assert_eq!(fold(Rem, false), x.checked_rem(y).map(unsigned));
            assert_eq!(fold(Div, true), a.checked_div(b).map(signed));
            assert_eq!(fold(Rem, true), a.checked_rem(b).map(signed));
            for (op, u, i) in [
                (Eq, x == y, a == b),
                (Ne, x != y, a != b),
                (Lt, x < y, a < b),
                (Le, x <= y, a <= b),
                (Gt, x > y, a > b),
                (Ge, x >= y, a >= b),
            ] {
                assert_eq!(fold(op, false), Some(u128::from(u)));
                assert_eq!(fold(op, true), Some(u128::from(i)));
            }
            let wide = Width::new(16).unwrap();
            assert_eq!(w.cast(unsigned(x), true, wide), a as i128 as u128);
            assert_eq!(w.cast(unsigned(x), false, wide), unsigned(x));
        }};
    }
    for x in u8::MIN..=u8::MAX {
        for y in u8::MIN..=u8::MAX {
            check!(x, y, u8, i8);
        }
    }
    let inputs = [
        0,
        1,
        2,
        3,
        7,
        8,
        15,
        16,
        31,
        32,
        63,
        64,
        127,
        128,
        129,
        255,
        1 << 15,
        1 << 31,
        1 << 63,
        1 << 127,
        u128::MAX,
        u128::MAX - 1,
        0x8765_4321_0000_ffff_007f_01ff_8000_0011,
    ];
    for x in inputs {
        for y in inputs {
            check!(x as u16, y as u16, u16, i16);
            check!(x as u32, y as u32, u32, i32);
            check!(x as u64, y as u64, u64, i64);
            check!(x, y, u128, i128);
        }
    }
    for unsupported in [0, 3, 5, 7, 9, 15, 17, 32, u64::MAX] {
        assert!(Width::new(unsupported).is_none());
    }
}

#[test]
fn copy_lifetimes_use_definition_order_and_preserve_snapshots() {
    // _4 = _1; _3 = _4; _2 = _3; _1 = new_value; consume(_2).
    // The first two aliases are safe. _2 needs its own snapshot of _1.
    let copies = [None, None, Some(3), Some(4), Some(1)];
    let mut reads = [
        vec![],
        vec![(0, 0)],
        vec![(0, 4)],
        vec![(0, 2)],
        vec![(0, 1)],
    ];
    let mut writes = [
        vec![],
        vec![(0, 3)],
        vec![(0, 2)],
        vec![(0, 1)],
        vec![(0, 0)],
    ];
    let owners = |r: &[_], w: &[_]| flow::copy_owners(&copies, 1, r, w);
    assert_eq!(owners(&reads, &writes), [0, 1, 2, 1, 1]);
    // A write at the final use is also a barrier, one instruction later isn't.
    writes[1][0].1 = 4;
    assert_eq!(owners(&reads, &writes), [0, 1, 2, 1, 1]);
    writes[1][0].1 = 5;
    assert_eq!(owners(&reads, &writes), [0, 1, 1, 1, 1]);
    reads[2][0].0 = 1;
    assert_eq!(owners(&reads, &writes), [0, 1, 2, 1, 1]);
    writes[1].clear();
    assert_eq!(owners(&reads, &writes), [0, 1, 1, 1, 1]);
}

#[test]
fn audit_rejects_bad_incoming_facts_missing_edges_and_stale_choices() {
    use flow::{Snapshot, Val, check_certificate};
    let check = |inputs: &[Option<Snapshot>], live: &[bool], replay_ok: bool| {
        check_certificate(1, inputs, live, |b, f, next| {
            if b == 0 {
                f.set(0, Val::Const(1 << 127));
                next.push(1);
            }
            replay_ok
        })
    };
    let live = [true, true];
    let good = [Some(vec![]), Some(vec![(0, 1 << 127)])];
    assert_eq!(check(&good, &live, true), Ok(1));
    assert_eq!(check(&[Some(vec![]), Some(vec![])], &live, true), Ok(1));
    assert!(check(&good, &live, false).is_err());
    assert!(check(&good, &[true, false], true).is_err());
    assert!(check(&[Some(vec![]), None], &[true, false], true).is_err());
    assert!(
        check(
            &[Some(vec![]), Some(vec![]), Some(vec![])],
            &[true; 3],
            true
        )
        .is_err()
    );
    assert!(check(&[Some(vec![(0, 0)]), Some(vec![])], &live, true).is_err());
    for bad in [vec![(0, 0)], vec![(0, 0), (0, 1)], vec![(1, 1)]] {
        assert!(check(&[Some(vec![]), Some(bad)], &live, true).is_err());
    }
}

#[test]
fn region_cuts_merge_overlapping_back_edges_and_keep_self_loops() {
    let g = [
        vec![1],
        vec![2],
        vec![3],
        vec![4],
        vec![1, 5],
        vec![6],
        vec![3, 7],
        vec![7, 8],
        vec![],
        vec![],
    ];
    let order: Vec<_> = (0..9).collect();
    let p = flow::loop_regions(10, &order, |i| g[i].iter().copied());
    assert_eq!(p.end, [0, 7, 7, 7, 7, 7, 7, 8, 0, usize::MAX]);
    assert!(p.direct[2] && p.direct[4] && p.direct[6]);
    assert!(!p.direct[1] && !p.direct[3] && !p.direct[7]);
}

#[test]
fn stream_long_cycle_and_revisit_every_dependent_block_after_a_conflict() {
    use flow::Val;
    const N: usize = 65536;
    let order: Vec<_> = (0..N).collect();
    let edge = |b| [if b == N - 1 { 1 } else { b + 1 }];
    let mut visits = vec![0; N];
    let live = flow::propagate(N, 2, &order, edge, |b, state, out| {
        visits[b] += 1;
        if b == 0 {
            state.set(0, Val::Const(17));
            state.set(1, Val::Const(2));
        } else {
            assert_eq!(state.get(1), Val::Const(2));
            assert_eq!(
                state.get(0),
                if visits[b] == 1 {
                    Val::Const(17)
                } else {
                    Val::Unknown
                }
            );
        }
        if b == N - 1 {
            state.set(0, Val::Const(17 | (1 << 127)));
        }
        out.extend(edge(b));
    });
    assert!(live.iter().all(|v| *v));
    assert_eq!(visits[0], 1);
    assert!(visits[1..].iter().all(|&n| n == 2));
}

#[test]
fn streaming_preserves_duplicate_edges_skipped_blocks_and_reordered_labels() {
    use flow::Val;
    let g = [vec![2, 2, 1], vec![4], vec![3, 1], vec![], vec![]];
    let order = [0, 2, 3, 1, 4];
    let mut visits = Vec::new();
    let live = flow::propagate(
        6,
        1,
        &order,
        |b| g[b].iter().copied(),
        |b, f, out| {
            visits.push(b);
            match b {
                0 => f.set(0, Val::Const(u128::MAX)),
                2 => {
                    assert_eq!(f.get(0), Val::Const(u128::MAX));
                    f.set(0, Val::Const(0));
                }
                1 | 4 => assert_eq!(f.get(0), Val::Unknown),
                _ => unreachable!(),
            }
            out.extend(g[b].iter().copied().filter(|&i| i != 3));
        },
    );
    assert_eq!(live, [true, true, true, false, true, false]);
    assert_eq!(visits, [0, 2, 1, 4]);
}

#[test]
fn sparse_fact_snapshots_and_intersections_match_dense_states() {
    use flow::{Facts, Val};
    let mut scratch = Facts::new(73);
    let mut dense = [Val::Unknown; 73];
    let mut state = 1u128;
    for step in 0..16_384 {
        state = state.wrapping_mul(3919).wrapping_add(129);
        let local = state as usize % 73;
        let value = if state & 4 == 0 {
            Val::Unknown
        } else {
            Val::Const(state)
        };
        scratch.set(local, value);
        dense[local] = value;
        if step % 29 == 0 {
            let mut row = None;
            assert!(scratch.join(&mut row));
            assert!(!scratch.join(&mut row));
            for (j, v) in dense.iter_mut().enumerate().step_by(3) {
                scratch.set(j, Val::Unknown);
                *v = Val::Unknown;
            }
            scratch.join(&mut row);
            scratch.restore(&Vec::new());
            scratch.set(72, Val::Const(15));
            scratch.restore(&row.unwrap());
        }
        for (j, &v) in dense.iter().enumerate() {
            assert_eq!(scratch.get(j), v);
        }
    }
}

#[test]
fn every_five_node_forwarder_graph_reaches_the_same_canonical_header() {
    for shape in 0usize..6usize.pow(5) {
        let next: [Option<usize>; 5] = std::array::from_fn(|i| {
            let dst = shape / 6usize.pow(i as u32) % 6;
            (dst < 5).then_some(dst)
        });
        let resolved = flow::canonical_targets(&next);
        let (claims, rank) = flow::forwarding_proof(&next).unwrap();
        assert!(flow::valid_targets(&next, &claims, &rank), "shape {shape}");
        assert_eq!(claims, resolved);
        for (start, &target) in resolved.iter().enumerate() {
            let mut by_rank = start;
            assert!(rank[start] < next.len());
            for _ in 0..rank[start] {
                assert_ne!(by_rank, target);
                by_rank = next[by_rank].expect("rank overshot a terminal");
            }
            assert_eq!(by_rank, target);
            let mut p = start;
            for _ in 0..5 {
                p = next[p].unwrap_or(p);
            }
            let mut min = p;
            for _ in 0..5 {
                p = next[p].unwrap_or(p);
                min = min.min(p);
            }
            assert_eq!(target, min, "shape {shape} start {start}");
        }
    }
}

#[test]
fn redirect_checker_rejects_forged_exits_and_other_cycles() {
    let next = [Some(1), Some(0), Some(3), Some(2), None, Some(1)];
    let (rep, rank) = flow::forwarding_proof(&next).unwrap();
    assert_eq!(rep, [0, 0, 2, 2, 4, 0]);
    assert!(flow::valid_targets(&next, &rep, &rank));
    // Both sides of each edge agree, and all alleged representatives
    // point at themselves. Only strict descent rejects the bad cycle.
    assert!(!flow::valid_targets(
        &next,
        &[0, 0, 0, 0, 4, 0],
        &[0, 1, 1, 2, 0, 2]
    ));
    assert!(!flow::valid_targets(
        &next,
        &[4, 4, 2, 2, 4, 4],
        &[1, 2, 0, 1, 0, 3]
    ));
    assert!(!flow::valid_targets(&next, &rep, &[0, 1, 0, 1, 0, 1]));
    assert!(!flow::valid_targets(&next, &rep[..4], &rank));
    assert!(!flow::valid_targets(&next, &[10; 6], &rank));
    let malformed = [Some(usize::MAX), None];
    assert!(flow::forwarding_proof(&malformed).is_none());
    assert_eq!(flow::canonical_targets(&malformed), [0, 1]);
    assert!(flow::canonical_targets(&[]).is_empty());
}

#[test]
fn repeated_inputs_keep_their_counts_even_when_weights_saturate() {
    let mut demand = flow::Demand::new(6);
    for _ in 0..70_000 {
        demand.depend(0, 1, 80_000);
        demand.depend(2, 1, 0);
    }
    demand.depend(0, 3, 8);
    demand.depend(0, 1, 4);
    demand.depend(1, 0, 1);
    demand.depend(4, 5, 1);
    demand.depend(5, 4, 1);
    demand.read(0, 8);
    demand.read(2, 1);
    let (uses, weights, order) = demand.resolve();
    assert_eq!(uses, [2, 140_001, 1, 1, 0, 0]);
    assert_eq!(weights, [9, u32::MAX, 1, 8, 0, 0]);
    assert_eq!(order.len(), 4);
    assert_eq!(&order[..2], [0, 2]);
}

#[test]
fn long_copy_chains_and_unreachable_cycles_converge_without_recursion() {
    let n = 100_000;
    let mut next: Vec<_> = (1..=n).map(Some).collect();
    next[n - 1] = None;
    assert!(flow::canonical_targets(&next).iter().all(|&r| r == n - 1));
    let mut demand = flow::Demand::new(n + 2);
    for i in 1..n {
        demand.depend(i - 1, i, 8);
    }
    demand.depend(n, n + 1, 1);
    demand.depend(n + 1, n, 1);
    demand.read(0, 1);
    demand.read(0, 8);
    let (uses, weights) = demand.finish();
    assert_eq!(weights[0], 9);
    assert_eq!(uses[0], 2);
    assert_eq!(&uses[n - 1..], &[1, 0, 0]);
    assert_eq!(&weights[n - 1..], &[8, 0, 0]);
}

#[test]
fn color_reservations_never_overlap_exhaustive_small_programs() {
    // Each local may have any subset of four live points, including holes.
    // Compare the compressed implementation with independent set arithmetic.
    for shape in 0u32..(1 << 16) {
        let masks: [u32; 4] = std::array::from_fn(|i| (shape >> (4 * i)) & 15);
        let mut live = Lifetimes::new(4);
        for point in 0..4 {
            live.record((0..4).filter(|&l| masks[l] & (1 << point) != 0));
        }
        let mut used = [0; 2];
        for (i, &mask) in masks.iter().enumerate() {
            let expected = used.iter().position(|v| mask != 0 && v & mask == 0);
            assert_eq!(live.assign(i, 3), expected, "shape {shape:x}, local {i}");
            if let Some(color) = expected {
                used[color] |= mask;
            }
        }
    }
}

#[test]
fn liveness_handles_word_boundaries_dead_definitions_and_slot_pressure() {
    let masks = [1 << 63, 3, 0, (1 << 63) | 1];
    assert_eq!(members(&masks).collect::<Vec<_>>(), [63, 64, 65, 192, 255]);
    let mut live = Lifetimes::new(67);
    live.record(0..65);
    live.record([0, 65, 65]);
    live.record([66]);
    let mut leaders: Vec<_> = (0..67).collect();
    live.share_slots(&(0..67).collect::<Vec<_>>(), &mut leaders);
    assert_eq!(leaders[..65], (0..65).collect::<Vec<_>>());
    assert_eq!(leaders[65], 1);
    assert_eq!(leaders[66], 0);
    assert_eq!(live.assign(66, 0), None);
}

#[test]
fn interval_slots_reach_the_peak_even_above_one_word() {
    // Two non-overlapping waves. A fixed 64-color mask needs 96+32 slots.
    for width in [63, 64, 65, 96, 192, 8192] {
        let mut live = Lifetimes::new(width * 2 + 1);
        live.record(0..width);
        live.record(width..width * 2);
        let order: Vec<_> = (0..=width * 2).rev().collect();
        let mut leaders: Vec<_> = (0..=width * 2).collect();
        live.share_slots(&order, &mut leaders);
        // The last entry has no touches and remains private.
        assert_eq!(leaders[2 * width], 2 * width);
        assert_eq!(&leaders[width..], &(width..=2 * width).collect::<Vec<_>>());
        assert_eq!(leaders[..width], leaders[width..(2 * width)]);
    }
}

#[test]
fn interval_order_repairs_a_bad_greedy_choice_and_keeps_useful_holes() {
    // 0--1--2--3. First fit in order 0,3,1,2 requires three slots.
    let mut continuous = Lifetimes::new(4);
    continuous.record([0, 1]);
    continuous.record([1, 2]);
    continuous.record([2, 3]);
    let mut roots = [0, 1, 2, 3];
    continuous.share_slots(&[0, 3, 1, 2], &mut roots);
    assert_eq!(roots, [0, 3, 0, 3]);

    // 0 surrounds 1 and 2, but never interferes with either one.
    let mut broken = Lifetimes::new(3);
    broken.record([0]);
    broken.record([1, 2]);
    broken.record([0]);
    let mut roots = [0, 1, 2];
    broken.share_slots(&[0, 1, 2], &mut roots);
    assert_eq!(roots, [0, 0, 2]);
}

#[test]
fn bp_short_addresses_use_the_sum_of_all_slot_occupants() {
    let mut slots = [(0, 2, 2), (1, 1, 1), (3, 16, 2), (4, 1, 8)];
    // One word is left. The second slot covers two disjoint locals and
    // is collectively hotter, even with counters near u32::MAX.
    storage::improve_frame(
        126,
        &mut slots,
        &[0, 1, 1, 3, 4],
        &[u32::MAX, u32::MAX - 1, 8, u32::MAX, u32::MAX],
    );
    assert_eq!(slots, [(1, 1, 1), (0, 2, 2), (3, 16, 2), (4, 1, 8)]);

    // Stable on ties, with unavailable capacity or with a large frame.
    for frame in [0, 125, 126, 127, 128, 32768] {
        let mut equal = [(2, 4, 2), (0, 2, 2), (1, 2, 1)];
        storage::improve_frame(frame, &mut equal, &[0, 1, 2], &[0, 0, 0]);
        assert_eq!(equal, [(2, 4, 2), (0, 2, 2), (1, 2, 1)]);
    }
}

#[test]
fn bp_short_window_beats_per_slot_greedy_without_moving_the_tail() {
    let original = [(0, 4, 2), (1, 2, 1), (2, 2, 2), (3, 5, 1), (4, 3, 4)];
    let mut slots = original;
    storage::improve_frame(124, &mut slots, &[0, 1, 2, 3, 4], &[10, 6, 6, 100, 100]);
    assert_eq!(
        slots,
        [
            original[1],
            original[2],
            original[0],
            original[3],
            original[4]
        ]
    );
    slots = original;
    storage::improve_frame(124, &mut slots, &[0, 1, 2, 3, 4], &[12, 6, 6, 100, 100]);
    assert_eq!(slots, original);
}

#[test]
fn joint_schedule_can_move_a_resident_to_free_the_only_permitted_register() {
    use storage::Promotion;
    let mut live = Lifetimes::new(3);
    live.record([0, 1]);
    live.record([0, 2]);
    // Greedy keeps 0 in DI, excluding both 1 and 2. The joint choice
    // moves 0 to SI, serving all three even though SI has a save penalty.
    let mut choices = [
        Promotion {
            local: 0,
            di: 10,
            si: 7,
            uses: 10,
        },
        Promotion {
            local: 1,
            di: 6,
            si: 0,
            uses: 6,
        },
        Promotion {
            local: 2,
            di: 5,
            si: 0,
            uses: 5,
        },
    ];
    let mut regs = [None; 3];
    live.promote(&mut choices, &mut regs, false);
    assert_eq!(regs, [Some(6), Some(7), Some(7)]);
}

#[test]
fn register_sweeps_respect_gaps_and_multiple_optimization_objectives() {
    use storage::Promotion;
    for speed in [false, true] {
        let mut live = Lifetimes::new(5);
        live.record([0, 1, 4]);
        live.record([1, 2]);
        live.record([1, 3]);
        live.record([0, 1, 4]);
        let mut choices = [
            Promotion {
                local: 0,
                di: 21,
                si: 20,
                uses: 20,
            },
            Promotion {
                local: 1,
                di: 10,
                si: 10,
                uses: 10,
            },
            Promotion {
                local: 2,
                di: 6,
                si: 6,
                uses: 6,
            },
            Promotion {
                local: 3,
                di: 6,
                si: 6,
                uses: 6,
            },
            Promotion {
                local: 4,
                di: 19,
                si: 17,
                uses: 17,
            },
        ];
        let mut regs = [None; 5];
        live.promote(&mut choices, &mut regs, speed);
        assert_eq!(regs, [Some(7), None, Some(7), Some(7), Some(6)]);
    }
}

fn optimized(bytes: &[u8], dead: u128) -> Vec<u8> {
    let mut seg = Segment::default();
    seg.emit(bytes);
    optimize_exit(&mut seg, 0, dead);
    seg.bytes
}

#[test]
fn implicit_product_outputs_kill_only_the_registers_they_overwrite() {
    // CWD followed by an unrelated word multiply is dead, even when
    // DX is live on exit. CDQ followed by a word multiply still has
    // to provide the high 16 bits of EDX.
    for ext in [0xe1, 0xe9] {
        assert_eq!(optimized(&[0x99, 0xf7, ext], 0), [0xf7, ext]);
        assert_eq!(
            optimized(&[0x66, 0x99, 0x66, 0xf7, ext], 0),
            [0x66, 0xf7, ext]
        );
        for live in [
            &[0x99, 0xf6, ext][..],   // byte MUL does not replace DX
            &[0x99, 0xf7, ext + 1],   // explicit DX input
            &[0x66, 0x99, 0xf7, ext], // high half survives
            &[0x99, 0xf7, 0xf1],      // DIV reads DX:AX
        ] {
            assert_eq!(optimized(live, 0), live);
        }
    }
    assert_eq!(optimized(&[0x98, 0x89, 0xc8], 0), [0x89, 0xc8]);
    assert_eq!(optimized(&[0x98, 0x99], 0), [0x98, 0x99]);
}

#[test]
fn register_spans_preserve_internal_branches_and_frame_facts() {
    use peephole::{RegisterSpan, optimize_with_spans};
    for speed in [false, true] {
        let mut shift = Segment::default();
        integer::Shift32::Arithmetic.variable(&mut shift, speed);
        let range = RegisterSpan {
            start: 6,
            end: 6 + shift.bytes.len(),
            clobbers: 15,
        };
        let mut code = Segment::default();
        code.emit(&[0x89, 0x76, 0xfe, 0x8b, 0x76, 0xfe]); // save SI, redundant reload
        code.emit(&shift.bytes);
        code.emit(&[0x03, 0x7e, 0xfe]); // add di,[bp-2] can use SI
        let mut groups = [range];
        optimize_with_spans(&mut code, 0, 3, 8, &mut groups);
        assert_eq!(groups[0].start, 0);
        assert_eq!(groups[0].end, shift.bytes.len());
        assert_eq!(code.bytes[..shift.bytes.len()], shift.bytes);
        assert_eq!(code.bytes[shift.bytes.len()..], [0x03, 0xfe]);

        // The same substitution would be wrong for a clobbered register.
        let mut code = Segment::default();
        code.emit(&[0x89, 0x46, 0xfe]);
        code.emit(&shift.bytes);
        code.emit(&[0x03, 0x7e, 0xfe]);
        let original = code.bytes.clone();
        let group = RegisterSpan {
            start: 3,
            end: 3 + shift.bytes.len(),
            clobbers: 15,
        };
        optimize_with_spans(&mut code, 0, 3, 8, &mut [group]);
        assert_eq!(code.bytes, original);
    }
}

#[test]
fn unknown_relative_edges_and_conflicting_spans_are_never_moved() {
    use peephole::{RegisterSpan, optimize_with_spans};
    let prefix = [0x89, 0x76, 0xfe, 0x8b, 0x76, 0xfe];
    for tail in [
        &[0xe2, 0xfb][..],
        &[0xe3, 0xfb],
        &[0x2e, 0x75, 0xfa],
        &[0x66, 0xe9, 0, 0, 0, 0],
    ] {
        let code = [&prefix[..], tail].concat();
        assert_eq!(optimized(&code, 3), code);
    }
    let mut code = Segment::default();
    code.emit(&prefix);
    integer::Shift32::Left.variable(&mut code, false);
    let span = RegisterSpan {
        start: prefix.len(),
        end: code.bytes.len(),
        clobbers: 7,
    };
    let original = code.bytes.clone();
    for bad in [
        RegisterSpan { start: 2, ..span },
        RegisterSpan { end: 1000, ..span },
        RegisterSpan {
            clobbers: 32,
            ..span
        },
    ] {
        optimize_with_spans(&mut code, 0, 3, 8, &mut [bad]);
        assert_eq!(code.bytes, original);
    }
    code.relocs.push(Reloc {
        offset: span.start + 2,
        kind: RelocKind::Near16,
        symbol: "unexpected".into(),
        addend: 0,
    });
    optimize_with_spans(&mut code, 0, 3, 8, &mut [span]);
    assert_eq!(code.bytes, original);
}

#[test]
fn frame_mask_clips_partial_reads_at_both_edges() {
    for disp in -140i16..10 {
        for width in 0..=8 {
            let reference = (0u32..128)
                .filter(|i| (disp..disp + width).contains(&(-1 - *i as i16)))
                .fold(0u128, |bits, i| bits | (1u128 << i));
            assert_eq!(frame_bytes(disp, width as u8), reference);
        }
    }
}

#[test]
fn forwards_read_only_operands_with_exact_width_and_order() {
    // The exit reads all registers and flags. A store may disappear only
    // with a certificate for every byte. CMP must not swap the operands.
    for op in [0x03, 0x0b, 0x13, 0x1b, 0x23, 0x2b, 0x33, 0x39, 0x3b, 0x85] {
        for wide in [false, true] {
            let prefix = if wide { &[0x66][..] } else { &[] };
            let store = [prefix, &[0x89, 0x46, 0xfc]].concat();
            let before = [&store[..], prefix, &[op, 0x7e, 0xfc]].concat();
            let after = [prefix, &[op, 0xf8]].concat();
            assert_eq!(optimized(&before, 0), [&store[..], &after].concat());
            assert_eq!(optimized(&before, 0xf), after);
            assert!(optimized(&before, 0x7).starts_with(&store));
        }
    }
    assert_eq!(
        optimized(&[0x88, 0x46, 0xff, 0x80, 0x7e, 0xff, 0], 1),
        [0x3c, 0]
    );
    // The low byte of a stored dword is also AL, its second byte is not.
    let mut code = [0x66, 0x89, 0x46, 0xfc, 0xf6, 0x46, 0xfc, 0x82];
    assert_eq!(optimized(&code, 15), [0xa8, 0x82]);
    code[6] = 0xfd;
    assert_eq!(optimized(&code, 15), code);
}

#[test]
fn preserves_partial_overlaps_aliases_raw_branches_and_opaque_bytes() {
    let store = [0x89, 0x46, 0xfe];
    for suffix in [
        &[0x8a, 0x4e, 0xff][..], // read the high byte
        &[0x8b, 0x0f],           // indirect read, may alias
        &[0x26, 0x8b, 0x4e, 0xfe],
        &[0x01, 0x46, 0xfe], // read-modify-write
        &[0xc7, 0x46],       // undecoded tail
        &[0x75, 0x03, 0x89, 0x46, 0xfe],
        &[0x89, 0x46, 0xfe, 0xeb, 0xfb],
    ] {
        let code = [&store[..], suffix].concat();
        assert_eq!(optimized(&code, 3), code);
    }
    // A partial overwrite kills the old symbol even when the other byte
    // has a register copy. No forwarding across indirect writes either.
    for change in [&[0xc6, 0x46, 0xff, 7][..], &[0x89, 0x0f], &[0x30, 0xe4]] {
        let code = [&store[..], change, &[0x03, 0x7e, 0xfe]].concat();
        assert_eq!(optimized(&code, 0), code);
    }
}

#[test]
fn arithmetic_forwarding_remaps_metadata_and_respects_protected_bytes() {
    let mut seg = Segment::default();
    seg.emit(&[0x89, 0x46, 0xfe, 0x2b, 0x7e, 0xfe]);
    seg.far_call("external");
    seg.emit(&[0xbb, 0, 0]);
    seg.relocs.push(Reloc {
        offset: 12,
        kind: RelocKind::Near16,
        symbol: "static".into(),
        addend: 0,
    });
    optimize_tail(&mut seg, 0);
    assert_eq!(seg.bytes[..5], [0x89, 0x46, 0xfe, 0x2b, 0xf8]);
    assert_eq!(seg.calls[0].0, 6);
    assert_eq!(seg.relocs[0].offset, 11);

    let mut seg = Segment::default();
    let protected = [0x89, 0x46, 0xfe, 0x81, 0x7e, 0xfe, 0, 0];
    seg.emit(&protected);
    seg.relocs.push(Reloc {
        offset: 6,
        kind: RelocKind::Near16,
        symbol: "symbol".into(),
        addend: 0,
    });
    optimize_exit(&mut seg, 0, 3);
    assert_eq!(seg.bytes, protected);
}

fn at_mir_edge(bytes: &[u8], dead: u8) -> Vec<u8> {
    let mut seg = Segment::default();
    seg.emit(bytes);
    peephole::optimize_block(&mut seg, 0, 0, dead, 4, &mut []);
    seg.bytes
}

#[test]
fn successor_demand_controls_only_si_and_di_at_complete_boundaries() {
    // A live register keeps its definition even when its partner is dead.
    let writes = [0x89, 0xc6, 0x89, 0xd7];
    assert_eq!(at_mir_edge(&writes, 0), writes);
    assert_eq!(at_mir_edge(&writes, 0x40), &writes[2..]);
    assert_eq!(at_mir_edge(&writes, 0x80), &writes[..2]);
    assert!(at_mir_edge(&writes, 0xc0).is_empty());
    assert_eq!(
        at_mir_edge(&[0x89, 0xd0, 0x89, 0xca], 0xff),
        [0x89, 0xd0, 0x89, 0xca]
    );

    for bytes in [
        &[0x89, 0xc6, 0x8b, 0x00][..],   // SI is part of [BX+SI].
        &[0x89, 0xc7, 0x8b, 0x43, 0x08], // DI is part of [BP+DI+8].
        &[0x89, 0xc6, 0x80],             // Truncated trailing instruction.
        &[0x89, 0xc6, 0x75, 0x02],       // Unresolved branch.
        &[0x89, 0xc6, 0xcd, 0x21],       // Opaque call.
        &[0x8b, 0x37],                   // Indirect reads can have side effects.
        &[0x26, 0x8b, 0x7e, 0x04],       // ES override is not a private BP slot.
        &[0x66, 0x89, 0xc6, 0x89, 0xd6, 0x66, 0x89, 0xf3], // High half still used.
    ] {
        assert_eq!(at_mir_edge(bytes, 0xc0), bytes, "{bytes:02x?}");
    }
}

#[test]
fn commutative_folds_require_width_direction_and_full_value_equality() {
    let block = [0x89, 0xc6, 0x8b, 0x46, 0x06, 0x01, 0xf0];
    assert_eq!(at_mir_edge(&block, 0), [0x89, 0xc6, 0x03, 0x46, 0x06]);
    assert_eq!(at_mir_edge(&block, 0x40), [0x03, 0x46, 0x06]);
    let distant = [0x89, 0xc6, 0x47, 0x8b, 0x46, 0x06, 0x13, 0xc6];
    assert_eq!(at_mir_edge(&distant, 0x40), [0x47, 0x13, 0x46, 0x06]);
    for bytes in [
        &[0x89, 0xc6, 0x66, 0x89, 0xd0, 0x66, 0x01, 0xf0][..],
        &[0x89, 0xc6, 0x89, 0xd0, 0x66, 0x01, 0xf0],
        &[0x89, 0xc6, 0x46, 0x89, 0xd0, 0x01, 0xf0],
        &[0x89, 0xc6, 0x89, 0xd0, 0x29, 0xf0], // SUB
        &[0x89, 0xc6, 0x89, 0xd0, 0x1b, 0xc6], // SBB
        &[0x89, 0xc6, 0x89, 0xd0, 0x39, 0xf0], // CMP
        &[0x89, 0xc6, 0x89, 0xd0, 0x85, 0xf0], // TEST does not write dst
        &[0x89, 0xc6, 0x89, 0xd0, 0x01, 0xc6], // ADD SI,AX writes SI
        &[0x89, 0xc6, 0x89, 0xd0, 0x01, 0xf8], // DI has an unrelated value
        &[0x89, 0xc6, 0x26, 0x8b, 0x46, 0x06, 0x01, 0xf0],
    ] {
        assert_eq!(at_mir_edge(bytes, 0), bytes, "{bytes:02x?}");
    }
}

#[test]
fn every_word_immediate_fold_reconstructs_the_same_signed_or_full_operand() {
    for n in 0..=u16::MAX {
        let [lo, hi] = n.to_le_bytes();
        // mov di,dx / mov dx,n / xor dx,di
        let result = at_mir_edge(&[0x89, 0xd7, 0xba, lo, hi, 0x31, 0xfa], 0x80);
        if n == lo as i8 as i16 as u16 {
            assert_eq!(result, [0x83, 0xf2, lo]);
        } else {
            assert_eq!(result, [0x81, 0xf2, lo, hi]);
        }
    }
}

#[test]
fn commutative_rewrites_remap_fixups_and_never_consume_a_relocation() {
    let block = [0x89, 0xc6, 0xb8, 0x80, 0, 0x01, 0xf0];
    let mut seg = Segment::default();
    seg.emit(&block);
    seg.relocs.push(Reloc {
        offset: 3,
        kind: RelocKind::Near16,
        symbol: "static".into(),
        addend: 0,
    });
    optimize_tail(&mut seg, 0);
    assert_eq!(seg.bytes, block);
    assert_eq!(seg.relocs[0].offset, 3);
    let mut seg = Segment::default();
    seg.emit(&block);
    seg.far_call("callee");
    optimize_tail(&mut seg, 0);
    assert_eq!(&seg.bytes[..5], [0x89, 0xc6, 5, 0x80, 0]);
    assert_eq!(seg.calls[0].0, 6);
}

#[path = "../backend/src/narrow.rs"]
mod narrow;

#[test]
fn dynamic_digits_use_the_least_width_and_reject_invalid_certificates() {
    use integer::{Interval, Op::*, Width};
    use narrow::Reduction::*;
    let p = Interval::point;
    let mut total = 0;
    for (cpu, step) in [(86, 16u32), (186, 16), (286, 16), (386, 32)] {
        let max = (1u128 << step) - 1;
        for bytes in [4u64, 8, 16] {
            let bits = (bytes * 8) as u32;
            let whole = Width::new(bytes).unwrap().domain();
            assert_eq!(
                narrow::Reduction::select(bytes, cpu, Div, p(0), p(1)),
                Some(Zero)
            );
            assert_eq!(
                narrow::Reduction::select(bytes, cpu, Rem, p(1), p(2)),
                Some(Dividend)
            );
            assert_eq!(
                narrow::Reduction::select(bytes, cpu, Mul, p(0), whole),
                Some(Zero)
            );
            assert!(!Dividend.valid(bytes, cpu, Rem, p(1), p(1)));
            for op in [Div, Rem] {
                assert_eq!(
                    narrow::Reduction::select(bytes, cpu, op, whole, Interval { lo: 0, hi: max }),
                    None
                );
                assert_eq!(
                    narrow::Reduction::select(bytes, cpu, op, whole, p(max + 1)),
                    None
                );
            }
            if bits == step {
                continue;
            }
            for d in (1u128..=65535).chain([max - 1, max]) {
                for n in 1..bits / step {
                    let threshold = d << (step * n);
                    let d_range = Interval { lo: d, hi: max };
                    let x = Interval {
                        lo: 0,
                        hi: threshold - 1,
                    };
                    let y = Interval {
                        lo: 0,
                        hi: threshold,
                    };
                    for op in [Div, Rem] {
                        let old = narrow::Reduction::select(bytes, cpu, op, x, d_range).unwrap();
                        let new = narrow::Reduction::select(bytes, cpu, op, y, d_range).unwrap();
                        let (Digits(short), Digits(long)) = (old, new) else {
                            panic!("digit division expected")
                        };
                        assert_eq!(short.count(), n as i16);
                        assert_eq!(long.count(), n as i16 + 1);
                        assert!(!old.valid(bytes, cpu, op, y, d_range));
                        assert!(!old.valid(bytes, cpu, op, x, Interval { lo: 0, hi: max }));
                        assert!(!old.valid(bytes, cpu, Mul, x, d_range));
                        total += 1;
                    }
                }
            }
            let Some(Digits(swap)) = narrow::Reduction::select(bytes, cpu, Mul, p(max), whole)
            else {
                panic!()
            };
            assert!(swap.swap());
            assert_eq!(swap.bytes(), bytes as i16);
            for op in [Mul, Div, Rem] {
                for n in 1..=bits / step {
                    let span = u128::MAX >> (128 - n * step);
                    let Some(Digits(plan)) =
                        narrow::Reduction::select(bytes, cpu, op, p(span), p(1))
                    else {
                        panic!()
                    };
                    assert_eq!(plan.count(), n as i16);
                    assert!(plan.template(i16::MAX, 0, None, false).is_none());
                    assert!(plan.template(0, i16::MAX, None, false).is_none());
                    if bytes > 4 {
                        assert!(plan.template(0, 30, Some(1), true).is_none());
                        assert!(plan.template(0, 30, Some(i16::MAX), false).is_none());
                    }
                    for (src, digit, dst) in [(-300, 127, -300), (0, -200, -200), (127, -128, -16)]
                    {
                        let out = (bytes > 4).then_some(dst);
                        let fast = plan.template(src, digit, out, true).unwrap();
                        let small = plan.template(src, digit, out, false).unwrap();
                        assert!(small.bytes.len() <= fast.bytes.len());
                        assert!(!fast.looped);
                        for variant in [fast, small] {
                            let mut code = Segment::default();
                            code.emit(&variant.bytes);
                            validate(&code);
                        }
                    }
                }
            }
        }
    }
    assert_eq!(total, 2 * 65537 * (3 * (1 + 3 + 7) + 1 + 3));
}

#[path = "../backend/src/compare.rs"]
mod compare;

#[test]
fn comparison_cuts_are_maximal_and_preserve_adjacent_values() {
    use compare::Relation::{self, Ge, Gt, Le, Lt};
    use compare::{Cut, cut};
    let relation = |op: Relation, a: u128, b: u128| match op {
        Relation::Eq => a == b,
        Relation::Ne => a != b,
        Lt => a < b,
        Le => a <= b,
        Gt => a > b,
        Ge => a >= b,
        Relation::Cmp => unreachable!(),
    };
    let mut count = 0;
    for bytes in [8, 16] {
        let mask = u128::MAX >> (128 - bytes * 8);
        let top = 1u128 << (bytes * 8 - 1);
        for signed in [false, true] {
            let bias = if signed { top } else { 0 };
            for i in 0..bytes / 2 {
                for digit in 0..=u16::MAX {
                    let limit = u128::from(digit) << (16 * i);
                    for op in [Lt, Le, Gt, Ge] {
                        // Exhaust each possible low nonzero digit in every
                        // position. Build the inclusive endpoint backwards.
                        let y = if matches!(op, Gt | Le) {
                            limit.wrapping_sub(1) & mask
                        } else {
                            limit
                        };
                        let selected = cut(op, y, bytes, signed);
                        if let Cut::Compare { skip, .. } = selected {
                            let r = 1u128 << (8 * skip);
                            let rank = limit ^ bias;
                            assert!(skip >= 0 && skip < bytes && skip % 2 == 0);
                            assert_eq!(rank % r, 0);
                            // The preceding rank straddles the boundary and is
                            // indistinguishable if another word is dropped.
                            if skip + 2 < bytes {
                                let wider = r << 16;
                                assert_eq!((rank - 1) / wider, rank / wider);
                            }
                        }
                        for x in [
                            0,
                            mask,
                            top,
                            y,
                            y.wrapping_add(1) & mask,
                            y.wrapping_sub(1) & mask,
                        ] {
                            let want = relation(op, x ^ bias, y ^ bias);
                            let got = match selected {
                                Cut::Fixed(value) => value,
                                Cut::Sign { negative } => (x & top != 0) == negative,
                                Cut::Compare { op, rhs, skip } => relation(
                                    op,
                                    (x ^ bias) >> (skip * 8),
                                    (rhs ^ bias) >> (skip * 8),
                                ),
                            };
                            assert_eq!(got, want, "x={x:x} y={y:x} {op:?} {selected:?}");
                        }
                        count += 1;
                    }
                }
            }
        }
    }
    assert_eq!(count, 6_291_456);
}

#[test]
fn wide_comparisons_are_raw_fragments_even_at_displacement_boundaries() {
    use compare::Relation::*;
    use wide::Value::Frame;
    for width in [8, 16] {
        for cpu in [86, 88, 186, 286, 386] {
            for op in [Eq, Ne, Lt, Le, Gt, Ge, Cmp] {
                for signed in [false, true] {
                    for base in [i16::MIN, -130, -128, 0, 126, 128, i16::MAX - width] {
                        let lower = |size| {
                            compare::emit(op, signed, width, cpu, size, Frame(base), Frame(-70))
                                .unwrap()
                        };
                        let normal = lower(false);
                        let small = lower(true);
                        assert!(small.len() <= normal.len());
                        assert_eq!(normal[0], if cpu == 386 { 0x66 } else { 0x8b });
                        assert_eq!(small[0], normal[0]);
                        let fused = |size| {
                            compare::branch(op, signed, width, cpu, size, Frame(base), Frame(-70))
                        };
                        if op == Cmp {
                            assert!(fused(false).is_err());
                            continue;
                        }
                        let flags = |size| {
                            let compare::Branch::Flags { bytes, opcode } = fused(size).unwrap()
                            else {
                                panic!("unconstrained inputs cannot have a fixed order");
                            };
                            assert!((0x70..=0x7f).contains(&opcode));
                            assert_eq!(bytes[0], normal[0]);
                            bytes.len()
                        };
                        let fast = flags(false);
                        let short = flags(true);
                        assert!(short <= fast);
                        assert!(fast < normal.len() && short < small.len());
                    }
                }
            }
        }
    }
}

#[test]
fn wide_branch_endpoints_and_retained_top_words() {
    use compare::{Branch, Relation::*};
    use wide::Value::{Frame, Imm};
    for width in [8, 16] {
        let mask = u128::MAX >> (128 - 8 * width);
        let max_signed = mask >> 1;
        for cpu in [86, 88, 186, 286, 386] {
            let fuse = |op, signed, rhs| {
                compare::branch(op, signed, width, cpu, false, Frame(6), Imm(rhs)).unwrap()
            };
            for (op, signed, rhs, expected) in [
                (Le, false, mask, true),
                (Gt, true, max_signed, false),
                (Ge, false, 0, true),
                (Lt, true, max_signed + 1, false),
            ] {
                assert!(matches!(fuse(op,signed,rhs), Branch::Fixed(v) if v==expected));
            }
            let top = 1u128 << (8 * width - 16);
            for (op, signed, rhs, cc) in [
                (Lt, false, top, 0x74),
                (Ge, false, top, 0x75),
                (Lt, true, 0, 0x7c),
                (Ge, true, 0, 0x7d),
            ] {
                let Branch::Flags { bytes, opcode } = fuse(op, signed, rhs) else {
                    panic!("nonconstant top word");
                };
                assert_eq!(opcode, cc);
                assert_eq!(bytes, [0x83, 0x7e, (6 + width - 2) as u8, 0]);
            }
        }
    }
}

#[path = "../backend/src/argument.rs"]
mod argument;
#[path = "../backend/src/float_order.rs"]
mod float_order;

#[test]
fn ieee_ray_cuts_match_native_unordered_and_signed_zero_semantics() {
    use compare::Relation::{Eq, Ge, Gt, Le, Lt, Ne};
    use float_order::{Other, Test, classify};
    let mut seed = 0xbb95_4fb5_e321_517bu64;
    let mut random = || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    for (bytes, inf) in [(4i16, 0x7f80_0000u64), (8, 0x7ff0_0000_0000_0000)] {
        let sign = 1u64 << (8 * bytes - 1);
        let mask = sign | (sign - 1);
        let mag = sign - 1;
        let norm = sign - inf;
        for i in 0..16384 {
            let bits = [
                0,
                1,
                2,
                norm - 1,
                norm,
                norm + 1,
                inf - 1,
                inf,
                inf + 1,
                inf + norm / 2,
                mag,
                (sign >> 1) - norm,
                sign >> 1,
                random() & mag,
            ][i % 14]
                | (if i & 16 == 0 { 0 } else { sign });
            let y = if i < 512 { bits } else { random() & mask };
            for x in [
                y,
                y.wrapping_add(1) & mask,
                y.wrapping_sub(1) & mask,
                y ^ sign,
                0,
                sign,
                inf,
                sign | inf,
                inf + 1,
                mask,
                random() & mask,
            ] {
                for rhs in [Other::Bits(y), Other::Same] {
                    let b = if rhs == Other::Same { x } else { y };
                    let (u, v) = if bytes == 4 {
                        (
                            f32::from_bits(x as u32) as f64,
                            f32::from_bits(b as u32) as f64,
                        )
                    } else {
                        (f64::from_bits(x), f64::from_bits(b))
                    };
                    for (op, expected) in [
                        (Eq, u == v),
                        (Ne, u != v),
                        (Lt, u < v),
                        (Le, u <= v),
                        (Gt, u > v),
                        (Ge, u >= v),
                    ] {
                        let test = classify(op, bytes, rhs);
                        let actual = match test {
                            Test::Fixed(t) => t,
                            Test::Zero(eq) => (x & mag == 0) == eq,
                            Test::Equal(c, eq) => (x == c) == eq,
                            Test::Ordered(ok) => (x & mag <= inf) == ok,
                            Test::Range(low, end) => (low..end).contains(&x),
                            Test::Split(pos, neg) => x < if x < sign { pos } else { neg },
                        };
                        assert_eq!(actual, expected, "{bytes} {x:x} {op:?} {b:x} {test:?}");
                    }
                }
            }
        }
    }
}

#[test]
fn ieee_fragments_fit_signed_frame_offsets_and_obey_tier_budgets() {
    use compare::Relation::*;
    use float_order::{Other, call_budget, classify, emit};
    for (bytes, inf) in [(4i16, 0x7f80_0000u64), (8, 0x7ff0_0000_0000_0000)] {
        for cpu in [86, 186, 286, 386] {
            for base in [-32768, -132, -128, -8, 6, 124, 128, 32767 - bytes] {
                for rhs in [
                    Other::Same,
                    Other::Bits(0),
                    Other::Bits(1),
                    Other::Bits(inf),
                    Other::Bits(inf + 1),
                    Other::Bits(inf - 0x8123),
                ] {
                    for op in [Eq, Ne, Lt, Le, Gt, Ge] {
                        let test = classify(op, bytes, rhs);
                        let (code, cc) = emit(base, bytes, cpu, test).unwrap();
                        assert!(matches!(cc, 2..=5));
                        assert!(!code.is_empty() && code.len() < 128);
                        let budget = call_budget(base, bytes, cpu, rhs, op);
                        if matches!(
                            test,
                            float_order::Test::Zero(_) | float_order::Test::Fixed(_)
                        ) {
                            assert!(code.len() <= budget);
                        }
                    }
                }
            }
        }
    }
}
