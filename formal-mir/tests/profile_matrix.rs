//! Translation validation for each public CPU and optimization level. Use the
//! actual driver (including its MIR settings), a decoded OMF and independent
//! bit-vector specifications. Do not use a host execution as the oracle.
use rust16_formal_mir::e2e_rustc_obj_tv::{
    LoadedOmfModule, TvArg, TvRet, assert_zero_path_leaks_in_omf_obj,
    build_obj_fn_tv_smt_with_cpu_tier, load_omf_for_tv_with_cpu_tier,
};
use rust16_formal_mir::smt::{SolverKind, expect_sat, prove_unsat};
use std::{fs, path::Path, process::Command};

fn compile(tier: u16, level: &str, mir: u8) -> Result<Vec<u8>, String> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).parent().unwrap();
    let driver = root
        .join("driver/target/release")
        .join(format!("rust16-rustc{}", std::env::consts::EXE_SUFFIX));
    let dir = std::env::temp_dir().join(format!(
        "rust16_profile_{}_{}_{}",
        std::process::id(),
        tier,
        level
    ));
    fs::create_dir(&dir).map_err(|e| format!("{}: {e}", dir.display()))?;
    let obj = dir.join("check.obj");
    let result = (|| {
        let out = Command::new(&driver)
            .current_dir(root)
            .env("RUST16_STATS", "1")
            .env("RUST16_VERIFY_FLOW", "1")
            .args([
                "formal-mir/tests/subjects/profile_matrix.rs",
                "--cpu",
                &tier.to_string(),
                "--opt-level",
                level,
                "--emit-obj",
                "-o",
            ])
            .arg(&obj)
            .output()
            .map_err(|e| {
                format!(
                    "{}: {e}. Build driver/Cargo.toml in release mode first.",
                    driver.display()
                )
            })?;
        let log = format!(
            "{}\n{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let debug = level == "0";
        let expected = format!(
            "[rust16-stats] opt-level={level} mir-opt-level={mir} debug-assertions={debug} overflow-checks={debug} "
        );
        if !out.status.success() || !log.lines().any(|l| l.starts_with(&expected)) {
            return Err(format!("CPU {tier}: expected {expected}, got {log}"));
        }
        let report = log
            .lines()
            .find(|l| l.starts_with("[rust16-flow] verified "))
            .ok_or_else(|| format!("CPU {tier}: no flow verification report: {log}"))?;
        for counter in ["functions=", "blocks=", "edges=", "scales="] {
            if !report
                .split_whitespace()
                .filter_map(|s| s.strip_prefix(counter))
                .any(|s| s.parse::<usize>().is_ok_and(|n| n > 0))
            {
                return Err(format!("CPU {tier}: empty {counter} in {report}"));
            }
        }
        for metric in ["bounds=", "reductions=", "transfers=", "direct_returns="] {
            let bounds = report
                .split_whitespace()
                .find_map(|s| s.strip_prefix(metric))
                .and_then(|s| s.parse::<usize>().ok())
                .ok_or_else(|| format!("CPU {tier}: missing {metric} counter: {report}"))?;
            if (bounds == 0) != debug {
                return Err(format!(
                    "CPU {tier}/{level}: unexpected {metric} count: {report}"
                ));
            }
        }
        eprintln!("  [CHECKED CFG] {tier}/{level} {report}");
        let bytes = fs::read(&obj).map_err(|e| e.to_string())?;
        assert_zero_path_leaks_in_omf_obj(&bytes)?;
        Ok(bytes)
    })();
    let _ = fs::remove_file(obj);
    let _ = fs::remove_dir(dir);
    result
}

/// Pack independent input words and expect the full little-endian result,
/// including every high bit stored through the hidden return pointer.
fn scaled_value(args: &[&str], op: &str, value: u128) -> TvRet {
    let x = args
        .iter()
        .rev()
        .map(|s| s.to_string())
        .reduce(|a, b| format!("(concat {a} {b})"))
        .unwrap();
    let bits = 16 * args.len();
    let expr = if op == "bvneg" {
        format!("(bvneg {x})")
    } else {
        format!("({op} {x} (_ bv{value} {bits}))")
    };
    TvRet::SretWords(
        (0..args.len())
            .map(|i| format!("((_ extract {} {}) {expr})", 16 * i + 15, 16 * i))
            .collect(),
    )
}

/// Evaluate the digit recurrence independently from the generated code.
/// multiply_words_correct and wide_scaled_product justify truncating the
/// high carry after the final retained limb. No machine state is shared.
fn scaled_mul(input: &[&str], skip: usize, d: u16) -> TvRet {
    assert!(skip < input.len());
    let mut out = vec!["#x0000".to_string(); input.len()];
    let mut carry = "#x0000".to_string();
    for i in 0..input.len() - skip {
        let p = format!("(bvmul ((_ zero_extend 16) {}) #x0000{d:04x})", input[i]);
        let z = format!("(bvadd {p} ((_ zero_extend 16) {carry}))");
        out[i + skip] = format!("((_ extract 15 0) {z})");
        carry = format!("((_ extract 31 16) {z})");
    }
    TvRet::SretWords(out)
}

/// Lean's divide_words_correct and wide_scaled_divmod connect this local
/// specification to ordinary unsigned division by d * 65536^skip.
fn scaled_divmod(input: &[&str], skip: usize, d: u16, remainder: bool) -> TvRet {
    assert!(d != 0 && skip < input.len());
    let mut q = vec!["#x0000".to_string(); input.len()];
    let mut rem = "#x0000".to_string();
    for i in (skip..input.len()).rev() {
        let word = input[i];
        if i + 1 == input.len() {
            q[i - skip] = format!("(bvudiv {word} #x{d:04x})");
            rem = format!("(bvurem {word} #x{d:04x})");
        } else {
            let num = format!("(concat {rem} {word})");
            q[i - skip] = format!("((_ extract 15 0) (bvudiv {num} #x0000{d:04x}))");
            rem = format!("((_ extract 15 0) (bvurem {num} #x0000{d:04x}))");
        }
    }
    if remainder {
        let mut r = vec!["#x0000".to_string(); input.len()];
        for i in 0..skip {
            r[i] = input[i].into();
        }
        r[skip] = rem;
        TvRet::SretWords(r)
    } else {
        TvRet::SretWords(q)
    }
}

fn validate(tier: u16, level: &str, mir: u8) -> Result<(), String> {
    use TvArg::{U16, U32};
    let label = format!("profile_{tier}_{level}");
    let obj = compile(tier, level, mir)?;
    let mut m = load_omf_for_tv_with_cpu_tier(&obj, &label, tier)?;
    let pair = [U16("x"), U16("y")];
    let triple = [U16("x"), U16("y"), U16("z")];
    let wide = [U32("x"), U32("y")];
    let word = |spec: &str| TvRet::U16(spec.into());
    let a64 = ["w0", "w1", "w2", "w3"];
    let a128 = ["w0", "w1", "w2", "w3", "w4", "w5", "w6", "w7"];
    let arg64 = [TvArg::Words(&a64)];
    let arg128 = [TvArg::Words(&a128)];
    let min_flag = |words: &[&str]| {
        let mut eq: Vec<_> = words.iter().map(|w| format!("(= {w} #x0000)")).collect();
        *eq.last_mut().unwrap() = format!("(= {} #x8000)", words.last().unwrap());
        format!("(ite (and {}) #x0001 #x0000)", eq.join(" "))
    };
    let triplet =
        |k: &str| format!("(let ((i {k})) (ite (= i #x0000) x (ite (= i #x0001) y (bvxor x y))))");
    let mask = "(bvand z #x0003)";
    let one = [U16("x")];
    // The same naturals can be encoded in either width (narrow_word_embed).
    // Avoid bit-blasting two differently sized multipliers or dividers.
    let quotient = |op: &str| {
        if tier == 386 {
            format!("({op} (concat #x0000 x) (concat #x0000 y))")
        } else {
            format!("((_ zero_extend 16) ({op} x y))")
        }
    };
    let product = if tier == 386 {
        "((_ extract 31 0) (bvmul ((_ sign_extend 32) (concat #x0000 x)) ((_ sign_extend 32) (concat #x0000 y))))"
    } else {
        "(bvmul ((_ zero_extend 16) x) ((_ zero_extend 16) y))"
    };
    let as_words = |expr: &str, count: u32| {
        TvRet::SretWords(
            (0..count)
                .map(|i| format!("((_ extract {} {}) {expr})", i * 16 + 15, i * 16))
                .collect(),
        )
    };
    let as_bits = |words: &[&str]| {
        words.iter().skip(1).fold(words[0].to_string(), |tail, hi| {
            format!("(concat {hi} {tail})")
        })
    };
    let x64 = as_bits(&a64);
    let x128 = as_bits(&a128);
    let byte = [TvArg::U8("x")];
    let b64 = ["v0", "v1", "v2", "v3"];
    let b128 = ["v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7"];
    let y64 = as_bits(&b64);
    let y128 = as_bits(&b128);
    let pair64 = [TvArg::Words(&a64), TvArg::Words(&b64)];
    let pair128 = [TvArg::Words(&a128), TvArg::Words(&b128)];
    let three = [TvArg::Words(&a64[..3])];
    let folded = |x: &[&str], salt: &str| {
        format!(
            "(bvadd (bvxor (bvadd {} {}) (bvsub {} {})) {salt})",
            x[0], x[1], x[3], x[2]
        )
    };
    let arg32 = [U32("x")];
    let float32 = "((_ to_fp 8 24) x)";
    let float64 = format!("((_ to_fp 11 53) {x64})");
    let predicate = |test: String| TvRet::IeeeU16(format!("(ite {test} #x0001 #x0000)"));
    let cases: [(&str, &[TvArg<'_>], TvRet); 100] = [
        (
            "fp_zero",
            &arg32,
            predicate(format!("(fp.eq {float32} (_ +zero 8 24))")),
        ),
        (
            "fp_above",
            &arg32,
            TvRet::IeeeU16(format!(
                "(ite (fp.gt {float32} ((_ to_fp 8 24) #x40800000)) #x001b #x0026)"
            )),
        ),
        (
            "fp_below",
            &arg32,
            predicate(format!("(fp.leq {float32} ((_ to_fp 8 24) #x40200000))")),
        ),
        (
            "fp_ordered",
            &arg64,
            predicate(format!("(not (fp.isNaN {float64}))")),
        ),
        (
            "fp_signed",
            &arg64,
            predicate(format!(
                "(fp.lt {float64} ((_ to_fp 11 53) #xbff0000000000000))"
            )),
        ),
        (
            "fp_cut",
            &arg64,
            predicate(format!(
                "(fp.geq {float64} ((_ to_fp 11 53) #x3ff000ff00119911))"
            )),
        ),
        (
            "fp_finite",
            &arg64,
            TvRet::IeeeU16(format!(
                "(ite (or (fp.isNaN {float64}) (fp.isInfinite {float64})) #x0026 #x001b)"
            )),
        ),
        ("arg64", &arg64, word(&folded(&a64, "#xfffe"))),
        (
            "arg128",
            &arg128,
            word(&folded(&a64, &folded(&a128[4..], "#x0007"))),
        ),
        (
            "arg_both",
            &pair64,
            word(&folded(&a64, &folded(&b64, "#x0003"))),
        ),
        (
            "arg_literal",
            &one,
            word(&folded(&["#x0001", "#x0000", "#xffff", "#x0080"], "x")),
        ),
        (
            "arg_three",
            &three,
            TvRet::SretWords(vec!["w1".into(), "w2".into(), "w0".into()]),
        ),
        (
            "wc_lt",
            &pair128,
            TvRet::U8(format!("(ite (bvult {x128} {y128}) #x01 #x00)")),
        ),
        (
            "wc_ge",
            &pair64,
            TvRet::U8(format!("(ite (bvuge {x64} {y64}) #x01 #x00)")),
        ),
        (
            "wc_sle",
            &pair128,
            TvRet::U8(format!("(ite (bvsle {x128} {y128}) #x01 #x00)")),
        ),
        (
            "wc_sgt",
            &pair64,
            TvRet::U8(format!("(ite (bvsgt {x64} {y64}) #x01 #x00)")),
        ),
        (
            "wc_eq",
            &pair128,
            TvRet::U8(format!("(ite (= {x128} {y128}) #x01 #x00)")),
        ),
        (
            "wc_ne",
            &pair64,
            TvRet::U8(format!("(ite (distinct {x64} {y64}) #x01 #x00)")),
        ),
        (
            "wc_neg",
            &arg128,
            TvRet::U8(format!("(ite (bvslt {x128} (_ bv0 128)) #x01 #x00)")),
        ),
        (
            "wc_lte16",
            &arg128,
            TvRet::U8(format!("(ite (bvule {x128} (_ bv65535 128)) #x01 #x00)")),
        ),
        (
            "wc_lte64",
            &arg128,
            TvRet::U8(format!(
                "(ite (bvule {x128} (_ bv18446744073709551615 128)) #x01 #x00)"
            )),
        ),
        (
            "wc_left",
            &arg64,
            TvRet::U8(format!("(ite (bvslt {x64} #xffffffffffff0000) #x01 #x00)")),
        ),
        (
            "wc_long",
            &arg128,
            TvRet::U8(format!(
                "(ite (bvuge {x128} #x12341567189800233149000000000000) #x01 #x00)"
            )),
        ),
        (
            "wc_zero",
            &arg128,
            TvRet::U8(format!("(ite (= {x128} (_ bv0 128)) #x01 #x00)")),
        ),
        (
            "wc_cmpu",
            &pair128,
            TvRet::U8(format!(
                "(ite (= {x128} {y128}) #x00 (ite (bvult {x128} {y128}) #xff #x01))"
            )),
        ),
        (
            "wc_cmps",
            &pair128,
            TvRet::U8(format!(
                "(ite (= {x128} {y128}) #x00 (ite (bvslt {x128} {y128}) #xff #x01))"
            )),
        ),
        (
            "wc_wrap",
            &pair64,
            TvRet::U8(format!("(ite (bvult (bvadd {x64} {y64}) {x64}) #x01 #x00)")),
        ),
        (
            "wc_pick",
            &pair128,
            TvRet::U8(format!("(ite (bvugt {x128} {y128}) #x09 #x25)")),
        ),
        (
            "wc_signed",
            &pair128,
            TvRet::U16(format!("(ite (bvsle {x128} {y128}) #x001b #x0026)")),
        ),
        (
            "wc_equal",
            &pair64,
            TvRet::U16(format!("(ite (= {x64} {y64}) #x001b #x0026)")),
        ),
        (
            "wc_nonnegative",
            &arg128,
            TvRet::U16(format!("(ite (bvsge {x128} (_ bv0 128)) #x001b #x0026)")),
        ),
        (
            "wc_one_word",
            &arg128,
            TvRet::U16(format!(
                "(ite (bvult {x128} #x00010000000000000000000000000000) #x001b #x0026)"
            )),
        ),
        (
            "wc_cut",
            &arg128,
            TvRet::U16(format!(
                "(ite (bvslt {x128} #x00000000000300000000000000000000) #x001b #x0026)"
            )),
        ),
        (
            "wc_chain",
            &pair128,
            TvRet::U16(format!(
                "(ite (and (bvult {x128} {y128}) (bvule {y128} (_ bv18446744073709551615 128))) #x001b #x0026)"
            )),
        ),
        (
            "wc_require",
            &pair128,
            TvRet::GuardedU16 {
                value: "#x001b".into(),
                abort_if: format!("(bvslt {x128} {y128})"),
            },
        ),
        (
            "wc_require_small",
            &arg128,
            TvRet::GuardedU16 {
                value: "#x0026".into(),
                abort_if: format!("(bvugt {x128} (_ bv18446744073709551615 128))"),
            },
        ),
        (
            "end_add64",
            &pair64,
            as_words(&format!("(bvadd {x64} {y64})"), 4),
        ),
        (
            "end_sub64",
            &pair64,
            as_words(&format!("(bvsub {x64} {y64})"), 4),
        ),
        (
            "end_xor64",
            &pair64,
            as_words(&format!("(bvxor {x64} {y64})"), 4),
        ),
        (
            "end_and64",
            &pair64,
            as_words(&format!("(bvand {x64} {y64})"), 4),
        ),
        (
            "end_or64",
            &pair64,
            as_words(&format!("(bvor {x64} {y64})"), 4),
        ),
        (
            "end_add128",
            &pair128,
            as_words(&format!("(bvadd {x128} {y128})"), 8),
        ),
        (
            "end_sub128",
            &pair128,
            as_words(&format!("(bvsub {x128} {y128})"), 8),
        ),
        (
            "end_xor128",
            &pair128,
            as_words(&format!("(bvxor {x128} {y128})"), 8),
        ),
        (
            "end_and128",
            &pair128,
            as_words(&format!("(bvand {x128} {y128})"), 8),
        ),
        (
            "end_or128",
            &pair128,
            as_words(&format!("(bvor {x128} {y128})"), 8),
        ),
        (
            "end_reused",
            &arg128,
            as_words(&format!("(bvadd {x128} {x128})"), 8),
        ),
        (
            "end_branch",
            &pair128,
            as_words(
                &format!("(ite (= w0 #x0000) (bvsub {x128} {y128}) (bvxor {x128} {y128}))"),
                8,
            ),
        ),
        (
            "end_signed",
            &wide[..1],
            as_words("((_ sign_extend 96) x)", 8),
        ),
        (
            "end_reorder",
            &pair64,
            as_words(&format!("(concat {x64} {y64})"), 8),
        ),
        ("w8", &byte, as_words("((_ zero_extend 56) x)", 4)),
        ("w8s", &byte, as_words("((_ sign_extend 120) x)", 8)),
        ("w16", &one, as_words("((_ zero_extend 112) x)", 8)),
        ("w16s", &one, as_words("((_ sign_extend 48) x)", 4)),
        ("w32", &wide[..1], as_words("((_ zero_extend 96) x)", 8)),
        ("w32s", &wide[..1], as_words("((_ sign_extend 32) x)", 4)),
        (
            "w64",
            &arg64,
            as_words(&format!("((_ zero_extend 64) {x64})"), 8),
        ),
        (
            "w64s",
            &arg64,
            as_words(&format!("((_ sign_extend 64) {x64})"), 8),
        ),
        ("low8", &arg128, TvRet::U8("((_ extract 7 0) w0)".into())),
        ("low16", &arg64, word("w0")),
        ("low32", &arg128, TvRet::U32("(concat w1 w0)".into())),
        ("low64", &arg128, as_words(&x64, 4)),
        ("inv64", &arg64, as_words(&format!("(bvnot {x64})"), 4)),
        ("inv128", &arg128, as_words(&format!("(bvnot {x128})"), 8)),
        ("neg64", &arg64, as_words(&format!("(bvneg {x64})"), 4)),
        ("neg128", &arg128, as_words(&format!("(bvneg {x128})"), 8)),
        (
            "negf",
            &arg64,
            as_words(&format!("(bvxor {x64} #x8000000000000000)"), 4),
        ),
        ("passthrough", &arg128, as_words(&x128, 8)),
        ("narrow_identity", &pair, word("(bvand x #x00ff)")),
        ("narrow_mul", &pair, TvRet::U32(product.into())),
        (
            "narrow_q",
            &pair,
            TvRet::GuardedU32 {
                value: quotient("bvudiv"),
                abort_if: "(= y #x0000)".into(),
            },
        ),
        (
            "narrow_r",
            &pair,
            TvRet::GuardedU32 {
                value: quotient("bvurem"),
                abort_if: "(= y #x0000)".into(),
            },
        ),
        (
            "masked_triplet",
            &triple,
            TvRet::GuardedU16 {
                value: triplet(mask),
                abort_if: format!("(= {mask} #x0003)"),
            },
        ),
        (
            "modulo_triplet",
            &triple,
            word(&triplet("(bvurem z #x0003)")),
        ),
        ("offset_band", &pair, word("y")),
        ("safe_quotient", &pair, word("(bvudiv x (bvor y #x0001))")),
        (
            "checked_quotient",
            &pair,
            TvRet::GuardedU16 {
                value: "(bvudiv x (bvand y #x000f))".into(),
                abort_if: "(= (bvand y #x000f) #x0000)".into(),
            },
        ),
        (
            "checked_negative",
            &one,
            TvRet::GuardedU16 {
                value: "(bvneg x)".into(),
                abort_if: "(= x #x8000)".into(),
            },
        ),
        ("digit_quotient", &arg64, scaled_divmod(&a64, 1, 37, false)),
        (
            "digit_remainder",
            &arg128,
            scaled_divmod(&a128, 4, 257, true),
        ),
        (
            "high_mask",
            &arg128,
            scaled_value(&a128, "bvand", (1 << 103) - 1),
        ),
        ("digit_product", &arg64, scaled_mul(&a64, 0, 1000)),
        ("signed_product", &arg128, scaled_mul(&a128, 2, 3)),
        ("negative_unit", &arg64, scaled_value(&a64, "bvneg", 0)),
        ("div_overflow_flag", &arg128, word(&min_flag(&a128))),
        (
            "div_overflow_pair",
            &arg64,
            word(&format!("(bvxor (bvneg w0) {})", min_flag(&a64))),
        ),
        ("power_quotient", &arg64, scaled_value(&a64, "bvlshr", 19)),
        ("power_product", &arg128, scaled_value(&a128, "bvshl", 15)),
        ("stride3", &pair, word("(bvadd x (bvmul y #x0003))")),
        ("stride5_sub", &pair, word("(bvsub x (bvmul y #x0005))")),
        ("stride16", &pair, word("(bvadd x (bvmul y #x0010))")),
        ("stride257", &pair, word("(bvadd x (bvmul y #x0101))")),
        (
            "compose",
            &triple,
            word(
                "(let ((p (bvadd x (bvmul y #x0003))))
                (ite (bvslt y z) (bvadd x (bvadd p (bvmul z #x0005)))
                                 (bvxor x (bvadd p (bvmul z #x0010)))))",
            ),
        ),
        (
            "pick",
            &triple,
            word("(ite (= ((_ extract 0 0) z) #b0) x y)"),
        ),
        (
            "signed_sat",
            &pair,
            word(
                "(let ((s (bvadd ((_ sign_extend 1) x) ((_ sign_extend 1) y))))
                (ite (bvsgt s (_ bv32767 17)) #x7fff
                     (ite (bvslt s (_ bv98304 17)) #x8000 ((_ extract 15 0) s))))",
            ),
        ),
        ("unit_divisor", &pair[..1], word("#x0000")),
        (
            "reduce",
            &pair,
            word("(bvxor #x52a7 (bvadd (bvmul x #x0009) y))"),
        ),
        (
            "rotate_shift",
            &pair,
            word(
                "(let ((k (bvand y #x000f)))
                (bvxor (bvor (bvshl x k) (bvlshr x (bvsub #x0010 k))) (bvlshr x k)))",
            ),
        ),
        (
            "wide_rotate",
            &wide,
            TvRet::U32("((_ rotate_right 8) (bvadd x y))".into()),
        ),
        (
            "aggregate",
            &pair,
            TvRet::SretWords(vec![
                "(bvsub x y)".into(),
                "(bvxor x y)".into(),
                "(bvadd x y)".into(),
            ]),
        ),
    ];
    let script = |m: &LoadedOmfModule, name: &str, args: &[TvArg<'_>], spec: &TvRet| {
        build_obj_fn_tv_smt_with_cpu_tier(m, name, args, spec, tier)
            .map_err(|e| format!("{label}_{name}: {e}"))
    };
    for (name, args, spec) in &cases {
        prove_unsat(
            &format!("{label}_{name}"),
            &script(&m, name, args, spec)?,
            SolverKind::Both,
            60_000,
        )
        .map_err(|e| format!("{label}_{name}: {e}"))?;
    }
    expect_sat(
        &format!("{label}_lost_negative_zero"),
        &script(
            &m,
            "fp_zero",
            &arg32,
            &word("(ite (= x #x00000000) #x0001 #x0000)"),
        )?,
        SolverKind::Both,
        30_000,
    )?;
    expect_sat(
        &format!("{label}_reversed_push_order"),
        &script(
            &m,
            "arg64",
            &arg64,
            &word(&folded(&["w3", "w2", "w1", "w0"], "#xfffe")),
        )?,
        SolverKind::Both,
        30_000,
    )?;
    expect_sat(
        &format!("{label}_branch_wrong_signed_equality"),
        &script(
            &m,
            "wc_signed",
            &pair128,
            &TvRet::U16(format!("(ite (bvslt {x128} {y128}) #x001b #x0026)")),
        )?,
        SolverKind::Both,
        30_000,
    )?;
    expect_sat(
        &format!("{label}_lost_wide_abort"),
        &script(
            &m,
            "wc_require_small",
            &arg128,
            &TvRet::GuardedU16 {
                value: "#x0026".into(),
                abort_if: "false".into(),
            },
        )?,
        SolverKind::Both,
        30_000,
    )?;
    expect_sat(
        &format!("{label}_signed_high_as_unsigned"),
        &script(
            &m,
            "wc_sle",
            &pair128,
            &TvRet::U8(format!("(ite (bvule {x128} {y128}) #x01 #x00)")),
        )?,
        SolverKind::Both,
        30_000,
    )?;
    expect_sat(
        &format!("{label}_reversed_subtraction"),
        &script(
            &m,
            "end_sub128",
            &pair128,
            &as_words(&format!("(bvsub {y128} {x128})"), 8),
        )?,
        SolverKind::Both,
        30_000,
    )?;
    expect_sat(
        &format!("{label}_lost_top_sign"),
        &script(
            &m,
            "w64s",
            &arg64,
            &as_words(&format!("((_ zero_extend 64) {x64})"), 8),
        )?,
        SolverKind::Both,
        30_000,
    )?;
    expect_sat(
        &format!("{label}_lost_divisor_guard"),
        &script(&m, "narrow_q", &pair, &TvRet::U32(quotient("bvudiv")))?,
        SolverKind::Both,
        30_000,
    )?;
    // Also challenge an array-backed execution, where inconsistent memory
    // seeds would otherwise let the verifier prove an arbitrary result.
    expect_sat(
        &format!("{label}_wrong_pick"),
        &script(
            &m,
            "pick",
            &triple,
            &word("(ite (= ((_ extract 0 0) z) #b0) y x)"),
        )?,
        SolverKind::Both,
        30_000,
    )?;
    for (name, abort_if) in [
        ("missing_bounds_check", "false"),
        ("off_by_one_bounds", "(bvuge (bvand z #x0003) #x0002)"),
    ] {
        expect_sat(
            &format!("{label}_{name}"),
            &script(
                &m,
                "masked_triplet",
                &triple,
                &TvRet::GuardedU16 {
                    value: triplet(mask),
                    abort_if: abort_if.into(),
                },
            )?,
            SolverKind::Both,
            30_000,
        )?;
    }
    // With "always false" the only counterexample is the 128-bit minimum.
    expect_sat(
        &format!("{label}_lost_min_overflow"),
        &script(&m, "div_overflow_flag", &arg128, &word("#x0000"))?,
        SolverKind::Both,
        30_000,
    )?;
    let (name, args, spec) = cases.iter().find(|case| case.0 == "digit_product").unwrap();
    let start = m.code_publics[*name];
    let end = m
        .code_publics
        .values()
        .copied()
        .filter(|&v| v > start)
        .min()
        .unwrap_or(m.raw_code_len);
    let positions = m.code_bytes[start..end]
        .windows(3)
        .enumerate()
        .filter_map(|(i, w)| (w == [0xbb, 0xe8, 0x03]).then_some(start + i))
        .collect::<Vec<_>>();
    let &[site] = positions.as_slice() else {
        return Err(format!("{label}: expected one MOV BX,1000 in {name}"));
    };
    m.code_bytes[site + 1] ^= 1;
    expect_sat(
        &format!("{label}_wrong_digit"),
        &script(&m, name, args, spec)?,
        SolverKind::Both,
        30_000,
    )?;
    m.code_bytes[site + 1] ^= 1;
    let (name, args, spec) = cases.iter().find(|case| case.0 == "reduce").unwrap();
    // Mutate the XOR in the relocated code, leaving ABI and specs intact.
    let start = m.code_publics[*name];
    let end = m
        .code_publics
        .values()
        .copied()
        .filter(|&v| v > start)
        .min()
        .unwrap_or(m.raw_code_len);
    let offset = m.code_bytes[start..end]
        .windows(3)
        .position(|w| w == [0x35, 0xa7, 0x52])
        .ok_or_else(|| format!("{label}: no XOR immediate in {name}"))?;
    m.code_bytes[start + offset + 1] ^= 1;
    let witness = expect_sat(
        &format!("{label}_wrong_xor"),
        &script(&m, name, args, spec)?,
        SolverKind::Both,
        30_000,
    )?;
    assert!(witness.z3_model.is_some() && witness.cvc5_model.is_some());
    Ok(())
}

fn check_cpu(tier: u16) -> Result<(), String> {
    for (level, mir) in [("0", 1), ("1", 2), ("2", 3), ("3", 4), ("s", 4), ("z", 4)] {
        validate(tier, level, mir).map_err(|e| format!("{tier}/{level}: {e}"))?;
    }
    Ok(())
}

#[test]
fn matrix_8086() -> Result<(), String> {
    check_cpu(8086)
}
#[test]
fn matrix_8088() -> Result<(), String> {
    check_cpu(8088)
}
#[test]
fn matrix_186() -> Result<(), String> {
    check_cpu(186)
}
#[test]
fn matrix_286() -> Result<(), String> {
    check_cpu(286)
}
#[test]
fn matrix_386() -> Result<(), String> {
    check_cpu(386)
}
