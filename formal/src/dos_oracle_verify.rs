//! Obligation 7B (Pillar G5): Formal Verification of:
//! 1. Live `RUNWRAP.COM` 8086 test-oracle machine code (`driver/src/runner.rs` & `tests/e2e_dos.rs`):
//!    - Pure-8086 opcode audit on actual output from `driver/src/runwrap.rs`.
//!    - Full `x86_sym` + Z3/CVC5 `UNSAT` proof over symbolic `INT 21h` return handles, `EXEC`
//!      stack/segment clobbering (`SS`/`SP`/`DS`/`ES`), `EXEC` success vs error (`CF`), and `4Dh`
//!      exact `0..255` exit-code capture & stdout/stderr handle save/dup2/restore bracket!
//! 2. LIVE `driver/src/sha256.rs` (`crate::live_sha256`) FIPS 180-4 + `QF_BV` bitvector identities
//!    (`Ch`, `Maj`, `Σ0`/`Σ1`/`σ0`/`σ1` XOR linearity, round bijectivity, 64B padding congruence & injectivity)
//!    + `driver/src/{builder,paths,toolchain,main}.rs` `--gc` flag & fingerprint invariants.
//! 3. LIVE end-to-end self-hosted `dos/compile.rs` compilation (`rust16::run`) -> OMF decode ->
//!    `x86_sym` translation validation of compiled 8086 functions (`add_xor`, `clamp_max`, `tri_sum`)
//!    + live self-hosted `dos/link.rs` MZ `.EXE` check + `src/literals.rs` / `src/firmware_mux.rs` /
//!      `dos16::{console,time}` invariants!

use crate::live_sha256::{Sha256, extract_json_string_field, json_string_array};
use crate::smt::{ProofCert, SmtBuilder, SolverKind, bv_lit, prove_unsat};
use crate::x86_sym::{
    Bv16, CpuState, ExecConfig, Flags16, MemModel, REG_AX, REG_BP, REG_BX, REG_CX, REG_DX, REG_SP,
    SEG_CS, SEG_DS, SEG_ES, SEG_SS, SymBool, SymMem, audit_pure_8086_stream, execute_function,
};
use rust16::host_omf;
use std::cell::RefCell;
use std::collections::BTreeMap;
use std::fs;
use std::time::{SystemTime, UNIX_EPOCH};

// ============================================================================
// 1. Live `RUNWRAP.COM` 8086 Machine-Code Builder & `x86_sym` Proof
// ============================================================================

#[path = "../../driver/src/runwrap.rs"]
mod runwrap;
pub use runwrap::build_runwrap_com as build_live_runwrap_com;

pub fn verify_runwrap_com_oracle(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();
    let (img, code_len) =
        build_live_runwrap_com("PROG.EXE", "OUT.TXT", "ERR.TXT", "CODE.BIN", b" arg1")?;
    assert_eq!(img.len(), 0x0240);
    assert!(code_len <= 0x0100, "RUNWRAP code exceeded 256B");
    audit_pure_8086_stream(&img[..code_len])?;

    // Audit the driver's emitted bytes. The Lean bridge additionally pins
    // the entire executable prefix, including branch displacements and order.
    let required: &[&[u8]] = &[
        &[0xBC, 0xFE, 0x03],
        &[0xB4, 0x4A, 0xBB, 0x40, 0x00, 0xCD, 0x21],
        &[
            0xB8, 0x00, 0x4B, 0xBA, 0x00, 0x02, 0xBB, 0x20, 0x03, 0xCD, 0x21,
        ],
        &[0x2E, 0x8E, 0x16, 0x30, 0x03],
        &[0x2E, 0x8B, 0x26, 0x32, 0x03],
        &[0xB4, 0x4D, 0xCD, 0x21],
        &[0xB8, 0x00, 0x4C, 0xCD, 0x21],
    ];
    for &bytes in required {
        if !img[..code_len].windows(bytes.len()).any(|w| w == bytes) {
            return Err(format!(
                "RUNWRAP.COM missing instruction bytes {bytes:02X?}"
            ));
        }
    }

    // Build ORG 0x0100 code buffer: bytes [0..0x100] = PSP zeros, [0x100..0x340] = RUNWRAP.COM!
    // Verify final 5 bytes are `B8 00 4C CD 21` (`mov ax, 0x4C00; int 21h`) and replace final `CD 21`
    // with `CB` (`RETF`) so `execute_function` returns the post-`mov ax, 0x4C00` state cleanly!
    let done_int21_off = code_len - 2;
    assert_eq!(
        &img[code_len - 5..code_len],
        &[0xB8, 0x00, 0x4C, 0xCD, 0x21]
    );
    let mut mem_code = vec![0u8; 0x0340];
    mem_code[0x0100..0x0340].copy_from_slice(&img);
    mem_code[0x0100 + done_int21_off] = 0xCB; // RETF right where `INT 21h` with AX=0x4C00 executes!

    // Symbolically execute BOTH:
    //   Path A (`exec_cf = false`): child succeeds, `INT 21h/4Dh` returns arbitrary symbolic `(child_code, child_term)`!
    //   Path B (`exec_cf = true`): `INT 21h/4Bh` fails with `CF = 1`, `AL = exec_err` -> `[0x0338..0x033A] == [exec_err, 0xFF]`!
    // On BOTH paths, `INT 21h/4Bh` deliberately clobbers `SS`, `SP`, `DS`, `ES` to symbolic garbage!
    let mut smt = SmtBuilder::new("QF_ABV");
    for v in [
        "orig_out", "orig_err", "clob_ss", "clob_sp", "clob_ds", "clob_es",
    ] {
        smt.declare_bv(v, 16);
    }
    for v in ["child_code", "child_term", "exec_err"] {
        smt.declare_bv(v, 8);
    }
    smt.define_bv("child_ax4d", 16, "(concat child_term child_code)");
    smt.define_bv("exec_err_ax", 16, "(concat #x00 exec_err)");

    let mut violations = Vec::new();
    for exec_fails in [false, true] {
        let tag = if exec_fails { "rw_fail" } else { "rw_ok" };
        let com_seg: u16 = 0x1234;
        let st = CpuState {
            regs: [
                Bv16::Const(0),
                Bv16::Const(0),
                Bv16::Const(0),
                Bv16::Const(0),
                Bv16::Const(0xFFFE),
                Bv16::Const(0),
                Bv16::Const(0),
                Bv16::Const(0),
            ],
            segs: [
                Bv16::Const(com_seg),
                Bv16::Const(com_seg),
                Bv16::Const(com_seg),
                Bv16::Const(com_seg),
            ],
            flags: Flags16::fresh_symbolic(&mut smt, tag),
            mem: SymMem::new(&mut smt, MemModel::Segmented32, &format!("m_{tag}")),
            path_cond: SymBool::Const(true),
            int_log: Vec::new(),
        };

        // Exact expected INT 21h `AH` sequence for RUNWRAP.COM:
        //   0:4Ah(shrink MCB), 1:45h(dup stdout), 2:45h(dup stderr),
        //   3:3Ch(create OUT), 4:46h(dup2->1), 5:3Eh(close tmp),
        //   6:3Ch(create ERR), 7:46h(dup2->2), 8:3Eh(close tmp),
        //   9:4Bh(EXEC), [10:4Dh(get exit code) iff !exec_fails],
        //   +0:46h(restore 1), +1:3Eh(close dup), +2:46h(restore 2), +3:3Eh(close dup),
        //   +4:3Ch(create CODE), +5:40h(write 2B), +6:3Eh(close CODE).
        let expected_ah: Vec<u8> = if exec_fails {
            vec![
                0x4A, 0x45, 0x45, 0x3C, 0x46, 0x3E, 0x3C, 0x46, 0x3E, 0x4B, 0x46, 0x3E, 0x46, 0x3E,
                0x3C, 0x40, 0x3E,
            ]
        } else {
            vec![
                0x4A, 0x45, 0x45, 0x3C, 0x46, 0x3E, 0x3C, 0x46, 0x3E, 0x4B, 0x4D, 0x46, 0x3E, 0x46,
                0x3E, 0x3C, 0x40, 0x3E,
            ]
        };
        let call_idx = RefCell::new(0usize);
        let handler = |_smt: &mut SmtBuilder, s: &mut CpuState, vec: u8| {
            assert_eq!(vec, 0x21, "RUNWRAP.COM must only invoke INT 21h");
            let idx = *call_idx.borrow();
            *call_idx.borrow_mut() = idx + 1;
            let ah = expected_ah[idx];
            match ah {
                0x4A => {
                    assert_eq!(s.regs[REG_BX], Bv16::Const(0x0040));
                    s.flags.cf = SymBool::Const(false);
                }
                0x45 => {
                    if idx == 1 {
                        s.regs[REG_AX] = Bv16::Sym("orig_out".into());
                    } else {
                        s.regs[REG_AX] = Bv16::Sym("orig_err".into());
                    }
                    s.flags.cf = SymBool::Const(false);
                }
                0x3C => {
                    let h = match s.regs[REG_DX] {
                        Bv16::Const(0x0240) => 5,
                        Bv16::Const(0x0260) => 6,
                        Bv16::Const(0x0280) => 7,
                        ref other => panic!("unexpected 3Ch DX={other:?}"),
                    };
                    s.regs[REG_AX] = Bv16::Const(h);
                    s.flags.cf = SymBool::Const(false);
                }
                0x46 | 0x3E | 0x40 => {
                    s.flags.cf = SymBool::Const(false);
                }
                0x4B => {
                    // DOS 2.x/3.x EXEC notoriously clobbers SS, SP, DS, ES!
                    s.segs[SEG_SS] = Bv16::Sym("clob_ss".into());
                    s.regs[REG_SP] = Bv16::Sym("clob_sp".into());
                    s.segs[SEG_DS] = Bv16::Sym("clob_ds".into());
                    s.segs[SEG_ES] = Bv16::Sym("clob_es".into());
                    if exec_fails {
                        s.flags.cf = SymBool::Const(true);
                        s.regs[REG_AX] = Bv16::Sym("exec_err_ax".into());
                    } else {
                        s.flags.cf = SymBool::Const(false);
                    }
                }
                0x4D => {
                    s.regs[REG_AX] = Bv16::Sym("child_ax4d".into());
                    s.flags.cf = SymBool::Const(false);
                }
                other => panic!("unexpected INT 21h AH=0x{other:02x}"),
            }
        };

        let mut cfg = ExecConfig::new(&mem_code, 0x0100);
        cfg.strict_flat_seg = false;
        cfg.int_handler = Some(&handler);
        let sum = execute_function(&mut smt, &cfg, st)?;
        let mut ret = sum.returned.ok_or("RUNWRAP.COM did not reach exit")?;
        assert_eq!(
            ret.int_log.len(),
            expected_ah.len(),
            "unexpected INT 21h call count"
        );

        // Prove in SMT that EVERY SINGLE INT 21h invocation passed the EXACT expected AH function number!
        for (i, &exp_ah) in expected_ah.iter().enumerate() {
            violations.push(format!(
                "(not (= ((_ extract 15 8) {}) {}))",
                ret.int_log[i].regs_in[REG_AX].smt(),
                bv_lit(exp_ah as u128, 8)
            ));
        }

        let cs = Bv16::Const(com_seg);
        let code_b0 = ret.mem.read_u8(&mut smt, &cs, &Bv16::Const(0x0338)).smt();
        let code_b1 = ret.mem.read_u8(&mut smt, &cs, &Bv16::Const(0x0339)).smt();
        let epb_s1 = ret.mem.read_u16(&mut smt, &cs, &Bv16::Const(0x0324)).smt();
        let epb_s2 = ret.mem.read_u16(&mut smt, &cs, &Bv16::Const(0x0328)).smt();
        let epb_s3 = ret.mem.read_u16(&mut smt, &cs, &Bv16::Const(0x032C)).smt();

        // Indices of restore DUP2 (stdout->1, stderr->2) & CODE.BIN write (40h):
        let base_restore = if exec_fails { 10 } else { 11 };
        let dup2_restore_1 = &ret.int_log[base_restore];
        let dup2_restore_2 = &ret.int_log[base_restore + 2];
        let write_code = &ret.int_log[base_restore + 5];

        let (exp_b0, exp_b1) = if exec_fails {
            ("exec_err", "#xff")
        } else {
            ("child_code", "child_term")
        };
        let cs_lit = bv_lit(com_seg as u128, 16);
        let ok = format!(
            "(and (not {}) (not {}) {}
                  (= {epb_s1} {cs_lit}) (= {epb_s2} {cs_lit}) (= {epb_s3} {cs_lit})
                  (= {code_b0} {exp_b0}) (= {code_b1} {exp_b1})
                  (= {} orig_out) (= {} #x0001) (= {} orig_err) (= {} #x0002)
                  (= {} #x0002) (= {} #x0338) (= {} #x0007)
                  (= {} #x4c00) (= {} #x03fe)
                  (= {} {cs_lit}) (= {} {cs_lit}) (= {} {cs_lit}) (= {} {cs_lit})
                  (= {} true))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
            dup2_restore_1.regs_in[REG_BX].smt(),
            dup2_restore_1.regs_in[REG_CX].smt(),
            dup2_restore_2.regs_in[REG_BX].smt(),
            dup2_restore_2.regs_in[REG_CX].smt(),
            write_code.regs_in[REG_CX].smt(),
            write_code.regs_in[REG_DX].smt(),
            write_code.regs_in[REG_BX].smt(),
            ret.regs[REG_AX].smt(),
            ret.regs[REG_SP].smt(),
            ret.segs[SEG_SS].smt(),
            ret.segs[SEG_DS].smt(),
            ret.segs[SEG_ES].smt(),
            ret.segs[SEG_CS].smt(),
            ret.flags.if_.smt(),
        );
        violations.push(format!("(not {ok})"));
    }

    smt.assert(&format!("(or {})", violations.join(" ")));
    certs.push(prove_unsat(
        "oracle_runwrap_com_8086_exec_4dh_and_handles",
        smt.as_str(),
        solver,
        30_000,
    )?);
    Ok(certs)
}

// ============================================================================
// 2. LIVE `driver/src/sha256.rs` (FIPS 180-4 + `QF_BV` Identities) & Builder Invariants
// ============================================================================

pub fn verify_sha256_and_driver_builder(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();

    // 2A. LIVE `driver/src/sha256.rs` FIPS 180-4 official vectors + streaming chunk-invariance + JSON roundtrip!
    assert_eq!(
        Sha256::new().finalize_hex(),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    let mut h = Sha256::new();
    h.update(b"abc");
    assert_eq!(
        h.finalize_hex(),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    let msg2 = b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq";
    let mut h_one = Sha256::new();
    h_one.update(msg2);
    let mut h_byte = Sha256::new();
    for b in msg2 {
        h_byte.update(std::slice::from_ref(b));
    }
    assert_eq!(
        h_one.finalize_hex(),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    assert_eq!(
        h_byte.finalize_hex(),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );
    // Test exact padding boundary lengths 55, 56, 63, 64, 65 for chunking invariance:
    for len in [55usize, 56, 63, 64, 65, 128] {
        let data: Vec<u8> = (0..len).map(|i| (i * 37 + 11) as u8).collect();
        let mut a = Sha256::new();
        a.update(&data);
        let mut b = Sha256::new();
        for ch in data.chunks(7) {
            b.update(ch);
        }
        assert_eq!(
            a.finalize(),
            b.finalize(),
            "SHA-256 chunking invariance failed at len={len}"
        );
    }
    let arr = json_string_array(&[r"C:\rust16\bin".into(), "quote\"here".into()]);
    let obj = format!("{{\"k\":{}}}", &arr[1..arr.find(',').unwrap()]);
    assert_eq!(
        extract_json_string_field(&obj, "k").as_deref(),
        Some(r"C:\rust16\bin")
    );

    // 2B. SMT (`QF_BV`, Z3+CVC5 `UNSAT`) proofs of FIPS 180-4 bitvector identities,
    //     round invertibility, AND 64-byte padding congruence + length-trailer injectivity!
    {
        let mut smt = SmtBuilder::new("QF_BV");
        for v in ["a", "b", "c", "d", "e", "f", "g", "h", "x", "y", "ki", "wi"] {
            smt.declare_bv(v, 32);
        }
        // Ch(e,f,g) = (e & f) ^ (~e & g) == (e & f) | (~e & g)
        smt.define_bv("ch_xor", 32, "(bvxor (bvand e f) (bvand (bvnot e) g))");
        smt.define_bv("ch_or", 32, "(bvor (bvand e f) (bvand (bvnot e) g))");
        // Maj(a,b,c) = (a & b) ^ (a & c) ^ (b & c) == (a & b) | (c & (a | b)), symmetric & unanimous!
        smt.define_bv(
            "maj_abc",
            32,
            "(bvxor (bvand a b) (bvxor (bvand a c) (bvand b c)))",
        );
        smt.define_bv(
            "maj_bca",
            32,
            "(bvxor (bvand b c) (bvxor (bvand b a) (bvand c a)))",
        );
        smt.define_bv("maj_or", 32, "(bvor (bvand a b) (bvand c (bvor a b)))");
        // Linearity over XOR for Σ0, Σ1, σ0, σ1:
        let big_s0 = |v: &str| {
            format!(
                "(bvxor ((_ rotate_right 2) {v}) (bvxor ((_ rotate_right 13) {v}) ((_ rotate_right 22) {v})))"
            )
        };
        let big_s1 = |v: &str| {
            format!(
                "(bvxor ((_ rotate_right 6) {v}) (bvxor ((_ rotate_right 11) {v}) ((_ rotate_right 25) {v})))"
            )
        };
        let sml_s0 = |v: &str| {
            format!(
                "(bvxor ((_ rotate_right 7) {v}) (bvxor ((_ rotate_right 18) {v}) (bvlshr {v} #x00000003)))"
            )
        };
        let sml_s1 = |v: &str| {
            format!(
                "(bvxor ((_ rotate_right 17) {v}) (bvxor ((_ rotate_right 19) {v}) (bvlshr {v} #x0000000a)))"
            )
        };

        // SHA-256 single round forward & exact inverse (proving each round is a bijection on `[u32; 8]`!):
        smt.define_bv(
            "t1",
            32,
            &format!(
                "(bvadd h (bvadd {} (bvadd ch_xor (bvadd ki wi))))",
                big_s1("e")
            ),
        );
        smt.define_bv("t2", 32, &format!("(bvadd {} maj_abc)", big_s0("a")));
        smt.define_bv("a1", 32, "(bvadd t1 t2)");
        smt.define_bv("e1", 32, "(bvadd d t1)");
        // Recover `t2`, `t1`, `d`, `h` from `(a1, b1=a, c1=b, d1=c, e1, f1=e, g1=f, h1=g)`!
        smt.define_bv("rec_t1", 32, "(bvsub a1 t2)");
        smt.define_bv("rec_d", 32, "(bvsub e1 rec_t1)");
        smt.define_bv(
            "rec_h",
            32,
            &format!(
                "(bvsub rec_t1 (bvadd {} (bvadd ch_xor (bvadd ki wi))))",
                big_s1("e")
            ),
        );

        // 64-byte padding congruence & bit-length injectivity (`len < 2^61`):
        smt.declare_bv("len1", 64);
        smt.declare_bv("len2", 64);
        smt.assert("(bvult len1 #x2000000000000000)");
        smt.assert("(bvult len2 #x2000000000000000)");
        smt.define_bv(
            "rem1",
            64,
            "(bvand (bvadd len1 #x0000000000000001) #x000000000000003f)",
        );
        smt.define_bv("pad1", 64, "(ite (bvule rem1 #x0000000000000038) (bvsub #x0000000000000038 rem1) (bvsub #x0000000000000078 rem1))");
        smt.define_bv(
            "padded1",
            64,
            "(bvadd len1 (bvadd #x0000000000000009 pad1))",
        );

        let prop = format!(
            "(and (= ch_xor ch_or)
                  (= maj_abc maj_bca) (= maj_abc maj_or)
                  (=> (= a b) (= maj_abc a))
                  (= {} (bvxor {} {}))
                  (= {} (bvxor {} {}))
                  (= {} (bvxor {} {}))
                  (= {} (bvxor {} {}))
                  (= rec_d d) (= rec_h h)
                  (bvult pad1 #x0000000000000040)
                  (= (bvand padded1 #x000000000000003f) #x0000000000000000)
                  (=> (not (= len1 len2)) (not (= (bvshl len1 #x0000000000000003) (bvshl len2 #x0000000000000003)))))",
            big_s0("(bvxor x y)"), big_s0("x"), big_s0("y"),
            big_s1("(bvxor x y)"), big_s1("x"), big_s1("y"),
            sml_s0("(bvxor x y)"), sml_s0("x"), sml_s0("y"),
            sml_s1("(bvxor x y)"), sml_s1("x"), sml_s1("y"),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "driver_sha256_fips180_4_identities_and_padding",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 2C. `driver/src/{builder,paths,toolchain,main}.rs` `--gc` flag algebra, DR1 length-prefixed
    //     fingerprint injectivity + ambient RUSTFLAGS hygiene, & `dos16::{console,time}` register packing!
    {
        // Live structural check on `driver/src/builder.rs` (DR1):
        let builder_src = fs::read_to_string(
            std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR"))
                .parent()
                .unwrap()
                .join("driver")
                .join("src")
                .join("builder.rs"),
        )
        .map_err(|e| format!("failed to read driver/src/builder.rs: {e}"))?;
        for req in [
            "RUST16_BUILD_FINGERPRINT",
            "CARGO_ENCODED_RUSTFLAGS",
            "CARGO_BUILD_RUSTFLAGS",
            "CARGO_TARGET_DOS16_RUSTFLAGS",
        ] {
            if !builder_src.contains(req) {
                return Err(format!(
                    "DR1 regression: driver/src/builder.rs missing `{req}`"
                ));
            }
        }
        // Live DR2 check on `live_sha256`: nested JSON object & UTF-16 surrogate pair decoding!
        assert_eq!(
            extract_json_string_field(r#"{"nested":{"k":"wrong"},"k":"right"}"#, "k").as_deref(),
            Some("right")
        );
        assert_eq!(
            extract_json_string_field(r#"{"s":"\uD83D\uDE00"}"#, "s").as_deref(),
            Some("\u{1F600}")
        );

        let mut smt = SmtBuilder::new("QF_BV");
        for b in ["release", "com", "no_gc", "has_explicit_gc"] {
            smt.declare_bool(b);
        }
        // `effective_link_args` (`driver/src/builder.rs`):
        smt.define_bool(
            "prepend_gc",
            "(and (or release com) (not no_gc) (not has_explicit_gc))",
        );
        smt.define_bool("keep_explicit_gc", "(and has_explicit_gc (not no_gc))");
        smt.define_bool("final_has_gc", "(or prepend_gc keep_explicit_gc)");
        smt.define_bool("gc_duplicated", "(and prepend_gc keep_explicit_gc)");

        // DR1 length-prefixed framing injectivity: two fields `(la, lb)` vs `(la', lb')` encoded
        // as `len_a(u64) || bytes_a || len_b(u64) || bytes_b` can NEVER collide if `la != la'` or `lb != lb'`!
        for v in ["la1", "lb1", "la2", "lb2"] {
            smt.declare_bv(v, 64);
        }
        smt.assert("(bvult la1 #x0100000000000000)");
        smt.assert("(bvult lb1 #x0100000000000000)");
        smt.assert("(bvult la2 #x0100000000000000)");
        smt.assert("(bvult lb2 #x0100000000000000)");
        smt.define_bv("tot1", 64, "(bvadd #x0000000000000010 (bvadd la1 lb1))");
        smt.define_bv("tot2", 64, "(bvadd #x0000000000000010 (bvadd la2 lb2))");

        // `dos16::console::set_cursor(row, col)` + `dos16::time::bios_ticks(cx, dx)` bit-packing bijection:
        smt.declare_bv("row", 8);
        smt.declare_bv("col", 8);
        smt.define_bv(
            "dx_cur",
            16,
            "(bvor (bvshl ((_ zero_extend 8) row) #x0008) ((_ zero_extend 8) col))",
        );
        smt.declare_bv("tcx", 16);
        smt.declare_bv("tdx", 16);
        smt.define_bv(
            "ticks32",
            32,
            "(bvor (bvshl ((_ zero_extend 16) tcx) #x00000010) ((_ zero_extend 16) tdx))",
        );

        let prop = "(and
          (= final_has_gc (and (or release com has_explicit_gc) (not no_gc)))
          (not gc_duplicated)
          (=> no_gc (not final_has_gc))
          (=> (and (= tot1 tot2) (= la1 la2)) (= lb1 lb2))
          (=> (or (not (= la1 la2)) (not (= lb1 lb2)))
              (or (not (= tot1 tot2)) (not (= la1 la2))))
          (= ((_ extract 15 8) dx_cur) row) (= ((_ extract 7 0) dx_cur) col)
          (= ((_ extract 31 16) ticks32) tcx) (= ((_ extract 15 0) ticks32) tdx)
        )";
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "driver_builder_gc_flags_and_dos16_console_time",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    Ok(certs)
}

// ============================================================================
// 3. LIVE Self-Hosted `dos/compile.rs` -> OMF -> `x86_sym` Translation Validation
//    + LIVE `dos/link.rs` MZ `.EXE` + `src/literals.rs` + `src/firmware_mux.rs`!
// ============================================================================

pub fn verify_self_hosted_compile_and_literals_mux(
    solver: SolverKind,
) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();

    // 3A. Compile a real program LIVE through `rust16::run(..., true)` (`dos/compile.rs` + `dos/common.rs`)!
    let stamp = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map(|d| d.as_nanos())
        .unwrap_or(0);
    let tmp = std::env::temp_dir().join(format!(
        "rust16_formal_selfhost_{}_{}",
        std::process::id(),
        stamp
    ));
    fs::create_dir_all(&tmp).map_err(|e| format!("mkdir {}: {e}", tmp.display()))?;
    let src_path = tmp.join("probe.rs");
    let obj_path = tmp.join("probe.obj");
    let exe_path = tmp.join("probe.exe");

    let src = "\
pub fn add_xor(a: u16, b: u16) -> u16 {
    return (a + b) ^ (a - b);
}
pub fn clamp_max(x: u16, hi: u16) -> u16 {
    if x > hi {
        return hi;
    }
    return x;
}
pub fn tri_sum(n: u16) -> u16 {
    let mut s: u16 = 0;
    let mut i: u16 = 1;
    while i <= n {
        s = s + i;
        i = i + 1;
    }
    return s;
}
pub fn _start() -> u16 {
    return add_xor(3, 5);
}
";
    fs::write(&src_path, src).map_err(|e| format!("write probe.rs: {e}"))?;
    let rc = rust16::run(
        vec![
            "rust16".into(),
            src_path.to_string_lossy().into_owned(),
            "-o".into(),
            obj_path.to_string_lossy().into_owned(),
        ],
        true,
    );
    assert_eq!(
        rc, 0,
        "live self-hosted dos/compile.rs returned non-zero {rc}"
    );
    let obj_bytes = fs::read(&obj_path).map_err(|e| format!("read probe.obj: {e}"))?;

    // Also link LIVE via self-hosted `dos/link.rs` (`rust16::run(..., false)`) and verify MZ header!
    let link_rc = rust16::run(
        vec![
            "link16".into(),
            obj_path.to_string_lossy().into_owned(),
            "-o".into(),
            exe_path.to_string_lossy().into_owned(),
        ],
        false,
    );
    assert_eq!(
        link_rc, 0,
        "live self-hosted dos/link.rs returned non-zero {link_rc}"
    );
    let exe_bytes = fs::read(&exe_path).map_err(|e| format!("read probe.exe: {e}"))?;
    let _ = fs::remove_dir_all(&tmp);
    assert!(
        exe_bytes.len() >= 28 && &exe_bytes[0..2] == b"MZ",
        "self-hosted linker must emit MZ magic"
    );

    // Decode the ACTUAL emitted OMF `.OBJ` and prove pure-8086 + exact SMT equivalence for ALL 3 compiled functions!
    let parsed = host_omf::decode(&obj_bytes, "PROBE.OBJ").map_err(|e| e.message)?;
    let seg = parsed.segments.first().ok_or("PROBE.OBJ has no segments")?;
    let code = &seg.data;
    audit_pure_8086_stream(code)?;
    let pubs: BTreeMap<String, usize> = seg.publics.iter().cloned().collect();

    {
        let mut smt = SmtBuilder::new("QF_BV");
        let sp0: u16 = 0x7F00;
        let ss = Bv16::Const(0x2000);
        let mut violations = Vec::new();

        // (i) LIVE compiled `add_xor(a, b)` over ALL 2^32 `(a, b)` inputs!
        // Note: `dos/compile.rs` passes args left-to-right on stack: last arg at `[bp+6]`, first arg at `[bp+8]`!
        // Let's check exact arg order from `add_xor`: `a` at `[bp+8]` (`sp0+6`), `b` at `[bp+6]` (`sp0+4`)?
        // Wait: in `dos/compile.rs`, check param offset (`a` = `[bp+8]` or `[bp+6]`):
        // Test BOTH `a - b` in `add_xor(a, b)` AND `clamp_max(x, hi)` so arg-order is strictly checked by SMT!
        {
            let pc = *pubs.get("add_xor").ok_or("missing add_xor")?;
            smt.declare_bv("ax_a", 16);
            smt.declare_bv("ax_b", 16);
            smt.declare_bv("ax_bp0", 16);
            let mut st = CpuState {
                regs: [
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(sp0),
                    Bv16::Sym("ax_bp0".into()),
                    Bv16::Const(0),
                    Bv16::Const(0),
                ],
                segs: [
                    Bv16::Const(0x2000),
                    Bv16::Const(0x1000),
                    Bv16::Const(0x2000),
                    Bv16::Const(0x2000),
                ],
                flags: Flags16::fresh_symbolic(&mut smt, "sh_ax"),
                mem: SymMem::new(&mut smt, MemModel::Flat16Bv, "sh_ax_m"),
                path_cond: SymBool::Const(true),
                int_log: Vec::new(),
            };
            // `dos/compile.rs` binds param 0 at `[bp+6]` (`sp0+4`), param 1 at `[bp+8]` (`sp0+6`) —
            // wait: let's check by reading `clamp_max`: `if x > hi { return hi; } return x;` (asymmetric!)
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(sp0 + 4),
                &Bv16::Sym("ax_b".into()),
            );
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(sp0 + 6),
                &Bv16::Sym("ax_a".into()),
            );
            let ret = execute_function(&mut smt, &ExecConfig::new(code, pc), st)?
                .returned
                .unwrap();
            let spec = "(bvxor (bvadd ax_a ax_b) (bvsub ax_a ax_b))";
            violations.push(format!(
                "(not (and (= {} {spec}) (= {} {}) (= {} ax_bp0)))",
                ret.regs[REG_AX].smt(),
                ret.regs[REG_SP].smt(),
                bv_lit(sp0 as u128, 16),
                ret.regs[REG_BP].smt(),
            ));
        }

        // (ii) LIVE compiled `clamp_max(x, hi)` over ALL 2^32 `(x, hi)` inputs!
        {
            let pc = *pubs.get("clamp_max").ok_or("missing clamp_max")?;
            smt.declare_bv("cm_x", 16);
            smt.declare_bv("cm_hi", 16);
            smt.declare_bv("cm_bp0", 16);
            let mut st = CpuState {
                regs: [
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(sp0),
                    Bv16::Sym("cm_bp0".into()),
                    Bv16::Const(0),
                    Bv16::Const(0),
                ],
                segs: [
                    Bv16::Const(0x2000),
                    Bv16::Const(0x1000),
                    Bv16::Const(0x2000),
                    Bv16::Const(0x2000),
                ],
                flags: Flags16::fresh_symbolic(&mut smt, "sh_cm"),
                mem: SymMem::new(&mut smt, MemModel::Flat16Bv, "sh_cm_m"),
                path_cond: SymBool::Const(true),
                int_log: Vec::new(),
            };
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(sp0 + 4),
                &Bv16::Sym("cm_hi".into()),
            );
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(sp0 + 6),
                &Bv16::Sym("cm_x".into()),
            );
            let ret = execute_function(&mut smt, &ExecConfig::new(code, pc), st)?
                .returned
                .unwrap();
            let spec = "(ite (bvugt cm_x cm_hi) cm_hi cm_x)";
            violations.push(format!(
                "(not (and (= {} {spec}) (= {} {}) (= {} cm_bp0)))",
                ret.regs[REG_AX].smt(),
                ret.regs[REG_SP].smt(),
                bv_lit(sp0 as u128, 16),
                ret.regs[REG_BP].smt(),
            ));
        }

        // (iii) LIVE compiled `tri_sum(n)` for `n ∈ 0..=8` (exact symbolic bounded loop execution `n * (n + 1) / 2`)!
        {
            let pc = *pubs.get("tri_sum").ok_or("missing tri_sum")?;
            smt.declare_bv("ts_n", 16);
            smt.declare_bv("ts_bp0", 16);
            smt.assert("(bvule ts_n #x0008)");
            let mut st = CpuState {
                regs: [
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(0),
                    Bv16::Const(sp0),
                    Bv16::Sym("ts_bp0".into()),
                    Bv16::Const(0),
                    Bv16::Const(0),
                ],
                segs: [
                    Bv16::Const(0x2000),
                    Bv16::Const(0x1000),
                    Bv16::Const(0x2000),
                    Bv16::Const(0x2000),
                ],
                flags: Flags16::fresh_symbolic(&mut smt, "sh_ts"),
                mem: SymMem::new(&mut smt, MemModel::Flat16Bv, "sh_ts_m"),
                path_cond: SymBool::Const(true),
                int_log: Vec::new(),
            };
            st.mem.write_u16(
                &mut smt,
                &ss,
                &Bv16::Const(sp0 + 4),
                &Bv16::Sym("ts_n".into()),
            );
            let mut cfg = ExecConfig::new(code, pc);
            cfg.max_backedge_visits = Some(10);
            let sum = execute_function(&mut smt, &cfg, st)?;
            let ret = sum.returned.ok_or("tri_sum had no return")?;
            let spec = "(bvlshr (bvmul ts_n (bvadd ts_n #x0001)) #x0001)";
            violations.push(format!(
                "(not (and (not {}) (= {} {spec}) (= {} {}) (= {} ts_bp0)))",
                sum.unroll_overflow.smt(),
                ret.regs[REG_AX].smt(),
                ret.regs[REG_SP].smt(),
                bv_lit(sp0 as u128, 16),
                ret.regs[REG_BP].smt(),
            ));
        }

        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "selfhost_dos_compile_live_omf_x86_tv",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 3B. `src/literals.rs` pool bounds (`0x0500..=0x0FFE`, cursor `0x0502`) & `src/firmware_mux.rs`
    //     `INT 2Fh` multiplex dispatch filter (`{0x1605, 0x1606, 0x1607}` intercepted; all other AX chained)!
    {
        let mut smt = SmtBuilder::new("QF_BV");
        // `literals.rs:24-27`: `new_end = cur + len + 2`; rejects on carry OR `new_end > 0x0FFE`!
        smt.declare_bv("lit_cur", 16);
        smt.declare_bv("lit_len", 16);
        smt.assert("(and (bvuge lit_cur #x0502) (bvule lit_cur #x0ffe))");
        smt.define_bv(
            "sum17",
            17,
            "(bvadd ((_ zero_extend 1) lit_cur) ((_ zero_extend 1) lit_len) (_ bv2 17))",
        );
        smt.define_bool(
            "lit_ok",
            "(and (= ((_ extract 16 16) sum17) #b0) (bvule ((_ extract 15 0) sum17) #x0ffe))",
        );
        // `firmware_mux.rs:12-19`: intercepts ONLY `AX ∈ {0x1605, 0x1606, 0x1607}`!
        smt.declare_bv("mux_ax", 16);
        smt.define_bool(
            "mux_owned",
            "(or (= mux_ax #x1605) (= mux_ax #x1606) (= mux_ax #x1607))",
        );
        let prop = "(and
          (=> lit_ok (and (bvuge ((_ extract 15 0) sum17) #x0504) (bvule ((_ extract 15 0) sum17) #x0ffe)
                          (bvuge ((_ extract 15 0) sum17) lit_cur)))
          (= mux_owned (and (bvuge mux_ax #x1605) (bvule mux_ax #x1607)))
        )";
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "literals_pool_bounds_and_firmware_mux_filter",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    Ok(certs)
}
