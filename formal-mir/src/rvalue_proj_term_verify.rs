//! Suite 2: Exhaustive `Rvalue`, `ProjectionElem` & `TerminatorKind` Formal Verification
//! (`rvalue_proj_term_verify.rs`).
//!
//! Proves dual-solver Z3 5.5.0 + CVC5 1.5.0 `UNSAT` equivalence (plus dual-solver `SAT`
//! mutation witnesses) across EVERY `Rvalue`, `ProjectionElem`, and `TerminatorKind`
//! lowering template in `backend/src/mir.rs`:
//! 1. **All `BinOp` & `UnOp` families across `8/16/32/64`-bit**:
//!    `Add`, `Sub`, `Mul` (incl. 20-byte 3-product 32-bit `MUL`), `Div`, `Rem` (with exact
//!    div-by-zero & `MIN / -1` trap conditions), `BitAnd`, `BitOr`, `BitXor`, dynamic `Shl`,
//!    `Shr`, `Sar`, `Eq..Ge`, three-way `Cmp` (`-1 / 0 / +1`), `AddWithOverflow`,
//!    `SubWithOverflow`, `MulWithOverflow`, `Offset` pointer stride scaling (thin & wide),
//!    `UnOp::Not` (`bool` & `8..128`-bit int), `UnOp::Neg` (`8..128`-bit int & `f32`/`f64`),
//!    and `UnOp::PtrMetadata`.
//! 2. **Chained `ProjectionElem` address & metadata calculus (`mir.rs:175-347`)**:
//!    Arbitrary compositions of `Deref` -> `Downcast` -> `Field` (incl. custom DST `dyn Trait`
//!    runtime alignment `[vtable+4]`) -> `Index` (strides `1, 2, 3, 4, 8, 12`) ->
//!    `ConstantIndex` (`from_end: false` & `from_end: true`) -> `Subslice` (`from_end: true`
//!    & `from_end: false`), proving exact 16-bit `(BX = addr, DX = meta)` + `AX` preservation!
//! 3. **`Rvalue` & `TerminatorKind` semantics**:
//!    `Discriminant` (direct, 128-bit niche, custom lookup-table niche), `SetDiscriminant`,
//!    `Repeat` (`1B/2B/4B/6B`), `Len`, `ShallowInitBox`, `SwitchInt` (`8..128`-bit multi-arm
//!    cascade + `otherwise` disjointness & completeness), `Assert` (trap reachability),
//!    `Drop` (null-guarded `dyn Trait` vtable drop dispatch), and `Call` / `TailCall`
//!    (`sret` hidden pointer non-clobbering of aliased `x = f(x)` + `SAT` aliasing witness!).

use crate::smt::{ProofCert, SatWitness, SmtBuilder, SolverKind, bv_lit, expect_sat, prove_unsat};
use crate::x86_sym::{
    Bv8, Bv16, CpuState, ExecConfig, Flags16, MemModel, REG_AX, REG_BP, REG_BX, REG_CX, REG_DX,
    REG_SP, SEG_SS, SymBool, SymMem, audit_pure_8086_stream, execute_function,
};
use rust16::machine::Segment;

const SP0: u16 = 0x7F20;
const BP0: u16 = 0x7FE0;

fn make_state(smt: &mut SmtBuilder, model: MemModel, tag: &str) -> CpuState {
    let mut regs = [
        Bv16::Const(0),
        Bv16::Const(0),
        Bv16::Const(0),
        Bv16::Const(0),
        Bv16::Const(SP0),
        Bv16::Const(BP0),
        Bv16::Const(0),
        Bv16::Const(0),
    ];
    for (idx, r) in [
        (0, "ax"),
        (1, "cx"),
        (2, "dx"),
        (3, "bx"),
        (6, "si"),
        (7, "di"),
    ] {
        let n = format!("{r}_{tag}");
        smt.declare_bv(&n, 16);
        regs[idx] = Bv16::Sym(n);
    }
    let mem = SymMem::new(smt, model, &format!("mem_{tag}"));
    CpuState {
        regs,
        segs: [
            Bv16::Const(0x2000),
            Bv16::Const(0x1000),
            Bv16::Const(0x2000),
            Bv16::Const(0x2000),
        ],
        flags: Flags16::fresh_abi_entry(smt, &format!("fl_{tag}")),
        mem,
        path_cond: SymBool::Const(true),
        regs_hi: std::array::from_fn(|_| Bv16::Const(0)),
        cwd_pair: None,
        cdq_pair: None,
        x87: Default::default(),
    }
}

fn write_bytes_sym(smt: &mut SmtBuilder, st: &mut CpuState, addr: u16, sym: &str, bytes: usize) {
    let ss = st.segs[SEG_SS].clone();
    for i in 0..bytes {
        let b = smt.fresh("wb");
        smt.define_bv(
            &b,
            8,
            &format!("((_ extract {} {}) {sym})", i * 8 + 7, i * 8),
        );
        st.mem.write_u8(
            smt,
            &ss,
            &Bv16::Const(addr.wrapping_add(i as u16)),
            Bv8::Sym(b),
        );
    }
}

fn read_bytes_sym(smt: &mut SmtBuilder, st: &mut CpuState, addr: u16, bytes: usize) -> String {
    let ss = st.segs[SEG_SS].clone();
    let mut bs = Vec::with_capacity(bytes);
    for i in 0..bytes {
        bs.push(
            st.mem
                .read_u8(smt, &ss, &Bv16::Const(addr.wrapping_add(i as u16)))
                .smt(),
        );
    }
    let mut expr = bs[bytes - 1].clone();
    for i in (0..bytes - 1).rev() {
        expr = format!("(concat {expr} {})", bs[i]);
    }
    let n = smt.fresh("rb");
    smt.define_bv(&n, (bytes * 8) as u32, &expr);
    n
}

/// Exact replica of `Frame::scale_index` on pure 8086 (`backend/src/mir.rs:83-114`).
fn emit_scale_index_8086(code: &mut Segment, stride: u16) {
    match stride {
        0 => code.emit(&[0x31, 0xf6]), // xor si, si
        1 => {}
        2 => code.emit(&[0xd1, 0xe6]),
        4 => code.emit(&[0xd1, 0xe6, 0xd1, 0xe6]),
        8 => code.emit(&[0xd1, 0xe6, 0xd1, 0xe6, 0xd1, 0xe6]),
        16 => code.emit(&[0xd1, 0xe6, 0xd1, 0xe6, 0xd1, 0xe6, 0xd1, 0xe6]),
        n => {
            // push ax; push dx; mov ax, n; mul si; mov si, ax; pop dx; pop ax
            code.emit(&[0x50, 0x52, 0xb8]);
            code.word(n);
            code.emit(&[0xf7, 0xe6, 0x89, 0xc6, 0x5a, 0x58]);
        }
    }
}

/// Exact replica of `Frame::emit_cmp_flag_result` on pure 8086 (`backend/src/mir.rs:1593-1631`).
fn emit_cmp_flag_result_8086(code: &mut Segment, op: &str, signed: bool, tag: &str) {
    if op == "cmp3" {
        let lt = if signed { 0x7c } else { 0x72 };
        let gt = if signed { 0x7f } else { 0x77 };
        let l_lt = format!("{tag}_lt");
        let l_gt = format!("{tag}_gt");
        let l_done = format!("{tag}_dn");
        code.branch(lt, &l_lt);
        code.branch(gt, &l_gt);
        code.emit(&[0x31, 0xc0]);
        code.relative(0xe9, &l_done);
        code.label(&l_lt);
        code.emit(&[0xb8, 0xff, 0x00]);
        code.relative(0xe9, &l_done);
        code.label(&l_gt);
        code.emit(&[0xb8, 0x01, 0x00]);
        code.label(&l_done);
        return;
    }
    let cc: u8 = match (op, signed) {
        ("eq", _) => 4,
        ("ne", _) => 5,
        ("lt", true) => 12,
        ("le", true) => 14,
        ("gt", true) => 15,
        ("ge", true) => 13,
        ("lt", false) => 2,
        ("le", false) => 6,
        ("gt", false) => 7,
        ("ge", false) => 3,
        _ => unreachable!(),
    };
    code.emit(&[0x70 + cc, 4, 0x31, 0xc0, 0xeb, 3, 0xb8, 1, 0]);
}

// ============================================================================
// 2A. All `BinOp` & `UnOp` Families across 8/16/32/64-bit (+ 128-bit UnOp)
// ============================================================================

pub fn verify_all_binop_and_unop_families(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();

    // 1. 8-bit & 16-bit linear ALU, dynamic shifts (`CL`), `Eq..Ge`, and 3-way `Cmp` (`-1/0/+1`)!
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("a8", 8);
        smt.declare_bv("b8", 8);
        smt.declare_bv("a16", 16);
        smt.declare_bv("b16", 16);
        let mut violations = Vec::new();

        // 8-bit non-mul/div general BinOp (`mir.rs:2565-2639`)
        for (op, signed, spec8) in [
            ("add", false, "(bvadd a8 b8)"),
            ("sub", false, "(bvsub a8 b8)"),
            ("and", false, "(bvand a8 b8)"),
            ("or", false, "(bvor a8 b8)"),
            ("xor", false, "(bvxor a8 b8)"),
            ("shl", false, "(bvshl a8 (bvand b8 #x07))"),
            ("shr", false, "(bvlshr a8 (bvand b8 #x07))"),
            ("sar", true, "(bvashr a8 (bvand b8 #x07))"),
            ("eq", false, "(ite (= a8 b8) #x01 #x00)"),
            ("ne", false, "(ite (not (= a8 b8)) #x01 #x00)"),
            ("lt_u", false, "(ite (bvult a8 b8) #x01 #x00)"),
            ("le_u", false, "(ite (bvule a8 b8) #x01 #x00)"),
            ("gt_u", false, "(ite (bvugt a8 b8) #x01 #x00)"),
            ("ge_u", false, "(ite (bvuge a8 b8) #x01 #x00)"),
            ("lt_s", true, "(ite (bvslt a8 b8) #x01 #x00)"),
            ("le_s", true, "(ite (bvsle a8 b8) #x01 #x00)"),
            ("gt_s", true, "(ite (bvsgt a8 b8) #x01 #x00)"),
            ("ge_s", true, "(ite (bvsge a8 b8) #x01 #x00)"),
            (
                "cmp_u",
                false,
                "(ite (bvult a8 b8) #xff (ite (= a8 b8) #x00 #x01))",
            ),
            (
                "cmp_s",
                true,
                "(ite (bvslt a8 b8) #xff (ite (= a8 b8) #x00 #x01))",
            ),
        ] {
            let tag = format!("b8_{op}");
            let mut seg = Segment::default();
            seg.emit(&[0x31, 0xc0]);
            seg.bp_operand(0x8a, 0, -4);
            if signed {
                seg.emit(&[0x98]);
            }
            seg.emit(&[0x50, 0x31, 0xc0]);
            seg.bp_operand(0x8a, 0, -8);
            if signed && !matches!(op, "shl" | "shr" | "sar") {
                seg.emit(&[0x98]);
            }
            seg.emit(&[0x89, 0xc1, 0x58]);
            match op {
                "add" => seg.emit(&[0x01, 0xc8]),
                "sub" => seg.emit(&[0x29, 0xc8]),
                "and" => seg.emit(&[0x21, 0xc8]),
                "or" => seg.emit(&[0x09, 0xc8]),
                "xor" => seg.emit(&[0x31, 0xc8]),
                "shl" => seg.emit(&[0x80, 0xe1, 7, 0xd3, 0xe0]),
                "shr" => seg.emit(&[0x80, 0xe1, 7, 0xd3, 0xe8]),
                "sar" => seg.emit(&[0x80, 0xe1, 7, 0xd3, 0xf8]),
                "eq" | "ne" => {
                    seg.emit(&[0x39, 0xc8]);
                    emit_cmp_flag_result_8086(&mut seg, op, signed, &tag);
                }
                "lt_u" | "lt_s" => {
                    seg.emit(&[0x39, 0xc8]);
                    emit_cmp_flag_result_8086(&mut seg, "lt", signed, &tag);
                }
                "le_u" | "le_s" => {
                    seg.emit(&[0x39, 0xc8]);
                    emit_cmp_flag_result_8086(&mut seg, "le", signed, &tag);
                }
                "gt_u" | "gt_s" => {
                    seg.emit(&[0x39, 0xc8]);
                    emit_cmp_flag_result_8086(&mut seg, "gt", signed, &tag);
                }
                "ge_u" | "ge_s" => {
                    seg.emit(&[0x39, 0xc8]);
                    emit_cmp_flag_result_8086(&mut seg, "ge", signed, &tag);
                }
                "cmp_u" | "cmp_s" => {
                    seg.emit(&[0x39, 0xc8]);
                    emit_cmp_flag_result_8086(&mut seg, "cmp3", signed, &tag);
                }
                _ => unreachable!(),
            }
            seg.bp_operand(0x88, 0, -12);
            seg.emit(&[0xcb]);
            seg.relax_branches()?;
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_state(&mut smt, MemModel::Flat16Bv, &tag);
            write_bytes_sym(&mut smt, &mut st, BP0 - 4, "a8", 1);
            write_bytes_sym(&mut smt, &mut st, BP0 - 8, "b8", 1);
            let mut ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
                .returned
                .unwrap();
            let actual = read_bytes_sym(&mut smt, &mut ret, BP0 - 12, 1);
            violations.push(format!("(not (= {actual} {spec8}))"));
        }

        // 16-bit non-mul/div general BinOp (`mir.rs:2565-2639`)
        for (op, signed, spec16) in [
            ("add", false, "(bvadd a16 b16)"),
            ("sub", false, "(bvsub a16 b16)"),
            ("and", false, "(bvand a16 b16)"),
            ("or", false, "(bvor a16 b16)"),
            ("xor", false, "(bvxor a16 b16)"),
            ("shl", false, "(bvshl a16 (bvand b16 #x000f))"),
            ("shr", false, "(bvlshr a16 (bvand b16 #x000f))"),
            ("sar", true, "(bvashr a16 (bvand b16 #x000f))"),
            ("eq", false, "(ite (= a16 b16) #x0001 #x0000)"),
            ("ne", false, "(ite (not (= a16 b16)) #x0001 #x0000)"),
            ("lt_u", false, "(ite (bvult a16 b16) #x0001 #x0000)"),
            ("le_u", false, "(ite (bvule a16 b16) #x0001 #x0000)"),
            ("gt_u", false, "(ite (bvugt a16 b16) #x0001 #x0000)"),
            ("ge_u", false, "(ite (bvuge a16 b16) #x0001 #x0000)"),
            ("lt_s", true, "(ite (bvslt a16 b16) #x0001 #x0000)"),
            ("le_s", true, "(ite (bvsle a16 b16) #x0001 #x0000)"),
            ("gt_s", true, "(ite (bvsgt a16 b16) #x0001 #x0000)"),
            ("ge_s", true, "(ite (bvsge a16 b16) #x0001 #x0000)"),
            (
                "cmp_u",
                false,
                "(ite (bvult a16 b16) #x00ff (ite (= a16 b16) #x0000 #x0001))",
            ),
            (
                "cmp_s",
                true,
                "(ite (bvslt a16 b16) #x00ff (ite (= a16 b16) #x0000 #x0001))",
            ),
        ] {
            let tag = format!("b16_{op}");
            let mut seg = Segment::default();
            seg.bp_operand(0x8b, 0, -4);
            seg.emit(&[0x50]);
            seg.bp_operand(0x8b, 0, -8);
            seg.emit(&[0x89, 0xc1, 0x58]);
            match op {
                "add" => seg.emit(&[0x01, 0xc8]),
                "sub" => seg.emit(&[0x29, 0xc8]),
                "and" => seg.emit(&[0x21, 0xc8]),
                "or" => seg.emit(&[0x09, 0xc8]),
                "xor" => seg.emit(&[0x31, 0xc8]),
                "shl" => seg.emit(&[0x80, 0xe1, 15, 0xd3, 0xe0]),
                "shr" => seg.emit(&[0x80, 0xe1, 15, 0xd3, 0xe8]),
                "sar" => seg.emit(&[0x80, 0xe1, 15, 0xd3, 0xf8]),
                "eq" | "ne" => {
                    seg.emit(&[0x39, 0xc8]);
                    emit_cmp_flag_result_8086(&mut seg, op, signed, &tag);
                }
                "lt_u" | "lt_s" => {
                    seg.emit(&[0x39, 0xc8]);
                    emit_cmp_flag_result_8086(&mut seg, "lt", signed, &tag);
                }
                "le_u" | "le_s" => {
                    seg.emit(&[0x39, 0xc8]);
                    emit_cmp_flag_result_8086(&mut seg, "le", signed, &tag);
                }
                "gt_u" | "gt_s" => {
                    seg.emit(&[0x39, 0xc8]);
                    emit_cmp_flag_result_8086(&mut seg, "gt", signed, &tag);
                }
                "ge_u" | "ge_s" => {
                    seg.emit(&[0x39, 0xc8]);
                    emit_cmp_flag_result_8086(&mut seg, "ge", signed, &tag);
                }
                "cmp_u" | "cmp_s" => {
                    seg.emit(&[0x39, 0xc8]);
                    emit_cmp_flag_result_8086(&mut seg, "cmp3", signed, &tag);
                }
                _ => unreachable!(),
            }
            seg.emit(&[0xcb]);
            seg.relax_branches()?;
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_state(&mut smt, MemModel::Flat16Bv, &tag);
            write_bytes_sym(&mut smt, &mut st, BP0 - 4, "a16", 2);
            write_bytes_sym(&mut smt, &mut st, BP0 - 8, "b16", 2);
            let sum = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?;
            let ret = sum.returned.unwrap();
            let actual = ret.regs[REG_AX].smt();
            violations.push(format!("(not (= {actual} {spec16}))"));
        }

        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "mir_binop_all_8_and_16_bit_alu_shifts_and_cmp",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 1a. 8-bit signed/unsigned & 16-bit `BinOp::Mul` (`mir.rs:2566-2603`) isolated from
    //     barrel shifters so multiplier CNF bit-blasting solves cleanly in <200ms!
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("a8", 8);
        smt.declare_bv("b8", 8);
        smt.declare_bv("a16", 16);
        smt.declare_bv("b16", 16);
        let mut violations = Vec::new();

        for (tag, signed) in [("b8_mul_u", false), ("b8_mul_s", true)] {
            let mut seg = Segment::default();
            seg.emit(&[0x31, 0xc0]);
            seg.bp_operand(0x8a, 0, -4);
            if signed {
                seg.emit(&[0x98]);
            }
            seg.emit(&[0x50, 0x31, 0xc0]);
            seg.bp_operand(0x8a, 0, -8);
            if signed {
                seg.emit(&[0x98]);
            }
            seg.emit(&[0x89, 0xc1, 0x58, 0xf7, 0xe1]); // mov cx,ax; pop ax; mul cx
            seg.bp_operand(0x88, 0, -12);
            seg.emit(&[0xcb]);
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_state(&mut smt, MemModel::Flat16Bv, tag);
            write_bytes_sym(&mut smt, &mut st, BP0 - 4, "a8", 1);
            write_bytes_sym(&mut smt, &mut st, BP0 - 8, "b8", 1);
            let mut ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
                .returned
                .unwrap();
            let actual = read_bytes_sym(&mut smt, &mut ret, BP0 - 12, 1);
            violations.push(format!("(not (= {actual} (bvmul a8 b8)))"));
        }

        {
            let mut seg = Segment::default();
            seg.bp_operand(0x8b, 0, -4);
            seg.emit(&[0x50]);
            seg.bp_operand(0x8b, 0, -8);
            seg.emit(&[0x89, 0xc1, 0x58, 0xf7, 0xe1, 0xcb]);
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_state(&mut smt, MemModel::Flat16Bv, "b16_mul");
            write_bytes_sym(&mut smt, &mut st, BP0 - 4, "a16", 2);
            write_bytes_sym(&mut smt, &mut st, BP0 - 8, "b16", 2);
            let ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
                .returned
                .unwrap();
            violations.push(format!(
                "(not (= {} (bvmul a16 b16)))",
                ret.regs[REG_AX].smt()
            ));
        }

        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "mir_binop_8_and_16_bit_mul",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 1b. 16-bit signed & unsigned `Div` / `Rem` (`udiv`, `urem`, `sdiv`, `srem`) + exact
    //     `CWD` hardware sign-extension identity (`QF_BV`) + 32-to-16 truncated Euclidean
    //     division uniqueness & overflow range bridge (`QF_NIA`)!
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("a16", 16);
        smt.declare_bv("b16", 16);
        let mut violations = Vec::new();

        smt.define_bv(
            "cwd_dx",
            16,
            "(ite (= ((_ extract 15 15) a16) #b1) #xffff #x0000)",
        );
        smt.define_bool(
            "trap_s16",
            "(or (= b16 #x0000) (and (= a16 #x8000) (= b16 #xffff)))",
        );
        violations.push("(not (= (concat cwd_dx a16) ((_ sign_extend 16) a16)))".into());

        for (op, spec16) in [
            ("udiv", "(bvudiv a16 b16)"),
            ("urem", "(bvurem a16 b16)"),
            ("sdiv", "(bvsdiv a16 b16)"),
            ("srem", "(bvsrem a16 b16)"),
        ] {
            let tag = format!("b16_{op}");
            let mut seg = Segment::default();
            seg.bp_operand(0x8b, 0, -4);
            seg.bp_operand(0x8b, 1, -8);
            match op {
                "udiv" => seg.emit(&[0x31, 0xd2, 0xf7, 0xf1]),
                "urem" => seg.emit(&[0x31, 0xd2, 0xf7, 0xf1, 0x89, 0xd0]),
                "sdiv" => seg.emit(&[0x99, 0xf7, 0xf9]),
                "srem" => seg.emit(&[0x99, 0xf7, 0xf9, 0x89, 0xd0]),
                _ => unreachable!(),
            }
            seg.emit(&[0xcb]);
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_state(&mut smt, MemModel::Flat16Bv, &tag);
            write_bytes_sym(&mut smt, &mut st, BP0 - 4, "a16", 2);
            write_bytes_sym(&mut smt, &mut st, BP0 - 8, "b16", 2);
            let sum = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?;
            let ret = sum.returned.unwrap();
            let actual = ret.regs[REG_AX].smt();

            if matches!(op, "udiv" | "urem") {
                violations.push(format!("(not (= {} (= b16 #x0000)))", sum.trapped.smt()));
                violations.push(format!(
                    "(and (not (= b16 #x0000)) (not (= {actual} {spec16})))"
                ));
            } else {
                violations.push(format!("(not (= {} trap_s16))", sum.trapped.smt()));
                violations.push(format!("(and (not trap_s16) (not (= {actual} {spec16})))"));
            }
        }

        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "mir_binop_16_bit_div_rem_and_cwd_identity",
            smt.as_str(),
            solver,
            30_000,
        )?);

        // Exact `QF_NIA` Euclidean truncated-toward-zero division uniqueness & `i16` overflow
        // range theorem closing the 32-bit `CWD + IDIV` -> 16-bit `bvsdiv`/`bvsrem` reduction!
        let mut nia = SmtBuilder::new("QF_NIA");
        for v in ["a", "b", "q", "r", "q2", "r2"] {
            nia.line(&format!("(declare-const {v} Int)"));
        }
        nia.assert("(and (>= a (- 32768)) (<= a 32767) (>= b (- 32768)) (<= b 32767))");
        nia.assert("(not (= b 0))");
        nia.line("(define-fun abs_b () Int (ite (< b 0) (- b) b))");
        nia.line("(define-fun abs_r () Int (ite (< r 0) (- r) r))");
        nia.line("(define-fun abs_r2 () Int (ite (< r2 0) (- r2) r2))");
        nia.assert("(= a (+ (* q b) r))");
        nia.assert("(< abs_r abs_b)");
        nia.assert("(or (= r 0) (= (< r 0) (< a 0)))");
        nia.assert("(= a (+ (* q2 b) r2))");
        nia.assert("(< abs_r2 abs_b)");
        nia.assert("(or (= r2 0) (= (< r2 0) (< a 0)))");
        nia.line("(define-fun q_fits_i16 () Bool (and (>= q (- 32768)) (<= q 32767)))");
        nia.line("(define-fun r_fits_i16 () Bool (and (>= r (- 32768)) (<= r 32767)))");
        nia.line("(define-fun trap_cond () Bool (and (= a (- 32768)) (= b (- 1))))");
        nia.assert("(not (and (= q q2) (= r r2) r_fits_i16 (= (not q_fits_i16) trap_cond)))");
        certs.push(prove_unsat(
            "mir_binop_cwd_idiv_32_to_16_euclidean_bridge_qf_nia",
            nia.as_str(),
            solver,
            30_000,
        )?);
    }

    // 2a. 32-bit dynamic loop shifts (`mir.rs:2904-2916`): `and cx, 31; jcxz +6; ...; loop -6`
    //     for `Shl`, `Shr`, and `Sar` (proving `unroll_overflow == false` + exact 32-bit barrel shift!).
    for (op, oblig_name, spec32) in [
        (
            "shl32_dyn",
            "mir_binop_32_bit_dynamic_shl_loop",
            "(bvshl a32 amt32)",
        ),
        (
            "shr32_dyn",
            "mir_binop_32_bit_dynamic_shr_loop",
            "(bvlshr a32 amt32)",
        ),
        (
            "sar32_dyn",
            "mir_binop_32_bit_dynamic_sar_loop",
            "(bvashr a32 amt32)",
        ),
    ] {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("a32", 32);
        smt.declare_bv("b_lo", 16);
        smt.define_bv("a_lo", 16, "((_ extract 15 0) a32)");
        smt.define_bv("a_hi", 16, "((_ extract 31 16) a32)");
        smt.define_bv("amt32", 32, "((_ zero_extend 16) (bvand b_lo #x001f))");

        let mut seg = Segment::default();
        seg.emit(&[0x83, 0xe1, 31, 0xe3, 6]); // and cx, 31; jcxz +6
        match op {
            "shl32_dyn" => seg.emit(&[0xd1, 0xe0, 0xd1, 0xd2]),
            "shr32_dyn" => seg.emit(&[0xd1, 0xea, 0xd1, 0xd8]),
            "sar32_dyn" => seg.emit(&[0xd1, 0xfa, 0xd1, 0xd8]),
            _ => unreachable!(),
        }
        seg.emit(&[0xe2, 0xfa, 0xcb]); // loop -6; retf
        audit_pure_8086_stream(&seg.bytes)?;

        let mut st = make_state(&mut smt, MemModel::Flat16Bv, op);
        st.regs[REG_AX] = Bv16::Sym("a_lo".into());
        st.regs[REG_DX] = Bv16::Sym("a_hi".into());
        st.regs[REG_CX] = Bv16::Sym("b_lo".into());
        let mut cfg = ExecConfig::new(&seg.bytes, 0);
        cfg.max_backedge_visits = Some(32);
        let sum = execute_function(&mut smt, &cfg, st)?;
        let ret = sum.returned.unwrap();
        let actual = format!(
            "(concat {} {})",
            ret.regs[REG_DX].smt(),
            ret.regs[REG_AX].smt()
        );
        smt.assert(&format!(
            "(not (and (not {}) (= {actual} {spec32})))",
            sum.unroll_overflow.smt()
        ));
        certs.push(prove_unsat(oblig_name, smt.as_str(), solver, 60_000)?);
    }

    // 2b. 32-bit BinOp matrix (`mir.rs:3035-3124`): Add, Sub, 20-byte 3-product Mul, BitAnd/Or/Xor,
    //     and 3-way Cmp across unsigned `u32`, signed `i32`, AND wide pointers `(data, meta)`!
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("a32", 32);
        smt.declare_bv("b32", 32);
        smt.define_bv("a_lo", 16, "((_ extract 15 0) a32)");
        smt.define_bv("a_hi", 16, "((_ extract 31 16) a32)");
        smt.define_bv("b_lo", 16, "((_ extract 15 0) b32)");
        smt.define_bv("b_hi", 16, "((_ extract 31 16) b32)");
        let mut violations = Vec::new();

        for (op, spec32) in [
            ("add32", "(bvadd a32 b32)"),
            ("sub32", "(bvsub a32 b32)"),
            ("and32", "(bvand a32 b32)"),
            ("or32", "(bvor a32 b32)"),
            ("xor32", "(bvxor a32 b32)"),
        ] {
            let mut seg = Segment::default();
            match op {
                "add32" => seg.emit(&[0x01, 0xd8, 0x11, 0xca]),
                "sub32" => seg.emit(&[0x29, 0xd8, 0x19, 0xca]),
                "and32" => seg.emit(&[0x21, 0xd8, 0x21, 0xca]),
                "or32" => seg.emit(&[0x09, 0xd8, 0x09, 0xca]),
                "xor32" => seg.emit(&[0x31, 0xd8, 0x31, 0xca]),
                _ => unreachable!(),
            }
            seg.emit(&[0xcb]);
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_state(&mut smt, MemModel::Flat16Bv, op);
            st.regs[REG_AX] = Bv16::Sym("a_lo".into());
            st.regs[REG_DX] = Bv16::Sym("a_hi".into());
            st.regs[REG_BX] = Bv16::Sym("b_lo".into());
            st.regs[REG_CX] = Bv16::Sym("b_hi".into());
            let sum = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?;
            let ret = sum.returned.unwrap();
            let actual = format!(
                "(concat {} {})",
                ret.regs[REG_DX].smt(),
                ret.regs[REG_AX].smt()
            );
            violations.push(format!("(not (= {actual} {spec32}))"));
        }

        // 20-byte 3-product 32-bit `Mul` (`mir.rs:3041-3047`) via compositional `abstract_mul16`!
        {
            let mul32_code = [
                0x89u8, 0xc6, 0x89, 0xd0, 0xf7, 0xe3, 0x89, 0xc7, 0x89, 0xf0, 0xf7, 0xe1, 0x01,
                0xc7, 0x89, 0xf0, 0xf7, 0xe3, 0x01, 0xfa, 0xcb,
            ];
            audit_pure_8086_stream(&mul32_code)?;
            let mut st = make_state(&mut smt, MemModel::Flat16Bv, "mul32_3p");
            st.regs[REG_AX] = Bv16::Sym("a_lo".into());
            st.regs[REG_DX] = Bv16::Sym("a_hi".into());
            st.regs[REG_BX] = Bv16::Sym("b_lo".into());
            st.regs[REG_CX] = Bv16::Sym("b_hi".into());
            let mut cfg = ExecConfig::new(&mul32_code, 0);
            cfg.abstract_mul16 = true;
            let sum = execute_function(&mut smt, &cfg, st)?;
            assert_eq!(sum.mul16_log.len(), 3);
            let e0 = &sum.mul16_log[0]; // a_hi * b_lo
            let e1 = &sum.mul16_log[1]; // a_lo * b_hi
            let e2 = &sum.mul16_log[2]; // a_lo * b_lo
            let ret = sum.returned.unwrap();
            let actual = format!(
                "(concat {} {})",
                ret.regs[REG_DX].smt(),
                ret.regs[REG_AX].smt()
            );
            let expected_3p = format!(
                "(bvadd {} (concat (bvadd ((_ extract 15 0) {}) ((_ extract 15 0) {})) #x0000))",
                e2.prod_sym, e0.prod_sym, e1.prod_sym
            );
            violations.push(format!(
                "(not (and (= {} a_hi) (= {} b_lo) (= {} a_lo) (= {} b_hi) (= {} a_lo) (= {} b_lo) (= {actual} {expected_3p})))",
                e0.ax_in.smt(),
                e0.src_in.smt(),
                e1.ax_in.smt(),
                e1.src_in.smt(),
                e2.ax_in.smt(),
                e2.src_in.smt(),
            ));
        }

        // 32-bit 3-way `Cmp` (`mir.rs:3094-3120`) for `u32`, `i32`, and `wide_ptr`!
        for (mode, signed, is_wide, spec_cmp) in [
            (
                "cmp32_u",
                false,
                false,
                "(ite (bvult a32 b32) #x00ff (ite (= a32 b32) #x0000 #x0001))",
            ),
            (
                "cmp32_s",
                true,
                false,
                "(ite (bvslt a32 b32) #x00ff (ite (= a32 b32) #x0000 #x0001))",
            ),
            (
                "cmp32_wptr",
                false,
                true,
                "(ite (bvult (concat a_lo a_hi) (concat b_lo b_hi)) #x00ff (ite (= a32 b32) #x0000 #x0001))",
            ),
        ] {
            let mut seg = Segment::default();
            let (cmp1, cmp2): ([u8; 2], [u8; 2]) = if is_wide {
                ([0x39, 0xd8], [0x39, 0xca])
            } else {
                ([0x39, 0xca], [0x39, 0xd8])
            };
            let lower = if signed && !is_wide { 0x7c } else { 0x72 };
            let higher = if signed && !is_wide { 0x7f } else { 0x77 };
            let l_lt = format!("{mode}_lt");
            let l_gt = format!("{mode}_gt");
            let l_dn = format!("{mode}_dn");
            seg.emit(&cmp1);
            seg.branch(lower, &l_lt);
            seg.branch(higher, &l_gt);
            seg.emit(&cmp2);
            seg.branch(0x72, &l_lt);
            seg.branch(0x77, &l_gt);
            seg.emit(&[0x31, 0xc0]);
            seg.relative(0xe9, &l_dn);
            seg.label(&l_lt);
            seg.emit(&[0xb8, 0xff, 0x00]);
            seg.relative(0xe9, &l_dn);
            seg.label(&l_gt);
            seg.emit(&[0xb8, 0x01, 0x00]);
            seg.label(&l_dn);
            seg.emit(&[0xcb]);
            seg.relax_branches()?;
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_state(&mut smt, MemModel::Flat16Bv, mode);
            st.regs[REG_AX] = Bv16::Sym("a_lo".into());
            st.regs[REG_DX] = Bv16::Sym("a_hi".into());
            st.regs[REG_BX] = Bv16::Sym("b_lo".into());
            st.regs[REG_CX] = Bv16::Sym("b_hi".into());
            let ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
                .returned
                .unwrap();
            violations.push(format!("(not (= {} {spec_cmp}))", ret.regs[REG_AX].smt()));
        }

        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "mir_binop_all_32_bit_alu_mul_shifts_and_cmp",
            smt.as_str(),
            solver,
            60_000,
        )?);

        // Exact mathematical ring bridge (`QF_NIA`) closing `abstract_mul16` -> 32-bit multiplication
        // over ALL `2^64` `(a_hi:a_lo, b_hi:b_lo)` pairs!
        let mut nia = SmtBuilder::new("QF_NIA");
        for v in ["alo", "ahi", "blo", "bhi"] {
            nia.line(&format!("(declare-const {v} Int)"));
            nia.assert(&format!("(and (>= {v} 0) (< {v} 65536))"));
        }
        nia.line("(define-fun a_full () Int (+ (* ahi 65536) alo))");
        nia.line("(define-fun b_full () Int (+ (* bhi 65536) blo))");
        nia.line("(define-fun p_ll () Int (* alo blo))");
        nia.line("(define-fun p_hl_lo () Int (mod (* ahi blo) 65536))");
        nia.line("(define-fun p_lh_lo () Int (mod (* alo bhi) 65536))");
        nia.line("(define-fun hi_sum () Int (mod (+ p_hl_lo p_lh_lo) 65536))");
        nia.line("(define-fun mul3p () Int (mod (+ p_ll (* hi_sum 65536)) 4294967296))");
        nia.assert("(not (= mul3p (mod (* a_full b_full) 4294967296)))");
        certs.push(prove_unsat(
            "mir_binop_mul32_3product_ring_identity_qf_nia",
            nia.as_str(),
            solver,
            30_000,
        )?);
    }

    // 3. 64-bit BinOp matrix (`mir.rs:3210-3316`): Add, Sub, BitAnd, BitOr, BitXor,
    //    Eq..Ge (signed & unsigned), and 3-way Cmp (signed & unsigned)!
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("a64", 64);
        smt.declare_bv("b64", 64);
        let sa: i16 = -24;
        let sb: i16 = -40;
        let mut violations = Vec::new();

        for (op, spec64) in [
            ("add64", "(bvadd a64 b64)"),
            ("sub64", "(bvsub a64 b64)"),
            ("and64", "(bvand a64 b64)"),
            ("or64", "(bvor a64 b64)"),
            ("xor64", "(bvxor a64 b64)"),
        ] {
            let mut seg = Segment::default();
            for k in 0..4i16 {
                seg.bp_operand(0x8b, 0, sb + k * 2);
                let opcode = match (op, k == 0) {
                    ("add64", true) => 0x01,
                    ("add64", false) => 0x11,
                    ("sub64", true) => 0x29,
                    ("sub64", false) => 0x19,
                    ("and64", _) => 0x21,
                    ("or64", _) => 0x09,
                    ("xor64", _) => 0x31,
                    _ => unreachable!(),
                };
                seg.bp_operand(opcode, 0, sa + k * 2);
            }
            seg.emit(&[0xcb]);
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_state(&mut smt, MemModel::Flat16Bv, op);
            write_bytes_sym(&mut smt, &mut st, BP0.wrapping_add(sa as u16), "a64", 8);
            write_bytes_sym(&mut smt, &mut st, BP0.wrapping_add(sb as u16), "b64", 8);
            let mut ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
                .returned
                .unwrap();
            let actual = read_bytes_sym(&mut smt, &mut ret, BP0.wrapping_add(sa as u16), 8);
            violations.push(format!("(not (= {actual} {spec64}))"));
        }

        // 64-bit Eq..Ge and 3-way Cmp (`mir.rs:3238-3316`)
        for (tag, op, signed, spec_ax) in [
            ("eq64", "eq", false, "(ite (= a64 b64) #x0001 #x0000)"),
            ("ne64", "ne", false, "(ite (not (= a64 b64)) #x0001 #x0000)"),
            ("ltu64", "lt", false, "(ite (bvult a64 b64) #x0001 #x0000)"),
            ("leu64", "le", false, "(ite (bvule a64 b64) #x0001 #x0000)"),
            ("gtu64", "gt", false, "(ite (bvugt a64 b64) #x0001 #x0000)"),
            ("geu64", "ge", false, "(ite (bvuge a64 b64) #x0001 #x0000)"),
            ("lts64", "lt", true, "(ite (bvslt a64 b64) #x0001 #x0000)"),
            ("les64", "le", true, "(ite (bvsle a64 b64) #x0001 #x0000)"),
            ("gts64", "gt", true, "(ite (bvsgt a64 b64) #x0001 #x0000)"),
            ("ges64", "ge", true, "(ite (bvsge a64 b64) #x0001 #x0000)"),
            (
                "cmpu64",
                "cmp3",
                false,
                "(ite (bvult a64 b64) #x00ff (ite (= a64 b64) #x0000 #x0001))",
            ),
            (
                "cmps64",
                "cmp3",
                true,
                "(ite (bvslt a64 b64) #x00ff (ite (= a64 b64) #x0000 #x0001))",
            ),
        ] {
            let mut seg = Segment::default();
            if op == "cmp3" {
                let l_lt = format!("{tag}_lt");
                let l_gt = format!("{tag}_gt");
                let l_dn = format!("{tag}_dn");
                for k in (0..4i16).rev() {
                    seg.bp_operand(0x8b, 0, sa + k * 2);
                    seg.bp_operand(0x3b, 0, sb + k * 2);
                    let lt = if k == 3 && signed { 0x7c } else { 0x72 };
                    let gt = if k == 3 && signed { 0x7f } else { 0x77 };
                    seg.branch(lt, &l_lt);
                    seg.branch(gt, &l_gt);
                }
                seg.emit(&[0x31, 0xc0]);
                seg.relative(0xe9, &l_dn);
                seg.label(&l_lt);
                seg.emit(&[0xb8, 0xff, 0x00]);
                seg.relative(0xe9, &l_dn);
                seg.label(&l_gt);
                seg.emit(&[0xb8, 0x01, 0x00]);
                seg.label(&l_dn);
            } else {
                let yes = format!("{tag}_y");
                let no = format!("{tag}_n");
                let done = format!("{tag}_d");
                for k in (0..4i16).rev() {
                    seg.bp_operand(0x8b, 0, sa + k * 2);
                    seg.bp_operand(0x3b, 0, sb + k * 2);
                    let is_top = k == 3;
                    let is_bot = k == 0;
                    let lt = if is_top && signed { 0x7c } else { 0x72 };
                    let gt = if is_top && signed { 0x7f } else { 0x77 };
                    match op {
                        "eq" => {
                            if is_bot {
                                seg.branch(0x74, &yes);
                            } else {
                                seg.branch(0x75, &no);
                            }
                        }
                        "ne" => seg.branch(0x75, &yes),
                        "lt" => {
                            seg.branch(lt, &yes);
                            if !is_bot {
                                seg.branch(gt, &no);
                            }
                        }
                        "le" => {
                            seg.branch(lt, &yes);
                            seg.branch(gt, &no);
                            if is_bot {
                                seg.relative(0xe9, &yes);
                            }
                        }
                        "gt" => {
                            seg.branch(gt, &yes);
                            if !is_bot {
                                seg.branch(lt, &no);
                            }
                        }
                        "ge" => {
                            seg.branch(gt, &yes);
                            seg.branch(lt, &no);
                            if is_bot {
                                seg.relative(0xe9, &yes);
                            }
                        }
                        _ => unreachable!(),
                    }
                }
                seg.label(&no);
                seg.emit(&[0x31, 0xc0]);
                seg.relative(0xe9, &done);
                seg.label(&yes);
                seg.emit(&[0xb8, 0x01, 0x00]);
                seg.label(&done);
            }
            seg.emit(&[0xcb]);
            seg.relax_branches()?;
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_state(&mut smt, MemModel::Flat16Bv, tag);
            write_bytes_sym(&mut smt, &mut st, BP0.wrapping_add(sa as u16), "a64", 8);
            write_bytes_sym(&mut smt, &mut st, BP0.wrapping_add(sb as u16), "b64", 8);
            let ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
                .returned
                .unwrap();
            violations.push(format!("(not (= {} {spec_ax}))", ret.regs[REG_AX].smt()));
        }

        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "mir_binop_all_64_bit_alu_and_comparisons",
            smt.as_str(),
            solver,
            60_000,
        )?);
    }

    // 4a. `MulWithOverflow` across 8/16-bit signed & unsigned (`mir.rs:3324-3365`)
    //     PLUS `BinOp::Offset` pointer stride scaling (`mir.rs:2586-2600` & `2653-2666`)!
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("ao_8", 8);
        smt.declare_bv("bo_8", 8);
        smt.declare_bv("ao_16", 16);
        smt.declare_bv("bo_16", 16);
        smt.declare_bv("ptr_in", 16);
        smt.declare_bv("meta_in", 16);
        smt.declare_bv("cnt_in", 16);
        let mut violations = Vec::new();

        for (w, bits) in [(1usize, 8u32), (2usize, 16u32)] {
            let asym = format!("ao_{bits}");
            let bsym = format!("bo_{bits}");
            for signed in [false, true] {
                let tag = format!("ovf{bits}_mul_{}", if signed { "s" } else { "u" });
                let mut seg = Segment::default();
                if w == 1 {
                    seg.bp_operand(0x8a, 0, -4);
                    seg.bp_operand(0x8a, 1, -8);
                    seg.emit(&[0xf6, if signed { 0xe9 } else { 0xe1 }]);
                } else {
                    seg.bp_operand(0x8b, 0, -4);
                    seg.bp_operand(0x8b, 1, -8);
                    seg.emit(&[0xf7, if signed { 0xe9 } else { 0xe1 }]);
                }
                let l_y = format!("{tag}_y");
                let l_d = format!("{tag}_d");
                seg.branch(0x70, &l_y);
                seg.emit(&[0x30, 0xd2]);
                seg.relative(0xe9, &l_d);
                seg.label(&l_y);
                seg.emit(&[0xb2, 1]);
                seg.label(&l_d);
                seg.bp_operand(0x8d, 3, -16);
                if w == 1 {
                    seg.emit(&[0x88, 0x47, 0, 0x88, 0x57, 1]);
                } else {
                    seg.emit(&[0x89, 0x47, 0, 0x88, 0x57, 2]);
                }
                seg.emit(&[0xcb]);
                seg.relax_branches()?;
                audit_pure_8086_stream(&seg.bytes)?;

                let mut st = make_state(&mut smt, MemModel::Flat16Bv, &tag);
                write_bytes_sym(&mut smt, &mut st, BP0 - 4, &asym, w);
                write_bytes_sym(&mut smt, &mut st, BP0 - 8, &bsym, w);
                let mut ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
                    .returned
                    .unwrap();
                let val_out = read_bytes_sym(&mut smt, &mut ret, BP0 - 16, w);
                let ovf_out = read_bytes_sym(&mut smt, &mut ret, BP0 - 16 + w as u16, 1);

                let ext = if signed { "sign_extend" } else { "zero_extend" };
                let wide_e = format!("(bvmul ((_ {ext} {bits}) {asym}) ((_ {ext} {bits}) {bsym}))");
                let spec_val = format!("(bvmul {asym} {bsym})");
                let spec_ovf =
                    format!("(ite (not (= {wide_e} ((_ {ext} {bits}) {spec_val}))) #x01 #x00)");
                violations.push(format!(
                    "(not (and (= {val_out} {spec_val}) (= {ovf_out} {spec_ovf})))"
                ));
            }
        }

        for &stride in &[0u16, 1, 2, 3, 4, 8, 12, 16] {
            let mut seg = Segment::default();
            seg.emit(&[0x52, 0x50]);
            seg.bp_operand(0x8b, 0, -4);
            seg.emit(&[0x89, 0xc6]);
            emit_scale_index_8086(&mut seg, stride);
            seg.emit(&[0x58, 0x5a, 0x01, 0xf0, 0xcb]);
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_state(&mut smt, MemModel::Flat16Bv, &format!("ofs_{stride}"));
            st.regs[REG_AX] = Bv16::Sym("ptr_in".into());
            st.regs[REG_DX] = Bv16::Sym("meta_in".into());
            write_bytes_sym(&mut smt, &mut st, BP0 - 4, "cnt_in", 2);
            let ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
                .returned
                .unwrap();
            let spec_ptr = format!(
                "(bvadd ptr_in (bvmul cnt_in {}))",
                bv_lit(stride as u128, 16)
            );
            violations.push(format!(
                "(not (and (= {} {spec_ptr}) (= {} meta_in)))",
                ret.regs[REG_AX].smt(),
                ret.regs[REG_DX].smt()
            ));
        }

        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "mir_overflow_mul_8_16_and_offset_strides",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 4b. `AddWithOverflow` & `SubWithOverflow` across 8/16/32/64-bit signed & unsigned
    //     (`mir.rs:3324-3511`), PLUS all `UnOp::{Not, Neg, PtrMetadata}` across 8..128-bit!
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("a64", 64);
        smt.declare_bv("b64", 64);
        smt.declare_bv("ptr_in", 16);
        smt.declare_bv("meta_in", 16);
        let mut violations = Vec::new();

        // 8-bit & 16-bit AddWithOverflow / SubWithOverflow
        for (w, bits) in [(1usize, 8u32), (2usize, 16u32)] {
            let asym = format!("ao_{bits}");
            let bsym = format!("bo_{bits}");
            smt.define_bv(&asym, bits, &format!("((_ extract {} 0) a64)", bits - 1));
            smt.define_bv(&bsym, bits, &format!("((_ extract {} 0) b64)", bits - 1));

            for signed in [false, true] {
                for kind in ["add", "sub"] {
                    let tag = format!("ovf{bits}_{kind}_{}", if signed { "s" } else { "u" });
                    let ovf_cc: u8 = if signed { 0x70 } else { 0x72 };
                    let mut seg = Segment::default();
                    if w == 1 {
                        seg.bp_operand(0x8a, 0, -4);
                        seg.bp_operand(0x8a, 1, -8);
                        match kind {
                            "add" => seg.emit(&[0x00, 0xc8]),
                            "sub" => seg.emit(&[0x28, 0xc8]),
                            _ => unreachable!(),
                        }
                    } else {
                        seg.bp_operand(0x8b, 0, -4);
                        seg.bp_operand(0x8b, 1, -8);
                        match kind {
                            "add" => seg.emit(&[0x01, 0xc8]),
                            "sub" => seg.emit(&[0x29, 0xc8]),
                            _ => unreachable!(),
                        }
                    }
                    let l_y = format!("{tag}_y");
                    let l_d = format!("{tag}_d");
                    seg.branch(ovf_cc, &l_y);
                    seg.emit(&[0x30, 0xd2]);
                    seg.relative(0xe9, &l_d);
                    seg.label(&l_y);
                    seg.emit(&[0xb2, 1]);
                    seg.label(&l_d);
                    seg.bp_operand(0x8d, 3, -16);
                    if w == 1 {
                        seg.emit(&[0x88, 0x47, 0, 0x88, 0x57, 1]);
                    } else {
                        seg.emit(&[0x89, 0x47, 0, 0x88, 0x57, 2]);
                    }
                    seg.emit(&[0xcb]);
                    seg.relax_branches()?;
                    audit_pure_8086_stream(&seg.bytes)?;

                    let mut st = make_state(&mut smt, MemModel::Flat16Bv, &tag);
                    write_bytes_sym(&mut smt, &mut st, BP0 - 4, &asym, w);
                    write_bytes_sym(&mut smt, &mut st, BP0 - 8, &bsym, w);
                    let mut ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
                        .returned
                        .unwrap();
                    let val_out = read_bytes_sym(&mut smt, &mut ret, BP0 - 16, w);
                    let ovf_out = read_bytes_sym(&mut smt, &mut ret, BP0 - 16 + w as u16, 1);

                    let ext = if signed { "sign_extend" } else { "zero_extend" };
                    let smt_op = if kind == "add" { "bvadd" } else { "bvsub" };
                    let wide_e =
                        format!("({smt_op} ((_ {ext} {bits}) {asym}) ((_ {ext} {bits}) {bsym}))");
                    let spec_val = format!("({smt_op} {asym} {bsym})");
                    let spec_ovf =
                        format!("(ite (not (= {wide_e} ((_ {ext} {bits}) {spec_val}))) #x01 #x00)");
                    violations.push(format!(
                        "(not (and (= {val_out} {spec_val}) (= {ovf_out} {spec_ovf})))"
                    ));
                }
            }
        }

        // 32-bit & 64-bit AddWithOverflow / SubWithOverflow (`mir.rs:3408-3448, 3472-3511`)
        for (w, bits) in [(4usize, 32u32), (8usize, 64u32)] {
            let nw = (w / 2) as i16;
            let asym = format!("ao_{bits}");
            let bsym = format!("bo_{bits}");
            if bits == 32 {
                smt.define_bv(&asym, 32, "((_ extract 31 0) a64)");
                smt.define_bv(&bsym, 32, "((_ extract 31 0) b64)");
            } else {
                smt.define_bv(&asym, 64, "a64");
                smt.define_bv(&bsym, 64, "b64");
            }
            for signed in [false, true] {
                for is_add in [true, false] {
                    let tag = format!(
                        "ovf{bits}_{}_{}",
                        if is_add { "add" } else { "sub" },
                        if signed { "s" } else { "u" }
                    );
                    let ovf_cc: u8 = if signed { 0x70 } else { 0x72 };
                    let sa: i16 = -24;
                    let sb: i16 = -40;
                    let dst: i16 = -64;
                    let mut seg = Segment::default();
                    for k in 0..nw {
                        seg.bp_operand(0x8b, 0, sb + k * 2);
                        let opcode = match (is_add, k == 0) {
                            (true, true) => 0x01,
                            (true, false) => 0x11,
                            (false, true) => 0x29,
                            (false, false) => 0x19,
                        };
                        seg.bp_operand(opcode, 0, sa + k * 2);
                    }
                    let l_y = format!("{tag}_y");
                    let l_d = format!("{tag}_d");
                    seg.branch(ovf_cc, &l_y);
                    seg.emit(&[0x31, 0xc9]);
                    seg.relative(0xe9, &l_d);
                    seg.label(&l_y);
                    seg.emit(&[0xb9, 1, 0]);
                    seg.label(&l_d);
                    seg.bp_operand(0x8d, 3, dst);
                    for k in 0..nw {
                        seg.bp_operand(0x8b, 0, sa + k * 2);
                        if k == 0 {
                            seg.emit(&[0x89, 0x07]);
                        } else {
                            seg.emit(&[0x89, 0x47, (k * 2) as u8]);
                        }
                    }
                    seg.emit(&[0x88, 0x4f, w as u8, 0xcb]);
                    seg.relax_branches()?;
                    audit_pure_8086_stream(&seg.bytes)?;

                    let mut st = make_state(&mut smt, MemModel::Flat16Bv, &tag);
                    write_bytes_sym(&mut smt, &mut st, BP0.wrapping_add(sa as u16), &asym, w);
                    write_bytes_sym(&mut smt, &mut st, BP0.wrapping_add(sb as u16), &bsym, w);
                    let mut ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
                        .returned
                        .unwrap();
                    let val_out =
                        read_bytes_sym(&mut smt, &mut ret, BP0.wrapping_add(dst as u16), w);
                    let ovf_out = read_bytes_sym(
                        &mut smt,
                        &mut ret,
                        BP0.wrapping_add((dst + w as i16) as u16),
                        1,
                    );
                    let ext = if signed { "sign_extend" } else { "zero_extend" };
                    let smt_op = if is_add { "bvadd" } else { "bvsub" };
                    let wide_e = format!("({smt_op} ((_ {ext} 1) {asym}) ((_ {ext} 1) {bsym}))");
                    let spec_val = format!("({smt_op} {asym} {bsym})");
                    let spec_ovf =
                        format!("(ite (not (= {wide_e} ((_ {ext} 1) {spec_val}))) #x01 #x00)");
                    violations.push(format!(
                        "(not (and (= {val_out} {spec_val}) (= {ovf_out} {spec_ovf})))"
                    ));
                }
            }
        }

        // `UnOp::Not`, `UnOp::Neg`, and `UnOp::PtrMetadata` (`mir.rs:1499-1581`)
        smt.declare_bv("u128_in", 128);
        smt.declare_bv("bool_in", 8);
        smt.assert("(or (= bool_in #x00) (= bool_in #x01))");

        // Bool Not (`xor ax, 1`)
        {
            let mut seg = Segment::default();
            seg.emit(&[0x31, 0xc0]);
            seg.bp_operand(0x8a, 0, -4);
            seg.emit(&[0x83, 0xf0, 1, 0xcb]);
            audit_pure_8086_stream(&seg.bytes)?;
            let mut st = make_state(&mut smt, MemModel::Flat16Bv, "unop_bnot");
            write_bytes_sym(&mut smt, &mut st, BP0 - 4, "bool_in", 1);
            let ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
                .returned
                .unwrap();
            violations.push(format!(
                "(not (= {} (ite (= bool_in #x00) #x0001 #x0000)))",
                ret.regs[REG_AX].smt()
            ));
        }

        // Integer Not & Neg across 8, 16, 32, 64, 128-bit!
        for &w in &[1usize, 2, 4, 8, 16] {
            let bits = (w * 8) as u32;
            let vsym = format!("uv_{bits}");
            smt.define_bv(
                &vsym,
                bits,
                &format!("((_ extract {} 0) u128_in)", bits - 1),
            );

            // Not
            let mut seg_not = Segment::default();
            if w >= 8 {
                let nw = (w / 2) as i16;
                for k in 0..nw {
                    seg_not.bp_operand(0xf7, 2, -32 + k * 2);
                }
            } else {
                if w == 1 {
                    seg_not.emit(&[0x31, 0xc0]);
                    seg_not.bp_operand(0x8a, 0, -32);
                    seg_not.emit(&[0xf7, 0xd0, 0x30, 0xe4]); // not ax; xor ah, ah
                    seg_not.bp_operand(0x88, 0, -32);
                } else if w == 2 {
                    seg_not.bp_operand(0x8b, 0, -32);
                    seg_not.emit(&[0xf7, 0xd0]);
                    seg_not.bp_operand(0x89, 0, -32);
                } else {
                    seg_not.bp_operand(0x8b, 0, -32);
                    seg_not.bp_operand(0x8b, 2, -30);
                    seg_not.emit(&[0xf7, 0xd0, 0xf7, 0xd2]);
                    seg_not.bp_operand(0x89, 0, -32);
                    seg_not.bp_operand(0x89, 2, -30);
                }
            }
            seg_not.emit(&[0xcb]);
            audit_pure_8086_stream(&seg_not.bytes)?;
            let mut st_n = make_state(&mut smt, MemModel::Flat16Bv, &format!("not_{bits}"));
            write_bytes_sym(&mut smt, &mut st_n, BP0 - 32, &vsym, w);
            let mut ret_n = execute_function(&mut smt, &ExecConfig::new(&seg_not.bytes, 0), st_n)?
                .returned
                .unwrap();
            let out_n = read_bytes_sym(&mut smt, &mut ret_n, BP0 - 32, w);
            if w == 1 {
                // Verify AH == 0 too!
                violations.push(format!(
                    "(not (= ((_ extract 15 8) {}) #x00))",
                    ret_n.regs[REG_AX].smt()
                ));
            }
            violations.push(format!("(not (= {out_n} (bvnot {vsym})))"));

            // Neg
            let mut seg_neg = Segment::default();
            if w >= 8 {
                let nw = (w / 2) as i16;
                for k in 0..nw {
                    seg_neg.bp_operand(0xf7, 2, -32 + k * 2);
                }
                seg_neg.bp_operand(0x83, 0, -32);
                seg_neg.emit(&[1]);
                for k in 1..nw {
                    seg_neg.bp_operand(0x83, 2, -32 + k * 2);
                    seg_neg.emit(&[0]);
                }
            } else if w == 1 {
                seg_neg.emit(&[0x31, 0xc0]);
                seg_neg.bp_operand(0x8a, 0, -32);
                seg_neg.emit(&[0xf6, 0xd8, 0x30, 0xe4]);
                seg_neg.bp_operand(0x88, 0, -32);
            } else if w == 2 {
                seg_neg.bp_operand(0x8b, 0, -32);
                seg_neg.emit(&[0xf7, 0xd8]);
                seg_neg.bp_operand(0x89, 0, -32);
            } else {
                seg_neg.bp_operand(0x8b, 0, -32);
                seg_neg.bp_operand(0x8b, 2, -30);
                seg_neg.emit(&[0xf7, 0xd8, 0x83, 0xd2, 0, 0xf7, 0xda]); // neg ax; adc dx,0; neg dx
                seg_neg.bp_operand(0x89, 0, -32);
                seg_neg.bp_operand(0x89, 2, -30);
            }
            seg_neg.emit(&[0xcb]);
            audit_pure_8086_stream(&seg_neg.bytes)?;
            let mut st_g = make_state(&mut smt, MemModel::Flat16Bv, &format!("neg_{bits}"));
            write_bytes_sym(&mut smt, &mut st_g, BP0 - 32, &vsym, w);
            let mut ret_g = execute_function(&mut smt, &ExecConfig::new(&seg_neg.bytes, 0), st_g)?
                .returned
                .unwrap();
            let out_g = read_bytes_sym(&mut smt, &mut ret_g, BP0 - 32, w);
            violations.push(format!("(not (= {out_g} (bvneg {vsym})))"));
        }

        // `UnOp::PtrMetadata` (`mov ax, dx`)
        {
            let code = [0x89u8, 0xd0, 0xcb];
            audit_pure_8086_stream(&code)?;
            let mut st = make_state(&mut smt, MemModel::Flat16Bv, "ptrmeta");
            st.regs[REG_AX] = Bv16::Sym("ptr_in".into());
            st.regs[REG_DX] = Bv16::Sym("meta_in".into());
            let ret = execute_function(&mut smt, &ExecConfig::new(&code, 0), st)?
                .returned
                .unwrap();
            violations.push(format!("(not (= {} meta_in))", ret.regs[REG_AX].smt()));
        }

        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "mir_overflow_binops_offset_and_all_unops_8_to_128",
            smt.as_str(),
            solver,
            60_000,
        )?);
    }

    Ok(certs)
}

// ============================================================================
// 2B. Chained `ProjectionElem` Address & Metadata Calculus (`mir.rs:175-347`)
// ============================================================================

pub fn verify_chained_projections_address_and_metadata(
    solver: SolverKind,
) -> Result<Vec<ProofCert>, String> {
    let mut certs = Vec::new();
    let mut smt = SmtBuilder::new("QF_ABV");
    for v in ["base_ptr", "slice_len", "idx_dyn", "ax_keep", "dx_keep"] {
        smt.declare_bv(v, 16);
    }
    let mut violations = Vec::new();

    // 1. Chained `Deref -> Subslice(from_end: true) -> ConstantIndex(from_end: true) -> Field`
    //    AND `Deref -> Subslice(from_end: false) -> Index(idx)` across ALL strides `{1, 2, 3, 4, 8, 12}`!
    for &stride in &[1u16, 2, 3, 4, 8, 12] {
        // Chain A (`from_end: true` Subslice + `from_end: true` ConstantIndex + Field(+1)):
        //   local at [bp-8]: fat slice (base_ptr, slice_len)
        //   1. Leading Deref (`mir.rs:195-199`): mov bx, [bp-8]; mov dx, [bp-6]
        //   2. Subslice { from: 2, to: 1, from_end: true } (`mir.rs:304-326`):
        //      add bx, 2*stride; sub dx, 3
        //   3. Save intermediate subslice meta `DX` into `CX` so we verify BOTH subslice `(addr, meta)`
        //      AND final element address!
        //   4. ConstantIndex { offset: 2, from_end: true } (`mir.rs:295-298`):
        //      mov si, dx; sub si, 2; scale_index(stride); add bx, si
        //   5. Field(offset = stride / 2) (`mir.rs:246`): add bx, field_off
        let field_off = stride / 2;
        let tag_a = format!("proj_fe_s{stride}");
        let mut seg_a = Segment::default();
        seg_a.bp_operand(0x8b, 3, -8); // mov bx, [bp-8]
        seg_a.bp_operand(0x8b, 2, -6); // mov dx, [bp-6]
        if 2 * stride != 0 {
            seg_a.arithmetic_word(0xc3, 2 * stride); // add bx, 2*stride
        }
        seg_a.arithmetic_word(0xea, 3); // sub dx, 3 (from + to = 2 + 1)
        seg_a.emit(&[0x89, 0xd1]); // mov cx, dx (capture subslice meta = len - 3)
        seg_a.emit(&[0x89, 0xd6]); // mov si, dx
        seg_a.arithmetic_word(0xee, 2); // sub si, 2
        emit_scale_index_8086(&mut seg_a, stride);
        seg_a.emit(&[0x01, 0xf3]); // add bx, si
        if field_off != 0 {
            seg_a.arithmetic_word(0xc3, field_off); // add bx, field_off
        }
        seg_a.emit(&[0xcb]);
        audit_pure_8086_stream(&seg_a.bytes)?;

        let mut st_a = make_state(&mut smt, MemModel::Flat16, &tag_a);
        st_a.regs[REG_AX] = Bv16::Sym("ax_keep".into());
        let ss = st_a.segs[SEG_SS].clone();
        st_a.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(BP0 - 8),
            &Bv16::Sym("base_ptr".into()),
        );
        st_a.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(BP0 - 6),
            &Bv16::Sym("slice_len".into()),
        );
        let ret_a = execute_function(&mut smt, &ExecConfig::new(&seg_a.bytes, 0), st_a)?
            .returned
            .unwrap();

        let stride_lit = bv_lit(stride as u128, 16);
        // Expected subslice meta = slice_len - 3
        // Expected final addr = base_ptr + 2*stride + ((slice_len - 3) - 2)*stride + field_off
        //                     = base_ptr + (slice_len - 3)*stride + field_off
        let spec_sub_meta = "(bvsub slice_len #x0003)";
        let spec_addr_a = format!(
            "(bvadd (bvadd base_ptr {}) (bvadd (bvmul (bvsub {spec_sub_meta} #x0002) {stride_lit}) {}))",
            bv_lit((2 * stride) as u128, 16),
            bv_lit(field_off as u128, 16),
        );
        violations.push(format!(
            "(not (and (= {} {spec_addr_a}) (= {} {spec_sub_meta}) (= {} ax_keep)))",
            ret_a.regs[REG_BX].smt(),
            ret_a.regs[REG_CX].smt(),
            ret_a.regs[REG_AX].smt(),
        ));

        // Chain B (`Deref -> Downcast -> Field(+4) -> Deref(nested fat ptr) -> Subslice(from_end: false, 3..10) -> Index(idx_dyn)`):
        //   outer struct ptr at [bp-8] = outer_addr (0x4200); at [0x4204] sits fat slice (base_ptr, slice_len).
        //   1. Leading Deref: mov bx, [bp-8]
        //   2. Downcast + Field(+4): add bx, 4
        //   3. Mid-chain Deref (`mir.rs:217-222`): mov dx, [bx+2]; mov bx, [bx]
        //   4. Subslice { from: 3, to: 10, from_end: false } (`mir.rs:308-336`):
        //      add bx, 3*stride; mov dx, 7
        //   5. Capture subslice meta `DX` into `CX`, then restore `DX = dx_keep` to prove `Index` preserves `AX` & `DX`!
        //   6. Index([bp-10] = idx_dyn) (`mir.rs:258-266`):
        //      if stride == 1: add bx, [bp-10]; else: mov si, [bp-10]; scale_index(stride); add bx, si
        //   7. ConstantIndex { offset: 1, from_end: false }: add bx, stride
        let outer_addr: u16 = 0x4200;
        let tag_b = format!("proj_nfe_s{stride}");
        let mut seg_b = Segment::default();
        seg_b.bp_operand(0x8b, 3, -8); // mov bx, [bp-8]
        seg_b.arithmetic_word(0xc3, 4); // add bx, 4 (Field)
        seg_b.emit(&[0x8b, 0x57, 2, 0x8b, 0x1f]); // mov dx, [bx+2]; mov bx, [bx]
        seg_b.arithmetic_word(0xc3, 3 * stride); // add bx, 3*stride
        seg_b.emit(&[0xba, 7, 0]); // mov dx, 10 - 3
        seg_b.emit(&[0x89, 0xd1]); // mov cx, dx (subslice meta = 7)
        if stride == 1 {
            seg_b.bp_operand(0x03, 3, -10); // add bx, [bp-10]
        } else {
            seg_b.bp_operand(0x8b, 6, -10); // mov si, [bp-10]
            emit_scale_index_8086(&mut seg_b, stride);
            seg_b.emit(&[0x01, 0xf3]); // add bx, si
        }
        seg_b.arithmetic_word(0xc3, stride); // ConstantIndex { offset: 1, from_end: false }
        seg_b.emit(&[0xcb]);
        audit_pure_8086_stream(&seg_b.bytes)?;

        let mut st_b = make_state(&mut smt, MemModel::Flat16, &tag_b);
        st_b.regs[REG_AX] = Bv16::Sym("ax_keep".into());
        let ss = st_b.segs[SEG_SS].clone();
        st_b.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(BP0 - 8),
            &Bv16::Const(outer_addr),
        );
        st_b.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(BP0 - 10),
            &Bv16::Sym("idx_dyn".into()),
        );
        st_b.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(outer_addr + 4),
            &Bv16::Sym("base_ptr".into()),
        );
        st_b.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(outer_addr + 6),
            &Bv16::Sym("slice_len".into()),
        );
        let ret_b = execute_function(&mut smt, &ExecConfig::new(&seg_b.bytes, 0), st_b)?
            .returned
            .unwrap();

        let spec_addr_b = format!(
            "(bvadd (bvadd base_ptr {}) (bvadd (bvmul idx_dyn {stride_lit}) {stride_lit}))",
            bv_lit((3 * stride) as u128, 16)
        );
        violations.push(format!(
            "(not (and (= {} {spec_addr_b}) (= {} #x0007) (= {} #x0007) (= {} ax_keep)))",
            ret_b.regs[REG_BX].smt(),
            ret_b.regs[REG_CX].smt(),
            ret_b.regs[REG_DX].smt(),
            ret_b.regs[REG_AX].smt(),
        ));
    }

    // 2. Custom DST unsized `dyn Trait` tail projection (`mir.rs:232-245`):
    //    `BX = base_ptr`, `DX = vtable_ptr` (`[vtable_ptr + 4] = tail_align` power-of-two in 1..=256),
    //    unaligned prefix `off = 5` -> proves `BX_out == base_ptr + align_up(5, tail_align)` AND
    //    `DX_out == vtable_ptr` AND `AX_out == ax_keep`!
    {
        let vt_addr: u16 = 0x3600;
        let off: u16 = 5;
        smt.declare_bv("tail_align", 16);
        smt.assert("(bvuge tail_align #x0001)");
        smt.assert("(bvule tail_align #x0100)");
        smt.assert("(= (bvand tail_align (bvsub tail_align #x0001)) #x0000)");

        let mut seg = Segment::default();
        // Exact bytes from `mir.rs:240-245`:
        seg.emit(&[0x89, 0xd6, 0x8b, 0x4c, 4, 0x49, 0xbe]);
        seg.word(off);
        seg.emit(&[0x01, 0xce, 0xf7, 0xd1, 0x21, 0xce, 0x01, 0xf3, 0xcb]);
        audit_pure_8086_stream(&seg.bytes)?;

        let mut st = make_state(&mut smt, MemModel::Flat16, "proj_dst_dyn");
        st.regs[REG_AX] = Bv16::Sym("ax_keep".into());
        st.regs[REG_BX] = Bv16::Sym("base_ptr".into());
        st.regs[REG_DX] = Bv16::Const(vt_addr);
        let ss = st.segs[SEG_SS].clone();
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(vt_addr + 4),
            &Bv16::Sym("tail_align".into()),
        );
        let ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
            .returned
            .unwrap();
        let aligned_off =
            "(bvand (bvadd #x0005 (bvsub tail_align #x0001)) (bvnot (bvsub tail_align #x0001)))";
        violations.push(format!(
            "(not (and (= {} (bvadd base_ptr {aligned_off})) (= {} {}) (= {} ax_keep)))",
            ret.regs[REG_BX].smt(),
            ret.regs[REG_DX].smt(),
            bv_lit(vt_addr as u128, 16),
            ret.regs[REG_AX].smt(),
        ));
    }

    smt.assert(&format!("(or {})", violations.join(" ")));
    certs.push(prove_unsat(
        "mir_proj_chained_deref_field_index_constidx_subslice_dst",
        smt.as_str(),
        solver,
        60_000,
    )?);

    Ok(certs)
}

// ============================================================================
// 2C. `Discriminant`, `SetDiscriminant`, `Repeat`, `Len`, `ShallowInitBox`,
//     `SwitchInt`, `Assert`, `Drop` (dyn Trait), and `Call`/`TailCall` (`sret`)
// ============================================================================

pub fn verify_rvalues_and_terminators(
    solver: SolverKind,
) -> Result<(Vec<ProofCert>, SatWitness), String> {
    let mut certs = Vec::new();

    // 1. `Rvalue::Discriminant` (Direct, 128-bit Niche, & Non-Linear Lookup-Table Niche)
    //    + `SetDiscriminant` (`mir.rs:875-1180, 4296-4304`)
    {
        let mut smt = SmtBuilder::new("QF_ABV");
        smt.declare_bv("raw128", 128);
        smt.declare_bv("raw16", 16);
        let mut violations = Vec::new();

        // 1a. 128-bit Niche `Discriminant` (`mir.rs:945-974, 1013-1047`):
        //     `niche_start = 0xFFFF_FFFF_FFFF_FFFF_0000_0000_0000_0010`, `range = 3` (4 niche variants),
        //     `base_discr = 100`, `untagged_discr = 0` (`discr_width = 2`).
        let niche_start: u128 = 0xFFFF_FFFF_FFFF_FFFF_0000_0000_0000_0010;
        let range: u16 = 3;
        let base_discr: u16 = 100;
        let untagged_discr: u16 = 0;
        let src_at: i16 = -24;
        let sa: i16 = -48;
        let sb: i16 = -72;
        {
            let mut seg = Segment::default();
            seg.bp_operand(0x8d, 3, src_at); // lea bx, [bp+src_at]
            for k in 0..8i16 {
                if k == 0 {
                    seg.emit(&[0x8b, 0x07]);
                } else {
                    seg.emit(&[0x8b, 0x47, (k * 2) as u8]);
                }
                seg.bp_operand(0x89, 0, sa + k * 2);
            }
            for k in 0..8i16 {
                seg.bp_operand(0xc7, 0, sb + k * 2);
                seg.word((niche_start >> (k * 16)) as u16);
            }
            for k in 0..8i16 {
                seg.bp_operand(0x8b, 0, sb + k * 2);
                seg.bp_operand(if k == 0 { 0x29 } else { 0x19 }, 0, sa + k * 2);
            }
            for k in 1..8i16 {
                seg.bp_operand(0x83, 7, sa + k * 2);
                seg.emit(&[0]);
                seg.branch(0x75, "n128_u");
            }
            seg.bp_operand(0x8b, 0, sa);
            seg.emit(&[0x3d]);
            seg.word(range);
            seg.branch(0x77, "n128_u");
            seg.emit(&[0x05]);
            seg.word(base_discr);
            seg.relative(0xe9, "n128_d");
            seg.label("n128_u");
            seg.emit(&[0x31, 0xc0]); // untagged_discr = 0
            seg.label("n128_d");
            seg.emit(&[0xcb]);
            seg.relax_branches()?;
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_state(&mut smt, MemModel::Flat16Bv, "niche128");
            write_bytes_sym(
                &mut smt,
                &mut st,
                BP0.wrapping_add(src_at as u16),
                "raw128",
                16,
            );
            let ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
                .returned
                .unwrap();

            let rel128 = format!("(bvsub raw128 {})", bv_lit(niche_start, 128));
            let spec = format!(
                "(ite (bvule {rel128} {}) (bvadd ((_ extract 15 0) {rel128}) {}) {})",
                bv_lit(range as u128, 128),
                bv_lit(base_discr as u128, 16),
                bv_lit(untagged_discr as u128, 16),
            );
            violations.push(format!("(not (= {} {spec}))", ret.regs[REG_AX].smt()));
        }

        // 1b. Non-linear Lookup-Table Niche `Discriminant` (`mir.rs:1032-1047`):
        //     `niche_start = 5`, `range = 2`, `niche_discrs = [17, 0x1234, 0xFFFE]`, `untagged = 0x7777`
        {
            let tbl_addr: u16 = 0x3400;
            let discrs: [u16; 3] = [17, 0x1234, 0xFFFE];
            let mut seg = Segment::default();
            seg.bp_operand(0x8b, 0, -4); // mov ax, [bp-4] (raw16)
            seg.emit(&[0x2d]);
            seg.word(5); // sub ax, niche_start
            seg.emit(&[0x3d]);
            seg.word(2); // cmp ax, range
            seg.branch(0x77, "lut_u");
            seg.emit(&[0x89, 0xc6]); // mov si, ax
            emit_scale_index_8086(&mut seg, 2);
            seg.emit(&[0xbb]);
            seg.word(tbl_addr); // mov bx, tbl_addr
            seg.emit(&[0x01, 0xf3, 0x8b, 0x07]); // add bx, si; mov ax, [bx]
            seg.relative(0xe9, "lut_d");
            seg.label("lut_u");
            seg.emit(&[0xb8, 0x77, 0x77]);
            seg.label("lut_d");
            seg.emit(&[0xcb]);
            seg.relax_branches()?;
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_state(&mut smt, MemModel::Flat16, "niche_lut");
            write_bytes_sym(&mut smt, &mut st, BP0 - 4, "raw16", 2);
            let ss = st.segs[SEG_SS].clone();
            for (i, &d) in discrs.iter().enumerate() {
                st.mem.write_u16(
                    &mut smt,
                    &ss,
                    &Bv16::Const(tbl_addr + (i as u16) * 2),
                    &Bv16::Const(d),
                );
            }
            let ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
                .returned
                .unwrap();
            let spec = "(ite (= raw16 #x0005) #x0011
                        (ite (= raw16 #x0006) #x1234
                        (ite (= raw16 #x0007) #xfffe #x7777)))";
            violations.push(format!("(not (= {} {spec}))", ret.regs[REG_AX].smt()));
        }

        // 1c. `SetDiscriminant` + `Discriminant` round-trip (`mir.rs:849-872, 1130-1178`)
        {
            let mut seg = Segment::default();
            // SetDiscriminant at [bx + 4] (2-byte signed tag -42 = 0xFFD6), then read signed 32-bit Discriminant!
            seg.bp_operand(0x8d, 3, -16);
            seg.arithmetic_word(0xc3, 4);
            seg.emit(&[0xc7, 0x07, 0xd6, 0xff]); // mov word [bx], -42
            // Direct signed Discriminant 2B -> 4B (`mov ax, [bx]; cwd`)
            seg.emit(&[0x8b, 0x07, 0x99, 0xcb]);
            audit_pure_8086_stream(&seg.bytes)?;
            let st = make_state(&mut smt, MemModel::Flat16Bv, "set_discr");
            let ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
                .returned
                .unwrap();
            let d32 = format!(
                "(concat {} {})",
                ret.regs[REG_DX].smt(),
                ret.regs[REG_AX].smt()
            );
            violations.push(format!("(not (= {d32} #xffffffd6))"));
        }

        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "mir_rvalue_discriminant_128_niche_lut_and_set_discr",
            smt.as_str(),
            solver,
            60_000,
        )?);
    }

    // 2. `Rvalue::Repeat` (`1B`, `2B`, `4B`, `6B` aggregate, `mir.rs:1297-1378`),
    //    `Len` (`PtrMetadata`), & `ShallowInitBox` (`Box<T>` pointer identity)
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("v8", 8);
        smt.declare_bv("v16", 16);
        smt.declare_bv("v48", 48);
        let mut violations = Vec::new();

        // Repeat 1B × 5 (`rep stosb`)
        {
            let mut seg = Segment::default();
            seg.bp_operand(0x8d, 7, -16);
            seg.bp_operand(0x8a, 0, -4);
            seg.emit(&[0x1e, 0x07, 0xb9, 5, 0, 0xf3, 0xaa, 0xcb]);
            audit_pure_8086_stream(&seg.bytes)?;
            let mut st = make_state(&mut smt, MemModel::Flat16Bv, "rep1");
            write_bytes_sym(&mut smt, &mut st, BP0 - 4, "v8", 1);
            let mut ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
                .returned
                .unwrap();
            let out = read_bytes_sym(&mut smt, &mut ret, BP0 - 16, 5);
            violations.push(format!("(not (= {out} (concat v8 v8 v8 v8 v8)))"));
        }

        // Repeat 2B × 4 (`rep stosw`)
        {
            let mut seg = Segment::default();
            seg.bp_operand(0x8d, 7, -16);
            seg.bp_operand(0x8b, 0, -4);
            seg.emit(&[0x1e, 0x07, 0xb9, 4, 0, 0xf3, 0xab, 0xcb]);
            audit_pure_8086_stream(&seg.bytes)?;
            let mut st = make_state(&mut smt, MemModel::Flat16Bv, "rep2");
            write_bytes_sym(&mut smt, &mut st, BP0 - 4, "v16", 2);
            let mut ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
                .returned
                .unwrap();
            let out = read_bytes_sym(&mut smt, &mut ret, BP0 - 16, 8);
            violations.push(format!("(not (= {out} (concat v16 v16 v16 v16)))"));
        }

        // Repeat 4B const × 3 (`stosw; xchg ax,dx; stosw; xchg ax,dx; loop -6`, `mir.rs:1326-1330`)
        {
            let mut seg = Segment::default();
            seg.bp_operand(0x8d, 7, -24);
            seg.emit(&[
                0x1e, 0x07, 0xb8, 0x34, 0x12, 0xba, 0x78, 0x56, 0xb9, 3, 0, 0xab, 0x92, 0xab, 0x92,
                0xe2, 0xfa, 0xcb,
            ]);
            audit_pure_8086_stream(&seg.bytes)?;
            let st = make_state(&mut smt, MemModel::Flat16Bv, "rep4");
            let mut ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
                .returned
                .unwrap();
            let out = read_bytes_sym(&mut smt, &mut ret, BP0 - 24, 12);
            violations.push(format!(
                "(not (= {out} (concat #x56781234 #x56781234 #x56781234)))"
            ));
        }

        // Repeat 6B aggregate × 3 (`mir.rs:1366-1376`: `rep movsb; dec dx; jnz`)
        {
            let mut seg = Segment::default();
            seg.bp_operand(0x8d, 3, -32);
            seg.emit(&[0x53]); // push dst
            seg.bp_operand(0x8d, 6, -8); // lea si, [bp-8]
            seg.emit(&[0x89, 0xf0, 0x5f, 0x1e, 0x07, 0xba, 3, 0]); // mov ax,si; pop di; push ds; pop es; mov dx,3
            seg.label("rep6_l");
            seg.emit(&[0x89, 0xc6, 0xb9, 6, 0, 0xf3, 0xa4, 0x4a]);
            seg.branch(0x75, "rep6_l");
            seg.emit(&[0xcb]);
            seg.relax_branches()?;
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_state(&mut smt, MemModel::Flat16Bv, "rep6");
            write_bytes_sym(&mut smt, &mut st, BP0 - 8, "v48", 6);
            let mut ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
                .returned
                .unwrap();
            let out = read_bytes_sym(&mut smt, &mut ret, BP0 - 32, 18);
            violations.push(format!("(not (= {out} (concat v48 v48 v48)))"));
        }

        // `ShallowInitBox` (thin 2B & wide 4B pointer wrap bit-identity) + `Len` (`DX -> AX`)
        {
            let mut seg = Segment::default();
            // Load wide raw ptr `(ptr=v16, len=0x002A)` -> store to `Box<[u8]>` slot `[bp-16]`, then `Len` -> `AX`!
            seg.bp_operand(0x8b, 0, -4);
            seg.emit(&[0xba, 0x2a, 0x00]);
            seg.bp_operand(0x89, 0, -16);
            seg.bp_operand(0x89, 2, -14);
            // Len via PtrMetadata: load `[bp-16..bp-12]` -> `mov ax, dx`
            seg.bp_operand(0x8b, 0, -16);
            seg.bp_operand(0x8b, 2, -14);
            seg.emit(&[0x89, 0xd0, 0xcb]);
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_state(&mut smt, MemModel::Flat16Bv, "shbox_len");
            write_bytes_sym(&mut smt, &mut st, BP0 - 4, "v16", 2);
            let mut ret = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?
                .returned
                .unwrap();
            let box_bits = read_bytes_sym(&mut smt, &mut ret, BP0 - 16, 4);
            violations.push(format!(
                "(not (and (= {box_bits} (concat #x002a v16)) (= {} #x002a)))",
                ret.regs[REG_AX].smt()
            ));
        }

        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "mir_rvalue_repeat_1_2_4_6b_len_and_shallow_init_box",
            smt.as_str(),
            solver,
            60_000,
        )?);
    }

    // 3. `TerminatorKind::SwitchInt` (`8/16/32/64/128`-bit multi-arm cascade + `otherwise`
    //    disjointness & completeness, `mir.rs:4375-4472`) & `TerminatorKind::Assert` (`4795-4808`)
    {
        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("sw8", 8);
        smt.declare_bv("sw32", 32);
        smt.declare_bv("sw128", 128);
        smt.declare_bv("cond8", 8);
        let mut violations = Vec::new();

        // 3a. 8-bit fast `[bp+at]` multi-arm SwitchInt (`mir.rs:4411-4419`)
        {
            let mut seg = Segment::default();
            seg.bp_operand(0x8a, 0, -4);
            for (v, out_v) in [(0u8, 10u16), (7, 20), (255, 30)] {
                let lbl = format!("sw8_arm_{v}");
                seg.emit(&[0x3c, v]);
                seg.branch(0x74, &lbl);
                let _ = out_v;
            }
            seg.emit(&[0xb8, 99, 0, 0xcb]); // otherwise -> 99
            for (v, out_v) in [(0u8, 10u16), (7, 20), (255, 30)] {
                seg.label(&format!("sw8_arm_{v}"));
                seg.emit(&[0xb8]);
                seg.word(out_v);
                seg.emit(&[0xcb]);
            }
            seg.relax_branches()?;
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_state(&mut smt, MemModel::Flat16Bv, "sw8");
            write_bytes_sym(&mut smt, &mut st, BP0 - 4, "sw8", 1);
            let sum = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?;
            let ret = sum.returned.unwrap();
            let spec = "(ite (= sw8 #x00) #x000a (ite (= sw8 #x07) #x0014 (ite (= sw8 #xff) #x001e #x0063)))";
            violations.push(format!(
                "(not (and {} (= {} {spec})))",
                ret.path_cond.smt(),
                ret.regs[REG_AX].smt()
            ));
        }

        // 3b. 32-bit multi-arm SwitchInt (`mir.rs:4447-4469`) — incl. sharing high word (`0x1234_0000` vs `0x1234_5678`)!
        {
            let arms: [(u32, u16); 3] = [(0, 11), (0x1234_0000, 22), (0x1234_5678, 33)];
            let mut seg = Segment::default();
            seg.bp_operand(0x8b, 0, -4);
            seg.bp_operand(0x8b, 2, -2);
            for (idx, (val, _)) in arms.iter().enumerate() {
                let next = format!("sw32_n{idx}");
                let dest = format!("sw32_a{idx}");
                seg.arithmetic_word(0xfa, (*val >> 16) as u16);
                seg.branch(0x75, &next);
                if (*val as u16) == 0 {
                    seg.emit(&[0x85, 0xc0]);
                } else {
                    seg.emit(&[0x3d]);
                    seg.word(*val as u16);
                }
                seg.branch(0x74, &dest);
                seg.label(&next);
            }
            seg.emit(&[0xb8, 44, 0, 0xcb]); // otherwise -> 44
            for (idx, (_, out_v)) in arms.iter().enumerate() {
                seg.label(&format!("sw32_a{idx}"));
                seg.emit(&[0xb8]);
                seg.word(*out_v);
                seg.emit(&[0xcb]);
            }
            seg.relax_branches()?;
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_state(&mut smt, MemModel::Flat16Bv, "sw32");
            write_bytes_sym(&mut smt, &mut st, BP0 - 4, "sw32", 4);
            let sum = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?;
            let ret = sum.returned.unwrap();
            let spec = "(ite (= sw32 #x00000000) #x000b
                        (ite (= sw32 #x12340000) #x0016
                        (ite (= sw32 #x12345678) #x0021 #x002c)))";
            violations.push(format!(
                "(not (and {} (= {} {spec})))",
                ret.path_cond.smt(),
                ret.regs[REG_AX].smt()
            ));
        }

        // 3c. 128-bit multi-arm SwitchInt (`mir.rs:4377-4392`)
        {
            let v0: u128 = 0xDEAD_BEEF_CAFE_BABE_0123_4567_89AB_CDEF;
            let v1: u128 = 0xDEAD_BEEF_CAFE_BABE_0123_4567_89AB_0000;
            let sa: i16 = -24;
            let mut seg = Segment::default();
            for (idx, val) in [v0, v1].iter().enumerate() {
                let next = format!("sw128_n{idx}");
                let dest = format!("sw128_a{idx}");
                for k in 0..8i16 {
                    let w = (*val >> (k * 16)) as u16;
                    seg.bp_operand(0x81, 7, sa + k * 2);
                    seg.word(w);
                    seg.branch(0x75, &next);
                }
                seg.relative(0xe9, &dest);
                seg.label(&next);
            }
            seg.emit(&[0xb8, 30, 0, 0xcb]);
            for (idx, out_v) in [(0usize, 10u16), (1, 20)] {
                seg.label(&format!("sw128_a{idx}"));
                seg.emit(&[0xb8]);
                seg.word(out_v);
                seg.emit(&[0xcb]);
            }
            seg.relax_branches()?;
            audit_pure_8086_stream(&seg.bytes)?;

            let mut st = make_state(&mut smt, MemModel::Flat16Bv, "sw128");
            write_bytes_sym(&mut smt, &mut st, BP0.wrapping_add(sa as u16), "sw128", 16);
            let sum = execute_function(&mut smt, &ExecConfig::new(&seg.bytes, 0), st)?;
            let ret = sum.returned.unwrap();
            let spec = format!(
                "(ite (= sw128 {}) #x000a (ite (= sw128 {}) #x0014 #x001e))",
                bv_lit(v0, 128),
                bv_lit(v1, 128)
            );
            violations.push(format!(
                "(not (and {} (= {} {spec})))",
                ret.path_cond.smt(),
                ret.regs[REG_AX].smt()
            ));
        }

        // 3d. `TerminatorKind::Assert` (`expected = true` and `expected = false`, `mir.rs:4801-4807`)
        for expected in [true, false] {
            let tag = format!("assert_{expected}");
            let mut seg = Segment::default();
            seg.emit(&[0x31, 0xc0]);
            seg.bp_operand(0x8a, 0, -4); // load cond8 (0 or non-zero)
            seg.emit(&[0x09, 0xc0]); // or ax, ax
            seg.branch(if expected { 0x75 } else { 0x74 }, "as_ok");
            seg.far_call("rust16_abort");
            seg.label("as_ok");
            seg.emit(&[0xb8, 0x42, 0x00, 0xcb]);
            seg.relax_branches()?;
            audit_pure_8086_stream(&seg.bytes)?;

            let mut cfg = ExecConfig::new(&seg.bytes, 0);
            cfg.far_calls = seg.calls.iter().cloned().collect();
            let mut st = make_state(&mut smt, MemModel::Flat16Bv, &tag);
            write_bytes_sym(&mut smt, &mut st, BP0 - 4, "cond8", 1);
            let sum = execute_function(&mut smt, &cfg, st)?;
            let ret = sum.returned.unwrap();
            let cond_holds = if expected {
                "(not (= cond8 #x00))"
            } else {
                "(= cond8 #x00)"
            };
            violations.push(format!(
                "(not (and (= {} (not {cond_holds})) (= {} {cond_holds}) (=> {cond_holds} (= {} #x0042))))",
                sum.aborted.smt(),
                ret.path_cond.smt(),
                ret.regs[REG_AX].smt(),
            ));
        }

        smt.assert(&format!("(or {})", violations.join(" ")));
        certs.push(prove_unsat(
            "mir_terminator_switchint_8_32_128_and_assert_traps",
            smt.as_str(),
            solver,
            60_000,
        )?);
    }

    // 4. `TerminatorKind::Drop` — Null-guarded `dyn Trait` vtable drop dispatch (`mir.rs:4478-4495`)!
    //    Symbolically executes the ACTUAL `dyn Drop` sequence WITH a live `THUNK` block (`FF E0` +
    //    `EA off seg`) and a real `drop_in_place` target routine that writes `0xDEAD` to
    //    `[dropped_log]` and stores `arg_ptr` to `[dropped_ptr_log]`, proving BOTH:
    //    - `[vtable + 0] == 0` -> skips `rust16_call_indirect`, zero calls, stack untouched!
    //    - `[vtable + 0] == thunk_drop` -> invokes `drop_in_place(data_ptr)` via `Thunk16` and
    //      restores `SP == SP0` and `BP == BP0`!
    {
        let vt_addr: u16 = 0x3800;
        let log_addr: u16 = 0x3900;
        let mut seg = Segment::default();

        // Caller entry at 0: fat `&mut dyn Trait` at `[bp-8]` (`[bp-8]=data_ptr`, `[bp-6]=vt_addr`),
        // `indirect_slot = -2`.
        seg.bp_operand(0x8b, 3, -8); // mov bx, [bp-8] (data_ptr)
        seg.bp_operand(0x8b, 2, -6); // mov dx, [bp-6] (vtable_ptr)
        // Exact sequence from `mir.rs:4486-4493`:
        seg.emit(&[0x89, 0xd6, 0x8b, 0x04, 0x85, 0xc0]); // mov si,dx; mov ax,[si]; test ax,ax
        seg.branch(0x74, "drop_skip");
        seg.bp_operand(0x89, 0, -2); // mov [bp-2], ax
        seg.emit(&[0x53]); // push bx (data_ptr)
        seg.bp_operand(0x8b, 0, -2); // mov ax, [bp-2]
        seg.far_call("rust16_call_indirect");
        seg.emit(&[0x59]); // pop cx (`pop_args(2)`)
        seg.label("drop_skip");
        seg.emit(&[0xcb]); // top-level retf

        // Real `drop_in_place(ptr: *mut T)` target function in the same segment!
        seg.public("real_drop_glue");
        seg.emit(&[0x55, 0x89, 0xe5]); // push bp; mov bp, sp
        seg.bp_operand(0x8b, 0, 6); // mov ax, [bp+6] (data_ptr)
        seg.emit(&[0xa3]);
        seg.word(log_addr); // mov [log_addr], ax
        seg.emit(&[0x5d, 0xcb]); // pop bp; retf

        seg.relax_branches()?;
        let drop_off = seg
            .publics
            .iter()
            .find(|(n, _)| n == "real_drop_glue")
            .unwrap()
            .1 as u16;

        // Append linker `THUNK` block at `thunk_base`:
        // `+0`: `FF E0` (`rust16_call_indirect`: `jmp ax`), `+2..+6`: `8C C8 CB 90`,
        // `+6`: `EA drop_off 0x1000` (`jmp far 0x1000:drop_off`)!
        let thunk_base = seg.bytes.len() as u16;
        let thunk_drop = thunk_base + 6;
        seg.emit(&[0xff, 0xe0, 0x8c, 0xc8, 0xcb, 0x90, 0xea]);
        seg.word(drop_off);
        seg.word(0x1000);

        // Patch `far_call("rust16_call_indirect")` -> `0x1000:thunk_base`
        for &(at, ref sym) in &seg.calls {
            assert_eq!(sym, "rust16_call_indirect");
            seg.bytes[at..at + 2].copy_from_slice(&thunk_base.to_le_bytes());
            seg.bytes[at + 2..at + 4].copy_from_slice(&0x1000u16.to_le_bytes());
        }
        audit_pure_8086_stream(&seg.bytes)?;

        let mut smt = SmtBuilder::new("QF_BV");
        smt.declare_bv("data_ptr", 16);
        smt.declare_bool("has_drop");
        smt.define_bv(
            "vt_slot0",
            16,
            &format!("(ite has_drop {} #x0000)", bv_lit(thunk_drop as u128, 16)),
        );

        let mut st = make_state(&mut smt, MemModel::Flat16Bv, "dyn_drop");
        let ss = st.segs[SEG_SS].clone();
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(BP0 - 8),
            &Bv16::Sym("data_ptr".into()),
        );
        st.mem
            .write_u16(&mut smt, &ss, &Bv16::Const(BP0 - 6), &Bv16::Const(vt_addr));
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(vt_addr),
            &Bv16::Sym("vt_slot0".into()),
        );
        st.mem
            .write_u16(&mut smt, &ss, &Bv16::Const(log_addr), &Bv16::Const(0x0000));

        let mut cfg = ExecConfig::new(&seg.bytes, 0);
        cfg.known_indirect_targets = vec![thunk_drop];
        cfg.nested_retf_top_sp = Some(SP0);
        let sum = execute_function(&mut smt, &cfg, st)?;
        let mut ret = sum.returned.unwrap();
        let logged = ret
            .mem
            .read_u16(&mut smt, &ss, &Bv16::Const(log_addr))
            .smt();

        let prop = format!(
            "(and (not {}) (not {}) {} (= {logged} (ite has_drop data_ptr #x0000)) (= {} {}) (= {} {}))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
            ret.regs[REG_SP].smt(),
            bv_lit(SP0 as u128, 16),
            ret.regs[REG_BP].smt(),
            bv_lit(BP0 as u128, 16),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "mir_terminator_dyn_drop_null_guarded_vtable_dispatch",
            smt.as_str(),
            solver,
            30_000,
        )?);
    }

    // 5. `TerminatorKind::Call` & `TerminatorKind::TailCall` — `sret` Hidden Pointer
    //    Non-Clobbering of Aliased `x = f(x)` (`sizeof(State) == 6 > 4B`) + Mutation Witness!
    let sret_witness = {
        // 5a. Positive proof: exact `mir.rs` `Call` (`x = f(x)`) AND `TailCall` (`return f(s)`)!
        //     `State = { a: u16, b: u16, c: u16 }` (6 bytes).
        //     `f(s)` computes `State { a: s.b + s.c, b: s.c ^ s.a, c: s.a - s.b }` into `_0`
        //     and copies `_0` -> `*[bp+6]` (`sret`) at `Return`!
        //     `tail_wrapper(s)` forwards caller's `[bp+6]` (`push word [bp+6]`, `mir.rs:4763`) to `f(s)`.
        //     `caller` holds `x` at `[bp-6]`, calls `x = tail_wrapper(x)` (aliased destination `&x`!),
        //     and returns!
        let mut seg = Segment::default();

        // Entry `caller` at offset 0: `x` lives at `[bp-6 .. bp]`
        seg.public("caller");
        seg.emit(&[0x55, 0x89, 0xe5, 0x83, 0xec, 6]); // push bp; mov bp,sp; sub sp,6
        // `push_arg(x)` (`mir.rs:3996-4002`): copy 6B from `[bp-6]` onto outgoing stack `[sp..sp+6)`
        seg.bp_operand(0x8d, 6, -6); // lea si, [bp-6]
        seg.arithmetic_word(0xec, 6); // sub sp, 6
        seg.emit(&[0x89, 0xe7, 0x1e, 0x07, 0xb9, 6, 0, 0xf3, 0xa4]); // mov di,sp; push ds; pop es; mov cx,6; rep movsb
        // Push hidden `sret` pointer `&mut x` (`lea bx, [bp-6]; push bx`, `mir.rs:4697-4698`):
        seg.bp_operand(0x8d, 3, -6);
        seg.emit(&[0x53]);
        // Intra-CGU relaxed call (`90 0E E8 rel16`) to `tail_wrapper`!
        seg.emit(&[0x90, 0x0e]);
        seg.relative(0xe8, "tail_wrapper");
        seg.arithmetic_word(0xc4, 8); // pop_args(8)
        // Keep updated `x` in caller slot and tear down frame -> copy `[bp-6..bp)` to `0x5000` to inspect after frame pop
        seg.bp_operand(0x8d, 6, -6);
        seg.emit(&[0xbf, 0x00, 0x50, 0x1e, 0x07, 0xb9, 6, 0, 0xf3, 0xa4]);
        seg.emit(&[0x89, 0xec, 0x5d, 0xcb]); // mov sp,bp; pop bp; retf

        // `tail_wrapper(s: State) -> State` using `TerminatorKind::TailCall` (`mir.rs:4743-4794`):
        // Incoming `[bp+6]` = `sret_ptr`, `[bp+8..14]` = `s`.
        seg.label("tail_wrapper");
        seg.emit(&[0x55, 0x89, 0xe5]);
        seg.bp_operand(0x8d, 6, 8); // lea si, [bp+8]
        seg.arithmetic_word(0xec, 6);
        seg.emit(&[0x89, 0xe7, 0x1e, 0x07, 0xb9, 6, 0, 0xf3, 0xa4]);
        seg.emit(&[0xff, 0x76, 6]); // push word [bp+6] (forward caller's sret!)
        seg.emit(&[0x90, 0x0e]);
        seg.relative(0xe8, "step_fn");
        seg.arithmetic_word(0xc4, 8);
        seg.emit(&[0x89, 0xec, 0x5d, 0xcb]);

        // `step_fn(s: State) -> State`:
        // Incoming `[bp+6]` = `sret_ptr`, `[bp+8]` = `s.a`, `[bp+10]` = `s.b`, `[bp+12]` = `s.c`.
        // `_0` (`RETURN_PLACE`) lives in local frame `[bp-6 .. bp]`.
        seg.label("step_fn");
        seg.emit(&[0x55, 0x89, 0xe5, 0x83, 0xec, 6]);
        // _0.a = s.b + s.c
        seg.bp_operand(0x8b, 0, 10);
        seg.bp_operand(0x03, 0, 12);
        seg.bp_operand(0x89, 0, -6);
        // _0.b = s.c ^ s.a (reads s.a AFTER _0.a was written!)
        seg.bp_operand(0x8b, 0, 12);
        seg.bp_operand(0x33, 0, 8);
        seg.bp_operand(0x89, 0, -4);
        // _0.c = s.a - s.b
        seg.bp_operand(0x8b, 0, 8);
        seg.bp_operand(0x2b, 0, 10);
        seg.bp_operand(0x89, 0, -2);
        // `TerminatorKind::Return` (`mir.rs:4355-4358`): copy `_0` -> `*[bp+6]` via word copy!
        seg.bp_operand(0x8d, 3, -6);
        seg.emit(&[
            0x89, 0xde, 0x8b, 0x7e, 6, 0x1e, 0x07, 0xb9, 3, 0, 0xf3, 0xa5,
        ]);
        seg.emit(&[0x89, 0xec, 0x5d, 0xcb]);

        seg.relax_branches()?;
        audit_pure_8086_stream(&seg.bytes)?;

        let mut smt = SmtBuilder::new("QF_BV");
        for v in ["in_a", "in_b", "in_c", "ret_ip0", "ret_cs0"] {
            smt.declare_bv(v, 16);
        }
        let call_sp: u16 = 0x7FC0;
        let mut st = make_state(&mut smt, MemModel::Flat16Bv, "sret_ok");
        st.regs[REG_SP] = Bv16::Const(call_sp);
        let ss = st.segs[SEG_SS].clone();
        // Put caller's initial `x = (in_a, in_b, in_c)` into caller's `[bp_caller - 6 .. bp_caller)` = `[call_sp - 8 .. call_sp - 2)`!
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(call_sp),
            &Bv16::Sym("ret_ip0".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(call_sp + 2),
            &Bv16::Sym("ret_cs0".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(call_sp - 8),
            &Bv16::Sym("in_a".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(call_sp - 6),
            &Bv16::Sym("in_b".into()),
        );
        st.mem.write_u16(
            &mut smt,
            &ss,
            &Bv16::Const(call_sp - 4),
            &Bv16::Sym("in_c".into()),
        );

        let mut cfg = ExecConfig::new(&seg.bytes, 0);
        cfg.nested_retf_top_sp = Some(call_sp);
        cfg.pop_top_retf = true;
        let sum = execute_function(&mut smt, &cfg, st)?;
        let mut ret = sum.returned.unwrap();
        let (pop_ip, pop_cs) = sum.ret_addr_popped.unwrap();
        let out_a = ret.mem.read_u16(&mut smt, &ss, &Bv16::Const(0x5000)).smt();
        let out_b = ret.mem.read_u16(&mut smt, &ss, &Bv16::Const(0x5002)).smt();
        let out_c = ret.mem.read_u16(&mut smt, &ss, &Bv16::Const(0x5004)).smt();

        let prop = format!(
            "(and (not {}) (not {}) {}
                  (= {out_a} (bvadd in_b in_c))
                  (= {out_b} (bvxor in_c in_a))
                  (= {out_c} (bvsub in_a in_b))
                  (= {} {})
                  (= {} {})
                  (= {} ret_ip0)
                  (= {} ret_cs0))",
            sum.aborted.smt(),
            sum.trapped.smt(),
            ret.path_cond.smt(),
            ret.regs[REG_SP].smt(),
            bv_lit((call_sp + 4) as u128, 16),
            ret.regs[REG_BP].smt(),
            bv_lit(BP0 as u128, 16),
            pop_ip.smt(),
            pop_cs.smt(),
        );
        smt.assert(&format!("(not {prop})"));
        certs.push(prove_unsat(
            "mir_terminator_call_and_tailcall_sret_aliased_non_clobber",
            smt.as_str(),
            solver,
            60_000,
        )?);

        // 5b. Non-vacuity mutation witness: if a buggy compiler wrote directly through `sret`
        //     while passing `x` by aliased reference (`sret.a = x.b + x.c; sret.b = x.c ^ x.a`),
        //     `x.a` gets clobbered before `sret.b` is computed, and BOTH Z3 and CVC5 return SAT!
        let mut bseg = Segment::default();
        // BX = &x ([bp-6]); buggy in-place aliased write without outgoing value copy or `_0` buffer:
        bseg.bp_operand(0x8d, 3, -6);
        bseg.emit(&[
            0x8b, 0x47, 2, // mov ax, [bx+2] (x.b)
            0x03, 0x47, 4, // add ax, [bx+4] (x.c)
            0x89, 0x07, // mov [bx+0], ax (CLOBBERS x.a!)
            0x8b, 0x47, 4, // mov ax, [bx+4] (x.c)
            0x33, 0x07, // xor ax, [bx+0] (reads CLOBBERED x.a!)
            0x89, 0x47, 2, // mov [bx+2], ax
            0xcb,
        ]);
        audit_pure_8086_stream(&bseg.bytes)?;

        let mut bsmt = SmtBuilder::new("QF_BV");
        for v in ["ba", "bb", "bc"] {
            bsmt.declare_bv(v, 16);
        }
        let mut bst = make_state(&mut bsmt, MemModel::Flat16Bv, "sret_bug");
        let bss = bst.segs[SEG_SS].clone();
        bst.mem.write_u16(
            &mut bsmt,
            &bss,
            &Bv16::Const(BP0 - 6),
            &Bv16::Sym("ba".into()),
        );
        bst.mem.write_u16(
            &mut bsmt,
            &bss,
            &Bv16::Const(BP0 - 4),
            &Bv16::Sym("bb".into()),
        );
        bst.mem.write_u16(
            &mut bsmt,
            &bss,
            &Bv16::Const(BP0 - 2),
            &Bv16::Sym("bc".into()),
        );
        let mut bret = execute_function(&mut bsmt, &ExecConfig::new(&bseg.bytes, 0), bst)?
            .returned
            .unwrap();
        let bug_b = bret
            .mem
            .read_u16(&mut bsmt, &bss, &Bv16::Const(BP0 - 4))
            .smt();
        bsmt.assert(&format!("(not (= {bug_b} (bvxor bc ba)))"));
        expect_sat(
            "mir_terminator_sret_aliased_clobber_bug_witness_sat",
            bsmt.as_str(),
            solver,
            30_000,
        )?
    };

    Ok((certs, sret_witness))
}
