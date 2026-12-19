//! Verification on emitted, relaxed bytes for both isolated and shared
//! division. Every cut uses a real instruction boundary. The register and
//! memory encodings below are the specification, independent of the emitter.
use super::*;

struct Program {
    code: Vec<u8>,
    label: String,
    entry: usize,
    found: usize,
    loop_pc: usize,
    compare: usize,
    sub: usize,
    skip: usize,
    finish: usize,
    sign: usize,
    calls: BTreeMap<usize, String>,
    words: usize,
    signed: bool,
    rem: bool,
    selector: Option<u16>,
}

const SP: u16 = 0x8000;
const BP: u16 = SP - 2;
const B: u16 = BP + 8;
const DEST: u16 = 0x4000;
const HIGH: [usize; 4] = [REG_DX, REG_BX, REG_DI, REG_SI];

#[derive(Clone, Copy, PartialEq)]
enum Frame {
    Inner, // live remainder, DI saved below the selector
    Outer, // DI intact, SI saved
    Exit,  // immediately before RETF
}

/// Unsigned long division of the high words of `a` by a symbolic
/// 16-bit `d`. Return quotient, final remainder, and the hardware fault predicate.
pub(super) fn digit_reference(
    smt: &mut SmtBuilder,
    words: usize,
    skip: usize,
) -> (String, String, String) {
    // Reference divmod recurrence with a full 32-bit quotient per
    // digit. Also check the exact CPU fault predicate at each step.
    // Lean divide_words_each_step_safe proves all these quotients fit.
    let mut q = String::new();
    let mut rem = "#x0000".to_string();
    let mut faults = Vec::new();
    for i in (skip..words).rev() {
        let num = format!("(concat {rem} ((_ extract {} {}) a))", 16 * i + 15, 16 * i);
        let den = "((_ zero_extend 16) d)";
        let qi = format!("spec_q{i}");
        let ri = format!("spec_r{i}");
        smt.define_bv(&qi, 32, &format!("(bvudiv {num} {den})"));
        smt.define_bv(&ri, 16, &format!("((_ extract 15 0) (bvurem {num} {den}))"));
        faults.push(format!("(bvugt {qi} #x0000ffff)"));
        let limb = format!("((_ extract 15 0) {qi})");
        q = if q.is_empty() {
            limb
        } else {
            format!("(concat {q} {limb})")
        };
        rem = ri;
    }
    let fault = format!("(or {})", faults.join(" "));
    (q, rem, fault)
}

impl Program {
    fn new(h: Helper, paired: bool) -> Result<Self, String> {
        use Helper::*;
        let (q, r, name, words, signed) = match h {
            Udiv64 | Urem64 => (Udiv64, Urem64, "__r16_udivrem64", 4, false),
            Sdiv64 | Srem64 => (Sdiv64, Srem64, "__r16_sdivrem64", 4, true),
            Udiv128 | Urem128 => (Udiv128, Urem128, "__r16_udivrem128", 8, false),
            Sdiv128 | Srem128 => (Sdiv128, Srem128, "__r16_sdivrem128", 8, true),
            _ => return Err("expected a 64/128-bit div/rem helper".into()),
        };
        let rem = h == r;
        let seg = if paired {
            let mut seg = Segment::default();
            live_helpers::emit_all(&[q, r].into_iter().collect(), &mut seg);
            seg.relax_branches()?;
            seg
        } else {
            relaxed_helper(h)?
        };
        let entry_of = |sym: &str| {
            seg.publics
                .iter()
                .find(|(s, _)| s == sym)
                .map(|p| p.1)
                .ok_or_else(|| format!("missing symbol {sym}"))
        };
        let selector = if paired {
            // EA far must enter the common body without another return address.
            let pc = entry_of(h.symbol())?;
            let sel = if rem {
                if words == 4 { 8 } else { -16 }
            } else {
                8 + words as i16 * 2
            } as u16;
            let [lo, hi] = sel.to_le_bytes();
            if seg.bytes.get(pc..pc + 8) != Some(&[0xb9, lo, hi, 0xea, 0, 0, 0, 0])
                || seg.relocs.len() != 2
                || !seg.relocs.iter().any(|r| {
                    r.offset == pc + 4
                        && r.kind == rust16::machine::RelocKind::Far32
                        && r.symbol == name
                        && r.addend == 0
                })
            {
                return Err(format!("bad tail entry for {}", h.symbol()));
            }
            Some(sel)
        } else {
            None
        };
        let core = if paired { name } else { h.symbol() };
        let entry = entry_of(core)?;
        let [
            found,
            word,
            prefix,
            loop_pc,
            compare,
            sub,
            skip,
            finish,
            sign,
        ] = [
            "found", "word", "prefix", "loop", "compare", "sub", "skip", "finish", "sign",
        ]
        .map(|tag| seg.label_offset(&format!("{core}/{tag}")));
        let (code, _, calls) = helper_artifact(h, seg)?;
        let cuts = [
            entry,
            found,
            word,
            prefix,
            loop_pc,
            compare,
            sub,
            skip,
            finish,
            sign,
            code.len(),
        ];
        let mut boundaries = BTreeSet::from([code.len()]);
        crate::x86_sym::walk_pure_8086(&code, |pc, _| {
            boundaries.insert(pc);
        })?;
        if !cuts.windows(2).all(|p| p[0] < p[1])
            || !cuts.iter().all(|p| boundaries.contains(p))
            || calls.len() != 1
            || !calls.values().any(|s| s == "rust16_abort")
        {
            return Err("bad division cut points or abort relocation".into());
        }
        // Both the short and inverted-near forms must go back to the
        // first SHL when the decremented counter is nonzero.
        let disp = match &code[skip..finish] {
            [0x49, 0x75, d] => *d as i8 as isize,
            [0x49, 0x74, 0x03, 0xe9, lo, hi] => i16::from_le_bytes([*lo, *hi]) as isize,
            _ => return Err("missing counter decrement and back edge".into()),
        };
        if finish.checked_add_signed(disp) != Some(loop_pc) {
            return Err("incorrect restoring-loop target".into());
        }
        let label = format!("{}{}", h.symbol(), if paired { "_paired" } else { "" });
        Ok(Self {
            code,
            label,
            loop_pc,
            compare,
            sub,
            finish,
            sign,
            skip,
            entry,
            found,
            calls,
            words,
            signed,
            rem,
            selector,
        })
    }

    fn quotient(&self) -> bool {
        !self.rem || self.selector.is_some()
    }
    fn remainder(&self) -> bool {
        self.rem || self.selector.is_some()
    }
    fn bits(&self) -> u32 {
        self.words as u32 * 16
    }
    fn bytes(&self) -> u16 {
        self.words as u16 * 2
    }
    fn a(&self) -> u16 {
        B + self.bytes()
    }
    fn r(&self) -> u16 {
        if self.words == 4 { B } else { BP - 16 }
    }
    fn sign_word(&self) -> u16 {
        BP.min(self.r()) - 2
    }
    fn si_word(&self) -> u16 {
        self.sign_word() - 2 * self.signed as u16
    }
    fn sp(&self) -> u16 {
        self.si_word() - 2 * self.selector.is_some() as u16
    }

    fn initial(&self, smt: &mut SmtBuilder, frame: Option<Frame>) -> CpuState {
        let inner = frame == Some(Frame::Inner);
        let mut st = make_initial_state_bv(
            smt,
            if frame.is_some() {
                self.sp() - 2 * inner as u16
            } else {
                SP
            },
        );
        let mut put = |smt: &mut SmtBuilder, off, word| {
            st.mem
                .write_u16(smt, &st.segs[SEG_SS], &Bv16::Const(off), &word)
        };
        for (addr, name) in [(SP, "ip0"), (SP + 2, "cs0")] {
            smt.declare_bv(name, 16);
            put(smt, addr, Bv16::Sym(name.into()));
        }
        put(smt, BP + 6, Bv16::Const(DEST));
        if frame.is_some() {
            st.regs[REG_BP] = Bv16::Const(BP);
            put(smt, BP, Bv16::Sym("bp0".into()));
            put(smt, self.si_word(), Bv16::Sym("si0".into()));
            // The saved SI need not equal the live scratch register.
            smt.declare_bv("si_in", 16);
            st.regs[REG_SI] = Bv16::Sym("si_in".into());
            if inner {
                put(smt, self.sp() - 2, Bv16::Sym("di0".into()));
            }
            if self.signed {
                smt.declare_bv("sign_w", 16);
                put(smt, self.sign_word(), Bv16::Sym("sign_w".into()));
            }
            if let Some(v) = self.selector {
                put(smt, self.sp(), Bv16::Const(v));
            }
        } else if let Some(v) = self.selector {
            st.regs[REG_CX] = Bv16::Const(v);
        }
        st
    }

    fn frame_check(
        &self,
        smt: &mut SmtBuilder,
        st: &mut CpuState,
        frame: Frame,
    ) -> Result<String, String> {
        let mut checks = Vec::new();
        // Flat16Bv records every byte address touched. A write or a read
        // outside the stack frame or the final return slot is an error.
        for &addr in st.mem.overlay.keys() {
            if !(u32::from(self.sp() - 2)..u32::from(self.a() + self.bytes())).contains(&addr)
                && !(frame == Frame::Exit
                    && (u32::from(DEST)..u32::from(DEST + self.bytes())).contains(&addr))
            {
                return Err(format!(
                    "{} touched byte {addr:#x} outside its frame",
                    self.label
                ));
            }
        }
        let mut check = |offset, val: &str| {
            let w = st.mem.read_u16(smt, &st.segs[SEG_SS], &Bv16::Const(offset));
            checks.push(format!("(= {} {val})", w.smt()));
        };
        check(SP, "ip0");
        check(SP + 2, "cs0");
        check(BP + 6, "#x4000");
        if frame != Frame::Exit {
            check(BP, "bp0");
            check(self.si_word(), "si0");
            if let Some(v) = self.selector {
                check(self.sp(), &bv_lit(v as u128, 16));
            }
            if self.signed {
                check(self.sign_word(), "sign_w");
            }
            if frame == Frame::Inner {
                check(self.sp() - 2, "di0");
            }
        }
        let (sp, bp) = match frame {
            Frame::Inner => (self.sp() - 2, "#x7ffe"),
            Frame::Outer => (self.sp(), "#x7ffe"),
            Frame::Exit => (SP, "bp0"),
        };
        checks.push(format!("(= {} {bp}) (= {} #x{sp:04x}) (= {} #x2000) (= {} #x2000) (= {} #x2000) (= {} f0_df) (= {} f0_if)",
            st.regs[REG_BP].smt(), st.regs[REG_SP].smt(), st.segs[SEG_DS].smt(), st.segs[SEG_SS].smt(),
            st.segs[SEG_ES].smt(),st.flags.df.smt(),st.flags.if_.smt()));
        if frame != Frame::Inner {
            checks.push(format!("(= {} di0)", st.regs[REG_DI].smt()));
        }
        if frame == Frame::Exit {
            checks.push(format!("(= {} si0)", st.regs[REG_SI].smt()));
        }
        Ok(format!("(and {})", checks.join(" ")))
    }

    // The synthetic RETF marks an observation point. No real return is
    // removed from the epilogue. The execution bound is itself checked.
    fn observe(
        &self,
        smt: &mut SmtBuilder,
        st: CpuState,
        (code, pc): (&[u8], usize),
        frame: Frame,
        abort: &str,
        fault: &str,
    ) -> Result<(CpuState, String), String> {
        let mut cfg = ExecConfig::new(code, pc);
        cfg.far_calls = self.calls.clone();
        cfg.max_backedge_visits = Some(self.words);
        let result = execute_function(smt, &cfg, st)
            .map_err(|e| format!("{} at {pc:x}: {e}", self.label))?;
        let mut state = result.returned.ok_or("no path to division cut")?;
        let abi = self.frame_check(smt, &mut state, frame)?;
        let ok = format!(
            "(and (= {} {abort}) (= {} (not {abort})) (= {} {fault}) (not {}) (=> (not {abort}) {abi}))",
            result.aborted.smt(),
            state.path_cond.smt(),
            result.trapped.smt(),
            result.unroll_overflow.smt()
        );
        Ok((state, ok))
    }

    fn cut(&self, end: usize) -> Vec<u8> {
        let mut code = self.code[..end].to_vec();
        code.push(0xcb);
        code
    }

    fn obligation(
        &self,
        stage: &str,
        mut smt: SmtBuilder,
        post: &str,
    ) -> Result<Obligation, String> {
        smt.assert(&format!("(not {post})"));
        Ok(Obligation {
            name: format!("{}/{stage}", self.label),
            smt,
        })
    }

    fn setup(&self) -> Result<Obligation, String> {
        let bits = self.bits();
        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = self.initial(&mut smt, None);
        for (addr, name) in [(self.a(), "a"), (B, "b")] {
            smt.declare_bv(name, bits);
            write_wide_sym(&mut smt, &mut st, addr, name, self.words);
        }
        if self.signed {
            let src = if self.rem { "a" } else { "(bvxor a b)" };
            smt.define_bv(
                "sign_w",
                16,
                &format!("((_ extract {} {}) {src})", bits - 1, bits - 16),
            );
        }
        let zero = bv_lit(0, bits);
        let abs = |v: &str| {
            if self.signed {
                format!("(ite (bvslt {v} {zero}) (bvneg {v}) {v})")
            } else {
                v.to_string()
            }
        };
        smt.define_bv("ma", bits, &abs("a"));
        smt.define_bv("mb", bits, &abs("b"));
        let abort = format!("(= b {zero})");
        let (mut ret, ok) = self.observe(
            &mut smt,
            st,
            (&self.cut(self.found), self.entry),
            Frame::Outer,
            &abort,
            "false",
        )?;
        let a = read_wide_sym(&mut smt, &mut ret, self.a(), self.words);
        let b = read_wide_sym(&mut smt, &mut ret, B, self.words);
        let mut index = "#x0000".to_string();
        for k in 1..self.words {
            index = format!(
                "(ite (= ((_ extract {} {}) mb) #x0000) {index} #x{:04x})",
                16 * k + 15,
                16 * k,
                2 * k
            );
        }
        // Prove the premises of the two mathematical recurrences as
        // explicit bounds, in addition to the exact scan index.
        let mut cases = Vec::new();
        let si = ret.regs[REG_SI].smt();
        for k in 0..self.words {
            let min = bv_lit(1_u128 << (16 * k), bits);
            let max = bv_lit(u128::MAX >> (128 - 16 * (k + 1)), bits);
            cases.push(format!(
                "(and (= {si} #x{:04x}) (bvuge mb {min}) (bvule mb {max}))",
                2 * k
            ));
        }
        let bound = format!("(or {})", cases.join(" "));
        let init = if self.words == 8 {
            format!(
                "(= {} {zero})",
                read_wide_sym(&mut smt, &mut ret, self.r(), self.words)
            )
        } else {
            "true".into()
        };
        let post = format!(
            "(and {ok} (=> (not {abort}) (and (= {a} ma) (= {b} mb) {init} {bound} (= {} #x0000) (= {} {index}))))",
            ret.regs[REG_DX].smt(),
            ret.regs[REG_SI].smt()
        );
        self.obligation("setup_scan", smt, &post)
    }

    fn scan_exit(&self, smt: &mut SmtBuilder, k: usize) -> CpuState {
        let mut st = self.initial(smt, Some(Frame::Outer));
        st.regs[REG_SI] = Bv16::Const(2 * k as u16);
        st.regs[REG_DX] = Bv16::Const(0);
        smt.declare_bv("a", self.bits());
        write_wide_sym(smt, &mut st, self.a(), "a", self.words);
        if self.words == 8 {
            write_wide_sym(smt, &mut st, self.r(), &bv_lit(0, self.bits()), self.words);
        }
        st
    }

    // Low half (128 only) in memory and the high four words in registers.
    fn read_r(&self, smt: &mut SmtBuilder, st: &mut CpuState) -> String {
        let [lo, mid, hi, top] = HIGH.map(|r| st.regs[r].smt());
        let upper = format!("(concat {top} (concat {hi} (concat {mid} {lo})))");
        if self.words == 4 {
            upper
        } else {
            format!("(concat {upper} {})", read_wide_sym(smt, st, self.r(), 4))
        }
    }

    fn prefix(&self, k: usize) -> Result<Obligation, String> {
        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = self.scan_exit(&mut smt, k);
        let bits = self.bits();
        smt.declare_bv("b", bits);
        write_wide_sym(&mut smt, &mut st, B, "b", self.words);
        let (mut ret, ok) = self.observe(
            &mut smt,
            st,
            (&self.cut(self.loop_pc), self.found),
            Frame::Inner,
            "false",
            "false",
        )?;
        let a = read_wide_sym(&mut smt, &mut ret, self.a(), self.words);
        let b = read_wide_sym(&mut smt, &mut ret, B, self.words);
        let r = self.read_r(&mut smt, &mut ret);
        let remaining = 16 * (self.words - k);
        let post = format!(
            "(and {ok} (= {b} b) (= {a} (bvshl a {})) (= {r} (bvlshr a {})) (= {} #x{remaining:04x}))",
            bv_lit((16 * k) as u128, bits),
            bv_lit(remaining as u128, bits),
            ret.regs[REG_CX].smt()
        );
        self.obligation(&format!("prefix_{k}"), smt, &post)
    }

    fn digit_path(&self) -> Result<Obligation, String> {
        let bits = self.bits();
        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = self.scan_exit(&mut smt, 0);
        smt.declare_bv("d", 16);
        smt.define_bv("b", bits, &format!("((_ zero_extend {}) d)", bits - 16));
        write_wide_sym(&mut smt, &mut st, B, "b", self.words);
        smt.assert("(distinct d #x0000)");
        let (q, rem, fault) = digit_reference(&mut smt, self.words, 0);
        let (mut ret, ok) = self.observe(
            &mut smt,
            st,
            (&self.cut(self.sign), self.found),
            Frame::Outer,
            "false",
            &fault,
        )?;
        let a = read_wide_sym(&mut smt, &mut ret, self.a(), self.words);
        let b = read_wide_sym(&mut smt, &mut ret, B, self.words);
        let r = read_wide_sym(&mut smt, &mut ret, self.r(), self.words);
        let ra = format!("((_ zero_extend {}) {rem})", bits - 16);
        let expected_b = if self.words == 4 && self.remainder() {
            ra.as_str()
        } else {
            "b"
        };
        let expected_a = if self.quotient() { q.as_str() } else { "a" };
        let rc = if self.remainder() {
            format!("(= {r} {ra})")
        } else {
            "true".into()
        };
        let post = format!(
            "(and {ok} (= {b} {expected_b}) (= {a} {expected_a}) {rc} (= {} {rem}))",
            ret.regs[REG_DX].smt()
        );
        self.obligation("all_word_digits", smt, &post)
    }

    fn loop_state(&self, smt: &mut SmtBuilder) -> CpuState {
        let mut st = self.initial(smt, Some(Frame::Inner));
        let bits = self.bits();
        for v in ["a", "b", "r"] {
            smt.declare_bv(v, bits);
        }
        smt.declare_bv("count", 16);
        st.regs[REG_CX] = Bv16::Sym("count".into());
        write_wide_sym(smt, &mut st, self.a(), "a", self.words);
        write_wide_sym(smt, &mut st, B, "b", self.words);
        if self.words == 8 {
            write_wide_sym(smt, &mut st, self.r(), "r", 4);
        }
        for (i, reg) in HIGH.into_iter().enumerate() {
            let lo = 16 * (self.words - 4 + i);
            let name = format!("r_high{i}");
            smt.define_bv(&name, 16, &format!("((_ extract {} {lo}) r)", lo + 15));
            st.regs[reg] = Bv16::Sym(name);
        }
        st
    }

    fn step(&self, part: Step) -> Result<Obligation, String> {
        let mut smt = SmtBuilder::new("QF_BV");
        let st = self.loop_state(&mut smt);
        let bits = self.bits();
        let zero = bv_lit(0, bits);
        let one = bv_lit(1, bits);
        let half = bv_lit(1u128 << (bits - 1), bits);
        let digit = bits - 1;
        let shifted_r = format!(
            "(bvor (bvshl r {one}) ((_ zero_extend {digit}) ((_ extract {digit} {digit}) a)))"
        );
        let shifted_a = format!("(bvshl a {one})");
        let input = format!("(and (bvugt b {zero}) (bvult r b) (bvult r {half}))");
        let below_twice = |v: &str| {
            format!(
                "(bvult ((_ zero_extend 1) {v}) (bvshl ((_ zero_extend 1) b) {}))",
                bv_lit(1, bits + 1)
            )
        };
        let even = |v: &str| format!("(= (bvand {v} {one}) {zero})");
        let set_q = |a: &str| {
            if self.quotient() {
                format!("(bvor {a} {one})")
            } else {
                a.into()
            }
        };
        let (pc, code) = match part {
            Step::All | Step::Subtract => {
                let code = self.cut(self.skip + 1); // include the real DEC
                // No synthetic substitution for the real subtraction or DEC.
                let start = if matches!(part, Step::All) {
                    self.loop_pc
                } else {
                    self.sub
                };
                (start, code)
            }
            Step::Shift => (self.loop_pc, self.cut(self.compare)),
            Step::Compare => {
                // AX is scratch. Use it to tag the two outgoing edges, before
                // executing SUB or DEC. Neither instruction needs the old AX.
                let mut code = self.code[..self.skip].to_vec();
                code[self.sub..self.sub + 4].copy_from_slice(&[0xb8, 1, 0, 0xcb]);
                code.extend_from_slice(&[0xb8, 0, 0, 0xcb]);
                (self.compare, code)
            }
        };
        let (mut ret, ok) =
            self.observe(&mut smt, st, (&code, pc), Frame::Inner, "false", "false")?;
        let a = read_wide_sym(&mut smt, &mut ret, self.a(), self.words);
        let b = read_wide_sym(&mut smt, &mut ret, B, self.words);
        let r = self.read_r(&mut smt, &mut ret);
        let (pre, expected_a, expected_r, extra) = match part {
            Step::All => {
                let take = format!("(bvuge {shifted_r} b)");
                (
                    input,
                    format!("(ite {take} {} {shifted_a})", set_q(&shifted_a)),
                    format!("(ite {take} (bvsub {shifted_r} b) {shifted_r})"),
                    format!("(bvult {r} b)"),
                )
            }
            Step::Shift => (
                input,
                shifted_a,
                shifted_r,
                format!("(and {} {})", even(&a), below_twice(&r)),
            ),
            Step::Compare => (
                "true".into(),
                "a".into(),
                "r".into(),
                format!(
                    "(= {} (ite (bvuge r b) #x0001 #x0000))",
                    ret.regs[REG_AX].smt()
                ),
            ),
            Step::Subtract => (
                format!("(and (bvuge r b) {} {})", below_twice("r"), even("a")),
                set_q("a"),
                "(bvsub r b)".into(),
                format!("(bvult {r} b)"),
            ),
        };
        let count = if matches!(part, Step::All | Step::Subtract) {
            "(bvsub count #x0001)"
        } else {
            "count"
        };
        let post = format!(
            "(=> {pre} (and {ok} (= {b} b) (= {a} {expected_a}) (= {r} {expected_r}) (= {} {count}) {extra}))",
            ret.regs[REG_CX].smt()
        );
        self.obligation(&format!("loop_{part:?}"), smt, &post)
    }

    fn finish(&self) -> Result<Obligation, String> {
        let mut smt = SmtBuilder::new("QF_BV");
        let st = self.loop_state(&mut smt);
        let (mut ret, ok) = self.observe(
            &mut smt,
            st,
            (&self.cut(self.sign), self.finish),
            Frame::Outer,
            "false",
            "false",
        )?;
        let a = read_wide_sym(&mut smt, &mut ret, self.a(), self.words);
        let r = read_wide_sym(&mut smt, &mut ret, self.r(), self.words);
        let b = read_wide_sym(&mut smt, &mut ret, B, self.words);
        let rc = if self.remainder() {
            format!("(= {r} r)")
        } else {
            "true".into()
        };
        let expected_b = if self.words == 4 && self.remainder() {
            "r"
        } else {
            "b"
        };
        let post = format!("(and {ok} (= {b} {expected_b}) (= {a} a) {rc})");
        self.obligation("spill_remainder", smt, &post)
    }

    fn result(&self) -> Result<Obligation, String> {
        let mut smt = SmtBuilder::new("QF_BV");
        let mut st = self.initial(&mut smt, Some(Frame::Outer));
        for (off, v) in [(self.a(), "q"), (self.r(), "r")] {
            smt.declare_bv(v, self.bits());
            write_wide_sym(&mut smt, &mut st, off, v, self.words);
        }
        let (mut ret, ok) = self.observe(
            &mut smt,
            st,
            (&self.code, self.sign),
            Frame::Exit,
            "false",
            "false",
        )?;
        let actual = read_wide_sym(&mut smt, &mut ret, DEST, self.words);
        let src = if self.rem { "r" } else { "q" };
        let expected = if self.signed {
            format!("(ite (bvslt sign_w #x0000) (bvneg {src}) {src})")
        } else {
            src.to_string()
        };
        let post = format!("(and {ok} (= {actual} {expected}))");
        self.obligation("result_sign_and_abi", smt, &post)
    }
}

#[derive(Debug, Clone, Copy)]
enum Step {
    All,
    Shift,
    Compare,
    Subtract,
}

struct Obligation {
    name: String,
    smt: SmtBuilder,
}

impl Obligation {
    fn prove(self, solver: SolverKind) -> Result<ProofCert, String> {
        prove_unsat(&self.name, self.smt.as_str(), solver, 60_000)
    }
    fn witness(self, solver: SolverKind, tag: &str) -> Result<ProofCert, String> {
        crate::smt::prove_non_vacuous(
            &format!("{}/mutated_{tag}", self.name),
            self.smt.as_str(),
            solver,
            30_000,
        )
    }
}

pub(super) fn verify(helper: Helper, solver: SolverKind) -> Result<ProofCert, String> {
    let mut certs = Vec::new();
    for paired in [false, true] {
        let p = Program::new(helper, paired)?;
        certs.push(p.setup()?.prove(solver)?);
        certs.push(p.digit_path()?.prove(solver)?);
        for k in 1..p.words {
            certs.push(p.prefix(k)?.prove(solver)?);
        }
        if p.words == 4 {
            certs.push(p.step(Step::All)?.prove(solver)?);
        } else {
            for part in [Step::Shift, Step::Compare, Step::Subtract] {
                certs.push(p.step(part)?.prove(solver)?);
            }
        }
        certs.push(p.finish()?.prove(solver)?);
        certs.push(p.result()?.prove(solver)?);
    }
    Ok(ProofCert {
        obligation: format!(
            "{}/{} live division obligations",
            helper.symbol(),
            certs.len()
        ),
        solvers: certs[0].solvers.clone(),
        elapsed: certs.iter().map(|c| c.elapsed).sum(),
    })
}

// Negative controls change instructions on actual instruction boundaries.
// A decode error, timeout, or failed proof is not a witness. Both solvers
// must exhibit a satisfiable violation of the very same postcondition.
pub(super) fn mutations(solver: SolverKind) -> Result<Vec<ProofCert>, String> {
    use Helper::*;
    let mut certs = Vec::new();
    let mut change = |helper,
                      paired,
                      from: &[u8],
                      to: &[u8],
                      stage: fn(&Program) -> Result<Obligation, String>,
                      tag|
     -> Result<(), String> {
        let mut p = Program::new(helper, paired)?;
        let mut sites = Vec::new();
        crate::x86_sym::walk_pure_8086(&p.code, |i, j| {
            if &p.code[i..j] == from {
                sites.push(i);
            }
        })?;
        if sites.len() != 1 || from.len() != to.len() {
            return Err(format!("mutation {tag} no longer matches one instruction"));
        }
        let i = sites[0];
        p.code[i..i + to.len()].copy_from_slice(to);
        audit_pure_8086_stream(&p.code)?;
        certs.push(stage(&p)?.witness(solver, tag)?);
        Ok(())
    };
    change(
        Sdiv64,
        true,
        &[0x33, 0x46, 14],
        &[0x0b, 0x46, 14],
        Program::setup,
        "wrong_sign",
    )?;
    change(
        Udiv64,
        false,
        &[0xf7, 0xf3],
        &[0xf7, 0xf2],
        Program::digit_path,
        "div_by_dx",
    )?;
    change(
        Udiv128,
        true,
        &[0xb9, 128, 0],
        &[0xb9, 127, 0],
        |p| p.prefix(7),
        "short_prefix_count",
    )?;
    change(
        Udiv64,
        false,
        &[0xd1, 0xd2],
        &[0xd1, 0xe2],
        |p| p.step(Step::All),
        "dropped_carry",
    )?;
    change(
        Urem64,
        false,
        &[0x13, 0x5e, 10],
        &[0x03, 0x5e, 10],
        |p| p.step(Step::All),
        "wrong_add_back",
    )?;
    change(
        Urem128,
        true,
        &[0x1b, 0x56, 16],
        &[0x2b, 0x56, 16],
        |p| p.step(Step::Subtract),
        "lost_borrow",
    )?;
    change(
        Srem128,
        true,
        &[0x89, 0x76, 254],
        &[0x89, 0x7e, 254],
        Program::finish,
        "wrong_spill",
    )?;
    change(
        Urem64,
        false,
        &[0xbe, 8, 0],
        &[0xbe, 16, 0],
        Program::result,
        "wrong_source",
    )?;
    change(
        Udiv128,
        false,
        &[0x5e],
        &[0x5a],
        Program::result,
        "clobber_si",
    )?;
    let mut p = Program::new(Srem64, true)?;
    p.selector = Some(p.a() - BP);
    certs.push(p.result()?.witness(solver, "misrouted_entry")?);
    Ok(certs)
}
