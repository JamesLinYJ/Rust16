use super::consts::DataCollector;
use super::helpers::Helper;
use super::intrinsics;
use super::layout::{Slots, address, is_signed, is_simple_bp_place, layout, tag_value, transfer};
use super::product::{self, Cost, Form};
use super::softfloat::SoftFloatHelper;
use rust16::host_omf::RelocKind;
use rust16::machine::Segment;
use rustc_abi::{ExternAbi, FieldIdx, TagEncoding, VariantIdx, Variants};
use rustc_middle::mir::interpret::{GlobalAlloc, Scalar};
use rustc_middle::ty::adjustment::PointerCoercion;
use rustc_middle::ty::layout::{LayoutCx, TyAndLayout};
use rustc_middle::{
    mir::*,
    ty::{self, Instance, InstanceKind, ShimKind, Ty, TyCtxt},
};
use std::collections::BTreeSet;

pub use super::address::MemBase;
use super::address::{self as addressing, Index};

/// Stamp-safe intra-BB `BX` pointer cache: valid ONLY while `code.bytes.len() == valid_at_len`.
/// Any un-instrumented emission (calls, branches, labels, `scale_index`, helpers, `mov bx, ...`)
/// advances `code.bytes.len()` and auto-invalidates the cache with zero risk of stale values.
#[derive(Clone, Copy, Debug)]
struct BxCache {
    bp_off: i16,
    addr_taken: bool,
    valid_at_len: usize,
}

pub struct Frame<'a, 'tcx> {
    pub tcx: TyCtxt<'tcx>,
    pub body: &'a Body<'tcx>,
    pub code: &'a mut Segment,
    pub consts: &'a mut DataCollector<'tcx>,
    pub helpers: &'a mut BTreeSet<Helper>,
    pub softfloat: &'a mut BTreeSet<SoftFloatHelper>,
    pub enable_x87: bool,
    pub keep_paths: bool,
    pub sqrt_fallbacks: &'a mut (Option<String>, Option<String>),
    pub queue: &'a mut Vec<Instance<'tcx>>,
    pub cpu: u16,
    pub(crate) tune: crate::opt::Tuning,
    pub slots: Slots,
    addr_taken: &'a [bool],
    fn_name: String,
    label_seq: usize,
    peep_start: usize,
    register_spans: Vec<super::peephole::RegisterSpan>,
    dead_at_exit: u128,
    dead_indices: u8,
    peep_in_cfg: bool,
    bx_cache: Option<BxCache>,
}

impl<'tcx> Frame<'_, 'tcx> {
    #[inline]
    pub fn reg_place(&self, p: Place<'tcx>) -> Option<u8> {
        if p.projection.is_empty() && !self.slots.reg_is32[p.local.as_usize()] {
            self.slots.reg_alloc[p.local.as_usize()]
        } else {
            None
        }
    }

    #[inline]
    pub fn reg32_place(&self, p: Place<'tcx>) -> Option<u8> {
        if p.projection.is_empty() && self.slots.reg_is32[p.local.as_usize()] {
            self.slots.reg_alloc[p.local.as_usize()]
        } else {
            None
        }
    }

    // The address and scaling sequences write SI only. Even with a live
    // ESI, its high word is unchanged by a 16-bit scratch operation.
    #[inline]
    fn push_index(&mut self) {
        super::saves::Saves::index(self.slots.uses_si).push(self.code);
    }

    #[inline]
    fn pop_index(&mut self) {
        super::saves::Saves::index(self.slots.uses_si).pop(self.code);
    }

    pub fn emit_label(&mut self, name: &str) {
        self.flush_peephole();
        self.peep_in_cfg = true;
        self.code.label(name);
    }

    pub fn emit_branch(&mut self, cc: u8, target: &str) {
        self.flush_peephole();
        self.peep_in_cfg = true;
        self.code.branch(cc, target);
    }

    pub fn emit_jmp(&mut self, target: &str) {
        self.flush_peephole();
        self.peep_in_cfg = true;
        self.code.relative(0xe9, target);
    }

    #[inline]
    fn bx_cache_valid(&self) -> bool {
        self.bx_cache
            .is_some_and(|c| c.valid_at_len == self.code.bytes.len())
    }

    #[inline]
    fn keep_bx_cache(&mut self, was_valid: bool) {
        if was_valid && let Some(c) = &mut self.bx_cache {
            c.valid_at_len = self.code.bytes.len();
        }
    }

    #[inline]
    fn keep_bx_cache_after_bp_store(&mut self, was_valid: bool, off: i16, len: u64) {
        if was_valid && let Some(c) = &mut self.bx_cache {
            let s0 = i32::from(off);
            let s1 = s0 + len as i32;
            let c0 = i32::from(c.bp_off);
            let c1 = c0 + 2;
            if s1 <= c0 || c1 <= s0 {
                c.valid_at_len = self.code.bytes.len();
            } else {
                self.bx_cache = None;
            }
        }
    }

    #[inline]
    fn keep_bx_cache_after_mem_store(&mut self, was_valid: bool, base: MemBase, len: u64) {
        match base {
            MemBase::Bp(off) => self.keep_bx_cache_after_bp_store(was_valid, off, len),
            MemBase::Reg(_, _) | MemBase::Indexed(_, _) => {
                if was_valid && let Some(c) = &mut self.bx_cache {
                    if !c.addr_taken {
                        c.valid_at_len = self.code.bytes.len();
                    } else {
                        self.bx_cache = None;
                    }
                }
            }
        }
    }

    pub fn flush_peephole(&mut self) {
        self.optimize_span(0, 0);
    }

    /// Only after the last operand of this terminator has been consumed.
    fn finish_block(&mut self) {
        self.optimize_span(self.dead_at_exit, self.dead_indices);
    }

    pub(crate) fn register_span(&mut self, start: usize, clobbers: u8) {
        if !self.peep_in_cfg && self.tune.peephole_rounds != 0 {
            self.register_spans.push(super::peephole::RegisterSpan {
                start,
                end: self.code.bytes.len(),
                clobbers,
            });
        }
    }

    fn optimize_span(&mut self, dead: u128, dead_indices: u8) {
        use super::peephole::{optimize_exit, optimize_tail, optimize_with_limit};
        self.bx_cache = None;
        if !self.peep_in_cfg {
            match (self.tune.peephole_rounds, dead) {
                (0, _) => {}
                (n, _) if dead_indices != 0 || !self.register_spans.is_empty() => {
                    super::peephole::optimize_block(
                        self.code,
                        self.peep_start,
                        dead,
                        dead_indices,
                        n,
                        &mut self.register_spans,
                    );
                    self.register_spans.clear();
                }
                (4, 0) => optimize_tail(self.code, self.peep_start),
                (4, _) => optimize_exit(self.code, self.peep_start, dead),
                (n, _) => optimize_with_limit(self.code, self.peep_start, dead, n),
            }
            self.peep_start = self.code.bytes.len();
        }
    }

    pub fn fresh_label(&mut self, tag: &str) -> String {
        self.flush_peephole();
        self.peep_in_cfg = true;
        let id = self.label_seq;
        self.label_seq += 1;
        format!("{}/{tag}_{id}", self.fn_name)
    }

    pub fn load_caller_location(&mut self, source_info: SourceInfo) -> Result<(), String> {
        enum LocSource {
            Slot(i16),
            Span(rustc_span::Span),
        }
        let loc = self.body.caller_location_span(
            source_info,
            self.slots.caller_loc_slot.map(LocSource::Slot),
            self.tcx,
            LocSource::Span,
        );
        match loc {
            LocSource::Slot(bp_off) => {
                self.code.bp_operand(0x8b, 0, bp_off); // mov ax, [bp+bp_off]
                Ok(())
            }
            LocSource::Span(span) => {
                let const_val = self.tcx.span_as_caller_location(span);
                let ConstValue::Scalar(Scalar::Ptr(ptr, _)) = const_val else {
                    return Err(format!("unexpected caller_location value {const_val:?}"));
                };
                let (prov, off) = ptr.into_raw_parts();
                if !self.keep_paths
                    && let GlobalAlloc::Memory(alloc) = self.tcx.global_alloc(prov.alloc_id())
                {
                    // Defense-in-depth zero-path redaction: even when invoked directly without
                    // `-Z location-detail=none`, replace `core::panic::Location` with an empty
                    // deduplicated `{ file: "", line: 0, col: 0 }` (non-null aligned dangling ptr).
                    let inner = alloc.inner();
                    let align = (inner.align.bytes() as usize).max(1);
                    let mut buf = vec![0u8; inner.len()];
                    for (pos, _) in inner.provenance().ptrs().iter() {
                        let p = pos.bytes_usize();
                        if p + 2 <= buf.len() {
                            buf[p..p + 2].copy_from_slice(&1u16.to_le_bytes());
                        }
                    }
                    let sym = self.consts.intern_bytes(align, &buf);
                    self.code.mov_reg_near(0, &sym, off.bytes() as i16);
                    return Ok(());
                }
                let (kind, sym) =
                    self.consts
                        .intern_alloc(self.tcx, prov.alloc_id(), self.queue)?;
                if kind != RelocKind::Near16 {
                    return Err("caller_location was not near memory".into());
                }
                self.code.mov_reg_near(0, &sym, off.bytes() as i16);
                Ok(())
            }
        }
    }

    pub fn scale_index(&mut self, stride: u64) -> Result<(), String> {
        let n = u16::try_from(stride).map_err(|_| "array stride exceeds segment")?;
        match n {
            0 => self.code.emit(&[0x31, 0xf6]), // xor si, si
            1 => (),
            2 => self.code.emit(&[0xd1, 0xe6]), // shl si, 1
            4 | 8 | 16 if self.cpu >= 186 => {
                self.code.emit(&[0xc1, 0xe6, n.trailing_zeros() as u8]); // shl si, imm8 (3B)
            }
            4 => self.code.emit(&[0xd1, 0xe6, 0xd1, 0xe6]),
            8 => self.code.emit(&[0xd1, 0xe6, 0xd1, 0xe6, 0xd1, 0xe6]),
            16 => self
                .code
                .emit(&[0xd1, 0xe6, 0xd1, 0xe6, 0xd1, 0xe6, 0xd1, 0xe6]),
            _ if n.is_power_of_two() && self.cpu >= 186 => {
                self.code.emit(&[0xc1, 0xe6, n.trailing_zeros() as u8]);
            }
            _ if self.cpu >= 186 => {
                if let Ok(short) = i8::try_from(n as i16) {
                    self.code.emit(&[0x6b, 0xf6, short as u8]); // imul si, si, imm8
                } else {
                    self.code.emit(&[0x69, 0xf6]); // imul si, si, imm16
                    self.code.word(n);
                }
            }
            _ if n.is_power_of_two() => {
                self.code
                    .emit(&[0x51, 0xb1, n.trailing_zeros() as u8, 0xd3, 0xe6, 0x59]);
            }
            _ => {
                let budget = Cost::new(11, 7, 1).budget(Form::Index, self.tune.speed);
                if Form::Index.try_emit(self.code, n.into(), budget) {
                    return Ok(());
                }
                // Pure 8086: preserve AX and DX while multiplying SI by n
                self.code.emit(&[0x50, 0x52, 0xb8]);
                self.code.word(n);
                self.code.emit(&[0xf7, 0xe6, 0x89, 0xc6, 0x5a, 0x58]);
            }
        }
        Ok(())
    }

    /// Group-1 word ALU `[bp+off] <op>= imm16`, using 1-byte sign-extended `0x83` when possible.
    /// `reg_ext`: 0=ADD, 1=OR, 2=ADC, 3=SBB, 4=AND, 5=SUB, 6=XOR, 7=CMP.
    fn bp_alu_imm16(&mut self, reg_ext: u8, bp_off: i16, v: u16) {
        if let Ok(short) = i8::try_from(v as i16) {
            self.code.bp_operand(0x83, reg_ext, bp_off);
            self.code.emit(&[short as u8]);
        } else {
            self.code.bp_operand(0x81, reg_ext, bp_off);
            self.code.word(v);
        }
    }

    /// Emits word-wide `rep movsw` (+ trailing `movsb` if odd) assuming `SI`, `DI`, `ES=DS` set.
    fn emit_word_copy(&mut self, size: u16) {
        let words = size / 2;
        if words > 0 {
            self.code.emit(&[0xb9]); // mov cx, words
            self.code.word(words);
            self.code.emit(&[0xf3, 0xa5]); // rep movsw
        }
        if (size & 1) != 0 {
            self.code.emit(&[0xa4]); // movsb
        }
    }

    /// Emits word-wide zero fill (`xor ax, ax; rep stosw` + trailing `stosb`) assuming `DI`, `ES=DS` set.
    fn emit_word_zero(&mut self, size: u16) {
        self.code.emit(&[0x31, 0xc0]); // xor ax, ax
        let words = size / 2;
        if words > 0 {
            self.code.emit(&[0xb9]); // mov cx, words
            self.code.word(words);
            self.code.emit(&[0xf3, 0xab]); // rep stosw
        }
        if (size & 1) != 0 {
            self.code.emit(&[0xaa]); // stosb
        }
    }

    fn place_needs_meta_for_indexing(&self, p: Place<'tcx>) -> bool {
        let env = ty::TypingEnv::fully_monomorphized();
        p.projection.iter().any(|e| match e {
            ProjectionElem::ConstantIndex { from_end: true, .. }
            | ProjectionElem::Subslice { from_end: true, .. } => true,
            ProjectionElem::Field(_, field_ty) => {
                !field_ty.is_sized(self.tcx, env)
                    && matches!(
                        self.tcx.struct_tail_for_codegen(field_ty, env).kind(),
                        ty::Dynamic(..)
                    )
            }
            _ => false,
        })
    }

    /// Emit an instruction with the complete base, index and displacement.
    pub fn emit_mem_op(&mut self, opcode: u8, reg: u8, base: MemBase, extra_disp: i16) {
        base.emit(self.code, opcode, reg, extra_disp);
    }

    /// Group-1 word ALU `[base + extra] <op>= imm16` using sign-extended `0x83` when possible.
    fn mem_alu_imm16(&mut self, reg_ext: u8, base: MemBase, extra: i16, v: u16) {
        if let Ok(short) = i8::try_from(v as i16) {
            self.emit_mem_op(0x83, reg_ext, base, extra);
            self.code.emit(&[short as u8]);
        } else {
            self.emit_mem_op(0x81, reg_ext, base, extra);
            self.code.word(v);
        }
    }

    /// Materialize the effective address of `base` into 16-bit register `dst_reg` (0=AX, 3=BX, 6=SI, 7=DI).
    pub fn materialize_base_to_reg(&mut self, dst_reg: u8, base: MemBase) {
        base.materialize(self.code, dst_reg);
    }

    /// Compute the effective address of `p` as a `MemBase` (folding constant field/index
    /// displacements into ModRM without emitting redundant `add bx, imm` or `lea bx, [bp+d]`).
    /// When `need_meta` is true (or `p` contains `from_end` slice / unsized `dyn` field projections),
    /// tracks unsized metadata (slice length or vtable pointer) in `DX`.
    /// Preserves `AX` (and preserves `DX` whenever `!need_meta && !place_needs_meta_for_indexing(p)`).
    pub fn addr_with_meta_base(
        &mut self,
        p: Place<'tcx>,
        need_meta: bool,
    ) -> Result<(MemBase, TyAndLayout<'tcx>, bool), String> {
        self.build_address(p, need_meta, false)
    }

    // Only a scalar load that will overwrite AX can lend it to address generation.
    fn build_address(
        &mut self,
        p: Place<'tcx>,
        need_meta: bool,
        scratch_ax: bool,
    ) -> Result<(MemBase, TyAndLayout<'tcx>, bool), String> {
        let env = ty::TypingEnv::fully_monomorphized();
        let cx = LayoutCx::new(self.tcx, env);
        let track_meta = need_meta || self.place_needs_meta_for_indexing(p);

        if p.local == RETURN_PLACE && self.slots.direct_result.is_some() {
            return Err("cannot materialize the address of a direct return".into());
        }
        let local_off = self.slots.offsets[p.local.as_usize()];
        let local_align = self.slots.aligns[p.local.as_usize()];
        let local_reg = self.slots.reg_alloc[p.local.as_usize()];
        let mut data = layout(self.tcx, self.body.local_decls[p.local].ty)?;
        let mut has_meta = false;
        let mut projs = p.projection.as_slice();

        let mut base = if let Some(r) = local_reg {
            // Register-resident pointer in SI (6) or DI (7): leading Deref needs 0 bytes!
            if let [ProjectionElem::Deref, tail @ ..] = projs {
                let pointee = data
                    .ty
                    .builtin_deref(true)
                    .ok_or("dereference non-pointer")?;
                data = layout(self.tcx, pointee)?;
                projs = tail;
                MemBase::Reg(r, 0)
            } else {
                return Err(format!("cannot take stack address of register local {p:?}"));
            }
        } else if local_align <= 2 {
            MemBase::Bp(local_off)
        } else {
            self.code.bp_operand(0x8d, 3, local_off); // lea bx, [bp+local]
            // Dynamically align stack address up to `local_align` (slot is padded by align-1).
            self.code.arithmetic_word(0xc3, local_align - 1); // add bx, align - 1
            self.code.emit(&[0x81, 0xe3]); // and bx, !(align - 1)
            self.code.word(!(local_align - 1));
            MemBase::Reg(3, 0)
        };

        for proj in projs {
            match *proj {
                ProjectionElem::Deref => {
                    let pointee = data
                        .ty
                        .builtin_deref(true)
                        .ok_or("dereference non-pointer")?;
                    let want_meta = track_meta && data.size.bytes() == 4;
                    if want_meta {
                        self.emit_mem_op(0x8b, 2, base, 2); // mov dx, [base+2]
                        has_meta = true;
                    } else {
                        has_meta = false;
                    }
                    if let MemBase::Bp(bp_off) = base {
                        let hit = !want_meta
                            && self.bx_cache.is_some_and(|c| {
                                c.valid_at_len == self.code.bytes.len() && c.bp_off == bp_off
                            });
                        if !hit {
                            self.emit_mem_op(0x8b, 3, base, 0); // mov bx, [bp+bp_off]
                            self.bx_cache = Some(BxCache {
                                bp_off,
                                addr_taken: self.addr_taken[p.local.as_usize()],
                                valid_at_len: self.code.bytes.len(),
                            });
                        }
                    } else {
                        self.emit_mem_op(0x8b, 3, base, 0); // mov bx, [base]
                        self.bx_cache = None;
                    }
                    base = MemBase::Reg(3, 0);
                    data = layout(self.tcx, pointee)?;
                }
                ProjectionElem::Downcast(_, variant) => {
                    data = data.for_variant(&cx, variant);
                }
                ProjectionElem::Field(field, _) => {
                    let off = data.fields.offset(field.as_usize()).bytes() as u16;
                    let field_layout = data.field(&cx, field.as_usize());
                    if off != 0 {
                        if !field_layout.is_sized()
                            && matches!(
                                self.tcx
                                    .struct_tail_for_codegen(field_layout.ty, env)
                                    .kind(),
                                ty::Dynamic(..)
                            )
                        {
                            self.materialize_base_to_reg(3, base);
                            // Custom DST with `dyn Trait` tail: round unaligned prefix offset up
                            // to runtime `[vtable + 4]` (tail_align), preserving AX, DX, and SI!
                            self.push_index();
                            self.code.emit(&[0x89, 0xd6, 0x8b, 0x4c, 4, 0x49, 0xbe]);
                            // mov si, dx; mov cx, [si+4]; dec cx; mov si, off
                            self.code.word(off);
                            self.code
                                .emit(&[0x01, 0xce, 0xf7, 0xd1, 0x21, 0xce, 0x01, 0xf3]);
                            // add si, cx; not cx; and si, cx; add bx, si
                            self.pop_index();
                            base = MemBase::Reg(3, 0);
                        } else if let Some(b2) = base.offset_by(off as i16) {
                            base = b2;
                        } else {
                            self.materialize_base_to_reg(3, base);
                            base = MemBase::Reg(3, off as i16);
                        }
                    }
                    data = field_layout;
                    if data.is_sized() {
                        has_meta = false;
                    }
                }
                ProjectionElem::Index(index) => {
                    let elem_ty = data.ty.builtin_index().ok_or("index non-sequence")?;
                    data = layout(self.tcx, elem_ty)?;
                    let stride = data.size.bytes();
                    if stride != 0 {
                        let idx_reg = self.slots.reg_alloc[index.as_usize()];
                        if let Some(ir) = idx_reg
                            && let Some(combined) = base.indexed(self.code, ir, stride)
                        {
                            base = combined;
                            has_meta = false;
                            continue;
                        }
                        self.materialize_base_to_reg(3, base);
                        let i = index.as_usize();
                        let frame = idx_reg.is_none() && self.slots.aligns[i] <= 2;
                        let source = if frame {
                            Some(Index::Stack(self.slots.offsets[i]))
                        } else {
                            idx_reg.and_then(Index::resident)
                        };
                        if stride == 1 && frame {
                            self.code.bp_operand(0x03, 3, self.slots.offsets[i]);
                        } else if scratch_ax
                            && let Some(src) = source
                            && let Ok(n) = u16::try_from(stride)
                            && addressing::before_load(self.code, src, n, self.cpu)
                        {
                            // AX is overwritten by the final scalar load.
                        } else if frame && stride == 2 && self.slots.uses_si && !self.addr_taken[i]
                        {
                            addressing::add_private_word_index(self.code, self.slots.offsets[i]);
                        } else {
                            self.push_index();
                            match idx_reg {
                                Some(6) => {}                             // SI already holds index
                                Some(7) => self.code.emit(&[0x89, 0xfe]), // mov si, di
                                _ => self.code.bp_operand(
                                    0x8b,
                                    6,
                                    self.slots.offsets[index.as_usize()],
                                ),
                            }
                            self.scale_index(stride)?;
                            self.code.emit(&[0x01, 0xf3]); // add bx, si
                            self.pop_index();
                        }
                        base = MemBase::Reg(3, 0);
                    }
                    has_meta = false;
                }
                ProjectionElem::ConstantIndex {
                    offset,
                    min_length: _,
                    from_end,
                } => {
                    let elem_ty = data
                        .ty
                        .builtin_index()
                        .ok_or("constant-index non-sequence")?;
                    let elem_layout = layout(self.tcx, elem_ty)?;
                    let stride = elem_layout.size.bytes();
                    if !from_end {
                        let delta = (offset * stride) as u16;
                        if delta != 0 {
                            if let Some(b2) = base.offset_by(delta as i16) {
                                base = b2;
                            } else {
                                self.materialize_base_to_reg(3, base);
                                base = MemBase::Reg(3, delta as i16);
                            }
                        }
                    } else if let ty::Array(_, len) = data.ty.kind() {
                        let arr_len = len
                            .try_to_target_usize(self.tcx)
                            .ok_or("unknown array length")?;
                        let idx = arr_len
                            .checked_sub(offset)
                            .ok_or("constant from_end index underflow")?;
                        let delta = (idx * stride) as u16;
                        if delta != 0 {
                            if let Some(b2) = base.offset_by(delta as i16) {
                                base = b2;
                            } else {
                                self.materialize_base_to_reg(3, base);
                                base = MemBase::Reg(3, delta as i16);
                            }
                        }
                    } else {
                        // Slice: DX holds slice length
                        self.materialize_base_to_reg(3, base);
                        if let Some(addr) =
                            addressing::from_end(self.code, offset, stride, self.cpu)
                        {
                            base = addr;
                        } else {
                            self.push_index();
                            self.code.emit(&[0x89, 0xd6]); // mov si, dx
                            self.code.arithmetic_word(0xee, offset as u16); // sub si, offset
                            self.scale_index(stride)?;
                            self.code.emit(&[0x01, 0xf3]); // add bx, si
                            self.pop_index();
                            base = MemBase::Reg(3, 0);
                        }
                    }
                    data = elem_layout;
                    has_meta = false;
                }
                ProjectionElem::Subslice { from, to, from_end } => {
                    let elem_ty = data.ty.builtin_index().ok_or("subslice non-sequence")?;
                    let elem_layout = layout(self.tcx, elem_ty)?;
                    let stride = elem_layout.size.bytes();
                    let delta = (from * stride) as u16;
                    if delta != 0 {
                        if let Some(b2) = base.offset_by(delta as i16) {
                            base = b2;
                        } else {
                            self.materialize_base_to_reg(3, base);
                            base = MemBase::Reg(3, delta as i16);
                        }
                    }
                    if from_end {
                        if let ty::Array(_, len) = data.ty.kind() {
                            let arr_len = len
                                .try_to_target_usize(self.tcx)
                                .ok_or("unknown array length")?;
                            let new_len = arr_len - from - to;
                            data = layout(self.tcx, Ty::new_array(self.tcx, elem_ty, new_len))?;
                            has_meta = false;
                        } else {
                            let shrink = (from + to) as u16;
                            if shrink != 0 {
                                self.code.arithmetic_word(0xea, shrink); // sub dx, shrink
                            }
                            data = layout(self.tcx, Ty::new_slice(self.tcx, elem_ty))?;
                            has_meta = true;
                        }
                    } else {
                        let new_len = to - from;
                        if matches!(data.ty.kind(), ty::Array(..)) {
                            data = layout(self.tcx, Ty::new_array(self.tcx, elem_ty, new_len))?;
                            has_meta = false;
                        } else {
                            self.code.emit(&[0xba]); // mov dx, new_len
                            self.code.word(new_len as u16);
                            data = layout(self.tcx, Ty::new_slice(self.tcx, elem_ty))?;
                            has_meta = true;
                        }
                    }
                }
                ProjectionElem::OpaqueCast(ty) | ProjectionElem::UnwrapUnsafeBinder(ty) => {
                    data = layout(self.tcx, ty)?;
                }
                ProjectionElem::Wrap(_) | ProjectionElem::PhantomDeref => {}
            }
        }
        Ok((base, data, has_meta))
    }

    /// Compute the near address of `p` into `BX`.
    /// When `need_meta` is true (or `p` contains `from_end` slice / unsized `dyn` field projections),
    /// tracks unsized metadata (slice length or vtable pointer) in `DX`.
    /// Preserves `AX` (and preserves `DX` whenever `!need_meta && !place_needs_meta_for_indexing(p)`).
    pub fn addr_with_meta(
        &mut self,
        p: Place<'tcx>,
        need_meta: bool,
    ) -> Result<(TyAndLayout<'tcx>, bool), String> {
        let (base, data, has_meta) = self.addr_with_meta_base(p, need_meta)?;
        self.materialize_base_to_reg(3, base);
        Ok((data, has_meta))
    }

    pub fn addr(&mut self, p: Place<'tcx>) -> Result<(), String> {
        self.addr_with_meta(p, false)?;
        Ok(())
    }

    pub fn load_reg_from_mem(&mut self, base: MemBase, size: u64) -> Result<(), String> {
        let bx_ok = self.bx_cache_valid();
        match size {
            0 => return Ok(()),
            1 => {
                self.code.emit(&[0x31, 0xc0]); // xor ax, ax
                self.emit_mem_op(0x8a, 0, base, 0); // mov al, [base]
            }
            2 => {
                self.emit_mem_op(0x8b, 0, base, 0); // mov ax, [base]
            }
            3 => {
                self.emit_mem_op(0x8b, 0, base, 0); // mov ax, [base]
                self.code.emit(&[0x31, 0xd2]); // xor dx, dx
                self.emit_mem_op(0x8a, 2, base, 2); // mov dl, [base+2]
            }
            4 => {
                self.emit_mem_op(0x8b, 0, base, 0); // mov ax, [base]
                self.emit_mem_op(0x8b, 2, base, 2); // mov dx, [base+2]
            }
            _ => return Err(format!("pointer load exceeds 4-byte register ABI: {size}")),
        }
        self.keep_bx_cache(bx_ok);
        Ok(())
    }

    pub fn store_reg_to_mem(&mut self, base: MemBase, size: u64) -> Result<(), String> {
        let bx_ok = self.bx_cache_valid();
        match size {
            0 => return Ok(()),
            1 => {
                self.emit_mem_op(0x88, 0, base, 0); // mov [base], al
            }
            2 => {
                self.emit_mem_op(0x89, 0, base, 0); // mov [base], ax
            }
            3 => {
                self.emit_mem_op(0x89, 0, base, 0); // mov [base], ax
                self.emit_mem_op(0x88, 2, base, 2); // mov [base+2], dl
            }
            4 => {
                self.emit_mem_op(0x89, 0, base, 0); // mov [base], ax
                self.emit_mem_op(0x89, 2, base, 2); // mov [base+2], dx
            }
            _ => return Err(format!("pointer store exceeds 4-byte register ABI: {size}")),
        }
        self.keep_bx_cache_after_mem_store(bx_ok, base, size);
        Ok(())
    }

    pub fn load_reg_via_bx(&mut self, size: u64) -> Result<(), String> {
        self.load_reg_from_mem(MemBase::Reg(3, 0), size)
    }

    pub fn store_reg_via_bx(&mut self, size: u64) -> Result<(), String> {
        self.store_reg_to_mem(MemBase::Reg(3, 0), size)
    }

    pub fn load_reg_from_bp(&mut self, at: i16, size: u64) -> Result<(), String> {
        let bx_ok = self.bx_cache_valid();
        transfer(self.code, at, size, false)?;
        self.keep_bx_cache(bx_ok);
        Ok(())
    }

    pub fn store_reg_to_bp(&mut self, at: i16, size: u64) -> Result<(), String> {
        let bx_ok = self.bx_cache_valid();
        transfer(self.code, at, size, true)?;
        self.keep_bx_cache_after_bp_store(bx_ok, at, size);
        Ok(())
    }

    pub fn load_place_to_reg(&mut self, p: Place<'tcx>) -> Result<(), String> {
        if let Some(r) = self.reg_place(p) {
            let bx_ok = self.bx_cache_valid();
            self.code.emit(&[0x89, 0xc0 | (r << 3)]); // mov ax, si/di (2B)
            self.keep_bx_cache(bx_ok);
            return Ok(());
        }
        if let Some(r) = self.reg32_place(p) {
            let bx_ok = self.bx_cache_valid();
            self.code.emit(&[0x66, 0x50 | r, 0x58, 0x5a]); // push esi/edi; pop ax; pop dx (4B)
            self.keep_bx_cache(bx_ok);
            return Ok(());
        }
        if is_simple_bp_place(&self.slots, p) {
            let bx_ok = self.bx_cache_valid();
            let (at, data) = address(self.tcx, self.body, &self.slots, p)?;
            transfer(self.code, at, data.size.bytes(), false)?;
            self.keep_bx_cache(bx_ok);
            return Ok(());
        }
        let scratch_ax = p
            .projection
            .iter()
            .any(|q| matches!(q, ProjectionElem::Index(_)))
            && layout(self.tcx, p.ty(self.body, self.tcx).ty)?.size.bytes() != 0;
        let (base, data, _) = self.build_address(p, false, scratch_ax)?;
        self.load_reg_from_mem(base, data.size.bytes())
    }

    pub fn store_reg_to_place(&mut self, p: Place<'tcx>) -> Result<(), String> {
        if p.local == RETURN_PLACE
            && let Some(bytes) = self.slots.direct_result
        {
            debug_assert!(p.projection.is_empty());
            if bytes == 1 {
                self.code.emit(&[0x30, 0xe4]); // xor ah, ah (ABI zero-extension)
            }
            return Ok(());
        }
        if let Some(r) = self.reg_place(p) {
            let bx_ok = self.bx_cache_valid();
            self.code.emit(&[0x89, 0xc0 | r]); // mov si/di, ax (2B)
            self.keep_bx_cache(bx_ok);
            return Ok(());
        }
        if let Some(r) = self.reg32_place(p) {
            let bx_ok = self.bx_cache_valid();
            self.code.emit(&[0x52, 0x50, 0x66, 0x58 | r]); // push dx; push ax; pop esi/edi (4B)
            self.keep_bx_cache(bx_ok);
            return Ok(());
        }
        if is_simple_bp_place(&self.slots, p) {
            let bx_ok = self.bx_cache_valid();
            let (at, data) = address(self.tcx, self.body, &self.slots, p)?;
            let sz = data.size.bytes();
            transfer(self.code, at, sz, true)?;
            self.keep_bx_cache_after_bp_store(bx_ok, at, sz);
            return Ok(());
        }
        let size = layout(self.tcx, p.ty(self.body, self.tcx).ty)?.size.bytes();
        if size == 0 {
            return Ok(());
        }
        let save_dx = size > 2 && self.place_needs_meta_for_indexing(p);
        if save_dx {
            self.code.emit(&[0x52]); // push dx
        }
        let (base, _, _) = self.addr_with_meta_base(p, false)?;
        if save_dx {
            self.code.emit(&[0x5a]); // pop dx
        }
        self.store_reg_to_mem(base, size)
    }

    pub fn immediate(&mut self, bits: u128, bytes: u64) -> Result<(), String> {
        if bytes > 4 {
            return Err(format!("constant wider than four bytes: {bytes}"));
        }
        if bytes == 0 {
            return Ok(());
        }
        let bx_ok = self.bx_cache_valid();
        let lo = if bytes == 1 {
            (bits & 0xff) as u16
        } else {
            bits as u16
        };
        if lo == 0 {
            self.code.emit(&[0x31, 0xc0]); // xor ax, ax
        } else {
            self.code.emit(&[0xb8]);
            self.code.word(lo);
        }
        if bytes > 2 {
            let hi = if bytes == 3 {
                ((bits >> 16) & 0xff) as u16
            } else {
                (bits >> 16) as u16
            };
            if hi == 0 {
                self.code.emit(&[0x31, 0xd2]); // xor dx, dx
            } else {
                self.code.emit(&[0xba]);
                self.code.word(hi);
            }
        }
        self.keep_bx_cache(bx_ok);
        Ok(())
    }

    /// Copy whole words between disjoint regions. On 386, combine
    /// adjacent words into a single dword. A cyclic source index lets
    /// wide rotations fold their whole-word part into this copy.
    pub(crate) fn copy_words(&mut self, src: MemBase, dst: MemBase, nwords: i16, first: i16) {
        debug_assert!((0..nwords).contains(&first));
        let mut k = 0;
        while k < nwords {
            let index = (first + k) % nwords;
            let pair = self.cpu == 386 && k + 1 < nwords && index + 1 < nwords;
            if pair {
                self.code.emit(&[0x66]);
            }
            self.emit_mem_op(0x8b, 0, src, index * 2);
            if pair {
                self.code.emit(&[0x66]);
            }
            self.emit_mem_op(0x89, 0, dst, k * 2);
            k += if pair { 2 } else { 1 };
        }
    }

    /// Evaluate any wide (8- or 16-byte) operand into BP slot `[bp+dst]`.
    pub fn eval_wide_to_bp(
        &mut self,
        op: &Operand<'tcx>,
        dst: i16,
        nwords: i16,
    ) -> Result<(), String> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => {
                let base = if is_simple_bp_place(&self.slots, *p) {
                    MemBase::Bp(address(self.tcx, self.body, &self.slots, *p)?.0)
                } else {
                    self.addr(*p)?;
                    MemBase::Reg(3, 0)
                };
                self.copy_words(base, MemBase::Bp(dst), nwords, 0);
                Ok(())
            }
            Operand::Constant(c) => {
                let env = ty::TypingEnv::fully_monomorphized();
                if let Some(scalar) = c.const_.try_eval_scalar_int(self.tcx, env) {
                    return self.store_const_to_bp(
                        dst,
                        nwords as u64 * 2,
                        scalar.to_bits_unchecked(),
                    );
                }
                match c
                    .const_
                    .eval(self.tcx, env, c.span)
                    .map_err(|e| format!("wide constant: {e:?}"))?
                {
                    ConstValue::Indirect { alloc_id, offset } => {
                        let (kind, sym) =
                            self.consts.intern_alloc(self.tcx, alloc_id, self.queue)?;
                        if kind != RelocKind::Near16 {
                            return Err("non-near wide indirect constant".into());
                        }
                        self.code.mov_reg_near(3, &sym, offset.bytes() as i16);
                        self.copy_words(MemBase::Reg(3, 0), MemBase::Bp(dst), nwords, 0);
                        Ok(())
                    }
                    other => Err(format!("unsupported wide constant {other:?}")),
                }
            }
            Operand::RuntimeChecks(_) => Err("RuntimeChecks cannot be wide".into()),
        }
    }

    pub fn eval_u64_to_bp(&mut self, op: &Operand<'tcx>, dst: i16) -> Result<(), String> {
        self.eval_wide_to_bp(op, dst, 4)
    }

    pub fn copy_bp_wide_to_place(
        &mut self,
        src: i16,
        dst: Place<'tcx>,
        nwords: i16,
    ) -> Result<(), String> {
        self.copy_rotated_to_place(src, dst, nwords, 0)
    }

    pub(crate) fn copy_rotated_to_place(
        &mut self,
        src: i16,
        dst: Place<'tcx>,
        nwords: i16,
        first: i16,
    ) -> Result<(), String> {
        let base = if is_simple_bp_place(&self.slots, dst) {
            MemBase::Bp(address(self.tcx, self.body, &self.slots, dst)?.0)
        } else {
            self.addr(dst)?;
            MemBase::Reg(3, 0)
        };
        self.copy_words(MemBase::Bp(src), base, nwords, first);
        Ok(())
    }

    pub fn copy_bp_u64_to_place(&mut self, src: i16, dst: Place<'tcx>) -> Result<(), String> {
        self.copy_bp_wide_to_place(src, dst, 4)
    }

    /// Put the near address of an operand (place or materialized constant) into `SI`.
    pub fn addr_of_operand_to_si(&mut self, op: &Operand<'tcx>) -> Result<(), String> {
        match op {
            Operand::Copy(p) | Operand::Move(p) => {
                self.addr(*p)?;
                self.code.emit(&[0x89, 0xde]); // mov si, bx
                Ok(())
            }
            Operand::Constant(c) => {
                let env = ty::TypingEnv::fully_monomorphized();
                let size = layout(self.tcx, c.const_.ty())?.size.bytes();
                if let Some(scalar) = c.const_.try_eval_scalar_int(self.tcx, env) {
                    let bits = scalar.to_bits_unchecked();
                    let raw = bits.to_le_bytes();
                    let sym = self
                        .consts
                        .intern_bytes(size.clamp(1, 2) as usize, &raw[..size as usize]);
                    self.code.mov_reg_near(6, &sym, 0); // mov si, offset sym
                    return Ok(());
                }
                match c
                    .const_
                    .eval(self.tcx, env, c.span)
                    .map_err(|e| format!("constant address: {e:?}"))?
                {
                    ConstValue::ZeroSized => {
                        let align = layout(self.tcx, c.const_.ty())?.align.bytes().max(1) as u16;
                        self.code.emit(&[0xbe]); // mov si, align (non-null dangling ZST addr)
                        self.code.word(align);
                        Ok(())
                    }
                    ConstValue::Indirect { alloc_id, offset } => {
                        let (kind, sym) =
                            self.consts.intern_alloc(self.tcx, alloc_id, self.queue)?;
                        if kind != RelocKind::Near16 {
                            return Err("non-near constant aggregate".into());
                        }
                        self.code.mov_reg_near(6, &sym, offset.bytes() as i16);
                        Ok(())
                    }
                    ConstValue::Slice { alloc_id, meta } => {
                        // Materialize the 4-byte fat pointer (near_ptr, meta) in RODATA!
                        let mut bytes = [0u8; 4];
                        bytes[2..4].copy_from_slice(&(meta as u16).to_le_bytes());
                        if let GlobalAlloc::Memory(alloc) = self.tcx.global_alloc(alloc_id)
                            && alloc.inner().len() == 0
                        {
                            let align = alloc.inner().align.bytes().max(1) as u16;
                            bytes[0..2].copy_from_slice(&align.to_le_bytes());
                            let sym = self.consts.intern_bytes(2, &bytes);
                            self.code.mov_reg_near(6, &sym, 0);
                            return Ok(());
                        }
                        let (kind, target) =
                            self.consts.intern_alloc(self.tcx, alloc_id, self.queue)?;
                        let sym = self
                            .consts
                            .intern_reloc_bytes(2, &bytes, 0, kind, &target, 0);
                        self.code.mov_reg_near(6, &sym, 0);
                        Ok(())
                    }
                    ConstValue::Scalar(Scalar::Int(x)) => {
                        let size = layout(self.tcx, c.const_.ty())?.size.bytes() as usize;
                        let align = layout(self.tcx, c.const_.ty())?.align.bytes() as usize;
                        let le = x.to_bits_unchecked().to_le_bytes();
                        let sym = self.consts.intern_bytes(align.max(1), &le[..size]);
                        self.code.mov_reg_near(6, &sym, 0);
                        Ok(())
                    }
                    ConstValue::Scalar(Scalar::Ptr(ptr, _)) => {
                        let (prov, off) = ptr.into_raw_parts();
                        match self.tcx.global_alloc(prov.alloc_id()) {
                            GlobalAlloc::TypeId { .. } => {
                                let bytes = (off.bytes() as u16).to_le_bytes();
                                let sym = self.consts.intern_bytes(2, &bytes);
                                self.code.mov_reg_near(6, &sym, 0);
                                return Ok(());
                            }
                            GlobalAlloc::Memory(alloc) if alloc.inner().len() == 0 => {
                                let val = (alloc.inner().align.bytes() as u16)
                                    .wrapping_add(off.bytes() as u16);
                                let sym = self.consts.intern_bytes(2, &val.to_le_bytes());
                                self.code.mov_reg_near(6, &sym, 0);
                                return Ok(());
                            }
                            _ => {}
                        }
                        let (kind, target) =
                            self.consts
                                .intern_alloc(self.tcx, prov.alloc_id(), self.queue)?;
                        let addend = if kind == RelocKind::Thunk16 {
                            0
                        } else {
                            off.bytes() as i16
                        };
                        let sym =
                            self.consts
                                .intern_reloc_bytes(2, &[0, 0], 0, kind, &target, addend);
                        self.code.mov_reg_near(6, &sym, 0);
                        Ok(())
                    }
                }
            }
            Operand::RuntimeChecks(_) => Err("cannot take address of RuntimeChecks".into()),
        }
    }

    /// Copy any operand (of arbitrary size 0, 1..4, or >4 bytes) into `dst`.
    pub fn copy_operand_to_place(
        &mut self,
        op: &Operand<'tcx>,
        dst: Place<'tcx>,
    ) -> Result<(), String> {
        if dst.local == RETURN_PLACE && self.slots.direct_result.is_some() {
            debug_assert!(dst.projection.is_empty());
            return self.operand(op);
        }
        let dst_size = layout(self.tcx, dst.ty(self.body, self.tcx).ty)?
            .size
            .bytes();
        let src_size = layout(self.tcx, op.ty(self.body, self.tcx))?.size.bytes();
        let size = dst_size.min(src_size);
        if size == 0 {
            return Ok(());
        }
        if size <= 4 && dst_size <= 4 && src_size <= 4 {
            // Fast paths involving register-resident 16-bit locals (SI=6, DI=7).
            if let Some(rd) = self.reg_place(dst) {
                match op {
                    Operand::Copy(src) | Operand::Move(src) => {
                        if let Some(rs) = self.reg_place(*src) {
                            if rd != rs {
                                let bx_ok = self.bx_cache_valid();
                                self.code.emit(&[0x89, 0xc0 | (rs << 3) | rd]); // mov rd, rs (2B)
                                self.keep_bx_cache(bx_ok);
                            }
                            return Ok(());
                        }
                        if is_simple_bp_place(&self.slots, *src) {
                            let bx_ok = self.bx_cache_valid();
                            let (src_at, _) = address(self.tcx, self.body, &self.slots, *src)?;
                            self.code.bp_operand(0x8b, rd, src_at); // mov rd, [bp+src] (3B)
                            self.keep_bx_cache(bx_ok);
                            return Ok(());
                        }
                        let (base, _, _) = self.addr_with_meta_base(*src, false)?;
                        let bx_ok = self.bx_cache_valid();
                        self.emit_mem_op(0x8b, rd, base, 0); // mov rd, [base] (2-3B)
                        self.keep_bx_cache(bx_ok);
                        return Ok(());
                    }
                    Operand::Constant(c) => {
                        if let Some(s) = c
                            .const_
                            .try_eval_scalar_int(self.tcx, ty::TypingEnv::fully_monomorphized())
                        {
                            let v = s.to_bits_unchecked() as u16;
                            let bx_ok = self.bx_cache_valid();
                            if v == 0 {
                                self.code.emit(&[0x31, 0xc0 | (rd << 3) | rd]); // xor rd, rd (2B)
                            } else {
                                self.code.emit(&[0xb8 | rd]); // mov rd, imm16 (3B)
                                self.code.word(v);
                            }
                            self.keep_bx_cache(bx_ok);
                            return Ok(());
                        }
                    }
                    Operand::RuntimeChecks(_) => {}
                }
                self.operand(op)?;
                return self.store_reg_to_place(dst);
            }
            if let Operand::Copy(src) | Operand::Move(src) = op
                && let Some(rs) = self.reg_place(*src)
                && dst_size == 2
                && src_size == 2
            {
                let (base, _, _) = self.addr_with_meta_base(dst, false)?;
                let bx_ok = self.bx_cache_valid();
                self.emit_mem_op(0x89, rs, base, 0); // mov [base], rs (2-3B, preserves AX!)
                self.keep_bx_cache_after_mem_store(bx_ok, base, 2);
                return Ok(());
            }
            // Fast paths involving register-resident 32-bit locals on 386 (ESI=6, EDI=7).
            if let Some(rd) = self.reg32_place(dst) {
                match op {
                    Operand::Copy(src) | Operand::Move(src) => {
                        if let Some(rs) = self.reg32_place(*src) {
                            if rd != rs {
                                let bx_ok = self.bx_cache_valid();
                                self.code.emit(&[0x66, 0x89, 0xc0 | (rs << 3) | rd]); // mov rd, rs (3B)
                                self.keep_bx_cache(bx_ok);
                            }
                            return Ok(());
                        }
                        if is_simple_bp_place(&self.slots, *src) {
                            let bx_ok = self.bx_cache_valid();
                            let (src_at, _) = address(self.tcx, self.body, &self.slots, *src)?;
                            self.code.emit(&[0x66]);
                            self.code.bp_operand(0x8b, rd, src_at); // mov rd, [bp+src] (4B)
                            self.keep_bx_cache(bx_ok);
                            return Ok(());
                        }
                        let (base, _, _) = self.addr_with_meta_base(*src, false)?;
                        let bx_ok = self.bx_cache_valid();
                        self.code.emit(&[0x66]);
                        self.emit_mem_op(0x8b, rd, base, 0); // mov rd, [base] (3-4B)
                        self.keep_bx_cache(bx_ok);
                        return Ok(());
                    }
                    Operand::Constant(c) => {
                        if let Some(s) = c
                            .const_
                            .try_eval_scalar_int(self.tcx, ty::TypingEnv::fully_monomorphized())
                        {
                            let v = s.to_bits_unchecked() as u32;
                            let bx_ok = self.bx_cache_valid();
                            if v == 0 {
                                self.code.emit(&[0x66, 0x31, 0xc0 | (rd << 3) | rd]); // xor rd, rd (3B)
                            } else {
                                self.code.emit(&[0x66, 0xb8 | rd]); // mov rd, imm32 (6B)
                                self.code.emit(&v.to_le_bytes());
                            }
                            self.keep_bx_cache(bx_ok);
                            return Ok(());
                        }
                    }
                    Operand::RuntimeChecks(_) => {}
                }
                self.load_eax_386(op)?;
                let bx_ok = self.bx_cache_valid();
                self.code.emit(&[0x66, 0x89, 0xc0 | rd]); // mov rd, eax (3B)
                self.keep_bx_cache(bx_ok);
                return Ok(());
            }
            if let Operand::Copy(src) | Operand::Move(src) = op
                && let Some(rs) = self.reg32_place(*src)
                && dst_size == 4
                && src_size == 4
            {
                let (base, _, _) = self.addr_with_meta_base(dst, false)?;
                let bx_ok = self.bx_cache_valid();
                self.code.emit(&[0x66]);
                self.emit_mem_op(0x89, rs, base, 0); // mov [base], esi/edi (3-4B, preserves AX!)
                self.keep_bx_cache_after_mem_store(bx_ok, base, 4);
                return Ok(());
            }
            // Self-copy elision on identical simple BP places.
            if is_simple_bp_place(&self.slots, dst)
                && let Operand::Copy(src) | Operand::Move(src) = op
                && is_simple_bp_place(&self.slots, *src)
            {
                let (dst_at, _) = address(self.tcx, self.body, &self.slots, dst)?;
                let (src_at, _) = address(self.tcx, self.body, &self.slots, *src)?;
                if dst_at == src_at && dst_size == src_size {
                    return Ok(());
                }
                if size == 1 && dst_size == 1 && src_size == 1 {
                    let bx_ok = self.bx_cache_valid();
                    self.code.bp_operand(0x8a, 0, src_at); // mov al, [bp+src]
                    self.code.bp_operand(0x88, 0, dst_at); // mov [bp+dst], al
                    self.keep_bx_cache_after_bp_store(bx_ok, dst_at, 1);
                    return Ok(());
                }
            }
            // Fast path: 386 native 32-bit move (`mov eax, [src]; mov [dst], eax`, 8B vs 12B).
            if self.cpu == 386
                && size == 4
                && dst_size == 4
                && src_size == 4
                && matches!(op, Operand::Copy(_) | Operand::Move(_))
            {
                self.load_eax_386(op)?;
                return self.store_eax_386(dst);
            }
            // Fast path: scalar constant directly to memory ([BP+d] or [base+d]).
            if dst_size == size
                && let Operand::Constant(c) = op
                && let Some(s) = c
                    .const_
                    .try_eval_scalar_int(self.tcx, ty::TypingEnv::fully_monomorphized())
            {
                let bits = s.to_bits_unchecked();
                if matches!(size, 1 | 2 | 4) {
                    let (base, _, _) = self.addr_with_meta_base(dst, false)?;
                    self.store_const_to_mem(base, size, bits)?;
                    return Ok(());
                }
            }
            self.operand(op)?;
            return self.store_reg_to_place(dst);
        }
        // > 4 bytes: memory copy or zero-fill (word-wide rep movsw / rep stosw)
        if let Operand::Constant(c) = op {
            let env = ty::TypingEnv::fully_monomorphized();
            if let Ok(ConstValue::Indirect { alloc_id, offset }) =
                c.const_.eval(self.tcx, env, c.span)
                && let GlobalAlloc::Memory(mem) = self.tcx.global_alloc(alloc_id)
            {
                let alloc = mem.inner();
                let start = offset.bytes_usize();
                let raw = alloc
                    .inspect_with_uninit_and_ptr_outside_interpreter(start..start + size as usize);
                if alloc.provenance().ptrs().is_empty() && raw.iter().all(|&b| b == 0) {
                    let (base, _, _) = self.addr_with_meta_base(dst, false)?;
                    self.materialize_base_to_reg(7, base); // lea/mov di, base
                    self.code.emit(&[0x1e, 0x07]); // push ds; pop es
                    self.emit_word_zero(size as u16);
                    return Ok(());
                }
            }
        }
        if is_simple_bp_place(&self.slots, dst)
            && let Operand::Copy(src) | Operand::Move(src) = op
            && is_simple_bp_place(&self.slots, *src)
        {
            let (dst_at, _) = address(self.tcx, self.body, &self.slots, dst)?;
            let (src_at, _) = address(self.tcx, self.body, &self.slots, *src)?;
            if dst_at == src_at {
                return Ok(());
            }
            self.code.bp_operand(0x8d, 7, dst_at); // lea di, [bp+dst]
            self.code.bp_operand(0x8d, 6, src_at); // lea si, [bp+src]
            self.code.emit(&[0x1e, 0x07]); // push ds; pop es
            self.emit_word_copy(size as u16);
            return Ok(());
        }
        self.addr(dst)?;
        self.code.emit(&[0x53]); // push dst_bx
        self.addr_of_operand_to_si(op)?;
        self.code.emit(&[0x5f, 0x1e, 0x07]); // pop di; push ds; pop es
        self.emit_word_copy(size as u16);
        Ok(())
    }

    /// Copy `size` bytes from near pointer currently in `AX` into `dst`.
    pub fn copy_from_near_ptr_to_place(
        &mut self,
        dst: Place<'tcx>,
        size: u64,
    ) -> Result<(), String> {
        if size == 0 {
            return Ok(());
        }
        if size <= 4 {
            self.code.emit(&[0x89, 0xc3]); // mov bx, ax
            self.load_reg_via_bx(size)?;
            self.store_reg_to_place(dst)
        } else {
            self.code.emit(&[0x50]); // push src_ptr
            let (base, _, _) = self.addr_with_meta_base(dst, false)?;
            self.materialize_base_to_reg(7, base); // lea/mov di, base
            self.code.emit(&[0x5e, 0x1e, 0x07]); // pop si; push ds; pop es
            self.emit_word_copy(size as u16);
            Ok(())
        }
    }

    pub fn emit_copy_nonoverlapping(
        &mut self,
        src: &Operand<'tcx>,
        dst: &Operand<'tcx>,
        count: &Operand<'tcx>,
        stride: u64,
    ) -> Result<(), String> {
        if stride == 0 {
            return Ok(());
        }
        self.operand(src)?;
        self.code.emit(&[0x50]); // push src
        self.operand(dst)?;
        self.code.emit(&[0x50]); // push dst
        self.operand(count)?;
        self.code.emit(&[0x89, 0xc6]); // mov si, ax
        self.scale_index(stride)?;
        // Word-wide copy: mov cx, si; pop di; pop si; push ds; pop es; shr cx, 1; rep movsw; jnc +1; movsb
        self.code.emit(&[
            0x89, 0xf1, 0x5f, 0x5e, 0x1e, 0x07, 0xd1, 0xe9, 0xf3, 0xa5, 0x73, 1, 0xa4,
        ]);
        Ok(())
    }

    /// Store a constant `bits` of `len` bytes (`1|2|3|4|8|16`) directly into `[base]` without
    /// clobbering `BX` (uses compact `C6`/`C7` imm stores, or shared `xor ax, ax` for wide zeros).
    fn store_const_to_mem(&mut self, base: MemBase, len: u64, bits: u128) -> Result<(), String> {
        let bx_ok = self.bx_cache_valid();
        match len {
            0 => return Ok(()),
            1 => {
                self.emit_mem_op(0xc6, 0, base, 0); // mov byte [base], imm8
                self.code.emit(&[bits as u8]);
            }
            2 => {
                self.emit_mem_op(0xc7, 0, base, 0); // mov word [base], imm16
                self.code.word(bits as u16);
            }
            3 => {
                self.emit_mem_op(0xc7, 0, base, 0);
                self.code.word(bits as u16);
                self.emit_mem_op(0xc6, 0, base, 2);
                self.code.emit(&[(bits >> 16) as u8]);
            }
            4 => {
                if self.cpu == 386 {
                    if (bits as u32) == 0 {
                        self.code.emit(&[0x66, 0x31, 0xc0, 0x66]); // xor eax, eax; mov [base], eax
                        self.emit_mem_op(0x89, 0, base, 0);
                    } else {
                        self.code.emit(&[0x66]); // mov dword [base], imm32 (8B vs 10B!)
                        self.emit_mem_op(0xc7, 0, base, 0);
                        self.code.emit(&(bits as u32).to_le_bytes());
                    }
                } else if (bits as u32) == 0 {
                    self.code.emit(&[0x31, 0xc0]); // xor ax, ax
                    self.emit_mem_op(0x89, 0, base, 0);
                    self.emit_mem_op(0x89, 0, base, 2);
                } else {
                    self.emit_mem_op(0xc7, 0, base, 0);
                    self.code.word(bits as u16);
                    self.emit_mem_op(0xc7, 0, base, 2);
                    self.code.word((bits >> 16) as u16);
                }
            }
            8 | 16 => {
                let chunk = if self.cpu == 386 { 4 } else { 2 };
                let mask = (1u128 << (chunk * 8)) - 1;
                let parts = len / chunk;
                let part = |k| (bits >> (k * chunk * 8)) & mask;
                let mut cached = None;
                for k in 0..parts {
                    let v = part(k);
                    let at = (k * chunk) as i16;
                    // Consecutive repeated limbs share an accumulator
                    // load. Two copies already pay for a single MOV.
                    if cached != Some(v) && k + 1 < parts && part(k + 1) == v {
                        if chunk == 4 {
                            self.code.emit(&[0x66]);
                        }
                        if v == 0 {
                            self.code.emit(&[0x31, 0xc0]);
                        } else {
                            self.code.emit(&[0xb8]);
                            self.code.emit(&v.to_le_bytes()[..chunk as usize]);
                        }
                        cached = Some(v);
                    }
                    if chunk == 4 {
                        self.code.emit(&[0x66]);
                    }
                    if cached == Some(v) {
                        self.emit_mem_op(0x89, 0, base, at);
                    } else {
                        self.emit_mem_op(0xc7, 0, base, at);
                        self.code.emit(&v.to_le_bytes()[..chunk as usize]);
                    }
                }
            }
            _ => return Err(format!("unsupported constant width {len}")),
        }
        self.keep_bx_cache_after_mem_store(bx_ok, base, len);
        Ok(())
    }

    /// Store a constant `bits` of `len` bytes (`1|2|4|8|16`) to `[BP+at]`.
    pub(crate) fn store_const_to_bp(
        &mut self,
        at: i16,
        len: u64,
        bits: u128,
    ) -> Result<(), String> {
        self.store_const_to_mem(MemBase::Bp(at), len, bits)
    }

    /// Compute discriminant of enum/coroutine at `[BX]` and store into `dst` (supports 1..16B tags).
    pub fn emit_discriminant_from_bx_to_place(
        &mut self,
        data: TyAndLayout<'tcx>,
        dst: Place<'tcx>,
    ) -> Result<(), String> {
        self.emit_discriminant_from_mem(MemBase::Reg(3, 0), data, Some(dst))
    }

    /// Compute discriminant of enum/coroutine at `[base]`.
    /// When `dst` is `Some(place)`, stores the result into `place` (supporting 1..16B tags).
    /// When `dst` is `None`, leaves the `<= 4B` discriminant in `AX` / `DX:AX` for fused `SwitchInt`.
    fn emit_discriminant_from_mem(
        &mut self,
        base: MemBase,
        data: TyAndLayout<'tcx>,
        dst: Option<Place<'tcx>>,
    ) -> Result<(), String> {
        let discr_ty = data.ty.discriminant_ty(self.tcx);
        let discr_width = layout(self.tcx, discr_ty)?.size.bytes();
        let finish_reg = |this: &mut Self| -> Result<(), String> {
            if let Some(p) = dst {
                this.store_reg_to_place(p)
            } else {
                Ok(())
            }
        };
        match &data.variants {
            Variants::Empty => {
                self.code.far_call("rust16_abort");
                Ok(())
            }
            Variants::Single { index } => {
                let val = data
                    .ty
                    .discriminant_for_variant(self.tcx, *index)
                    .map(|d| d.val)
                    .unwrap_or(0);
                if discr_width <= 4 {
                    self.immediate(val, discr_width)?;
                    finish_reg(self)
                } else {
                    let dst = dst.ok_or("wide discriminant requires destination place")?;
                    let sa = self
                        .slots
                        .scratch_a
                        .ok_or("missing scratch_a for wide discr")?;
                    self.store_const_to_bp(sa, discr_width, val)?;
                    self.copy_bp_wide_to_place(sa, dst, (discr_width / 2) as i16)
                }
            }
            Variants::Multiple {
                tag,
                tag_encoding,
                tag_field,
                ..
            } => {
                let width = tag.size(&self.tcx).bytes();
                let off = data.fields.offset(tag_field.as_usize()).bytes() as u16;
                let tag_base = if off == 0 {
                    base
                } else if let Some(b2) = base.offset_by(off as i16) {
                    b2
                } else {
                    self.materialize_base_to_reg(3, base);
                    MemBase::Reg(3, off as i16)
                };
                if let TagEncoding::Niche {
                    untagged_variant,
                    niche_variants,
                    niche_start,
                } = tag_encoding
                {
                    let first_u = niche_variants.start.as_u32();
                    let last_u = niche_variants.last.as_u32();
                    let range = u16::try_from(last_u - first_u)
                        .map_err(|_| "niche variant range exceeds u16")?;
                    let disc_of = |v: VariantIdx| -> u128 {
                        data.ty
                            .discriminant_for_variant(self.tcx, v)
                            .map(|d| d.val)
                            .unwrap_or(v.as_u32() as u128)
                    };
                    let untagged_discr = disc_of(*untagged_variant);
                    let niche_discrs: Vec<u128> = (first_u..=last_u)
                        .map(|idx| disc_of(VariantIdx::from_u32(idx)))
                        .collect();
                    let base_discr = niche_discrs[0];
                    let is_linear = niche_discrs
                        .iter()
                        .enumerate()
                        .all(|(k, &v)| v == base_discr.wrapping_add(k as u128));

                    let l_untagged = self.fresh_label("niche_u");
                    let l_done = self.fresh_label("niche_d");

                    // 1. Compute relative niche index `rel = raw - niche_start` in AX; branch to
                    //    `l_untagged` if `rel > range`.
                    if width > 4 {
                        let nwords = (width / 2) as i16;
                        let sa = self
                            .slots
                            .scratch_a
                            .ok_or("missing scratch_a for wide discr")?;
                        let sb = self
                            .slots
                            .scratch_b
                            .ok_or("missing scratch_b for wide niche")?;
                        for k in 0..nwords {
                            self.emit_mem_op(0x8b, 0, tag_base, k * 2);
                            self.code.bp_operand(0x89, 0, sa + k * 2);
                        }
                        self.store_const_to_bp(sb, width, *niche_start)?;
                        for k in 0..nwords {
                            self.code.bp_operand(0x8b, 0, sb + k * 2);
                            self.code
                                .bp_operand(if k == 0 { 0x29 } else { 0x19 }, 0, sa + k * 2);
                        }
                        for k in 1..nwords {
                            self.code.bp_operand(0x83, 7, sa + k * 2); // cmp word [sa+2k], 0
                            self.code.emit(&[0]);
                            self.emit_branch(0x75, &l_untagged);
                        }
                        self.code.bp_operand(0x8b, 0, sa); // mov ax, [sa]
                        if range == 0 {
                            self.code.emit(&[0x85, 0xc0]); // test ax, ax
                            self.emit_branch(0x75, &l_untagged);
                        } else {
                            self.code.emit(&[0x3d]);
                            self.code.word(range);
                            self.emit_branch(0x77, &l_untagged);
                        }
                    } else if width > 2 {
                        self.load_reg_from_mem(tag_base, width)?;
                        let start_lo = *niche_start as u16;
                        let start_hi = (*niche_start >> 16) as u16;
                        self.code.emit(&[0x2d]); // sub ax, start_lo
                        self.code.word(start_lo);
                        self.code.emit(&[0x81, 0xda]); // sbb dx, start_hi
                        self.code.word(start_hi);
                        self.code.emit(&[0x85, 0xd2]); // test dx, dx
                        self.emit_branch(0x75, &l_untagged);
                        if range == 0 {
                            self.code.emit(&[0x85, 0xc0]);
                            self.emit_branch(0x75, &l_untagged);
                        } else {
                            self.code.emit(&[0x3d]);
                            self.code.word(range);
                            self.emit_branch(0x77, &l_untagged);
                        }
                    } else {
                        self.load_reg_from_mem(tag_base, width)?;
                        if (*niche_start as u16) != 0 {
                            self.code.emit(&[0x2d]);
                            self.code.word(*niche_start as u16);
                        }
                        if width == 1 {
                            self.code.emit(&[0x30, 0xe4]); // xor ah, ah
                        }
                        if range == 0 {
                            self.code.emit(&[0x85, 0xc0]);
                            self.emit_branch(0x75, &l_untagged);
                        } else {
                            self.code.emit(&[0x3d]);
                            self.code.word(range);
                            self.emit_branch(0x77, &l_untagged);
                        }
                    }

                    // 2. In-range branch: map AX (`rel`) -> exact `discr_width`-byte discriminant.
                    if discr_width <= 4 {
                        if range == 0 {
                            self.immediate(base_discr, discr_width)?;
                        } else if is_linear {
                            if discr_width <= 2 {
                                if (base_discr as u16) != 0 {
                                    self.code.emit(&[0x05]);
                                    self.code.word(base_discr as u16);
                                }
                            } else {
                                self.code.emit(&[0x31, 0xd2]); // xor dx, dx
                                if (base_discr as u32) != 0 {
                                    self.code.emit(&[0x05]);
                                    self.code.word(base_discr as u16);
                                    self.code.emit(&[0x81, 0xd2]); // adc dx, hi
                                    self.code.word((base_discr >> 16) as u16);
                                }
                            }
                        } else {
                            let mut tbl =
                                Vec::with_capacity(niche_discrs.len() * discr_width as usize);
                            for &d in &niche_discrs {
                                tbl.extend_from_slice(&d.to_le_bytes()[..discr_width as usize]);
                            }
                            let sym = self.consts.intern_bytes(discr_width.min(2) as usize, &tbl);
                            self.code.emit(&[0x89, 0xc6]); // mov si, ax
                            self.scale_index(discr_width)?;
                            self.code.mov_reg_near(3, &sym, 0);
                            self.code.emit(&[0x01, 0xf3]); // add bx, si
                            self.load_reg_via_bx(discr_width)?;
                        }
                        self.emit_jmp(&l_done);
                        self.emit_label(&l_untagged);
                        self.immediate(untagged_discr, discr_width)?;
                        self.emit_label(&l_done);
                        return finish_reg(self);
                    }

                    // Wide discriminant (8B or 16B)
                    let dst = dst.ok_or("wide discriminant requires destination place")?;
                    let sa = self
                        .slots
                        .scratch_a
                        .ok_or("missing scratch_a for wide discr")?;
                    let dst_w = (discr_width / 2) as i16;
                    if range == 0 {
                        self.store_const_to_bp(sa, discr_width, base_discr)?;
                    } else if is_linear {
                        self.code.bp_operand(0x89, 0, sa);
                        for k in 1..dst_w {
                            self.code.bp_operand(0xc7, 0, sa + k * 2);
                            self.code.word(0);
                        }
                        if base_discr != 0 {
                            let sb = self
                                .slots
                                .scratch_b
                                .ok_or("missing scratch_b for wide niche")?;
                            self.store_const_to_bp(sb, discr_width, base_discr)?;
                            for k in 0..dst_w {
                                self.code.bp_operand(0x8b, 0, sb + k * 2);
                                self.code.bp_operand(
                                    if k == 0 { 0x01 } else { 0x11 },
                                    0,
                                    sa + k * 2,
                                );
                            }
                        }
                    } else {
                        let mut tbl = Vec::with_capacity(niche_discrs.len() * discr_width as usize);
                        for &d in &niche_discrs {
                            tbl.extend_from_slice(&d.to_le_bytes()[..discr_width as usize]);
                        }
                        let sym = self.consts.intern_bytes(2, &tbl);
                        self.code.emit(&[0x89, 0xc6]);
                        self.scale_index(discr_width)?;
                        self.code.mov_reg_near(3, &sym, 0);
                        self.code.emit(&[0x01, 0xf3]);
                        for k in 0..dst_w {
                            if k == 0 {
                                self.code.emit(&[0x8b, 0x07]);
                            } else {
                                self.code.emit(&[0x8b, 0x47, (k * 2) as u8]);
                            }
                            self.code.bp_operand(0x89, 0, sa + k * 2);
                        }
                    }
                    self.emit_jmp(&l_done);
                    self.emit_label(&l_untagged);
                    self.store_const_to_bp(sa, discr_width, untagged_discr)?;
                    self.emit_label(&l_done);
                    return self.copy_bp_wide_to_place(sa, dst, dst_w);
                }

                // TagEncoding::Direct
                if width > 4 {
                    // Wide tag (8B or 16B: #[repr(i64)] / #[repr(u64)] / #[repr(i128)] / #[repr(u128)])
                    let nwords = (width / 2) as i16;
                    let sa = self
                        .slots
                        .scratch_a
                        .ok_or("missing scratch_a for wide discr")?;
                    for k in 0..nwords {
                        self.emit_mem_op(0x8b, 0, tag_base, k * 2);
                        self.code.bp_operand(0x89, 0, sa + k * 2);
                    }
                    if discr_width <= 4 {
                        self.load_reg_from_bp(sa, discr_width)?;
                        return finish_reg(self);
                    }
                    let dst = dst.ok_or("wide discriminant requires destination place")?;
                    let dst_w = (discr_width / 2) as i16;
                    if dst_w > nwords {
                        if is_signed(discr_ty) {
                            self.code.bp_operand(0x8b, 0, sa + (nwords - 1) * 2);
                            self.code.emit(&[0x99]);
                            for k in nwords..dst_w {
                                self.code.bp_operand(0x89, 2, sa + k * 2);
                            }
                        } else {
                            for k in nwords..dst_w {
                                self.code.bp_operand(0xc7, 0, sa + k * 2);
                                self.code.word(0);
                            }
                        }
                    }
                    return self.copy_bp_wide_to_place(sa, dst, dst_w);
                }

                self.load_reg_from_mem(tag_base, width)?;
                let signed_tag = is_signed(discr_ty);
                if discr_width > 4 {
                    let dst = dst.ok_or("wide discriminant requires destination place")?;
                    let sa = self
                        .slots
                        .scratch_a
                        .ok_or("missing scratch_a for wide discr")?;
                    let dst_w = (discr_width / 2) as i16;
                    if width == 1 && signed_tag {
                        self.code.emit(&[0x98]);
                    }
                    if width <= 2 {
                        if signed_tag {
                            self.code.emit(&[0x99]);
                        } else {
                            self.code.emit(&[0x31, 0xd2]);
                        }
                        self.code.bp_operand(0x89, 0, sa);
                        for k in 1..dst_w {
                            self.code.bp_operand(0x89, 2, sa + k * 2);
                        }
                    } else {
                        self.code.bp_operand(0x89, 0, sa);
                        self.code.bp_operand(0x89, 2, sa + 2);
                        if signed_tag {
                            self.code.emit(&[0x89, 0xd0, 0x99]);
                            for k in 2..dst_w {
                                self.code.bp_operand(0x89, 2, sa + k * 2);
                            }
                        } else {
                            for k in 2..dst_w {
                                self.code.bp_operand(0xc7, 0, sa + k * 2);
                                self.code.word(0);
                            }
                        }
                    }
                    return self.copy_bp_wide_to_place(sa, dst, dst_w);
                }
                if discr_width > width {
                    if width == 1 && signed_tag {
                        self.code.emit(&[0x98]);
                    }
                    if width <= 2 && discr_width > 2 {
                        if signed_tag {
                            self.code.emit(&[0x99]);
                        } else {
                            self.code.emit(&[0x31, 0xd2]);
                        }
                    }
                }
                finish_reg(self)
            }
        }
    }

    /// Emit fused `tmp = discriminant(src); switchInt(tmp) -> targets` without spilling `tmp`!
    fn emit_fused_discriminant_switch(
        &mut self,
        src: Place<'tcx>,
        discr_width: u64,
        targets: &SwitchTargets,
        next_bb: Option<BasicBlock>,
        resolve: &impl Fn(BasicBlock) -> BasicBlock,
        label: &impl Fn(BasicBlock) -> String,
    ) -> Result<(), String> {
        let (base, data, _) = self.addr_with_meta_base(src, false)?;
        // Ultra-compact direct memory compare for 2-way Niche (`Option<&T>`, `Option<NonZero*>`)
        // and 1-arm Direct tag (`Option<T>`, `Result<T, E>`).
        if let Variants::Multiple {
            tag,
            tag_encoding,
            tag_field,
            ..
        } = &data.variants
        {
            let width = tag.size(&self.tcx).bytes();
            let off = data.fields.offset(tag_field.as_usize()).bytes() as u16;
            let tag_base = if off == 0 {
                Some(base)
            } else {
                base.offset_by(off as i16)
            };
            if let Some(tb) = tag_base {
                match tag_encoding {
                    TagEncoding::Niche {
                        untagged_variant,
                        niche_variants,
                        niche_start,
                    } if niche_variants.start == niche_variants.last && matches!(width, 1 | 2) => {
                        let disc_of = |v: VariantIdx| -> u128 {
                            data.ty
                                .discriminant_for_variant(self.tcx, v)
                                .map(|d| d.val)
                                .unwrap_or(v.as_u32() as u128)
                        };
                        let niche_bb =
                            resolve(targets.target_for_value(disc_of(niche_variants.start)));
                        let untagged_bb =
                            resolve(targets.target_for_value(disc_of(*untagged_variant)));
                        if niche_bb == untagged_bb {
                            self.flush_peephole();
                            if Some(niche_bb) != next_bb {
                                self.emit_jmp(&label(niche_bb));
                            }
                            return Ok(());
                        }
                        if width == 1 {
                            self.emit_mem_op(0x80, 7, tb, 0); // cmp byte [tb], niche_start
                            self.code.emit(&[*niche_start as u8]);
                        } else {
                            self.mem_alu_imm16(7, tb, 0, *niche_start as u16); // cmp word [tb], niche_start
                        }
                        self.emit_cc_branch_targets(
                            4,
                            Some(niche_bb),
                            Some(untagged_bb),
                            next_bb,
                            label,
                        );
                        return Ok(());
                    }
                    TagEncoding::Direct if width == discr_width && matches!(width, 1 | 2) => {
                        let mut it = targets.iter();
                        if let (Some((val, dest)), None) = (it.next(), it.next()) {
                            let dest = resolve(dest);
                            let oth = resolve(targets.otherwise());
                            if dest == oth {
                                self.flush_peephole();
                                if Some(dest) != next_bb {
                                    self.emit_jmp(&label(dest));
                                }
                                return Ok(());
                            }
                            if width == 1 {
                                self.emit_mem_op(0x80, 7, tb, 0); // cmp byte [tb], imm8
                                self.code.emit(&[val as u8]);
                            } else {
                                self.mem_alu_imm16(7, tb, 0, val as u16); // cmp word [tb], imm
                            }
                            self.emit_cc_branch_targets(4, Some(dest), Some(oth), next_bb, label);
                            return Ok(());
                        } else if width == 1 {
                            // Multi-arm 1B Direct tag: `mov al, [tb]` (no `xor ax, ax`!)
                            self.emit_mem_op(0x8a, 0, tb, 0);
                            self.flush_peephole();
                            self.peep_in_cfg = true;
                            for (val, dest) in targets.iter() {
                                self.code.emit(&[0x3c, val as u8]);
                                self.emit_branch(0x74, &label(resolve(dest)));
                            }
                            let oth = resolve(targets.otherwise());
                            if Some(oth) != next_bb {
                                self.emit_jmp(&label(oth));
                            }
                            return Ok(());
                        }
                    }
                    _ => {}
                }
            }
        }
        // General <=4B discriminant in AL / AX / DX:AX -> switch directly without temp slot!
        self.emit_discriminant_from_mem(base, data, None)?;
        self.emit_switch_on_reg(discr_width, targets, next_bb, resolve, label)
    }

    fn emit_switch_on_reg(
        &mut self,
        width: u64,
        targets: &SwitchTargets,
        next_bb: Option<BasicBlock>,
        resolve: &impl Fn(BasicBlock) -> BasicBlock,
        label: &impl Fn(BasicBlock) -> String,
    ) -> Result<(), String> {
        let mut it = targets.iter();
        if width <= 2
            && let (Some((val, dest)), None) = (it.next(), it.next())
        {
            let dest = resolve(dest);
            let oth = resolve(targets.otherwise());
            if width == 1 {
                if val as u8 == 0 {
                    self.code.emit(&[0x84, 0xc0]); // test al, al
                } else {
                    self.code.emit(&[0x3c, val as u8]);
                }
            } else if val as u16 == 0 {
                self.code.emit(&[0x85, 0xc0]);
            } else {
                self.code.emit(&[0x3d]);
                self.code.word(val as u16);
            }
            self.emit_cc_branch_targets(4, Some(dest), Some(oth), next_bb, label);
            return Ok(());
        }
        for (val, dest) in targets.iter() {
            let next = if width > 2 {
                Some(self.fresh_label("sw"))
            } else {
                self.flush_peephole();
                self.peep_in_cfg = true;
                None
            };
            if width > 2 {
                if width != 4 {
                    return Err(format!("switch width {width} unsupported"));
                }
                self.code.arithmetic_word(0xfa, (val >> 16) as u16);
                self.emit_branch(0x75, next.as_ref().unwrap());
            }
            if width == 1 {
                self.code.emit(&[0x3c, val as u8]);
            } else if val as u16 == 0 {
                self.code.emit(&[0x85, 0xc0]);
            } else {
                self.code.emit(&[0x3d]);
                self.code.word(val as u16);
            }
            self.emit_branch(0x74, &label(resolve(dest)));
            if let Some(next_lbl) = next {
                self.emit_label(&next_lbl);
            }
        }
        let oth = resolve(targets.otherwise());
        self.flush_peephole();
        if Some(oth) != next_bb {
            self.emit_jmp(&label(oth));
        }
        Ok(())
    }

    pub fn operand(&mut self, v: &Operand<'tcx>) -> Result<(), String> {
        match v {
            Operand::Copy(p) | Operand::Move(p) => self.load_place_to_reg(*p),
            Operand::RuntimeChecks(rc) => self.immediate(u128::from(rc.value(self.tcx.sess)), 1),
            Operand::Constant(c) => {
                let env = ty::TypingEnv::fully_monomorphized();
                let width = layout(self.tcx, c.const_.ty())?.size.bytes();
                if width == 0 {
                    return Ok(());
                }
                if let Some(x) = c.const_.try_eval_scalar_int(self.tcx, env) {
                    return self.immediate(x.to_bits_unchecked(), width);
                }
                match c
                    .const_
                    .eval(self.tcx, env, c.span)
                    .map_err(|e| format!("constant: {e:?}"))?
                {
                    ConstValue::ZeroSized => Ok(()),
                    ConstValue::Scalar(Scalar::Int(x)) => {
                        self.immediate(x.to_bits_unchecked(), width)
                    }
                    ConstValue::Scalar(Scalar::Ptr(ptr, _)) => {
                        let (prov, off) = ptr.into_raw_parts();
                        match self.tcx.global_alloc(prov.alloc_id()) {
                            GlobalAlloc::TypeId { .. } => {
                                return self.immediate(off.bytes() as u128, width);
                            }
                            GlobalAlloc::Memory(alloc) if alloc.inner().len() == 0 => {
                                let val = alloc.inner().align.bytes().wrapping_add(off.bytes());
                                return self.immediate(val as u128, width);
                            }
                            _ => {}
                        }
                        let (kind, sym) =
                            self.consts
                                .intern_alloc(self.tcx, prov.alloc_id(), self.queue)?;
                        match kind {
                            RelocKind::Near16 => {
                                self.code.mov_reg_near(0, &sym, off.bytes() as i16);
                            }
                            RelocKind::Thunk16 => {
                                self.code.mov_reg_thunk(0, &sym);
                            }
                            _ => return Err("unexpected pointer relocation kind".into()),
                        }
                        Ok(())
                    }
                    ConstValue::Slice { alloc_id, meta } => {
                        if let GlobalAlloc::Memory(alloc) = self.tcx.global_alloc(alloc_id)
                            && alloc.inner().len() == 0
                        {
                            // Dangling empty slice `&[]` / `""`: emit aligned non-null pointer
                            // directly without wasting an empty RODATA symbol or relocation.
                            let align = alloc.inner().align.bytes().max(1) as u16;
                            self.code.emit(&[0xb8]); // mov ax, align
                            self.code.word(align);
                            self.code.emit(&[0xba]); // mov dx, meta
                            self.code.word(meta as u16);
                            return Ok(());
                        }
                        let (kind, sym) =
                            self.consts.intern_alloc(self.tcx, alloc_id, self.queue)?;
                        if kind != RelocKind::Near16 {
                            return Err("slice literal was not near data".into());
                        }
                        self.code.mov_reg_near(0, &sym, 0);
                        self.code.emit(&[0xba]); // mov dx, meta
                        self.code.word(meta as u16);
                        Ok(())
                    }
                    ConstValue::Indirect { alloc_id, offset } if width <= 4 => {
                        let (kind, sym) =
                            self.consts.intern_alloc(self.tcx, alloc_id, self.queue)?;
                        if kind != RelocKind::Near16 {
                            return Err("indirect constant was not near data".into());
                        }
                        self.code.mov_reg_near(3, &sym, offset.bytes() as i16); // mov bx, offset
                        self.load_reg_via_bx(width)
                    }
                    other => Err(format!("unsupported constant {other:?} (width {width})")),
                }
            }
        }
    }

    fn assign_bits(&mut self, p: Place<'tcx>, bits: u128) -> Result<(), String> {
        debug_assert!(p.projection.is_empty());
        if p.local == RETURN_PLACE
            && let Some(bytes) = self.slots.direct_result
        {
            return self.immediate(bits, u64::from(bytes));
        }
        if let Some(rd) = self.reg_place(p).or_else(|| self.reg32_place(p)) {
            let wide = self.reg32_place(p).is_some();
            let bx_ok = self.bx_cache_valid();
            if wide {
                self.code.emit(&[0x66]);
            }
            if bits == 0 {
                self.code.emit(&[0x31, 0xc0 | (rd << 3) | rd]);
            } else {
                self.code.emit(&[0xb8 | rd]);
                self.code.word(bits as u16);
                if wide {
                    self.code.word((bits >> 16) as u16);
                }
            }
            self.keep_bx_cache(bx_ok);
            return Ok(());
        }
        let (base, l, _) = self.addr_with_meta_base(p, false)?;
        self.store_const_to_mem(base, l.size.bytes(), bits)
    }

    fn assign(&mut self, p: Place<'tcx>, r: &Rvalue<'tcx>) -> Result<(), String> {
        match r {
            Rvalue::Use(v, _) => self.copy_operand_to_place(v, p),
            Rvalue::CopyForDeref(src) => self.copy_operand_to_place(&Operand::Copy(*src), p),
            Rvalue::WrapUnsafeBinder(v, _) => self.copy_operand_to_place(v, p),
            Rvalue::Reborrow(_, _, src) => self.copy_operand_to_place(&Operand::Copy(*src), p),
            Rvalue::Repeat(value, count) => self.assign_repeat(p, value, *count),
            Rvalue::Aggregate(kind, fields) => self.assign_aggregate(p, kind, fields),
            Rvalue::BinaryOp(op, operands) => {
                self.emit_binop_to_place(p, *op, &operands.0, &operands.1)
            }
            Rvalue::UnaryOp(op, v) => self.emit_unop_to_place(p, *op, v),
            Rvalue::Cast(kind, val, to) => self.emit_cast_to_place(p, *kind, val, *to),
            Rvalue::Ref(_, _, target) | Rvalue::RawPtr(_, target) => {
                let ptr_size = layout(self.tcx, p.ty(self.body, self.tcx).ty)?.size.bytes();
                let (base, _, has_meta) = self.addr_with_meta_base(*target, ptr_size == 4)?;
                if ptr_size == 4 && !has_meta {
                    return Err(format!("missing wide-pointer metadata for {target:?}"));
                }
                if ptr_size == 2
                    && let Some(rd) = self.reg_place(p)
                {
                    let bx_ok = self.bx_cache_valid();
                    self.materialize_base_to_reg(rd, base); // lea/mov si/di, base (2-3B)
                    self.keep_bx_cache(bx_ok);
                    return Ok(());
                }
                let bx_ok = self.bx_cache_valid();
                self.materialize_base_to_reg(0, base); // lea/mov ax, base
                self.keep_bx_cache(bx_ok);
                self.store_reg_to_place(p)
            }
            Rvalue::Discriminant(src) => {
                let (base, data, _) = self.addr_with_meta_base(*src, false)?;
                self.emit_discriminant_from_mem(base, data, Some(p))
            }
            Rvalue::ThreadLocalRef(def_id) => {
                // Single-threaded 16-bit DOS: thread-local statics lower as normal near statics.
                let sym = self.consts.intern_static(self.tcx, *def_id, self.queue)?;
                self.code.mov_reg_near(0, &sym, 0);
                self.store_reg_to_place(p)
            }
        }
    }

    fn assign_repeat(
        &mut self,
        p: Place<'tcx>,
        value: &Operand<'tcx>,
        count: ty::Const<'tcx>,
    ) -> Result<(), String> {
        let count = count
            .try_to_target_usize(self.tcx)
            .ok_or("array repeat length")?;
        let stride = layout(self.tcx, value.ty(self.body, self.tcx))?
            .size
            .bytes();
        if count == 0 || stride == 0 {
            return Ok(());
        }
        if stride == 4
            && let Operand::Constant(c) = value
            && let Some(scalar) = c
                .const_
                .try_eval_scalar_int(self.tcx, ty::TypingEnv::fully_monomorphized())
        {
            self.addr(p)?;
            self.code.emit(&[0x89, 0xdf, 0x1e, 0x07]); // mov di, bx; push ds; pop es
            let bits = scalar.to_bits_unchecked();
            if bits == 0 {
                self.code.emit(&[0x31, 0xc0, 0xb9]);
                self.code.word((count * 2) as u16);
                self.code.emit(&[0xf3, 0xab]);
            } else {
                self.immediate(bits, 4)?;
                self.code.emit(&[0xb9]);
                self.code.word(count as u16);
                self.code.emit(&[0xab, 0x92, 0xab, 0x92, 0xe2, 0xfa]);
            }
            return Ok(());
        }
        if stride <= 2 {
            self.addr(p)?;
            self.code.emit(&[0x53]); // push dst
            self.operand(value)?;
            self.code.emit(&[0x5f, 0x1e, 0x07, 0xb9]); // pop di; push ds; pop es; mov cx, count
            self.code.word(count as u16);
            match stride {
                1 => self.code.emit(&[0xf3, 0xaa]),
                2 => self.code.emit(&[0xf3, 0xab]),
                _ => unreachable!(),
            }
            return Ok(());
        }
        // General stride > 2 (handles places, zero constants, and relocatable constants!)
        if let Operand::Constant(c) = value {
            let env = ty::TypingEnv::fully_monomorphized();
            if let Ok(ConstValue::Indirect { alloc_id, offset }) =
                c.const_.eval(self.tcx, env, c.span)
                && let GlobalAlloc::Memory(mem) = self.tcx.global_alloc(alloc_id)
            {
                let alloc = mem.inner();
                let at = offset.bytes_usize();
                let bytes =
                    alloc.inspect_with_uninit_and_ptr_outside_interpreter(at..at + stride as usize);
                if alloc.provenance().ptrs().is_empty() && bytes.iter().all(|&b| b == 0) {
                    self.addr(p)?;
                    self.code.emit(&[0x89, 0xdf, 0x1e, 0x07, 0x31, 0xc0, 0xb9]);
                    self.code.word((stride * count) as u16);
                    self.code.emit(&[0xf3, 0xaa]);
                    return Ok(());
                }
            }
        }
        self.addr(p)?;
        self.code.emit(&[0x53]); // push dst
        self.addr_of_operand_to_si(value)?;
        self.code.emit(&[0x89, 0xf0, 0x5f, 0x1e, 0x07, 0xba]); // mov ax,si; pop di; push ds; pop es; mov dx,count
        self.code.word(count as u16);
        let lbl = self.fresh_label("rep");
        self.emit_label(&lbl);
        self.code.emit(&[0x89, 0xc6, 0xb9]); // mov si, ax; mov cx, stride
        self.code.word(stride as u16);
        self.code.emit(&[0xf3, 0xa4, 0x4a]); // rep movsb; dec dx
        self.emit_branch(0x75, &lbl);
        Ok(())
    }

    fn assign_aggregate(
        &mut self,
        p: Place<'tcx>,
        kind: &AggregateKind<'tcx>,
        fields: &rustc_index::IndexVec<FieldIdx, Operand<'tcx>>,
    ) -> Result<(), String> {
        let env = ty::TypingEnv::fully_monomorphized();
        let cx = LayoutCx::new(self.tcx, env);

        if matches!(kind, AggregateKind::RawPtr(_, _)) {
            let dst_size = layout(self.tcx, p.ty(self.body, self.tcx).ty)?.size.bytes();
            self.operand(&fields[FieldIdx::from_u32(0)])?; // AX = data ptr
            if dst_size == 4 {
                self.code.emit(&[0x50]); // push data ptr
                self.operand(&fields[FieldIdx::from_u32(1)])?; // AX = metadata
                self.code.emit(&[0x89, 0xc2, 0x58]); // mov dx, ax; pop ax
            }
            return self.store_reg_to_place(p);
        }

        if is_simple_bp_place(&self.slots, p) {
            let (at, base) = address(self.tcx, self.body, &self.slots, p)?;
            let (data, union_field, discr_variant) = match kind {
                AggregateKind::Tuple
                | AggregateKind::Array(_)
                | AggregateKind::Closure(_, _)
                | AggregateKind::CoroutineClosure(_, _) => (base, None, None),
                AggregateKind::Coroutine(_, _) => (base, None, Some(VariantIdx::ZERO)),
                AggregateKind::Adt(_, variant, _, _, active_field) => {
                    if let Some(af) = active_field {
                        (base, Some(*af), None)
                    } else {
                        (base.for_variant(&cx, *variant), None, Some(*variant))
                    }
                }
                AggregateKind::RawPtr(_, _) => unreachable!(),
            };
            // Count how many scalar zero fields we have so we can share a single `xor ax, ax`.
            let mut zero_count = 0usize;
            for (field, operand) in fields.iter_enumerated() {
                let fidx = union_field.unwrap_or(field).as_usize();
                let width = data.field(&cx, fidx).size.bytes();
                if matches!(width, 1 | 2 | 4)
                    && let Operand::Constant(c) = operand
                    && let Some(s) = c.const_.try_eval_scalar_int(self.tcx, env)
                    && s.to_bits_unchecked() == 0
                {
                    zero_count += 1;
                }
            }
            let mut ax_is_zero = false;
            for (field, operand) in fields.iter_enumerated() {
                let fidx = union_field.unwrap_or(field).as_usize();
                let offset = data.fields.offset(fidx).bytes() as i16;
                let width = data.field(&cx, fidx).size.bytes();
                if width == 0 {
                    continue;
                }
                if width > 4 {
                    self.addr_of_operand_to_si(operand)?;
                    self.code.bp_operand(0x8d, 7, at + offset); // lea di, [bp+at+offset]
                    self.code.emit(&[0x1e, 0x07]); // push ds; pop es
                    self.emit_word_copy(width as u16);
                    ax_is_zero = false;
                } else if let Operand::Constant(c) = operand
                    && let Some(s) = c.const_.try_eval_scalar_int(self.tcx, env)
                {
                    let bits = s.to_bits_unchecked();
                    if bits == 0 && (zero_count >= 2 || width == 4) {
                        if !ax_is_zero {
                            self.code.emit(&[0x31, 0xc0]); // xor ax, ax
                            ax_is_zero = true;
                        }
                        match width {
                            1 => self.code.bp_operand(0x88, 0, at + offset),
                            2 => self.code.bp_operand(0x89, 0, at + offset),
                            3 => {
                                self.code.bp_operand(0x89, 0, at + offset);
                                self.code.bp_operand(0x88, 0, at + offset + 2);
                            }
                            4 => {
                                self.code.bp_operand(0x89, 0, at + offset);
                                self.code.bp_operand(0x89, 0, at + offset + 2);
                            }
                            _ => unreachable!(),
                        }
                    } else {
                        // Direct `C6`/`C7` imm store preserves `AX` (so `ax_is_zero` stays intact!).
                        self.store_const_to_mem(MemBase::Bp(at + offset), width, bits)?;
                    }
                } else if width == 2
                    && let Operand::Copy(src) | Operand::Move(src) = operand
                    && let Some(rs) = self.reg_place(*src)
                {
                    self.code.bp_operand(0x89, rs, at + offset); // mov [bp+dst], si/di (3B, keeps ax_is_zero!)
                } else if width == 4
                    && let Operand::Copy(src) | Operand::Move(src) = operand
                    && let Some(rs) = self.reg32_place(*src)
                {
                    self.code.emit(&[0x66]);
                    self.code.bp_operand(0x89, rs, at + offset); // mov [bp+dst], esi/edi (4B, keeps ax_is_zero!)
                } else if width == 1
                    && let Operand::Copy(src) | Operand::Move(src) = operand
                    && is_simple_bp_place(&self.slots, *src)
                {
                    let (src_at, _) = address(self.tcx, self.body, &self.slots, *src)?;
                    if src_at != at + offset {
                        self.code.bp_operand(0x8a, 0, src_at); // mov al, [bp+src]
                        self.code.bp_operand(0x88, 0, at + offset); // mov [bp+dst], al
                        ax_is_zero = false;
                    }
                } else {
                    self.operand(operand)?;
                    transfer(self.code, at + offset, width, true)?;
                    ax_is_zero = false;
                }
            }
            if let Some(variant) = discr_variant
                && let Some((off, len, bits)) = tag_value(base, self.tcx, variant)
            {
                if ax_is_zero && bits == 0 && len <= 2 {
                    self.code
                        .bp_operand(if len == 1 { 0x88 } else { 0x89 }, 0, at + off);
                } else {
                    self.store_const_to_bp(at + off, len, bits)?;
                }
            }
            return Ok(());
        }

        // General destination place (e.g. `*ptr = MyStruct { ... }` or `arr[i] = ...`)
        let (dst_mem, base, _) = self.addr_with_meta_base(p, false)?;
        let (data, union_field, discr_variant) = match kind {
            AggregateKind::Tuple
            | AggregateKind::Array(_)
            | AggregateKind::Closure(_, _)
            | AggregateKind::CoroutineClosure(_, _) => (base, None, None),
            AggregateKind::Coroutine(_, _) => (base, None, Some(VariantIdx::ZERO)),
            AggregateKind::Adt(_, variant, _, _, active_field) => {
                if let Some(af) = active_field {
                    (base, Some(*af), None)
                } else {
                    (base.for_variant(&cx, *variant), None, Some(*variant))
                }
            }
            AggregateKind::RawPtr(_, _) => unreachable!(),
        };
        let op_clobbers_bx =
            |tcx: TyCtxt<'tcx>, slots: &Slots, op: &Operand<'tcx>, width: u64| -> bool {
                if width == 0 {
                    return false;
                }
                if width > 4 {
                    return true;
                }
                match op {
                    Operand::Copy(sp) | Operand::Move(sp) => {
                        !(is_simple_bp_place(slots, *sp)
                            || (sp.projection.is_empty()
                                && slots.reg_alloc[sp.local.as_usize()].is_some()))
                    }
                    Operand::Constant(c) => c.const_.try_eval_scalar_int(tcx, env).is_none(),
                    Operand::RuntimeChecks(_) => false,
                }
            };
        let needs_save = fields.iter_enumerated().any(|(field, op)| {
            let fidx = union_field.unwrap_or(field).as_usize();
            let width = data.field(&cx, fidx).size.bytes();
            op_clobbers_bx(self.tcx, &self.slots, op, width)
        });
        let (dst_slot, work_base) = if needs_save {
            let slot = self
                .slots
                .scratch_a
                .ok_or("missing scratch slot for indirect aggregate")?;
            self.materialize_base_to_reg(3, dst_mem);
            self.code.bp_operand(0x89, 3, slot); // mov [bp+dst_slot], bx
            (Some(slot), MemBase::Reg(3, 0))
        } else {
            (None, dst_mem)
        };
        let mut bx_valid = true;
        for (field, operand) in fields.iter_enumerated() {
            let fidx = union_field.unwrap_or(field).as_usize();
            let offset = data.fields.offset(fidx).bytes() as i16;
            let width = data.field(&cx, fidx).size.bytes();
            if width == 0 {
                continue;
            }
            let fbase = work_base
                .offset_by(offset)
                .ok_or("aggregate field offset overflow")?;
            if width > 4 {
                self.addr_of_operand_to_si(operand)?;
                let slot = dst_slot.unwrap();
                self.code.bp_operand(0x8b, 7, slot); // mov di, [bp+dst_slot]
                if offset != 0 {
                    self.code.arithmetic_word(0xc7, offset as u16); // add di, offset
                }
                self.code.emit(&[0x1e, 0x07]); // push ds; pop es
                self.emit_word_copy(width as u16);
                bx_valid = false;
            } else if let Operand::Constant(c) = operand
                && let Some(s) = c.const_.try_eval_scalar_int(self.tcx, env)
            {
                if !bx_valid {
                    self.code.bp_operand(0x8b, 3, dst_slot.unwrap());
                    bx_valid = true;
                }
                self.store_const_to_mem(fbase, width, s.to_bits_unchecked())?;
            } else if width == 2
                && let Operand::Copy(sp) | Operand::Move(sp) = operand
                && let Some(rs) = self.reg_place(*sp)
            {
                if !bx_valid {
                    self.code.bp_operand(0x8b, 3, dst_slot.unwrap());
                    bx_valid = true;
                }
                self.emit_mem_op(0x89, rs, fbase, 0); // mov [fbase], si/di (2-3B)
            } else if width == 4
                && let Operand::Copy(sp) | Operand::Move(sp) = operand
                && let Some(rs) = self.reg32_place(*sp)
            {
                if !bx_valid {
                    self.code.bp_operand(0x8b, 3, dst_slot.unwrap());
                    bx_valid = true;
                }
                self.code.emit(&[0x66]);
                self.emit_mem_op(0x89, rs, fbase, 0); // mov [fbase], esi/edi (3-4B)
            } else {
                let clobbers = op_clobbers_bx(self.tcx, &self.slots, operand, width);
                if width == 1
                    && let Operand::Copy(sp) | Operand::Move(sp) = operand
                    && is_simple_bp_place(&self.slots, *sp)
                {
                    let (src_at, _) = address(self.tcx, self.body, &self.slots, *sp)?;
                    self.code.bp_operand(0x8a, 0, src_at); // mov al, [bp+src]
                } else {
                    self.operand(operand)?;
                }
                if clobbers {
                    bx_valid = false;
                }
                if !bx_valid {
                    self.code.bp_operand(0x8b, 3, dst_slot.unwrap());
                    bx_valid = true;
                }
                self.store_reg_to_mem(fbase, width)?;
            }
        }
        if let Some(variant) = discr_variant
            && let Some((off, len, bits)) = tag_value(base, self.tcx, variant)
        {
            if !bx_valid {
                self.code.bp_operand(0x8b, 3, dst_slot.unwrap());
            }
            let tbase = work_base
                .offset_by(off)
                .ok_or("aggregate tag offset overflow")?;
            self.store_const_to_mem(tbase, len, bits)?;
        }
        Ok(())
    }

    fn emit_result(
        &mut self,
        rv: &Rvalue<'tcx>,
        out: crate::result::ResultPlan,
    ) -> Result<(), String> {
        use crate::result::ResultOp;
        let (input, rhs) = match rv {
            Rvalue::Use(v, _) | Rvalue::Cast(_, v, _) | Rvalue::UnaryOp(_, v) => (v, None),
            Rvalue::BinaryOp(_, pair) if matches!(out.op(), ResultOp::Binary(_)) => {
                (&pair.0, Some(&pair.1))
            }
            Rvalue::BinaryOp(_, pair) => (&pair.1, None), // 0 - x
            _ => return Err("invalid terminal return".into()),
        };
        let frame_offset = |v: &Operand<'tcx>| -> Result<i16, String> {
            let (Operand::Copy(p) | Operand::Move(p)) = v else {
                return Err("expected fixed result operand".into());
            };
            debug_assert!(is_simple_bp_place(&self.slots, *p));
            Ok(address(self.tcx, self.body, &self.slots, *p)?.0)
        };
        let right = rhs.map(frame_offset).transpose()?;
        let src = if layout(self.tcx, input.ty(self.body, self.tcx))?
            .size
            .bytes()
            > 4
        {
            Some(frame_offset(input)?)
        } else {
            self.operand(input)?;
            None
        };
        // The terminal compact template may include a private LOOP. Its
        // displacement and flag dependencies must survive unchanged.
        self.flush_peephole();
        let unroll = out.unroll(self.tune.speed, self.tune.min_size);
        out.emit(self.code, self.cpu, unroll, src, right);
        self.peep_start = self.code.bytes.len();
        self.bx_cache = None;
        Ok(())
    }

    fn emit_transfer(
        &mut self,
        p: Place<'tcx>,
        rv: &Rvalue<'tcx>,
        t: crate::transfer::Transfer,
    ) -> Result<(), String> {
        let (Rvalue::Cast(_, val, _) | Rvalue::UnaryOp(_, val)) = rv else {
            return Err("invalid direct transfer".into());
        };
        let src = if t.input_bytes() > 4 {
            let (Operand::Copy(sp) | Operand::Move(sp)) = val else {
                return Err("wide transfer needs frame input".into());
            };
            debug_assert!(is_simple_bp_place(&self.slots, *sp));
            Some(address(self.tcx, self.body, &self.slots, *sp)?.0)
        } else {
            if t.input_bytes() == 4 && self.cpu == 386 {
                self.load_eax_386(val)?;
            } else {
                self.operand(val)?;
            }
            None
        };
        let dst = if t.output_bytes() > 4 {
            debug_assert!(is_simple_bp_place(&self.slots, p));
            Some(address(self.tcx, self.body, &self.slots, p)?.0)
        } else {
            None
        };
        let bx_ok = self.bx_cache_valid();
        t.emit(self.code, self.cpu, src, dst);
        if let Some(at) = dst {
            self.keep_bx_cache_after_bp_store(bx_ok, at, t.output_bytes());
            Ok(())
        } else {
            self.keep_bx_cache(bx_ok);
            self.store_reg_to_place(p)
        }
    }

    fn emit_unop_to_place(
        &mut self,
        p: Place<'tcx>,
        op: UnOp,
        v: &Operand<'tcx>,
    ) -> Result<(), String> {
        let vty = v.ty(self.body, self.tcx);
        let width = layout(self.tcx, vty)?.size.bytes();
        match op {
            UnOp::PtrMetadata => {
                self.operand(v)?;
                self.code.emit(&[0x89, 0xd0]); // mov ax, dx
                self.store_reg_to_place(p)
            }
            UnOp::Not => {
                if width == 2
                    && let Some(rd) = self.reg_place(p)
                    && let Operand::Copy(vp) | Operand::Move(vp) = v
                    && self.reg_place(*vp) == Some(rd)
                {
                    let bx_ok = self.bx_cache_valid();
                    self.code.emit(&[0xf7, 0xd0 | rd]); // not si/di (2B)
                    self.keep_bx_cache(bx_ok);
                    return Ok(());
                }
                if self.cpu == 386 && width == 4 && !vty.is_bool() {
                    if let Some(rd) = self.reg32_place(p)
                        && let Operand::Copy(vp) | Operand::Move(vp) = v
                        && self.reg32_place(*vp) == Some(rd)
                    {
                        let bx_ok = self.bx_cache_valid();
                        self.code.emit(&[0x66, 0xf7, 0xd0 | rd]); // not esi/edi (3B)
                        self.keep_bx_cache(bx_ok);
                        return Ok(());
                    }
                    if is_simple_bp_place(&self.slots, p)
                        && let Operand::Copy(vp) | Operand::Move(vp) = v
                        && is_simple_bp_place(&self.slots, *vp)
                    {
                        let (dst_at, _) = address(self.tcx, self.body, &self.slots, p)?;
                        let (src_at, _) = address(self.tcx, self.body, &self.slots, *vp)?;
                        if dst_at == src_at {
                            let bx_ok = self.bx_cache_valid();
                            self.code.emit(&[0x66]);
                            self.code.bp_operand(0xf7, 2, dst_at); // not dword [bp+d] (4B!)
                            self.keep_bx_cache_after_bp_store(bx_ok, dst_at, 4);
                            return Ok(());
                        }
                    }
                    self.load_eax_386(v)?;
                    let bx_ok = self.bx_cache_valid();
                    self.code.emit(&[0x66, 0xf7, 0xd0]); // not eax (3B)
                    self.keep_bx_cache(bx_ok);
                    return self.store_eax_386(p);
                }
                if width == 8 || width == 16 {
                    let nw = (width / 2) as i16;
                    let sa = self.slots.scratch_a.ok_or("missing scratch slot")?;
                    self.eval_wide_to_bp(v, sa, nw)?;
                    for k in 0..nw {
                        self.code.bp_operand(0xf7, 2, sa + k * 2); // not word [bp+sa+2k]
                    }
                    return self.copy_bp_wide_to_place(sa, p, nw);
                }
                self.operand(v)?;
                let bx_ok = self.bx_cache_valid();
                if vty.is_bool() {
                    self.code.emit(&[0x83, 0xf0, 1]); // xor ax, 1
                } else {
                    self.code.emit(&[0xf7, 0xd0]); // not ax
                    if width == 1 {
                        self.code.emit(&[0x30, 0xe4]); // xor ah, ah
                    } else if width == 4 {
                        self.code.emit(&[0xf7, 0xd2]); // not dx
                    }
                }
                self.keep_bx_cache(bx_ok);
                self.store_reg_to_place(p)
            }
            UnOp::Neg => {
                if !vty.is_floating_point()
                    && width == 2
                    && let Some(rd) = self.reg_place(p)
                    && let Operand::Copy(vp) | Operand::Move(vp) = v
                    && self.reg_place(*vp) == Some(rd)
                {
                    let bx_ok = self.bx_cache_valid();
                    self.code.emit(&[0xf7, 0xd8 | rd]); // neg si/di (2B)
                    self.keep_bx_cache(bx_ok);
                    return Ok(());
                }
                if !vty.is_floating_point() && self.cpu == 386 && width == 4 {
                    if let Some(rd) = self.reg32_place(p)
                        && let Operand::Copy(vp) | Operand::Move(vp) = v
                        && self.reg32_place(*vp) == Some(rd)
                    {
                        let bx_ok = self.bx_cache_valid();
                        self.code.emit(&[0x66, 0xf7, 0xd8 | rd]); // neg esi/edi (3B)
                        self.keep_bx_cache(bx_ok);
                        return Ok(());
                    }
                    if is_simple_bp_place(&self.slots, p)
                        && let Operand::Copy(vp) | Operand::Move(vp) = v
                        && is_simple_bp_place(&self.slots, *vp)
                    {
                        let (dst_at, _) = address(self.tcx, self.body, &self.slots, p)?;
                        let (src_at, _) = address(self.tcx, self.body, &self.slots, *vp)?;
                        if dst_at == src_at {
                            let bx_ok = self.bx_cache_valid();
                            self.code.emit(&[0x66]);
                            self.code.bp_operand(0xf7, 3, dst_at); // neg dword [bp+d] (4B!)
                            self.keep_bx_cache_after_bp_store(bx_ok, dst_at, 4);
                            return Ok(());
                        }
                    }
                    self.load_eax_386(v)?;
                    let bx_ok = self.bx_cache_valid();
                    self.code.emit(&[0x66, 0xf7, 0xd8]); // neg eax (3B)
                    self.keep_bx_cache(bx_ok);
                    return self.store_eax_386(p);
                }
                if vty.is_floating_point() {
                    match width {
                        4 => {
                            // IEEE-754 f32 neg: flip bit 31 (bit 15 of DX)
                            self.operand(v)?;
                            self.code.emit(&[0x81, 0xf2, 0x00, 0x80]); // xor dx, 0x8000
                            return self.store_reg_to_place(p);
                        }
                        8 => {
                            // IEEE-754 f64 neg: flip bit 63 (bit 15 of word 3)
                            let sa = self.slots.scratch_a.ok_or("missing scratch slot")?;
                            self.eval_u64_to_bp(v, sa)?;
                            self.code.bp_operand(0x81, 6, sa + 6); // xor word [bp+sa+6], 0x8000
                            self.code.word(0x8000);
                            return self.copy_bp_u64_to_place(sa, p);
                        }
                        _ => return Err(format!("unsupported float Neg width {width}")),
                    }
                }
                if width == 8 || width == 16 {
                    let nw = (width / 2) as i16;
                    let sa = self.slots.scratch_a.ok_or("missing scratch slot")?;
                    self.eval_wide_to_bp(v, sa, nw)?;
                    for k in 0..nw {
                        self.code.bp_operand(0xf7, 2, sa + k * 2); // not
                    }
                    self.code.bp_operand(0x83, 0, sa); // add +1
                    self.code.emit(&[1]);
                    for k in 1..nw {
                        self.code.bp_operand(0x83, 2, sa + k * 2); // adc +0
                        self.code.emit(&[0]);
                    }
                    return self.copy_bp_wide_to_place(sa, p, nw);
                }
                self.operand(v)?;
                match width {
                    1 => self.code.emit(&[0xf6, 0xd8, 0x30, 0xe4]), // neg al; xor ah, ah
                    2 => self.code.emit(&[0xf7, 0xd8]),             // neg ax
                    4 => self.code.emit(&[0xf7, 0xd8, 0x83, 0xd2, 0, 0xf7, 0xda]), // neg ax; adc dx,0; neg dx
                    _ => return Err(format!("unsupported Neg width {width}")),
                }
                self.store_reg_to_place(p)
            }
        }
    }

    /// Clean up `pushed` bytes of outgoing call arguments without disturbing `DX:AX`.
    fn pop_args(&mut self, pushed: u64) {
        match pushed {
            0 => {}
            2 => self.code.emit(&[0x59]),       // pop cx (1B)
            4 => self.code.emit(&[0x59, 0x5b]), // pop cx; pop bx (2B)
            n => self.code.arithmetic_word(0xc4, n as u16),
        }
    }

    fn emit_cmp_flag_result(&mut self, op: BinOp, signed: bool) {
        use BinOp::*;
        if op == Cmp {
            let lt = if signed { 0x7c } else { 0x72 };
            let gt = if signed { 0x7f } else { 0x77 };
            let l_lt = self.fresh_label("cmp_lt");
            let l_gt = self.fresh_label("cmp_gt");
            let l_done = self.fresh_label("cmp_done");
            self.emit_branch(lt, &l_lt);
            self.emit_branch(gt, &l_gt);
            self.code.emit(&[0x31, 0xc0]); // Equal = 0
            self.emit_jmp(&l_done);
            self.emit_label(&l_lt);
            self.code.emit(&[0xb8, 0xff, 0]); // Less = -1i8 (0xff)
            self.emit_jmp(&l_done);
            self.emit_label(&l_gt);
            self.code.emit(&[0xb8, 1, 0]); // Greater = 1
            self.emit_label(&l_done);
            return;
        }
        let cc = match op {
            Eq => 4,
            Ne => 5,
            Lt if signed => 12,
            Le if signed => 14,
            Gt if signed => 15,
            Ge if signed => 13,
            Lt => 2,
            Gt => 7,
            Le => 6,
            _ => 3,
        };
        self.emit_cc_to_bool(cc);
    }

    fn emit_cc_to_bool(&mut self, cc: u8) {
        // The comparison flags are consumed here. Only zero-extended AX
        // is observed by the following MIR operation.
        match cc {
            2 => self.code.emit(&[0x19, 0xc0, 0xf7, 0xd8]), // sbb ax,ax; neg ax
            3 => self.code.emit(&[0x19, 0xc0, 0x40]),       // sbb ax,ax; inc ax
            _ if self.cpu == 386 => self.code.emit(&[0x0f, 0x90 + cc, 0xc0, 0x30, 0xe4]),
            _ => {
                // MOV preserves the comparison flags. Isolate the raw
                // Jcc so that its one-byte displacement stays valid.
                let start = self.code.bytes.len();
                self.code.emit(&[0xb8, 0, 0, 0x70 + (cc ^ 1), 1, 0x40]);
                self.register_span(start, 1); // AX
            }
        }
    }

    /// Emits a float comparison helper call (`__r16_f32_cmp` / `__r16_f64_cmp`) and tests `AX`
    /// (`-1`=Lt, `0`=Eq, `+1`=Gt, `2`=NaN), returning the x86 condition code `cc` (0..16)
    /// that is true iff `a <op> b` holds under IEEE-754 rules.
    fn try_float_predicate(
        &mut self,
        op: BinOp,
        a: &Operand<'tcx>,
        b: &Operand<'tcx>,
        bytes: i16,
    ) -> Result<Option<u8>, String> {
        use crate::float_order::{self, Other};
        use Operand::{Constant, Copy, Move};
        if self.tune.peephole_rounds == 0 {
            return Ok(None);
        }
        let Some(original) = crate::layout::wide_relation(op) else {
            return Ok(None);
        };
        let mut relation = original;
        if relation == crate::compare::Relation::Cmp {
            return Ok(None);
        }
        let (place, other) = match (a, b) {
            (Copy(x) | Move(x), Copy(y) | Move(y)) if x == y => (*x, Other::Same),
            (Copy(x) | Move(x), Constant(c)) | (Constant(c), Copy(x) | Move(x)) => {
                let env = ty::TypingEnv::fully_monomorphized();
                let Some(scalar) = c.const_.try_eval_scalar_int(self.tcx, env) else {
                    return Ok(None);
                };
                if matches!(a, Constant(_)) {
                    relation = relation.reverse();
                }
                (*x, Other::Bits(scalar.to_bits_unchecked() as u64))
            }
            _ => return Ok(None),
        };
        if !is_simple_bp_place(&self.slots, place) {
            return Ok(None);
        }
        let base = address(self.tcx, self.body, &self.slots, place)?.0;
        if base.checked_add(bytes - 1).is_none() {
            return Ok(None);
        }
        let test = float_order::classify(relation, bytes, other);
        let (code, cc) = float_order::emit(base, bytes, self.cpu, test)?;
        if !self.tune.speed
            && code.len() > float_order::call_budget(base, bytes, self.cpu, other, original)
        {
            return Ok(None);
        }
        // Local branches already have their final displacements. Keep
        // the input live up to this point and preserve the resulting flags.
        self.flush_peephole();
        self.code.emit(&code);
        self.peep_start = self.code.bytes.len();
        Ok(Some(cc))
    }

    fn emit_float_cmp_flags(
        &mut self,
        op: BinOp,
        a: &Operand<'tcx>,
        b: &Operand<'tcx>,
        is_f64: bool,
    ) -> Result<u8, String> {
        if let Some(cc) = self.try_float_predicate(op, a, b, if is_f64 { 8 } else { 4 })? {
            return Ok(cc);
        }
        let helper = if is_f64 {
            SoftFloatHelper::F64Cmp
        } else {
            SoftFloatHelper::F32Cmp
        };
        self.softfloat.insert(helper);
        let mut pushed = self.push_arg(a)?;
        pushed += self.push_arg(b)?;
        self.code.far_call(helper.symbol());
        self.pop_args(pushed);
        let cc = match op {
            BinOp::Eq => {
                self.code.emit(&[0x85, 0xc0]); // test ax, ax
                4 // je (AX == 0)
            }
            BinOp::Ne => {
                self.code.emit(&[0x85, 0xc0]); // test ax, ax
                5 // jne (AX != 0, incl. NaN=2)
            }
            BinOp::Lt => {
                self.code.emit(&[0x83, 0xf8, 0xff]); // cmp ax, -1
                4 // je (AX == -1)
            }
            BinOp::Le => {
                self.code.emit(&[0x85, 0xc0]); // test ax, ax
                14 // jle (AX <= 0 signed: -1 or 0)
            }
            BinOp::Gt => {
                self.code.emit(&[0x83, 0xf8, 0x01]); // cmp ax, 1
                4 // je (AX == 1)
            }
            BinOp::Ge => {
                self.code.emit(&[0x83, 0xf8, 0x01]); // cmp ax, 1
                6 // jbe (AX <= 1 unsigned: 0 or 1; rejects -1=0xFFFF and NaN=2)
            }
            _ => return Err(format!("unsupported float cmp {op:?}")),
        };
        Ok(cc)
    }

    /// Resolves a function from `libcompiler_builtins` on demand and queues it for codegen.
    pub fn resolve_builtin(&mut self, name: &str) -> Result<String, String> {
        let def_id = super::find_crate_fn(self.tcx, "compiler_builtins", name)
            .ok_or_else(|| format!("missing compiler_builtins function `{name}`"))?;
        let inst = Instance::mono(self.tcx, def_id);
        self.queue.push(inst);
        Ok(super::symbol(self.tcx, inst))
    }

    /// Calls a `compiler_builtins` function using the standard rust16 far-call ABI and stores
    /// the return value into `dst` (handles both `<=4B` register returns and `>4B` sret returns).
    pub fn call_builtin_to_place(
        &mut self,
        name: &str,
        args: &[&Operand<'tcx>],
        dst: Place<'tcx>,
    ) -> Result<(), String> {
        let sym = self.resolve_builtin(name)?;
        self.call_sym_to_place(&sym, args, dst)
    }

    /// Calls a resolved far-call symbol using the standard rust16 ABI and stores the result in `dst`.
    pub fn call_sym_to_place(
        &mut self,
        sym: &str,
        args: &[&Operand<'tcx>],
        dst: Place<'tcx>,
    ) -> Result<(), String> {
        let dst_size = layout(self.tcx, dst.ty(self.body, self.tcx).ty)?
            .size
            .bytes();
        let mut pushed = 0u64;
        for arg in args {
            pushed += self.push_arg(arg)?;
        }
        if dst_size > 4 {
            self.addr(dst)?;
            self.code.emit(&[0x53]); // push sret ptr
            pushed += 2;
        }
        self.code.far_call(sym);
        self.pop_args(pushed);
        if dst_size > 0 && dst_size <= 4 {
            self.store_reg_to_place(dst)?;
        }
        Ok(())
    }

    fn emit_float_binop(
        &mut self,
        p: Place<'tcx>,
        op: BinOp,
        a: &Operand<'tcx>,
        b: &Operand<'tcx>,
        aty: Ty<'tcx>,
    ) -> Result<(), String> {
        let width = layout(self.tcx, aty)?.size.bytes();
        let is_f64 = match width {
            4 => false,
            8 => true,
            _ => return Err(format!("unsupported float width {width} for {op:?}")),
        };
        match op {
            BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::Div => {
                let helper = match (op, is_f64) {
                    (BinOp::Add, false) => SoftFloatHelper::F32Add,
                    (BinOp::Sub, false) => SoftFloatHelper::F32Sub,
                    (BinOp::Mul, false) => SoftFloatHelper::F32Mul,
                    (BinOp::Div, false) => SoftFloatHelper::F32Div,
                    (BinOp::Add, true) => SoftFloatHelper::F64Add,
                    (BinOp::Sub, true) => SoftFloatHelper::F64Sub,
                    (BinOp::Mul, true) => SoftFloatHelper::F64Mul,
                    (BinOp::Div, true) => SoftFloatHelper::F64Div,
                    _ => unreachable!(),
                };
                self.softfloat.insert(helper);
                let mut pushed = self.push_arg(a)?;
                pushed += self.push_arg(b)?;
                if is_f64 {
                    self.addr(p)?;
                    self.code.emit(&[0x53]); // push sret ptr
                    pushed += 2;
                }
                self.code.far_call(helper.symbol());
                self.pop_args(pushed);
                if !is_f64 {
                    self.store_reg_to_place(p)?;
                }
                Ok(())
            }
            BinOp::Rem => {
                let builtin = if is_f64 { "fmod" } else { "fmodf" };
                self.call_builtin_to_place(builtin, &[a, b], p)
            }
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let cc = self.emit_float_cmp_flags(op, a, b, is_f64)?;
                self.emit_cc_to_bool(cc);
                self.store_reg_to_place(p)
            }
            _ => Err(format!("unsupported float binary op {op:?}")),
        }
    }

    fn emit_shift16_const(&mut self, is_shl: bool, signed: bool, width: u64, cnt: u8) {
        if cnt == 0 {
            return;
        }
        if width == 2 && cnt >= 8 && self.cpu < 186 && (cnt == 8 || !self.tune.min_size) {
            let rem = cnt - 8;
            if is_shl {
                self.code.emit(&[0x88, 0xc4, 0x30, 0xc0]); // mov ah, al; xor al, al
                match rem {
                    0 => {}
                    1 => self.code.emit(&[0xd0, 0xe4]), // shl ah, 1
                    2 => self.code.emit(&[0xd0, 0xe4, 0xd0, 0xe4]),
                    _ => self.code.emit(&[0xb1, rem, 0xd2, 0xe4]), // mov cl, rem; shl ah, cl
                }
            } else if signed {
                self.code.emit(&[0x88, 0xe0]); // mov al, ah
                match rem {
                    0 => {}
                    1 => self.code.emit(&[0xd0, 0xf8]), // sar al, 1
                    2 => self.code.emit(&[0xd0, 0xf8, 0xd0, 0xf8]),
                    _ => self.code.emit(&[0xb1, rem, 0xd2, 0xf8]), // mov cl, rem; sar al, cl
                }
                self.code.emit(&[0x98]); // cbw
            } else {
                self.code.emit(&[0x88, 0xe0, 0x30, 0xe4]); // mov al, ah; xor ah, ah
                match rem {
                    0 => {}
                    1 => self.code.emit(&[0xd0, 0xe8]), // shr al, 1
                    2 => self.code.emit(&[0xd0, 0xe8, 0xd0, 0xe8]),
                    _ => self.code.emit(&[0xb1, rem, 0xd2, 0xe8]), // mov cl, rem; shr al, cl
                }
            }
            return;
        }
        let rm = if is_shl {
            0xe0
        } else if signed {
            0xf8
        } else {
            0xe8
        };
        match cnt {
            1 => self.code.emit(&[0xd1, rm]),
            2 if self.cpu < 186 => self.code.emit(&[0xd1, rm, 0xd1, rm]),
            _ if self.cpu >= 186 => self.code.emit(&[0xc1, rm, cnt]),
            _ => self.code.emit(&[0xb1, cnt, 0xd3, rm]),
        }
    }

    fn emit_shift32_const(&mut self, is_shl: bool, signed: bool, cnt: u8) {
        let n = cnt & 31;
        let kind = crate::integer::Shift32::new(is_shl, signed);
        let looped = kind.loop_needed(n, self.tune.unroll_shift, self.tune.min_size);
        let start = self.code.bytes.len();
        kind.fixed(self.code, n, self.cpu >= 186, looped);
        if looped {
            self.register_span(start, 0b0111); // AX,CX,DX
        }
    }

    fn emit_cc_branch_targets(
        &mut self,
        cc: u8,
        true_bb: Option<BasicBlock>,
        false_bb: Option<BasicBlock>,
        next_bb: Option<BasicBlock>,
        label: &impl Fn(BasicBlock) -> String,
    ) {
        self.finish_block();
        self.peep_in_cfg = true;
        match (true_bb, false_bb) {
            (Some(tb), Some(fb)) if Some(tb) == next_bb => {
                self.emit_branch(0x70 + (cc ^ 1), &label(fb));
            }
            (Some(tb), Some(fb)) if Some(fb) == next_bb => {
                self.emit_branch(0x70 + cc, &label(tb));
            }
            (Some(tb), Some(fb)) => {
                self.emit_branch(0x70 + cc, &label(tb));
                self.emit_jmp(&label(fb));
            }
            (Some(tb), None) => {
                self.emit_branch(0x70 + cc, &label(tb));
                self.code.far_call("rust16_abort");
            }
            (None, Some(fb)) => {
                self.emit_branch(0x70 + (cc ^ 1), &label(fb));
                self.code.far_call("rust16_abort");
            }
            (None, None) => {
                self.code.far_call("rust16_abort");
            }
        }
    }

    /// Evaluates a fused comparison `a <op> b` (1B/2B/4B int/ptr or `f32`/`f64`) and branches
    /// directly to `true_bb` / `false_bb` without materializing a boolean temporary.
    #[allow(clippy::too_many_arguments)]
    pub fn emit_cmp_branch(
        &mut self,
        op: BinOp,
        a: &Operand<'tcx>,
        b: &Operand<'tcx>,
        true_bb: Option<BasicBlock>,
        false_bb: Option<BasicBlock>,
        next_bb: Option<BasicBlock>,
        label: &impl Fn(BasicBlock) -> String,
    ) -> Result<(), String> {
        let aty = a.ty(self.body, self.tcx);
        let width = layout(self.tcx, aty)?.size.bytes();
        if aty.is_floating_point() {
            if !matches!(width, 4 | 8) {
                return Err(format!("unsupported float width {width} for {op:?}"));
            }
            let cc = self.emit_float_cmp_flags(op, a, b, width == 8)?;
            self.emit_cc_branch_targets(cc, true_bb, false_bb, next_bb, label);
            return Ok(());
        }
        let signed = is_signed(aty);
        if matches!(width, 8 | 16) && aty.is_integral() {
            use crate::compare::{self, Branch};
            let relation = crate::layout::wide_relation(op)
                .ok_or_else(|| format!("unexpected wide comparison {op:?}"))?;
            let nwords = width as i16 / 2;
            let lhs = self.wide_value(a, self.slots.scratch_a, nwords)?;
            let rhs = self.wide_value(b, self.slots.scratch_b, nwords)?;
            let condition = compare::branch(
                relation,
                signed,
                width as i16,
                self.cpu,
                self.tune.min_size,
                lhs,
                rhs,
            )?;
            // The operands are still live at the terminator. Flush before
            // appending the already relaxed fragment so no local edit can
            // change its internal displacements or clobber the final flags.
            self.flush_peephole();
            match condition {
                Branch::Fixed(value) => {
                    let target = if value { true_bb } else { false_bb };
                    match target {
                        Some(bb) if Some(bb) != next_bb => self.emit_jmp(&label(bb)),
                        Some(_) => {}
                        None => self.code.far_call("rust16_abort"),
                    }
                }
                Branch::Flags { bytes, opcode } => {
                    self.code.emit(&bytes);
                    self.peep_start = self.code.bytes.len();
                    self.emit_cc_branch_targets(opcode & 15, true_bb, false_bb, next_bb, label);
                }
            }
            return Ok(());
        }
        let env = ty::TypingEnv::fully_monomorphized();
        let b_const = if let Operand::Constant(c) = b {
            c.const_
                .try_eval_scalar_int(self.tcx, env)
                .map(|s| s.to_bits_unchecked())
        } else {
            None
        };
        let b_bp = match b {
            Operand::Copy(bp) | Operand::Move(bp) if is_simple_bp_place(&self.slots, *bp) => {
                Some(address(self.tcx, self.body, &self.slots, *bp)?.0)
            }
            _ => None,
        };
        let b_reg = match b {
            Operand::Copy(bp) | Operand::Move(bp) => self.reg_place(*bp),
            _ => None,
        };
        let a_reg = match a {
            Operand::Copy(ap) | Operand::Move(ap) => self.reg_place(*ap),
            _ => None,
        };

        if width <= 2 {
            let cc = match op {
                BinOp::Eq => 4,
                BinOp::Ne => 5,
                BinOp::Lt if signed => 12,
                BinOp::Le if signed => 14,
                BinOp::Gt if signed => 15,
                BinOp::Ge if signed => 13,
                BinOp::Lt => 2,
                BinOp::Le => 6,
                BinOp::Gt => 7,
                BinOp::Ge => 3,
                _ => return Err(format!("unexpected cmp op {op:?}")),
            };
            if width == 2
                && let Some(ra) = a_reg
                && (b_const.is_some() || b_bp.is_some() || b_reg.is_some())
            {
                if let Some(imm) = b_const {
                    let v = imm as u16;
                    if v == 0 {
                        self.code.emit(&[0x85, 0xc0 | (ra << 3) | ra]); // test si/di, si/di (2B)
                    } else {
                        self.code.arithmetic_word(0xf8 | ra, v); // cmp si/di, imm8/16 (3-4B)
                    }
                } else if let Some(rb) = b_reg {
                    self.code.emit(&[0x39, 0xc0 | (rb << 3) | ra]); // cmp ra, rb (2B)
                } else if let Some(off) = b_bp {
                    self.code.bp_operand(0x3b, ra, off); // cmp ra, [bp+off] (3B)
                }
            } else if b_const.is_some() || b_bp.is_some() || (width == 2 && b_reg.is_some()) {
                if width == 1 {
                    if let Operand::Copy(ap) | Operand::Move(ap) = a
                        && is_simple_bp_place(&self.slots, *ap)
                    {
                        let (at, _) = address(self.tcx, self.body, &self.slots, *ap)?;
                        self.code.bp_operand(0x8a, 0, at); // mov al, [bp+a]
                    } else {
                        self.operand(a)?;
                    }
                    if let Some(imm) = b_const {
                        let v = imm as u8;
                        if v == 0 {
                            self.code.emit(&[0x84, 0xc0]); // test al, al
                        } else {
                            self.code.emit(&[0x3c, v]); // cmp al, imm8
                        }
                    } else if let Some(off) = b_bp {
                        self.code.bp_operand(0x3a, 0, off); // cmp al, [bp+off]
                    }
                } else {
                    self.operand(a)?;
                    if let Some(imm) = b_const {
                        let v = imm as u16;
                        if v == 0 {
                            self.code.emit(&[0x85, 0xc0]); // test ax, ax
                        } else {
                            self.code.emit(&[0x3d]); // cmp ax, imm16
                            self.code.word(v);
                        }
                    } else if let Some(rb) = b_reg {
                        self.code.emit(&[0x39, 0xc0 | (rb << 3)]); // cmp ax, si/di (2B)
                    } else if let Some(off) = b_bp {
                        self.code.bp_operand(0x3b, 0, off); // cmp ax, [bp+off]
                    }
                }
            } else {
                self.operand(a)?;
                if signed && width == 1 {
                    self.code.emit(&[0x98]);
                }
                self.code.emit(&[0x50]);
                self.operand(b)?;
                if signed && width == 1 {
                    self.code.emit(&[0x98]);
                }
                self.code.emit(&[0x89, 0xc1, 0x58, 0x39, 0xc8]); // mov cx,ax; pop ax; cmp ax,cx
            }
            self.emit_cc_branch_targets(cc, true_bb, false_bb, next_bb, label);
            return Ok(());
        }

        // 4-byte integer or wide pointer fused compare-and-branch!
        let is_wide_ptr = aty.is_any_ptr();
        if self.cpu == 386 && !is_wide_ptr {
            let cc = match op {
                BinOp::Eq => 4,
                BinOp::Ne => 5,
                BinOp::Lt if signed => 12,
                BinOp::Le if signed => 14,
                BinOp::Gt if signed => 15,
                BinOp::Ge if signed => 13,
                BinOp::Lt => 2,
                BinOp::Le => 6,
                BinOp::Gt => 7,
                BinOp::Ge => 3,
                _ => return Err(format!("unexpected 32-bit cmp op {op:?}")),
            };
            let a_reg32 = match a {
                Operand::Copy(ap) | Operand::Move(ap) => self.reg32_place(*ap),
                _ => None,
            };
            let b_reg32 = match b {
                Operand::Copy(bp) | Operand::Move(bp) => self.reg32_place(*bp),
                _ => None,
            };
            if let Some(ra) = a_reg32
                && (b_const.is_some() || b_bp.is_some() || b_reg32.is_some())
            {
                if let Some(imm) = b_const {
                    let v = imm as u32;
                    if v == 0 {
                        self.code.emit(&[0x66, 0x85, 0xc0 | (ra << 3) | ra]); // test ra, ra (3B)
                    } else {
                        self.reg32_alu_imm32_386(7, ra, v); // cmp ra, imm8/32 (4-7B)
                    }
                } else if let Some(rb) = b_reg32 {
                    self.code.emit(&[0x66, 0x39, 0xc0 | (rb << 3) | ra]); // cmp ra, rb (3B)
                } else if let Some(off) = b_bp {
                    self.code.emit(&[0x66]);
                    self.code.bp_operand(0x3b, ra, off); // cmp ra, [bp+off] (4B)
                }
            } else if let Some(imm) = b_const {
                self.load_eax_386(a)?;
                let v = imm as u32;
                if v == 0 {
                    self.code.emit(&[0x66, 0x85, 0xc0]); // test eax, eax (3B)
                } else {
                    self.alu_eax_imm32_386(7, 0x3d, v); // cmp eax, imm8/32 (4-6B)
                }
            } else if let Some(rb) = b_reg32 {
                self.load_eax_386(a)?;
                self.code.emit(&[0x66, 0x39, 0xc0 | (rb << 3)]); // cmp eax, esi/edi (3B)
            } else if let Some(off) = b_bp {
                self.load_eax_386(a)?;
                self.code.emit(&[0x66]);
                self.code.bp_operand(0x3b, 0, off); // cmp eax, [bp+off] (4B)
            } else {
                self.load_eax_386(a)?;
                self.code.emit(&[0x66, 0x50]); // push eax
                self.load_eax_386(b)?;
                self.code
                    .emit(&[0x66, 0x89, 0xc1, 0x66, 0x58, 0x66, 0x39, 0xc8]);
                // mov ecx, eax; pop eax; cmp eax, ecx
            }
            self.emit_cc_branch_targets(cc, true_bb, false_bb, next_bb, label);
            return Ok(());
        }
        // Fast path: 32-bit Eq/Ne against 0 -> single `or ax, dx`!
        if matches!(op, BinOp::Eq | BinOp::Ne) && b_const == Some(0) {
            self.operand(a)?;
            self.code.emit(&[0x09, 0xd0]); // or ax, dx
            let cc = if op == BinOp::Eq { 4 } else { 5 };
            self.emit_cc_branch_targets(cc, true_bb, false_bb, next_bb, label);
            return Ok(());
        }

        let need_abort = true_bb.is_none() || false_bb.is_none();
        let abort_lbl = if need_abort {
            Some(self.fresh_label("cmp32_ab"))
        } else {
            None
        };
        let true_lbl = match true_bb {
            Some(tb) => label(tb),
            None => abort_lbl.clone().unwrap(),
        };
        let false_lbl = match false_bb {
            Some(fb) => label(fb),
            None => abort_lbl.clone().unwrap(),
        };
        let lower = if signed && !is_wide_ptr { 0x7c } else { 0x72 };
        let higher = if signed && !is_wide_ptr { 0x7f } else { 0x77 };
        let cc2 = match op {
            BinOp::Eq => 4,
            BinOp::Ne => 5,
            BinOp::Lt => 2,
            BinOp::Le => 6,
            BinOp::Gt => 7,
            BinOp::Ge => 3,
            _ => return Err(format!("unexpected 32-bit cmp op {op:?}")),
        };

        let emit_high_branches = |f: &mut Self| match op {
            BinOp::Eq => f.emit_branch(0x75, &false_lbl),
            BinOp::Ne => f.emit_branch(0x75, &true_lbl),
            BinOp::Lt | BinOp::Le => {
                f.emit_branch(lower, &true_lbl);
                f.emit_branch(higher, &false_lbl);
            }
            _ => {
                f.emit_branch(higher, &true_lbl);
                f.emit_branch(lower, &false_lbl);
            }
        };

        if let Some(imm) = b_const
            && !is_wide_ptr
        {
            let lo = imm as u16;
            let hi = (imm >> 16) as u16;
            self.operand(a)?;
            if hi == 0 {
                self.code.emit(&[0x85, 0xd2]); // test dx, dx
            } else {
                self.code.arithmetic_word(0xfa, hi); // cmp dx, hi
            }
            emit_high_branches(self);
            if lo == 0 {
                self.code.emit(&[0x85, 0xc0]); // test ax, ax
            } else {
                self.code.emit(&[0x3d]); // cmp ax, lo
                self.code.word(lo);
            }
        } else if let Some(off) = b_bp {
            self.operand(a)?;
            if is_wide_ptr {
                self.code.bp_operand(0x3b, 0, off); // cmp ax, [bp+off]
                emit_high_branches(self);
                self.code.bp_operand(0x3b, 2, off + 2); // cmp dx, [bp+off+2]
            } else {
                self.code.bp_operand(0x3b, 2, off + 2); // cmp dx, [bp+off+2]
                emit_high_branches(self);
                self.code.bp_operand(0x3b, 0, off); // cmp ax, [bp+off]
            }
        } else {
            self.operand(a)?;
            self.code.emit(&[0x52, 0x50]);
            self.operand(b)?;
            self.code.emit(&[0x89, 0xd1, 0x89, 0xc3, 0x58, 0x5a]); // cx=dx; bx=ax; pop ax; pop dx
            if is_wide_ptr {
                self.code.emit(&[0x39, 0xd8]); // cmp ax, bx
                emit_high_branches(self);
                self.code.emit(&[0x39, 0xca]); // cmp dx, cx
            } else {
                self.code.emit(&[0x39, 0xca]); // cmp dx, cx
                emit_high_branches(self);
                self.code.emit(&[0x39, 0xd8]); // cmp ax, bx
            }
        }

        if let Some(ab) = abort_lbl {
            if let Some(tb) = true_bb {
                self.emit_branch(0x70 + cc2, &label(tb));
            } else if let Some(fb) = false_bb {
                self.emit_branch(0x70 + (cc2 ^ 1), &label(fb));
            }
            self.emit_label(&ab);
            self.code.far_call("rust16_abort");
        } else {
            self.emit_cc_branch_targets(cc2, true_bb, false_bb, next_bb, label);
        }
        Ok(())
    }

    pub fn emit_binop_to_place(
        &mut self,
        p: Place<'tcx>,
        op: BinOp,
        a: &Operand<'tcx>,
        b: &Operand<'tcx>,
    ) -> Result<(), String> {
        let aty = a.ty(self.body, self.tcx);
        if aty.is_floating_point() {
            return self.emit_float_binop(p, op, a, b, aty);
        }
        let width = layout(self.tcx, aty)?.size.bytes();

        if matches!(
            op,
            BinOp::AddWithOverflow | BinOp::SubWithOverflow | BinOp::MulWithOverflow
        ) {
            return self.emit_overflow_binop(p, op, a, b);
        }
        if width == 8 || width == 16 {
            return self.emit_binop_wide(p, op, a, b, aty, (width / 2) as i16);
        }
        if width == 4 {
            return self.emit_binop_32(p, op, a, b, aty);
        }
        if width > 2 {
            return Err(format!("unsupported {width}-byte binary op {op:?}"));
        }

        let signed = is_signed(aty);
        let env = ty::TypingEnv::fully_monomorphized();
        use BinOp::*;

        // Fast path 0r: In-place 2B ALU directly on register-resident local `SI`/`DI`!
        if width == 2
            && let Some(rd) = self.reg_place(p)
            && matches!(
                op,
                Add | AddUnchecked | Sub | SubUnchecked | BitAnd | BitOr | BitXor
            )
        {
            let is_comm = matches!(op, Add | AddUnchecked | BitAnd | BitOr | BitXor);
            let is_same_reg = |o: &Operand<'tcx>| -> bool {
                matches!(o, Operand::Copy(op_p) | Operand::Move(op_p) if self.reg_place(*op_p) == Some(rd))
            };
            let rhs_opt = if is_same_reg(a) {
                Some(b)
            } else if is_comm && is_same_reg(b) {
                Some(a)
            } else {
                None
            };
            if let Some(rhs) = rhs_opt {
                let bx_ok = self.bx_cache_valid();
                if let Operand::Constant(c) = rhs
                    && let Some(s) = c.const_.try_eval_scalar_int(self.tcx, env)
                {
                    let v = s.to_bits_unchecked() as u16;
                    match op {
                        Add | AddUnchecked => match v {
                            0 => {}
                            1 => self.code.emit(&[0x40 | rd]), // inc si/di (1B!)
                            0xffff => self.code.emit(&[0x48 | rd]), // dec si/di (1B!)
                            _ => self.code.arithmetic_word(0xc0 | rd, v),
                        },
                        Sub | SubUnchecked => match v {
                            0 => {}
                            1 => self.code.emit(&[0x48 | rd]), // dec si/di (1B!)
                            0xffff => self.code.emit(&[0x40 | rd]), // inc si/di (1B!)
                            _ => self.code.arithmetic_word(0xe8 | rd, v),
                        },
                        BitAnd => {
                            if v == 0 {
                                self.code.emit(&[0x31, 0xc0 | (rd << 3) | rd]); // xor rd, rd
                            } else if v != 0xffff {
                                self.code.arithmetic_word(0xe0 | rd, v);
                            }
                        }
                        BitOr => {
                            if v != 0 {
                                self.code.arithmetic_word(0xc8 | rd, v);
                            }
                        }
                        BitXor => {
                            if v != 0 {
                                self.code.arithmetic_word(0xf0 | rd, v);
                            }
                        }
                        _ => unreachable!(),
                    }
                    self.keep_bx_cache(bx_ok);
                    return Ok(());
                }
                if let Operand::Copy(rp) | Operand::Move(rp) = rhs {
                    if let Some(rr) = self.reg_place(*rp) {
                        let opcode = match op {
                            Add | AddUnchecked => 0x01,
                            Sub | SubUnchecked => 0x29,
                            BitAnd => 0x21,
                            BitOr => 0x09,
                            BitXor => 0x31,
                            _ => unreachable!(),
                        };
                        self.code.emit(&[opcode, 0xc0 | (rr << 3) | rd]); // op rd, rr (2B!)
                        self.keep_bx_cache(bx_ok);
                        return Ok(());
                    }
                    if is_simple_bp_place(&self.slots, *rp) {
                        let (rat, _) = address(self.tcx, self.body, &self.slots, *rp)?;
                        let opcode = match op {
                            Add | AddUnchecked => 0x03,
                            Sub | SubUnchecked => 0x2b,
                            BitAnd => 0x23,
                            BitOr => 0x0b,
                            BitXor => 0x33,
                            _ => unreachable!(),
                        };
                        self.code.bp_operand(opcode, rd, rat); // op rd, [bp+rhs] (3B!)
                        self.keep_bx_cache(bx_ok);
                        return Ok(());
                    }
                }
                self.operand(rhs)?;
                let bx_ok2 = self.bx_cache_valid();
                let opcode = match op {
                    Add | AddUnchecked => 0x01,
                    Sub | SubUnchecked => 0x29,
                    BitAnd => 0x21,
                    BitOr => 0x09,
                    BitXor => 0x31,
                    _ => unreachable!(),
                };
                self.code.emit(&[opcode, 0xc0 | rd]); // op rd, ax (2B!)
                self.keep_bx_cache(bx_ok2);
                return Ok(());
            }
        }

        // Fast path 0: In-place [BP+disp] 1B/2B ALU (`p = p op other` or commutative `p = other op p`)!
        if is_simple_bp_place(&self.slots, p)
            && matches!(
                op,
                Add | AddUnchecked | Sub | SubUnchecked | BitAnd | BitOr | BitXor
            )
        {
            let (dst_at, _) = address(self.tcx, self.body, &self.slots, p)?;
            let is_comm = matches!(op, Add | AddUnchecked | BitAnd | BitOr | BitXor);
            let same_place = |o: &Operand<'tcx>| -> bool {
                matches!(o, Operand::Copy(op_p) | Operand::Move(op_p)
                    if is_simple_bp_place(&self.slots, *op_p)
                        && address(self.tcx, self.body, &self.slots, *op_p)
                            .map(|(off, _)| off == dst_at)
                            .unwrap_or(false))
            };
            let rhs_opt = if same_place(a) {
                Some(b)
            } else if is_comm && same_place(b) {
                Some(a)
            } else {
                None
            };
            if let Some(rhs) = rhs_opt {
                if let Operand::Constant(c) = rhs
                    && let Some(s) = c.const_.try_eval_scalar_int(self.tcx, env)
                {
                    let bits = s.to_bits_unchecked();
                    if width == 1 {
                        let v = bits as u8;
                        match op {
                            Add | AddUnchecked => match v {
                                0 => {}
                                1 => self.code.bp_operand(0xfe, 0, dst_at), // inc byte [bp+p]
                                0xff => self.code.bp_operand(0xfe, 1, dst_at), // dec byte [bp+p]
                                _ => {
                                    self.code.bp_operand(0x80, 0, dst_at);
                                    self.code.emit(&[v]);
                                }
                            },
                            Sub | SubUnchecked => match v {
                                0 => {}
                                1 => self.code.bp_operand(0xfe, 1, dst_at), // dec byte [bp+p]
                                0xff => self.code.bp_operand(0xfe, 0, dst_at), // inc byte [bp+p]
                                _ => {
                                    self.code.bp_operand(0x80, 5, dst_at);
                                    self.code.emit(&[v]);
                                }
                            },
                            BitAnd => {
                                if v == 0 {
                                    self.code.bp_operand(0xc6, 0, dst_at);
                                    self.code.emit(&[0]);
                                } else if v != 0xff {
                                    self.code.bp_operand(0x80, 4, dst_at);
                                    self.code.emit(&[v]);
                                }
                            }
                            BitOr => {
                                if v != 0 {
                                    self.code.bp_operand(0x80, 1, dst_at);
                                    self.code.emit(&[v]);
                                }
                            }
                            BitXor => {
                                if v != 0 {
                                    self.code.bp_operand(0x80, 6, dst_at);
                                    self.code.emit(&[v]);
                                }
                            }
                            _ => unreachable!(),
                        }
                        return Ok(());
                    } else {
                        let v = bits as u16;
                        match op {
                            Add | AddUnchecked => match v {
                                0 => {}
                                1 => self.code.bp_operand(0xff, 0, dst_at), // inc word [bp+p]
                                0xffff => self.code.bp_operand(0xff, 1, dst_at), // dec word [bp+p]
                                _ => self.bp_alu_imm16(0, dst_at, v),
                            },
                            Sub | SubUnchecked => match v {
                                0 => {}
                                1 => self.code.bp_operand(0xff, 1, dst_at), // dec word [bp+p]
                                0xffff => self.code.bp_operand(0xff, 0, dst_at), // inc word [bp+p]
                                _ => self.bp_alu_imm16(5, dst_at, v),
                            },
                            BitAnd => {
                                if v == 0 {
                                    self.code.bp_operand(0xc7, 0, dst_at);
                                    self.code.word(0);
                                } else if v != 0xffff {
                                    self.bp_alu_imm16(4, dst_at, v);
                                }
                            }
                            BitOr => {
                                if v != 0 {
                                    self.bp_alu_imm16(1, dst_at, v);
                                }
                            }
                            BitXor => {
                                if v != 0 {
                                    self.bp_alu_imm16(6, dst_at, v);
                                }
                            }
                            _ => unreachable!(),
                        }
                        return Ok(());
                    }
                }
                // Non-constant RHS: load rhs -> AX/AL, apply directly to [bp+dst_at]!
                if width == 1 {
                    if let Operand::Copy(rp) | Operand::Move(rp) = rhs
                        && is_simple_bp_place(&self.slots, *rp)
                    {
                        let (rat, _) = address(self.tcx, self.body, &self.slots, *rp)?;
                        self.code.bp_operand(0x8a, 0, rat); // mov al, [bp+rhs]
                    } else {
                        self.operand(rhs)?;
                    }
                    let opcode = match op {
                        Add | AddUnchecked => 0x00,
                        Sub | SubUnchecked => 0x28,
                        BitAnd => 0x20,
                        BitOr => 0x08,
                        BitXor => 0x30,
                        _ => unreachable!(),
                    };
                    self.code.bp_operand(opcode, 0, dst_at);
                    return Ok(());
                } else {
                    self.operand(rhs)?;
                    let opcode = match op {
                        Add | AddUnchecked => 0x01,
                        Sub | SubUnchecked => 0x29,
                        BitAnd => 0x21,
                        BitOr => 0x09,
                        BitXor => 0x31,
                        _ => unreachable!(),
                    };
                    self.code.bp_operand(opcode, 0, dst_at);
                    return Ok(());
                }
            }
        }

        // Fast path 1: 1-byte or 2-byte constant shift (with fast 8-bit byte-move!).
        if matches!(op, Shl | ShlUnchecked | Shr | ShrUnchecked)
            && let Operand::Constant(c) = b
            && let Some(s) = c.const_.try_eval_scalar_int(self.tcx, env)
        {
            self.operand(a)?;
            if signed && width == 1 {
                self.code.emit(&[0x98]); // cbw
            }
            let cnt = (s.to_bits_unchecked() as u8) & ((width * 8 - 1) as u8);
            self.emit_shift16_const(matches!(op, Shl | ShlUnchecked), signed, width, cnt);
            return self.store_reg_to_place(p);
        }

        // Fast path 1b: 1B/2B strength reduction for Mul / unsigned Div / unsigned Rem / Offset!
        if op == Offset {
            let pointee = aty
                .builtin_deref(true)
                .ok_or("pointer offset needs a pointee")?;
            let stride = layout(self.tcx, pointee)?.size.bytes();
            if stride == 0 {
                return self.copy_operand_to_place(a, p);
            }
            if let Operand::Constant(c) = b
                && let Some(s) = c.const_.try_eval_scalar_int(self.tcx, env)
            {
                let delta = (s.to_bits_unchecked() as u16).wrapping_mul(stride as u16);
                if let Some(rd) = self.reg_place(p)
                    && let Operand::Copy(ap) | Operand::Move(ap) = a
                    && self.reg_place(*ap) == Some(rd)
                {
                    let bx_ok = self.bx_cache_valid();
                    match delta {
                        0 => {}
                        1 => self.code.emit(&[0x40 | rd]), // inc si/di (1B!)
                        0xffff => self.code.emit(&[0x48 | rd]), // dec si/di (1B!)
                        _ => self.code.arithmetic_word(0xc0 | rd, delta),
                    }
                    self.keep_bx_cache(bx_ok);
                    return Ok(());
                }
                if is_simple_bp_place(&self.slots, p)
                    && let Operand::Copy(ap) | Operand::Move(ap) = a
                    && is_simple_bp_place(&self.slots, *ap)
                {
                    let (dst_at, _) = address(self.tcx, self.body, &self.slots, p)?;
                    let (src_at, _) = address(self.tcx, self.body, &self.slots, *ap)?;
                    if dst_at == src_at {
                        let bx_ok = self.bx_cache_valid();
                        match delta {
                            0 => {}
                            1 => self.code.bp_operand(0xff, 0, dst_at),
                            0xffff => self.code.bp_operand(0xff, 1, dst_at),
                            _ => self.bp_alu_imm16(0, dst_at, delta),
                        }
                        self.keep_bx_cache_after_bp_store(bx_ok, dst_at, 2);
                        return Ok(());
                    }
                }
                self.operand(a)?;
                let bx_ok = self.bx_cache_valid();
                match delta {
                    0 => {}
                    1 => self.code.emit(&[0x40]),
                    0xffff => self.code.emit(&[0x48]),
                    _ => {
                        self.code.emit(&[0x05]);
                        self.code.word(delta);
                    }
                }
                self.keep_bx_cache(bx_ok);
                return self.store_reg_to_place(p);
            }
            if stride == 1 {
                if let Some(rd) = self.reg_place(p)
                    && let Operand::Copy(ap) | Operand::Move(ap) = a
                    && self.reg_place(*ap) == Some(rd)
                {
                    self.operand(b)?;
                    let bx_ok = self.bx_cache_valid();
                    self.code.emit(&[0x01, 0xc0 | rd]); // add rd, ax (2B!)
                    self.keep_bx_cache(bx_ok);
                    return Ok(());
                }
                if is_simple_bp_place(&self.slots, p)
                    && let Operand::Copy(ap) | Operand::Move(ap) = a
                    && is_simple_bp_place(&self.slots, *ap)
                    && address(self.tcx, self.body, &self.slots, p)?.0
                        == address(self.tcx, self.body, &self.slots, *ap)?.0
                {
                    let (dst_at, _) = address(self.tcx, self.body, &self.slots, p)?;
                    self.operand(b)?;
                    let bx_ok = self.bx_cache_valid();
                    self.code.bp_operand(0x01, 0, dst_at); // add [bp+dst_at], ax
                    self.keep_bx_cache_after_bp_store(bx_ok, dst_at, 2);
                    return Ok(());
                }
                if let Operand::Copy(bp) | Operand::Move(bp) = b
                    && layout(self.tcx, b.ty(self.body, self.tcx))?.size.bytes() == 2
                {
                    if let Some(rb) = self.reg_place(*bp) {
                        self.operand(a)?;
                        let bx_ok = self.bx_cache_valid();
                        self.code.emit(&[0x01, 0xc0 | (rb << 3)]); // add ax, si/di (2B)
                        self.keep_bx_cache(bx_ok);
                        return self.store_reg_to_place(p);
                    }
                    if is_simple_bp_place(&self.slots, *bp) {
                        let (boff, _) = address(self.tcx, self.body, &self.slots, *bp)?;
                        self.operand(a)?;
                        let bx_ok = self.bx_cache_valid();
                        self.code.bp_operand(0x03, 0, boff); // add ax, [bp+boff]
                        self.keep_bx_cache(bx_ok);
                        return self.store_reg_to_place(p);
                    }
                }
            } else if let Operand::Copy(bp) | Operand::Move(bp) = b
                && layout(self.tcx, b.ty(self.body, self.tcx))?.size.bytes() == 2
                && (is_simple_bp_place(&self.slots, *bp) || self.reg_place(*bp).is_some())
                && let Operand::Copy(ap) | Operand::Move(ap) = a
                && (is_simple_bp_place(&self.slots, *ap) || self.reg_place(*ap).is_some())
            {
                self.load_place_to_reg(*ap)?;
                let index = if let Some(reg) = self.reg_place(*bp) {
                    Index::resident(reg).ok_or("invalid pointer index register")?
                } else {
                    Index::Stack(address(self.tcx, self.body, &self.slots, *bp)?.0)
                };
                let n = u16::try_from(stride).map_err(|_| "array stride exceeds segment")?;
                addressing::pointer_offset(self.code, index, n, self.cpu, self.tune.speed);
                return self.store_reg_to_place(p);
            }
        }
        if matches!(op, Mul | MulUnchecked | Div | Rem)
            && let Operand::Constant(c) = b
            && let Some(s) = c.const_.try_eval_scalar_int(self.tcx, env)
        {
            let v = if width == 1 {
                s.to_bits_unchecked() as u8 as u16
            } else {
                s.to_bits_unchecked() as u16
            };
            match op {
                Mul | MulUnchecked => {
                    if v == 0 {
                        self.code.emit(&[0x31, 0xc0]);
                        return self.store_reg_to_place(p);
                    } else if v == 1 {
                        self.operand(a)?;
                        return self.store_reg_to_place(p);
                    } else if v == if width == 1 { 0xff } else { 0xffff } {
                        self.operand(a)?;
                        self.code.emit(&[0xf7, 0xd8]); // neg ax
                        return self.store_reg_to_place(p);
                    } else if v.is_power_of_two() {
                        self.operand(a)?;
                        self.emit_shift16_const(true, false, width, v.trailing_zeros() as u8);
                        return self.store_reg_to_place(p);
                    }
                    self.operand(a)?;
                    product::narrow(self.code, v, width == 1, self.cpu >= 186, self.tune.speed);
                    return self.store_reg_to_place(p);
                }
                Div if !signed && v != 0 && v.is_power_of_two() => {
                    self.operand(a)?;
                    self.emit_shift16_const(false, false, width, v.trailing_zeros() as u8);
                    return self.store_reg_to_place(p);
                }
                Rem if !signed && v != 0 && v.is_power_of_two() => {
                    if v == 1 {
                        self.code.emit(&[0x31, 0xc0]);
                    } else {
                        self.operand(a)?;
                        let mask = v - 1;
                        if width == 1 {
                            self.code.emit(&[0x24, mask as u8]);
                        } else {
                            self.code.emit(&[0x25]);
                            self.code.word(mask);
                        }
                    }
                    return self.store_reg_to_place(p);
                }
                Div | Rem if signed && v != 0 => {
                    let divisor = if width == 1 { v as i8 as i16 } else { v as i16 };
                    let magnitude = divisor.unsigned_abs();
                    let rem = op == Rem;
                    self.operand(a)?;
                    let bx_ok = self.bx_cache_valid();
                    if magnitude == 1 {
                        if rem {
                            self.code.emit(&[0x31, 0xc0]);
                        } else if divisor < 0 {
                            self.code.emit(&[0xf7, 0xd8]); // neg ax
                        }
                    } else {
                        if width == 1 {
                            self.code.emit(&[0x98]); // cbw
                        }
                        if magnitude.is_power_of_two()
                            && (self.tune.speed || (divisor == 2 && !rem))
                        {
                            crate::integer::signed_bias(self.code, magnitude - 1, false, rem);
                            if !rem {
                                self.emit_shift16_const(
                                    false,
                                    true,
                                    2,
                                    magnitude.trailing_zeros() as u8,
                                );
                                if divisor < 0 {
                                    self.code.emit(&[0xf7, 0xd8]); // neg ax
                                }
                            }
                        } else {
                            // A non-unit divisor cannot overflow IDIV.
                            self.code.emit(&[0xb9]);
                            self.code.word(divisor as u16);
                            self.code.emit(&[0x99, 0xf7, 0xf9]); // cwd; idiv cx
                            if rem {
                                self.code.emit(&[0x92]); // xchg ax,dx
                            }
                        }
                    }
                    self.keep_bx_cache(bx_ok);
                    return self.store_reg_to_place(p);
                }
                Div | Rem if v != 0 => {
                    self.operand(a)?;
                    let bx_ok = self.bx_cache_valid();
                    self.code.emit(&[0xb9]);
                    self.code.word(v);
                    self.code.emit(&[0x31, 0xd2, 0xf7, 0xf1]); // xor dx,dx; div cx
                    if op == Rem {
                        self.code.emit(&[0x92]); // xchg ax,dx
                    }
                    self.keep_bx_cache(bx_ok);
                    return self.store_reg_to_place(p);
                }
                _ => {}
            }
        }

        // Direct MUL/DIV from a word register or an addressable BP slot.
        // Signed division still needs the unit-divisor guard in CX.
        if width == 2
            && (matches!(op, Mul | MulUnchecked) || (!signed && matches!(op, Div | Rem)))
            && let Operand::Copy(rhs) | Operand::Move(rhs) = b
            && (self.reg_place(*rhs).is_some() || is_simple_bp_place(&self.slots, *rhs))
        {
            self.operand(a)?;
            let bx_ok = self.bx_cache_valid();
            let field = if matches!(op, Mul | MulUnchecked) {
                4
            } else {
                self.code.emit(&[0x31, 0xd2]); // xor dx,dx
                6
            };
            if let Some(r) = self.reg_place(*rhs) {
                self.code.emit(&[0xf7, 0xc0 | (field << 3) | r]);
            } else {
                let (off, _) = address(self.tcx, self.body, &self.slots, *rhs)?;
                self.code.bp_operand(0xf7, field, off);
            }
            if op == Rem {
                self.code.emit(&[0x92]); // xchg ax,dx
            }
            self.keep_bx_cache(bx_ok);
            return self.store_reg_to_place(p);
        }

        // Fast path 2: 1-byte or 2-byte arithmetic/bitwise/compare directly against an
        // immediate constant or a simple [BP+disp] operand (avoids push/pop/mov cx).
        if matches!(
            op,
            Add | AddUnchecked
                | Sub
                | SubUnchecked
                | BitAnd
                | BitOr
                | BitXor
                | Eq
                | Ne
                | Lt
                | Le
                | Gt
                | Ge
                | Cmp
        ) {
            let b_const = if let Operand::Constant(c) = b {
                c.const_
                    .try_eval_scalar_int(self.tcx, env)
                    .map(|s| s.to_bits_unchecked())
            } else {
                None
            };
            let b_bp = match b {
                Operand::Copy(bp) | Operand::Move(bp) if is_simple_bp_place(&self.slots, *bp) => {
                    Some(address(self.tcx, self.body, &self.slots, *bp)?.0)
                }
                _ => None,
            };
            let b_reg = match b {
                Operand::Copy(bp) | Operand::Move(bp) if width == 2 => self.reg_place(*bp),
                _ => None,
            };
            if b_const.is_some() || b_bp.is_some() || b_reg.is_some() {
                if width == 1 {
                    if let Operand::Copy(ap) | Operand::Move(ap) = a
                        && is_simple_bp_place(&self.slots, *ap)
                    {
                        let (at, _) = address(self.tcx, self.body, &self.slots, *ap)?;
                        self.code.bp_operand(0x8a, 0, at); // mov al, [bp+a]
                    } else {
                        self.operand(a)?;
                    }
                    if let Some(imm) = b_const {
                        let v = imm as u8;
                        match op {
                            Add | AddUnchecked => {
                                if v != 0 {
                                    self.code.emit(&[0x04, v]);
                                }
                            }
                            Sub | SubUnchecked => {
                                if v != 0 {
                                    self.code.emit(&[0x2c, v]);
                                }
                            }
                            BitAnd => self.code.emit(&[0x24, v]),
                            BitOr => {
                                if v != 0 {
                                    self.code.emit(&[0x0c, v]);
                                }
                            }
                            BitXor => {
                                if v != 0 {
                                    self.code.emit(&[0x34, v]);
                                }
                            }
                            Eq | Ne | Lt | Le | Gt | Ge | Cmp => {
                                if v == 0 {
                                    self.code.emit(&[0x84, 0xc0]); // test al, al
                                } else {
                                    self.code.emit(&[0x3c, v]); // cmp al, imm8
                                }
                                self.emit_cmp_flag_result(op, signed);
                            }
                            _ => unreachable!(),
                        }
                    } else if let Some(off) = b_bp {
                        match op {
                            Add | AddUnchecked => self.code.bp_operand(0x02, 0, off),
                            Sub | SubUnchecked => self.code.bp_operand(0x2a, 0, off),
                            BitAnd => self.code.bp_operand(0x22, 0, off),
                            BitOr => self.code.bp_operand(0x0a, 0, off),
                            BitXor => self.code.bp_operand(0x32, 0, off),
                            Eq | Ne | Lt | Le | Gt | Ge | Cmp => {
                                self.code.bp_operand(0x3a, 0, off); // cmp al, [bp+off]
                                self.emit_cmp_flag_result(op, signed);
                            }
                            _ => unreachable!(),
                        }
                    }
                    return self.store_reg_to_place(p);
                } else {
                    // width == 2
                    self.operand(a)?;
                    if let Some(imm) = b_const {
                        let v = imm as u16;
                        match op {
                            Add | AddUnchecked => match v {
                                0 => {}
                                1 => self.code.emit(&[0x40]), // inc ax
                                0xffff => self.code.emit(&[0x48]), // dec ax
                                _ => {
                                    self.code.emit(&[0x05]); // add ax, imm16 (3B)
                                    self.code.word(v);
                                }
                            },
                            Sub | SubUnchecked => match v {
                                0 => {}
                                1 => self.code.emit(&[0x48]), // dec ax
                                0xffff => self.code.emit(&[0x40]), // inc ax
                                _ => {
                                    self.code.emit(&[0x2d]); // sub ax, imm16 (3B)
                                    self.code.word(v);
                                }
                            },
                            BitAnd => {
                                self.code.emit(&[0x25]); // and ax, imm16 (3B)
                                self.code.word(v);
                            }
                            BitOr => {
                                if v != 0 {
                                    self.code.emit(&[0x0d]); // or ax, imm16 (3B)
                                    self.code.word(v);
                                }
                            }
                            BitXor => {
                                if v != 0 {
                                    self.code.emit(&[0x35]); // xor ax, imm16 (3B)
                                    self.code.word(v);
                                }
                            }
                            Eq | Ne | Lt | Le | Gt | Ge | Cmp => {
                                if v == 0 {
                                    self.code.emit(&[0x85, 0xc0]); // test ax, ax (2B)
                                } else {
                                    self.code.emit(&[0x3d]); // cmp ax, imm16 (3B)
                                    self.code.word(v);
                                }
                                self.emit_cmp_flag_result(op, signed);
                            }
                            _ => unreachable!(),
                        }
                    } else if let Some(rb) = b_reg {
                        match op {
                            Add | AddUnchecked => self.code.emit(&[0x01, 0xc0 | (rb << 3)]),
                            Sub | SubUnchecked => self.code.emit(&[0x29, 0xc0 | (rb << 3)]),
                            BitAnd => self.code.emit(&[0x21, 0xc0 | (rb << 3)]),
                            BitOr => self.code.emit(&[0x09, 0xc0 | (rb << 3)]),
                            BitXor => self.code.emit(&[0x31, 0xc0 | (rb << 3)]),
                            Eq | Ne | Lt | Le | Gt | Ge | Cmp => {
                                self.code.emit(&[0x39, 0xc0 | (rb << 3)]); // cmp ax, si/di (2B)
                                self.emit_cmp_flag_result(op, signed);
                            }
                            _ => unreachable!(),
                        }
                    } else if let Some(off) = b_bp {
                        match op {
                            Add | AddUnchecked => self.code.bp_operand(0x03, 0, off),
                            Sub | SubUnchecked => self.code.bp_operand(0x2b, 0, off),
                            BitAnd => self.code.bp_operand(0x23, 0, off),
                            BitOr => self.code.bp_operand(0x0b, 0, off),
                            BitXor => self.code.bp_operand(0x33, 0, off),
                            Eq | Ne | Lt | Le | Gt | Ge | Cmp => {
                                self.code.bp_operand(0x3b, 0, off); // cmp ax, [bp+off]
                                self.emit_cmp_flag_result(op, signed);
                            }
                            _ => unreachable!(),
                        }
                    }
                    return self.store_reg_to_place(p);
                }
            }
        }

        // General 1-byte or 2-byte binary op fallback
        self.operand(a)?;
        if signed && width == 1 {
            self.code.emit(&[0x98]); // cbw
        }
        let bty = b.ty(self.body, self.tcx);
        let b_width = layout(self.tcx, bty)?.size.bytes();
        let shift = matches!(op, Shl | ShlUnchecked | Shr | ShrUnchecked);
        if let Operand::Copy(rhs) | Operand::Move(rhs) = b
            && (b_width == 2 || shift)
            && (self.reg_place(*rhs).is_some()
                || self.reg32_place(*rhs).is_some()
                || is_simple_bp_place(&self.slots, *rhs))
        {
            if let Some(reg) = self.reg_place(*rhs).or_else(|| self.reg32_place(*rhs)) {
                self.code.emit(&[0x89, 0xc1 | (reg << 3)]); // mov cx,si/di
            } else {
                let (off, _) = address(self.tcx, self.body, &self.slots, *rhs)?;
                self.code
                    .bp_operand(if shift { 0x8a } else { 0x8b }, 1, off); // mov cl/cx,[bp]
            }
        } else {
            self.code.emit(&[0x50]); // push ax
            if b_width >= 8 {
                let sb = self.slots.scratch_b.ok_or("missing scratch slot")?;
                self.eval_wide_to_bp(b, sb, (b_width / 2) as i16)?;
                self.code.bp_operand(0x8b, 0, sb); // mov ax, low word
            } else {
                self.operand(b)?;
                if is_signed(bty) && b_width == 1 {
                    self.code.emit(&[0x98]); // cbw
                }
            }
            self.code.emit(&[0x89, 0xc1, 0x58]); // mov cx, ax; pop ax
        }

        match op {
            Offset => {
                let pointee = aty
                    .builtin_deref(true)
                    .ok_or("pointer offset needs a pointee")?;
                let stride = layout(self.tcx, pointee)?.size.bytes();
                let n = u16::try_from(stride).map_err(|_| "array stride exceeds segment")?;
                addressing::pointer_offset(self.code, Index::Cx, n, self.cpu, self.tune.speed);
            }
            Add | AddUnchecked => self.code.emit(&[0x01, 0xc8]),
            Sub | SubUnchecked => self.code.emit(&[0x29, 0xc8]),
            Mul | MulUnchecked => self.code.emit(&[0xf7, 0xe1]),
            BitAnd => self.code.emit(&[0x21, 0xc8]),
            BitOr => self.code.emit(&[0x09, 0xc8]),
            BitXor => self.code.emit(&[0x31, 0xc8]),
            Shl | ShlUnchecked | Shr | ShrUnchecked => {
                self.code.emit(&[
                    0x80,
                    0xe1,
                    (width * 8 - 1) as u8,
                    0xd3,
                    if matches!(op, Shl | ShlUnchecked) {
                        0xe0
                    } else if signed {
                        0xf8
                    } else {
                        0xe8
                    },
                ]);
            }
            Div | Rem => {
                if signed && width == 2 {
                    // Keep the unit-divisor guards and their jump targets together.
                    let start = self.code.bytes.len();
                    self.code
                        .emit(crate::integer::signed_word_division(op == Rem));
                    self.register_span(start, 0b0111); // AX,CX,DX
                } else {
                    if signed {
                        // 8-bit signed operands are sign-extended to 16-bit AX/CX, so
                        // `i8::MIN / -1` = +128 fits in 16-bit AX without `#DE` and
                        // truncates cleanly to `AL = 0x80` (`i8::MIN`), `DL = 0`.
                        self.code.emit(&[0x99, 0xf7, 0xf9]); // cwd; idiv cx
                    } else {
                        self.code.emit(&[0x31, 0xd2, 0xf7, 0xf1]); // xor dx,dx; div cx
                    }
                    if op == Rem {
                        self.code.emit(&[0x89, 0xd0]); // mov ax, dx
                    }
                }
            }
            Eq | Ne | Lt | Gt | Le | Ge | Cmp => {
                self.code.emit(&[0x39, 0xc8]); // cmp ax, cx
                self.emit_cmp_flag_result(op, signed);
            }
            _ => return Err(format!("unsupported binary operation {op:?}")),
        }
        self.store_reg_to_place(p)
    }

    /// Load the low byte of a shift/rotate count into CL. Save the value
    /// only if the addressing mode forces us to reuse the accumulator.
    pub(crate) fn load_count(
        &mut self,
        b: &Operand<'tcx>,
        width: u64,
        eax: bool,
    ) -> Result<(), String> {
        if let Operand::Copy(p) | Operand::Move(p) = b {
            if let Some(r) = self.reg_place(*p).or_else(|| self.reg32_place(*p)) {
                // SI/DI also contain the low half of ESI/EDI.
                self.code.emit(&[0x89, 0xc1 | (r << 3)]);
                return Ok(());
            }
            if is_simple_bp_place(&self.slots, *p) {
                let (off, _) = address(self.tcx, self.body, &self.slots, *p)?;
                self.code.bp_operand(0x8a, 1, off);
                return Ok(());
            }
        }
        let (save, restore): (&[u8], &[u8]) = if width == 0 {
            (&[], &[])
        } else if eax {
            (&[0x66, 0x50], &[0x66, 0x58])
        } else if width == 4 {
            (&[0x52, 0x50], &[0x58, 0x5a])
        } else {
            (&[0x50], &[0x58])
        };
        self.code.emit(save);
        let b_width = layout(self.tcx, b.ty(self.body, self.tcx))?.size.bytes();
        if b_width >= 8 {
            let sb = self.slots.scratch_b.ok_or("missing scratch slot")?;
            self.eval_wide_to_bp(b, sb, (b_width / 2) as i16)?;
            self.code.bp_operand(0x8a, 1, sb);
        } else {
            self.operand(b)?;
            self.code.emit(&[0x89, 0xc1]);
        }
        self.code.emit(restore);
        Ok(())
    }

    /// 386-only: load a 4-byte operand directly into `EAX` (preserving `BX` cache when possible).
    pub(crate) fn load_eax_386(&mut self, op: &Operand<'tcx>) -> Result<(), String> {
        debug_assert_eq!(self.cpu, 386);
        match op {
            Operand::Copy(p) | Operand::Move(p) => {
                if let Some(r) = self.reg32_place(*p) {
                    let bx_ok = self.bx_cache_valid();
                    self.code.emit(&[0x66, 0x89, 0xc0 | (r << 3)]); // mov eax, esi/edi (3B)
                    self.keep_bx_cache(bx_ok);
                    return Ok(());
                }
                let (base, _, _) = self.addr_with_meta_base(*p, false)?;
                let bx_ok = self.bx_cache_valid();
                self.code.emit(&[0x66]);
                self.emit_mem_op(0x8b, 0, base, 0); // mov eax, [base]
                self.keep_bx_cache(bx_ok);
                Ok(())
            }
            Operand::Constant(c) => {
                let env = ty::TypingEnv::fully_monomorphized();
                if let Some(s) = c.const_.try_eval_scalar_int(self.tcx, env) {
                    let v = s.to_bits_unchecked() as u32;
                    let bx_ok = self.bx_cache_valid();
                    if v == 0 {
                        self.code.emit(&[0x66, 0x31, 0xc0]); // xor eax, eax
                    } else {
                        self.code.emit(&[0x66, 0xb8]); // mov eax, imm32
                        self.code.emit(&v.to_le_bytes());
                    }
                    self.keep_bx_cache(bx_ok);
                    return Ok(());
                }
                self.operand(op)?;
                let bx_ok = self.bx_cache_valid();
                self.code.emit(&[0x52, 0x50, 0x66, 0x58]); // push dx; push ax; pop eax
                self.keep_bx_cache(bx_ok);
                Ok(())
            }
            Operand::RuntimeChecks(_) => Err("RuntimeChecks cannot be 32-bit".into()),
        }
    }

    /// 386-only: store `EAX` directly into a 4-byte place `p`.
    pub(crate) fn store_eax_386(&mut self, p: Place<'tcx>) -> Result<(), String> {
        debug_assert_eq!(self.cpu, 386);
        if p.local == RETURN_PLACE && self.slots.direct_result == Some(4) {
            debug_assert!(p.projection.is_empty());
            self.code.emit(&[0x66, 0x50, 0x58, 0x5a]); // push eax; pop ax; pop dx
            return Ok(());
        }
        if let Some(r) = self.reg32_place(p) {
            let bx_ok = self.bx_cache_valid();
            self.code.emit(&[0x66, 0x89, 0xc0 | r]); // mov esi/edi, eax (3B)
            self.keep_bx_cache(bx_ok);
            return Ok(());
        }
        let (base, _, _) = self.addr_with_meta_base(p, false)?;
        let bx_ok = self.bx_cache_valid();
        self.code.emit(&[0x66]);
        self.emit_mem_op(0x89, 0, base, 0); // mov [base], eax
        self.keep_bx_cache_after_mem_store(bx_ok, base, 4);
        Ok(())
    }

    /// 386-only: Group-1 `EAX <op> imm32` using sign-extended `66 83` when possible.
    fn alu_eax_imm32_386(&mut self, reg_ext: u8, eax_op: u8, v: u32) {
        if let Ok(short) = i8::try_from(v as i32) {
            self.code
                .emit(&[0x66, 0x83, 0xc0 | (reg_ext << 3), short as u8]);
        } else {
            self.code.emit(&[0x66, eax_op]);
            self.code.emit(&v.to_le_bytes());
        }
    }

    /// 386-only: Group-1 `r32 <op> imm32` using sign-extended `66 83` when possible.
    fn reg32_alu_imm32_386(&mut self, reg_ext: u8, rd: u8, v: u32) {
        if let Ok(short) = i8::try_from(v as i32) {
            self.code
                .emit(&[0x66, 0x83, 0xc0 | (reg_ext << 3) | rd, short as u8]);
        } else {
            self.code.emit(&[0x66, 0x81, 0xc0 | (reg_ext << 3) | rd]);
            self.code.emit(&v.to_le_bytes());
        }
    }

    /// 386-only: Group-1 `[bp+off] <op>= imm32` using sign-extended `66 83` when possible.
    fn bp_alu_imm32_386(&mut self, reg_ext: u8, bp_off: i16, v: u32) {
        self.code.emit(&[0x66]);
        if let Ok(short) = i8::try_from(v as i32) {
            self.code.bp_operand(0x83, reg_ext, bp_off);
            self.code.emit(&[short as u8]);
        } else {
            self.code.bp_operand(0x81, reg_ext, bp_off);
            self.code.emit(&v.to_le_bytes());
        }
    }

    /// 386-only: compact native 32-bit integer arithmetic/bitwise/shift/mul/div/rem/cmp via `0x66` `EAX`/`ECX`/`EDX`.
    fn emit_binop_32_386(
        &mut self,
        p: Place<'tcx>,
        op: BinOp,
        a: &Operand<'tcx>,
        b: &Operand<'tcx>,
        signed: bool,
    ) -> Result<(), String> {
        let env = ty::TypingEnv::fully_monomorphized();
        use BinOp::*;

        // In-place `EDI`/`ESI` 32-bit ALU (`p = p op rhs` or commutative `p = rhs op p`)!
        if let Some(rd) = self.reg32_place(p)
            && matches!(
                op,
                Add | AddUnchecked | Sub | SubUnchecked | BitAnd | BitOr | BitXor
            )
        {
            let is_comm = matches!(op, Add | AddUnchecked | BitAnd | BitOr | BitXor);
            let is_same_reg = |o: &Operand<'tcx>| -> bool {
                matches!(o, Operand::Copy(op_p) | Operand::Move(op_p) if self.reg32_place(*op_p) == Some(rd))
            };
            let rhs_opt = if is_same_reg(a) {
                Some(b)
            } else if is_comm && is_same_reg(b) {
                Some(a)
            } else {
                None
            };
            if let Some(rhs) = rhs_opt {
                let bx_ok = self.bx_cache_valid();
                if let Operand::Constant(c) = rhs
                    && let Some(s) = c.const_.try_eval_scalar_int(self.tcx, env)
                {
                    let v = s.to_bits_unchecked() as u32;
                    match op {
                        Add | AddUnchecked => match v {
                            0 => {}
                            1 => self.code.emit(&[0x66, 0x40 | rd]), // inc esi/edi (2B!)
                            0xffff_ffff => self.code.emit(&[0x66, 0x48 | rd]), // dec esi/edi (2B!)
                            _ => self.reg32_alu_imm32_386(0, rd, v),
                        },
                        Sub | SubUnchecked => match v {
                            0 => {}
                            1 => self.code.emit(&[0x66, 0x48 | rd]), // dec esi/edi (2B!)
                            0xffff_ffff => self.code.emit(&[0x66, 0x40 | rd]), // inc esi/edi (2B!)
                            _ => self.reg32_alu_imm32_386(5, rd, v),
                        },
                        BitAnd => {
                            if v == 0 {
                                self.code.emit(&[0x66, 0x31, 0xc0 | (rd << 3) | rd]);
                            } else if v != 0xffff_ffff {
                                self.reg32_alu_imm32_386(4, rd, v);
                            }
                        }
                        BitOr => {
                            if v != 0 {
                                self.reg32_alu_imm32_386(1, rd, v);
                            }
                        }
                        BitXor => {
                            if v != 0 {
                                self.reg32_alu_imm32_386(6, rd, v);
                            }
                        }
                        _ => unreachable!(),
                    }
                    self.keep_bx_cache(bx_ok);
                    return Ok(());
                }
                if let Operand::Copy(rp) | Operand::Move(rp) = rhs {
                    if let Some(rr) = self.reg32_place(*rp) {
                        let opcode = match op {
                            Add | AddUnchecked => 0x01,
                            Sub | SubUnchecked => 0x29,
                            BitAnd => 0x21,
                            BitOr => 0x09,
                            BitXor => 0x31,
                            _ => unreachable!(),
                        };
                        self.code.emit(&[0x66, opcode, 0xc0 | (rr << 3) | rd]); // op rd, rr (3B!)
                        self.keep_bx_cache(bx_ok);
                        return Ok(());
                    }
                    if is_simple_bp_place(&self.slots, *rp) {
                        let (rat, _) = address(self.tcx, self.body, &self.slots, *rp)?;
                        let opcode = match op {
                            Add | AddUnchecked => 0x03,
                            Sub | SubUnchecked => 0x2b,
                            BitAnd => 0x23,
                            BitOr => 0x0b,
                            BitXor => 0x33,
                            _ => unreachable!(),
                        };
                        self.code.emit(&[0x66]);
                        self.code.bp_operand(opcode, rd, rat); // op rd, [bp+rhs] (4B!)
                        self.keep_bx_cache(bx_ok);
                        return Ok(());
                    }
                }
                self.load_eax_386(rhs)?;
                let bx_ok2 = self.bx_cache_valid();
                let opcode = match op {
                    Add | AddUnchecked => 0x01,
                    Sub | SubUnchecked => 0x29,
                    BitAnd => 0x21,
                    BitOr => 0x09,
                    BitXor => 0x31,
                    _ => unreachable!(),
                };
                self.code.emit(&[0x66, opcode, 0xc0 | rd]); // op rd, eax (3B!)
                self.keep_bx_cache(bx_ok2);
                return Ok(());
            }
        }

        // In-place `[bp+dst] <op>= rhs` for Add/Sub/BitAnd/BitOr/BitXor
        if is_simple_bp_place(&self.slots, p)
            && matches!(
                op,
                Add | AddUnchecked | Sub | SubUnchecked | BitAnd | BitOr | BitXor
            )
        {
            let (dst_at, _) = address(self.tcx, self.body, &self.slots, p)?;
            let is_comm = matches!(op, Add | AddUnchecked | BitAnd | BitOr | BitXor);
            let same_place = |o: &Operand<'tcx>| -> bool {
                matches!(o, Operand::Copy(op_p) | Operand::Move(op_p)
                    if is_simple_bp_place(&self.slots, *op_p)
                        && address(self.tcx, self.body, &self.slots, *op_p)
                            .map(|(off, _)| off == dst_at)
                            .unwrap_or(false))
            };
            let rhs_opt = if same_place(a) {
                Some(b)
            } else if is_comm && same_place(b) {
                Some(a)
            } else {
                None
            };
            if let Some(rhs) = rhs_opt {
                if let Operand::Constant(c) = rhs
                    && let Some(s) = c.const_.try_eval_scalar_int(self.tcx, env)
                {
                    let v = s.to_bits_unchecked() as u32;
                    let bx_ok = self.bx_cache_valid();
                    match op {
                        Add | AddUnchecked => match v {
                            0 => {}
                            1 => {
                                self.code.emit(&[0x66]);
                                self.code.bp_operand(0xff, 0, dst_at); // inc dword [bp+d] (4B!)
                            }
                            0xffff_ffff => {
                                self.code.emit(&[0x66]);
                                self.code.bp_operand(0xff, 1, dst_at); // dec dword [bp+d] (4B!)
                            }
                            _ => self.bp_alu_imm32_386(0, dst_at, v),
                        },
                        Sub | SubUnchecked => match v {
                            0 => {}
                            1 => {
                                self.code.emit(&[0x66]);
                                self.code.bp_operand(0xff, 1, dst_at);
                            }
                            0xffff_ffff => {
                                self.code.emit(&[0x66]);
                                self.code.bp_operand(0xff, 0, dst_at);
                            }
                            _ => self.bp_alu_imm32_386(5, dst_at, v),
                        },
                        BitAnd => {
                            if v == 0 {
                                self.code.emit(&[0x66, 0x31, 0xc0, 0x66]);
                                self.code.bp_operand(0x89, 0, dst_at);
                            } else if v != 0xffff_ffff {
                                self.bp_alu_imm32_386(4, dst_at, v);
                            }
                        }
                        BitOr => {
                            if v != 0 {
                                self.bp_alu_imm32_386(1, dst_at, v);
                            }
                        }
                        BitXor => {
                            if v != 0 {
                                self.bp_alu_imm32_386(6, dst_at, v);
                            }
                        }
                        _ => unreachable!(),
                    }
                    self.keep_bx_cache_after_bp_store(bx_ok, dst_at, 4);
                    return Ok(());
                }
                self.load_eax_386(rhs)?;
                let bx_ok = self.bx_cache_valid();
                let opcode = match op {
                    Add | AddUnchecked => 0x01,
                    Sub | SubUnchecked => 0x29,
                    BitAnd => 0x21,
                    BitOr => 0x09,
                    BitXor => 0x31,
                    _ => unreachable!(),
                };
                self.code.emit(&[0x66]);
                self.code.bp_operand(opcode, 0, dst_at); // op dword [bp+d], eax (4B)
                self.keep_bx_cache_after_bp_store(bx_ok, dst_at, 4);
                return Ok(());
            }
        }

        // Shifts (const or variable — 3-4 bytes on 386!)
        if matches!(op, Shl | ShlUnchecked | Shr | ShrUnchecked) {
            let rm = if matches!(op, Shl | ShlUnchecked) {
                0xe0
            } else if signed {
                0xf8
            } else {
                0xe8
            };
            if let Some(rd) = self.reg32_place(p)
                && matches!(a, Operand::Copy(ap) | Operand::Move(ap) if self.reg32_place(*ap) == Some(rd))
            {
                if let Operand::Constant(c) = b
                    && let Some(s) = c.const_.try_eval_scalar_int(self.tcx, env)
                {
                    let cnt = (s.to_bits_unchecked() as u8) & 31;
                    let bx_ok = self.bx_cache_valid();
                    match cnt {
                        0 => {}
                        1 => self.code.emit(&[0x66, 0xd1, rm | rd]),
                        _ => self.code.emit(&[0x66, 0xc1, rm | rd, cnt]),
                    }
                    self.keep_bx_cache(bx_ok);
                    return Ok(());
                }
                let b_width = layout(self.tcx, b.ty(self.body, self.tcx))?.size.bytes();
                if b_width <= 4
                    && let Operand::Copy(bp) | Operand::Move(bp) = b
                {
                    if let Some(rb) = self.reg_place(*bp).or_else(|| self.reg32_place(*bp)) {
                        let bx_ok = self.bx_cache_valid();
                        self.code
                            .emit(&[0x89, 0xc1 | (rb << 3), 0x66, 0xd3, rm | rd]);
                        self.keep_bx_cache(bx_ok);
                        return Ok(());
                    }
                    if is_simple_bp_place(&self.slots, *bp) {
                        let (boff, _) = address(self.tcx, self.body, &self.slots, *bp)?;
                        let bx_ok = self.bx_cache_valid();
                        self.code.bp_operand(0x8a, 1, boff); // mov cl, [bp+boff]
                        self.code.emit(&[0x66, 0xd3, rm | rd]);
                        self.keep_bx_cache(bx_ok);
                        return Ok(());
                    }
                }
            }
            if let Operand::Constant(c) = b
                && let Some(s) = c.const_.try_eval_scalar_int(self.tcx, env)
            {
                let cnt = (s.to_bits_unchecked() as u8) & 31;
                self.load_eax_386(a)?;
                let bx_ok = self.bx_cache_valid();
                match cnt {
                    0 => {}
                    1 => self.code.emit(&[0x66, 0xd1, rm]),
                    _ => self.code.emit(&[0x66, 0xc1, rm, cnt]),
                }
                self.keep_bx_cache(bx_ok);
                return self.store_eax_386(p);
            }
            let b_width = layout(self.tcx, b.ty(self.body, self.tcx))?.size.bytes();
            if b_width <= 4
                && let Operand::Copy(bp) | Operand::Move(bp) = b
            {
                if let Some(rb) = self.reg_place(*bp).or_else(|| self.reg32_place(*bp)) {
                    self.load_eax_386(a)?;
                    let bx_ok = self.bx_cache_valid();
                    self.code.emit(&[0x89, 0xc1 | (rb << 3), 0x66, 0xd3, rm]); // mov cx, rb; shl/shr/sar eax, cl
                    self.keep_bx_cache(bx_ok);
                    return self.store_eax_386(p);
                }
                if is_simple_bp_place(&self.slots, *bp) {
                    let (boff, _) = address(self.tcx, self.body, &self.slots, *bp)?;
                    self.load_eax_386(a)?;
                    let bx_ok = self.bx_cache_valid();
                    self.code.bp_operand(0x8a, 1, boff); // mov cl, [bp+boff]
                    self.code.emit(&[0x66, 0xd3, rm]); // shl/shr/sar eax, cl
                    self.keep_bx_cache(bx_ok);
                    return self.store_eax_386(p);
                }
            }
            self.load_eax_386(a)?;
            self.code.emit(&[0x66, 0x50]); // push eax
            if b_width >= 8 {
                let sb = self.slots.scratch_b.ok_or("missing scratch slot")?;
                self.eval_wide_to_bp(b, sb, (b_width / 2) as i16)?;
                self.code.bp_operand(0x8a, 1, sb); // mov cl, [bp+sb]
            } else {
                self.operand(b)?;
                self.code.emit(&[0x88, 0xc1]); // mov cl, al
            }
            self.code.emit(&[0x66, 0x58, 0x66, 0xd3, rm]); // pop eax; shl/shr/sar eax, cl
            return self.store_eax_386(p);
        }

        let b_const = if let Operand::Constant(c) = b {
            c.const_
                .try_eval_scalar_int(self.tcx, env)
                .map(|s| s.to_bits_unchecked() as u32)
        } else {
            None
        };
        let b_reg32 = match b {
            Operand::Copy(bp) | Operand::Move(bp) => self.reg32_place(*bp),
            _ => None,
        };
        let b_bp = match b {
            Operand::Copy(bp) | Operand::Move(bp) if is_simple_bp_place(&self.slots, *bp) => {
                Some(address(self.tcx, self.body, &self.slots, *bp)?.0)
            }
            _ => None,
        };

        // Native 386 32-bit Mul (0 SI/DI clobbers!)
        if matches!(op, Mul | MulUnchecked) {
            if let Some(v) = b_const {
                match v {
                    0 => {
                        let bx_ok = self.bx_cache_valid();
                        self.code.emit(&[0x66, 0x31, 0xc0]); // xor eax, eax
                        self.keep_bx_cache(bx_ok);
                    }
                    1 => self.load_eax_386(a)?,
                    _ if v.is_power_of_two() => {
                        self.load_eax_386(a)?;
                        let tz = v.trailing_zeros() as u8;
                        let bx_ok = self.bx_cache_valid();
                        if tz == 1 {
                            self.code.emit(&[0x66, 0xd1, 0xe0]);
                        } else {
                            self.code.emit(&[0x66, 0xc1, 0xe0, tz]);
                        }
                        self.keep_bx_cache(bx_ok);
                    }
                    _ => {
                        self.load_eax_386(a)?;
                        let bx_ok = self.bx_cache_valid();
                        if let Ok(short) = i8::try_from(v as i32) {
                            self.code.emit(&[0x66, 0x6b, 0xc0, short as u8]); // imul eax, eax, imm8
                        } else {
                            self.code.emit(&[0x66, 0x69, 0xc0]); // imul eax, eax, imm32
                            self.code.emit(&v.to_le_bytes());
                        }
                        self.keep_bx_cache(bx_ok);
                    }
                }
                return self.store_eax_386(p);
            }
            if let Some(rb) = b_reg32 {
                self.load_eax_386(a)?;
                let bx_ok = self.bx_cache_valid();
                self.code.emit(&[0x66, 0x0f, 0xaf, 0xc0 | rb]); // imul eax, esi/edi (4B)
                self.keep_bx_cache(bx_ok);
                return self.store_eax_386(p);
            }
            if let Some(off) = b_bp {
                self.load_eax_386(a)?;
                let bx_ok = self.bx_cache_valid();
                self.code.emit(&[0x66, 0x0f]);
                self.code.bp_operand(0xaf, 0, off); // imul eax, [bp+off]
                self.keep_bx_cache(bx_ok);
                return self.store_eax_386(p);
            }
            self.load_eax_386(a)?;
            self.code.emit(&[0x66, 0x50]); // push eax
            self.load_eax_386(b)?;
            self.code.emit(&[0x66, 0x59, 0x66, 0x0f, 0xaf, 0xc1]); // pop ecx; imul eax, ecx
            return self.store_eax_386(p);
        }

        // Native 386 32-bit Div / Rem (0 helper call, 0 SI/DI clobbers!)
        if matches!(op, Div | Rem) {
            if signed
                && let Some(v) = b_const
                && v != 0
            {
                self.load_eax_386(a)?;
                let bx_ok = self.bx_cache_valid();
                let divisor = v as i32;
                let magnitude = divisor.unsigned_abs();
                if magnitude == 1 {
                    if op == Rem {
                        self.code.emit(&[0x66, 0x31, 0xc0]); // xor eax,eax
                    } else if divisor < 0 {
                        self.code.emit(&[0x66, 0xf7, 0xd8]); // neg eax
                    }
                } else if magnitude.is_power_of_two()
                    && (self.tune.speed || (op == Div && magnitude == 2))
                {
                    let k = magnitude.trailing_zeros() as u8;
                    self.code.emit(&[0x66, 0x99]); // cdq
                    if k == 1 && op == Div {
                        self.code.emit(&[0x66, 0x29, 0xd0]); // sub eax,edx
                    } else {
                        self.code.emit(&[0x66, 0xc1, 0xea, 32 - k]); // shr edx,32-k
                        self.code.emit(&[0x66, 0x01, 0xd0]); // add eax,edx
                    }
                    if op == Rem {
                        self.alu_eax_imm32_386(4, 0x25, magnitude - 1);
                        self.code.emit(&[0x66, 0x29, 0xd0]); // sub eax,edx
                    } else {
                        if k == 1 {
                            self.code.emit(&[0x66, 0xd1, 0xf8]);
                        } else {
                            self.code.emit(&[0x66, 0xc1, 0xf8, k]);
                        }
                        if divisor < 0 {
                            self.code.emit(&[0x66, 0xf7, 0xd8]); // neg eax
                        }
                    }
                } else {
                    self.code.emit(&[0x66, 0xb9]); // mov ecx,imm32
                    self.code.emit(&v.to_le_bytes());
                    self.code.emit(&[0x66, 0x99, 0x66, 0xf7, 0xf9]); // cdq; idiv ecx
                    if op == Rem {
                        self.code.emit(&[0x66, 0x92]); // xchg eax,edx
                    }
                }
                self.keep_bx_cache(bx_ok);
                return self.store_eax_386(p);
            }
            if let Some(v) = b_const
                && !signed
                && v != 0
                && v.is_power_of_two()
            {
                if op == Div {
                    self.load_eax_386(a)?;
                    let tz = v.trailing_zeros() as u8;
                    let bx_ok = self.bx_cache_valid();
                    match tz {
                        0 => {}
                        1 => self.code.emit(&[0x66, 0xd1, 0xe8]),
                        _ => self.code.emit(&[0x66, 0xc1, 0xe8, tz]),
                    }
                    self.keep_bx_cache(bx_ok);
                } else if v == 1 {
                    let bx_ok = self.bx_cache_valid();
                    self.code.emit(&[0x66, 0x31, 0xc0]);
                    self.keep_bx_cache(bx_ok);
                } else {
                    self.load_eax_386(a)?;
                    let bx_ok = self.bx_cache_valid();
                    self.alu_eax_imm32_386(4, 0x25, v - 1); // and eax, v - 1
                    self.keep_bx_cache(bx_ok);
                }
                return self.store_eax_386(p);
            }
            if !signed && let Some(rb) = b_reg32 {
                self.load_eax_386(a)?;
                let bx_ok = self.bx_cache_valid();
                self.code.emit(&[0x66, 0x31, 0xd2, 0x66, 0xf7, 0xf0 | rb]); // xor edx,edx; div esi/edi
                if op == Rem {
                    self.code.emit(&[0x66, 0x89, 0xd0]); // mov eax, edx
                }
                self.keep_bx_cache(bx_ok);
                return self.store_eax_386(p);
            }
            if let Some(rb) = b_reg32 {
                self.load_eax_386(a)?;
                self.code.emit(&[0x66, 0x89, 0xc1 | (rb << 3)]); // mov ecx, esi/edi (3B)
            } else if let Some(off) = b_bp {
                self.load_eax_386(a)?;
                self.code.emit(&[0x66]);
                self.code.bp_operand(0x8b, 1, off); // mov ecx, [bp+off]
            } else if let Some(v) = b_const {
                self.load_eax_386(a)?;
                if v == 0 {
                    self.code.emit(&[0x66, 0x31, 0xc9]); // xor ecx, ecx
                } else {
                    self.code.emit(&[0x66, 0xb9]); // mov ecx, imm32
                    self.code.emit(&v.to_le_bytes());
                }
            } else {
                self.load_eax_386(a)?;
                self.code.emit(&[0x66, 0x50]); // push eax
                self.load_eax_386(b)?;
                self.code.emit(&[0x66, 0x89, 0xc1, 0x66, 0x58]); // mov ecx, eax; pop eax
            }
            if signed {
                let l_idiv = self.fresh_label("idiv32_go");
                let l_done = self.fresh_label("idiv32_dn");
                self.code.emit(&[0x66, 0x83, 0xf9, 0xff]); // cmp ecx, -1
                self.emit_branch(0x75, &l_idiv);
                self.code.emit(&[0x66, 0x3d, 0x00, 0x00, 0x00, 0x80]); // cmp eax, i32::MIN
                self.emit_branch(0x75, &l_idiv);
                if op == Rem {
                    self.code.emit(&[0x66, 0x31, 0xc0]); // i32::MIN % -1 == 0
                }
                self.emit_jmp(&l_done);
                self.emit_label(&l_idiv);
                self.code.emit(&[0x66, 0x99, 0x66, 0xf7, 0xf9]); // cdq; idiv ecx
                if op == Rem {
                    self.code.emit(&[0x66, 0x89, 0xd0]); // mov eax, edx
                }
                self.emit_label(&l_done);
            } else {
                let bx_ok = self.bx_cache_valid();
                self.code.emit(&[0x66, 0x31, 0xd2, 0x66, 0xf7, 0xf1]); // xor edx, edx; div ecx
                if op == Rem {
                    self.code.emit(&[0x66, 0x89, 0xd0]); // mov eax, edx
                }
                self.keep_bx_cache(bx_ok);
            }
            return self.store_eax_386(p);
        }

        // Native 386 32-bit Add / Sub / BitAnd / BitOr / BitXor / Cmp / Eq..Ge
        let is_cmp = matches!(op, Eq | Ne | Lt | Le | Gt | Ge | Cmp);
        if let Some(v) = b_const {
            self.load_eax_386(a)?;
            let bx_ok = self.bx_cache_valid();
            match op {
                Add | AddUnchecked => match v {
                    0 => {}
                    1 => self.code.emit(&[0x66, 0x40]), // inc eax (2B)
                    0xffff_ffff => self.code.emit(&[0x66, 0x48]), // dec eax (2B)
                    _ => self.alu_eax_imm32_386(0, 0x05, v),
                },
                Sub | SubUnchecked => match v {
                    0 => {}
                    1 => self.code.emit(&[0x66, 0x48]),
                    0xffff_ffff => self.code.emit(&[0x66, 0x40]),
                    _ => self.alu_eax_imm32_386(5, 0x2d, v),
                },
                BitAnd => {
                    if v == 0 {
                        self.code.emit(&[0x66, 0x31, 0xc0]);
                    } else if v != 0xffff_ffff {
                        self.alu_eax_imm32_386(4, 0x25, v);
                    }
                }
                BitOr => {
                    if v != 0 {
                        self.alu_eax_imm32_386(1, 0x0d, v);
                    }
                }
                BitXor => {
                    if v != 0 {
                        self.alu_eax_imm32_386(6, 0x35, v);
                    }
                }
                Eq | Ne | Lt | Le | Gt | Ge | Cmp => {
                    if v == 0 {
                        self.code.emit(&[0x66, 0x85, 0xc0]); // test eax, eax
                    } else {
                        self.alu_eax_imm32_386(7, 0x3d, v); // cmp eax, imm8/32
                    }
                    self.emit_cmp_flag_result(op, signed);
                }
                _ => return Err(format!("unsupported 386 32-bit op {op:?}")),
            }
            if !is_cmp {
                self.keep_bx_cache(bx_ok);
            }
        } else if let Some(rb) = b_reg32 {
            self.load_eax_386(a)?;
            let bx_ok = self.bx_cache_valid();
            let opcode = match op {
                Add | AddUnchecked => 0x01,
                Sub | SubUnchecked => 0x29,
                BitAnd => 0x21,
                BitOr => 0x09,
                BitXor => 0x31,
                Eq | Ne | Lt | Le | Gt | Ge | Cmp => 0x39,
                _ => return Err(format!("unsupported 386 32-bit op {op:?}")),
            };
            self.code.emit(&[0x66, opcode, 0xc0 | (rb << 3)]); // op eax, esi/edi (3B)
            if is_cmp {
                self.emit_cmp_flag_result(op, signed);
            } else {
                self.keep_bx_cache(bx_ok);
            }
        } else if let Some(off) = b_bp {
            self.load_eax_386(a)?;
            let bx_ok = self.bx_cache_valid();
            let opcode = match op {
                Add | AddUnchecked => 0x03,
                Sub | SubUnchecked => 0x2b,
                BitAnd => 0x23,
                BitOr => 0x0b,
                BitXor => 0x33,
                Eq | Ne | Lt | Le | Gt | Ge | Cmp => 0x3b,
                _ => return Err(format!("unsupported 386 32-bit op {op:?}")),
            };
            self.code.emit(&[0x66]);
            self.code.bp_operand(opcode, 0, off); // op eax, [bp+off]
            if is_cmp {
                self.emit_cmp_flag_result(op, signed);
            } else {
                self.keep_bx_cache(bx_ok);
            }
        } else {
            self.load_eax_386(a)?;
            self.code.emit(&[0x66, 0x50]); // push eax
            self.load_eax_386(b)?;
            self.code.emit(&[0x66, 0x89, 0xc1, 0x66, 0x58]); // mov ecx, eax; pop eax
            let opcode = match op {
                Add | AddUnchecked => 0x01,
                Sub | SubUnchecked => 0x29,
                BitAnd => 0x21,
                BitOr => 0x09,
                BitXor => 0x31,
                Eq | Ne | Lt | Le | Gt | Ge | Cmp => 0x39,
                _ => return Err(format!("unsupported 386 32-bit op {op:?}")),
            };
            self.code.emit(&[0x66, opcode, 0xc8]); // op eax, ecx
            if is_cmp {
                self.emit_cmp_flag_result(op, signed);
            }
        }
        if is_cmp {
            self.store_reg_to_place(p)
        } else {
            self.store_eax_386(p)
        }
    }

    fn negate32(&mut self) {
        self.code.emit(product::NEGATE_PAIR);
    }

    /// Signed 32-bit division by a positive power of two. The bias cannot
    /// overflow for a negative input, including i32::MIN.
    fn signed_shift_quotient(&mut self, count: u8, negative: bool) {
        let mask = (1u32 << count) - 1;
        let ready = self.fresh_label("biased");
        self.code.emit(&[0x85, 0xd2]); // test dx,dx
        self.emit_branch(0x79, &ready); // jns
        self.code.emit(&[0x05]); // add ax,lo
        self.code.word(mask as u16);
        self.code.arithmetic_word(0xd2, (mask >> 16) as u16); // adc dx,hi
        self.emit_label(&ready);
        self.emit_shift32_const(false, true, count);
        if negative {
            self.negate32();
        }
    }

    fn emit_binop_32(
        &mut self,
        p: Place<'tcx>,
        op: BinOp,
        a: &Operand<'tcx>,
        b: &Operand<'tcx>,
        aty: Ty<'tcx>,
    ) -> Result<(), String> {
        let signed = is_signed(aty);
        let env = ty::TypingEnv::fully_monomorphized();

        if self.cpu == 386 && op != BinOp::Offset && !aty.is_any_ptr() {
            return self.emit_binop_32_386(p, op, a, b, signed);
        }

        // Wide pointer Offset: DX:AX (data_ptr in AX, metadata in DX), b is isize/usize (2 bytes).
        if op == BinOp::Offset {
            let pointee = aty
                .builtin_deref(true)
                .ok_or("wide pointer offset needs a pointee")?;
            let elem = pointee.builtin_index().unwrap_or(pointee);
            let stride = layout(self.tcx, elem)?.size.bytes();
            self.operand(a)?;
            self.code.emit(&[0x52, 0x50]); // push dx (meta); push ax (ptr)
            self.operand(b)?;
            self.code.emit(&[0x89, 0xc1, 0x58]); // mov cx, ax; pop ax
            let n = u16::try_from(stride).map_err(|_| "array stride exceeds segment")?;
            addressing::pointer_offset(self.code, Index::Cx, n, self.cpu, self.tune.speed);
            self.code.emit(&[0x5a]); // restore DX metadata after all scratch use
            return self.store_reg_to_place(p);
        }

        // Fast path 0: In-place 32-bit [BP+disp] ALU (`p = p op rhs` or commutative `p = rhs op p`)!
        if is_simple_bp_place(&self.slots, p)
            && matches!(
                op,
                BinOp::Add
                    | BinOp::AddUnchecked
                    | BinOp::Sub
                    | BinOp::SubUnchecked
                    | BinOp::BitAnd
                    | BinOp::BitOr
                    | BinOp::BitXor
            )
        {
            let (dst_at, _) = address(self.tcx, self.body, &self.slots, p)?;
            let is_comm = matches!(
                op,
                BinOp::Add | BinOp::AddUnchecked | BinOp::BitAnd | BinOp::BitOr | BinOp::BitXor
            );
            let same_place = |o: &Operand<'tcx>| -> bool {
                matches!(o, Operand::Copy(op_p) | Operand::Move(op_p)
                    if is_simple_bp_place(&self.slots, *op_p)
                        && address(self.tcx, self.body, &self.slots, *op_p)
                            .map(|(off, _)| off == dst_at)
                            .unwrap_or(false))
            };
            let rhs_opt = if same_place(a) {
                Some(b)
            } else if is_comm && same_place(b) {
                Some(a)
            } else {
                None
            };
            if let Some(rhs) = rhs_opt {
                if let Operand::Constant(c) = rhs
                    && let Some(s) = c.const_.try_eval_scalar_int(self.tcx, env)
                {
                    let v = s.to_bits_unchecked() as u32;
                    let lo = v as u16;
                    let hi = (v >> 16) as u16;
                    match op {
                        BinOp::Add | BinOp::AddUnchecked | BinOp::Sub | BinOp::SubUnchecked => {
                            let sub = matches!(op, BinOp::Sub | BinOp::SubUnchecked);
                            let low_op = if sub { 5 } else { 0 };
                            if lo != 0 {
                                self.bp_alu_imm16(low_op, dst_at, lo);
                                self.bp_alu_imm16(if sub { 3 } else { 2 }, dst_at + 2, hi);
                            } else if hi != 0 {
                                // A zero low word never produces a carry or borrow.
                                self.bp_alu_imm16(low_op, dst_at + 2, hi);
                            }
                        }
                        BinOp::BitAnd => {
                            if lo == 0 {
                                self.code.bp_operand(0xc7, 0, dst_at);
                                self.code.word(0);
                            } else if lo != 0xffff {
                                self.bp_alu_imm16(4, dst_at, lo);
                            }
                            if hi == 0 {
                                self.code.bp_operand(0xc7, 0, dst_at + 2);
                                self.code.word(0);
                            } else if hi != 0xffff {
                                self.bp_alu_imm16(4, dst_at + 2, hi);
                            }
                        }
                        BinOp::BitOr => {
                            if lo != 0 {
                                self.bp_alu_imm16(1, dst_at, lo);
                            }
                            if hi != 0 {
                                self.bp_alu_imm16(1, dst_at + 2, hi);
                            }
                        }
                        BinOp::BitXor => {
                            if lo != 0 {
                                self.bp_alu_imm16(6, dst_at, lo);
                            }
                            if hi != 0 {
                                self.bp_alu_imm16(6, dst_at + 2, hi);
                            }
                        }
                        _ => unreachable!(),
                    }
                    return Ok(());
                }
                self.operand(rhs)?; // DX:AX = rhs
                match op {
                    BinOp::Add | BinOp::AddUnchecked => {
                        self.code.bp_operand(0x01, 0, dst_at); // add [bp+p], ax
                        self.code.bp_operand(0x11, 2, dst_at + 2); // adc [bp+p+2], dx
                    }
                    BinOp::Sub | BinOp::SubUnchecked => {
                        self.code.bp_operand(0x29, 0, dst_at); // sub [bp+p], ax
                        self.code.bp_operand(0x19, 2, dst_at + 2); // sbb [bp+p+2], dx
                    }
                    BinOp::BitAnd => {
                        self.code.bp_operand(0x21, 0, dst_at);
                        self.code.bp_operand(0x21, 2, dst_at + 2);
                    }
                    BinOp::BitOr => {
                        self.code.bp_operand(0x09, 0, dst_at);
                        self.code.bp_operand(0x09, 2, dst_at + 2);
                    }
                    BinOp::BitXor => {
                        self.code.bp_operand(0x31, 0, dst_at);
                        self.code.bp_operand(0x31, 2, dst_at + 2);
                    }
                    _ => unreachable!(),
                }
                return Ok(());
            }
        }

        // Fast path 1: 32-bit strength reduction for Mul / unsigned Div / unsigned Rem by const!
        if matches!(
            op,
            BinOp::Mul | BinOp::MulUnchecked | BinOp::Div | BinOp::Rem
        ) && let Operand::Constant(c) = b
            && let Some(s) = c.const_.try_eval_scalar_int(self.tcx, env)
        {
            let v = s.to_bits_unchecked() as u32;
            match op {
                BinOp::Mul | BinOp::MulUnchecked => match v {
                    0 => {
                        self.code.emit(&[0x31, 0xc0, 0x31, 0xd2]);
                        return self.store_reg_to_place(p);
                    }
                    1 => {
                        self.operand(a)?;
                        return self.store_reg_to_place(p);
                    }
                    _ if v.is_power_of_two() => {
                        self.operand(a)?;
                        self.emit_shift32_const(true, false, v.trailing_zeros() as u8);
                        return self.store_reg_to_place(p);
                    }
                    _ => {
                        self.operand(a)?;
                        product::pair(self.code, v, self.cpu >= 186, self.tune.speed);
                        return self.store_reg_to_place(p);
                    }
                },
                BinOp::Div if !signed && v != 0 && v.is_power_of_two() => {
                    self.operand(a)?;
                    self.emit_shift32_const(false, false, v.trailing_zeros() as u8);
                    return self.store_reg_to_place(p);
                }
                BinOp::Rem if !signed && v != 0 && v.is_power_of_two() => {
                    if v == 1 {
                        self.code.emit(&[0x31, 0xc0, 0x31, 0xd2]);
                    } else {
                        self.operand(a)?;
                        let mask = v - 1;
                        let lo = mask as u16;
                        let hi = (mask >> 16) as u16;
                        if lo == 0 {
                            self.code.emit(&[0x31, 0xc0]);
                        } else if lo != 0xffff {
                            self.code.emit(&[0x25]);
                            self.code.word(lo);
                        }
                        if hi == 0 {
                            self.code.emit(&[0x31, 0xd2]);
                        } else if hi != 0xffff {
                            self.code.arithmetic_word(0xe2, hi);
                        }
                    }
                    return self.store_reg_to_place(p);
                }
                BinOp::Div | BinOp::Rem if !signed && v != 0 && v <= u16::MAX as u32 => {
                    self.operand(a)?;
                    self.code.emit(&[0xbb]); // mov bx,divisor
                    self.code.word(v as u16);
                    crate::integer::div32_word(self.code, op == BinOp::Rem);
                    return self.store_reg_to_place(p);
                }
                BinOp::Div | BinOp::Rem
                    if signed && (v as i32).unsigned_abs().is_power_of_two() =>
                {
                    let negative = (v as i32) < 0;
                    let count = (v as i32).unsigned_abs().trailing_zeros() as u8;
                    if count == 0 {
                        if op == BinOp::Rem {
                            self.code.emit(&[0x31, 0xc0, 0x31, 0xd2]); // zero
                        } else {
                            self.operand(a)?;
                            if negative {
                                self.negate32();
                            }
                        }
                        return self.store_reg_to_place(p);
                    }
                    if op == BinOp::Rem && count < 16 {
                        self.operand(a)?;
                        crate::integer::signed_bias(self.code, (1 << count) - 1, true, true);
                        return self.store_reg_to_place(p);
                    }
                    if op == BinOp::Div
                        && (self.tune.speed || (!negative && matches!(count, 1 | 16)))
                    {
                        self.operand(a)?;
                        self.signed_shift_quotient(count, negative);
                        return self.store_reg_to_place(p);
                    }
                }
                _ => {}
            }
        }

        // 32-bit Div / Rem via pure-8086 helper
        if matches!(op, BinOp::Div | BinOp::Rem) {
            let helper = match (signed, op == BinOp::Rem) {
                (false, false) => Helper::Udiv32,
                (false, true) => Helper::Urem32,
                (true, false) => Helper::Sdiv32,
                (true, true) => Helper::Srem32,
            };
            self.helpers.insert(helper);
            self.operand(a)?;
            self.code.emit(&[0x52, 0x50]); // push a_hi; push a_lo
            self.operand(b)?;
            self.code.emit(&[0x52, 0x50]); // push b_hi; push b_lo
            self.code.far_call(helper.symbol());
            self.code.arithmetic_word(0xc4, 8); // add sp, 8
            return self.store_reg_to_place(p);
        }

        // 32-bit shifts (fast path for constant shift count; general path handles 1/2/4/8B RHS!)
        if matches!(
            op,
            BinOp::Shl | BinOp::ShlUnchecked | BinOp::Shr | BinOp::ShrUnchecked
        ) {
            if let Operand::Constant(c) = b
                && let Some(s) = c.const_.try_eval_scalar_int(self.tcx, env)
            {
                self.operand(a)?;
                let cnt = (s.to_bits_unchecked() as u8) & 31;
                self.emit_shift32_const(
                    matches!(op, BinOp::Shl | BinOp::ShlUnchecked),
                    signed,
                    cnt,
                );
                return self.store_reg_to_place(p);
            }
            self.operand(a)?;
            self.load_count(b, 4, false)?;
            let start = self.code.bytes.len();
            let kind = crate::integer::Shift32::new(
                matches!(op, BinOp::Shl | BinOp::ShlUnchecked),
                signed,
            );
            kind.variable(self.code, self.tune.speed);
            self.register_span(start, if self.tune.speed { 0b1111 } else { 0b0111 });
            return self.store_reg_to_place(p);
        }

        // Fast path 2: 32-bit Add/Sub/Bitwise directly against Const or simple [BP+disp] (zero push/pop!)
        if matches!(
            op,
            BinOp::Add
                | BinOp::AddUnchecked
                | BinOp::Sub
                | BinOp::SubUnchecked
                | BinOp::BitAnd
                | BinOp::BitOr
                | BinOp::BitXor
        ) {
            if let Operand::Constant(c) = b
                && let Some(s) = c.const_.try_eval_scalar_int(self.tcx, env)
            {
                let v = s.to_bits_unchecked() as u32;
                let lo = v as u16;
                let hi = (v >> 16) as u16;
                self.operand(a)?;
                match op {
                    BinOp::Add | BinOp::AddUnchecked | BinOp::Sub | BinOp::SubUnchecked => {
                        let sub = matches!(op, BinOp::Sub | BinOp::SubUnchecked);
                        if lo != 0 {
                            self.code.emit(&[if sub { 0x2d } else { 0x05 }]);
                            self.code.word(lo);
                            self.code.arithmetic_word(if sub { 0xda } else { 0xd2 }, hi);
                        } else if hi != 0 {
                            self.code.arithmetic_word(if sub { 0xea } else { 0xc2 }, hi);
                        }
                    }
                    BinOp::BitAnd => {
                        if lo == 0 {
                            self.code.emit(&[0x31, 0xc0]);
                        } else if lo != 0xffff {
                            self.code.emit(&[0x25]);
                            self.code.word(lo);
                        }
                        if hi == 0 {
                            self.code.emit(&[0x31, 0xd2]);
                        } else if hi != 0xffff {
                            self.code.arithmetic_word(0xe2, hi);
                        }
                    }
                    BinOp::BitOr => {
                        if lo != 0 {
                            self.code.emit(&[0x0d]);
                            self.code.word(lo);
                        }
                        if hi != 0 {
                            self.code.arithmetic_word(0xca, hi);
                        }
                    }
                    BinOp::BitXor => {
                        if lo != 0 {
                            self.code.emit(&[0x35]);
                            self.code.word(lo);
                        }
                        if hi != 0 {
                            self.code.arithmetic_word(0xf2, hi);
                        }
                    }
                    _ => unreachable!(),
                }
                return self.store_reg_to_place(p);
            }
            if let Operand::Copy(bp) | Operand::Move(bp) = b
                && is_simple_bp_place(&self.slots, *bp)
            {
                let (off, _) = address(self.tcx, self.body, &self.slots, *bp)?;
                self.operand(a)?;
                match op {
                    BinOp::Add | BinOp::AddUnchecked => {
                        self.code.bp_operand(0x03, 0, off);
                        self.code.bp_operand(0x13, 2, off + 2);
                    }
                    BinOp::Sub | BinOp::SubUnchecked => {
                        self.code.bp_operand(0x2b, 0, off);
                        self.code.bp_operand(0x1b, 2, off + 2);
                    }
                    BinOp::BitAnd => {
                        self.code.bp_operand(0x23, 0, off);
                        self.code.bp_operand(0x23, 2, off + 2);
                    }
                    BinOp::BitOr => {
                        self.code.bp_operand(0x0b, 0, off);
                        self.code.bp_operand(0x0b, 2, off + 2);
                    }
                    BinOp::BitXor => {
                        self.code.bp_operand(0x33, 0, off);
                        self.code.bp_operand(0x33, 2, off + 2);
                    }
                    _ => unreachable!(),
                }
                return self.store_reg_to_place(p);
            }
        }

        // Fast path 3: 32-bit Eq/Ne against 0 -> single `or ax, dx`!
        if matches!(op, BinOp::Eq | BinOp::Ne)
            && let Operand::Constant(c) = b
            && c.const_
                .try_eval_scalar_int(self.tcx, env)
                .map(|s| s.to_bits_unchecked())
                == Some(0)
        {
            self.operand(a)?;
            self.code.emit(&[0x09, 0xd0]); // or ax, dx
            self.emit_cc_to_bool(if op == BinOp::Eq { 4 } else { 5 });
            return self.store_reg_to_place(p);
        }

        // DX:AX = a, CX:BX = b. Read a simple RHS directly into the
        // scratch pair. Preserve the LHS only for a complex address.
        self.operand(a)?;
        if let Operand::Copy(rhs) | Operand::Move(rhs) = b
            && is_simple_bp_place(&self.slots, *rhs)
        {
            let (off, _) = address(self.tcx, self.body, &self.slots, *rhs)?;
            self.code.bp_operand(0x8b, 3, off);
            self.code.bp_operand(0x8b, 1, off + 2);
        } else if let Operand::Constant(c) = b
            && let Some(s) = c.const_.try_eval_scalar_int(self.tcx, env)
        {
            let v = s.to_bits_unchecked() as u32;
            self.code.emit(&[0xbb]);
            self.code.word(v as u16);
            self.code.emit(&[0xb9]);
            self.code.word((v >> 16) as u16);
        } else {
            self.code.emit(&[0x52, 0x50]); // push a_hi; push a_lo
            self.operand(b)?;
            self.code.emit(&[0x89, 0xd1, 0x89, 0xc3, 0x58, 0x5a]); // mov cx,dx; mov bx,ax; pop ax; pop dx
        }
        match op {
            BinOp::BitAnd => self.code.emit(&[0x21, 0xd8, 0x21, 0xca]),
            BinOp::BitOr => self.code.emit(&[0x09, 0xd8, 0x09, 0xca]),
            BinOp::BitXor => self.code.emit(&[0x31, 0xd8, 0x31, 0xca]),
            BinOp::Add | BinOp::AddUnchecked => self.code.emit(&[0x01, 0xd8, 0x11, 0xca]),
            BinOp::Sub | BinOp::SubUnchecked => self.code.emit(&[0x29, 0xd8, 0x19, 0xca]),
            BinOp::Mul | BinOp::MulUnchecked => self.code.emit(crate::integer::MUL32),
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Ge | BinOp::Gt => {
                // Wide pointers `(AX = data, DX = meta)` order lexicographically by `(data, meta)`,
                // whereas 32-bit integers `(DX = hi, AX = lo)` order by `(hi, lo)`.
                let is_wide_ptr = aty.is_any_ptr();
                let (cmp_first, cmp_second): ([u8; 2], [u8; 2]) = if is_wide_ptr {
                    ([0x39, 0xd8], [0x39, 0xca]) // cmp ax, bx; then cmp dx, cx
                } else {
                    ([0x39, 0xca], [0x39, 0xd8]) // cmp dx, cx; then cmp ax, bx
                };
                let yes = self.fresh_label("cmp32_y");
                let no = self.fresh_label("cmp32_n");
                let done = self.fresh_label("cmp32_d");
                let lower = if signed && !is_wide_ptr { 0x7c } else { 0x72 };
                let higher = if signed && !is_wide_ptr { 0x7f } else { 0x77 };
                self.code.emit(&cmp_first);
                match op {
                    BinOp::Eq => self.emit_branch(0x75, &no),
                    BinOp::Ne => self.emit_branch(0x75, &yes),
                    BinOp::Lt | BinOp::Le => {
                        self.emit_branch(lower, &yes);
                        self.emit_branch(higher, &no);
                    }
                    _ => {
                        self.emit_branch(higher, &yes);
                        self.emit_branch(lower, &no);
                    }
                }
                self.code.emit(&cmp_second);
                self.emit_branch(
                    match op {
                        BinOp::Eq => 0x74,
                        BinOp::Ne => 0x75,
                        BinOp::Lt => 0x72,
                        BinOp::Le => 0x76,
                        BinOp::Gt => 0x77,
                        _ => 0x73,
                    },
                    &yes,
                );
                self.emit_label(&no);
                self.code.emit(&[0x31, 0xc0]);
                self.emit_jmp(&done);
                self.emit_label(&yes);
                self.code.emit(&[0xb8, 1, 0]);
                self.emit_label(&done);
            }
            BinOp::Cmp => {
                let is_wide_ptr = aty.is_any_ptr();
                let (cmp_first, cmp_second): ([u8; 2], [u8; 2]) = if is_wide_ptr {
                    ([0x39, 0xd8], [0x39, 0xca])
                } else {
                    ([0x39, 0xca], [0x39, 0xd8])
                };
                let l_lt = self.fresh_label("cmp32_lt");
                let l_gt = self.fresh_label("cmp32_gt");
                let l_done = self.fresh_label("cmp32_done");
                let lower = if signed && !is_wide_ptr { 0x7c } else { 0x72 };
                let higher = if signed && !is_wide_ptr { 0x7f } else { 0x77 };
                self.code.emit(&cmp_first);
                self.emit_branch(lower, &l_lt);
                self.emit_branch(higher, &l_gt);
                self.code.emit(&cmp_second);
                self.emit_branch(0x72, &l_lt);
                self.emit_branch(0x77, &l_gt);
                self.code.emit(&[0x31, 0xc0]); // Equal = 0
                self.emit_jmp(&l_done);
                self.emit_label(&l_lt);
                self.code.emit(&[0xb8, 0xff, 0]); // Less = -1i8
                self.emit_jmp(&l_done);
                self.emit_label(&l_gt);
                self.code.emit(&[0xb8, 1, 0]); // Greater = 1
                self.emit_label(&l_done);
            }
            _ => return Err(format!("unsupported 32-bit operation {op:?}")),
        }
        self.store_reg_to_place(p)
    }

    /// A read-only wide input may already be in the required form. If
    /// its address is indirect, snapshot it before evaluating other inputs.
    pub(crate) fn wide_input(
        &mut self,
        op: &Operand<'tcx>,
        scratch: i16,
        nwords: i16,
    ) -> Result<i16, String> {
        if let Operand::Copy(p) | Operand::Move(p) = op
            && is_simple_bp_place(&self.slots, *p)
        {
            return Ok(address(self.tcx, self.body, &self.slots, *p)?.0);
        }
        self.eval_wide_to_bp(op, scratch, nwords)?;
        Ok(scratch)
    }

    fn wide_value(
        &mut self,
        op: &Operand<'tcx>,
        scratch: Option<i16>,
        nwords: i16,
    ) -> Result<crate::wide::Value, String> {
        use crate::wide::Value;
        if let Operand::Constant(c) = op
            && let Some(s) = c
                .const_
                .try_eval_scalar_int(self.tcx, ty::TypingEnv::fully_monomorphized())
        {
            return Ok(Value::Imm(s.to_bits_unchecked()));
        }
        if let Operand::Copy(p) | Operand::Move(p) = op
            && is_simple_bp_place(&self.slots, *p)
        {
            return Ok(Value::Frame(
                address(self.tcx, self.body, &self.slots, *p)?.0,
            ));
        }
        let at = scratch.ok_or("missing indirect wide operand scratch")?;
        self.eval_wide_to_bp(op, at, nwords)?;
        Ok(Value::Frame(at))
    }

    /// Compute directly into the requested frame range when source
    /// lifetimes allow it. Return the actual location and keep OF/CF
    /// available to the caller for saturating and checked arithmetic.
    pub(crate) fn wide_alu(
        &mut self,
        target: Option<i16>,
        op: crate::wide::Op,
        a: &Operand<'tcx>,
        b: &Operand<'tcx>,
        nwords: i16,
    ) -> Result<i16, String> {
        let lhs = self.wide_value(a, self.slots.scratch_a, nwords)?;
        let rhs = self.wide_value(b, self.slots.scratch_b, nwords)?;
        let wide = crate::wide::Wide::new(nwords, self.cpu);
        let dst = target
            .filter(|&d| wide.safe_destination(d, lhs, rhs))
            .or(self.slots.scratch_a)
            .ok_or("missing aliased wide destination scratch")?;
        wide.binary(self.code, op, dst, lhs, rhs);
        Ok(dst)
    }

    fn push_wide_args(
        &mut self,
        a: &Operand<'tcx>,
        b: &Operand<'tcx>,
        sa: i16,
        sb: i16,
        nwords: i16,
    ) -> Result<(), String> {
        let lhs = self.wide_input(a, sa, nwords)?;
        let rhs = self.wide_input(b, sb, nwords)?;
        let wide = crate::wide::Wide::new(nwords, self.cpu);
        wide.push(self.code, lhs);
        wide.push(self.code, rhs);
        Ok(())
    }

    fn emit_scale(
        &mut self,
        p: Place<'tcx>,
        operand: &Operand<'tcx>,
        selected: crate::opt::Scaled,
    ) -> Result<(), String> {
        use crate::opt::ScaleOutput;
        let plan = selected.plan;
        let nwords = (layout(self.tcx, operand.ty(self.body, self.tcx))?
            .size
            .bytes()
            / 2) as i16;
        let sa = self.slots.scratch_a.ok_or("missing scale input slot")?;
        let sb = self.slots.scratch_b.ok_or("missing scale output slot")?;
        let mut src = self.wide_input(operand, sa, nwords)?;
        let target = if selected.output != ScaleOutput::Integer {
            // Selection restricts this form to a plain, word-aligned tuple local.
            let (base, tuple) = address(self.tcx, self.body, &self.slots, p)?;
            if selected.output != ScaleOutput::ValueOnly {
                let flag = base + tuple.fields.offset(1).bytes() as i16;
                if selected.output == ScaleOutput::Pair
                    && (flag.wrapping_sub(src) as u16) < (2 * nwords) as u16
                {
                    // A dying input can share storage with the returned pair.
                    self.copy_words(MemBase::Bp(src), MemBase::Bp(sa), nwords, 0);
                    src = sa;
                }
                plan.emit_div_flag(self.code, flag, src);
                if selected.output == ScaleOutput::FlagOnly {
                    return Ok(());
                }
            }
            Some(base + tuple.fields.offset(0).bytes() as i16)
        } else if is_simple_bp_place(&self.slots, p) {
            Some(address(self.tcx, self.body, &self.slots, p)?.0)
        } else {
            None
        };
        let dst = target.filter(|&d| plan.can_store(d, src)).unwrap_or(sb);
        if plan.looped() {
            // The fixed back edge includes memory reads and stores.
            // Preserve the entire sequence across peephole passes.
            self.flush_peephole();
        }
        plan.emit(self.code, dst, src);
        if plan.looped() {
            self.peep_start = self.code.bytes.len();
        }
        if let Some(at) = target {
            if at != dst {
                self.copy_words(MemBase::Bp(dst), MemBase::Bp(at), nwords, 0);
            }
        } else {
            self.copy_bp_wide_to_place(dst, p, nwords)?;
        }
        Ok(())
    }

    fn emit_binop_wide(
        &mut self,
        p: Place<'tcx>,
        op: BinOp,
        a: &Operand<'tcx>,
        b: &Operand<'tcx>,
        aty: Ty<'tcx>,
        nwords: i16,
    ) -> Result<(), String> {
        let signed = is_signed(aty);
        if let Some(operation) = crate::layout::wide_alu(op) {
            let target = if is_simple_bp_place(&self.slots, p) {
                Some(address(self.tcx, self.body, &self.slots, p)?.0)
            } else {
                None
            };
            let result = self.wide_alu(target, operation, a, b, nwords)?;
            if target != Some(result) {
                self.copy_bp_wide_to_place(result, p, nwords)?;
            }
            return Ok(());
        }

        if self.tune.peephole_rounds != 0
            && let Some(test) = crate::layout::wide_relation(op)
        {
            let lhs = self.wide_value(a, self.slots.scratch_a, nwords)?;
            let rhs = self.wide_value(b, self.slots.scratch_b, nwords)?;
            let code = crate::compare::emit(
                test,
                signed,
                2 * nwords,
                self.cpu,
                self.tune.min_size,
                lhs,
                rhs,
            )?;
            self.flush_peephole();
            self.code.emit(&code);
            self.peep_start = self.code.bytes.len();
            // Every path defines the zero-extended byte result.
            if p.local == RETURN_PLACE && self.slots.direct_result == Some(1) {
                return Ok(());
            }
            return self.store_reg_to_place(p);
        }
        let sa = self
            .slots
            .scratch_a
            .ok_or("missing scratch_a for wide op")?;
        let sb = self
            .slots
            .scratch_b
            .ok_or("missing scratch_b for wide op")?;

        // Shifts have an arbitrary integer RHS width!
        if (nwords == 4 || nwords == 8)
            && matches!(
                op,
                BinOp::Shl | BinOp::ShlUnchecked | BinOp::Shr | BinOp::ShrUnchecked
            )
        {
            let helper = match (
                nwords == 8,
                matches!(op, BinOp::Shl | BinOp::ShlUnchecked),
                signed,
            ) {
                (false, true, _) => Helper::Shl64,
                (false, false, true) => Helper::Sar64,
                (false, false, false) => Helper::Shr64,
                (true, true, _) => Helper::Shl128,
                (true, false, true) => Helper::Sar128,
                (true, false, false) => Helper::Shr128,
            };
            use crate::wide::{Shift, Value, Wide};
            let wide = Wide::new(nwords, self.cpu);
            let src = self.wide_input(a, sa, nwords)?;
            if let Operand::Constant(c) = b
                && let Some(s) = c
                    .const_
                    .try_eval_scalar_int(self.tcx, ty::TypingEnv::fully_monomorphized())
            {
                let n = s.to_bits_unchecked() as u8 & (nwords * 16 - 1) as u8;
                let shift = match helper {
                    Helper::Shl64 | Helper::Shl128 => Shift::Left,
                    Helper::Shr64 | Helper::Shr128 => Shift::Logical,
                    _ => Shift::Arithmetic,
                };
                let target = if is_simple_bp_place(&self.slots, p) {
                    Some(address(self.tcx, self.body, &self.slots, p)?.0)
                } else {
                    None
                };
                let dst = target
                    .filter(|&d| wide.safe_destination(d, Value::Frame(src), Value::Imm(0)))
                    .unwrap_or(sb);
                // Only straight-line, relocation-free templates are speculative.
                // At size levels charge the pushes, arguments, call and cleanup.
                let start = self.code.bytes.len();
                let available = wide.fixed_shift(self.code, dst, src, shift, n);
                let lanes = if self.cpu == 386 { nwords / 2 } else { nwords };
                let allowance = 16 + lanes as usize * if self.cpu == 386 { 4 } else { 3 };
                if available
                    && (self.tune.speed
                        || (target == Some(dst) && self.code.bytes.len() - start <= allowance))
                {
                    if target != Some(dst) {
                        self.copy_bp_wide_to_place(dst, p, nwords)?;
                    }
                    return Ok(());
                }
                self.code.bytes.truncate(start);
            }
            self.helpers.insert(helper);
            wide.push(self.code, src);
            let b_width = layout(self.tcx, b.ty(self.body, self.tcx))?.size.bytes();
            if b_width >= 8 {
                self.eval_wide_to_bp(b, sb, (b_width / 2) as i16)?;
                self.code.bp_operand(0xff, 6, sb);
            } else {
                self.operand(b)?;
                self.code.emit(&[0x50]);
            }
            self.addr(p)?;
            self.code.emit(&[0x53]);
            self.code.far_call(helper.symbol());
            self.code.arithmetic_word(0xc4, (nwords * 2 + 4) as u16);
            return Ok(());
        }

        // Helper-backed 64-bit & 128-bit Mul / Div / Rem
        if (nwords == 4 || nwords == 8)
            && matches!(
                op,
                BinOp::Mul | BinOp::MulUnchecked | BinOp::Div | BinOp::Rem
            )
        {
            let helper = match (nwords == 8, op, signed) {
                (false, BinOp::Mul | BinOp::MulUnchecked, _) => Helper::Mul64,
                (false, BinOp::Div, true) => Helper::Sdiv64,
                (false, BinOp::Div, false) => Helper::Udiv64,
                (false, BinOp::Rem, true) => Helper::Srem64,
                (false, BinOp::Rem, false) => Helper::Urem64,
                (true, BinOp::Mul | BinOp::MulUnchecked, _) => Helper::Mul128,
                (true, BinOp::Div, true) => Helper::Sdiv128,
                (true, BinOp::Div, false) => Helper::Udiv128,
                (true, BinOp::Rem, true) => Helper::Srem128,
                (true, BinOp::Rem, false) => Helper::Urem128,
                _ => unreachable!(),
            };
            self.helpers.insert(helper);
            self.push_wide_args(a, b, sa, sb, nwords)?;
            self.addr(p)?;
            self.code.emit(&[0x53]);
            self.code.far_call(helper.symbol());
            self.code.arithmetic_word(0xc4, (nwords * 4 + 2) as u16);
            return Ok(());
        }

        let sa = self.wide_input(a, sa, nwords)?;
        let sb = self.wide_input(b, sb, nwords)?;
        match op {
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge => {
                let yes = self.fresh_label("cw_y");
                let no = self.fresh_label("cw_n");
                let done = self.fresh_label("cw_d");
                for k in (0..nwords).rev() {
                    self.code.bp_operand(0x8b, 0, sa + k * 2);
                    self.code.bp_operand(0x3b, 0, sb + k * 2);
                    let is_top = k == nwords - 1;
                    let is_bot = k == 0;
                    let lt = if is_top && signed { 0x7c } else { 0x72 };
                    let gt = if is_top && signed { 0x7f } else { 0x77 };
                    match op {
                        BinOp::Eq => {
                            if is_bot {
                                self.emit_branch(0x74, &yes);
                            } else {
                                self.emit_branch(0x75, &no);
                            }
                        }
                        BinOp::Ne => self.emit_branch(0x75, &yes),
                        BinOp::Lt => {
                            self.emit_branch(lt, &yes);
                            if !is_bot {
                                self.emit_branch(gt, &no);
                            }
                        }
                        BinOp::Le => {
                            self.emit_branch(lt, &yes);
                            self.emit_branch(gt, &no);
                            if is_bot {
                                self.emit_jmp(&yes);
                            }
                        }
                        BinOp::Gt => {
                            self.emit_branch(gt, &yes);
                            if !is_bot {
                                self.emit_branch(lt, &no);
                            }
                        }
                        BinOp::Ge => {
                            self.emit_branch(gt, &yes);
                            self.emit_branch(lt, &no);
                            if is_bot {
                                self.emit_jmp(&yes);
                            }
                        }
                        _ => unreachable!(),
                    }
                }
                self.emit_label(&no);
                self.code.emit(&[0x31, 0xc0]);
                self.emit_jmp(&done);
                self.emit_label(&yes);
                self.code.emit(&[0xb8, 1, 0]);
                self.emit_label(&done);
                self.store_reg_to_place(p)
            }
            BinOp::Cmp => {
                let l_lt = self.fresh_label("cw_lt");
                let l_gt = self.fresh_label("cw_gt");
                let l_done = self.fresh_label("cw_done");
                for k in (0..nwords).rev() {
                    self.code.bp_operand(0x8b, 0, sa + k * 2);
                    self.code.bp_operand(0x3b, 0, sb + k * 2);
                    let lt = if k == nwords - 1 && signed {
                        0x7c
                    } else {
                        0x72
                    };
                    let gt = if k == nwords - 1 && signed {
                        0x7f
                    } else {
                        0x77
                    };
                    self.emit_branch(lt, &l_lt);
                    self.emit_branch(gt, &l_gt);
                }
                self.code.emit(&[0x31, 0xc0]);
                self.emit_jmp(&l_done);
                self.emit_label(&l_lt);
                self.code.emit(&[0xb8, 0xff, 0]);
                self.emit_jmp(&l_done);
                self.emit_label(&l_gt);
                self.code.emit(&[0xb8, 1, 0]);
                self.emit_label(&l_done);
                self.store_reg_to_place(p)
            }
            _ => Err(format!("unsupported {}-bit operation {op:?}", nwords * 16)),
        }
    }

    /// Reduce only already-evaluated operands. A fallback never relies on a
    /// discarded read: identities are unconditional and only digit operations
    /// can decline here. Their full input lifetimes are retained by the planner.
    fn try_reduction(
        &mut self,
        p: Place<'tcx>,
        a: &Operand<'tcx>,
        b: &Operand<'tcx>,
        plan: crate::narrow::Reduction,
    ) -> Result<bool, String> {
        use crate::narrow::Reduction;
        let digits = match plan {
            Reduction::Zero => {
                self.assign_bits(p, 0)?;
                return Ok(true);
            }
            Reduction::Dividend => {
                self.copy_operand_to_place(a, p)?;
                return Ok(true);
            }
            Reduction::Digits(digits) => digits,
        };
        let slot = |v: &Operand<'tcx>| -> Option<i16> {
            let (Operand::Copy(s) | Operand::Move(s)) = v else {
                return None;
            };
            if !is_simple_bp_place(&self.slots, *s) {
                return None;
            }
            Some(address(self.tcx, self.body, &self.slots, *s).ok()?.0)
        };
        let (Some(x), Some(y)) = (slot(a), slot(b)) else {
            return Ok(false);
        };
        let (src, digit) = if digits.swap() { (y, x) } else { (x, y) };
        let target = if digits.bytes() == 4 {
            None
        } else if is_simple_bp_place(&self.slots, p) {
            Some(address(self.tcx, self.body, &self.slots, p)?.0)
        } else {
            return Ok(false);
        };
        let Some(template) = digits.template(src, digit, target, self.tune.speed) else {
            return Ok(false);
        };
        if !self.tune.speed
            && let Some(dst) = target
        {
            // Compare with the actual BP displacements in both operand pushes
            // and the result LEA. PUSH BX, far CALL and ADD SP,imm8 cost 9.
            let wide = crate::wide::Wide::new(digits.bytes() / 2, self.cpu);
            let mut call = rust16::machine::Segment::default();
            wide.push(&mut call, src);
            wide.push(&mut call, digit);
            call.bp_operand(0x8d, 3, dst);
            if template.bytes.len() > call.bytes.len() + 9 {
                return Ok(false);
            }
        }
        if template.looped {
            self.flush_peephole();
        }
        self.code.emit(&template.bytes);
        if template.looped {
            self.peep_start = self.code.bytes.len();
        }
        if target.is_none() {
            self.store_reg_to_place(p)?;
        }
        Ok(true)
    }

    /// Multiplying two values extended from words needs only one full-width
    /// word multiply on a 16-bit CPU. Read the already evaluated cast locals:
    /// going back to their sources could reread mutated memory or a new value.
    fn try_word_product(
        &mut self,
        plan: &crate::opt::CfgPlan,
        p: Place<'tcx>,
        op: BinOp,
        a: &Operand<'tcx>,
        b: &Operand<'tcx>,
    ) -> Result<bool, String> {
        if self.cpu >= 386 || self.tune.peephole_rounds == 0 {
            return Ok(false);
        }
        let extended = |operand: &Operand<'tcx>| -> Option<(Place<'tcx>, bool)> {
            let (Operand::Copy(place) | Operand::Move(place)) = operand else {
                return None;
            };
            if !place.projection.is_empty() || !is_simple_bp_place(&self.slots, *place) {
                return None;
            }
            let root = plan.copy_alias[place.local.as_usize()].unwrap_or(place.local);
            Some((*place, plan.extended_word[root.as_usize()]?))
        };
        let (Some((left, signed)), Some((right, rhs_signed))) = (extended(a), extended(b)) else {
            return Ok(false);
        };
        let checked = op == BinOp::MulWithOverflow;
        if signed != rhs_signed
            || (checked
                && (signed != is_signed(a.ty(self.body, self.tcx))
                    || !is_simple_bp_place(&self.slots, p)))
        {
            return Ok(false);
        }
        let lhs = address(self.tcx, self.body, &self.slots, left)?.0;
        let rhs = address(self.tcx, self.body, &self.slots, right)?.0;
        crate::integer::word_product(self.code, lhs, rhs, signed);
        if checked {
            // i16*i16 always fits i32, and u16*u16 fits u32. Crossing
            // signedness here could hide a real checked overflow.
            let (base, tuple) = address(self.tcx, self.body, &self.slots, p)?;
            let value = base + tuple.fields.offset(0).bytes() as i16;
            let flag = base + tuple.fields.offset(1).bytes() as i16;
            transfer(self.code, value, 4, true)?;
            self.code.bp_operand(0xc6, 0, flag);
            self.code.emit(&[0]);
        } else {
            self.store_reg_to_place(p)?;
        }
        Ok(true)
    }

    /// Load the first operand and describe an immediate, frame or
    /// register RHS. Both checked and saturating arithmetic consume
    /// exactly the same hardware flags.
    pub(crate) fn scalar_operands(
        &mut self,
        a: &Operand<'tcx>,
        b: &Operand<'tcx>,
        width: u64,
    ) -> Result<crate::integer::CheckedRhs, String> {
        use crate::integer::CheckedRhs;
        let env = ty::TypingEnv::fully_monomorphized();
        self.operand(a)?;
        let rhs = if let Operand::Constant(c) = b
            && let Some(s) = c.const_.try_eval_scalar_int(self.tcx, env)
        {
            CheckedRhs::Imm(s.to_bits_unchecked() as u32)
        } else if let Operand::Copy(rhs) | Operand::Move(rhs) = b
            && is_simple_bp_place(&self.slots, *rhs)
        {
            CheckedRhs::Frame(address(self.tcx, self.body, &self.slots, *rhs)?.0)
        } else if width <= 2 {
            let reg = match b {
                Operand::Copy(rhs) | Operand::Move(rhs) if width == 2 => self.reg_place(*rhs),
                _ => None,
            };
            if let Some(r) = reg {
                CheckedRhs::Register(r)
            } else {
                self.code.emit(&[0x50]);
                self.operand(b)?;
                self.code.emit(&[0x89, 0xc1, 0x58]); // mov cx,ax; pop ax
                CheckedRhs::Register(1)
            }
        } else if let Operand::Copy(rhs) | Operand::Move(rhs) = b
            && let Some(r) = self.reg32_place(*rhs)
        {
            self.code.emit(&[0x66, 0x50 | r, 0x5b, 0x59]); // push esi/edi; pop bx; pop cx
            CheckedRhs::Pair
        } else {
            self.code.emit(&[0x52, 0x50]);
            self.operand(b)?;
            self.code.emit(&[0x89, 0xd1, 0x89, 0xc3, 0x58, 0x5a]);
            CheckedRhs::Pair
        };
        Ok(rhs)
    }

    /// Fast path for a checked scalar operation with an ordinary frame
    /// destination. Keep the hardware condition live until the assertion,
    /// or materialize the boolean when the pair escapes to ordinary MIR.
    fn checked_scalar(
        &mut self,
        p: Place<'tcx>,
        op: BinOp,
        a: &Operand<'tcx>,
        b: &Operand<'tcx>,
        asserted: Option<bool>,
    ) -> Result<Option<u8>, String> {
        use BinOp::*;
        if !is_simple_bp_place(&self.slots, p) {
            return Ok(None);
        }
        let aty = a.ty(self.body, self.tcx);
        let width = layout(self.tcx, aty)?.size.bytes();
        let mul = op == MulWithOverflow;
        if !matches!(width, 1 | 2 | 4) || (width == 4 && mul) {
            return Ok(None);
        }
        let signed = is_signed(aty);
        let (offset, tuple) = address(self.tcx, self.body, &self.slots, p)?;
        let value = offset + tuple.fields.offset(0).bytes() as i16;
        let flag = offset + tuple.fields.offset(1).bytes() as i16;
        use crate::integer::CheckedOp;
        let operation = match op {
            AddWithOverflow => CheckedOp::Add,
            SubWithOverflow => CheckedOp::Sub,
            MulWithOverflow => CheckedOp::Mul,
            _ => unreachable!(),
        };
        let rhs = self.scalar_operands(a, b, width)?;
        let cc = crate::integer::checked(self.code, width, signed, operation, rhs);
        // MOV preserves the condition codes, even for two-word results.
        transfer(self.code, value, width, true)?;
        if let Some(expected) = asserted {
            // Only the matching edge can observe the tuple later. Retain
            // its boolean even if other reads exist in successor blocks.
            self.code.bp_operand(0xc6, 0, flag);
            self.code.emit(&[u8::from(expected)]);
        } else {
            self.overflow_to_cl(cc);
            self.code.bp_operand(0x88, 1, flag);
        }
        Ok(Some(cc))
    }

    fn overflow_to_cl(&mut self, cc: u8) {
        let start = self.code.bytes.len();
        self.code
            .emit(crate::integer::overflow_to_cl(cc, self.cpu >= 386));
        if cc == 0 && self.cpu < 386 {
            self.register_span(start, 2); // CX
        }
    }

    fn emit_overflow_binop(
        &mut self,
        p: Place<'tcx>,
        op: BinOp,
        a: &Operand<'tcx>,
        b: &Operand<'tcx>,
    ) -> Result<(), String> {
        let aty = a.ty(self.body, self.tcx);
        let width = layout(self.tcx, aty)?.size.bytes();
        let signed = is_signed(aty);
        let dest_layout = layout(self.tcx, p.ty(self.body, self.tcx).ty)?;
        let off_val = dest_layout.fields.offset(0).bytes() as u16;
        let off_ovf = dest_layout.fields.offset(1).bytes() as u16;
        let wide_scratch = || {
            self.slots
                .scratch_a
                .zip(self.slots.scratch_b)
                .ok_or("missing scratch pair for wide overflow op")
        };

        let ovf_cc = if signed { 0x70 } else { 0x72 }; // JO / JC

        match (width, op) {
            (1, BinOp::AddWithOverflow | BinOp::SubWithOverflow | BinOp::MulWithOverflow) => {
                let l_ovf = self.fresh_label("ovf1_y");
                let l_done = self.fresh_label("ovf1_d");
                self.operand(a)?;
                self.code.emit(&[0x50]);
                self.operand(b)?;
                self.code.emit(&[0x89, 0xc1, 0x58]); // cl = b, al = a
                match op {
                    BinOp::AddWithOverflow => self.code.emit(&[0x00, 0xc8]), // add al, cl
                    BinOp::SubWithOverflow => self.code.emit(&[0x28, 0xc8]), // sub al, cl
                    BinOp::MulWithOverflow => {
                        self.code.emit(&[0xf6, if signed { 0xe9 } else { 0xe1 }]); // imul/mul cl
                    }
                    _ => unreachable!(),
                }
                self.emit_branch(
                    if op == BinOp::MulWithOverflow {
                        0x70
                    } else {
                        ovf_cc
                    },
                    &l_ovf,
                );
                self.code.emit(&[0x30, 0xd2]); // xor dl, dl
                self.emit_jmp(&l_done);
                self.emit_label(&l_ovf);
                self.code.emit(&[0xb2, 1]); // mov dl, 1
                self.emit_label(&l_done);
                // Store AL -> [dst + off_val], DL -> [dst + off_ovf]
                let save_dx = self.place_needs_meta_for_indexing(p);
                if save_dx {
                    self.code.emit(&[0x52]); // push dx
                }
                self.addr(p)?;
                if save_dx {
                    self.code.emit(&[0x5a]); // pop dx
                }
                self.code
                    .emit(&[0x88, 0x47, off_val as u8, 0x88, 0x57, off_ovf as u8]);
                Ok(())
            }
            (2, BinOp::AddWithOverflow | BinOp::SubWithOverflow | BinOp::MulWithOverflow) => {
                let l_ovf = self.fresh_label("ovf2_y");
                let l_done = self.fresh_label("ovf2_d");
                self.operand(a)?;
                self.code.emit(&[0x50]);
                self.operand(b)?;
                self.code.emit(&[0x89, 0xc1, 0x58]); // cx = b, ax = a
                match op {
                    BinOp::AddWithOverflow => self.code.emit(&[0x01, 0xc8]),
                    BinOp::SubWithOverflow => self.code.emit(&[0x29, 0xc8]),
                    BinOp::MulWithOverflow => {
                        self.code.emit(&[0xf7, if signed { 0xe9 } else { 0xe1 }]);
                    }
                    _ => unreachable!(),
                }
                self.emit_branch(
                    if op == BinOp::MulWithOverflow {
                        0x70
                    } else {
                        ovf_cc
                    },
                    &l_ovf,
                );
                self.code.emit(&[0x30, 0xd2]);
                self.emit_jmp(&l_done);
                self.emit_label(&l_ovf);
                self.code.emit(&[0xb2, 1]);
                self.emit_label(&l_done);
                let save_dx = self.place_needs_meta_for_indexing(p);
                if save_dx {
                    self.code.emit(&[0x52]); // push dx
                }
                self.addr(p)?;
                if save_dx {
                    self.code.emit(&[0x5a]); // pop dx
                }
                self.code
                    .emit(&[0x89, 0x47, off_val as u8, 0x88, 0x57, off_ovf as u8]);
                Ok(())
            }
            (4, BinOp::AddWithOverflow | BinOp::SubWithOverflow) => {
                let l_ovf = self.fresh_label("ovf4_y");
                let l_done = self.fresh_label("ovf4_d");
                self.operand(a)?;
                self.code.emit(&[0x52, 0x50]);
                self.operand(b)?;
                self.code.emit(&[0x89, 0xd1, 0x89, 0xc3, 0x58, 0x5a]); // DX:AX = a, CX:BX = b
                if op == BinOp::AddWithOverflow {
                    self.code.emit(&[0x01, 0xd8, 0x11, 0xca]); // add ax, bx; adc dx, cx
                } else {
                    self.code.emit(&[0x29, 0xd8, 0x19, 0xca]); // sub ax, bx; sbb dx, cx
                }
                self.emit_branch(ovf_cc, &l_ovf);
                self.code.emit(&[0x30, 0xc9]); // xor cl, cl
                self.emit_jmp(&l_done);
                self.emit_label(&l_ovf);
                self.code.emit(&[0xb1, 1]); // mov cl, 1
                self.emit_label(&l_done);
                self.code.emit(&[0x51]); // push cx (overflow bool)
                let save_dx = self.place_needs_meta_for_indexing(p);
                if save_dx {
                    self.code.emit(&[0x52]); // push dx
                }
                self.addr(p)?;
                if save_dx {
                    self.code.emit(&[0x5a]); // pop dx
                }
                self.code.emit(&[
                    0x89,
                    0x47,
                    off_val as u8,
                    0x89,
                    0x57,
                    (off_val + 2) as u8,
                    0x59,
                    0x88,
                    0x4f,
                    off_ovf as u8,
                ]);
                Ok(())
            }
            (4, BinOp::MulWithOverflow) => {
                let helper = if signed {
                    Helper::SmulOvf32
                } else {
                    Helper::UmulOvf32
                };
                self.helpers.insert(helper);
                self.operand(a)?;
                self.code.emit(&[0x52, 0x50]); // push a
                self.operand(b)?;
                self.code.emit(&[0x52, 0x50]); // push b
                self.addr(p)?;
                if off_val != 0 {
                    self.code.arithmetic_word(0xc3, off_val);
                }
                self.code.emit(&[0x53]); // push dst_val_ptr
                self.code.far_call(helper.symbol());
                self.code.arithmetic_word(0xc4, 10); // pop dst_val_ptr + b + a
                self.code.emit(&[0x50]); // push ax (overflow bool)
                self.addr(p)?;
                self.code.emit(&[0x58, 0x88, 0x47, off_ovf as u8]); // pop ax; mov [bx+off_ovf], al
                Ok(())
            }
            (8 | 16, BinOp::AddWithOverflow | BinOp::SubWithOverflow) => {
                let nw = (width / 2) as i16;
                let operation = if op == BinOp::AddWithOverflow {
                    crate::wide::Op::Add
                } else {
                    crate::wide::Op::Sub
                };
                let base = if is_simple_bp_place(&self.slots, p) {
                    Some(address(self.tcx, self.body, &self.slots, p)?.0)
                } else {
                    None
                };
                let target = base.map(|at| at + off_val as i16);
                let result = self.wide_alu(target, operation, a, b, nw)?;
                self.overflow_to_cl(ovf_cc & 0x0f);
                if let Some(at) = base {
                    if target != Some(result) {
                        self.copy_words(
                            MemBase::Bp(result),
                            MemBase::Bp(at + off_val as i16),
                            nw,
                            0,
                        );
                    }
                    self.code.bp_operand(0x88, 1, at + off_ovf as i16);
                } else {
                    self.code.emit(&[0x51]);
                    self.addr(p)?;
                    self.copy_words(MemBase::Bp(result), MemBase::Reg(3, off_val as i16), nw, 0);
                    self.code.emit(&[0x59]);
                    self.emit_mem_op(0x88, 1, MemBase::Reg(3, 0), off_ovf as i16);
                }
                Ok(())
            }
            (8 | 16, BinOp::MulWithOverflow) => {
                let (sa, sb) = wide_scratch()?;
                let nw = (width / 2) as i16;
                let helper = match (nw == 8, signed) {
                    (false, false) => Helper::UmulOvf64,
                    (false, true) => Helper::SmulOvf64,
                    (true, false) => Helper::UmulOvf128,
                    (true, true) => Helper::SmulOvf128,
                };
                self.helpers.insert(helper);
                self.push_wide_args(a, b, sa, sb, nw)?;
                self.addr(p)?;
                if off_val != 0 {
                    self.code.arithmetic_word(0xc3, off_val);
                }
                self.code.emit(&[0x53]); // push dst_val_ptr
                self.code.far_call(helper.symbol());
                self.code.arithmetic_word(0xc4, (nw * 4 + 2) as u16);
                self.code.emit(&[0x50]); // push ax (overflow bool)
                self.addr(p)?;
                self.code.emit(&[0x58, 0x88, 0x47, off_ovf as u8]); // pop ax; mov [bx+off_ovf], al
                Ok(())
            }
            _ => Err(format!("unsupported overflow op {op:?} width {width}")),
        }
    }

    pub fn emit_cast_to_place(
        &mut self,
        p: Place<'tcx>,
        kind: CastKind,
        val: &Operand<'tcx>,
        to: Ty<'tcx>,
    ) -> Result<(), String> {
        let from = val.ty(self.body, self.tcx);
        let src_size = layout(self.tcx, from)?.size.bytes();
        let dst_size = layout(self.tcx, to)?.size.bytes();

        match kind {
            CastKind::IntToInt => {
                let signed = is_signed(from);
                if src_size == dst_size && src_size >= 8 {
                    return self.copy_operand_to_place(val, p);
                }
                if src_size >= 8 && dst_size >= 8 {
                    let sa = self.slots.scratch_a.ok_or("missing scratch_a")?;
                    let src_w = (src_size / 2) as i16;
                    let dst_w = (dst_size / 2) as i16;
                    self.eval_wide_to_bp(val, sa, src_w)?;
                    if dst_w > src_w {
                        if signed {
                            self.code.bp_operand(0x8b, 0, sa + (src_w - 1) * 2);
                            self.code.emit(&[0x99]); // cwd -> DX = sign fill
                            for k in src_w..dst_w {
                                self.code.bp_operand(0x89, 2, sa + k * 2);
                            }
                        } else {
                            for k in src_w..dst_w {
                                self.code.bp_operand(0xc7, 0, sa + k * 2);
                                self.code.word(0);
                            }
                        }
                    }
                    return self.copy_bp_wide_to_place(sa, p, dst_w);
                }
                if src_size >= 8 {
                    let sa = self.slots.scratch_a.ok_or("missing scratch_a")?;
                    self.eval_wide_to_bp(val, sa, (src_size / 2) as i16)?;
                    self.load_reg_from_bp(sa, dst_size)?;
                    return self.store_reg_to_place(p);
                }
                if dst_size >= 8 {
                    let sa = self.slots.scratch_a.ok_or("missing scratch_a")?;
                    let dst_w = (dst_size / 2) as i16;
                    self.operand(val)?;
                    if src_size == 1 && signed {
                        self.code.emit(&[0x98]); // cbw
                    }
                    if src_size <= 2 {
                        if signed {
                            self.code.emit(&[0x99]); // cwd -> DX = sign word
                        } else {
                            self.code.emit(&[0x31, 0xd2]); // xor dx, dx
                        }
                        self.code.bp_operand(0x89, 0, sa); // w0 = ax
                        for k in 1..dst_w {
                            self.code.bp_operand(0x89, 2, sa + k * 2); // w[k] = dx
                        }
                    } else {
                        // src_size == 4 -> dst_size == 8 or 16
                        self.code.bp_operand(0x89, 0, sa);
                        self.code.bp_operand(0x89, 2, sa + 2);
                        if signed {
                            self.code.emit(&[0x89, 0xd0, 0x99]); // mov ax, dx; cwd -> dx = sign
                            for k in 2..dst_w {
                                self.code.bp_operand(0x89, 2, sa + k * 2);
                            }
                        } else {
                            for k in 2..dst_w {
                                self.code.bp_operand(0xc7, 0, sa + k * 2);
                                self.code.word(0);
                            }
                        }
                    }
                    return self.copy_bp_wide_to_place(sa, p, dst_w);
                }
                // src_size <= 4 && dst_size <= 4
                if src_size == dst_size && src_size == 4 {
                    return self.copy_operand_to_place(val, p);
                }
                if self.cpu == 386
                    && src_size == 4
                    && dst_size <= 2
                    && let Operand::Copy(vp) | Operand::Move(vp) = val
                    && let Some(rs) = self.reg32_place(*vp)
                {
                    if dst_size == 2
                        && !(p.local == RETURN_PLACE && self.slots.direct_result.is_some())
                    {
                        if let Some(rd) = self.reg_place(p) {
                            if rd != rs {
                                let bx_ok = self.bx_cache_valid();
                                self.code.emit(&[0x89, 0xc0 | (rs << 3) | rd]); // mov rd, si/di
                                self.keep_bx_cache(bx_ok);
                            }
                            return Ok(());
                        }
                        let (base, _, _) = self.addr_with_meta_base(p, false)?;
                        let bx_ok = self.bx_cache_valid();
                        self.emit_mem_op(0x89, rs, base, 0); // mov [base], si/di (2-3B)
                        self.keep_bx_cache_after_mem_store(bx_ok, base, 2);
                        return Ok(());
                    }
                    let bx_ok = self.bx_cache_valid();
                    self.code.emit(&[0x89, 0xc0 | (rs << 3)]); // mov ax, si/di (2B)
                    self.keep_bx_cache(bx_ok);
                    return self.store_reg_to_place(p);
                }
                if self.cpu == 386
                    && matches!(src_size, 1 | 2)
                    && dst_size == 4
                    && let Operand::Copy(vp) | Operand::Move(vp) = val
                {
                    let sub_op = match (signed, src_size == 2) {
                        (false, false) => 0xb6, // movzx r32, r/m8
                        (false, true) => 0xb7,  // movzx r32, r/m16
                        (true, false) => 0xbe,  // movsx r32, r/m8
                        (true, true) => 0xbf,   // movsx r32, r/m16
                    };
                    let dst_reg32 = self.reg32_place(p);
                    let dst_r = dst_reg32.unwrap_or(0); // EDI/ESI or EAX
                    if src_size == 2
                        && let Some(rs) = self.reg_place(*vp)
                    {
                        let bx_ok = self.bx_cache_valid();
                        self.code
                            .emit(&[0x66, 0x0f, sub_op, 0xc0 | (dst_r << 3) | rs]);
                        self.keep_bx_cache(bx_ok);
                        return if dst_reg32.is_some() {
                            Ok(())
                        } else {
                            self.store_eax_386(p)
                        };
                    }
                    if is_simple_bp_place(&self.slots, *vp) {
                        let (src_at, _) = address(self.tcx, self.body, &self.slots, *vp)?;
                        let bx_ok = self.bx_cache_valid();
                        self.code.emit(&[0x66, 0x0f]);
                        self.code.bp_operand(sub_op, dst_r, src_at);
                        self.keep_bx_cache(bx_ok);
                        return if dst_reg32.is_some() {
                            Ok(())
                        } else {
                            self.store_eax_386(p)
                        };
                    }
                }
                self.operand(val)?;
                if src_size == 1 && dst_size > 1 && signed {
                    self.code.emit(&[0x98]); // cbw
                }
                if src_size <= 2 && dst_size > 2 {
                    if signed {
                        self.code.emit(&[0x99]); // cwd
                    } else {
                        self.code.emit(&[0x31, 0xd2]); // xor dx, dx
                    }
                }
                self.store_reg_to_place(p)
            }
            CastKind::PointerExposeProvenance => {
                // Pointer (2B thin or 4B wide -> low 16-bit data address) to integer (1/2/4/8/16B)
                self.operand(val)?;
                if dst_size >= 8 {
                    let sa = self.slots.scratch_a.ok_or("missing scratch_a")?;
                    let dst_w = (dst_size / 2) as i16;
                    self.code.bp_operand(0x89, 0, sa);
                    for k in 1..dst_w {
                        self.code.bp_operand(0xc7, 0, sa + k * 2);
                        self.code.word(0);
                    }
                    return self.copy_bp_wide_to_place(sa, p, dst_w);
                }
                if dst_size > 2 {
                    self.code.emit(&[0x31, 0xd2]); // xor dx, dx
                }
                self.store_reg_to_place(p)
            }
            CastKind::PointerWithExposedProvenance => {
                // Integer (1/2/4/8/16B) to thin pointer (2B)
                if src_size >= 8 {
                    let sa = self.slots.scratch_a.ok_or("missing scratch_a")?;
                    self.eval_wide_to_bp(val, sa, (src_size / 2) as i16)?;
                    self.code.bp_operand(0x8b, 0, sa);
                } else {
                    self.operand(val)?;
                }
                self.store_reg_to_place(p)
            }
            CastKind::FloatToFloat => {
                if src_size == dst_size {
                    self.copy_operand_to_place(val, p)
                } else if src_size == 4 && dst_size == 8 {
                    self.call_builtin_to_place("__extendsfdf2", &[val], p)
                } else if src_size == 8 && dst_size == 4 {
                    self.call_builtin_to_place("__truncdfsf2", &[val], p)
                } else {
                    Err(format!("unsupported FloatToFloat {from} -> {to}"))
                }
            }
            CastKind::IntToFloat => {
                let signed = is_signed(from);
                let dst_f64 = match dst_size {
                    4 => false,
                    8 => true,
                    _ => return Err(format!("unsupported IntToFloat target {to}")),
                };
                if src_size <= 4 {
                    let builtin = match (signed, dst_f64) {
                        (true, false) => "__floatsisf",
                        (true, true) => "__floatsidf",
                        (false, false) => "__floatunsisf",
                        (false, true) => "__floatunsidf",
                    };
                    let sym = self.resolve_builtin(builtin)?;
                    self.operand(val)?;
                    if src_size == 1 && signed {
                        self.code.emit(&[0x98]); // cbw
                    }
                    if src_size <= 2 {
                        if signed {
                            self.code.emit(&[0x99]); // cwd
                        } else {
                            self.code.emit(&[0x31, 0xd2]); // xor dx, dx
                        }
                    }
                    self.code.emit(&[0x52, 0x50]); // push i32/u32
                    let mut pushed = 4u64;
                    if dst_f64 {
                        self.addr(p)?;
                        self.code.emit(&[0x53]); // push sret ptr
                        pushed += 2;
                    }
                    self.code.far_call(&sym);
                    self.pop_args(pushed);
                    if !dst_f64 {
                        self.store_reg_to_place(p)?;
                    }
                    Ok(())
                } else if src_size == 8 || src_size == 16 {
                    let builtin = match (src_size == 16, signed, dst_f64) {
                        (false, true, false) => "__floatdisf",
                        (false, true, true) => "__floatdidf",
                        (false, false, false) => "__floatundisf",
                        (false, false, true) => "__floatundidf",
                        (true, true, false) => "__floattisf",
                        (true, true, true) => "__floattidf",
                        (true, false, false) => "__floatuntisf",
                        (true, false, true) => "__floatuntidf",
                    };
                    self.call_builtin_to_place(builtin, &[val], p)
                } else {
                    Err(format!("unsupported IntToFloat source {from}"))
                }
            }
            CastKind::FloatToInt => {
                let signed = is_signed(to);
                let src_f64 = match src_size {
                    4 => false,
                    8 => true,
                    _ => return Err(format!("unsupported FloatToInt source {from}")),
                };
                if dst_size >= 4 {
                    let builtin = match (dst_size, signed, src_f64) {
                        (4, true, false) => "__fixsfsi",
                        (4, true, true) => "__fixdfsi",
                        (4, false, false) => "__fixunssfsi",
                        (4, false, true) => "__fixunsdfsi",
                        (8, true, false) => "__fixsfdi",
                        (8, true, true) => "__fixdfdi",
                        (8, false, false) => "__fixunssfdi",
                        (8, false, true) => "__fixunsdfdi",
                        (16, true, false) => "__fixsfti",
                        (16, true, true) => "__fixdfti",
                        (16, false, false) => "__fixunssfti",
                        (16, false, true) => "__fixunsdfti",
                        _ => return Err(format!("unsupported FloatToInt target {to}")),
                    };
                    self.call_builtin_to_place(builtin, &[val], p)
                } else {
                    // Saturating FloatToInt to i8/u8/i16/u16: convert to i32/u32 first, then clamp!
                    let builtin = match (signed, src_f64) {
                        (true, false) => "__fixsfsi",
                        (true, true) => "__fixdfsi",
                        (false, false) => "__fixunssfsi",
                        (false, true) => "__fixunsdfsi",
                    };
                    let sym = self.resolve_builtin(builtin)?;
                    let pushed = self.push_arg(val)?;
                    self.code.far_call(&sym);
                    self.pop_args(pushed);
                    let l_ok = self.fresh_label("f2i_ok");
                    if !signed {
                        if dst_size == 1 {
                            let l_hi = self.fresh_label("f2i_u8hi");
                            self.code.emit(&[0x85, 0xd2]); // test dx, dx
                            self.emit_branch(0x75, &l_hi);
                            self.code.emit(&[0x3d, 0xff, 0x00]); // cmp ax, 255
                            self.emit_branch(0x76, &l_ok); // jbe ok
                            self.emit_label(&l_hi);
                            self.code.emit(&[0xb8, 0xff, 0x00]); // mov ax, 255
                        } else {
                            self.code.emit(&[0x85, 0xd2]); // test dx, dx
                            self.emit_branch(0x74, &l_ok); // jz ok
                            self.code.emit(&[0xb8, 0xff, 0xff]); // mov ax, 0xffff
                        }
                    } else {
                        let (max_val, min_val): (u16, u16) = if dst_size == 1 {
                            (127, 0xff80)
                        } else {
                            (32767, 0x8000)
                        };
                        let l_hi = self.fresh_label("f2i_shi");
                        let l_chk_lo = self.fresh_label("f2i_slo");
                        let l_cl_lo = self.fresh_label("f2i_clo");
                        self.code.emit(&[0x85, 0xd2]); // test dx, dx
                        self.emit_branch(0x7f, &l_hi); // jg clamp_hi
                        self.emit_branch(0x7c, &l_chk_lo); // jl chk_lo
                        self.code.emit(&[0x3d]); // cmp ax, max_val
                        self.code.word(max_val);
                        self.emit_branch(0x76, &l_ok); // jbe ok
                        self.emit_label(&l_hi);
                        self.code.emit(&[0xb8]);
                        self.code.word(max_val);
                        self.emit_jmp(&l_ok);
                        self.emit_label(&l_chk_lo);
                        self.code.emit(&[0x83, 0xfa, 0xff]); // cmp dx, -1
                        self.emit_branch(0x7c, &l_cl_lo); // jl clamp_lo
                        self.code.emit(&[0x3d]); // cmp ax, min_val
                        self.code.word(min_val);
                        self.emit_branch(0x73, &l_ok); // jae ok
                        self.emit_label(&l_cl_lo);
                        self.code.emit(&[0xb8]);
                        self.code.word(min_val);
                    }
                    self.emit_label(&l_ok);
                    self.store_reg_to_place(p)
                }
            }
            CastKind::PtrToPtr
            | CastKind::FnPtrToPtr
            | CastKind::Transmute
            | CastKind::BoxDerefTransmute
            | CastKind::Subtype => {
                if src_size == dst_size {
                    self.copy_operand_to_place(val, p)
                } else if dst_size == 2 && src_size == 4 {
                    // Wide pointer -> thin pointer (keeps low data address in AX)
                    self.operand(val)?;
                    self.store_reg_to_place(p)
                } else {
                    Err(format!(
                        "unsupported {kind:?} size change {src_size} -> {dst_size}"
                    ))
                }
            }
            CastKind::PointerCoercion(coercion, _) => match coercion {
                PointerCoercion::MutToConstPointer
                | PointerCoercion::ArrayToPointer
                | PointerCoercion::UnsafeFnPointer => self.copy_operand_to_place(val, p),
                PointerCoercion::ReifyFnPointer(_) => {
                    let ty::FnDef(id, substs) = from.kind() else {
                        return Err(format!("ReifyFnPointer on non-FnDef {from}"));
                    };
                    let env = ty::TypingEnv::fully_monomorphized();
                    let args = substs
                        .no_bound_vars()
                        .ok_or_else(|| format!("higher-ranked fn ptr {id:?}"))?;
                    let instance = Instance::resolve_for_fn_ptr(self.tcx, env, id, args)
                        .ok_or_else(|| format!("cannot resolve fn ptr {id:?}"))?;
                    if !self.tcx.is_foreign_item(instance.def_id()) {
                        self.queue.push(instance);
                    }
                    let sym = super::symbol(self.tcx, instance);
                    self.code.mov_reg_thunk(0, &sym);
                    self.store_reg_to_place(p)
                }
                PointerCoercion::ClosureFnPointer(_) => {
                    let ty::Closure(id, substs) = from.kind() else {
                        return Err(format!("ClosureFnPointer on non-Closure {from}"));
                    };
                    let instance =
                        Instance::resolve_closure(self.tcx, id, substs, ty::ClosureKind::FnOnce);
                    self.queue.push(instance);
                    let sym = super::symbol(self.tcx, instance);
                    self.code.mov_reg_thunk(0, &sym);
                    self.store_reg_to_place(p)
                }
                PointerCoercion::Unsize => self.emit_unsize_cast(p, val, from, to),
            },
        }
    }

    fn peel_unsize_pair(
        tcx: TyCtxt<'tcx>,
        mut src: Ty<'tcx>,
        mut dst: Ty<'tcx>,
    ) -> Result<(Ty<'tcx>, Ty<'tcx>), String> {
        let env = ty::TypingEnv::fully_monomorphized();
        let cx = LayoutCx::new(tcx, env);
        loop {
            if let (Some(s), Some(d)) = (src.builtin_deref(true), dst.builtin_deref(true)) {
                return Ok((s, d));
            }
            // Handle CoerceUnsized newtypes like NonNull<T>, Pin<P>, Box<T>, Unique<T>
            let sl = layout(tcx, src)?;
            let dl = layout(tcx, dst)?;
            let mut found = None;
            for i in 0..sl.fields.count() {
                let sf = sl.field(&cx, i);
                let df = dl.field(&cx, i);
                if sf.size.bytes() > 0 && sf.ty != df.ty {
                    if found.is_some() {
                        return Err(format!("multi-field CoerceUnsized {src} -> {dst}"));
                    }
                    found = Some((sf.ty, df.ty));
                }
            }
            match found {
                Some((s, d)) => {
                    src = s;
                    dst = d;
                }
                None => return Err(format!("cannot peel Unsize {src} -> {dst}")),
            }
        }
    }

    fn emit_unsize_cast(
        &mut self,
        p: Place<'tcx>,
        val: &Operand<'tcx>,
        from: Ty<'tcx>,
        to: Ty<'tcx>,
    ) -> Result<(), String> {
        let env = ty::TypingEnv::fully_monomorphized();
        let (src_pointee, dst_pointee) = Self::peel_unsize_pair(self.tcx, from, to)?;
        let (src_tail, dst_tail) =
            self.tcx
                .struct_lockstep_tails_for_codegen(src_pointee, dst_pointee, env);

        self.operand(val)?; // AX = data ptr (and DX = old meta if already wide)
        match (src_tail.kind(), dst_tail.kind()) {
            (ty::Array(_, n), ty::Slice(_)) => {
                let count = n
                    .try_to_target_usize(self.tcx)
                    .ok_or("unknown array length in Unsize")?;
                self.code.emit(&[0xba]); // mov dx, count
                self.code.word(count as u16);
            }
            (_, ty::Dynamic(dst_preds, _)) => {
                if let ty::Dynamic(src_preds, _) = src_tail.kind() {
                    // Trait upcasting (`&dyn Sub -> &dyn Super`)
                    let dst_principal = dst_preds.principal_def_id();
                    if src_preds.principal_def_id() != dst_principal
                        && dst_principal.is_some()
                        && let Some(slot) = self.tcx.supertrait_vtable_slot((src_tail, dst_tail))
                    {
                        let off = (slot * 2) as u16;
                        self.code.emit(&[0x89, 0xd3]); // mov bx, dx
                        if off == 0 {
                            self.code.emit(&[0x8b, 0x17]); // mov dx, [bx]
                        } else if let Ok(short) = i8::try_from(off as i16) {
                            self.code.emit(&[0x8b, 0x57, short as u8]); // mov dx, [bx+disp8]
                        } else {
                            self.code.emit(&[0x8b, 0x97]);
                            self.code.word(off);
                        }
                    }
                } else {
                    let principal = dst_preds
                        .principal()
                        .map(|pr| self.tcx.instantiate_bound_regions_with_erased(pr));
                    let vt_sym = self
                        .consts
                        .intern_vtable(self.tcx, src_tail, principal, self.queue)?;
                    self.code.mov_reg_near(2, &vt_sym, 0); // mov dx, offset vtable
                }
            }
            _ => {
                return Err(format!(
                    "unsupported Unsize coercion {src_tail} -> {dst_tail}"
                ));
            }
        }
        self.store_reg_to_place(p)
    }

    /// Emit 186+/286+ `push imm8` (`6A`) or `push imm16` (`68`) for a 16-bit word.
    fn push_imm16(&mut self, w: u16) {
        debug_assert!(self.cpu >= 186);
        if let Ok(short) = i8::try_from(w as i16) {
            self.code.emit(&[0x6a, short as u8]); // push imm8 (2B)
        } else {
            self.code.emit(&[0x68]); // push imm16 (3B)
            self.code.word(w);
        }
    }

    /// Push a single ABI argument onto the outgoing stack frame. Returns bytes pushed.
    fn push_arg(&mut self, arg: &Operand<'tcx>) -> Result<u64, String> {
        let size = layout(self.tcx, arg.ty(self.body, self.tcx))?.size.bytes();
        if size == 0 {
            return Ok(0);
        }
        if size <= 4 {
            let pushed = 2 * size.div_ceil(2);
            if matches!(size, 2 | 4)
                && let Operand::Copy(p) | Operand::Move(p) = arg
            {
                if size == 2
                    && let Some(r) = self.reg_place(*p)
                {
                    let bx_ok = self.bx_cache_valid();
                    self.code.emit(&[0x50 | r]); // push si/di (1B!)
                    self.keep_bx_cache(bx_ok);
                    return Ok(pushed);
                }
                if size == 4
                    && let Some(r) = self.reg32_place(*p)
                {
                    let bx_ok = self.bx_cache_valid();
                    self.code.emit(&[0x66, 0x50 | r]); // push esi/edi (2B!)
                    self.keep_bx_cache(bx_ok);
                    return Ok(pushed);
                }
                let (base, _, _) = self.addr_with_meta_base(*p, false)?;
                let bx_ok = self.bx_cache_valid();
                if size == 4 && self.cpu == 386 {
                    self.code.emit(&[0x66]);
                    self.emit_mem_op(0xff, 6, base, 0); // push dword [base] (4B!)
                } else {
                    if size == 4 {
                        self.emit_mem_op(0xff, 6, base, 2); // push word [base+2]
                    }
                    self.emit_mem_op(0xff, 6, base, 0); // push word [base]
                }
                self.keep_bx_cache(bx_ok);
                return Ok(pushed);
            }
            if self.cpu >= 186
                && let Operand::Constant(c) = arg
            {
                let env = ty::TypingEnv::fully_monomorphized();
                if let Some(s) = c.const_.try_eval_scalar_int(self.tcx, env) {
                    let bits = s.to_bits_unchecked();
                    if self.cpu == 386
                        && size == 4
                        && let Ok(short) = i8::try_from(bits as u32 as i32)
                    {
                        self.code.emit(&[0x66, 0x6a, short as u8]); // push dword imm8 (3B!)
                        return Ok(pushed);
                    }
                    let lo = if size == 1 {
                        (bits & 0xff) as u16
                    } else {
                        bits as u16
                    };
                    if size > 2 {
                        let hi = if size == 3 {
                            ((bits >> 16) & 0xff) as u16
                        } else {
                            (bits >> 16) as u16
                        };
                        self.push_imm16(hi);
                    }
                    self.push_imm16(lo);
                    return Ok(pushed);
                }
                if let Ok(val) = c.const_.eval(self.tcx, env, c.span) {
                    match val {
                        ConstValue::Scalar(Scalar::Ptr(ptr, _)) if size == 2 => {
                            let (prov, off) = ptr.into_raw_parts();
                            match self.tcx.global_alloc(prov.alloc_id()) {
                                GlobalAlloc::TypeId { .. } => {
                                    self.push_imm16(off.bytes() as u16);
                                    return Ok(pushed);
                                }
                                GlobalAlloc::Memory(alloc) if alloc.inner().len() == 0 => {
                                    let v = (alloc.inner().align.bytes() as u16)
                                        .wrapping_add(off.bytes() as u16);
                                    self.push_imm16(v);
                                    return Ok(pushed);
                                }
                                _ => {}
                            }
                            let (kind, sym) =
                                self.consts
                                    .intern_alloc(self.tcx, prov.alloc_id(), self.queue)?;
                            match kind {
                                RelocKind::Near16 => {
                                    self.code.emit(&[0x68]);
                                    self.code.near_reloc(&sym, off.bytes() as i16);
                                    return Ok(pushed);
                                }
                                RelocKind::Thunk16 => {
                                    self.code.emit(&[0x68]);
                                    self.code.thunk_reloc(&sym);
                                    return Ok(pushed);
                                }
                                _ => {}
                            }
                        }
                        ConstValue::Slice { alloc_id, meta } if size == 4 => {
                            if let GlobalAlloc::Memory(alloc) = self.tcx.global_alloc(alloc_id)
                                && alloc.inner().len() == 0
                            {
                                let align = alloc.inner().align.bytes().max(1) as u16;
                                self.push_imm16(meta as u16);
                                self.push_imm16(align);
                                return Ok(pushed);
                            }
                            let (kind, sym) =
                                self.consts.intern_alloc(self.tcx, alloc_id, self.queue)?;
                            if kind == RelocKind::Near16 {
                                self.push_imm16(meta as u16);
                                self.code.emit(&[0x68]);
                                self.code.near_reloc(&sym, 0);
                                return Ok(pushed);
                            }
                        }
                        _ => {}
                    }
                }
            }
            self.operand(arg)?;
            if size > 2 {
                self.code.emit(&[0x52]); // push dx
            }
            self.code.emit(&[0x50]); // push ax
            return Ok(pushed);
        }
        // > 4 bytes: allocate word-aligned space on stack and copy bytes into SS:SP
        let aligned = size.div_ceil(2) * 2;
        let mut source_ready = false;
        if self.tune.peephole_rounds != 0 {
            let bx_ok = self.bx_cache_valid();
            let speed = self.tune.speed;
            match arg {
                Operand::Copy(p) | Operand::Move(p) if is_simple_bp_place(&self.slots, *p) => {
                    let base = address(self.tcx, self.body, &self.slots, *p)?.0;
                    if super::argument::frame(self.code, self.cpu, speed, base, size) {
                        self.keep_bx_cache(bx_ok);
                        return Ok(size);
                    }
                    self.code.bp_operand(0x8d, 6, base); // LEA SI,[BP+base]
                    source_ready = true;
                }
                Operand::Constant(c) if matches!(size, 8 | 16) => {
                    let env = ty::TypingEnv::fully_monomorphized();
                    if let Some(scalar) = c.const_.try_eval_scalar_int(self.tcx, env)
                        && super::argument::literal(
                            self.code,
                            self.cpu,
                            speed,
                            scalar.to_bits_unchecked(),
                            size,
                        )
                    {
                        self.keep_bx_cache(bx_ok);
                        return Ok(size);
                    }
                }
                _ => {}
            }
        }
        if !source_ready {
            self.addr_of_operand_to_si(arg)?;
        }
        self.code.arithmetic_word(0xec, aligned as u16); // sub sp, aligned
        self.code.emit(&[0x89, 0xe7, 0x1e, 0x07]); // mov di, sp; push ds; pop es
        self.emit_word_copy(size as u16);
        Ok(aligned)
    }

    /// Push the elements of a `RustCall` tuple operand as separate ABI arguments.
    fn push_rust_call_tuple(&mut self, tup: &Operand<'tcx>) -> Result<u64, String> {
        let tup_ty = tup.ty(self.body, self.tcx);
        let ty::Tuple(elem_tys) = tup_ty.kind() else {
            return self.push_arg(tup);
        };
        let tup_layout = layout(self.tcx, tup_ty)?;
        let mut pushed = 0u64;
        match tup {
            Operand::Copy(place) | Operand::Move(place) => {
                for (i, elem_ty) in elem_tys.iter().enumerate() {
                    let mut proj = place.projection.to_vec();
                    proj.push(ProjectionElem::Field(FieldIdx::from_usize(i), elem_ty));
                    let elem_place = Place {
                        local: place.local,
                        projection: self.tcx.mk_place_elems(&proj),
                    };
                    pushed += self.push_arg(&Operand::Copy(elem_place))?;
                }
            }
            Operand::Constant(_) => {
                // Materialize tuple into RODATA and push each field by offset
                let elem_count = elem_tys.len();
                if elem_count == 0 {
                    return Ok(0);
                }
                for (i, elem_ty) in elem_tys.iter().enumerate() {
                    let elem_size = layout(self.tcx, elem_ty)?.size.bytes();
                    if elem_size == 0 {
                        continue;
                    }
                    let off = tup_layout.fields.offset(i).bytes() as u16;
                    self.addr_of_operand_to_si(tup)?;
                    if off != 0 {
                        self.code.arithmetic_word(0xc6, off); // add si, off
                    }
                    if elem_size <= 4 {
                        self.code.emit(&[0x89, 0xf3]); // mov bx, si
                        self.load_reg_via_bx(elem_size)?;
                        if elem_size > 2 {
                            self.code.emit(&[0x52]);
                        }
                        self.code.emit(&[0x50]);
                        pushed += 2 * elem_size.div_ceil(2);
                    } else {
                        let aligned = elem_size.div_ceil(2) * 2;
                        self.code.arithmetic_word(0xec, aligned as u16);
                        self.code.emit(&[0x89, 0xe7, 0x1e, 0x07, 0xb9]);
                        self.code.word(elem_size as u16);
                        self.code.emit(&[0xf3, 0xa4]);
                        pushed += aligned;
                    }
                }
            }
            Operand::RuntimeChecks(_) => {
                return Err("RuntimeChecks cannot be RustCall tuple".into());
            }
        }
        Ok(pushed)
    }

    fn push_call_args(
        &mut self,
        args: &[rustc_span::Spanned<Operand<'tcx>>],
        is_rust_call: bool,
    ) -> Result<u64, String> {
        let mut pushed = 0u64;
        if is_rust_call && let Some((last, head)) = args.split_last() {
            for arg in head {
                pushed += self.push_arg(&arg.node)?;
            }
            pushed += self.push_rust_call_tuple(&last.node)?;
        } else {
            for arg in args {
                pushed += self.push_arg(&arg.node)?;
            }
        }
        Ok(pushed)
    }
}

#[allow(clippy::too_many_arguments)]
pub fn function<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
    body: &Body<'tcx>,
    name: &str,
    cpu: u16,
    enable_x87: bool,
    keep_paths: bool,
    s: &mut Segment,
    consts: &mut DataCollector<'tcx>,
    helpers: &mut BTreeSet<Helper>,
    softfloat: &mut BTreeSet<SoftFloatHelper>,
    sqrt_fallbacks: &mut (Option<String>, Option<String>),
    queue: &mut Vec<Instance<'tcx>>,
    mut audit: Option<&mut crate::opt::FlowAudit>,
) -> Result<(), String> {
    let plan = crate::opt::analyze_cfg(tcx, body, cpu, audit.as_deref_mut())?;
    let slots = Slots::new(tcx, body, instance.def.requires_caller_location(tcx), &plan)?;
    let size = slots.frame;
    let is_naked = tcx
        .codegen_fn_attrs(instance.def_id())
        .flags
        .contains(rustc_middle::middle::codegen_fn_attrs::CodegenFnAttrFlags::NAKED);
    let ret_size = layout(tcx, body.return_ty())?.size.bytes();
    let uses_bp_params = (1..=body.arg_count).any(|i| {
        let bytes = layout(tcx, body.local_decls[Local::from_usize(i)].ty)
            .map(|l| l.size.bytes())
            .unwrap_or(1);
        bytes > 0 && (plan.local_uses[i] > 0 || plan.weighted_uses[i] > 0 || plan.addr_taken[i])
    });
    let has_bp_ref = plan.addr_taken.iter().any(|&a| a);
    let has_inline_asm = plan.live_bbs.iter().any(|&bb_id| {
        matches!(
            body.basic_blocks[bb_id].terminator.kind,
            TerminatorKind::InlineAsm { .. }
        )
    });
    let omit_frame = !is_naked
        && size == 0
        && !uses_bp_params
        && !instance.def.requires_caller_location(tcx)
        && ret_size <= 4
        && slots.spread_copies.is_empty()
        && slots.reg_param_loads.is_empty()
        && !has_bp_ref
        && !has_inline_asm;

    // Emit each MIR function into its own local `Segment` so per-BB peephole optimization
    // runs in O(fn_size) AND iterative `rel8` branch shortening / `jcc+jmp` inversion runs
    // cleanly before splicing into the CGU segment `s`.
    let mut fn_seg = Segment::default();
    if !is_naked && !omit_frame {
        if cpu >= 186 && size > 2 {
            fn_seg.emit(&[0xc8]); // enter size, 0
            fn_seg.word(size);
            fn_seg.emit(&[0]);
        } else {
            fn_seg.emit(&[0x55, 0x89, 0xe5]); // push bp; mov bp, sp
            if size == 2 {
                fn_seg.emit(&[0x50]); // push ax reserves one private word
            } else if size != 0 {
                fn_seg.arithmetic_word(0xec, size); // sub sp, size
            }
        }
    }

    let emit_retf = |code: &mut Segment| {
        if !omit_frame && !is_naked {
            if size == 0 && !has_inline_asm {
                code.emit(&[0x5d]); // balanced stack, only saved BP is on top
            } else if cpu >= 186 {
                code.emit(&[0xc9]); // leave
            } else {
                code.emit(&[0x89, 0xec, 0x5d]); // mov sp, bp; pop bp
            }
        }
        code.emit(&[0xcb]); // retf
    };

    // Reconstruct `spread_arg` tuple locals and align over-aligned incoming params.
    for copy in &slots.spread_copies {
        if copy.dst_align <= 2 && copy.bytes <= 4 {
            transfer(&mut fn_seg, copy.src_bp, copy.bytes, false)?;
            transfer(&mut fn_seg, copy.dst_base + copy.dst_off, copy.bytes, true)?;
        } else {
            fn_seg.bp_operand(0x8d, 6, copy.src_bp); // lea si, [bp+src]
            fn_seg.bp_operand(0x8d, 7, copy.dst_base); // lea di, [bp+dst_base]
            if copy.dst_align > 2 {
                fn_seg.arithmetic_word(0xc7, copy.dst_align - 1); // add di, align - 1
                fn_seg.emit(&[0x81, 0xe7]); // and di, !(align - 1)
                fn_seg.word(!(copy.dst_align - 1));
            }
            if copy.dst_off != 0 {
                fn_seg.arithmetic_word(0xc7, copy.dst_off as u16); // add di, dst_off
            }
            fn_seg.emit(&[0x1e, 0x07, 0xb9]); // push ds; pop es; mov cx, bytes
            fn_seg.word(copy.bytes as u16);
            fn_seg.emit(&[0xf3, 0xa4]);
        }
    }

    // Load incoming stack parameters that were promoted to DI / SI (or EDI / ESI on 386).
    for &(reg, src_bp, is32) in &slots.reg_param_loads {
        if is32 {
            fn_seg.emit(&[0x66]); // mov edi/esi, [bp+src_bp] (4B)
        }
        fn_seg.bp_operand(0x8b, reg, src_bp); // mov di/si, [bp+src_bp]
    }

    // Convert local liveness to physical byte masks only after packing
    // aliases and shared slots. A live resident protects the entire slot.
    let mut byte_mask = vec![0u128; slots.offsets.len()];
    let mut private = 0;
    for &(i, width) in &plan.private_slots {
        byte_mask[i] = super::peephole::frame_bytes(slots.offsets[i], width);
        private |= byte_mask[i];
    }
    let init_peep = fn_seg.bytes.len();
    let resolve = |bb: BasicBlock| plan.resolve_bb(bb);
    let label = |bb: BasicBlock| format!("{name}/{}", resolve(bb).as_usize());
    let mut f = Frame {
        tcx,
        body,
        code: &mut fn_seg,
        consts,
        helpers,
        softfloat,
        enable_x87,
        keep_paths,
        sqrt_fallbacks,
        queue,
        cpu,
        tune: crate::opt::Tuning::for_crate(tcx),
        slots,
        addr_taken: &plan.addr_taken,
        fn_name: name.to_string(),
        label_seq: 0,
        peep_start: init_peep,
        register_spans: Vec::new(),
        dead_at_exit: 0,
        dead_indices: 0,
        peep_in_cfg: false,
        bx_cache: None,
    };
    let env = ty::TypingEnv::fully_monomorphized();
    let live_bbs = &plan.live_bbs;

    // Share a single epilogue when multiple Return blocks would duplicate return/teardown bytes.
    let return_count = live_bbs
        .iter()
        .filter(|&&bb| {
            plan.folded[bb.as_usize()] == crate::opt::FoldedTerm::Normal
                && matches!(
                    body.basic_blocks[bb].terminator.kind,
                    TerminatorKind::Return
                )
        })
        .count();
    let last_return_bb = live_bbs
        .iter()
        .rev()
        .find(|&&bb| {
            plan.folded[bb.as_usize()] == crate::opt::FoldedTerm::Normal
                && matches!(
                    body.basic_blocks[bb].terminator.kind,
                    TerminatorKind::Return
                )
        })
        .copied();
    let share_epilogue = return_count >= 2
        && (ret_size > 4
            || (ret_size > 0 && !body.return_ty().is_unit() && plan.direct_result.is_none())
            || (!omit_frame && cpu < 186 && (size != 0 || has_inline_asm)));
    let epilogue_label = format!("{name}/ret");

    for (pos, &bb) in live_bbs.iter().enumerate() {
        let data = &body.basic_blocks[bb];
        let next_bb = live_bbs.get(pos + 1).copied();
        let jump = |f: &mut Frame<'_, 'tcx>, dest: BasicBlock| {
            let dest = resolve(dest);
            f.finish_block();
            if Some(dest) != next_bb {
                f.emit_jmp(&label(dest));
            }
        };
        f.emit_label(&label(bb));
        if !has_inline_asm && !is_naked {
            f.dead_indices = plan.dead_indices[bb.as_usize()];
        }
        f.dead_at_exit = plan.live_slot_out[bb.as_usize()]
            .iter()
            .fold(private, |mask, &i| mask & !byte_mask[i]);
        f.peep_start = f.code.bytes.len();
        f.peep_in_cfg = false;
        f.bx_cache = None;

        let fused = plan.fused_stmt[bb.as_usize()];
        let skip_stmt_idx = fused.map(crate::opt::FusedStmt::stmt_idx);
        let mut checked_cc = None;
        let checked_assert = match &data.terminator.kind {
            TerminatorKind::Assert {
                cond: Operand::Copy(place) | Operand::Move(place),
                expected,
                ..
            } if matches!(&place.projection[..],
                [ProjectionElem::Field(field, _)] if field.as_usize() == 1)
                && !plan.addr_taken[place.local.as_usize()]
                && plan.folded[bb.as_usize()] == crate::opt::FoldedTerm::Normal =>
            {
                data.statements
                    .iter()
                    .rposition(|s| !crate::opt::is_noop_stmt(&s.kind))
                    .map(|idx| (idx, place.local, *expected))
            }
            _ => None,
        };

        for (stmt_idx, stmt) in data.statements.iter().enumerate() {
            if Some(stmt_idx) == skip_stmt_idx {
                continue;
            }
            match &stmt.kind {
                StatementKind::Assign(stmt) => {
                    let (p, r) = &**stmt;
                    if p.projection.is_empty() {
                        let pi = p.local.as_usize();
                        if plan.copy_alias[pi].is_some() {
                            continue;
                        }
                        if p.local != RETURN_PLACE
                            && !plan.addr_taken[pi]
                            && plan.local_uses[pi] == 0
                            && crate::opt::is_skippable_dead_rvalue(r)
                        {
                            continue;
                        }
                    }
                    if p.local == RETURN_PLACE
                        && let Some(&out) = f.slots.results.get(&bb)
                    {
                        f.emit_result(r, out)?;
                        if let Some(report) = audit.as_deref_mut() {
                            report.direct_returns += 1;
                        }
                    } else if let Some(&bits) = plan.constants.get(&(bb, stmt_idx)) {
                        f.assign_bits(*p, bits)?;
                    } else if let Some(&t) = f.slots.transfers.get(&(bb, stmt_idx)) {
                        f.emit_transfer(*p, r, t)?;
                        if let Some(report) = audit.as_deref_mut() {
                            report.transfers += 1;
                        }
                    } else if let Rvalue::BinaryOp(_, ops) = r
                        && let Some(s) = plan.scales.get(&(bb, stmt_idx))
                    {
                        f.emit_scale(*p, s.input(&ops.0, &ops.1), *s)?;
                    } else if let Rvalue::BinaryOp(_, ops) = r
                        && let Some(&reduction) = plan.reductions.get(&(bb, stmt_idx))
                        && f.try_reduction(*p, &ops.0, &ops.1, reduction)?
                    {
                        if let Some(report) = audit.as_deref_mut() {
                            report.reductions += 1;
                        }
                    } else if let Rvalue::BinaryOp(
                        op @ (BinOp::Mul | BinOp::MulUnchecked | BinOp::MulWithOverflow),
                        ops,
                    ) = r
                        && f.try_word_product(&plan, *p, *op, &ops.0, &ops.1)?
                    {
                        // Already emitted, including the checked pair when required.
                    } else if let Rvalue::BinaryOp(
                        op @ (BinOp::AddWithOverflow
                        | BinOp::SubWithOverflow
                        | BinOp::MulWithOverflow),
                        ops,
                    ) = r
                    {
                        let asserted = checked_assert.and_then(|(idx, local, expected)| {
                            (idx == stmt_idx
                                && p.local == local
                                && p.projection.is_empty()
                                && f.tune.peephole_rounds != 0)
                                .then_some(expected)
                        });
                        if let Some(cc) = f.checked_scalar(*p, *op, &ops.0, &ops.1, asserted)? {
                            if asserted.is_some() {
                                checked_cc = Some(cc);
                            }
                        } else {
                            f.assign(*p, r)?;
                        }
                    } else {
                        f.assign(*p, r)?;
                    }
                }
                StatementKind::SetDiscriminant {
                    place,
                    variant_index,
                } => {
                    let (base, data_layout, _) = f.addr_with_meta_base(**place, false)?;
                    if let Some((off, len, bits)) = tag_value(data_layout, tcx, *variant_index) {
                        let tbase = if off == 0 {
                            base
                        } else if let Some(b2) = base.offset_by(off) {
                            b2
                        } else {
                            f.materialize_base_to_reg(3, base);
                            MemBase::Reg(3, off)
                        };
                        f.store_const_to_mem(tbase, len, bits)?;
                    }
                }
                StatementKind::Intrinsic(intrinsic) => match intrinsic.as_ref() {
                    NonDivergingIntrinsic::Assume(_) => (),
                    NonDivergingIntrinsic::CopyNonOverlapping(cno) => {
                        let pointee = cno
                            .src
                            .ty(body, tcx)
                            .builtin_deref(true)
                            .ok_or("CopyNonOverlapping non-pointer")?;
                        let stride = layout(tcx, pointee)?.size.bytes();
                        f.emit_copy_nonoverlapping(&cno.src, &cno.dst, &cno.count, stride)?;
                    }
                },
                StatementKind::StorageLive(_)
                | StatementKind::StorageDead(_)
                | StatementKind::StorageAlloc(_)
                | StatementKind::FakeRead(_)
                | StatementKind::PlaceMention(_)
                | StatementKind::AscribeUserType(_, _)
                | StatementKind::Coverage(_)
                | StatementKind::ConstEvalCounter
                | StatementKind::BackwardIncompatibleDropHint { .. }
                | StatementKind::Nop => (),
            }
            if f.peep_in_cfg {
                f.peep_start = f.code.bytes.len();
                f.peep_in_cfg = false;
            }
        }

        match plan.folded[bb.as_usize()] {
            crate::opt::FoldedTerm::Goto(dest) => {
                jump(&mut f, dest);
                continue;
            }
            crate::opt::FoldedTerm::AlwaysAbort => {
                f.flush_peephole();
                f.code.far_call("rust16_abort");
                continue;
            }
            crate::opt::FoldedTerm::Normal => {}
        }

        if let Some(fs) = fused {
            let StatementKind::Assign(assign) = &data.statements[fs.stmt_idx()].kind else {
                unreachable!()
            };
            match fs {
                crate::opt::FusedStmt::Cmp(_) => {
                    let Rvalue::BinaryOp(op, ops) = &assign.1 else {
                        unreachable!()
                    };
                    let (true_bb, false_bb) = match &data.terminator.kind {
                        TerminatorKind::SwitchInt { targets, .. } => {
                            let zero_bb = targets.iter().next().unwrap().1;
                            (Some(resolve(targets.otherwise())), Some(resolve(zero_bb)))
                        }
                        TerminatorKind::Assert {
                            expected, target, ..
                        } => {
                            let t = resolve(*target);
                            if *expected {
                                (Some(t), None)
                            } else {
                                (None, Some(t))
                            }
                        }
                        _ => unreachable!(),
                    };
                    f.emit_cmp_branch(*op, &ops.0, &ops.1, true_bb, false_bb, next_bb, &label)?;
                    continue;
                }
                crate::opt::FusedStmt::BoolNot(_) => {
                    let Rvalue::UnaryOp(UnOp::Not, inner) = &assign.1 else {
                        unreachable!()
                    };
                    // Flip true/false targets for `!inner`!
                    let (true_bb, false_bb) = match &data.terminator.kind {
                        TerminatorKind::SwitchInt { targets, .. } => {
                            let zero_bb = targets.iter().next().unwrap().1;
                            (Some(resolve(zero_bb)), Some(resolve(targets.otherwise())))
                        }
                        TerminatorKind::Assert {
                            expected, target, ..
                        } => {
                            let t = resolve(*target);
                            if *expected {
                                (None, Some(t))
                            } else {
                                (Some(t), None)
                            }
                        }
                        _ => unreachable!(),
                    };
                    if let Operand::Copy(ip) | Operand::Move(ip) = inner
                        && is_simple_bp_place(&f.slots, *ip)
                    {
                        let (at, _) = address(tcx, body, &f.slots, *ip)?;
                        f.code.bp_operand(0x80, 7, at); // cmp byte [bp+at], 0
                        f.code.emit(&[0]);
                    } else {
                        f.operand(inner)?;
                        f.code.emit(&[0x84, 0xc0]); // test al, al
                    }
                    f.emit_cc_branch_targets(5, true_bb, false_bb, next_bb, &label);
                    continue;
                }
                crate::opt::FusedStmt::Discriminant(_) => {
                    let Rvalue::Discriminant(src) = &assign.1 else {
                        unreachable!()
                    };
                    let TerminatorKind::SwitchInt { targets, .. } = &data.terminator.kind else {
                        unreachable!()
                    };
                    let discr_w = layout(tcx, assign.0.ty(body, tcx).ty)?.size.bytes();
                    f.emit_fused_discriminant_switch(
                        *src, discr_w, targets, next_bb, &resolve, &label,
                    )?;
                    continue;
                }
            }
        }

        match &data.terminator.kind {
            TerminatorKind::Return => {
                if share_epilogue && Some(bb) != last_return_bb {
                    f.flush_peephole();
                    f.emit_jmp(&epilogue_label);
                    continue;
                }
                if share_epilogue {
                    f.flush_peephole();
                    f.emit_label(&epilogue_label);
                    f.peep_start = f.code.bytes.len();
                    f.peep_in_cfg = false;
                }
                let result = layout(tcx, body.return_ty())?.size.bytes();
                if result > 4 && f.slots.results.is_empty() {
                    f.addr(Place::from(RETURN_PLACE))?;
                    f.code.emit(&[0x89, 0xde, 0x8b, 0x7e, 6, 0x1e, 0x07]);
                    f.emit_word_copy(result as u16);
                } else if (1..=4).contains(&result)
                    && !body.return_ty().is_unit()
                    && plan.direct_result.is_none()
                {
                    f.load_place_to_reg(Place::from(RETURN_PLACE))?;
                }
                f.finish_block();
                emit_retf(f.code);
            }
            TerminatorKind::Goto { target, .. } => jump(&mut f, *target),
            TerminatorKind::FalseEdge { real_target, .. }
            | TerminatorKind::FalseUnwind { real_target, .. } => jump(&mut f, *real_target),
            TerminatorKind::SwitchInt { discr, targets } => {
                let width = layout(tcx, discr.ty(body, tcx))?.size.bytes();
                if width == 8 || width == 16 {
                    let nwords = (width / 2) as i16;
                    let sa = f
                        .slots
                        .scratch_a
                        .ok_or("missing scratch_a for wide switch")?;
                    f.eval_wide_to_bp(discr, sa, nwords)?;
                    for (val, dest) in targets.iter() {
                        let next = f.fresh_label("swW");
                        for k in 0..nwords {
                            let w = (val >> (k * 16)) as u16;
                            f.code.bp_operand(0x81, 7, sa + k * 2);
                            f.code.word(w);
                            f.emit_branch(0x75, &next);
                        }
                        f.emit_jmp(&label(dest));
                        f.emit_label(&next);
                    }
                    jump(&mut f, targets.otherwise());
                } else if width == 2
                    && let Operand::Copy(dp) | Operand::Move(dp) = discr
                    && let Some(r) = f.reg_place(*dp)
                {
                    let mut it = targets.iter();
                    if let (Some((val, dest)), None) = (it.next(), it.next()) {
                        let dest = resolve(dest);
                        let oth = resolve(targets.otherwise());
                        let v = val as u16;
                        if v == 0 {
                            f.code.emit(&[0x85, 0xc0 | (r << 3) | r]); // test si/di, si/di (2B)
                        } else {
                            f.code.arithmetic_word(0xf8 | r, v); // cmp si/di, imm8/16 (3-4B)
                        }
                        f.emit_cc_branch_targets(4, Some(dest), Some(oth), next_bb, &label);
                    } else {
                        f.code.emit(&[0x89, 0xc0 | (r << 3)]); // mov ax, si/di
                        f.emit_switch_on_reg(2, targets, next_bb, &resolve, &label)?;
                    }
                } else if matches!(width, 1 | 2)
                    && let Operand::Copy(dp) | Operand::Move(dp) = discr
                    && is_simple_bp_place(&f.slots, *dp)
                {
                    let (at, _) = address(tcx, body, &f.slots, *dp)?;
                    let mut it = targets.iter();
                    if let (Some((val, dest)), None) = (it.next(), it.next()) {
                        let dest = resolve(dest);
                        let oth = resolve(targets.otherwise());
                        if width == 1 {
                            f.code.bp_operand(0x80, 7, at); // cmp byte [bp+at], imm8 (4B)
                            f.code.emit(&[val as u8]);
                        } else {
                            f.bp_alu_imm16(7, at, val as u16); // cmp word [bp+at], imm8/16 (4-5B)
                        }
                        f.emit_cc_branch_targets(4, Some(dest), Some(oth), next_bb, &label);
                    } else if width == 1 {
                        f.code.bp_operand(0x8a, 0, at); // mov al, [bp+at] (no xor ax, ax!)
                        f.emit_switch_on_reg(1, targets, next_bb, &resolve, &label)?;
                    } else {
                        f.code.bp_operand(0x8b, 0, at); // mov ax, [bp+at]
                        f.emit_switch_on_reg(2, targets, next_bb, &resolve, &label)?;
                    }
                } else if width == 4 && cpu == 386 {
                    let mut it = targets.iter();
                    if let (Some((val, dest)), None) = (it.next(), it.next()) {
                        let dest = resolve(dest);
                        let oth = resolve(targets.otherwise());
                        let v = val as u32;
                        if let Operand::Copy(dp) | Operand::Move(dp) = discr
                            && let Some(r) = f.reg32_place(*dp)
                        {
                            if v == 0 {
                                f.code.emit(&[0x66, 0x85, 0xc0 | (r << 3) | r]); // test r32, r32
                            } else {
                                f.reg32_alu_imm32_386(7, r, v); // cmp r32, imm8/32
                            }
                        } else {
                            f.load_eax_386(discr)?;
                            if v == 0 {
                                f.code.emit(&[0x66, 0x85, 0xc0]);
                            } else {
                                f.alu_eax_imm32_386(7, 0x3d, v);
                            }
                        }
                        f.emit_cc_branch_targets(4, Some(dest), Some(oth), next_bb, &label);
                    } else {
                        f.load_eax_386(discr)?;
                        f.flush_peephole();
                        f.peep_in_cfg = true;
                        for (val, dest) in targets.iter() {
                            let v = val as u32;
                            if v == 0 {
                                f.code.emit(&[0x66, 0x85, 0xc0]);
                            } else {
                                f.alu_eax_imm32_386(7, 0x3d, v);
                            }
                            f.emit_branch(0x74, &label(resolve(dest)));
                        }
                        jump(&mut f, targets.otherwise());
                    }
                } else {
                    f.operand(discr)?;
                    f.emit_switch_on_reg(width, targets, next_bb, &resolve, &label)?;
                }
            }
            TerminatorKind::Drop { place, target, .. } => {
                let place_ty = place.ty(body, tcx).ty;
                let drop_inst = Instance::resolve_drop_glue(tcx, place_ty);
                if matches!(
                    drop_inst.def,
                    InstanceKind::Shim(ShimKind::DropGlue(_, None))
                ) {
                    jump(&mut f, *target);
                } else if matches!(place_ty.kind(), ty::Dynamic(..)) {
                    let slot = f
                        .slots
                        .indirect_slot
                        .ok_or("missing indirect_slot for dyn Drop")?;
                    let skip = f.fresh_label("drop_null");
                    f.addr_with_meta(*place, true)?; // BX = data ptr, DX = vtable ptr
                    // Load drop_in_place thunk from [vtable + 0]; skip if null (no drop glue).
                    f.code.emit(&[0x89, 0xd6, 0x8b, 0x04, 0x85, 0xc0]); // mov si, dx; mov ax, [si]; test ax, ax
                    f.emit_branch(0x74, &skip); // jz skip
                    f.code.bp_operand(0x89, 0, slot);
                    f.code.emit(&[0x53]); // push data_ptr (BX)
                    f.code.bp_operand(0x8b, 0, slot); // mov ax, thunk
                    f.code.far_call("rust16_call_indirect");
                    f.pop_args(2);
                    f.emit_label(&skip);
                    jump(&mut f, *target);
                } else if !place_ty.is_sized(tcx, env) {
                    // Unsized slice / custom DST drop_in_place takes wide pointer (ptr, meta)
                    let saves = plan.reg_live_after_term[bb.as_usize()];
                    f.queue.push(drop_inst);
                    saves.push(f.code);
                    f.addr_with_meta(*place, true)?; // BX = ptr, DX = meta
                    f.code.emit(&[0x52, 0x53]); // push dx; push bx
                    let sym = super::symbol(tcx, drop_inst);
                    f.code.far_call(&sym);
                    f.pop_args(4);
                    saves.pop(f.code);
                    jump(&mut f, *target);
                } else {
                    let saves = plan.reg_live_after_term[bb.as_usize()];
                    f.queue.push(drop_inst);
                    saves.push(f.code);
                    f.addr(*place)?;
                    f.code.emit(&[0x53]); // push bx
                    let sym = super::symbol(tcx, drop_inst);
                    f.code.far_call(&sym);
                    f.pop_args(2);
                    saves.pop(f.code);
                    jump(&mut f, *target);
                }
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                target,
                ..
            } => {
                if let Some(dest) = *target
                    && let Some(s) = plan.scales.get(&(bb, data.statements.len()))
                {
                    f.emit_scale(*destination, s.input(&args[0].node, &args[1].node), *s)?;
                    jump(&mut f, dest);
                    continue;
                }
                let func_ty = func.ty(body, tcx);
                let callee_abi = func_ty.fn_sig(tcx).abi();
                let is_rust_call = callee_abi == ExternAbi::RustCall;
                let dest_ty = destination.ty(body, tcx).ty;
                let dest_size = layout(tcx, dest_ty)?.size.bytes();
                let indirect_ret = dest_size > 4;

                if let Some((id, substs)) = super::layout::operand_fn_def(tcx, func_ty, func) {
                    let instance = Instance::try_resolve(tcx, env, id, substs)
                        .map_err(|_| format!("cannot resolve {id:?}"))?
                        .ok_or_else(|| format!("ambiguous call {id:?}"))?;

                    match instance.def {
                        InstanceKind::Intrinsic(intr_id) => {
                            if tcx.item_name(intr_id).as_str() == "const_eval_select" {
                                // args: [tuple_arg, const_fn, runtime_fn] -> call runtime_fn(tuple_arg)
                                let rt_fn = &args[2].node;
                                let Some((rt_id, rt_substs)) =
                                    super::layout::operand_fn_def(tcx, rt_fn.ty(body, tcx), rt_fn)
                                else {
                                    return Err("const_eval_select non-const runtime_fn".into());
                                };
                                let rt_inst = Instance::try_resolve(tcx, env, rt_id, rt_substs)
                                    .map_err(|_| "cannot resolve const_eval_select target")?
                                    .ok_or("ambiguous const_eval_select target")?;
                                if !tcx.is_foreign_item(rt_inst.def_id()) {
                                    f.queue.push(rt_inst);
                                }
                                let mut pushed = f.push_rust_call_tuple(&args[0].node)?;
                                if indirect_ret {
                                    f.addr(*destination)?;
                                    f.code.emit(&[0x53]);
                                    pushed += 2;
                                }
                                let sym = super::symbol(tcx, rt_inst);
                                f.code.far_call(&sym);
                                f.pop_args(pushed);
                                if let Some(dest) = *target {
                                    if !indirect_ret && dest_size > 0 && !dest_ty.is_unit() {
                                        f.store_reg_to_place(*destination)?;
                                    }
                                    jump(&mut f, dest);
                                } else {
                                    f.flush_peephole();
                                    f.code.far_call("rust16_abort");
                                }
                            } else {
                                match intrinsics::emit_intrinsic(
                                    &mut f,
                                    intr_id,
                                    instance.args,
                                    args,
                                    *destination,
                                    data.terminator.source_info,
                                )? {
                                    intrinsics::IntrinsicResult::Continues => {
                                        if let Some(dest) = *target {
                                            jump(&mut f, dest);
                                        } else {
                                            f.flush_peephole();
                                            f.code.far_call("rust16_abort");
                                        }
                                    }
                                    intrinsics::IntrinsicResult::Diverges => {}
                                    intrinsics::IntrinsicResult::UseFallback => {
                                        let fb_inst = Instance::new_raw(intr_id, instance.args);
                                        f.queue.push(fb_inst);
                                        let mut pushed = f.push_call_args(args, is_rust_call)?;
                                        if indirect_ret {
                                            f.addr(*destination)?;
                                            f.code.emit(&[0x53]);
                                            pushed += 2;
                                        }
                                        let sym = super::symbol(tcx, fb_inst);
                                        f.code.far_call(&sym);
                                        f.pop_args(pushed);
                                        if let Some(dest) = *target {
                                            if !indirect_ret && dest_size > 0 && !dest_ty.is_unit()
                                            {
                                                f.store_reg_to_place(*destination)?;
                                            }
                                            jump(&mut f, dest);
                                        } else {
                                            f.flush_peephole();
                                            f.code.far_call("rust16_abort");
                                        }
                                    }
                                }
                            }
                        }
                        InstanceKind::Virtual(_, vtable_idx) => {
                            // Dynamic dispatch on `&dyn Trait` or unsized by-value `Move(*box_ptr)`!
                            // Compute `(data_ptr: AX, vtable_ptr: DX)`.
                            let slot = f
                                .slots
                                .indirect_slot
                                .ok_or("missing indirect_slot for Virtual call")?;
                            let recv_ty = args[0].node.ty(body, tcx);
                            if !recv_ty.is_sized(tcx, env) {
                                let (Operand::Copy(rp) | Operand::Move(rp)) = args[0].node else {
                                    return Err("unsized Virtual receiver must be a place".into());
                                };
                                f.addr_with_meta(rp, true)?;
                                f.code.emit(&[0x89, 0xd8]); // mov ax, bx (data_ptr)
                            } else {
                                f.operand(&args[0].node)?;
                            }
                            // Load method Thunk16 from [vtable_ptr + vtable_idx * 2]
                            let voff = (vtable_idx * 2) as u16;
                            f.code.emit(&[0x89, 0xd3]); // mov bx, dx (vtable_ptr)
                            if voff == 0 {
                                f.code.emit(&[0x8b, 0x37]); // mov si, [bx]
                            } else if let Ok(short) = i8::try_from(voff as i16) {
                                f.code.emit(&[0x8b, 0x77, short as u8]); // mov si, [bx+disp8]
                            } else {
                                f.code.emit(&[0x8b, 0xb7]); // mov si, [bx+disp16]
                                f.code.word(voff);
                            }
                            f.code.bp_operand(0x89, 6, slot); // mov [bp+slot], si
                            // Push thin data_ptr (AX) as arg 0!
                            f.code.emit(&[0x50]);
                            let mut pushed = 2u64;
                            pushed += f.push_call_args(&args[1..], is_rust_call)?;
                            if instance.def.requires_caller_location(tcx) {
                                f.load_caller_location(data.terminator.source_info)?;
                                f.code.emit(&[0x50]);
                                pushed += 2;
                            }
                            if indirect_ret {
                                f.addr(*destination)?;
                                f.code.emit(&[0x53]);
                                pushed += 2;
                            }
                            f.code.bp_operand(0x8b, 0, slot); // mov ax, [bp+slot]
                            f.code.far_call("rust16_call_indirect");
                            f.pop_args(pushed);
                            if let Some(dest) = *target {
                                if !indirect_ret && dest_size > 0 && !dest_ty.is_unit() {
                                    f.store_reg_to_place(*destination)?;
                                }
                                jump(&mut f, dest);
                            } else {
                                f.flush_peephole();
                                f.code.far_call("rust16_abort");
                            }
                        }
                        _ if let Some(folded) = crate::opt::classify_core_call(tcx, instance) => {
                            match folded {
                                crate::opt::FoldedCoreCall::Const(val) => {
                                    f.immediate(val, dest_size)?;
                                    if dest_size > 0 && !dest_ty.is_unit() {
                                        f.store_reg_to_place(*destination)?;
                                    }
                                    if let Some(dest) = *target {
                                        jump(&mut f, dest);
                                    } else {
                                        f.flush_peephole();
                                        f.code.far_call("rust16_abort");
                                    }
                                }
                                crate::opt::FoldedCoreCall::Noop => {
                                    if let Some(dest) = *target {
                                        jump(&mut f, dest);
                                    } else {
                                        f.flush_peephole();
                                        f.code.far_call("rust16_abort");
                                    }
                                }
                                crate::opt::FoldedCoreCall::Abort => {
                                    f.flush_peephole();
                                    f.code.far_call("rust16_abort");
                                }
                            }
                        }
                        _ => {
                            if !tcx.is_foreign_item(instance.def_id()) {
                                f.queue.push(instance);
                            }
                            let saves = if target.is_some() {
                                plan.reg_live_after_term[bb.as_usize()]
                            } else {
                                Default::default()
                            };
                            saves.push(f.code);
                            let mut pushed = f.push_call_args(args, is_rust_call)?;
                            if instance.def.requires_caller_location(tcx) {
                                f.load_caller_location(data.terminator.source_info)?;
                                f.code.emit(&[0x50]);
                                pushed += 2;
                            }
                            if indirect_ret {
                                f.addr(*destination)?;
                                f.code.emit(&[0x53]);
                                pushed += 2;
                            }
                            let sym = super::symbol(tcx, instance);
                            f.code.far_call(&sym);
                            f.pop_args(pushed);
                            saves.pop(f.code);
                            if let Some(dest) = *target {
                                if !indirect_ret && dest_size > 0 && !dest_ty.is_unit() {
                                    f.store_reg_to_place(*destination)?;
                                }
                                jump(&mut f, dest);
                            } else {
                                f.flush_peephole();
                                f.code.far_call("rust16_abort");
                            }
                        }
                    }
                } else {
                    // Indirect call through a 16-bit `fn(...) -> ...` Thunk16 pointer!
                    let slot = f
                        .slots
                        .indirect_slot
                        .ok_or("missing indirect_slot for indirect fn call")?;
                    let saves = if target.is_some() {
                        plan.reg_live_after_term[bb.as_usize()]
                    } else {
                        Default::default()
                    };
                    saves.push(f.code);
                    f.operand(func)?; // AX = Thunk16 offset
                    f.code.bp_operand(0x89, 0, slot);
                    let mut pushed = f.push_call_args(args, is_rust_call)?;
                    if indirect_ret {
                        f.addr(*destination)?;
                        f.code.emit(&[0x53]);
                        pushed += 2;
                    }
                    f.code.bp_operand(0x8b, 0, slot); // mov ax, [bp+slot]
                    f.code.far_call("rust16_call_indirect");
                    f.pop_args(pushed);
                    saves.pop(f.code);
                    if let Some(dest) = *target {
                        if !indirect_ret && dest_size > 0 && !dest_ty.is_unit() {
                            f.store_reg_to_place(*destination)?;
                        }
                        jump(&mut f, dest);
                    } else {
                        f.flush_peephole();
                        f.code.far_call("rust16_abort");
                    }
                }
            }
            TerminatorKind::TailCall { func, args, .. } => {
                let func_ty = func.ty(body, tcx);
                let is_rust_call = func_ty.fn_sig(tcx).abi() == ExternAbi::RustCall;
                let ret_ty = body.return_ty();
                let ret_size = layout(tcx, ret_ty)?.size.bytes();
                let indirect_ret = ret_size > 4;
                if let Some((id, substs)) = super::layout::operand_fn_def(tcx, func_ty, func) {
                    let instance = Instance::try_resolve(tcx, env, id, substs)
                        .map_err(|_| format!("cannot resolve tailcall {id:?}"))?
                        .ok_or_else(|| format!("ambiguous tailcall {id:?}"))?;
                    if !tcx.is_foreign_item(instance.def_id()) {
                        f.queue.push(instance);
                    }
                    let mut pushed = f.push_call_args(args, is_rust_call)?;
                    if instance.def.requires_caller_location(tcx) {
                        f.load_caller_location(data.terminator.source_info)?;
                        f.code.emit(&[0x50]);
                        pushed += 2;
                    }
                    if indirect_ret {
                        f.code.emit(&[0xff, 0x76, 6]); // push word [bp+6] (caller's sret ptr)
                        pushed += 2;
                    }
                    let sym = super::symbol(tcx, instance);
                    f.code.far_call(&sym);
                    f.pop_args(pushed);
                } else {
                    let slot = f
                        .slots
                        .indirect_slot
                        .ok_or("missing indirect_slot for indirect tailcall")?;
                    f.operand(func)?;
                    f.code.bp_operand(0x89, 0, slot);
                    let mut pushed = f.push_call_args(args, is_rust_call)?;
                    if indirect_ret {
                        f.code.emit(&[0xff, 0x76, 6]);
                        pushed += 2;
                    }
                    f.code.bp_operand(0x8b, 0, slot);
                    f.code.far_call("rust16_call_indirect");
                    f.pop_args(pushed);
                }
                f.finish_block();
                emit_retf(f.code);
            }
            TerminatorKind::Assert {
                cond,
                expected,
                target,
                ..
            } => {
                if let Some(cc) = checked_cc {
                    let ok = Some(resolve(*target));
                    let (yes, no) = if *expected { (ok, None) } else { (None, ok) };
                    f.emit_cc_branch_targets(cc, yes, no, next_bb, &label);
                    continue;
                }
                if let Operand::Copy(cp) | Operand::Move(cp) = cond
                    && is_simple_bp_place(&f.slots, *cp)
                {
                    let (at, _) = address(tcx, body, &f.slots, *cp)?;
                    f.code.bp_operand(0x80, 7, at); // cmp byte [bp+at], 0 (4B vs 7B!)
                    f.code.emit(&[0]);
                } else {
                    f.operand(cond)?;
                    f.code.emit(&[0x84, 0xc0]); // test al, al
                }
                f.flush_peephole();
                f.peep_in_cfg = true;
                f.emit_branch(if *expected { 0x75 } else { 0x74 }, &label(*target));
                f.code.far_call("rust16_abort");
            }
            TerminatorKind::InlineAsm {
                template,
                operands,
                options,
                targets,
                ..
            } => {
                f.flush_peephole();
                f.peep_in_cfg = true;
                super::inline_asm::emit_inline_asm(
                    &mut f, template, operands, *options, targets, &label, next_bb,
                )?;
            }
            TerminatorKind::Unreachable
            | TerminatorKind::UnwindResume
            | TerminatorKind::UnwindTerminate(_) => {
                f.flush_peephole();
                f.code.far_call("rust16_abort");
            }
            k => return Err(format!("unsupported MIR terminator {k:?}")),
        }
    }

    // Resolve local labels, run monotonic fixed-point `rel8` branch shortening & `jcc+jmp`
    // inversion (plus 4-byte `0F 8x rel16` on `--cpu 386`), then splice into CGU segment `s`.
    fn_seg
        .relax_branches_for(cpu)
        .map_err(|e| format!("{name}: {e}"))?;
    let base = s.bytes.len();
    s.public(name);
    s.bytes.extend_from_slice(&fn_seg.bytes);
    for (pub_name, off) in fn_seg.publics {
        s.publics.push((pub_name, base + off));
    }
    for (off, sym) in fn_seg.calls {
        s.calls.push((base + off, sym));
    }
    for mut r in fn_seg.relocs {
        r.offset += base;
        s.relocs.push(r);
    }
    Ok(())
}
