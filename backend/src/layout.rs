use crate::result::{ResultOp, ResultPlan};
use crate::transfer::{Op as TransferOp, Transfer};
use rust16::machine::Segment;
use rustc_abi::{TagEncoding, VariantIdx, Variants};
use rustc_middle::{
    mir::*,
    ty::{
        self, Ty, TyCtxt,
        layout::{LayoutCx, TyAndLayout},
    },
};
use std::collections::HashMap;

pub fn is_signed(ty: Ty<'_>) -> bool {
    matches!(ty.kind(), ty::Int(_))
}

pub fn operand_fn_def<'tcx>(
    tcx: TyCtxt<'tcx>,
    ty: Ty<'tcx>,
    op: &Operand<'tcx>,
) -> Option<(rustc_hir::def_id::DefId, ty::GenericArgs<'tcx>)> {
    if let ty::FnDef(id, substs) = ty.kind() {
        return Some((id, tcx.instantiate_bound_regions_with_erased(substs)));
    }
    op.const_fn_def()
}

pub fn layout<'tcx>(tcx: TyCtxt<'tcx>, ty: Ty<'tcx>) -> Result<TyAndLayout<'tcx>, String> {
    tcx.layout_of(ty::TypingEnv::fully_monomorphized().as_query_input(ty))
        .map_err(|e| format!("layout of {ty}: {e:?}"))
}

/// Maximum negative local-frame byte size reachable by signed 16-bit `[BP + disp16]` (`i16::MIN`).
pub const MAX_BP_LOCAL_FRAME: i32 = 32_768;
/// Maximum positive incoming-arg offset reachable by signed 16-bit `[BP + disp16]` (`i16::MAX`).
pub const MAX_BP_ARG_FRAME: i32 = 32_767;
/// Combined local + argument stack-frame cap within a 64 KiB DOS `DGROUP` stack.
pub const MAX_DOS_STACK_FRAME: i32 = 48_000;

/// Incoming stack-argument copy required when `body.spread_arg == Some(local)`
/// or when a by-value argument requires alignment > 2 (`#[repr(align(N))]`).
#[derive(Clone, Copy, Debug)]
pub struct SpreadCopy {
    pub src_bp: i16,
    pub dst_base: i16,
    pub dst_align: u16,
    pub dst_off: i16,
    pub bytes: u64,
}

pub struct Slots {
    pub offsets: Vec<i16>,
    /// Per-local required alignment (only values > 2 trigger dynamic BP masking).
    pub aligns: Vec<u16>,
    pub frame: u16,
    pub direct_result: Option<u8>,
    /// Copies performed at function entry to reconstruct a `spread_arg` tuple local
    /// or align over-aligned by-value incoming parameters.
    pub spread_copies: Vec<SpreadCopy>,
    /// Optional BP offset of implicit `#[track_caller]` `&'static Location` argument.
    pub caller_loc_slot: Option<i16>,
    /// Optional 2-byte slot holding a `Thunk16` offset across arg pushes for
    /// indirect / virtual / dyn-drop calls.
    pub indirect_slot: Option<i16>,
    /// Optional 8- or 16-byte scratch slots (allocated only when needed).
    pub scratch_a: Option<i16>,
    pub scratch_b: Option<i16>,
    pub transfers: HashMap<(BasicBlock, usize), Transfer>,
    pub results: HashMap<BasicBlock, ResultPlan>,
    /// Optional 26-byte BP save buffer (6 × 4B GP regs + 2B label dispatch)
    /// allocated only in functions containing `TerminatorKind::InlineAsm`.
    pub asm_slot: Option<i16>,
    /// Per-local register allocation (`None` = stack, `Some(7)` = `DI`/`EDI`, `Some(6)` = `SI`/`ESI`).
    pub reg_alloc: Vec<Option<u8>>,
    /// True if the register-allocated local is 32-bit (`EDI`/`ESI`, `--cpu 386` only).
    pub reg_is32: Vec<bool>,
    /// Protect SI / ESI while computing complex indices.
    pub uses_si: bool,
    /// Prologue loads `(reg, src_bp_off, is32)` for incoming parameters promoted to `DI`/`SI` or `EDI`/`ESI`.
    pub reg_param_loads: Vec<(u8, i16, bool)>,
}

impl Slots {
    pub fn new<'tcx>(
        tcx: TyCtxt<'tcx>,
        body: &Body<'tcx>,
        requires_caller_location: bool,
        plan: &crate::opt::CfgPlan,
    ) -> Result<Self, String> {
        let mut offsets = vec![0; body.local_decls.len()];
        let mut aligns = vec![1u16; body.local_decls.len()];
        let mut args = if layout(tcx, body.return_ty())?.size.bytes() > 4 {
            8i32
        } else {
            6i32
        };
        let caller_loc_slot = if requires_caller_location {
            let slot = args as i16;
            args += 2;
            Some(slot)
        } else {
            None
        };
        let mut frame = 0i32;
        let mut max_decl_scratch = 0i32;
        let optimize = crate::opt::Tuning::for_crate(tcx).peephole_rounds > 0;
        let mut transfers = HashMap::new();
        let mut spread_copies = Vec::new();
        let spread_arg = body.spread_arg;

        // Scan live blocks and live locals first so hot small scratch / indirect slots sit closest to BP (disp8).
        let mut needs_indirect = false;
        let mut needs_asm = false;
        let env = ty::TypingEnv::fully_monomorphized();
        for (idx, decl) in body.local_decls.iter_enumerated() {
            let l = layout(tcx, decl.ty)?;
            let bytes = l.size.bytes();
            let al = l.align.bytes() as u16;
            if bytes > 0 && al > 2 {
                aligns[idx.as_usize()] = al;
            }
            if plan.skip_slot[idx.as_usize()] {
                continue;
            }
            if decl.ty.is_integral() || decl.ty.is_floating_point() {
                if bytes == 16 {
                    max_decl_scratch = 16;
                } else if bytes >= 8 {
                    max_decl_scratch = max_decl_scratch.max(8);
                }
            }
        }
        // Normal calls stage by-value arguments in the outgoing area and
        // return aggregates via their destination. Only operations that can
        // actually borrow the scratch pair contribute to the optimized frame.
        // Keep the declaration bound for opaque asm and intrinsic expansion.
        let mut scratch_bytes = if optimize { 0 } else { max_decl_scratch };
        let results = if optimize {
            terminal_results(tcx, body, plan, &aligns)?
        } else {
            HashMap::new()
        };
        for &bb in &plan.live_bbs {
            let data = &body.basic_blocks[bb];
            for (idx, stmt) in data.statements.iter().enumerate() {
                if let StatementKind::Assign(assign) = &stmt.kind {
                    if assign.0.projection.is_empty() {
                        let di = assign.0.local.as_usize();
                        if plan.copy_alias[di].is_some()
                            || (assign.0.local != RETURN_PLACE
                                && !plan.addr_taken[di]
                                && plan.local_uses[di] == 0
                                && crate::opt::is_skippable_dead_rvalue(&assign.1))
                        {
                            continue;
                        }
                    }
                    if assign.0.local == RETURN_PLACE && results.contains_key(&bb) {
                        continue;
                    }
                    if optimize && plan.constants.contains_key(&(bb, idx)) {
                        continue;
                    }
                    if optimize
                        && matches!(
                            assign.1,
                            Rvalue::Cast(CastKind::IntToInt, ..) | Rvalue::UnaryOp(..)
                        )
                        && let Some(t) =
                            direct_transfer(tcx, body, plan, &aligns, assign.0, &assign.1)?
                    {
                        transfers.insert((bb, idx), t);
                        continue;
                    }
                    match &assign.1 {
                        Rvalue::BinaryOp(bin, ops) => {
                            // Scalar overflow tuples are built in registers.
                            // Floating binary operations use register flags
                            // or the ordinary stack argument / sret paths.
                            if optimize && ops.0.ty(body, tcx).is_floating_point() {
                                continue;
                            }
                            // Reserve scratch pairs only for actual wide operands.
                            let w = layout(tcx, ops.0.ty(body, tcx))?
                                .size
                                .bytes()
                                .max(layout(tcx, ops.1.ty(body, tcx))?.size.bytes());
                            if optimize
                                && matches!(w, 8 | 16)
                                && ops.0.ty(body, tcx).is_integral()
                                && direct_binary(tcx, plan, &aligns, assign.0, *bin, ops)
                            {
                                continue;
                            }
                            if w == 16 {
                                scratch_bytes = scratch_bytes.max(16);
                            } else if w > 4 {
                                scratch_bytes = scratch_bytes.max(8);
                            }
                        }
                        Rvalue::Cast(kind, op, to) => {
                            let ws = layout(tcx, op.ty(body, tcx))?.size.bytes();
                            let wd = layout(tcx, *to)?.size.bytes();
                            if ws == 16 || wd == 16 {
                                scratch_bytes = scratch_bytes.max(16);
                            } else if ws > 4
                                || wd > 4
                                || matches!(
                                    kind,
                                    CastKind::FloatToInt
                                        | CastKind::IntToFloat
                                        | CastKind::FloatToFloat
                                )
                            {
                                scratch_bytes = scratch_bytes.max(8);
                            }
                        }
                        Rvalue::UnaryOp(_, op) => {
                            let w = layout(tcx, op.ty(body, tcx))?.size.bytes();
                            if w == 16 {
                                scratch_bytes = scratch_bytes.max(16);
                            } else if w > 4 {
                                scratch_bytes = scratch_bytes.max(8);
                            }
                        }
                        Rvalue::Aggregate(_, _) => {
                            if !is_simple_projection(assign.0)
                                || aligns[assign.0.local.as_usize()] > 2
                            {
                                scratch_bytes = scratch_bytes.max(2);
                            }
                        }
                        Rvalue::Discriminant(src) => {
                            let src_layout = layout(tcx, src.ty(body, tcx).ty)?;
                            let dty = src_layout.ty.discriminant_ty(tcx);
                            let mut dw = layout(tcx, dty)?.size.bytes();
                            if let Variants::Multiple { tag, .. } = &src_layout.variants {
                                dw = dw.max(tag.size(&tcx).bytes());
                            }
                            if dw == 16 {
                                scratch_bytes = scratch_bytes.max(16);
                            } else if dw > 4 {
                                scratch_bytes = scratch_bytes.max(8);
                            }
                        }
                        _ => {}
                    }
                }
            }
            if plan.folded[bb.as_usize()] != crate::opt::FoldedTerm::Normal {
                continue;
            }
            match &data.terminator.kind {
                TerminatorKind::Call { func, args, .. }
                | TerminatorKind::TailCall { func, args, .. } => {
                    if plan.scales.contains_key(&(bb, data.statements.len())) {
                        let width = layout(tcx, args[0].node.ty(body, tcx))?.size.bytes();
                        scratch_bytes = scratch_bytes.max(width as i32);
                        continue;
                    }
                    if let Some((id, substs)) = operand_fn_def(tcx, func.ty(body, tcx), func) {
                        if let Ok(Some(inst)) = ty::Instance::try_resolve(tcx, env, id, substs) {
                            match inst.def {
                                ty::InstanceKind::Virtual(_, _) => needs_indirect = true,
                                ty::InstanceKind::Intrinsic(intr_id) => {
                                    scratch_bytes = scratch_bytes.max(max_decl_scratch);
                                    let iname = tcx.item_name(intr_id);
                                    let iname = iname.as_str();
                                    let mut scalar = true;
                                    for a in args {
                                        let n = layout(tcx, a.node.ty(body, tcx))?.size.bytes();
                                        scalar &= n <= 4;
                                        if n == 16 {
                                            scratch_bytes = scratch_bytes.max(16);
                                        }
                                    }
                                    if !scalar
                                        || !(crate::intrinsics::scalar_integer_intrinsic(iname)
                                            || matches!(iname, "black_box" | "likely" | "unlikely"))
                                    {
                                        scratch_bytes = scratch_bytes.max(8);
                                    }
                                    if iname == "catch_unwind" {
                                        needs_indirect = true;
                                    } else if iname == "discriminant_value" {
                                        let vty = inst.args.type_at(0);
                                        let vl = layout(tcx, vty)?;
                                        let mut dw =
                                            layout(tcx, vty.discriminant_ty(tcx))?.size.bytes();
                                        if let Variants::Multiple { tag, .. } = &vl.variants {
                                            dw = dw.max(tag.size(&tcx).bytes());
                                        }
                                        if dw == 16 {
                                            scratch_bytes = scratch_bytes.max(16);
                                        }
                                    } else if iname.starts_with("atomic_")
                                        && !inst.args.is_empty()
                                        && let Some(aty) =
                                            inst.args.get(0).and_then(|g| g.as_type())
                                        && layout(tcx, aty)?.size.bytes() == 8
                                    {
                                        scratch_bytes = scratch_bytes.max(16);
                                    }
                                }
                                _ => {}
                            }
                        }
                    } else {
                        needs_indirect = true;
                    }
                }
                TerminatorKind::Drop { place, .. } => {
                    let place_ty = place.ty(body, tcx).ty;
                    if !place_ty.is_sized(tcx, env) {
                        let drop_inst = ty::Instance::resolve_drop_glue(tcx, place_ty);
                        if !matches!(
                            drop_inst.def,
                            ty::InstanceKind::Shim(ty::ShimKind::DropGlue(_, None))
                        ) {
                            needs_indirect = true;
                        }
                    }
                }
                TerminatorKind::SwitchInt { discr, .. } => {
                    let w = layout(tcx, discr.ty(body, tcx))?.size.bytes();
                    if w == 16 {
                        scratch_bytes = scratch_bytes.max(16);
                    } else if w > 4 {
                        scratch_bytes = scratch_bytes.max(8);
                    }
                }
                TerminatorKind::InlineAsm { .. } => {
                    scratch_bytes = scratch_bytes.max(max_decl_scratch);
                    needs_asm = true;
                }
                _ => {}
            }
        }

        let indirect_slot = if needs_indirect {
            frame += 2;
            Some(-frame as i16)
        } else {
            None
        };
        let asm_slot = if needs_asm {
            frame += 26;
            Some(-frame as i16)
        } else {
            None
        };
        let (scratch_a, scratch_b) = if scratch_bytes > 0 {
            frame += scratch_bytes;
            let a = -frame as i16;
            frame += scratch_bytes;
            let b = -frame as i16;
            (Some(a), Some(b))
        } else {
            (None, None)
        };

        // Assign incoming stack-parameter offsets (reverse order matches left-to-right push),
        // and pack non-arg locals smallest-first near BP for compact 3-byte disp8 encoding.
        let mut frame_locals: Vec<(usize, u64, u16)> = Vec::new();
        for (i, decl) in body.local_decls.iter_enumerated().rev() {
            let ty_layout = layout(tcx, decl.ty)?;
            let bytes = ty_layout.size.bytes();
            let al = aligns[i.as_usize()];
            if Some(i) == spread_arg && (1..=body.arg_count).contains(&i.as_usize()) {
                let extra = if al > 2 { u64::from(al - 1) } else { 0 };
                let tuple_words = i32::try_from((bytes + extra).div_ceil(2))
                    .map_err(|_| "spread tuple too large")?;
                frame += tuple_words * 2;
                if frame > MAX_BP_LOCAL_FRAME {
                    return Err("local stack frame exceeds 32 KiB BP disp16 limit".into());
                }
                let dst_base = -frame as i16;
                offsets[i.as_usize()] = dst_base;

                let ty::Tuple(elem_tys) = decl.ty.kind() else {
                    return Err("spread_arg must be a tuple".into());
                };
                for field_idx in (0..elem_tys.len()).rev() {
                    let elem_ty = elem_tys[field_idx];
                    let elem_bytes = layout(tcx, elem_ty)?.size.bytes();
                    let elem_words = i32::try_from(elem_bytes.div_ceil(2))
                        .map_err(|_| "spread element too large")?;
                    let src_start = args;
                    args += elem_words * 2;
                    if args > MAX_BP_ARG_FRAME {
                        return Err("argument frame exceeds 32 KiB BP disp16 limit".into());
                    }
                    if elem_bytes > 0 {
                        let field_off = i16::try_from(ty_layout.fields.offset(field_idx).bytes())
                            .map_err(|_| "spread field offset exceeds i16")?;
                        spread_copies.push(SpreadCopy {
                            src_bp: src_start as i16,
                            dst_base,
                            dst_align: al,
                            dst_off: field_off,
                            bytes: elem_bytes,
                        });
                    }
                }
            } else if (1..=body.arg_count).contains(&i.as_usize()) {
                let words = i32::try_from(bytes.div_ceil(2)).map_err(|_| "local too large")?;
                let src_start = args;
                args += words * 2;
                if args > MAX_BP_ARG_FRAME {
                    return Err("argument frame exceeds 32 KiB BP disp16 limit".into());
                }
                let src_start = src_start as i16;
                if al > 2 && bytes > 0 {
                    // Incoming stack param is only 2-byte aligned; relocate into padded local slot.
                    let padded_words = i32::try_from((bytes + u64::from(al - 1)).div_ceil(2))
                        .map_err(|_| "over-aligned arg too large")?;
                    frame += padded_words * 2;
                    if frame > MAX_BP_LOCAL_FRAME {
                        return Err("local stack frame exceeds 32 KiB BP disp16 limit".into());
                    }
                    let dst_base = -frame as i16;
                    offsets[i.as_usize()] = dst_base;
                    spread_copies.push(SpreadCopy {
                        src_bp: src_start,
                        dst_base,
                        dst_align: al,
                        dst_off: 0,
                        bytes,
                    });
                } else {
                    offsets[i.as_usize()] = src_start;
                }
            } else if bytes > 0
                && !plan.skip_slot[i.as_usize()]
                && (i != RETURN_PLACE || results.is_empty())
                && plan.slot_leader[i.as_usize()] == i.as_usize()
            {
                frame_locals.push((i.as_usize(), bytes, al));
            }
            if frame > MAX_BP_LOCAL_FRAME
                || args > MAX_BP_ARG_FRAME
                || frame + args > MAX_DOS_STACK_FRAME
            {
                return Err("frame exceeds DOS stack".into());
            }
        }
        // Pack hottest small locals closest to BP (3-byte disp8), pushing cold/large/over-aligned
        // locals farther out.
        frame_locals.sort_by_key(|&(idx, bytes, al)| {
            (
                al > 2,
                bytes > 4,
                std::cmp::Reverse(plan.weighted_uses[idx]),
                bytes,
                idx,
            )
        });
        if optimize {
            crate::storage::improve_frame(
                frame as usize,
                &mut frame_locals,
                &plan.slot_leader,
                &plan.weighted_uses,
            );
        }
        for (idx, bytes, al) in frame_locals {
            let extra = if al > 2 { u64::from(al - 1) } else { 0 };
            let words =
                i32::try_from((bytes + extra).div_ceil(2)).map_err(|_| "local too large")?;
            frame += words * 2;
            if frame > MAX_BP_LOCAL_FRAME {
                return Err("local stack frame exceeds 32 KiB BP disp16 limit".into());
            }
            offsets[idx] = -frame as i16;
            if frame + args > MAX_DOS_STACK_FRAME {
                return Err("frame exceeds DOS stack".into());
            }
        }

        // Leaders are real slots, never aliases. Resolve them before copies.
        for (local, &leader) in plan.slot_leader.iter().enumerate() {
            if local != leader {
                offsets[local] = offsets[leader];
            }
        }

        // Propagate slot offsets and alignments to SSA copy-aliased locals (0 extra stack bytes!).
        for (dst, alias) in plan.copy_alias.iter().enumerate() {
            if let Some(src) = *alias {
                offsets[dst] = offsets[src.as_usize()];
                aligns[dst] = aligns[src.as_usize()];
            }
        }

        // Record prologue loads for incoming stack parameters promoted to DI/SI or EDI/ESI.
        let mut reg_param_loads = Vec::new();
        for (idx, &src) in offsets.iter().enumerate().take(body.arg_count + 1).skip(1) {
            if let Some(r) = plan.reg_alloc[idx] {
                reg_param_loads.push((r, src, plan.reg_is32[idx]));
            }
        }

        if frame > MAX_BP_LOCAL_FRAME
            || args > MAX_BP_ARG_FRAME
            || frame + args > MAX_DOS_STACK_FRAME
        {
            return Err("frame exceeds DOS stack".into());
        }
        Ok(Self {
            offsets,
            aligns,
            frame: frame as u16,
            spread_copies,
            caller_loc_slot,
            indirect_slot,
            scratch_a,
            scratch_b,
            transfers,
            results,
            asm_slot,
            direct_result: plan.direct_result,
            reg_alloc: plan.reg_alloc.clone(),
            reg_is32: plan.reg_is32.clone(),
            uses_si: plan.reg_alloc.contains(&Some(6)),
            reg_param_loads,
        })
    }
}

/// Every live normal return must end with exactly one whole-place store.
/// Check the actual places, including operands that separate optimizers
/// disregard. Any other access to _0, partial result, call destination,
/// inline assembly, or unhandled path keeps the buffered epilogue.
fn terminal_results<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    plan: &crate::opt::CfgPlan,
    aligns: &[u16],
) -> Result<HashMap<BasicBlock, ResultPlan>, String> {
    use rustc_middle::mir::visit::{MutatingUseContext, PlaceContext, VisitPlacesWith, Visitor};
    let mut results = HashMap::new();
    let ret = body.return_ty();
    let bytes = layout(tcx, ret)?.size.bytes();
    if !matches!(bytes, 8 | 16)
        || !(ret.is_integral() || ret.is_floating_point())
        || plan.addr_taken[RETURN_PLACE.as_usize()]
    {
        return Ok(results);
    }
    for &bb in &plan.live_bbs {
        let data = &body.basic_blocks[bb];
        if matches!(data.terminator.kind, TerminatorKind::InlineAsm { .. }) {
            return Ok(HashMap::new());
        }
        let returns = plan.folded[bb.as_usize()] == crate::opt::FoldedTerm::Normal
            && matches!(data.terminator.kind, TerminatorKind::Return);
        let mut stores = 0usize;
        let mut other = false;
        let mut visitor = VisitPlacesWith(|p: Place<'tcx>, context: PlaceContext| {
            if p.local == RETURN_PLACE {
                if p.projection.is_empty()
                    && matches!(
                        context,
                        PlaceContext::MutatingUse(MutatingUseContext::Store)
                    )
                {
                    stores += 1;
                } else {
                    other = true;
                }
            }
        });
        // A Return terminator implicitly reads _0. It only consumes the
        // completed result, so it is the sole permitted read.
        if returns {
            for (statement_index, stmt) in data.statements.iter().enumerate() {
                visitor.visit_statement(
                    stmt,
                    Location {
                        block: bb,
                        statement_index,
                    },
                );
            }
        } else {
            visitor.visit_basic_block_data(bb, data);
        }
        if other || stores != usize::from(returns) {
            return Ok(HashMap::new());
        }
        if !returns {
            continue;
        }
        let Some(idx) = data
            .statements
            .iter()
            .rposition(|s| !crate::opt::is_noop_stmt(&s.kind))
        else {
            return Ok(HashMap::new());
        };
        let StatementKind::Assign(assignment) = &data.statements[idx].kind else {
            return Ok(HashMap::new());
        };
        if assignment.0 != Place::from(RETURN_PLACE) || plan.constants.contains_key(&(bb, idx)) {
            return Ok(HashMap::new());
        }
        let Some(out) = result_shape(tcx, body, plan, aligns, &assignment.1, bytes)? else {
            return Ok(HashMap::new());
        };
        results.insert(bb, out);
    }
    Ok(results)
}

pub fn wide_alu(bin: BinOp) -> Option<crate::wide::Op> {
    use crate::wide::Op;
    match bin {
        BinOp::Add | BinOp::AddUnchecked => Some(Op::Add),
        BinOp::Sub | BinOp::SubUnchecked => Some(Op::Sub),
        BinOp::BitAnd => Some(Op::And),
        BinOp::BitOr => Some(Op::Or),
        BinOp::BitXor => Some(Op::Xor),
        _ => None,
    }
}

pub fn wide_relation(bin: BinOp) -> Option<crate::compare::Relation> {
    use crate::compare::Relation::*;
    match bin {
        BinOp::Eq => Some(Eq),
        BinOp::Ne => Some(Ne),
        BinOp::Lt => Some(Lt),
        BinOp::Le => Some(Le),
        BinOp::Gt => Some(Gt),
        BinOp::Ge => Some(Ge),
        BinOp::Cmp => Some(Cmp),
        _ => None,
    }
}

/// Comparisons consume all inputs before storing. For arithmetic, require
/// whole locals: same-width slots are identical or disjoint. The emitter
/// rechecks actual byte ranges when resolving the final destination.
fn direct_binary<'tcx>(
    tcx: TyCtxt<'tcx>,
    plan: &crate::opt::CfgPlan,
    aligns: &[u16],
    dst: Place<'tcx>,
    op: BinOp,
    pair: &(Operand<'tcx>, Operand<'tcx>),
) -> bool {
    let test = wide_relation(op).is_some();
    let fixed = |p: Place<'tcx>| (test || p.projection.is_empty()) && planned_bp(plan, aligns, p);
    if !test && (wide_alu(op).is_none() || !fixed(dst)) {
        return false;
    }
    [&pair.0, &pair.1].into_iter().all(|v| match v {
        Operand::Copy(p) | Operand::Move(p) => fixed(*p),
        Operand::Constant(c) => c
            .const_
            .try_eval_scalar_int(tcx, ty::TypingEnv::fully_monomorphized())
            .is_some(),
        _ => false,
    })
}

fn planned_bp(plan: &crate::opt::CfgPlan, aligns: &[u16], p: Place<'_>) -> bool {
    let i = p.local.as_usize();
    let base = plan.copy_alias[i].map_or(i, |root| root.as_usize());
    fixed_bp(p, plan.direct_result, plan.reg_alloc[i], aligns[base])
}

fn result_shape<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    plan: &crate::opt::CfgPlan,
    aligns: &[u16],
    rv: &Rvalue<'tcx>,
    bytes: u64,
) -> Result<Option<ResultPlan>, String> {
    use crate::wide::Op as Alu;
    let fixed = |val: &Operand<'tcx>| {
        matches!(val,Operand::Copy(p)|Operand::Move(p)
        if planned_bp(plan,aligns,*p))
    };
    let (v, op) = match rv {
        Rvalue::Use(v, _) => (v, ResultOp::Copy),
        Rvalue::Cast(CastKind::IntToInt, v, _) => (
            v,
            ResultOp::Unary(TransferOp::Cast {
                signed: is_signed(v.ty(body, tcx)),
            }),
        ),
        Rvalue::UnaryOp(UnOp::Not, v) => (v, ResultOp::Unary(TransferOp::Invert)),
        Rvalue::UnaryOp(UnOp::Neg, v) => (
            v,
            ResultOp::Unary(if v.ty(body, tcx).is_floating_point() {
                TransferOp::FlipSign
            } else {
                TransferOp::Negate
            }),
        ),
        Rvalue::BinaryOp(bin, pair) if pair.0.ty(body, tcx).is_integral() && fixed(&pair.1) => {
            let Some(alu) = wide_alu(*bin) else {
                return Ok(None);
            };
            if alu == Alu::Sub
                && let Operand::Constant(c) = &pair.0
                && c.const_
                    .try_eval_scalar_int(tcx, ty::TypingEnv::fully_monomorphized())
                    .is_some_and(|n| n.to_bits_unchecked() == 0)
            {
                (&pair.1, ResultOp::Unary(TransferOp::Negate))
            } else {
                (&pair.0, ResultOp::Binary(alu))
            }
        }
        _ => return Ok(None),
    };
    let from = layout(tcx, v.ty(body, tcx))?.size.bytes();
    if from > 4 && !fixed(v) {
        return Ok(None);
    }
    let op = if from == bytes && matches!(op, ResultOp::Unary(TransferOp::Cast { .. })) {
        ResultOp::Copy
    } else {
        op
    };
    Ok(ResultPlan::select(op, from, bytes))
}

/// A single decision controls both scratch reservation and emission. Only
/// wide operands need a fixed address. Scalar endpoints use normal MIR loads
/// and stores, including their register and indirect-place handling.
fn direct_transfer<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    plan: &crate::opt::CfgPlan,
    aligns: &[u16],
    dst: Place<'tcx>,
    rv: &Rvalue<'tcx>,
) -> Result<Option<Transfer>, String> {
    let (val, op) = match rv {
        Rvalue::Cast(CastKind::IntToInt, v, _) => (
            v,
            TransferOp::Cast {
                signed: is_signed(v.ty(body, tcx)),
            },
        ),
        Rvalue::UnaryOp(UnOp::Not, v) => (v, TransferOp::Invert),
        Rvalue::UnaryOp(UnOp::Neg, v) => (
            v,
            if v.ty(body, tcx).is_floating_point() {
                TransferOp::FlipSign
            } else {
                TransferOp::Negate
            },
        ),
        _ => return Ok(None),
    };
    let from = layout(tcx, val.ty(body, tcx))?.size.bytes();
    let to = layout(tcx, dst.ty(body, tcx).ty)?.size.bytes();
    let fixed = |p: Place<'tcx>| planned_bp(plan, aligns, p);
    if to > 4 && !fixed(dst)
        || from > 4 && !matches!(val, Operand::Copy(p) | Operand::Move(p) if fixed(*p))
    {
        return Ok(None);
    }
    Ok(Transfer::select(op, from, to))
}

fn is_simple_projection(p: Place<'_>) -> bool {
    p.projection.iter().all(|elem| {
        matches!(
            elem,
            ProjectionElem::Downcast(_, _)
                | ProjectionElem::Field(_, _)
                | ProjectionElem::ConstantIndex {
                    from_end: false,
                    ..
                }
                | ProjectionElem::OpaqueCast(_)
                | ProjectionElem::UnwrapUnsafeBinder(_)
                | ProjectionElem::Wrap(_)
        )
    })
}

/// Returns `true` when `p` can be addressed as a compile-time constant `[BP+disp]`.
pub fn is_simple_bp_place(slots: &Slots, p: Place<'_>) -> bool {
    let i = p.local.as_usize();
    fixed_bp(p, slots.direct_result, slots.reg_alloc[i], slots.aligns[i])
}

fn fixed_bp(p: Place<'_>, result: Option<u8>, reg: Option<u8>, align: u16) -> bool {
    (p.local != RETURN_PLACE || result.is_none())
        && reg.is_none()
        && align <= 2
        && is_simple_projection(p)
}

pub fn transfer(code: &mut Segment, at: i16, bytes: u64, store: bool) -> Result<(), String> {
    let mut part = |offset: i16, width: u64, high: bool| {
        if width == 1 && !store {
            code.emit(if high { &[0x31, 0xd2] } else { &[0x31, 0xc0] });
        }
        let opcode = (if store { 0x88 } else { 0x8a }) + u8::from(width == 2);
        code.bp_operand(opcode, if high { 2 } else { 0 }, offset);
    };
    if bytes > 4 {
        return Err(format!("{bytes}-byte register transfer unsupported"));
    }
    if bytes > 0 {
        part(at, bytes.min(2), false);
    }
    if bytes > 2 {
        part(at + 2, bytes - 2, true);
    }
    Ok(())
}

pub fn address<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    slots: &Slots,
    p: Place<'tcx>,
) -> Result<(i16, TyAndLayout<'tcx>), String> {
    if p.local == RETURN_PLACE && (slots.direct_result.is_some() || !slots.results.is_empty()) {
        return Err("direct return has no BP location".into());
    }
    let mut at = slots.offsets[p.local.as_usize()];
    let mut data = layout(tcx, body.local_decls[p.local].ty)?;
    let cx = LayoutCx::new(tcx, ty::TypingEnv::fully_monomorphized());
    for projection in p.projection {
        match projection {
            ProjectionElem::Downcast(_, variant) => data = data.for_variant(&cx, variant),
            ProjectionElem::Field(field, _) => {
                let foff = i16::try_from(data.fields.offset(field.as_usize()).bytes())
                    .map_err(|_| "field offset exceeds near frame")?;
                at = at.checked_add(foff).ok_or("field offset outside frame")?;
                data = data.field(&cx, field.as_usize());
            }
            ProjectionElem::ConstantIndex {
                offset,
                from_end: false,
                ..
            } => {
                let element = data.ty.builtin_index().ok_or("constant array index")?;
                data = layout(tcx, element)?;
                at = at
                    .checked_add(
                        i16::try_from(offset * data.size.bytes())
                            .map_err(|_| "constant index exceeds near frame")?,
                    )
                    .ok_or("constant index outside frame")?;
            }
            ProjectionElem::OpaqueCast(ty) | ProjectionElem::UnwrapUnsafeBinder(ty) => {
                data = layout(tcx, ty)?;
            }
            ProjectionElem::Wrap(_) => {}
            _ => return Err(format!("unsupported place {p:?}")),
        }
    }
    Ok((at, data))
}

pub fn tag_value<'tcx>(
    layout: TyAndLayout<'tcx>,
    tcx: TyCtxt<'tcx>,
    variant: VariantIdx,
) -> Option<(i16, u64, u128)> {
    match &layout.variants {
        Variants::Multiple {
            tag,
            tag_encoding,
            tag_field,
            ..
        } => {
            let value = match tag_encoding {
                TagEncoding::Direct => {
                    layout
                        .ty
                        .discriminant_for_variant(tcx, variant)
                        .unwrap()
                        .val
                }
                TagEncoding::Niche {
                    untagged_variant,
                    niche_variants,
                    niche_start,
                } => {
                    if *untagged_variant == variant {
                        return None;
                    }
                    (variant.as_u32() - niche_variants.start.as_u32()) as u128 + niche_start
                }
            };
            Some((
                layout.fields.offset(tag_field.as_usize()).bytes() as i16,
                tag.size(&tcx).bytes(),
                value,
            ))
        }
        _ => None,
    }
}
