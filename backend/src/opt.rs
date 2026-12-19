//! Lightweight intraprocedural constant propagation and dead basic-block pruning.
//!
//! Primarily eliminates codegen-time constant branches (`Operand::RuntimeChecks`,
//! `intrinsics::ub_checks`, `core::ub_checks::check_language_ub`, `likely`/`unlikely`,
//! `size_of`, `needs_drop`, and const-eval'd `SwitchInt`/`Assert` guards) so dead
//! UB-precondition panic blocks, their callees, and their RODATA strings are never
//! emitted into 16-bit DOS binaries.

use crate::integer::{Interval, Op, Width};
use crate::layout::{is_signed, layout};
use crate::narrow::Reduction;
use crate::saves::Saves;
use rustc_middle::mir::{
    BasicBlock, BinOp, Body, CastKind, Local, NonDivergingIntrinsic, Operand, Place,
    ProjectionElem, RETURN_PLACE, Rvalue, StatementKind, TerminatorKind, UnOp,
};
use rustc_middle::ty::{self, Instance, InstanceKind, ShimKind, TyCtxt};
use std::collections::{HashMap, VecDeque};

use crate::flow::{Demand, Facts, Val, canonical_targets, copy_owners};

/// Target policy is selected from rustc's *effective* per-crate setting.
/// This also works for Cargo overrides, dependencies, and direct rustc use.
#[derive(Clone, Copy)]
pub struct Tuning {
    pub name: &'static str,
    pub peephole_rounds: usize,
    pub unroll_shift: u8,
    pub speed: bool,
    pub min_size: bool,
}

impl Tuning {
    pub fn for_crate(tcx: TyCtxt<'_>) -> Self {
        use rustc_session::config::OptLevel::*;
        let (name, peephole_rounds, unroll_shift) = match tcx.sess.opts.optimize {
            No => ("0", 0, 2),
            Less => ("1", 1, 2),
            More => ("2", 3, 4),
            Aggressive => ("3", 5, 7),
            Size => ("s", 4, 2),
            SizeMin => ("z", 8, 2),
        };
        Self {
            name,
            peephole_rounds,
            unroll_shift,
            speed: matches!(tcx.sess.opts.optimize, More | Aggressive),
            min_size: tcx.sess.opts.optimize == SizeMin,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum FoldedTerm {
    Normal,
    Goto(BasicBlock),
    AlwaysAbort,
}

/// Fused single-use statement immediately feeding a block's `SwitchInt` or `Assert` terminator.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum FusedStmt {
    /// `tmp = a <cmp> b` feeding `SwitchInt` / `Assert`.
    Cmp(usize),
    /// `tmp = !cond` (bool) feeding `SwitchInt` / `Assert`.
    BoolNot(usize),
    /// `tmp = discriminant(src)` (<= 4B) feeding `SwitchInt`.
    Discriminant(usize),
}

impl FusedStmt {
    pub fn stmt_idx(self) -> usize {
        match self {
            FusedStmt::Cmp(i) | FusedStmt::BoolNot(i) | FusedStmt::Discriminant(i) => i,
        }
    }
}

type ConstantAssignments = HashMap<(BasicBlock, usize), u128>;

/// A proof of a constant is specific to a program point. Store the chosen
/// arithmetic plan together with the operand it still reads. Use analysis
/// and emission must agree so the discarded temporary needs no stack slot.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ScaleOutput {
    Integer,
    Pair,
    ValueOnly,
    FlagOnly,
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Scaled {
    pub plan: crate::wide::Scale,
    constant_lhs: bool,
    pub output: ScaleOutput,
}

impl Scaled {
    pub fn input<'a, 'tcx>(&self, a: &'a Operand<'tcx>, b: &'a Operand<'tcx>) -> &'a Operand<'tcx> {
        if self.constant_lhs { b } else { a }
    }
}

type Scales = HashMap<(BasicBlock, usize), Scaled>;

struct Selections {
    cpu: u16,
    tune: Tuning,
    constants: ConstantAssignments,
    bounds: ConstantAssignments,
    scales: Scales,
}

impl Selections {
    fn scale<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        body: &Body<'tcx>,
        binop: (BinOp, &Operand<'tcx>, &Operand<'tcx>),
        state: &Facts,
        addr_taken: &[bool],
    ) -> Option<Scaled> {
        use crate::wide::{ScaleOp, Wide};
        let (op, a, b) = binop;
        let operation = match op {
            BinOp::Mul | BinOp::MulUnchecked => ScaleOp::Mul,
            BinOp::Div => ScaleOp::Div,
            BinOp::Rem => ScaleOp::Rem,
            _ => return None,
        };
        let ty = a.ty(body, tcx);
        if !ty.is_integral() || b.ty(body, tcx) != ty {
            return None;
        }
        let bytes = layout(tcx, ty).ok()?.size.bytes();
        if !matches!(bytes, 8 | 16) {
            return None;
        }
        let wide = Wide::new((bytes / 2) as i16, self.cpu);
        let choose = |operand, constant_lhs| {
            let Val::Const(bits) = eval_operand(tcx, body, operand, state, addr_taken) else {
                return None;
            };
            let plan = wide.scale(operation, is_signed(ty), bits, self.tune.speed)?;
            Some(Scaled {
                plan,
                constant_lhs,
                output: ScaleOutput::Integer,
            })
        };
        choose(b, false).or_else(|| {
            if operation == ScaleOp::Mul {
                choose(a, true)
            } else {
                None
            }
        })
    }

    fn select(&mut self, key: (BasicBlock, usize), value: Option<Scaled>) {
        if let Some(plan) = value {
            self.scales.insert(key, plan);
        } else {
            self.scales.remove(&key);
        }
    }
}

/// Only core's inherent methods on a primitive wide integer, or the
/// corresponding compiler intrinsic. Never match a user-defined method
/// by spelling or a mangled symbol. A zero divisor always uses the call.
/// Inlining wrapping_{div,rem} may leave the (value, overflow) call intact.
fn scale_call<'a, 'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    func: &Operand<'tcx>,
    args: &'a [rustc_span::Spanned<Operand<'tcx>>],
    dst: Place<'tcx>,
) -> Option<(BinOp, &'a Operand<'tcx>, &'a Operand<'tcx>, bool)> {
    let [a, b] = args else { return None };
    let ty = a.node.ty(body, tcx);
    if !ty.is_integral()
        || b.node.ty(body, tcx) != ty
        || !matches!(layout(tcx, ty).ok()?.size.bytes(), 8 | 16)
    {
        return None;
    }
    let (id, _) = crate::layout::operand_fn_def(tcx, func.ty(body, tcx), func)?;
    if id.krate != tcx.lang_items().sized_trait()?.krate {
        return None;
    }
    let (op, tuple) = match tcx.opt_item_name(id)?.as_str() {
        "wrapping_mul" => (BinOp::Mul, false),
        "wrapping_div" => (BinOp::Div, false),
        "wrapping_rem" => (BinOp::Rem, false),
        "overflowing_div" => (BinOp::Div, true),
        "overflowing_rem" => (BinOp::Rem, true),
        _ => return None,
    };
    if tcx.intrinsic(id).is_none() {
        let parent = tcx.inherent_impl_of_assoc(id)?;
        if tcx
            .type_of(parent)
            .instantiate_identity()
            .skip_normalization()
            != ty
        {
            return None;
        }
    }
    let out = dst.ty(body, tcx).ty;
    if tuple {
        let ty::Tuple(fields) = out.kind() else {
            return None;
        };
        if !dst.projection.is_empty()
            || layout(tcx, out).ok()?.align.bytes() > 2
            || fields.len() != 2
            || fields[0] != ty
            || !fields[1].is_bool()
        {
            return None;
        }
    } else if out != ty {
        return None;
    }
    Some((op, &a.node, &b.node, tuple))
}

type Reductions = HashMap<(BasicBlock, usize), Reduction>;

pub struct CfgPlan {
    pub scales: Scales,
    pub reductions: Reductions,
    /// Final pure integer results, keyed by MIR position. Recomputed on every
    /// SCCP revisit so a later predecessor can invalidate a provisional fact.
    pub constants: ConstantAssignments,
    pub live_bbs: Vec<BasicBlock>,
    pub folded: Vec<FoldedTerm>,
    pub addr_taken: Vec<bool>,
    pub local_uses: Vec<u32>,
    /// Loop-weighted access counts (reads + writes, 8x weight inside loops) for slot/reg priority.
    pub weighted_uses: Vec<u32>,
    /// Jump-threading map: maps any `BasicBlock` to its canonical target after bypassing empty forwarders.
    pub redirect: Vec<BasicBlock>,
    /// Safe SSA copy propagation map: `copy_alias[dst] = Some(root_src)` means every access to `dst`
    /// aliases `root_src` and `dst`'s single copy assignment is elided.
    pub copy_alias: Vec<Option<Local>>,
    /// Sign of the original input when a unique assignment extends a byte
    /// or word to 32 bits. The 16-bit multiply selector uses the low word.
    pub extended_word: Vec<Option<bool>>,
    /// Locals that do not need stack storage (dead, copy-aliased, fused temps, or non-param reg-allocated locals).
    pub skip_slot: Vec<bool>,
    /// Width in bytes when the last assignment itself produces the ABI return registers.
    pub direct_result: Option<u8>,
    /// Per-block fused statement index (if any) eliminated into the block's terminator.
    pub fused_stmt: Vec<Option<FusedStmt>>,
    /// Per-local register allocation (`None` = stack, `Some(7)` = `DI`/`EDI`, `Some(6)` = `SI`/`ESI`).
    pub reg_alloc: Vec<Option<u8>>,
    /// True if the register-allocated local occupies a 32-bit `EDI`/`ESI` register (`cpu == 386` only).
    pub reg_is32: Vec<bool>,
    /// Non-address-taken scalar locals can share a BP slot with another
    /// local of the same storage size at disjoint instruction points.
    pub slot_leader: Vec<usize>,
    /// Private scalar slots and the residents needed by any successor.
    pub private_slots: Vec<(usize, u8)>,
    pub live_slot_out: Vec<Vec<usize>>,
    /// Allocated index registers that no successor reads, after all terminator
    /// effects (including the destination of a call).
    pub dead_indices: Vec<u8>,
    /// Width of each resident live across this call, including addresses
    /// needed to store a projected return value.
    pub reg_live_after_term: Vec<Saves>,
}

/// Keep the ABI result in AX or DX:AX if every write is a whole scalar
/// immediately followed by a return. A final unconditional jump to an
/// empty return block is allowed. No intervening emitted code may clobber
/// the result, even when different predecessors supply different values.
fn direct_result<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    folded: &[FoldedTerm],
    redirect: &[BasicBlock],
    reads: &[(BasicBlock, usize)],
    writes: &[(BasicBlock, usize)],
) -> Option<u8> {
    let ty = body.return_ty();
    if !(ty.is_integral()
        || ty.is_bool()
        || ty.is_char()
        || ty.is_any_ptr()
        || ty.is_fn_ptr()
        || ty.is_floating_point())
        || writes.is_empty()
        || reads.is_empty()
    {
        return None;
    }
    let bytes = layout(tcx, ty).ok()?.size.bytes();
    if !matches!(bytes, 1 | 2 | 4) {
        return None;
    }
    let returns = |bb: BasicBlock| {
        folded[bb.as_usize()] == FoldedTerm::Normal
            && matches!(
                body.basic_blocks[bb].terminator.kind,
                TerminatorKind::Return
            )
    };
    let empty_return = |target: BasicBlock| {
        let bb = redirect[target.as_usize()];
        returns(bb)
            && body.basic_blocks[bb]
                .statements
                .iter()
                .all(|s| is_noop_stmt(&s.kind))
    };
    if !reads
        .iter()
        .all(|&(bb, pos)| returns(bb) && pos == body.basic_blocks[bb].statements.len())
    {
        return None;
    }
    for &(bb, pos) in writes {
        let data = &body.basic_blocks[bb];
        if let Some(stmt) = data.statements.get(pos) {
            let StatementKind::Assign(assign) = &stmt.kind else {
                return None;
            };
            if !assign.0.projection.is_empty()
                || !data.statements[pos + 1..]
                    .iter()
                    .all(|s| is_noop_stmt(&s.kind))
            {
                return None;
            }
            match &assign.1 {
                Rvalue::Use(..)
                | Rvalue::CopyForDeref(..)
                | Rvalue::Ref(..)
                | Rvalue::RawPtr(..)
                | Rvalue::Cast(CastKind::IntToInt, ..)
                | Rvalue::UnaryOp(..) => {}
                Rvalue::BinaryOp(op, ops) => {
                    let lhs = ops.0.ty(body, tcx);
                    let wide_compare = lhs.is_integral()
                        && Tuning::for_crate(tcx).peephole_rounds != 0
                        && crate::layout::wide_relation(*op).is_some();
                    if !(lhs.is_bool() || lhs.is_integral() || lhs.is_char())
                        || (!wide_compare && layout(tcx, lhs).ok()?.size.bytes() > 4)
                    {
                        return None;
                    }
                }
                _ => return None,
            }
            let at_end = match folded[bb.as_usize()] {
                FoldedTerm::Normal => {
                    returns(bb)
                        || matches!(
                            data.terminator.kind, TerminatorKind::Goto { target, .. } if empty_return(target)
                        )
                }
                FoldedTerm::Goto(t) => empty_return(t),
                FoldedTerm::AlwaysAbort => false,
            };
            if !at_end {
                return None;
            }
        } else {
            let TerminatorKind::Call {
                destination,
                target: Some(t),
                func,
                args: operands,
                ..
            } = &data.terminator.kind
            else {
                return None;
            };
            if !destination.projection.is_empty()
                || !empty_return(*t)
                || folded[bb.as_usize()] != FoldedTerm::Normal
            {
                return None;
            }
            // Intrinsics can write via an address instead of returning in registers.
            if let Some((id, args)) = crate::layout::operand_fn_def(tcx, func.ty(body, tcx), func) {
                let env = ty::TypingEnv::fully_monomorphized();
                let inst = Instance::try_resolve(tcx, env, id, args).ok()??;
                if let InstanceKind::Intrinsic(intr) = inst.def
                    && (!crate::intrinsics::scalar_integer_intrinsic(tcx.item_name(intr).as_str())
                        || layout(tcx, operands.first()?.node.ty(body, tcx))
                            .ok()?
                            .size
                            .bytes()
                            > 4)
                {
                    return None;
                }
            }
        }
    }
    Some(bytes as u8)
}

impl CfgPlan {
    #[inline]
    pub fn resolve_bb(&self, bb: BasicBlock) -> BasicBlock {
        self.redirect[bb.as_usize()]
    }
}

pub fn is_noop_stmt(kind: &StatementKind<'_>) -> bool {
    matches!(
        kind,
        StatementKind::StorageLive(_)
            | StatementKind::StorageDead(_)
            | StatementKind::StorageAlloc(_)
            | StatementKind::FakeRead(_)
            | StatementKind::PlaceMention(_)
            | StatementKind::AscribeUserType(_, _)
            | StatementKind::Coverage(_)
            | StatementKind::ConstEvalCounter
            | StatementKind::BackwardIncompatibleDropHint { .. }
            | StatementKind::Nop
    ) || matches!(
        kind,
        StatementKind::Intrinsic(intr) if matches!(intr.as_ref(), NonDivergingIntrinsic::Assume(_))
    )
}

pub fn is_skippable_dead_rvalue(r: &Rvalue<'_>) -> bool {
    match r {
        Rvalue::BinaryOp(op, _) => !matches!(op, BinOp::Div | BinOp::Rem),
        Rvalue::Discriminant(_) => false,
        _ => true,
    }
}

pub enum FoldedCoreCall {
    Const(u128),
    Noop,
    Abort,
}

pub fn classify_core_call<'tcx>(
    tcx: TyCtxt<'tcx>,
    instance: Instance<'tcx>,
) -> Option<FoldedCoreCall> {
    let id = instance.def_id();
    if tcx.crate_name(id.krate).as_str() != "core" {
        return None;
    }
    let name = tcx.opt_item_name(id)?;
    let env = ty::TypingEnv::fully_monomorphized();
    match name.as_str() {
        "check_language_ub" => Some(FoldedCoreCall::Const(u128::from(tcx.sess.ub_checks()))),
        "assert_unchecked" if !tcx.sess.ub_checks() => Some(FoldedCoreCall::Noop),
        "unreachable_unchecked" if !tcx.sess.ub_checks() => Some(FoldedCoreCall::Abort),
        "size_of" if instance.args.len() == 1 => layout(tcx, instance.args.type_at(0))
            .ok()
            .map(|l| FoldedCoreCall::Const(l.size.bytes() as u128)),
        "align_of" if instance.args.len() == 1 => layout(tcx, instance.args.type_at(0))
            .ok()
            .map(|l| FoldedCoreCall::Const(l.align.bytes() as u128)),
        "needs_drop" if instance.args.len() == 1 => Some(FoldedCoreCall::Const(u128::from(
            instance.args.type_at(0).needs_drop(tcx, env),
        ))),
        _ => None,
    }
}

fn eval_operand<'tcx>(
    tcx: TyCtxt<'tcx>,
    _body: &Body<'tcx>,
    op: &Operand<'tcx>,
    state: &Facts,
    addr_taken: &[bool],
) -> Val {
    let env = ty::TypingEnv::fully_monomorphized();
    match op {
        Operand::RuntimeChecks(rc) => Val::Const(u128::from(rc.value(tcx.sess))),
        Operand::Constant(c) => {
            let cty = c.const_.ty();
            if cty.is_floating_point() {
                return Val::Unknown;
            }
            let Ok(l) = layout(tcx, cty) else {
                return Val::Unknown;
            };
            if Width::new(l.size.bytes()).is_none() {
                return Val::Unknown;
            }
            match c.const_.try_eval_scalar_int(tcx, env) {
                Some(s) => Val::Const(s.to_bits_unchecked()),
                None => Val::Unknown,
            }
        }
        Operand::Copy(p) | Operand::Move(p) => {
            if p.projection.is_empty() && !addr_taken[p.local.as_usize()] {
                state.get(p.local.as_usize())
            } else {
                Val::Unknown
            }
        }
    }
}

fn integer_op(op: BinOp) -> Option<Op> {
    Some(match op {
        BinOp::Eq => Op::Eq,
        BinOp::Ne => Op::Ne,
        BinOp::Lt => Op::Lt,
        BinOp::Le => Op::Le,
        BinOp::Gt => Op::Gt,
        BinOp::Ge => Op::Ge,
        BinOp::BitAnd => Op::And,
        BinOp::BitOr => Op::Or,
        BinOp::BitXor => Op::Xor,
        BinOp::Add | BinOp::AddUnchecked => Op::Add,
        BinOp::Sub | BinOp::SubUnchecked => Op::Sub,
        BinOp::Mul | BinOp::MulUnchecked => Op::Mul,
        BinOp::Div => Op::Div,
        BinOp::Rem => Op::Rem,
        BinOp::Shl | BinOp::ShlUnchecked => Op::Shl,
        BinOp::Shr | BinOp::ShrUnchecked => Op::Shr,
        _ => return None,
    })
}

/// Flow-independent envelopes for unborrowed locations with one defining
/// assignment. A source whose definition is later (including a back edge)
/// contributes only its full type range. No path assumption is needed.
struct UnsignedBounds {
    values: HashMap<Local, Interval>,
}

impl UnsignedBounds {
    fn operand<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        body: &Body<'tcx>,
        op: &Operand<'tcx>,
    ) -> Option<Interval> {
        let ty = op.ty(body, tcx);
        if let Operand::Constant(c) = op
            && (ty.is_integral() || ty.is_bool())
            && let Some(v) = c
                .const_
                .try_eval_scalar_int(tcx, ty::TypingEnv::fully_monomorphized())
        {
            return Some(Interval::point(v.to_bits_unchecked()));
        }
        if ty.is_bool() {
            return Some(Interval { lo: 0, hi: 1 });
        }
        if !matches!(ty.kind(), ty::Uint(_)) {
            return None;
        }
        if let Operand::Copy(p) | Operand::Move(p) = op
            && p.projection.is_empty()
            && let Some(&bound) = self.values.get(&p.local)
        {
            return Some(bound);
        }
        Some(Width::new(layout(tcx, ty).ok()?.size.bytes())?.domain())
    }

    fn infer<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        body: &Body<'tcx>,
        r: &Rvalue<'tcx>,
    ) -> Option<Interval> {
        match r {
            Rvalue::Use(op, _) => self.operand(tcx, body, op),
            Rvalue::Cast(CastKind::IntToInt, op, ty) if matches!(ty.kind(), ty::Uint(_)) => {
                let w = Width::new(layout(tcx, *ty).ok()?.size.bytes())?;
                let src = op.ty(body, tcx);
                if !matches!(src.kind(), ty::Uint(_) | ty::Bool) {
                    return None;
                }
                Some(w.project(self.operand(tcx, body, op)?))
            }
            Rvalue::BinaryOp(kind, operands) => {
                let op = integer_op(*kind)?;
                let (x, y) = &**operands;
                let lhs = x.ty(body, tcx);
                if !matches!(lhs.kind(), ty::Uint(_)) {
                    return None;
                }
                if !matches!(op, Op::Shl | Op::Shr) && y.ty(body, tcx) != lhs {
                    return None;
                }
                let width = Width::new(layout(tcx, lhs).ok()?.size.bytes())?;
                width.infer(op, self.operand(tcx, body, x)?, self.operand(tcx, body, y)?)
            }
            _ => None,
        }
    }

    /// Verify the final certificate in block-number order. A rustc visitor
    /// checks writes and address escapes independently of the producer. Each
    /// transfer must preserve the published interval even on a later visit.
    fn verify<'tcx>(
        &self,
        tcx: TyCtxt<'tcx>,
        body: &Body<'tcx>,
        claims: &ConstantAssignments,
    ) -> Result<(), String> {
        use rustc_middle::mir::visit::{
            MutatingUseContext, PlaceContext, VisitPlacesWith, Visitor,
        };

        let mut counts = HashMap::<Local, usize>::new();
        let mut visitor = VisitPlacesWith(|p: Place<'tcx>, context: PlaceContext| {
            if self.values.contains_key(&p.local)
                && (context.is_mutating_use() || context.may_observe_address())
            {
                let n = counts.entry(p.local).or_default();
                if p.projection.is_empty()
                    && matches!(
                        context,
                        PlaceContext::MutatingUse(MutatingUseContext::Store)
                    )
                {
                    *n = n.saturating_add(1);
                } else {
                    *n = usize::MAX;
                }
            }
        });
        for (bb, data) in body.basic_blocks.iter_enumerated() {
            visitor.visit_basic_block_data(bb, data);
        }
        for (&local, &limit) in &self.values {
            let ty = body.local_decls[local].ty;
            let valid = local.as_usize() > body.arg_count
                && matches!(ty.kind(), ty::Uint(_))
                && counts.get(&local) == Some(&1)
                && layout(tcx, ty)
                    .ok()
                    .and_then(|l| Width::new(l.size.bytes()))
                    .is_some_and(|w| limit.lo <= limit.hi && limit.hi <= w.domain().hi);
            if !valid {
                return Err(format!("invalid unsigned range owner {local:?}: {limit:?}"));
            }
        }
        let mut checked = (0, 0);
        for (bb, data) in body.basic_blocks.iter_enumerated() {
            for (pos, stmt) in data.statements.iter().enumerate() {
                let StatementKind::Assign(a) = &stmt.kind else {
                    continue;
                };
                let (dst, r) = &**a;
                if let Some(limit) = self.values.get(&dst.local) {
                    if !self
                        .infer(tcx, body, r)
                        .is_some_and(|v| limit.lo <= v.lo && v.lo <= v.hi && v.hi <= limit.hi)
                    {
                        return Err(format!(
                            "unsigned transfer escapes {limit:?} at {bb:?}:{pos}"
                        ));
                    }
                    checked.0 += 1;
                }
                if let Some(&result) = claims.get(&(bb, pos)) {
                    let valid = || {
                        let Rvalue::BinaryOp(kind, pair) = r else {
                            return None;
                        };
                        let (x, y) = &**pair;
                        let ty = x.ty(body, tcx);
                        if !dst.projection.is_empty()
                            || !body.local_decls[dst.local].ty.is_bool()
                            || !matches!(ty.kind(), ty::Uint(_))
                            || y.ty(body, tcx) != ty
                        {
                            return None;
                        }
                        let w = Width::new(layout(tcx, ty).ok()?.size.bytes())?;
                        Some(w.certifies(
                            integer_op(*kind)?,
                            self.operand(tcx, body, x)?,
                            self.operand(tcx, body, y)?,
                            result,
                        ))
                    };
                    if valid() != Some(true) {
                        return Err(format!(
                            "unsupported range decision {result} at {bb:?}:{pos}"
                        ));
                    }
                    checked.1 += 1;
                }
            }
        }
        if checked != (self.values.len(), claims.len()) {
            return Err("unsigned range certificate has unmatched sites".into());
        }
        Ok(())
    }
}

fn is_comparison(r: &Rvalue<'_>) -> bool {
    matches!(
        r,
        Rvalue::BinaryOp(
            BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge,
            _
        )
    )
}

fn is_reducible(r: &Rvalue<'_>) -> bool {
    matches!(
        r,
        Rvalue::BinaryOp(
            BinOp::Div | BinOp::Rem | BinOp::Mul | BinOp::MulUnchecked,
            _
        )
    )
}

/// The only incoming edge to this site must be the success edge of the
/// immediately preceding zero test, on the same unborrowed local. Keep the
/// original assertion and its failure path. Reject joins and entry blocks.
fn asserted_nonzero<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    site: (BasicBlock, usize),
    ranges: &UnsignedBounds,
    operand: &Operand<'tcx>,
) -> bool {
    let (bb, pos) = site;
    if bb.as_usize() == 0 || pos != 0 {
        return false;
    }
    let (Operand::Copy(place) | Operand::Move(place)) = operand else {
        return false;
    };
    if !place.projection.is_empty() || !ranges.values.contains_key(&place.local) {
        return false;
    }
    let [prev] = body.basic_blocks.predecessors()[bb].as_slice() else {
        return false;
    };
    let data = &body.basic_blocks[*prev];
    let TerminatorKind::Assert {
        cond: Operand::Copy(flag) | Operand::Move(flag),
        expected,
        target,
        ..
    } = &data.terminator.kind
    else {
        return false;
    };
    if *prev == bb || *target != bb || !flag.projection.is_empty() {
        return false;
    }
    let Some(stmt) = data.statements.last() else {
        return false;
    };
    let StatementKind::Assign(assign) = &stmt.kind else {
        return false;
    };
    let (dst, Rvalue::BinaryOp(op, pair)) = &**assign else {
        return false;
    };
    if dst != flag || !matches!((op, expected), (BinOp::Eq, false) | (BinOp::Ne, true)) {
        return false;
    }
    let ((Operand::Copy(test), Operand::Constant(zero))
    | (Operand::Constant(zero), Operand::Copy(test))) = &**pair
    else {
        return false;
    };
    test == place
        && zero
            .const_
            .try_eval_scalar_int(tcx, ty::TypingEnv::fully_monomorphized())
            .is_some_and(|v| v.to_bits_unchecked() == 0)
}

fn reduction<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    cpu: u16,
    ranges: &UnsignedBounds,
    site: (BasicBlock, usize),
    r: &Rvalue<'tcx>,
) -> Option<Reduction> {
    let Rvalue::BinaryOp(kind, pair) = r else {
        return None;
    };
    let (x, d) = &**pair;
    let ty = x.ty(body, tcx);
    if !matches!(ty.kind(), ty::Uint(_)) || d.ty(body, tcx) != ty {
        return None;
    }
    let bytes = layout(tcx, ty).ok()?.size.bytes();
    let mut digit = ranges.operand(tcx, body, d)?;
    if matches!(kind, BinOp::Div | BinOp::Rem)
        && bytes >= 4
        && digit.lo == 0
        && digit.hi > 0
        && asserted_nonzero(tcx, body, site, ranges, d)
    {
        digit.lo = 1;
    }
    let plan = Reduction::select(
        bytes,
        cpu,
        integer_op(*kind)?,
        ranges.operand(tcx, body, x)?,
        digit,
    )?;
    if matches!(plan, Reduction::Digits(_))
        && (matches!(x, Operand::Constant(_)) || matches!(d, Operand::Constant(_)))
    {
        return None;
    }
    Some(plan)
}

/// Produce a proof result per comparison or arithmetic site. Only these small results
/// survive into SCCP. A branch still goes through the ordinary MIR folding
/// path, including its assertion polarity and its abort edge.
fn bounded_operations<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    addr_taken: &[bool],
    cpu: u16,
    audit: bool,
) -> Result<(ConstantAssignments, Reductions), String> {
    let mut decisions = ConstantAssignments::new();
    let mut reductions = Reductions::new();
    let order = body.basic_blocks.reverse_postorder();
    if !order.iter().any(|&b| {
        body.basic_blocks[b]
            .statements
            .iter()
            .any(|s| matches!(&s.kind, StatementKind::Assign(a) if is_comparison(&a.1) || is_reducible(&a.1)))
    }) {
        return Ok((decisions, reductions));
    }
    let mut writes = vec![0u8; body.local_decls.len()];
    writes[..=body.arg_count].fill(2);
    for data in body.basic_blocks.iter() {
        for stmt in &data.statements {
            match &stmt.kind {
                StatementKind::Assign(a) => {
                    let n = &mut writes[a.0.local.as_usize()];
                    *n = n.saturating_add(1);
                }
                StatementKind::SetDiscriminant { place, .. } => writes[place.local.as_usize()] = 2,
                _ => {}
            }
        }
        match &data.terminator.kind {
            TerminatorKind::Call { destination, .. } => writes[destination.local.as_usize()] = 2,
            TerminatorKind::Yield { resume_arg, .. } => writes[resume_arg.local.as_usize()] = 2,
            _ => {}
        }
    }
    let mut ranges = UnsignedBounds {
        values: HashMap::new(),
    };
    for &bb in order {
        for (pos, stmt) in body.basic_blocks[bb].statements.iter().enumerate() {
            let StatementKind::Assign(a) = &stmt.kind else {
                continue;
            };
            let (dst, r) = &**a;
            let i = dst.local.as_usize();
            if addr_taken[i] || !dst.projection.is_empty() {
                continue;
            }
            if is_reducible(r)
                && let Some(plan) = reduction(tcx, body, cpu, &ranges, (bb, pos), r)
            {
                reductions.insert((bb, pos), plan);
            }
            if is_comparison(r) {
                if let Some(result) = ranges.infer(tcx, body, r).and_then(Interval::singleton) {
                    decisions.insert((bb, pos), result);
                }
            } else if writes[i] == 1
                && let ty::Uint(_) = body.local_decls[dst.local].ty.kind()
                && let Some(bound) = ranges.infer(tcx, body, r)
            {
                let ty = body.local_decls[dst.local].ty;
                if let Some(width) = layout(tcx, ty)
                    .ok()
                    .and_then(|l| Width::new(l.size.bytes()))
                    && bound != width.domain()
                    && bound.hi <= width.domain().hi
                {
                    ranges.values.insert(dst.local, bound);
                }
            }
        }
    }
    if audit {
        ranges.verify(tcx, body, &decisions)?;
    }
    Ok((decisions, reductions))
}

fn eval_rvalue<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    r: &Rvalue<'tcx>,
    state: &Facts,
    addr_taken: &[bool],
) -> Val {
    match r {
        Rvalue::Use(op, _) | Rvalue::WrapUnsafeBinder(op, _) => {
            eval_operand(tcx, body, op, state, addr_taken)
        }
        Rvalue::CopyForDeref(p) => eval_operand(tcx, body, &Operand::Copy(*p), state, addr_taken),
        Rvalue::UnaryOp(kind @ (UnOp::Not | UnOp::Neg), op) => {
            let Val::Const(v) = eval_operand(tcx, body, op, state, addr_taken) else {
                return Val::Unknown;
            };
            let ty = op.ty(body, tcx);
            if ty.is_bool() && matches!(kind, UnOp::Not) {
                return Val::Const((v & 1) ^ 1);
            }
            if !ty.is_integral() {
                return Val::Unknown;
            }
            let Some(w) = layout(tcx, ty)
                .ok()
                .and_then(|l| Width::new(l.size.bytes()))
            else {
                return Val::Unknown;
            };
            let bits = if matches!(kind, UnOp::Not) {
                !v
            } else {
                v.wrapping_neg()
            };
            Val::Const(w.truncate(bits))
        }
        Rvalue::Cast(CastKind::IntToInt, op, to) => {
            let Val::Const(v) = eval_operand(tcx, body, op, state, addr_taken) else {
                return Val::Unknown;
            };
            let from = op.ty(body, tcx);
            let width = |t| layout(tcx, t).ok().and_then(|l| Width::new(l.size.bytes()));
            match (width(from), width(*to)) {
                (Some(src), Some(dst)) => Val::Const(src.cast(v, is_signed(from), dst)),
                _ => Val::Unknown,
            }
        }
        Rvalue::BinaryOp(op, ops) => {
            let (a, b) = &**ops;
            let (Val::Const(av), Val::Const(bv)) = (
                eval_operand(tcx, body, a, state, addr_taken),
                eval_operand(tcx, body, b, state, addr_taken),
            ) else {
                return Val::Unknown;
            };
            let aty = a.ty(body, tcx);
            let scalar = |t: ty::Ty<'tcx>| t.is_integral() || t.is_bool() || t.is_char();
            if !scalar(aty) || !scalar(b.ty(body, tcx)) {
                return Val::Unknown;
            }
            let Ok(l) = layout(tcx, aty) else {
                return Val::Unknown;
            };
            let Some(width) = Width::new(l.size.bytes()) else {
                return Val::Unknown;
            };
            let Some(op) = integer_op(*op) else {
                return Val::Unknown;
            };
            width
                .fold(op, is_signed(aty), av, bv)
                .map_or(Val::Unknown, Val::Const)
        }
        _ => Val::Unknown,
    }
}

fn eval_call_const<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    func: &Operand<'tcx>,
    args: &[rustc_span::Spanned<Operand<'tcx>>],
    state: &Facts,
    addr_taken: &[bool],
) -> Val {
    let env = ty::TypingEnv::fully_monomorphized();
    let Some((id, substs)) = super::layout::operand_fn_def(tcx, func.ty(body, tcx), func) else {
        return Val::Unknown;
    };
    let Ok(Some(inst)) = Instance::try_resolve(tcx, env, id, substs) else {
        return Val::Unknown;
    };
    match inst.def {
        InstanceKind::Intrinsic(intr_id) => match tcx.item_name(intr_id).as_str() {
            "ub_checks" => Val::Const(u128::from(tcx.sess.ub_checks())),
            "contract_checks" => Val::Const(u128::from(tcx.sess.contract_checks())),
            "is_val_statically_known" => Val::Const(0),
            "needs_drop" => Val::Const(u128::from(inst.args.type_at(0).needs_drop(tcx, env))),
            "size_of" => layout(tcx, inst.args.type_at(0))
                .map(|l| Val::Const(l.size.bytes() as u128))
                .unwrap_or(Val::Unknown),
            "align_of" => layout(tcx, inst.args.type_at(0))
                .map(|l| Val::Const(l.align.bytes() as u128))
                .unwrap_or(Val::Unknown),
            "likely" | "unlikely" => {
                if let Some(a0) = args.first() {
                    eval_operand(tcx, body, &a0.node, state, addr_taken)
                } else {
                    Val::Unknown
                }
            }
            _ => Val::Unknown,
        },
        _ => match classify_core_call(tcx, inst) {
            Some(FoldedCoreCall::Const(v)) => Val::Const(v),
            _ => Val::Unknown,
        },
    }
}

fn step_block<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    bb: BasicBlock,
    state: &mut Facts,
    addr_taken: &[bool],
    succs: &mut Vec<usize>,
    selected: &mut Selections,
) -> FoldedTerm {
    let data = &body.basic_blocks[bb];
    for (pos, stmt) in data.statements.iter().enumerate() {
        match &stmt.kind {
            StatementKind::Assign(assign) => {
                let (p, r) = &**assign;
                let idx = p.local.as_usize();
                if let Rvalue::BinaryOp(
                    op @ (BinOp::Mul | BinOp::MulUnchecked | BinOp::Div | BinOp::Rem),
                    ops,
                ) = r
                {
                    // Read pre-assignment facts, including for x = x * d.
                    // A newly reachable incoming edge can retract a scale.
                    let plan = selected.scale(tcx, body, (*op, &ops.0, &ops.1), state, addr_taken);
                    selected.select((bb, pos), plan);
                }
                if p.projection.is_empty() && !addr_taken[idx] {
                    let val = if is_comparison(r)
                        && let Some(&v) = selected.bounds.get(&(bb, pos))
                    {
                        Val::Const(v)
                    } else {
                        eval_rvalue(tcx, body, r, state, addr_taken)
                    };
                    if selected.tune.peephole_rounds > 0
                        && matches!(
                            r,
                            Rvalue::UnaryOp(..) | Rvalue::Cast(..) | Rvalue::BinaryOp(..)
                        )
                    {
                        let table = &mut selected.constants;
                        match val {
                            Val::Const(bits) => {
                                table.insert((bb, pos), bits);
                            }
                            Val::Unknown => {
                                table.remove(&(bb, pos));
                            }
                        }
                    }
                    state.set(idx, val);
                } else if !matches!(p.projection.first(), Some(ProjectionElem::Deref)) {
                    state.set(idx, Val::Unknown);
                }
            }
            StatementKind::SetDiscriminant { place, .. } => {
                if !matches!(place.projection.first(), Some(ProjectionElem::Deref)) {
                    state.set(place.local.as_usize(), Val::Unknown);
                }
            }
            StatementKind::StorageLive(l) | StatementKind::StorageDead(l) => {
                state.set(l.as_usize(), Val::Unknown);
            }
            _ => {}
        }
    }

    match &data.terminator.kind {
        TerminatorKind::Goto { target, .. } | TerminatorKind::Drop { target, .. } => {
            succs.push(target.as_usize());
        }
        TerminatorKind::FalseEdge { real_target, .. }
        | TerminatorKind::FalseUnwind { real_target, .. } => succs.push(real_target.as_usize()),
        TerminatorKind::Call {
            func,
            args,
            destination,
            target,
            ..
        } => {
            if target.is_some()
                && let Some((op, a, b, tuple)) = scale_call(tcx, body, func, args, *destination)
            {
                let plan = selected
                    .scale(tcx, body, (op, a, b), state, addr_taken)
                    .map(|s| Scaled {
                        output: if tuple {
                            ScaleOutput::Pair
                        } else {
                            ScaleOutput::Integer
                        },
                        ..s
                    });
                selected.select((bb, data.statements.len()), plan);
            }
            let idx = destination.local.as_usize();
            if destination.projection.is_empty() && !addr_taken[idx] {
                let res = eval_call_const(tcx, body, func, args, state, addr_taken);
                state.set(idx, res);
            } else if !matches!(destination.projection.first(), Some(ProjectionElem::Deref)) {
                state.set(idx, Val::Unknown);
            }
            succs.extend(target.iter().map(|b| b.as_usize()));
        }
        TerminatorKind::SwitchInt { discr, targets } => {
            if let Val::Const(v) = eval_operand(tcx, body, discr, state, addr_taken) {
                let dest = targets.target_for_value(v);
                succs.push(dest.as_usize());
                return FoldedTerm::Goto(dest);
            }
            succs.extend(targets.all_targets().iter().map(|b| b.as_usize()));
        }
        TerminatorKind::Assert {
            cond,
            expected,
            target,
            ..
        } => {
            if let Val::Const(v) = eval_operand(tcx, body, cond, state, addr_taken) {
                if (v != 0) != *expected {
                    return FoldedTerm::AlwaysAbort;
                }
                succs.push(target.as_usize());
                return FoldedTerm::Goto(*target);
            }
            succs.push(target.as_usize());
        }
        TerminatorKind::InlineAsm { operands, .. } => {
            for op in operands.iter() {
                if let rustc_middle::mir::InlineAsmOperand::Out { place: Some(p), .. }
                | rustc_middle::mir::InlineAsmOperand::InOut {
                    out_place: Some(p), ..
                } = op
                {
                    state.set(p.local.as_usize(), Val::Unknown);
                }
            }
            succs.extend(data.terminator.successors().map(|b| b.as_usize()));
        }
        _ => succs.extend(data.terminator.successors().map(|b| b.as_usize())),
    }
    FoldedTerm::Normal
}

#[derive(Default)]
pub struct FlowAudit {
    pub functions: usize,
    pub blocks: usize,
    pub edges: usize,
    pub constants: usize,
    pub bounds: usize,
    pub reductions: usize,
    pub transfers: usize,
    pub direct_returns: usize,
    pub scales: usize,
}

pub fn analyze_cfg<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    cpu: u16,
    audit: Option<&mut FlowAudit>,
) -> Result<CfgPlan, String> {
    let n_locals = body.local_decls.len();
    let n_bbs = body.basic_blocks.len();

    // 1. Mark any local whose stack-slot address is ever taken so we never assume it stays
    //    constant, copy-alias it, register-allocate it, or eliminate writes to it.
    //    Crucially, `&(*p).field` or `drop(*p)` reads the pointer value in `p` without taking
    //    `p`'s own stack address!
    let mut addr_taken = vec![false; n_locals];
    for data in body.basic_blocks.iter() {
        for stmt in &data.statements {
            if let StatementKind::Assign(assign) = &stmt.kind
                && let Rvalue::Ref(_, _, p) | Rvalue::RawPtr(_, p) | Rvalue::Reborrow(_, _, p) =
                    &assign.1
                && !matches!(p.projection.first(), Some(ProjectionElem::Deref))
            {
                addr_taken[p.local.as_usize()] = true;
            }
        }
        match &data.terminator.kind {
            TerminatorKind::Drop { place, .. } => {
                if !matches!(place.projection.first(), Some(ProjectionElem::Deref)) {
                    let drop_inst = Instance::resolve_drop_glue(tcx, place.ty(body, tcx).ty);
                    if !matches!(
                        drop_inst.def,
                        InstanceKind::Shim(ShimKind::DropGlue(_, None))
                    ) {
                        addr_taken[place.local.as_usize()] = true;
                    }
                }
            }
            TerminatorKind::InlineAsm { operands, .. } => {
                for op in operands.iter() {
                    match op {
                        rustc_middle::mir::InlineAsmOperand::Out { place: Some(p), .. }
                        | rustc_middle::mir::InlineAsmOperand::InOut {
                            out_place: Some(p), ..
                        } if !matches!(p.projection.first(), Some(ProjectionElem::Deref)) => {
                            addr_taken[p.local.as_usize()] = true;
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    // 2. Propagation. A block is requeued only when at least one fact
    // disappears. Save its last transfer result instead of executing it twice.
    let tune = Tuning::for_crate(tcx);
    let (bounds, reductions) = if tune.peephole_rounds != 0 && n_bbs > 0 {
        bounded_operations(tcx, body, &addr_taken, cpu, audit.is_some())?
    } else {
        (ConstantAssignments::new(), Reductions::new())
    };
    let mut selected = Selections {
        cpu,
        tune,
        constants: ConstantAssignments::new(),
        bounds,
        scales: Scales::new(),
    };
    let optimize = selected.tune.peephole_rounds > 0;
    let mut folded = vec![FoldedTerm::Normal; n_bbs];
    let mut live_bbs = Vec::with_capacity(n_bbs);
    if n_bbs != 0 {
        let order: Vec<_> = body
            .basic_blocks
            .reverse_postorder()
            .iter()
            .map(|bb| bb.as_usize())
            .collect();
        // Only the diagnostic build needs snapshots of final entries.
        let mut witness = audit.as_ref().map(|_| vec![None; n_bbs]);
        let live = crate::flow::propagate(
            n_bbs,
            n_locals,
            &order,
            |i| {
                body.basic_blocks[BasicBlock::from_usize(i)]
                    .terminator
                    .successors()
                    .map(|to| to.as_usize())
            },
            |i, state, succs| {
                if let Some(inputs) = &mut witness {
                    inputs[i] = Some(state.snapshot());
                }
                folded[i] = step_block(
                    tcx,
                    body,
                    BasicBlock::from_usize(i),
                    state,
                    &addr_taken,
                    succs,
                    &mut selected,
                );
            },
        );
        if let (Some(report), Some(inputs)) = (audit, witness) {
            // Replay each reachable block once, independently of scheduling.
            // Start with empty selection tables to catch stale specializations.
            let mut replay = Selections {
                cpu,
                tune: selected.tune,
                constants: ConstantAssignments::new(),
                bounds: selected.bounds.clone(),
                scales: Scales::new(),
            };
            let edges =
                crate::flow::check_certificate(n_locals, &inputs, &live, |i, state, succs| {
                    let bb = BasicBlock::from_usize(i);
                    let term = step_block(tcx, body, bb, state, &addr_taken, succs, &mut replay);
                    term == folded[i]
                })?;
            if replay.constants != selected.constants || replay.scales != selected.scales {
                return Err("stale constant or wide arithmetic plan after flow convergence".into());
            }
            report.functions += 1;
            report.blocks += live.iter().filter(|&&b| b).count();
            report.edges += edges;
            report.constants += replay.constants.len();
            report.bounds += replay
                .bounds
                .keys()
                .filter(|site| replay.constants.contains_key(site))
                .count();
            report.scales += replay.scales.len();
        }
        // Preserve layout and emission order independently of analysis order.
        for (bi, visited) in live.into_iter().enumerate() {
            if visited {
                live_bbs.push(BasicBlock::from_usize(bi));
            }
        }
    }
    let Selections {
        constants,
        mut scales,
        ..
    } = selected;

    // 3. Collect per-local write counts and exact read/write locations across `live_bbs`
    //    for sound SSA copy propagation.
    let mut local_writes = vec![0u32; n_locals];
    for w in local_writes.iter_mut().take(body.arg_count + 1).skip(1) {
        *w = 1;
    }
    // Per-local read positions: (bb, pos) where pos < stmts.len() is a statement, pos == stmts.len() is terminator.
    let mut read_locs: Vec<Vec<(BasicBlock, usize)>> = vec![Vec::new(); n_locals];
    let mut write_locs: Vec<Vec<(BasicBlock, usize)>> = vec![Vec::new(); n_locals];

    let record_place_read =
        |p: Place<'tcx>, bb: BasicBlock, pos: usize, rlocs: &mut [Vec<(BasicBlock, usize)>]| {
            rlocs[p.local.as_usize()].push((bb, pos));
            for elem in p.projection.iter() {
                if let ProjectionElem::Index(idx) = elem {
                    rlocs[idx.as_usize()].push((bb, pos));
                }
            }
        };
    let record_place_write = |p: Place<'tcx>,
                              bb: BasicBlock,
                              pos: usize,
                              rlocs: &mut [Vec<(BasicBlock, usize)>],
                              wlocs: &mut [Vec<(BasicBlock, usize)>],
                              writes: &mut [u32]| {
        if matches!(p.projection.first(), Some(ProjectionElem::Deref)) {
            rlocs[p.local.as_usize()].push((bb, pos));
        } else {
            writes[p.local.as_usize()] = writes[p.local.as_usize()].saturating_add(1);
            wlocs[p.local.as_usize()].push((bb, pos));
        }
        for elem in p.projection.iter() {
            if let ProjectionElem::Index(idx) = elem {
                rlocs[idx.as_usize()].push((bb, pos));
            }
        }
    };
    let record_op_read =
        |op: &Operand<'tcx>, bb: BasicBlock, pos: usize, rlocs: &mut [Vec<(BasicBlock, usize)>]| {
            if let Operand::Copy(p) | Operand::Move(p) = op {
                record_place_read(*p, bb, pos, rlocs);
            }
        };

    for &bb in &live_bbs {
        let data = &body.basic_blocks[bb];
        for (si, stmt) in data.statements.iter().enumerate() {
            match &stmt.kind {
                StatementKind::Assign(assign) => {
                    let (dst, rhs) = &**assign;
                    record_place_write(
                        *dst,
                        bb,
                        si,
                        &mut read_locs,
                        &mut write_locs,
                        &mut local_writes,
                    );
                    if constants.contains_key(&(bb, si)) {
                        continue;
                    }
                    match rhs {
                        Rvalue::Use(op, _)
                        | Rvalue::WrapUnsafeBinder(op, _)
                        | Rvalue::Repeat(op, _)
                        | Rvalue::UnaryOp(_, op)
                        | Rvalue::Cast(_, op, _) => record_op_read(op, bb, si, &mut read_locs),
                        Rvalue::BinaryOp(_, ops) => {
                            if let Some(s) = scales.get(&(bb, si)) {
                                record_op_read(s.input(&ops.0, &ops.1), bb, si, &mut read_locs);
                            } else if matches!(reductions.get(&(bb, si)), Some(Reduction::Zero)) {
                                continue;
                            } else if matches!(reductions.get(&(bb, si)), Some(Reduction::Dividend))
                            {
                                record_op_read(&ops.0, bb, si, &mut read_locs);
                            } else {
                                record_op_read(&ops.0, bb, si, &mut read_locs);
                                record_op_read(&ops.1, bb, si, &mut read_locs);
                            }
                        }
                        Rvalue::Aggregate(_, fields) => {
                            for op in fields.iter() {
                                record_op_read(op, bb, si, &mut read_locs);
                            }
                        }
                        Rvalue::CopyForDeref(p)
                        | Rvalue::Ref(_, _, p)
                        | Rvalue::RawPtr(_, p)
                        | Rvalue::Reborrow(_, _, p)
                        | Rvalue::Discriminant(p) => record_place_read(*p, bb, si, &mut read_locs),
                        Rvalue::ThreadLocalRef(_) => {}
                    }
                }
                StatementKind::SetDiscriminant { place, .. } => {
                    record_place_write(
                        **place,
                        bb,
                        si,
                        &mut read_locs,
                        &mut write_locs,
                        &mut local_writes,
                    );
                }
                StatementKind::Intrinsic(intr) => match intr.as_ref() {
                    NonDivergingIntrinsic::Assume(_) => {}
                    NonDivergingIntrinsic::CopyNonOverlapping(cno) => {
                        record_op_read(&cno.src, bb, si, &mut read_locs);
                        record_op_read(&cno.dst, bb, si, &mut read_locs);
                        record_op_read(&cno.count, bb, si, &mut read_locs);
                    }
                },
                _ => {}
            }
        }
        if folded[bb.as_usize()] != FoldedTerm::Normal {
            continue;
        }
        let tpos = data.statements.len();
        match &data.terminator.kind {
            TerminatorKind::Return => {
                read_locs[RETURN_PLACE.as_usize()].push((bb, tpos));
            }
            TerminatorKind::SwitchInt { discr, .. } => {
                record_op_read(discr, bb, tpos, &mut read_locs)
            }
            TerminatorKind::Assert { cond, .. } => record_op_read(cond, bb, tpos, &mut read_locs),
            TerminatorKind::Drop { place, .. } => {
                let drop_inst = Instance::resolve_drop_glue(tcx, place.ty(body, tcx).ty);
                if !matches!(
                    drop_inst.def,
                    InstanceKind::Shim(ShimKind::DropGlue(_, None))
                ) {
                    record_place_read(*place, bb, tpos, &mut read_locs);
                }
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } => {
                record_op_read(func, bb, tpos, &mut read_locs);
                if let Some(s) = scales.get(&(bb, tpos)) {
                    record_op_read(
                        s.input(&args[0].node, &args[1].node),
                        bb,
                        tpos,
                        &mut read_locs,
                    );
                } else {
                    for a in args.iter() {
                        record_op_read(&a.node, bb, tpos, &mut read_locs);
                    }
                }
                record_place_write(
                    *destination,
                    bb,
                    tpos,
                    &mut read_locs,
                    &mut write_locs,
                    &mut local_writes,
                );
            }
            TerminatorKind::TailCall { func, args, .. } => {
                record_op_read(func, bb, tpos, &mut read_locs);
                for a in args.iter() {
                    record_op_read(&a.node, bb, tpos, &mut read_locs);
                }
            }
            TerminatorKind::InlineAsm { operands, .. } => {
                for op in operands.iter() {
                    match op {
                        rustc_middle::mir::InlineAsmOperand::In { value, .. } => {
                            record_op_read(value, bb, tpos, &mut read_locs);
                        }
                        rustc_middle::mir::InlineAsmOperand::Out { place: Some(p), .. } => {
                            record_place_write(
                                *p,
                                bb,
                                tpos,
                                &mut read_locs,
                                &mut write_locs,
                                &mut local_writes,
                            )
                        }
                        rustc_middle::mir::InlineAsmOperand::InOut {
                            in_value,
                            out_place,
                            ..
                        } => {
                            record_op_read(in_value, bb, tpos, &mut read_locs);
                            if let Some(p) = out_place {
                                record_place_write(
                                    *p,
                                    bb,
                                    tpos,
                                    &mut read_locs,
                                    &mut write_locs,
                                    &mut local_writes,
                                );
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    // 4. Safe SSA Copy Propagation:
    //    `dst = copy/move src` (or `CopyForDeref(src)`) with identical erased type, neither
    //    address-taken, `dst` written once, and either:
    //    (A) `src` is an immutable incoming parameter (`local_writes[src] == 1`), OR
    //    (B) all reads of `dst` happen in the same BB strictly after `dst`'s def, and `src`
    //        is never written between `dst`'s def and `dst`'s last read (inclusive).
    // A wrapper often observes just the first field. Only a unique direct
    // projection of an unborrowed temporary can elide the other field.
    for (&(bb, _), s) in &mut scales {
        if s.output != ScaleOutput::Pair {
            continue;
        }
        let TerminatorKind::Call { destination, .. } = &body.basic_blocks[bb].terminator.kind
        else {
            continue;
        };
        let i = destination.local.as_usize();
        if i <= body.arg_count || addr_taken[i] || local_writes[i] != 1 {
            continue;
        }
        let &[(reader, pos)] = read_locs[i].as_slice() else {
            continue;
        };
        let Some(stmt) = body.basic_blocks[reader].statements.get(pos) else {
            continue;
        };
        let StatementKind::Assign(assign) = &stmt.kind else {
            continue;
        };
        if let Rvalue::Use(Operand::Copy(p) | Operand::Move(p), _) = &assign.1
            && p.local == destination.local
            && let [ProjectionElem::Field(field, _)] = &p.projection[..]
        {
            s.output = match field.as_usize() {
                0 => ScaleOutput::ValueOnly,
                1 => ScaleOutput::FlagOnly,
                _ => continue,
            };
        }
    }

    let mut copies = vec![None; n_locals];
    let mut extended_word = vec![None; n_locals];
    for di in body.arg_count + 1..n_locals {
        if addr_taken[di] || local_writes[di] != 1 {
            continue;
        }
        let (bb, pos) = write_locs[di][0];
        let Some(stmt) = body.basic_blocks[bb].statements.get(pos) else {
            continue;
        };
        let StatementKind::Assign(assign) = &stmt.kind else {
            continue;
        };
        let (dst, rhs) = &**assign;
        if !dst.projection.is_empty() {
            continue;
        }
        if optimize
            && cpu < 386
            && let Rvalue::Cast(CastKind::IntToInt, value, to) = rhs
            && to.is_integral()
            && layout(tcx, *to).is_ok_and(|l| l.size.bytes() == 4)
        {
            let from = value.ty(body, tcx);
            if from.is_integral()
                && layout(tcx, from).is_ok_and(|l| matches!(l.size.bytes(), 1 | 2))
            {
                extended_word[di] = Some(is_signed(from));
            }
            continue;
        }
        let src = match rhs {
            Rvalue::Use(Operand::Copy(s) | Operand::Move(s), _)
            | Rvalue::CopyForDeref(s)
            | Rvalue::Reborrow(_, _, s)
                if s.projection.is_empty() =>
            {
                s.local
            }
            _ => continue,
        };
        if src != dst.local
            && !addr_taken[src.as_usize()]
            && tcx.erase_and_anonymize_regions(body.local_decls[dst.local].ty)
                == tcx.erase_and_anonymize_regions(body.local_decls[src].ty)
        {
            copies[di] = Some(src.as_usize());
        }
    }
    let copy_alias: Vec<Option<Local>> =
        copy_owners(&copies, body.arg_count, &read_locs, &write_locs)
            .into_iter()
            .enumerate()
            .map(|(dst, owner)| (dst != owner).then(|| Local::from_usize(owner)))
            .collect();

    // 5. A back edge weights the interval from its header to its tail.
    // live_bbs is still in numeric order. Sweep the union once, even for
    // deeply nested loops or many edges with the same target.
    let mut weights = vec![0u32; n_bbs];
    let mut end_at = vec![0usize; n_bbs];
    for &bb in &live_bbs {
        let pos = bb.as_usize();
        weights[pos] = 1;
        let mut mark = |target: BasicBlock| {
            let start = target.as_usize();
            if start <= pos && weights[start] != 0 {
                end_at[start] = end_at[start].max(pos + 1);
            }
        };
        match folded[pos] {
            FoldedTerm::Goto(t) => mark(t),
            FoldedTerm::AlwaysAbort => {}
            FoldedTerm::Normal => body.basic_blocks[bb].terminator.successors().for_each(mark),
        }
    }
    let mut end = 0;
    for &bb in &live_bbs {
        let i = bb.as_usize();
        end = end.max(end_at[i]);
        if i < end {
            weights[i] = 8;
        }
    }

    // 6. Use the exact position lists above to find the transitive closure
    // of demanded pure assignments. No hard iteration limit or MIR rescans.
    let removable = |bb: BasicBlock, pos: usize| -> Option<usize> {
        let stmt = body.basic_blocks[bb].statements.get(pos)?;
        let StatementKind::Assign(a) = &stmt.kind else {
            return None;
        };
        let dst = a.0.local.as_usize();
        (a.0.projection.is_empty()
            && a.0.local != RETURN_PLACE
            && !addr_taken[dst]
            && is_skippable_dead_rvalue(&a.1))
        .then_some(dst)
    };
    let mut demand = Demand::new(n_locals);
    for (src, reads) in read_locs.iter().enumerate() {
        let input = copy_alias[src].map_or(src, |r| r.as_usize());
        for &(bb, pos) in reads {
            let w = weights[bb.as_usize()];
            if let Some(dst) = removable(bb, pos) {
                if copy_alias[dst].is_none() {
                    demand.depend(dst, input, w);
                }
            } else {
                demand.read(input, w);
            }
        }
    }
    let (local_uses, mut weighted_uses) = demand.finish();
    for (dst, writes) in write_locs.iter().enumerate() {
        if copy_alias[dst].is_some() {
            continue;
        }
        for &(bb, pos) in writes {
            if local_uses[dst] != 0 || removable(bb, pos).is_none() {
                weighted_uses[dst] = weighted_uses[dst].saturating_add(weights[bb.as_usize()]);
            }
        }
    }

    // 7. Identify fused single-use terminator statements (`Cmp`, `BoolNot`, `Discriminant`)
    //    so both `layout.rs` (slot compaction) and `mir.rs` (emission) agree identically.
    let mut fused_stmt: Vec<Option<FusedStmt>> = vec![None; n_bbs];
    for &bb in &live_bbs {
        if folded[bb.as_usize()] != FoldedTerm::Normal {
            continue;
        }
        let data = &body.basic_blocks[bb];
        let (dp, is_bool_term, is_switch_int) = match &data.terminator.kind {
            TerminatorKind::SwitchInt {
                discr: Operand::Copy(dp) | Operand::Move(dp),
                targets,
            } => {
                let mut it = targets.iter();
                let two_way_zero = matches!((it.next(), it.next()), (Some((0, _)), None));
                (*dp, two_way_zero, true)
            }
            TerminatorKind::Assert {
                cond: Operand::Copy(dp) | Operand::Move(dp),
                ..
            } => (*dp, true, false),
            _ => continue,
        };
        if !dp.projection.is_empty() {
            continue;
        }
        let dloc = copy_alias[dp.local.as_usize()].unwrap_or(dp.local);
        let di = dloc.as_usize();
        if dloc == RETURN_PLACE
            || addr_taken[di]
            || local_uses[di] != 1
            || copy_alias[dp.local.as_usize()].is_some()
        {
            continue;
        }
        let last_idx = data.statements.iter().rposition(|st| {
            if is_noop_stmt(&st.kind) {
                return false;
            }
            if let StatementKind::Assign(a) = &st.kind
                && a.0.projection.is_empty()
            {
                let li = a.0.local.as_usize();
                if copy_alias[li].is_some() {
                    return false;
                }
                if a.0.local != RETURN_PLACE
                    && !addr_taken[li]
                    && local_uses[li] == 0
                    && is_skippable_dead_rvalue(&a.1)
                {
                    return false;
                }
            }
            true
        });
        let Some(idx) = last_idx else {
            continue;
        };
        let StatementKind::Assign(assign) = &data.statements[idx].kind else {
            continue;
        };
        if assign.0 != dp || constants.contains_key(&(bb, idx)) {
            continue;
        }
        match &assign.1 {
            Rvalue::BinaryOp(op, ops)
                if is_bool_term
                    && matches!(
                        op,
                        BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge
                    ) =>
            {
                let aty = ops.0.ty(body, tcx);
                let ok = aty.is_floating_point()
                    || layout(tcx, aty).is_ok_and(|l| match l.size.bytes() {
                        1 | 2 | 4 => true,
                        8 | 16 => optimize && aty.is_integral(),
                        _ => false,
                    });
                if ok {
                    fused_stmt[bb.as_usize()] = Some(FusedStmt::Cmp(idx));
                }
            }
            Rvalue::UnaryOp(UnOp::Not, op) if is_bool_term && op.ty(body, tcx).is_bool() => {
                fused_stmt[bb.as_usize()] = Some(FusedStmt::BoolNot(idx));
            }
            Rvalue::Discriminant(src) if is_switch_int => {
                let discr_w = layout(tcx, dp.ty(body, tcx).ty)
                    .map(|l| l.size.bytes())
                    .unwrap_or(0);
                let src_ok = layout(tcx, src.ty(body, tcx).ty).is_ok();
                if src_ok && matches!(discr_w, 1 | 2 | 4) {
                    fused_stmt[bb.as_usize()] = Some(FusedStmt::Discriminant(idx));
                }
            }
            _ => {}
        }
    }

    // 8. Empty-block jump threading (`redirect`): bypass trivial Goto-only / no-op-Drop blocks
    //    (preserving `bb0` and breaking empty infinite-loop cycles on their lowest block id).
    let mut forwarder = vec![None; n_bbs];
    for &bb in &live_bbs {
        if bb.as_usize() == 0 {
            continue;
        }
        let data = &body.basic_blocks[bb];
        let all_skippable = data.statements.iter().enumerate().all(|(si, st)| {
            if is_noop_stmt(&st.kind) {
                return true;
            }
            if fused_stmt[bb.as_usize()].map(FusedStmt::stmt_idx) == Some(si) {
                return true;
            }
            if let StatementKind::Assign(a) = &st.kind
                && a.0.projection.is_empty()
            {
                let li = a.0.local.as_usize();
                if copy_alias[li].is_some() {
                    return true;
                }
                if a.0.local != RETURN_PLACE
                    && !addr_taken[li]
                    && local_uses[li] == 0
                    && is_skippable_dead_rvalue(&a.1)
                {
                    return true;
                }
            }
            false
        });
        if !all_skippable {
            continue;
        }
        let dest = match folded[bb.as_usize()] {
            FoldedTerm::Goto(t) => Some(t),
            FoldedTerm::AlwaysAbort => None,
            FoldedTerm::Normal => match &data.terminator.kind {
                TerminatorKind::Goto { target, .. } => Some(*target),
                TerminatorKind::FalseEdge { real_target, .. }
                | TerminatorKind::FalseUnwind { real_target, .. } => Some(*real_target),
                TerminatorKind::Drop { place, target, .. } => {
                    let drop_inst = Instance::resolve_drop_glue(tcx, place.ty(body, tcx).ty);
                    if matches!(
                        drop_inst.def,
                        InstanceKind::Shim(ShimKind::DropGlue(_, None))
                    ) {
                        Some(*target)
                    } else {
                        None
                    }
                }
                _ => None,
            },
        };
        if let Some(d) = dest
            && d != bb
        {
            forwarder[bb.as_usize()] = Some(d.as_usize());
        }
    }

    let redirect: Vec<_> = canonical_targets(&forwarder)
        .into_iter()
        .map(BasicBlock::from_usize)
        .collect();
    live_bbs.retain(|&bb| redirect[bb.as_usize()] == bb);
    live_bbs = order_live_bbs(body, &live_bbs, &folded, &redirect);

    // 9. Compute `skip_slot`: locals that need 0 bytes of stack frame storage.
    //    Conservative guarantee: mark `must_allocate[i] = true` for RETURN_PLACE, all args,
    //    any `addr_taken[i]`, any `local_uses[i] > 0` (except a fused-away temp whose sole
    //    read & writes are eliminated!), and any non-skipped write in remaining `live_bbs`.
    let mut must_allocate = vec![false; n_locals];
    if n_locals > 0 {
        must_allocate[RETURN_PLACE.as_usize()] = true;
    }
    for m in must_allocate.iter_mut().take(body.arg_count + 1).skip(1) {
        *m = true;
    }
    for i in 0..n_locals {
        if addr_taken[i] {
            must_allocate[i] = true;
        }
    }
    // Check if each fused local is ONLY read at its fused terminator and ONLY written at its fused stmt.
    let mut fused_only_locals = vec![false; n_locals];
    for &bb in &live_bbs {
        if let Some(fs) = fused_stmt[bb.as_usize()]
            && let StatementKind::Assign(assign) =
                &body.basic_blocks[bb].statements[fs.stmt_idx()].kind
        {
            let li = assign.0.local.as_usize();
            if li != RETURN_PLACE.as_usize()
                && !(1..=body.arg_count).contains(&li)
                && !addr_taken[li]
                && local_uses[li] == 1
                && local_writes[li] == 1
            {
                fused_only_locals[li] = true;
            }
        }
    }
    for i in 0..n_locals {
        if local_uses[i] > 0 && !fused_only_locals[i] && copy_alias[i].is_none() {
            must_allocate[i] = true;
        }
    }
    for &bb in &live_bbs {
        let data = &body.basic_blocks[bb];
        let fused_idx = fused_stmt[bb.as_usize()].map(FusedStmt::stmt_idx);
        for (si, stmt) in data.statements.iter().enumerate() {
            if Some(si) == fused_idx {
                continue;
            }
            match &stmt.kind {
                StatementKind::Assign(assign) => {
                    let (dst, rhs) = &**assign;
                    if dst.projection.is_empty() {
                        let di = dst.local.as_usize();
                        if copy_alias[di].is_some() {
                            continue;
                        }
                        if dst.local != RETURN_PLACE
                            && !addr_taken[di]
                            && local_uses[di] == 0
                            && is_skippable_dead_rvalue(rhs)
                        {
                            continue;
                        }
                        must_allocate[di] = true;
                    } else if !matches!(dst.projection.first(), Some(ProjectionElem::Deref)) {
                        must_allocate[dst.local.as_usize()] = true;
                    }
                }
                StatementKind::SetDiscriminant { place, .. }
                    if !matches!(place.projection.first(), Some(ProjectionElem::Deref)) =>
                {
                    must_allocate[place.local.as_usize()] = true;
                }
                _ => {}
            }
        }
        if folded[bb.as_usize()] != FoldedTerm::Normal {
            continue;
        }
        match &data.terminator.kind {
            TerminatorKind::Call { destination, .. } => {
                if !matches!(destination.projection.first(), Some(ProjectionElem::Deref)) {
                    must_allocate[destination.local.as_usize()] = true;
                }
            }
            TerminatorKind::InlineAsm { operands, .. } => {
                for op in operands.iter() {
                    match op {
                        rustc_middle::mir::InlineAsmOperand::Out { place: Some(p), .. }
                        | rustc_middle::mir::InlineAsmOperand::InOut {
                            out_place: Some(p), ..
                        } if !matches!(p.projection.first(), Some(ProjectionElem::Deref)) => {
                            must_allocate[p.local.as_usize()] = true;
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    let mut skip_slot: Vec<bool> = (0..n_locals)
        .map(|i| copy_alias[i].is_some() || !must_allocate[i])
        .collect();

    let ret = RETURN_PLACE.as_usize();
    let direct_result = if addr_taken[ret] {
        None
    } else {
        direct_result(
            tcx,
            body,
            &folded,
            &redirect,
            &read_locs[ret],
            &write_locs[ret],
        )
    };
    if direct_result.is_some() {
        skip_slot[ret] = true;
    }

    // 10. Register promotion and stack slot sharing use the same liveness.
    let Allocation {
        regs: reg_alloc,
        wide: reg_is32,
        slot_leader,
        private_slots,
        live_slot_out,
        dead_indices,
        save: reg_live_after_term,
    } = allocate_storage(
        tcx,
        body,
        cpu,
        &live_bbs,
        &folded,
        &redirect,
        &addr_taken,
        &copy_alias,
        &local_uses,
        &weighted_uses,
        &skip_slot,
    );
    for (i, reg) in reg_alloc.iter().enumerate().skip(body.arg_count + 1) {
        if reg.is_some() {
            skip_slot[i] = true;
        }
    }

    Ok(CfgPlan {
        constants,
        reductions,
        scales,
        live_bbs,
        folded,
        addr_taken,
        local_uses,
        weighted_uses,
        redirect,
        copy_alias,
        extended_word,
        skip_slot,
        direct_result,
        fused_stmt,
        reg_alloc,
        reg_is32,
        slot_leader,
        private_slots,
        live_slot_out,
        dead_indices,
        reg_live_after_term,
    })
}

/// Orders `live_bbs` with `bb0` first, hot blocks in greedy fallthrough trace order,
/// and cold/panic/diverging blocks moved to the end so hot branches fit in 2-byte `rel8`.
fn order_live_bbs(
    body: &Body<'_>,
    live_bbs: &[BasicBlock],
    folded: &[FoldedTerm],
    redirect: &[BasicBlock],
) -> Vec<BasicBlock> {
    if live_bbs.len() <= 2 {
        return live_bbs.to_vec();
    }
    let n_bbs = body.basic_blocks.len();
    let mut is_live = vec![false; n_bbs];
    let mut is_cold = vec![false; n_bbs];
    for &bb in live_bbs {
        let bi = bb.as_usize();
        is_live[bi] = true;
        if bi != 0 {
            let cold = match folded[bi] {
                FoldedTerm::AlwaysAbort => true,
                FoldedTerm::Goto(_) => false,
                FoldedTerm::Normal => matches!(
                    body.basic_blocks[bb].terminator.kind,
                    TerminatorKind::Unreachable
                        | TerminatorKind::UnwindResume
                        | TerminatorKind::UnwindTerminate(_)
                        | TerminatorKind::Call { target: None, .. }
                ),
            };
            is_cold[bi] = cold;
        }
    }

    let resolve = |bb: BasicBlock| redirect[bb.as_usize()];
    let preferred_hot_succs = |bb: BasicBlock| -> Vec<BasicBlock> {
        let bi = bb.as_usize();
        let mut out = Vec::new();
        match folded[bi] {
            FoldedTerm::Goto(t) => out.push(resolve(t)),
            FoldedTerm::AlwaysAbort => {}
            FoldedTerm::Normal => match &body.basic_blocks[bb].terminator.kind {
                TerminatorKind::Goto { target, .. } => out.push(resolve(*target)),
                TerminatorKind::FalseEdge { real_target, .. }
                | TerminatorKind::FalseUnwind { real_target, .. } => {
                    out.push(resolve(*real_target))
                }
                TerminatorKind::Assert { target, .. } => out.push(resolve(*target)),
                TerminatorKind::Call {
                    target: Some(t), ..
                } => out.push(resolve(*t)),
                TerminatorKind::Drop { target, .. } => out.push(resolve(*target)),
                TerminatorKind::SwitchInt { targets, .. } => {
                    out.push(resolve(targets.otherwise()));
                    for (_, t) in targets.iter() {
                        out.push(resolve(t));
                    }
                }
                TerminatorKind::InlineAsm { targets, .. } => {
                    if let Some(&t) = targets.first() {
                        out.push(resolve(t));
                    }
                }
                _ => {}
            },
        }
        out
    };

    let mut placed = vec![false; n_bbs];
    let mut result = Vec::with_capacity(live_bbs.len());
    let mut cold_tail = Vec::new();

    for &seed in live_bbs {
        let si = seed.as_usize();
        if placed[si] {
            continue;
        }
        if is_cold[si] {
            placed[si] = true;
            cold_tail.push(seed);
            continue;
        }
        let mut cur = seed;
        loop {
            let ci = cur.as_usize();
            if placed[ci] {
                break;
            }
            placed[ci] = true;
            result.push(cur);
            let next_hot = preferred_hot_succs(cur).into_iter().find(|&s| {
                is_live[s.as_usize()] && !placed[s.as_usize()] && !is_cold[s.as_usize()]
            });
            match next_hot {
                Some(n) => cur = n,
                None => break,
            }
        }
    }
    result.extend(cold_tail);
    result
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum OpClobber {
    None,
    WrappedSi,
    CallSave,
    Hard,
}

fn place_needs_si_wrap<'tcx>(tcx: TyCtxt<'tcx>, body: &Body<'tcx>, p: Place<'tcx>) -> bool {
    let mut ty = body.local_decls[p.local].ty;
    let env = ty::TypingEnv::fully_monomorphized();
    let cx = rustc_middle::ty::layout::LayoutCx::new(tcx, env);
    let Ok(mut data) = layout(tcx, ty) else {
        return true;
    };
    for elem in p.projection.iter() {
        match elem {
            ProjectionElem::Deref => {
                let Some(pt) = data.ty.builtin_deref(true) else {
                    return true;
                };
                ty = pt;
                let Ok(nl) = layout(tcx, ty) else {
                    return true;
                };
                data = nl;
            }
            ProjectionElem::Downcast(_, v) => data = data.for_variant(&cx, v),
            ProjectionElem::Field(f, _) => {
                let fl = data.field(&cx, f.as_usize());
                if !fl.is_sized()
                    && matches!(
                        tcx.struct_tail_for_codegen(fl.ty, env).kind(),
                        ty::Dynamic(..)
                    )
                {
                    return true;
                }
                data = fl;
            }
            ProjectionElem::Index(_) => {
                let Some(et) = data.ty.builtin_index() else {
                    return true;
                };
                let Ok(el) = layout(tcx, et) else {
                    return true;
                };
                if el.size.bytes() > 1 {
                    return true;
                }
                data = el;
            }
            ProjectionElem::ConstantIndex { from_end: true, .. } => {
                if !matches!(data.ty.kind(), ty::Array(..)) {
                    return true;
                }
                let Some(et) = data.ty.builtin_index() else {
                    return true;
                };
                let Ok(el) = layout(tcx, et) else {
                    return true;
                };
                data = el;
            }
            ProjectionElem::ConstantIndex {
                from_end: false, ..
            } => {
                let Some(et) = data.ty.builtin_index() else {
                    return true;
                };
                let Ok(el) = layout(tcx, et) else {
                    return true;
                };
                data = el;
            }
            ProjectionElem::Subslice { .. } => {
                let Some(et) = data.ty.builtin_index() else {
                    return true;
                };
                let Ok(el) = layout(tcx, ty::Ty::new_slice(tcx, et)) else {
                    return true;
                };
                data = el;
            }
            ProjectionElem::OpaqueCast(t) | ProjectionElem::UnwrapUnsafeBinder(t) => {
                let Ok(nl) = layout(tcx, t) else {
                    return true;
                };
                data = nl;
            }
            ProjectionElem::Wrap(_) | ProjectionElem::PhantomDeref => {}
        }
    }
    false
}

fn place_has_dyn_dst_field<'tcx>(tcx: TyCtxt<'tcx>, _body: &Body<'tcx>, p: Place<'tcx>) -> bool {
    let env = ty::TypingEnv::fully_monomorphized();
    p.projection.iter().any(|e| match e {
        ProjectionElem::Field(_, fty) => {
            !fty.is_sized(tcx, env)
                && matches!(
                    tcx.struct_tail_for_codegen(fty, env).kind(),
                    ty::Dynamic(..)
                )
        }
        _ => false,
    })
}

fn classify_stmt_clobber<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    cpu: u16,
    stmt: &rustc_middle::mir::Statement<'tcx>,
) -> OpClobber {
    match &stmt.kind {
        StatementKind::Assign(assign) => {
            let (dst, rhs) = &**assign;
            if place_has_dyn_dst_field(tcx, body, *dst) {
                return OpClobber::Hard;
            }
            let mut si_wrap = place_needs_si_wrap(tcx, body, *dst);
            let dst_sz = layout(tcx, dst.ty(body, tcx).ty)
                .map(|l| l.size.bytes())
                .unwrap_or(99);
            let check_op = |op: &Operand<'tcx>, siw: &mut bool| -> bool {
                if let Operand::Copy(p) | Operand::Move(p) = op {
                    if place_has_dyn_dst_field(tcx, body, *p) {
                        return true;
                    }
                    if place_needs_si_wrap(tcx, body, *p) {
                        *siw = true;
                    }
                }
                false
            };
            match rhs {
                Rvalue::Use(op, _) | Rvalue::WrapUnsafeBinder(op, _) => {
                    if dst_sz > 4 || check_op(op, &mut si_wrap) {
                        return OpClobber::Hard;
                    }
                    let op_sz = layout(tcx, op.ty(body, tcx))
                        .map(|l| l.size.bytes())
                        .unwrap_or(99);
                    if op_sz > 4 {
                        return OpClobber::Hard;
                    }
                }
                Rvalue::CopyForDeref(p)
                | Rvalue::Ref(_, _, p)
                | Rvalue::RawPtr(_, p)
                | Rvalue::Reborrow(_, _, p) => {
                    if dst_sz > 4 || place_has_dyn_dst_field(tcx, body, *p) {
                        return OpClobber::Hard;
                    }
                    if place_needs_si_wrap(tcx, body, *p) {
                        si_wrap = true;
                    }
                }
                Rvalue::Repeat(_, _) => return OpClobber::Hard,
                Rvalue::Aggregate(_, fields) => {
                    for op in fields.iter() {
                        let fsz = layout(tcx, op.ty(body, tcx))
                            .map(|l| l.size.bytes())
                            .unwrap_or(99);
                        if fsz > 4 || check_op(op, &mut si_wrap) {
                            return OpClobber::Hard;
                        }
                    }
                }
                Rvalue::UnaryOp(_, op) => {
                    let w = layout(tcx, op.ty(body, tcx))
                        .map(|l| l.size.bytes())
                        .unwrap_or(99);
                    if w > 4 || check_op(op, &mut si_wrap) {
                        return OpClobber::Hard;
                    }
                }
                Rvalue::Cast(kind, op, to) => {
                    let ws = layout(tcx, op.ty(body, tcx))
                        .map(|l| l.size.bytes())
                        .unwrap_or(99);
                    let wd = layout(tcx, *to).map(|l| l.size.bytes()).unwrap_or(99);
                    if ws > 4
                        || wd > 4
                        || matches!(
                            kind,
                            CastKind::FloatToInt | CastKind::IntToFloat | CastKind::FloatToFloat
                        )
                        || check_op(op, &mut si_wrap)
                    {
                        return OpClobber::Hard;
                    }
                }
                Rvalue::BinaryOp(op, ops) => {
                    if check_op(&ops.0, &mut si_wrap) || check_op(&ops.1, &mut si_wrap) {
                        return OpClobber::Hard;
                    }
                    let aty = ops.0.ty(body, tcx);
                    let bty = ops.1.ty(body, tcx);
                    if aty.is_floating_point() || bty.is_floating_point() {
                        return OpClobber::Hard;
                    }
                    let aw = layout(tcx, aty).map(|l| l.size.bytes()).unwrap_or(99);
                    let bw = layout(tcx, bty).map(|l| l.size.bytes()).unwrap_or(99);
                    if aw > 4 || bw > 4 {
                        return OpClobber::Hard;
                    }
                    if aw == 4
                        && (matches!(op, BinOp::MulWithOverflow)
                            // The 32-bit multiply now preserves SI/DI. The
                            // division helper still uses them as its remainder.
                            || (cpu < 386 && matches!(op, BinOp::Div | BinOp::Rem)))
                    {
                        return OpClobber::Hard;
                    }
                    // pointer_offset preserves SI and DI for every stride.
                    // Any index saves within *operands* were charged by
                    // check_op above, independently of the pointer width.
                }
                Rvalue::Discriminant(src) => {
                    if dst_sz > 4 || place_has_dyn_dst_field(tcx, body, *src) {
                        return OpClobber::Hard;
                    }
                    if place_needs_si_wrap(tcx, body, *src) {
                        si_wrap = true;
                    }
                    if let Ok(sl) = layout(tcx, src.ty(body, tcx).ty)
                        && let rustc_abi::Variants::Multiple {
                            tag, tag_encoding, ..
                        } = &sl.variants
                    {
                        if tag.size(&tcx).bytes() > 4 {
                            return OpClobber::Hard;
                        }
                        if let rustc_abi::TagEncoding::Niche { niche_variants, .. } = tag_encoding
                            && niche_variants.start != niche_variants.last
                        {
                            // Multi-variant niche may use a lookup table + `scale_index`.
                            return OpClobber::Hard;
                        }
                    }
                }
                Rvalue::ThreadLocalRef(_) => {}
            }
            if si_wrap {
                OpClobber::WrappedSi
            } else {
                OpClobber::None
            }
        }
        StatementKind::SetDiscriminant { place, .. } => {
            if place_has_dyn_dst_field(tcx, body, **place) {
                OpClobber::Hard
            } else if place_needs_si_wrap(tcx, body, **place) {
                OpClobber::WrappedSi
            } else {
                OpClobber::None
            }
        }
        StatementKind::Intrinsic(intr) => match intr.as_ref() {
            NonDivergingIntrinsic::Assume(_) => OpClobber::None,
            NonDivergingIntrinsic::CopyNonOverlapping(_) => OpClobber::Hard,
        },
        _ => OpClobber::None,
    }
}

fn classify_term_clobber<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    term: &TerminatorKind<'tcx>,
    folded: FoldedTerm,
) -> OpClobber {
    if folded != FoldedTerm::Normal {
        return OpClobber::None;
    }
    let env = ty::TypingEnv::fully_monomorphized();
    match term {
        TerminatorKind::Goto { .. }
        | TerminatorKind::FalseEdge { .. }
        | TerminatorKind::FalseUnwind { .. }
        | TerminatorKind::Return
        | TerminatorKind::Unreachable
        | TerminatorKind::UnwindResume
        | TerminatorKind::UnwindTerminate(_) => OpClobber::None,
        TerminatorKind::SwitchInt { discr, .. } => {
            let w = layout(tcx, discr.ty(body, tcx))
                .map(|l| l.size.bytes())
                .unwrap_or(99);
            if w > 4 {
                return OpClobber::Hard;
            }
            if let Operand::Copy(p) | Operand::Move(p) = discr {
                if place_has_dyn_dst_field(tcx, body, *p) {
                    return OpClobber::Hard;
                }
                if place_needs_si_wrap(tcx, body, *p) {
                    return OpClobber::WrappedSi;
                }
            }
            OpClobber::None
        }
        TerminatorKind::Assert { cond, .. } => {
            if let Operand::Copy(p) | Operand::Move(p) = cond {
                if place_has_dyn_dst_field(tcx, body, *p) {
                    return OpClobber::Hard;
                }
                if place_needs_si_wrap(tcx, body, *p) {
                    return OpClobber::WrappedSi;
                }
            }
            OpClobber::None
        }
        TerminatorKind::Drop { place, .. } => {
            let place_ty = place.ty(body, tcx).ty;
            let drop_inst = Instance::resolve_drop_glue(tcx, place_ty);
            if matches!(
                drop_inst.def,
                InstanceKind::Shim(ShimKind::DropGlue(_, None))
            ) {
                return OpClobber::None;
            }
            if matches!(place_ty.kind(), ty::Dynamic(..))
                || place_has_dyn_dst_field(tcx, body, *place)
            {
                return OpClobber::Hard;
            }
            OpClobber::CallSave
        }
        TerminatorKind::Call {
            func,
            args,
            destination,
            target,
            ..
        } => {
            let func_ty = func.ty(body, tcx);
            if func_ty.fn_sig(tcx).abi() == rustc_abi::ExternAbi::RustCall {
                return OpClobber::Hard;
            }
            if place_has_dyn_dst_field(tcx, body, *destination) {
                return OpClobber::Hard;
            }
            for a in args.iter() {
                let asz = layout(tcx, a.node.ty(body, tcx))
                    .map(|l| l.size.bytes())
                    .unwrap_or(99);
                if asz > 4 {
                    return OpClobber::Hard;
                }
                if let Operand::Copy(p) | Operand::Move(p) = &a.node
                    && place_has_dyn_dst_field(tcx, body, *p)
                {
                    return OpClobber::Hard;
                }
            }
            if let Some((id, substs)) = super::layout::operand_fn_def(tcx, func_ty, func)
                && let Ok(Some(inst)) = Instance::try_resolve(tcx, env, id, substs)
            {
                match inst.def {
                    InstanceKind::Virtual(_, _) => return OpClobber::Hard,
                    InstanceKind::Intrinsic(intr_id) => {
                        let iname = tcx.item_name(intr_id);
                        let pure_reg_safe =
                            crate::intrinsics::scalar_integer_intrinsic(iname.as_str())
                                || matches!(
                                    iname.as_str(),
                                    "assume"
                                        | "cold_path"
                                        | "forget"
                                        | "assert_inhabited"
                                        | "assert_zero_valid"
                                        | "assert_mem_uninitialized_valid"
                                        | "prefetch_read_data"
                                        | "prefetch_write_data"
                                        | "prefetch_read_instruction"
                                        | "prefetch_write_instruction"
                                        | "atomic_fence"
                                        | "atomic_singlethreadfence"
                                        | "ub_checks"
                                        | "contract_checks"
                                        | "is_val_statically_known"
                                        | "needs_drop"
                                        | "size_of"
                                        | "align_of"
                                        | "min_align_of"
                                        | "variant_count"
                                        | "likely"
                                        | "unlikely"
                                        | "black_box"
                                        | "transmute"
                                        | "transmute_unchecked"
                                        | "ptr_metadata"
                                        | "aggregate_raw_ptr"
                                        | "vtable_size"
                                        | "vtable_align"
                                );
                        if pure_reg_safe {
                            let dsz = layout(tcx, destination.ty(body, tcx).ty)
                                .map(|l| l.size.bytes())
                                .unwrap_or(99);
                            if dsz <= 4 {
                                return OpClobber::None;
                            }
                        }
                        return OpClobber::Hard;
                    }
                    _ if classify_core_call(tcx, inst).is_some() => {
                        let dsz = layout(tcx, destination.ty(body, tcx).ty)
                            .map(|l| l.size.bytes())
                            .unwrap_or(99);
                        return if dsz <= 4 {
                            OpClobber::None
                        } else {
                            OpClobber::Hard
                        };
                    }
                    _ => {}
                }
            }
            if target.is_none() {
                OpClobber::None
            } else {
                OpClobber::CallSave
            }
        }
        TerminatorKind::TailCall { func, args, .. } => {
            if func.ty(body, tcx).fn_sig(tcx).abi() == rustc_abi::ExternAbi::RustCall {
                return OpClobber::Hard;
            }
            for a in args.iter() {
                let asz = layout(tcx, a.node.ty(body, tcx))
                    .map(|l| l.size.bytes())
                    .unwrap_or(99);
                if asz > 4 {
                    return OpClobber::Hard;
                }
            }
            OpClobber::None
        }
        _ => OpClobber::Hard,
    }
}

struct Allocation {
    regs: Vec<Option<u8>>,
    wide: Vec<bool>,
    slot_leader: Vec<usize>,
    private_slots: Vec<(usize, u8)>,
    live_slot_out: Vec<Vec<usize>>,
    dead_indices: Vec<u8>,
    save: Vec<Saves>,
}

#[allow(clippy::too_many_arguments)]
fn allocate_storage<'tcx>(
    tcx: TyCtxt<'tcx>,
    body: &Body<'tcx>,
    cpu: u16,
    live_bbs: &[BasicBlock],
    folded: &[FoldedTerm],
    redirect: &[BasicBlock],
    addr_taken: &[bool],
    copy_alias: &[Option<Local>],
    local_uses: &[u32],
    weighted_uses: &[u32],
    skip_slot: &[bool],
) -> Allocation {
    use crate::storage::{Lifetimes, Promotion, members};

    let n_locals = body.local_decls.len();
    let n_bbs = body.basic_blocks.len();
    let mut result = Allocation {
        regs: vec![None; n_locals],
        wide: vec![false; n_locals],
        slot_leader: (0..n_locals).collect(),
        private_slots: Vec::new(),
        live_slot_out: vec![Vec::new(); n_bbs],
        dead_indices: vec![0; n_bbs],
        save: vec![Saves::default(); n_bbs],
    };
    let tune = Tuning::for_crate(tcx);
    if n_locals <= 1 || live_bbs.is_empty() || tune.peephole_rounds == 0 {
        return result;
    }

    let resolve_loc = |l: Local| copy_alias[l.as_usize()].unwrap_or(l).as_usize();

    // 1. Identify eligible 2-byte scalar/pointer candidates (all CPUs) and
    //    4-byte integral (`u32`/`i32`) candidates (`cpu == 386` ONLY for `EDI`/`ESI`!).
    let mut eligible = vec![false; n_locals];
    let mut is32_cand = vec![false; n_locals];
    let mut stack_class = vec![None; n_locals];
    for (idx, decl) in body.local_decls.iter_enumerated() {
        let i = idx.as_usize();
        if idx == RETURN_PLACE
            || Some(idx) == body.spread_arg
            || addr_taken[i]
            || copy_alias[i].is_some()
            || skip_slot[i]
        {
            continue;
        }
        let Ok(l) = layout(tcx, decl.ty) else {
            continue;
        };
        let scalar = decl.ty.is_integral()
            || decl.ty.is_bool()
            || decl.ty.is_char()
            || decl.ty.is_floating_point()
            || decl.ty.is_any_ptr()
            || decl.ty.is_fn_ptr();
        if i > body.arg_count && scalar && l.align.bytes() <= 2 {
            stack_class[i] = match l.size.bytes() {
                1 | 2 => Some(0),
                4 => Some(1),
                _ => None,
            };
        }
        if (decl.ty.is_integral() || decl.ty.is_any_ptr() || decl.ty.is_fn_ptr())
            && l.size.bytes() == 2
            && l.align.bytes() <= 2
        {
            eligible[i] = true;
        } else if cpu == 386 && decl.ty.is_integral() && l.size.bytes() == 4 && l.align.bytes() <= 2
        {
            eligible[i] = true;
            is32_cand[i] = true;
        }
    }

    let mut static_non_deref = vec![0u32; n_locals];
    let mut static_deref = vec![0u32; n_locals];
    let inspect_place = |p: Place<'tcx>, elig: &mut [bool], nd: &mut [u32], dr: &mut [u32]| {
        let r = resolve_loc(p.local);
        if p.projection.is_empty() {
            nd[r] = nd[r].saturating_add(1);
        } else if matches!(p.projection.first(), Some(ProjectionElem::Deref)) {
            dr[r] = dr[r].saturating_add(1);
        } else {
            elig[r] = false;
        }
        for elem in p.projection.iter() {
            if let ProjectionElem::Index(idx) = elem {
                let ri = resolve_loc(idx);
                nd[ri] = nd[ri].saturating_add(1);
            }
        }
    };
    let inspect_op = |op: &Operand<'tcx>, elig: &mut [bool], nd: &mut [u32], dr: &mut [u32]| {
        if let Operand::Copy(p) | Operand::Move(p) = op {
            inspect_place(*p, elig, nd, dr);
        }
    };

    for &bb in live_bbs {
        let data = &body.basic_blocks[bb];
        for stmt in &data.statements {
            match &stmt.kind {
                StatementKind::Assign(assign) => {
                    let (dst, rhs) = &**assign;
                    if dst.projection.is_empty() {
                        let di = dst.local.as_usize();
                        if copy_alias[di].is_some() {
                            continue;
                        }
                        if dst.local != RETURN_PLACE
                            && !addr_taken[di]
                            && local_uses[di] == 0
                            && is_skippable_dead_rvalue(rhs)
                        {
                            continue;
                        }
                    }
                    inspect_place(
                        *dst,
                        &mut eligible,
                        &mut static_non_deref,
                        &mut static_deref,
                    );
                    if matches!(rhs, Rvalue::Aggregate(_, _) | Rvalue::Repeat(_, _))
                        && dst.projection.is_empty()
                    {
                        eligible[resolve_loc(dst.local)] = false;
                    }
                    if let Rvalue::BinaryOp(
                        BinOp::AddWithOverflow | BinOp::SubWithOverflow | BinOp::MulWithOverflow,
                        _,
                    ) = rhs
                        && dst.projection.is_empty()
                    {
                        eligible[resolve_loc(dst.local)] = false;
                    }
                    match rhs {
                        Rvalue::Use(op, _)
                        | Rvalue::WrapUnsafeBinder(op, _)
                        | Rvalue::Repeat(op, _)
                        | Rvalue::UnaryOp(_, op)
                        | Rvalue::Cast(_, op, _) => {
                            inspect_op(op, &mut eligible, &mut static_non_deref, &mut static_deref)
                        }
                        Rvalue::BinaryOp(_, ops) => {
                            inspect_op(
                                &ops.0,
                                &mut eligible,
                                &mut static_non_deref,
                                &mut static_deref,
                            );
                            inspect_op(
                                &ops.1,
                                &mut eligible,
                                &mut static_non_deref,
                                &mut static_deref,
                            );
                        }
                        Rvalue::Aggregate(_, fields) => {
                            for op in fields.iter() {
                                inspect_op(
                                    op,
                                    &mut eligible,
                                    &mut static_non_deref,
                                    &mut static_deref,
                                );
                            }
                        }
                        Rvalue::CopyForDeref(p)
                        | Rvalue::Ref(_, _, p)
                        | Rvalue::RawPtr(_, p)
                        | Rvalue::Reborrow(_, _, p)
                        | Rvalue::Discriminant(p) => {
                            inspect_place(
                                *p,
                                &mut eligible,
                                &mut static_non_deref,
                                &mut static_deref,
                            );
                        }
                        Rvalue::ThreadLocalRef(_) => {}
                    }
                }
                StatementKind::SetDiscriminant { place, .. } => {
                    inspect_place(
                        **place,
                        &mut eligible,
                        &mut static_non_deref,
                        &mut static_deref,
                    );
                }
                StatementKind::Intrinsic(intr) => {
                    if let NonDivergingIntrinsic::CopyNonOverlapping(cno) = intr.as_ref() {
                        inspect_op(
                            &cno.src,
                            &mut eligible,
                            &mut static_non_deref,
                            &mut static_deref,
                        );
                        inspect_op(
                            &cno.dst,
                            &mut eligible,
                            &mut static_non_deref,
                            &mut static_deref,
                        );
                        inspect_op(
                            &cno.count,
                            &mut eligible,
                            &mut static_non_deref,
                            &mut static_deref,
                        );
                    }
                }
                _ => {}
            }
        }
        if folded[bb.as_usize()] != FoldedTerm::Normal {
            continue;
        }
        match &data.terminator.kind {
            TerminatorKind::SwitchInt { discr, .. } => inspect_op(
                discr,
                &mut eligible,
                &mut static_non_deref,
                &mut static_deref,
            ),
            TerminatorKind::Assert { cond, .. } => inspect_op(
                cond,
                &mut eligible,
                &mut static_non_deref,
                &mut static_deref,
            ),
            TerminatorKind::Drop { place, .. } => inspect_place(
                *place,
                &mut eligible,
                &mut static_non_deref,
                &mut static_deref,
            ),
            TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } => {
                inspect_op(
                    func,
                    &mut eligible,
                    &mut static_non_deref,
                    &mut static_deref,
                );
                for a in args.iter() {
                    inspect_op(
                        &a.node,
                        &mut eligible,
                        &mut static_non_deref,
                        &mut static_deref,
                    );
                }
                inspect_place(
                    *destination,
                    &mut eligible,
                    &mut static_non_deref,
                    &mut static_deref,
                );
            }
            TerminatorKind::TailCall { func, args, .. } => {
                inspect_op(
                    func,
                    &mut eligible,
                    &mut static_non_deref,
                    &mut static_deref,
                );
                for a in args.iter() {
                    inspect_op(
                        &a.node,
                        &mut eligible,
                        &mut static_non_deref,
                        &mut static_deref,
                    );
                }
            }
            TerminatorKind::InlineAsm { operands, .. } => {
                for op in operands.iter() {
                    match op {
                        rustc_middle::mir::InlineAsmOperand::In {
                            value: Operand::Copy(p) | Operand::Move(p),
                            ..
                        } => {
                            eligible[resolve_loc(p.local)] = false;
                        }
                        rustc_middle::mir::InlineAsmOperand::Out { place: Some(p), .. } => {
                            eligible[resolve_loc(p.local)] = false;
                        }
                        rustc_middle::mir::InlineAsmOperand::InOut {
                            in_value,
                            out_place,
                            ..
                        } => {
                            if let Operand::Copy(p) | Operand::Move(p) = in_value {
                                eligible[resolve_loc(p.local)] = false;
                            }
                            if let Some(p) = out_place {
                                eligible[resolve_loc(p.local)] = false;
                            }
                        }
                        _ => {}
                    }
                }
            }
            _ => {}
        }
    }

    if !eligible.contains(&true) && !stack_class.iter().any(Option::is_some) {
        return result;
    }

    // 2. Exact backward liveness over `live_bbs` using compact bitsets.
    let nwords = n_locals.div_ceil(64);
    let set_bit = |bits: &mut [u64], l: usize| {
        bits[l / 64] |= 1u64 << (l % 64);
    };
    let clear_bit = |bits: &mut [u64], l: usize| {
        bits[l / 64] &= !(1u64 << (l % 64));
    };

    let step_place_read = |p: Place<'tcx>, live: &mut [u64]| {
        set_bit(live, resolve_loc(p.local));
        for elem in p.projection.iter() {
            if let ProjectionElem::Index(idx) = elem {
                set_bit(live, resolve_loc(idx));
            }
        }
    };
    let step_place_write = |p: Place<'tcx>, live: &mut [u64]| {
        if p.projection.is_empty() {
            clear_bit(live, resolve_loc(p.local));
        } else {
            // A partial write preserves the remaining bytes. An indirect
            // write uses the base pointer and all dynamic indices.
            step_place_read(p, live);
        }
    };
    let step_op_read = |op: &Operand<'tcx>, live: &mut [u64]| {
        if let Operand::Copy(p) | Operand::Move(p) = op {
            step_place_read(*p, live);
        }
    };

    let step_stmt_backward =
        |stmt: &rustc_middle::mir::Statement<'tcx>, live: &mut [u64]| match &stmt.kind {
            StatementKind::Assign(assign) => {
                let (dst, rhs) = &**assign;
                if dst.projection.is_empty() {
                    let di = dst.local.as_usize();
                    if copy_alias[di].is_some() {
                        return;
                    }
                    if dst.local != RETURN_PLACE
                        && !addr_taken[di]
                        && local_uses[di] == 0
                        && is_skippable_dead_rvalue(rhs)
                    {
                        return;
                    }
                }
                step_place_write(*dst, live);
                match rhs {
                    Rvalue::Use(op, _)
                    | Rvalue::WrapUnsafeBinder(op, _)
                    | Rvalue::Repeat(op, _)
                    | Rvalue::UnaryOp(_, op)
                    | Rvalue::Cast(_, op, _) => step_op_read(op, live),
                    Rvalue::BinaryOp(_, ops) => {
                        step_op_read(&ops.0, live);
                        step_op_read(&ops.1, live);
                    }
                    Rvalue::Aggregate(_, fields) => {
                        for op in fields.iter() {
                            step_op_read(op, live);
                        }
                    }
                    Rvalue::CopyForDeref(p)
                    | Rvalue::Ref(_, _, p)
                    | Rvalue::RawPtr(_, p)
                    | Rvalue::Reborrow(_, _, p)
                    | Rvalue::Discriminant(p) => step_place_read(*p, live),
                    Rvalue::ThreadLocalRef(_) => {}
                }
            }
            StatementKind::SetDiscriminant { place, .. } => step_place_write(**place, live),
            StatementKind::Intrinsic(intr) => {
                if let NonDivergingIntrinsic::CopyNonOverlapping(cno) = intr.as_ref() {
                    step_op_read(&cno.src, live);
                    step_op_read(&cno.dst, live);
                    step_op_read(&cno.count, live);
                }
            }
            _ => {}
        };

    let step_term_backward = |bb: BasicBlock, live: &mut [u64]| {
        if folded[bb.as_usize()] != FoldedTerm::Normal {
            return;
        }
        match &body.basic_blocks[bb].terminator.kind {
            TerminatorKind::Return => set_bit(live, RETURN_PLACE.as_usize()),
            TerminatorKind::SwitchInt { discr, .. } => step_op_read(discr, live),
            TerminatorKind::Assert { cond, .. } => step_op_read(cond, live),
            TerminatorKind::Drop { place, .. } => {
                let drop_inst = Instance::resolve_drop_glue(tcx, place.ty(body, tcx).ty);
                if !matches!(
                    drop_inst.def,
                    InstanceKind::Shim(ShimKind::DropGlue(_, None))
                ) {
                    step_place_read(*place, live);
                }
            }
            TerminatorKind::Call {
                func,
                args,
                destination,
                ..
            } => {
                step_place_write(*destination, live);
                step_op_read(func, live);
                for a in args.iter() {
                    step_op_read(&a.node, live);
                }
            }
            TerminatorKind::TailCall { func, args, .. } => {
                step_op_read(func, live);
                for a in args.iter() {
                    step_op_read(&a.node, live);
                }
            }
            TerminatorKind::InlineAsm { operands, .. } => {
                use rustc_middle::mir::InlineAsmOperand::{In, InOut, Out};
                // All operands are simultaneous. Reading one local in an
                // earlier operand and writing it in a later one still needs
                // the old value, regardless of the operand order.
                for op in operands.iter() {
                    if let Out { place: Some(p), .. }
                    | InOut {
                        out_place: Some(p), ..
                    } = op
                        && p.projection.is_empty()
                    {
                        clear_bit(live, resolve_loc(p.local));
                    }
                }
                for op in operands.iter() {
                    if let In { value, .. }
                    | InOut {
                        in_value: value, ..
                    } = op
                    {
                        step_op_read(value, live);
                    }
                    if let Out { place: Some(p), .. }
                    | InOut {
                        out_place: Some(p), ..
                    } = op
                        && !p.projection.is_empty()
                    {
                        step_place_read(*p, live);
                    }
                }
            }
            _ => {}
        }
    };

    // Precompute the transfer of each block on all-zero and all-one inputs.
    // For each local a block either generates, kills, or propagates its bit.
    // Only new predecessor live-out bits can require further propagation.
    let row = |i: usize| i * nwords..(i + 1) * nwords;
    let mut live_out = vec![0u64; n_bbs * nwords];
    {
        let mut generated = vec![0u64; n_bbs * nwords];
        let mut passed = vec![u64::MAX; n_bbs * nwords];
        let mut preds = vec![Vec::new(); n_bbs];
        let mut work = VecDeque::with_capacity(live_bbs.len());
        let mut queued = vec![false; n_bbs];
        for &bb in live_bbs.iter().rev() {
            let bi = bb.as_usize();
            let data = &body.basic_blocks[bb];
            let mut edge = |succ: BasicBlock| preds[redirect[succ.as_usize()].as_usize()].push(bi);
            match folded[bi] {
                FoldedTerm::Goto(t) => edge(t),
                FoldedTerm::AlwaysAbort => {}
                FoldedTerm::Normal => data.terminator.successors().for_each(edge),
            }
            for bits in [&mut generated[row(bi)], &mut passed[row(bi)]] {
                step_term_backward(bb, bits);
                for stmt in data.statements.iter().rev() {
                    step_stmt_backward(stmt, bits);
                }
            }
            if generated[row(bi)].iter().any(|&w| w != 0) {
                work.push_back(bi);
                queued[bi] = true;
            }
        }
        while let Some(bi) = work.pop_front() {
            queued[bi] = false;
            for &pred in &preds[bi] {
                let mut changed = false;
                for w in 0..nwords {
                    let src = bi * nwords + w;
                    let input = generated[src] | (live_out[src] & passed[src]);
                    let dst = &mut live_out[pred * nwords + w];
                    changed |= input & !*dst != 0;
                    *dst |= input;
                }
                if changed && !queued[pred] {
                    work.push_back(pred);
                    queued[pred] = true;
                }
            }
        }
    }

    // 3. Record live-in ∪ live-out ∪ writes. Even a write with a dead result
    // must not overwrite another resident (e.g. an unused call result).
    let mut lives = Lifetimes::new(n_locals);
    // The entry loads for promoted parameters all happen in one prologue.
    lives.record((1..=body.arg_count).filter(|&i| eligible[i]));
    let mut call_saves = vec![0u32; n_locals];
    let mut si_wraps = vec![0u32; n_locals];
    let mut call_live = vec![Vec::new(); n_bbs];
    let mut tracked = vec![0u64; nwords];
    for i in 0..n_locals {
        if eligible[i] || stack_class[i].is_some() {
            set_bit(&mut tracked, i);
        }
    }
    let mut point = vec![0u64; nwords];
    let mut record = |before: &[u64], after: &[u64], written: Option<usize>, clobber: OpClobber| {
        for w in 0..nwords {
            point[w] = (before[w] | after[w]) & tracked[w];
        }
        if let Some(i) = written {
            set_bit(&mut point, i);
        }
        lives.record(members(&point).inspect(|&i| match clobber {
            OpClobber::Hard => eligible[i] = false,
            OpClobber::WrappedSi => si_wraps[i] = si_wraps[i].saturating_add(1),
            OpClobber::None | OpClobber::CallSave => {}
        }));
    };
    let mut live = vec![0u64; nwords];
    let mut after = vec![0u64; nwords];
    for &bb in live_bbs {
        let bi = bb.as_usize();
        let data = &body.basic_blocks[bb];
        let clobber = classify_term_clobber(tcx, body, &data.terminator.kind, folded[bi]);
        let out = &live_out[row(bi)];
        live.copy_from_slice(out);
        let destination = match &data.terminator.kind {
            TerminatorKind::Call { destination, .. } => Some(*destination),
            _ => None,
        };
        if matches!(clobber, OpClobber::CallSave) {
            // The old value of a whole destination is overwritten, while a
            // pointer or index used to store the return value must survive.
            after.copy_from_slice(out);
            if let Some(dst) = destination {
                step_place_write(dst, &mut after);
            }
            for i in members(&after) {
                call_saves[i] = call_saves[i].saturating_add(1);
                call_live[bi].push(i);
            }
        }
        step_term_backward(bb, &mut live);
        let written = destination
            .filter(|p| p.projection.is_empty())
            .map(|p| resolve_loc(p.local));
        if let TerminatorKind::InlineAsm { operands, .. } = &data.terminator.kind {
            use rustc_middle::mir::InlineAsmOperand::{InOut, Out};
            // Even unused outputs generate stores from the asm save area.
            after.copy_from_slice(out);
            for op in operands.iter() {
                if let Out { place: Some(p), .. }
                | InOut {
                    out_place: Some(p), ..
                } = op
                {
                    set_bit(&mut after, resolve_loc(p.local));
                }
            }
            record(&live, &after, None, clobber);
        } else {
            record(&live, out, written, clobber);
        }
        for stmt in data.statements.iter().rev() {
            if is_noop_stmt(&stmt.kind) {
                continue;
            }
            let mut written = None;
            if let StatementKind::Assign(assign) = &stmt.kind
                && assign.0.projection.is_empty()
            {
                let di = assign.0.local.as_usize();
                if copy_alias[di].is_some()
                    || (assign.0.local != RETURN_PLACE
                        && !addr_taken[di]
                        && local_uses[di] == 0
                        && is_skippable_dead_rvalue(&assign.1))
                {
                    continue;
                }
                written = Some(di);
            }
            after.copy_from_slice(&live);
            step_stmt_backward(stmt, &mut live);
            record(
                &live,
                &after,
                written,
                classify_stmt_clobber(tcx, body, cpu, stmt),
            );
        }
    }

    // 4. Prefer the highest net benefit. Reuse DI and SI through holes in
    // other lifetimes, charging the extra SI saves only when choosing SI.
    let mut candidates = Vec::new();
    for i in 1..n_locals {
        if !eligible[i] {
            continue;
        }
        let is32 = is32_cand[i];
        let benefit = i64::from(static_non_deref[i]) * 2 + i64::from(static_deref[i]) * 3;
        let save_cost = if is32 { 4 } else { 2 };
        let entry = if i > body.arg_count {
            0
        } else if is32 {
            4
        } else {
            3
        };
        let net = benefit - entry - i64::from(call_saves[i]) * save_cost;
        if net >= 4 {
            let si_net = net - i64::from(si_wraps[i]) * save_cost;
            candidates.push(Promotion {
                local: i,
                di: net as u64,
                si: if si_net >= 4 { si_net as u64 } else { 0 },
                uses: weighted_uses[i],
            });
        }
    }
    lives.promote(&mut candidates, &mut result.regs, tune.speed);
    for p in candidates {
        result.wide[p.local] = result.regs[p.local].is_some() && is32_cand[p.local];
    }

    // 5. Coalesce non-address-taken scalar temporaries of the same rounded
    // size. The most frequently used slot is the leader for frame placement.
    for class in 0..2 {
        let mut locals: Vec<_> = (body.arg_count + 1..n_locals)
            .filter(|&i| result.regs[i].is_none() && stack_class[i] == Some(class))
            .collect();
        locals.sort_unstable_by_key(|&i| (std::cmp::Reverse(weighted_uses[i]), i));
        lives.share_slots(&locals, &mut result.slot_leader);
        for i in locals {
            result
                .private_slots
                .push((i, if class == 0 { 2 } else { 4 }));
        }
    }
    for (dst, alias) in copy_alias.iter().enumerate() {
        if let Some(src) = *alias {
            result.regs[dst] = result.regs[src.as_usize()];
            result.wide[dst] = result.wide[src.as_usize()];
        }
    }
    // Project the union of all successor demands through the final coloring.
    // A single live local, alias or narrow use keeps the entire index register.
    // Call saves alone are insufficient: a call's newly defined result is not
    // saved across the call, but may be live at the outgoing edge.
    let allocated = result
        .regs
        .iter()
        .flatten()
        .fold(0u8, |m, &r| m | (1u8 << r));
    for &bb in live_bbs {
        let bi = bb.as_usize();
        result.dead_indices[bi] = allocated;
        for i in members(&live_out[row(bi)]) {
            if let Some(r) = result.regs[i] {
                result.dead_indices[bi] &= !(1u8 << r);
            } else if stack_class[i].is_some() {
                result.live_slot_out[bi].push(i);
            }
        }
        for &i in &call_live[bi] {
            if let Some(reg) = result.regs[i] {
                result.save[bi].require(reg, result.wide[i]);
            }
        }
    }
    result
}
