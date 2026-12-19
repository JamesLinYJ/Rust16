//! Lowering of `core::arch::asm!`, `naked_asm!`, and `global_asm!` via `asm16`.
use super::asm16::{self, AsmOutput, AsmRelocKind, AsmSyntax};
use super::consts::DataCollector;
use super::layout::{is_signed, layout};
use super::mir::Frame;
use rust16::host_omf::{Reloc, RelocKind};
use rust16::machine::Segment;
use rustc_ast::{InlineAsmOptions, InlineAsmTemplatePiece};
use rustc_middle::mir::*;
use rustc_middle::ty::{self, Instance, TyCtxt, TypingEnv};
use rustc_target::asm::{
    InlineAsmReg, InlineAsmRegClass, InlineAsmRegOrRegClass, X86InlineAsmReg, X86InlineAsmRegClass,
};
use std::collections::{BTreeMap, HashMap};

/// Allocated physical register slot inside an `asm!` block.
/// Parent GP index: 0=AX, 1=CX, 2=DX, 3=BX, 4=SI, 5=DI.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum RegUnit {
    Word(u8),
    Byte(u8, bool), // (parent 0..4, high: false=L / true=H)
}

impl RegUnit {
    fn conflicts(self, other: Self) -> bool {
        match (self, other) {
            (RegUnit::Word(a), RegUnit::Word(b))
            | (RegUnit::Word(a), RegUnit::Byte(b, _))
            | (RegUnit::Byte(a, _), RegUnit::Word(b)) => a == b,
            (RegUnit::Byte(a, ha), RegUnit::Byte(b, hb)) => a == b && ha == hb,
        }
    }

    fn parent(self) -> u8 {
        match self {
            RegUnit::Word(p) | RegUnit::Byte(p, _) => p,
        }
    }

    /// x86 ModRM `reg` encoding (0=AX, 1=CX, 2=DX, 3=BX, 6=SI, 7=DI).
    fn x86_word_code(parent: u8) -> u8 {
        match parent {
            0 => 0,
            1 => 1,
            2 => 2,
            3 => 3,
            4 => 6,
            5 => 7,
            _ => unreachable!(),
        }
    }

    /// x86 ModRM 8-bit `reg` encoding (0=AL, 1=CL, 2=DL, 3=BL, 4=AH, 5=CH, 6=DH, 7=BH).
    fn x86_byte_code(parent: u8, high: bool) -> u8 {
        parent + if high { 4 } else { 0 }
    }

    /// Format this register for substitution into an `asm!` template.
    fn format(self, modifier: Option<char>, ty_bytes: u64, att: bool) -> Result<String, String> {
        let p = self.parent();
        let name: &'static str = match (self, modifier) {
            (RegUnit::Byte(bp, high), None) => match (bp, high) {
                (0, false) => "al",
                (1, false) => "cl",
                (2, false) => "dl",
                (3, false) => "bl",
                (0, true) => "ah",
                (1, true) => "ch",
                (2, true) => "dh",
                (3, true) => "bh",
                _ => return Err("invalid 8-bit register".into()),
            },
            (_, Some('l')) | (_, Some('b')) => match p {
                0 => "al",
                1 => "cl",
                2 => "dl",
                3 => "bl",
                _ => return Err(format!("register {p} has no low 8-bit subregister")),
            },
            (_, Some('h')) => match p {
                0 => "ah",
                1 => "ch",
                2 => "dh",
                3 => "bh",
                _ => return Err(format!("register {p} has no high 8-bit subregister")),
            },
            (_, Some('x')) => match p {
                0 => "ax",
                1 => "cx",
                2 => "dx",
                3 => "bx",
                4 => "si",
                5 => "di",
                _ => unreachable!(),
            },
            (_, Some('e')) | (_, Some('k')) => match p {
                0 => "eax",
                1 => "ecx",
                2 => "edx",
                3 => "ebx",
                4 => "esi",
                5 => "edi",
                _ => unreachable!(),
            },
            (RegUnit::Word(_), None) => match ty_bytes {
                1 => match p {
                    0 => "al",
                    1 => "cl",
                    2 => "dl",
                    3 => "bl",
                    _ => return Err(format!("register {p} cannot hold 1-byte operand")),
                },
                4 => match p {
                    0 => "eax",
                    1 => "ecx",
                    2 => "edx",
                    3 => "ebx",
                    4 => "esi",
                    5 => "edi",
                    _ => unreachable!(),
                },
                _ => match p {
                    0 => "ax",
                    1 => "cx",
                    2 => "dx",
                    3 => "bx",
                    4 => "si",
                    5 => "di",
                    _ => unreachable!(),
                },
            },
            (_, Some(other)) => {
                return Err(format!("unsupported x86 asm register modifier ':{other}'"));
            }
        };
        Ok(if att {
            format!("%{name}")
        } else {
            name.to_string()
        })
    }
}

fn map_explicit_reg(reg: InlineAsmReg) -> Result<RegUnit, String> {
    let InlineAsmReg::X86(xr) = reg else {
        return Err(format!("non-x86 inline asm register {reg:?}"));
    };
    match xr {
        X86InlineAsmReg::ax => Ok(RegUnit::Word(0)),
        X86InlineAsmReg::cx => Ok(RegUnit::Word(1)),
        X86InlineAsmReg::dx => Ok(RegUnit::Word(2)),
        X86InlineAsmReg::bx => Ok(RegUnit::Word(3)),
        X86InlineAsmReg::si => Ok(RegUnit::Word(4)),
        X86InlineAsmReg::di => Ok(RegUnit::Word(5)),
        X86InlineAsmReg::al => Ok(RegUnit::Byte(0, false)),
        X86InlineAsmReg::cl => Ok(RegUnit::Byte(1, false)),
        X86InlineAsmReg::dl => Ok(RegUnit::Byte(2, false)),
        X86InlineAsmReg::bl => Ok(RegUnit::Byte(3, false)),
        X86InlineAsmReg::ah => Ok(RegUnit::Byte(0, true)),
        X86InlineAsmReg::ch => Ok(RegUnit::Byte(1, true)),
        X86InlineAsmReg::dh => Ok(RegUnit::Byte(2, true)),
        X86InlineAsmReg::bh => Ok(RegUnit::Byte(3, true)),
        other => Err(format!(
            "unsupported 16-bit inline asm register `{other:?}`"
        )),
    }
}

fn class_candidates(cls: InlineAsmRegClass) -> Result<&'static [RegUnit], String> {
    let InlineAsmRegClass::X86(xc) = cls else {
        return Err(format!("non-x86 inline asm reg class {cls:?}"));
    };
    match xc {
        X86InlineAsmRegClass::reg => Ok(&[
            RegUnit::Word(0),
            RegUnit::Word(1),
            RegUnit::Word(2),
            RegUnit::Word(3),
            RegUnit::Word(4),
            RegUnit::Word(5),
        ]),
        X86InlineAsmRegClass::reg_abcd => Ok(&[
            RegUnit::Word(0),
            RegUnit::Word(1),
            RegUnit::Word(2),
            RegUnit::Word(3),
        ]),
        X86InlineAsmRegClass::reg_byte => Ok(&[
            RegUnit::Byte(0, false),
            RegUnit::Byte(1, false),
            RegUnit::Byte(2, false),
            RegUnit::Byte(3, false),
            RegUnit::Byte(0, true),
            RegUnit::Byte(1, true),
            RegUnit::Byte(2, true),
            RegUnit::Byte(3, true),
        ]),
        other => Err(format!(
            "unsupported 16-bit inline asm reg class `{other:?}`"
        )),
    }
}

fn format_const_int<'tcx>(tcx: TyCtxt<'tcx>, c: &ConstOperand<'tcx>) -> Result<String, String> {
    let env = TypingEnv::fully_monomorphized();
    let ty = c.const_.ty();
    let width = layout(tcx, ty)?.size.bytes();
    let scalar = c
        .const_
        .try_eval_scalar_int(tcx, env)
        .ok_or_else(|| format!("non-scalar inline asm const {c:?}"))?;
    let bits = scalar.to_bits_unchecked();
    if is_signed(ty) {
        let signed: i128 = match width {
            1 => bits as u8 as i8 as i128,
            2 => bits as u16 as i16 as i128,
            4 => bits as u32 as i32 as i128,
            8 => bits as u64 as i64 as i128,
            16 => bits as i128,
            _ => bits as i128,
        };
        Ok(signed.to_string())
    } else {
        Ok(bits.to_string())
    }
}

/// Appends assembled `AsmOutput` into a `Segment`, translating `AsmReloc`s and `.globl` publics.
pub fn append_asm_output(seg: &mut Segment, out: AsmOutput) {
    let base = seg.bytes.len();
    seg.emit(&out.bytes);
    for (name, off) in out.publics {
        seg.publics.push((name, base + off));
    }
    for r in out.relocs {
        let offset = base + r.offset;
        match r.kind {
            AsmRelocKind::Far32
                if r.addend == 0 && offset >= 1 && seg.bytes[offset - 1] == 0x9a =>
            {
                seg.calls.push((offset, r.symbol));
            }
            AsmRelocKind::Far32 => seg.relocs.push(Reloc {
                offset,
                kind: RelocKind::Far32,
                symbol: r.symbol,
                addend: r.addend,
            }),
            AsmRelocKind::Near16 => seg.relocs.push(Reloc {
                offset,
                kind: RelocKind::Near16,
                symbol: r.symbol,
                addend: r.addend,
            }),
            AsmRelocKind::Thunk16 => seg.relocs.push(Reloc {
                offset,
                kind: RelocKind::Thunk16,
                symbol: r.symbol,
                addend: r.addend,
            }),
            AsmRelocKind::CodeOff16 => seg.relocs.push(Reloc {
                offset,
                kind: RelocKind::CodeOff16,
                symbol: r.symbol,
                addend: r.addend,
            }),
            AsmRelocKind::Seg16 => seg.relocs.push(Reloc {
                offset,
                kind: RelocKind::Seg16,
                symbol: r.symbol,
                addend: r.addend,
            }),
        }
    }
}

#[derive(Clone)]
enum ResolvedOperand<'tcx> {
    Reg {
        unit: RegUnit,
        ty_bytes: u64,
        in_val: Option<Operand<'tcx>>,
        out_place: Option<Place<'tcx>>,
    },
    Const(String),
    Sym(String),
    Label(usize),
    IgnoredClobber,
}

/// Emits a `TerminatorKind::InlineAsm` block inside a MIR function.
pub fn emit_inline_asm<'tcx>(
    f: &mut Frame<'_, 'tcx>,
    template: &[InlineAsmTemplatePiece],
    operands: &[InlineAsmOperand<'tcx>],
    options: InlineAsmOptions,
    targets: &[BasicBlock],
    label_fn: &impl Fn(BasicBlock) -> String,
    next_bb: Option<BasicBlock>,
) -> Result<(), String> {
    let att = options.contains(InlineAsmOptions::ATT_SYNTAX);
    let noreturn = options.contains(InlineAsmOptions::NORETURN);
    let env = TypingEnv::fully_monomorphized();

    // --- 1. Register allocation (explicit regs first, then reg classes) ---
    let mut assigned: Vec<Option<RegUnit>> = vec![None; operands.len()];
    let mut in_used: Vec<RegUnit> = Vec::new();
    let mut out_used: Vec<RegUnit> = Vec::new();

    // Pass 1: lock explicit register constraints
    for (i, op) in operands.iter().enumerate() {
        let (reg_spec, uses_in, uses_out, is_discard) = match op {
            InlineAsmOperand::In { reg, .. } => (Some(*reg), true, false, false),
            InlineAsmOperand::Out { reg, late, place } => {
                (Some(*reg), !*late, true, place.is_none())
            }
            InlineAsmOperand::InOut { reg, .. } => (Some(*reg), true, true, false),
            _ => (None, false, false, false),
        };
        if let Some(InlineAsmRegOrRegClass::Reg(r)) = reg_spec {
            match map_explicit_reg(r) {
                Ok(unit) => {
                    assigned[i] = Some(unit);
                    if uses_in {
                        in_used.push(unit);
                    }
                    if uses_out {
                        out_used.push(unit);
                    }
                }
                Err(_) if is_discard => {
                    // Non-GP x86 clobber (e.g. xmm*/st*/mm*/k* from `clobber_abi("C")`):
                    // harmless no-op on 16-bit real-mode x86 where no FP/SIMD state is live.
                }
                Err(e) => return Err(e),
            }
        }
    }

    // Pass 2: allocate reg-class operands avoiding phase conflicts
    for (i, op) in operands.iter().enumerate() {
        let (reg_spec, uses_in, uses_out) = match op {
            InlineAsmOperand::In { reg, .. } => (Some(*reg), true, false),
            InlineAsmOperand::Out { reg, late, .. } => (Some(*reg), !*late, true),
            InlineAsmOperand::InOut { reg, .. } => (Some(*reg), true, true),
            _ => (None, false, false),
        };
        if let Some(InlineAsmRegOrRegClass::RegClass(cls)) = reg_spec {
            let cands = class_candidates(cls)?;
            let mut chosen = None;
            for &cand in cands {
                let conflict_in = uses_in && in_used.iter().any(|u| u.conflicts(cand));
                let conflict_out = uses_out && out_used.iter().any(|u| u.conflicts(cand));
                if !conflict_in && !conflict_out {
                    chosen = Some(cand);
                    break;
                }
            }
            let unit = chosen.ok_or_else(|| {
                format!("out of 16-bit x86 registers allocating inline asm operand #{i} ({cls:?})")
            })?;
            assigned[i] = Some(unit);
            if uses_in {
                in_used.push(unit);
            }
            if uses_out {
                out_used.push(unit);
            }
        }
    }

    // --- 2. Resolve operands, queue symbols, collect label targets ---
    let mut sym_kinds: HashMap<String, AsmRelocKind> = HashMap::new();
    let mut resolved: Vec<ResolvedOperand<'tcx>> = Vec::with_capacity(operands.len());
    let mut label_map: BTreeMap<usize, u16> = BTreeMap::new(); // target_index -> dispatch_id (1..)

    for (i, op) in operands.iter().enumerate() {
        match op {
            InlineAsmOperand::In { value, .. } => {
                let sz = layout(f.tcx, value.ty(f.body, f.tcx))?.size.bytes();
                resolved.push(ResolvedOperand::Reg {
                    unit: assigned[i].unwrap(),
                    ty_bytes: sz,
                    in_val: Some(value.clone()),
                    out_place: None,
                });
            }
            InlineAsmOperand::Out { place, .. } => {
                if let Some(unit) = assigned[i] {
                    let sz = if let Some(p) = place {
                        layout(f.tcx, p.ty(f.body, f.tcx).ty)?.size.bytes()
                    } else {
                        2
                    };
                    resolved.push(ResolvedOperand::Reg {
                        unit,
                        ty_bytes: sz,
                        in_val: None,
                        out_place: *place,
                    });
                } else {
                    resolved.push(ResolvedOperand::IgnoredClobber);
                }
            }
            InlineAsmOperand::InOut {
                in_value,
                out_place,
                ..
            } => {
                let sz = layout(f.tcx, in_value.ty(f.body, f.tcx))?.size.bytes();
                resolved.push(ResolvedOperand::Reg {
                    unit: assigned[i].unwrap(),
                    ty_bytes: sz,
                    in_val: Some(in_value.clone()),
                    out_place: *out_place,
                });
            }
            InlineAsmOperand::Const { value } => {
                resolved.push(ResolvedOperand::Const(format_const_int(f.tcx, value)?));
            }
            InlineAsmOperand::SymFn { value } => {
                let ty = value.const_.ty();
                let ty::FnDef(id, substs) = ty.kind() else {
                    return Err(format!("inline asm sym fn has non-FnDef type {ty}"));
                };
                let args = f.tcx.instantiate_bound_regions_with_erased(substs);
                let inst = Instance::resolve_for_fn_ptr(f.tcx, env, id, args)
                    .ok_or_else(|| format!("cannot resolve inline asm sym fn {id:?}"))?;
                if !f.tcx.is_foreign_item(inst.def_id()) {
                    f.queue.push(inst);
                }
                let sym = super::symbol(f.tcx, inst);
                sym_kinds.insert(sym.clone(), AsmRelocKind::Far32);
                resolved.push(ResolvedOperand::Sym(sym));
            }
            InlineAsmOperand::SymStatic { def_id } => {
                let sym = f.consts.intern_static(f.tcx, *def_id, f.queue)?;
                sym_kinds.insert(sym.clone(), AsmRelocKind::Near16);
                resolved.push(ResolvedOperand::Sym(sym));
            }
            InlineAsmOperand::Label { target_index } => {
                let next_id = (label_map.len() + 1) as u16;
                label_map.entry(*target_index).or_insert(next_id);
                resolved.push(ResolvedOperand::Label(*target_index));
            }
        }
    }

    // --- 3. Expand template string ---
    let mut asm_src = String::new();
    for piece in template {
        match piece {
            InlineAsmTemplatePiece::String(s) => asm_src.push_str(s),
            InlineAsmTemplatePiece::Placeholder {
                operand_idx,
                modifier,
                ..
            } => {
                let op = resolved
                    .get(*operand_idx)
                    .ok_or_else(|| format!("asm placeholder index {operand_idx} out of bounds"))?;
                match op {
                    ResolvedOperand::Reg { unit, ty_bytes, .. } => {
                        asm_src.push_str(&unit.format(*modifier, *ty_bytes, att)?);
                    }
                    ResolvedOperand::Const(s) | ResolvedOperand::Sym(s) => {
                        asm_src.push_str(s);
                    }
                    ResolvedOperand::Label(target_index) => {
                        asm_src.push_str(&format!(".L_r16_lbl_{target_index}"));
                    }
                    ResolvedOperand::IgnoredClobber => {
                        return Err(format!(
                            "cannot format non-GP clobber operand #{operand_idx} in asm template"
                        ));
                    }
                }
            }
        }
    }

    let has_regs = resolved.iter().any(|r| {
        matches!(
            r,
            ResolvedOperand::Reg {
                in_val: Some(_),
                ..
            } | ResolvedOperand::Reg {
                out_place: Some(_),
                ..
            }
        )
    });
    let asm_slot = if has_regs || !label_map.is_empty() {
        Some(f.slots.asm_slot.ok_or("missing asm_slot for InlineAsm")?)
    } else {
        None
    };

    // Append label-dispatch trampolines if the template uses `label` operands.
    if !label_map.is_empty() {
        let flag_off = asm_slot.unwrap() + 24;
        asm_src.push('\n');
        if !noreturn {
            asm_src.push_str("jmp .L_r16_asm_done\n");
        }
        for (&target_index, &disp_id) in &label_map {
            asm_src.push_str(&format!(".L_r16_lbl_{target_index}:\n"));
            if att {
                asm_src.push_str(&format!("movw ${disp_id}, {flag_off}(%bp)\n"));
            } else {
                let sign_off = if flag_off >= 0 {
                    format!("+{flag_off}")
                } else {
                    format!("{flag_off}")
                };
                asm_src.push_str(&format!("mov word ptr [bp{sign_off}], {disp_id}\n"));
            }
            asm_src.push_str("jmp .L_r16_asm_done\n");
        }
        asm_src.push_str(".L_r16_asm_done:\n");
    }

    // --- 4. Assemble via asm16 ---
    let syntax = if att {
        AsmSyntax::Att
    } else {
        AsmSyntax::Intel
    };
    let allow_186 = f.cpu >= 186;
    let allow_286 = f.cpu >= 286;
    let allow_386 = f.cpu >= 386;
    let assembled =
        asm16::assemble_16_with_syms(&asm_src, syntax, allow_186, allow_286, allow_386, |sym| {
            sym_kinds.get(sym).copied()
        })
        .map_err(|e| format!("inline asm error: {e}\n--- expanded asm ---\n{asm_src}"))?;

    // --- 5. Pre-asm materialization into BP save buffer, then bulk load into GP regs ---
    if let Some(slot) = asm_slot {
        if !label_map.is_empty() {
            // Reset label dispatch flag to 0 (fallthrough).
            f.code.bp_operand(0xc7, 0, slot + 24);
            f.code.word(0);
        }

        // Track which parent 16/32-bit regs need loading (0=none, 2=16-bit, 4=32-bit).
        let mut load_width = [0u8; 6];
        for op in &resolved {
            if let ResolvedOperand::Reg {
                unit,
                ty_bytes,
                in_val: Some(val),
                ..
            } = op
            {
                let p = unit.parent();
                let off = slot + (p as i16) * 4;
                f.operand(val)?;
                match *unit {
                    RegUnit::Byte(_, high) => {
                        f.code.bp_operand(0x88, 0, off + i16::from(high)); // mov [bp+off+h], al
                        load_width[p as usize] = load_width[p as usize].max(2);
                    }
                    RegUnit::Word(_) => {
                        if *ty_bytes == 4 {
                            if f.cpu < 386 {
                                return Err(
                                    "32-bit inline asm register operand requires --cpu 386".into(),
                                );
                            }
                            f.code.bp_operand(0x89, 0, off); // mov [bp+off], ax
                            f.code.bp_operand(0x89, 2, off + 2); // mov [bp+off+2], dx
                            load_width[p as usize] = 4;
                        } else {
                            // 1 or 2 bytes (f.operand zero-extends 1B to AX)
                            f.code.bp_operand(0x89, 0, off); // mov [bp+off], ax
                            load_width[p as usize] = load_width[p as usize].max(2);
                        }
                    }
                }
            }
        }
        for (p, &w) in load_width.iter().enumerate() {
            if w == 0 {
                continue;
            }
            let code = RegUnit::x86_word_code(p as u8);
            let off = slot + (p as i16) * 4;
            if w == 4 {
                f.code.emit(&[0x66]); // 32-bit mov r32, [bp+off]
            }
            f.code.bp_operand(0x8b, code, off);
        }
    }

    // --- 6. Emit assembled machine code + relocations ---
    append_asm_output(f.code, assembled);

    // --- 7. Post-asm writeback & control-flow dispatch ---
    if let Some(slot) = asm_slot {
        // Save all live output physical registers immediately before any store_reg_to_place.
        for op in &resolved {
            if let ResolvedOperand::Reg {
                unit,
                ty_bytes,
                out_place: Some(_),
                ..
            } = op
            {
                let p = unit.parent();
                let off = slot + (p as i16) * 4;
                match *unit {
                    RegUnit::Byte(bp, high) => {
                        let rc = RegUnit::x86_byte_code(bp, high);
                        f.code.bp_operand(0x88, rc, off + i16::from(high)); // mov [bp+off+h], r8
                    }
                    RegUnit::Word(_) => {
                        let rc = RegUnit::x86_word_code(p);
                        if *ty_bytes == 4 {
                            if f.cpu < 386 {
                                return Err(
                                    "32-bit inline asm register output requires --cpu 386".into()
                                );
                            }
                            f.code.emit(&[0x66]); // mov [bp+off], r32
                        }
                        f.code.bp_operand(0x89, rc, off);
                    }
                }
            }
        }

        // Dispatch label targets first if any label fired.
        if !label_map.is_empty() {
            let flag_off = slot + 24;
            f.code.bp_operand(0x8b, 0, flag_off); // mov ax, [bp+flag]
            for (&target_index, &disp_id) in &label_map {
                let bb = targets[target_index];
                f.code.emit(&[0x3d]); // cmp ax, disp_id
                f.code.word(disp_id);
                f.emit_branch(0x74, &label_fn(bb));
            }
        }

        if !noreturn {
            // Copy saved register outputs into destination places.
            for op in &resolved {
                if let ResolvedOperand::Reg {
                    unit,
                    ty_bytes,
                    out_place: Some(place),
                    ..
                } = op
                {
                    let p = unit.parent();
                    let off = slot + (p as i16) * 4;
                    match *unit {
                        RegUnit::Byte(_, high) => {
                            f.code.emit(&[0x31, 0xc0]); // xor ax, ax
                            f.code.bp_operand(0x8a, 0, off + i16::from(high)); // mov al, [bp+off+h]
                        }
                        RegUnit::Word(_) => {
                            if *ty_bytes == 1 {
                                f.code.emit(&[0x31, 0xc0]); // xor ax, ax
                                f.code.bp_operand(0x8a, 0, off); // mov al, [bp+off]
                            } else if *ty_bytes == 4 {
                                f.code.bp_operand(0x8b, 0, off);
                                f.code.bp_operand(0x8b, 2, off + 2);
                            } else {
                                f.code.bp_operand(0x8b, 0, off);
                            }
                        }
                    }
                    f.store_reg_to_place(*place)?;
                }
            }
        }
    }

    if !noreturn
        && let Some(&fallthrough) = targets.first()
        && Some(fallthrough) != next_bb
    {
        f.emit_jmp(&label_fn(fallthrough));
    }
    Ok(())
}

/// Returns true if the local crate defines any `core::arch::global_asm!` items.
pub fn has_global_asms(tcx: TyCtxt<'_>) -> bool {
    tcx.hir_crate_items(())
        .free_items()
        .any(|id| matches!(tcx.hir_item(id).kind, rustc_hir::ItemKind::GlobalAsm { .. }))
}

/// Emits all `core::arch::global_asm!` items in the local crate into `seg`.
pub fn emit_global_asms<'tcx>(
    tcx: TyCtxt<'tcx>,
    cpu: u16,
    seg: &mut Segment,
    consts: &mut DataCollector<'tcx>,
    queue: &mut Vec<Instance<'tcx>>,
) -> Result<(), String> {
    let env = TypingEnv::fully_monomorphized();
    for item_id in tcx.hir_crate_items(()).free_items() {
        let item = tcx.hir_item(item_id);
        let rustc_hir::ItemKind::GlobalAsm { asm, .. } = item.kind else {
            continue;
        };
        let att = asm.options.contains(InlineAsmOptions::ATT_SYNTAX);
        let mut sym_kinds: HashMap<String, AsmRelocKind> = HashMap::new();
        let mut op_strs: Vec<String> = Vec::with_capacity(asm.operands.len());

        for (op, _span) in asm.operands {
            match op {
                rustc_hir::InlineAsmOperand::Const { anon_const } => {
                    let def_id = anon_const.def_id.to_def_id();
                    let val = tcx
                        .const_eval_poly(def_id)
                        .map_err(|e| format!("global_asm const eval: {e:?}"))?;
                    let ty = tcx
                        .normalize_erasing_regions(env, tcx.type_of(def_id).instantiate_identity());
                    let width = layout(tcx, ty)?.size.bytes();
                    let bits = val
                        .try_to_scalar_int()
                        .ok_or("non-scalar global_asm const")?
                        .to_bits_unchecked();
                    if is_signed(ty) {
                        let s: i128 = match width {
                            1 => bits as u8 as i8 as i128,
                            2 => bits as u16 as i16 as i128,
                            4 => bits as u32 as i32 as i128,
                            8 => bits as u64 as i64 as i128,
                            _ => bits as i128,
                        };
                        op_strs.push(s.to_string());
                    } else {
                        op_strs.push(bits.to_string());
                    }
                }
                rustc_hir::InlineAsmOperand::SymFn { expr } => {
                    let typeck = tcx.typeck(item_id.owner_id.def_id);
                    let ty = typeck.expr_ty(expr);
                    let ty::FnDef(id, substs) = ty.kind() else {
                        return Err(format!("global_asm sym fn has non-FnDef type {ty}"));
                    };
                    let args = tcx.instantiate_bound_regions_with_erased(substs);
                    let inst = Instance::resolve_for_fn_ptr(tcx, env, id, args)
                        .ok_or_else(|| format!("cannot resolve global_asm sym fn {id:?}"))?;
                    if !tcx.is_foreign_item(inst.def_id()) {
                        queue.push(inst);
                    }
                    let sym = super::symbol(tcx, inst);
                    sym_kinds.insert(sym.clone(), AsmRelocKind::Far32);
                    op_strs.push(sym);
                }
                rustc_hir::InlineAsmOperand::SymStatic { path, def_id } => {
                    let _ = path;
                    let sym = consts.intern_static(tcx, *def_id, queue)?;
                    sym_kinds.insert(sym.clone(), AsmRelocKind::Near16);
                    op_strs.push(sym);
                }
                other => {
                    return Err(format!("unsupported global_asm operand {other:?}"));
                }
            }
        }

        let mut asm_src = String::new();
        for piece in asm.template {
            match piece {
                InlineAsmTemplatePiece::String(s) => asm_src.push_str(s),
                InlineAsmTemplatePiece::Placeholder { operand_idx, .. } => {
                    let s = op_strs
                        .get(*operand_idx)
                        .ok_or_else(|| format!("global_asm placeholder {operand_idx} OOB"))?;
                    asm_src.push_str(s);
                }
            }
        }

        let syntax = if att {
            AsmSyntax::Att
        } else {
            AsmSyntax::Intel
        };
        let out = asm16::assemble_16_with_syms(
            &asm_src,
            syntax,
            cpu >= 186,
            cpu >= 286,
            cpu >= 386,
            |sym| sym_kinds.get(sym).copied(),
        )
        .map_err(|e| format!("global_asm error: {e}\n--- expanded asm ---\n{asm_src}"))?;
        append_asm_output(seg, out);
    }
    Ok(())
}
