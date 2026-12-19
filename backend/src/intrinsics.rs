//! Inline lowering of `rustc` `InstanceKind::Intrinsic` calls for real-mode x86.
use super::integer::BitOp;
use super::layout::{address, is_signed, is_simple_bp_place, layout};
use super::mir::{Frame, MemBase};
use super::softfloat::SoftFloatHelper;
use rustc_hir::def_id::DefId;
use rustc_middle::mir::*;
use rustc_middle::ty::{self, GenericArgs};
use rustc_span::Spanned;

pub enum IntrinsicResult {
    Continues,
    Diverges,
    UseFallback,
}

/// These integer operations preserve register locals and need no stack
/// scratch when the input fits in four bytes.
pub(crate) fn scalar_integer_intrinsic(name: &str) -> bool {
    matches!(
        name,
        "cttz"
            | "cttz_nonzero"
            | "ctlz"
            | "ctlz_nonzero"
            | "ctpop"
            | "bswap"
            | "bitreverse"
            | "rotate_left"
            | "rotate_right"
            | "integer_min"
            | "integer_max"
            | "saturating_add"
            | "saturating_sub"
    )
}

/// Emits code for an intrinsic call and writes its result into `destination`.
pub fn emit_intrinsic<'tcx>(
    f: &mut Frame<'_, 'tcx>,
    def_id: DefId,
    substs: GenericArgs<'tcx>,
    args: &[Spanned<Operand<'tcx>>],
    destination: Place<'tcx>,
    source_info: SourceInfo,
) -> Result<IntrinsicResult, String> {
    let name_sym = f.tcx.item_name(def_id);
    let name = name_sym.as_str();
    let dest_ty = destination.ty(f.body, f.tcx).ty;
    let dest_size = layout(f.tcx, dest_ty)?.size.bytes();
    let env = ty::TypingEnv::fully_monomorphized();

    match name {
        // --- Diverging / control ---
        "abort" | "abort_immediate" | "unreachable" => {
            f.code.far_call("rust16_abort");
            Ok(IntrinsicResult::Diverges)
        }
        "breakpoint" => {
            f.code.emit(&[0xcc]); // int 3
            Ok(IntrinsicResult::Continues)
        }

        // --- No-ops / hints / assertions / fences ---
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
        | "atomic_singlethreadfence" => Ok(IntrinsicResult::Continues),

        // --- Pass-through / identity / transmute ---
        "likely" | "unlikely" | "black_box" | "transmute" | "transmute_unchecked" => {
            f.copy_operand_to_place(&args[0].node, destination)?;
            Ok(IntrinsicResult::Continues)
        }

        // --- Compile-time constants ---
        "ub_checks" => {
            f.immediate(u128::from(f.tcx.sess.ub_checks()), dest_size)?;
            f.store_reg_to_place(destination)?;
            Ok(IntrinsicResult::Continues)
        }
        "contract_checks" => {
            f.immediate(u128::from(f.tcx.sess.contract_checks()), dest_size)?;
            f.store_reg_to_place(destination)?;
            Ok(IntrinsicResult::Continues)
        }
        "is_val_statically_known" => {
            f.immediate(0, dest_size)?;
            f.store_reg_to_place(destination)?;
            Ok(IntrinsicResult::Continues)
        }
        "needs_drop" => {
            let ty = substs.type_at(0);
            let v = u128::from(ty.needs_drop(f.tcx, env));
            f.immediate(v, dest_size)?;
            f.store_reg_to_place(destination)?;
            Ok(IntrinsicResult::Continues)
        }
        "size_of" => {
            let sz = layout(f.tcx, substs.type_at(0))?.size.bytes() as u128;
            f.immediate(sz, dest_size)?;
            f.store_reg_to_place(destination)?;
            Ok(IntrinsicResult::Continues)
        }
        "align_of" | "min_align_of" => {
            let al = layout(f.tcx, substs.type_at(0))?.align.bytes() as u128;
            f.immediate(al, dest_size)?;
            f.store_reg_to_place(destination)?;
            Ok(IntrinsicResult::Continues)
        }
        "variant_count" => {
            let ty = substs.type_at(0);
            let count = match ty.kind() {
                ty::Adt(adt, _) => adt.variants().len() as u128,
                _ => 0,
            };
            f.immediate(count, dest_size)?;
            f.store_reg_to_place(destination)?;
            Ok(IntrinsicResult::Continues)
        }
        "type_name" => {
            let ty = substs.type_at(0);
            let type_name_str = ty.to_string();
            let bytes = type_name_str.as_bytes();
            let sym = f.consts.intern_bytes(1, bytes);
            f.code.mov_reg_near(0, &sym, 0);
            f.code.emit(&[0xba]);
            f.code.word(bytes.len() as u16);
            f.store_reg_to_place(destination)?;
            Ok(IntrinsicResult::Continues)
        }
        "type_id" => {
            let ty = substs.type_at(0);
            let hash: u128 = f.tcx.type_id_hash(ty).as_u128();
            let sym = f.consts.intern_bytes(2, &hash.to_le_bytes());
            f.code.mov_reg_near(0, &sym, 0);
            f.copy_from_near_ptr_to_place(destination, dest_size)?;
            Ok(IntrinsicResult::Continues)
        }
        "type_id_eq" => {
            let lbl = f.fresh_label("tid_eq");
            f.addr_of_operand_to_si(&args[0].node)?;
            f.code.emit(&[0x56]); // push si
            f.addr_of_operand_to_si(&args[1].node)?;
            f.code.emit(&[
                0x89, 0xf7, 0x5e, 0x1e, 0x07, 0xb9, 16, 0, 0x31, 0xc0, 0xf3, 0xa6,
            ]);
            // mov di, si; pop si; push ds; pop es; mov cx, 16; xor ax, ax; repe cmpsb
            f.emit_branch(0x75, &lbl); // jne done
            f.code.emit(&[0x40]); // inc ax
            f.emit_label(&lbl);
            f.store_reg_to_place(destination)?;
            Ok(IntrinsicResult::Continues)
        }
        "vtable_size" | "vtable_align" => {
            // VTable layout: [0]=drop, [2]=size, [4]=align
            f.operand(&args[0].node)?; // AX = vtable ptr
            let off = if name == "vtable_size" { 2u8 } else { 4u8 };
            f.code.emit(&[0x89, 0xc3, 0x8b, 0x47, off]); // mov bx, ax; mov ax, [bx+off]
            f.store_reg_to_place(destination)?;
            Ok(IntrinsicResult::Continues)
        }
        "ptr_metadata" => {
            if dest_size > 0 {
                f.operand(&args[0].node)?; // wide ptr: AX = data, DX = meta
                f.code.emit(&[0x89, 0xd0]); // mov ax, dx
                f.store_reg_to_place(destination)?;
            }
            Ok(IntrinsicResult::Continues)
        }
        "aggregate_raw_ptr" => {
            f.operand(&args[0].node)?; // AX = data ptr
            if dest_size == 4 {
                f.code.emit(&[0x50]);
                f.operand(&args[1].node)?; // AX = meta
                f.code.emit(&[0x89, 0xc2, 0x58]); // mov dx, ax; pop ax
            }
            f.store_reg_to_place(destination)?;
            Ok(IntrinsicResult::Continues)
        }
        "size_of_val" => {
            let ty = substs.type_at(0);
            let ty_layout = layout(f.tcx, ty)?;
            if ty_layout.is_sized() {
                f.immediate(ty_layout.size.bytes() as u128, dest_size)?;
            } else {
                let tail = f.tcx.struct_tail_for_codegen(ty, env);
                let head = ty_layout.size.bytes() as u16;
                let head_align = ty_layout.align.bytes() as u16;
                f.operand(&args[0].node)?; // DX = metadata (len or vtable)
                match tail.kind() {
                    ty::Str => {
                        f.code.emit(&[0x89, 0xd0]); // mov ax, dx
                        if head != 0 {
                            f.code.arithmetic_word(0xc0, head); // add ax, head
                        }
                        if head_align > 1 {
                            f.code.arithmetic_word(0xc0, head_align - 1);
                            f.code.emit(&[0x25]);
                            f.code.word(!(head_align - 1));
                        }
                    }
                    ty::Slice(elem) => {
                        let stride = layout(f.tcx, elem)?.size.bytes();
                        f.code.emit(&[0x89, 0xd6]); // mov si, dx
                        f.scale_index(stride)?;
                        f.code.emit(&[0x89, 0xf0]); // mov ax, si
                        if head != 0 {
                            f.code.arithmetic_word(0xc0, head);
                        }
                        if head_align > 1 {
                            f.code.arithmetic_word(0xc0, head_align - 1);
                            f.code.emit(&[0x25]);
                            f.code.word(!(head_align - 1));
                        }
                    }
                    ty::Dynamic(..) => {
                        // VTable layout: [0]=drop, [2]=size, [4]=align
                        f.code.emit(&[0x89, 0xd3, 0x8b, 0x47, 2]); // mov bx, dx; mov ax, [bx+2]
                        if head != 0 || head_align > 1 {
                            // tail_align = [bx+4]; tail_off = align_up(head, tail_align);
                            // total_align = max(head_align, tail_align);
                            // size = align_up(tail_off + [bx+2], total_align)
                            f.code.emit(&[0x8b, 0x4f, 4]); // mov cx, [bx+4]
                            if head != 0 {
                                f.code.emit(&[0xbe]); // mov si, head
                                f.code.word(head);
                                f.code.emit(&[
                                    0x89, 0xcf, 0x4f, 0x01, 0xfe, 0xf7, 0xd7, 0x21, 0xfe, 0x01,
                                    0xf0,
                                ]);
                                // mov di, cx; dec di; add si, di; not di; and si, di; add ax, si
                            }
                            if head_align > 1 {
                                let l_keep = f.fresh_label("sov_align");
                                f.code.emit(&[0x81, 0xf9]); // cmp cx, head_align
                                f.code.word(head_align);
                                f.emit_branch(0x73, &l_keep); // jae keep
                                f.code.emit(&[0xb9]); // mov cx, head_align
                                f.code.word(head_align);
                                f.emit_label(&l_keep);
                            }
                            f.code.emit(&[0x49, 0x01, 0xc8, 0xf7, 0xd1, 0x21, 0xc8]);
                            // dec cx; add ax, cx; not cx; and ax, cx
                        }
                    }
                    _ => return Err(format!("size_of_val on unsupported unsized type {ty}")),
                }
            }
            f.store_reg_to_place(destination)?;
            Ok(IntrinsicResult::Continues)
        }
        "align_of_val" | "min_align_of_val" => {
            let ty = substs.type_at(0);
            let ty_layout = layout(f.tcx, ty)?;
            if ty_layout.is_sized() {
                f.immediate(ty_layout.align.bytes() as u128, dest_size)?;
            } else {
                let tail = f.tcx.struct_tail_for_codegen(ty, env);
                let head_align = ty_layout.align.bytes() as u16;
                match tail.kind() {
                    ty::Str | ty::Slice(_) => {
                        f.immediate(head_align as u128, dest_size)?;
                    }
                    ty::Dynamic(..) => {
                        f.operand(&args[0].node)?; // DX = vtable
                        f.code.emit(&[0x89, 0xd3, 0x8b, 0x47, 4]); // mov bx, dx; mov ax, [bx+4]
                        if head_align > 1 {
                            let l_keep = f.fresh_label("aov_align");
                            f.code.emit(&[0x3d]); // cmp ax, head_align
                            f.code.word(head_align);
                            f.emit_branch(0x73, &l_keep); // jae keep
                            f.code.emit(&[0xb8]);
                            f.code.word(head_align);
                            f.emit_label(&l_keep);
                        }
                    }
                    _ => return Err(format!("align_of_val on unsupported unsized type {ty}")),
                }
            }
            f.store_reg_to_place(destination)?;
            Ok(IntrinsicResult::Continues)
        }

        // --- Memory operations ---
        "copy_nonoverlapping" | "volatile_copy_nonoverlapping_memory" => {
            let stride = layout(f.tcx, substs.type_at(0))?.size.bytes();
            f.emit_copy_nonoverlapping(&args[0].node, &args[1].node, &args[2].node, stride)?;
            Ok(IntrinsicResult::Continues)
        }
        "copy" | "volatile_copy_memory" => {
            let stride = layout(f.tcx, substs.type_at(0))?.size.bytes();
            emit_memmove(f, &args[0].node, &args[1].node, &args[2].node, stride)?;
            Ok(IntrinsicResult::Continues)
        }
        "write_bytes" | "volatile_set_memory" => {
            let stride = layout(f.tcx, substs.type_at(0))?.size.bytes();
            if stride != 0 {
                f.operand(&args[0].node)?; // dst
                f.code.emit(&[0x50]); // push dst
                f.operand(&args[1].node)?; // val (u8 in AL)
                f.code.emit(&[0x50]); // push val
                f.operand(&args[2].node)?; // count
                f.code.emit(&[0x89, 0xc6]); // mov si, ax
                f.scale_index(stride)?;
                // Word-wide fill: mov cx, si; pop ax; pop di; push ds; pop es;
                // mov ah, al; shr cx, 1; rep stosw; jnc +1; stosb
                f.code.emit(&[
                    0x89, 0xf1, 0x58, 0x5f, 0x1e, 0x07, 0x88, 0xc4, 0xd1, 0xe9, 0xf3, 0xab, 0x73,
                    1, 0xaa,
                ]);
            }
            Ok(IntrinsicResult::Continues)
        }
        "compare_bytes" => {
            emit_compare_bytes(f, &args[0].node, &args[1].node, &args[2].node)?;
            f.store_reg_to_place(destination)?;
            Ok(IntrinsicResult::Continues)
        }
        "raw_eq" => {
            let size = layout(f.tcx, substs.type_at(0))?.size.bytes();
            if size == 0 {
                f.immediate(1, 1)?;
            } else {
                let lbl = f.fresh_label("raw_eq");
                f.operand(&args[0].node)?;
                f.code.emit(&[0x50]); // push a
                f.operand(&args[1].node)?;
                f.code.emit(&[0x89, 0xc7, 0x5e, 0x1e, 0x07, 0xb9]); // mov di, ax; pop si; push ds; pop es; mov cx, size
                f.code.word(size as u16);
                f.code.emit(&[0x31, 0xc0, 0xf3, 0xa6]); // xor ax, ax; repe cmpsb
                f.emit_branch(0x75, &lbl); // jne done
                f.code.emit(&[0x40]); // inc ax
                f.emit_label(&lbl);
            }
            f.store_reg_to_place(destination)?;
            Ok(IntrinsicResult::Continues)
        }
        "volatile_load" | "unaligned_volatile_load" | "read_via_copy" => {
            let elem_size = layout(f.tcx, substs.type_at(0))?.size.bytes();
            if elem_size > 0 {
                f.operand(&args[0].node)?; // ptr in AX
                f.copy_from_near_ptr_to_place(destination, elem_size)?;
            }
            Ok(IntrinsicResult::Continues)
        }
        "volatile_store" | "unaligned_volatile_store" | "nontemporal_store" | "write_via_move" => {
            let elem_size = layout(f.tcx, substs.type_at(0))?.size.bytes();
            if elem_size > 0 {
                f.operand(&args[0].node)?; // dst ptr in AX
                f.code.emit(&[0x50]); // push dst
                if elem_size <= 4 {
                    f.operand(&args[1].node)?; // value in AX / DX:AX
                    f.code.emit(&[0x5b]); // pop bx
                    f.store_reg_via_bx(elem_size)?;
                } else {
                    f.addr_of_operand_to_si(&args[1].node)?;
                    f.code.emit(&[0x5f, 0x1e, 0x07, 0xb9]); // pop di; push ds; pop es; mov cx, size
                    f.code.word(elem_size as u16);
                    f.code.emit(&[0xf3, 0xa4]);
                }
            }
            Ok(IntrinsicResult::Continues)
        }

        // --- Interrupt-safe atomics (8/16/32/64-bit, PUSHF; CLI; ...; POPF) ---
        "atomic_load" => {
            let width = layout(f.tcx, substs.type_at(0))?.size.bytes();
            if width == 8 {
                let sa = f
                    .slots
                    .scratch_a
                    .ok_or("missing scratch_a for atomic_load64")?;
                f.operand(&args[0].node)?;
                f.code.emit(&[0x89, 0xc3, 0x9c, 0xfa]); // mov bx, ax; pushf; cli
                load_u64_via_bx_to_bp(f, sa);
                f.code.emit(&[0x9d]); // popf
                f.copy_bp_u64_to_place(sa, destination)?;
                return Ok(IntrinsicResult::Continues);
            }
            if !matches!(width, 1 | 2 | 4) {
                return Err(format!("unsupported atomic_load width {width}"));
            }
            f.operand(&args[0].node)?;
            f.code.emit(&[0x89, 0xc3, 0x9c, 0xfa]); // mov bx, ax; pushf; cli
            f.load_reg_via_bx(width)?;
            f.code.emit(&[0x9d]); // popf
            f.store_reg_to_place(destination)?;
            Ok(IntrinsicResult::Continues)
        }
        "atomic_store" => {
            let width = layout(f.tcx, substs.type_at(0))?.size.bytes();
            if width == 8 {
                let sa = f
                    .slots
                    .scratch_a
                    .ok_or("missing scratch_a for atomic_store64")?;
                let sb = f
                    .slots
                    .scratch_b
                    .ok_or("missing scratch_b for atomic_store64")?;
                f.operand(&args[0].node)?;
                f.code.bp_operand(0x89, 0, sb); // [bp+sb] = dst ptr
                f.eval_u64_to_bp(&args[1].node, sa)?;
                f.code.bp_operand(0x8b, 3, sb); // mov bx, dst
                f.code.emit(&[0x9c, 0xfa]); // pushf; cli
                store_u64_bp_via_bx(f, sa);
                f.code.emit(&[0x9d]); // popf
                return Ok(IntrinsicResult::Continues);
            }
            if !matches!(width, 1 | 2 | 4) {
                return Err(format!("unsupported atomic_store width {width}"));
            }
            let sa = f
                .slots
                .scratch_a
                .ok_or("missing scratch_a for atomic_store")?;
            f.operand(&args[0].node)?;
            f.code.bp_operand(0x89, 0, sa); // [bp+sa] = dst ptr
            f.operand(&args[1].node)?; // val in AX / DX:AX
            f.code.bp_operand(0x8b, 3, sa); // mov bx, [bp+sa]
            f.code.emit(&[0x9c, 0xfa]); // pushf; cli
            f.store_reg_via_bx(width)?;
            f.code.emit(&[0x9d]); // popf
            Ok(IntrinsicResult::Continues)
        }
        "atomic_xchg" => {
            let width = layout(f.tcx, substs.type_at(0))?.size.bytes();
            if width == 8 {
                let sa = f
                    .slots
                    .scratch_a
                    .ok_or("missing scratch_a for atomic_xchg64")?;
                let sb = f
                    .slots
                    .scratch_b
                    .ok_or("missing scratch_b for atomic_xchg64")?;
                f.operand(&args[0].node)?;
                f.code.bp_operand(0x89, 0, sb); // [bp+sb] = dst ptr
                f.eval_u64_to_bp(&args[1].node, sa)?;
                f.code.bp_operand(0x8b, 3, sb); // mov bx, dst
                f.code.emit(&[0x9c, 0xfa]); // pushf; cli
                load_u64_via_bx_to_bp(f, sb + 2);
                store_u64_bp_via_bx(f, sa);
                f.code.emit(&[0x9d]); // popf
                f.copy_bp_u64_to_place(sb + 2, destination)?;
                return Ok(IntrinsicResult::Continues);
            }
            if !matches!(width, 1 | 2 | 4) {
                return Err(format!("unsupported atomic_xchg width {width}"));
            }
            let sa = f
                .slots
                .scratch_a
                .ok_or("missing scratch_a for atomic_xchg")?;
            let sb = f
                .slots
                .scratch_b
                .ok_or("missing scratch_b for atomic_xchg")?;
            f.operand(&args[0].node)?;
            f.code.bp_operand(0x89, 0, sb); // [bp+sb] = dst ptr
            f.operand(&args[1].node)?;
            f.store_reg_to_bp(sa, width)?; // [bp+sa] = new val
            f.code.bp_operand(0x8b, 3, sb); // mov bx, dst
            f.code.emit(&[0x9c, 0xfa]); // pushf; cli
            f.load_reg_via_bx(width)?;
            f.store_reg_to_bp(sb + 2, width)?; // save old
            f.load_reg_from_bp(sa, width)?;
            f.store_reg_via_bx(width)?;
            f.code.emit(&[0x9d]); // popf
            f.load_reg_from_bp(sb + 2, width)?;
            f.store_reg_to_place(destination)?;
            Ok(IntrinsicResult::Continues)
        }
        "atomic_cxchg" | "atomic_cxchgweak" => {
            emit_atomic_cxchg(
                f,
                substs.type_at(0),
                &args[0].node,
                &args[1].node,
                &args[2].node,
                destination,
            )?;
            Ok(IntrinsicResult::Continues)
        }
        "atomic_xadd" | "atomic_xsub" | "atomic_and" | "atomic_nand" | "atomic_or"
        | "atomic_xor" | "atomic_max" | "atomic_min" | "atomic_umax" | "atomic_umin" => {
            emit_atomic_rmw(
                f,
                name,
                substs.type_at(0),
                &args[0].node,
                &args[1].node,
                destination,
            )?;
            Ok(IntrinsicResult::Continues)
        }

        // --- Pointer intrinsics ---
        "offset" | "arith_offset" => {
            f.emit_binop_to_place(destination, BinOp::Offset, &args[0].node, &args[1].node)?;
            Ok(IntrinsicResult::Continues)
        }
        "ptr_offset_from" | "ptr_offset_from_unsigned" => {
            let unsigned = name == "ptr_offset_from_unsigned";
            let stride = layout(f.tcx, substs.type_at(0))?.size.bytes();
            f.operand(&args[0].node)?; // a
            f.code.emit(&[0x50]);
            f.operand(&args[1].node)?; // b
            f.code.emit(&[0x89, 0xc1, 0x58, 0x29, 0xc8]); // mov cx, ax; pop ax; sub ax, cx
            if stride > 1 {
                f.code.emit(&[0xb9]);
                f.code.word(stride as u16);
                if unsigned {
                    f.code.emit(&[0x31, 0xd2, 0xf7, 0xf1]); // xor dx, dx; div cx
                } else {
                    f.code.emit(&[0x99, 0xf7, 0xf9]); // cwd; idiv cx
                }
            }
            f.store_reg_to_place(destination)?;
            Ok(IntrinsicResult::Continues)
        }
        "ptr_guaranteed_cmp" => {
            // Returns 1 if equal, 0 if unequal (2 = unknown, not needed since ptrs are concrete).
            f.emit_binop_to_place(destination, BinOp::Eq, &args[0].node, &args[1].node)?;
            Ok(IntrinsicResult::Continues)
        }
        "ptr_mask" => {
            f.operand(&args[0].node)?; // ptr in AX (and DX if wide)
            let width = layout(f.tcx, args[0].node.ty(f.body, f.tcx))?.size.bytes();
            if width == 4 {
                f.code.emit(&[0x52, 0x50]); // push dx; push ax
                f.operand(&args[1].node)?; // mask in AX
                f.code.emit(&[0x59, 0x5a, 0x21, 0xc8]); // pop cx; pop dx; and ax, cx
            } else {
                f.code.emit(&[0x50]);
                f.operand(&args[1].node)?;
                f.code.emit(&[0x59, 0x21, 0xc8]);
            }
            f.store_reg_to_place(destination)?;
            Ok(IntrinsicResult::Continues)
        }

        // --- Arithmetic & comparison intrinsics ---
        "wrapping_add" | "unchecked_add" | "fadd_fast" | "fadd_algebraic" => {
            f.emit_binop_to_place(destination, BinOp::Add, &args[0].node, &args[1].node)?;
            Ok(IntrinsicResult::Continues)
        }
        "wrapping_sub" | "unchecked_sub" | "fsub_fast" | "fsub_algebraic" => {
            f.emit_binop_to_place(destination, BinOp::Sub, &args[0].node, &args[1].node)?;
            Ok(IntrinsicResult::Continues)
        }
        "wrapping_mul" | "unchecked_mul" | "fmul_fast" | "fmul_algebraic" => {
            f.emit_binop_to_place(destination, BinOp::Mul, &args[0].node, &args[1].node)?;
            Ok(IntrinsicResult::Continues)
        }
        "unchecked_div" | "exact_div" | "fdiv_fast" | "fdiv_algebraic" => {
            f.emit_binop_to_place(destination, BinOp::Div, &args[0].node, &args[1].node)?;
            Ok(IntrinsicResult::Continues)
        }
        "unchecked_rem" | "frem_fast" | "frem_algebraic" => {
            f.emit_binop_to_place(destination, BinOp::Rem, &args[0].node, &args[1].node)?;
            Ok(IntrinsicResult::Continues)
        }
        "float_to_int_unchecked" => {
            f.emit_cast_to_place(destination, CastKind::FloatToInt, &args[0].node, dest_ty)?;
            Ok(IntrinsicResult::Continues)
        }
        "fabs" | "fabsf32" | "fabsf64" => {
            match dest_size {
                4 => {
                    f.operand(&args[0].node)?;
                    f.code.emit(&[0x81, 0xe2, 0xff, 0x7f]); // and dx, 0x7fff
                    f.store_reg_to_place(destination)?;
                }
                8 => {
                    let sa = f.slots.scratch_a.ok_or("missing scratch_a for fabs")?;
                    f.eval_u64_to_bp(&args[0].node, sa)?;
                    f.code.bp_operand(0x81, 4, sa + 6); // and word [bp+sa+6], 0x7fff
                    f.code.word(0x7fff);
                    f.copy_bp_u64_to_place(sa, destination)?;
                }
                _ => return Err(format!("unsupported fabs width {dest_size}")),
            }
            Ok(IntrinsicResult::Continues)
        }
        "copysign" | "copysignf32" | "copysignf64" => {
            match dest_size {
                4 => {
                    let sa = f.slots.scratch_a.ok_or("missing scratch_a for copysign")?;
                    f.operand(&args[1].node)?;
                    f.code.emit(&[0x81, 0xe2, 0x00, 0x80]); // and dx, 0x8000
                    f.code.bp_operand(0x89, 2, sa); // mov [bp+sa], dx
                    f.operand(&args[0].node)?;
                    f.code.emit(&[0x81, 0xe2, 0xff, 0x7f]); // and dx, 0x7fff
                    f.code.bp_operand(0x0b, 2, sa); // or dx, [bp+sa]
                    f.store_reg_to_place(destination)?;
                }
                8 => {
                    let sa = f.slots.scratch_a.ok_or("missing scratch_a for copysign")?;
                    let sb = f.slots.scratch_b.ok_or("missing scratch_b for copysign")?;
                    f.eval_u64_to_bp(&args[0].node, sa)?;
                    f.eval_u64_to_bp(&args[1].node, sb)?;
                    f.code.bp_operand(0x8b, 0, sb + 6); // mov ax, [bp+sb+6]
                    f.code.emit(&[0x25, 0x00, 0x80]); // and ax, 0x8000
                    f.code.bp_operand(0x81, 4, sa + 6); // and word [bp+sa+6], 0x7fff
                    f.code.word(0x7fff);
                    f.code.bp_operand(0x09, 0, sa + 6); // or [bp+sa+6], ax
                    f.copy_bp_u64_to_place(sa, destination)?;
                }
                _ => return Err(format!("unsupported copysign width {dest_size}")),
            }
            Ok(IntrinsicResult::Continues)
        }
        "sqrt" | "sqrtf32" | "sqrtf64" | "floor" | "floorf32" | "floorf64" | "ceil" | "ceilf32"
        | "ceilf64" | "trunc" | "truncf32" | "truncf64" | "round" | "roundf32" | "roundf64"
        | "round_ties_even" | "roundevenf32" | "roundevenf64" | "rint" | "rintf32" | "rintf64"
        | "fma" | "fmaf32" | "fmaf64" | "fmuladd" | "fmuladdf32" | "fmuladdf64" | "minimum"
        | "minimumf32" | "minimumf64" | "maximum" | "maximumf32" | "maximumf64"
        | "minimum_number_nsz" | "minnumf32" | "minnumf64" | "maximum_number_nsz" | "maxnumf32"
        | "maxnumf64" | "powi" | "powif32" | "powif64" | "sin" | "sinf32" | "sinf64" | "cos"
        | "cosf32" | "cosf64" | "exp" | "expf32" | "expf64" | "exp2" | "exp2f32" | "exp2f64"
        | "log" | "logf32" | "logf64" | "log2" | "log2f32" | "log2f64" | "log10" | "log10f32"
        | "log10f64" | "powf" | "powff32" | "powff64" => {
            let is_f64 = match dest_size {
                4 => false,
                8 => true,
                _ => {
                    return Err(format!(
                        "unsupported float intrinsic {name} width {dest_size}"
                    ));
                }
            };
            let builtin = match (name, is_f64) {
                ("sqrt" | "sqrtf32" | "sqrtf64", false) => "sqrtf",
                ("sqrt" | "sqrtf32" | "sqrtf64", true) => "sqrt",
                ("floor" | "floorf32" | "floorf64", false) => "floorf",
                ("floor" | "floorf32" | "floorf64", true) => "floor",
                ("ceil" | "ceilf32" | "ceilf64", false) => "ceilf",
                ("ceil" | "ceilf32" | "ceilf64", true) => "ceil",
                ("trunc" | "truncf32" | "truncf64", false) => "truncf",
                ("trunc" | "truncf32" | "truncf64", true) => "trunc",
                ("round" | "roundf32" | "roundf64", false) => "roundf",
                ("round" | "roundf32" | "roundf64", true) => "round",
                ("round_ties_even" | "roundevenf32" | "roundevenf64", false) => "roundevenf",
                ("round_ties_even" | "roundevenf32" | "roundevenf64", true) => "roundeven",
                ("rint" | "rintf32" | "rintf64", false) => "rintf",
                ("rint" | "rintf32" | "rintf64", true) => "rint",
                ("fma" | "fmaf32" | "fmaf64" | "fmuladd" | "fmuladdf32" | "fmuladdf64", false) => {
                    "fmaf"
                }
                ("fma" | "fmaf32" | "fmaf64" | "fmuladd" | "fmuladdf32" | "fmuladdf64", true) => {
                    "fma"
                }
                ("minimum" | "minimumf32" | "minimumf64", false) => "fminimumf",
                ("minimum" | "minimumf32" | "minimumf64", true) => "fminimum",
                ("maximum" | "maximumf32" | "maximumf64", false) => "fmaximumf",
                ("maximum" | "maximumf32" | "maximumf64", true) => "fmaximum",
                ("minimum_number_nsz" | "minnumf32" | "minnumf64", false) => "fminimum_numf",
                ("minimum_number_nsz" | "minnumf32" | "minnumf64", true) => "fminimum_num",
                ("maximum_number_nsz" | "maxnumf32" | "maxnumf64", false) => "fmaximum_numf",
                ("maximum_number_nsz" | "maxnumf32" | "maxnumf64", true) => "fmaximum_num",
                ("powi" | "powif32" | "powif64", false) => "__powisf2",
                ("powi" | "powif32" | "powif64", true) => "__powidf2",
                ("sin" | "sinf32" | "sinf64", false) => "sinf",
                ("sin" | "sinf32" | "sinf64", true) => "sin",
                ("cos" | "cosf32" | "cosf64", false) => "cosf",
                ("cos" | "cosf32" | "cosf64", true) => "cos",
                ("exp" | "expf32" | "expf64", false) => "expf",
                ("exp" | "expf32" | "expf64", true) => "exp",
                ("exp2" | "exp2f32" | "exp2f64", false) => "exp2f",
                ("exp2" | "exp2f32" | "exp2f64", true) => "exp2",
                ("log" | "logf32" | "logf64", false) => "logf",
                ("log" | "logf32" | "logf64", true) => "log",
                ("log2" | "log2f32" | "log2f64", false) => "log2f",
                ("log2" | "log2f32" | "log2f64", true) => "log2",
                ("log10" | "log10f32" | "log10f64", false) => "log10f",
                ("log10" | "log10f32" | "log10f64", true) => "log10",
                ("powf" | "powff32" | "powff64", false) => "powf",
                ("powf" | "powff32" | "powff64", true) => "pow",
                _ => unreachable!(),
            };
            let ops: Vec<&Operand<'tcx>> = args.iter().map(|a| &a.node).collect();
            if f.enable_x87 && matches!(name, "sqrt" | "sqrtf32" | "sqrtf64") {
                let fallback_sym = f.resolve_builtin(builtin)?;
                let helper = if is_f64 {
                    f.sqrt_fallbacks.1 = Some(fallback_sym);
                    SoftFloatHelper::F64Sqrt
                } else {
                    f.sqrt_fallbacks.0 = Some(fallback_sym);
                    SoftFloatHelper::F32Sqrt
                };
                f.softfloat.insert(helper);
                f.call_sym_to_place(helper.symbol(), &ops, destination)?;
                return Ok(IntrinsicResult::Continues);
            }
            f.call_builtin_to_place(builtin, &ops, destination)?;
            Ok(IntrinsicResult::Continues)
        }
        "unchecked_shl" => {
            f.emit_binop_to_place(destination, BinOp::Shl, &args[0].node, &args[1].node)?;
            Ok(IntrinsicResult::Continues)
        }
        "unchecked_shr" => {
            f.emit_binop_to_place(destination, BinOp::Shr, &args[0].node, &args[1].node)?;
            Ok(IntrinsicResult::Continues)
        }
        "disjoint_bitor" => {
            f.emit_binop_to_place(destination, BinOp::BitOr, &args[0].node, &args[1].node)?;
            Ok(IntrinsicResult::Continues)
        }
        "add_with_overflow" => {
            f.emit_binop_to_place(
                destination,
                BinOp::AddWithOverflow,
                &args[0].node,
                &args[1].node,
            )?;
            Ok(IntrinsicResult::Continues)
        }
        "sub_with_overflow" => {
            f.emit_binop_to_place(
                destination,
                BinOp::SubWithOverflow,
                &args[0].node,
                &args[1].node,
            )?;
            Ok(IntrinsicResult::Continues)
        }
        "mul_with_overflow" => {
            f.emit_binop_to_place(
                destination,
                BinOp::MulWithOverflow,
                &args[0].node,
                &args[1].node,
            )?;
            Ok(IntrinsicResult::Continues)
        }
        "three_way_compare" => {
            f.emit_binop_to_place(destination, BinOp::Cmp, &args[0].node, &args[1].node)?;
            Ok(IntrinsicResult::Continues)
        }
        "integer_min" | "integer_max" => {
            emit_integer_minmax(
                f,
                destination,
                &args[0].node,
                &args[1].node,
                name == "integer_min",
            )?;
            Ok(IntrinsicResult::Continues)
        }
        "saturating_add" | "saturating_sub" => {
            emit_saturating(
                f,
                destination,
                &args[0].node,
                &args[1].node,
                name == "saturating_add",
            )?;
            Ok(IntrinsicResult::Continues)
        }

        // --- Select ---
        "select_unpredictable" => {
            let lbl_false = f.fresh_label("sel_f");
            let lbl_done = f.fresh_label("sel_d");
            f.operand(&args[0].node)?; // cond bool in AL
            f.code.emit(&[0x08, 0xc0]); // or al, al
            f.emit_branch(0x74, &lbl_false);
            f.copy_operand_to_place(&args[1].node, destination)?;
            f.emit_jmp(&lbl_done);
            f.emit_label(&lbl_false);
            f.copy_operand_to_place(&args[2].node, destination)?;
            f.emit_label(&lbl_done);
            Ok(IntrinsicResult::Continues)
        }

        // --- Bit manipulation intrinsics (8/16/32/64/128-bit) ---
        "cttz" | "cttz_nonzero" => {
            emit_bitop(f, destination, &args[0].node, BitOp::Trailing)?;
            Ok(IntrinsicResult::Continues)
        }
        "ctlz" | "ctlz_nonzero" => {
            emit_bitop(f, destination, &args[0].node, BitOp::Leading)?;
            Ok(IntrinsicResult::Continues)
        }
        "ctpop" => {
            emit_bitop(f, destination, &args[0].node, BitOp::Population)?;
            Ok(IntrinsicResult::Continues)
        }
        "bswap" => {
            emit_bswap(f, destination, &args[0].node)?;
            Ok(IntrinsicResult::Continues)
        }
        "bitreverse" => {
            emit_bitop(f, destination, &args[0].node, BitOp::Reverse)?;
            Ok(IntrinsicResult::Continues)
        }
        "rotate_left" | "rotate_right" => {
            emit_rotate(
                f,
                destination,
                &args[0].node,
                &args[1].node,
                name == "rotate_left",
            )?;
            Ok(IntrinsicResult::Continues)
        }

        "typed_swap_nonoverlapping" => {
            let size = layout(f.tcx, substs.type_at(0))?.size.bytes();
            if size > 0 {
                f.operand(&args[0].node)?; // x
                f.code.emit(&[0x50]);
                f.operand(&args[1].node)?; // y
                f.code.emit(&[0x89, 0xc7, 0x5e]); // mov di, ax; pop si
                match size {
                    1 => {
                        f.code.emit(&[0x8a, 0x04, 0x86, 0x05, 0x88, 0x04]); // mov al,[si]; xchg al,[di]; mov [si],al
                    }
                    2 => {
                        f.code.emit(&[0x8b, 0x04, 0x87, 0x05, 0x89, 0x04]); // mov ax,[si]; xchg ax,[di]; mov [si],ax
                    }
                    _ => {
                        f.code.emit(&[0xb9]); // mov cx, size
                        f.code.word(size as u16);
                        let l_sw = f.fresh_label("swap");
                        f.emit_label(&l_sw);
                        f.code
                            .emit(&[0x8a, 0x04, 0x86, 0x05, 0x88, 0x04, 0x46, 0x47, 0x49]);
                        // mov al,[si]; xchg al,[di]; mov [si],al; inc si; inc di; dec cx
                        f.emit_branch(0x75, &l_sw);
                    }
                }
            }
            Ok(IntrinsicResult::Continues)
        }
        "slice_get_unchecked" => {
            // slice_get_unchecked<ItemPtr, SlicePtr, T>(slice_ptr: SlicePtr, index: usize) -> ItemPtr
            let elem_ty = substs.type_at(2);
            let stride = layout(f.tcx, elem_ty)?.size.bytes();
            f.operand(&args[0].node)?; // AX = base ptr (DX = len ignored)
            f.code.emit(&[0x50]);
            f.operand(&args[1].node)?; // AX = index
            f.code.emit(&[0x89, 0xc6]); // mov si, ax
            f.scale_index(stride)?;
            f.code.emit(&[0x58, 0x01, 0xf0]); // pop ax; add ax, si
            f.store_reg_to_place(destination)?;
            Ok(IntrinsicResult::Continues)
        }
        "catch_unwind" => {
            // panic=abort on 16-bit DOS: call try_fn(data) directly and return false (0 = ok).
            let slot = f
                .slots
                .indirect_slot
                .ok_or("missing indirect_slot for catch_unwind")?;
            f.operand(&args[0].node)?; // try_fn thunk
            f.code.bp_operand(0x89, 0, slot);
            f.operand(&args[1].node)?; // data ptr
            f.code.emit(&[0x50]); // push data
            f.code.bp_operand(0x8b, 0, slot); // mov ax, try_fn
            f.code.far_call("rust16_call_indirect");
            f.code.emit(&[0x59]); // pop cx
            f.immediate(0, dest_size)?;
            f.store_reg_to_place(destination)?;
            Ok(IntrinsicResult::Continues)
        }

        // --- Discriminant value ---
        "discriminant_value" => {
            // Takes `v: &T`, returns `<T as DiscriminantKind>::Discriminant`.
            let ty = substs.type_at(0);
            let data = layout(f.tcx, ty)?;
            f.operand(&args[0].node)?; // AX = pointer to T
            f.code.emit(&[0x89, 0xc3]); // mov bx, ax
            f.emit_discriminant_from_bx_to_place(data, destination)?;
            Ok(IntrinsicResult::Continues)
        }

        "caller_location" => {
            f.load_caller_location(source_info)?;
            f.store_reg_to_place(destination)?;
            Ok(IntrinsicResult::Continues)
        }

        // --- Const eval select (always calls runtime fn at codegen time) ---
        "const_eval_select" => {
            // args: [tuple, const_fn, runtime_fn]
            Err("const_eval_select should be lowered or dispatched in Call".into())
        }

        _ => {
            if f.tcx
                .intrinsic(def_id)
                .is_some_and(|intr| !intr.must_be_overridden)
            {
                return Ok(IntrinsicResult::UseFallback);
            }
            Err(format!("unsupported rust16 intrinsic: {name}"))
        }
    }
}

fn emit_memmove<'tcx>(
    f: &mut Frame<'_, 'tcx>,
    src: &Operand<'tcx>,
    dst: &Operand<'tcx>,
    count: &Operand<'tcx>,
    stride: u64,
) -> Result<(), String> {
    if stride == 0 {
        return Ok(());
    }
    let lbl_fwd = f.fresh_label("memmove_fwd");
    let lbl_done = f.fresh_label("memmove_done");
    f.operand(src)?;
    f.code.emit(&[0x50]); // push src
    f.operand(dst)?;
    f.code.emit(&[0x50]); // push dst
    f.operand(count)?;
    f.code.emit(&[0x89, 0xc6]); // mov si, ax
    f.scale_index(stride)?;
    f.code.emit(&[0x89, 0xf1, 0x5f, 0x5e, 0x1e, 0x07]); // mov cx, si; pop di; pop si; push ds; pop es
    f.code.emit(&[0x09, 0xc9]); // or cx, cx
    f.emit_branch(0x74, &lbl_done); // jz done
    f.code.emit(&[0x39, 0xf7]); // cmp di, si
    f.emit_branch(0x76, &lbl_fwd); // jbe fwd
    // Backward copy: SI += CX - 1; DI += CX - 1; STD; REP MOVSB; CLD
    f.code
        .emit(&[0x01, 0xce, 0x4e, 0x01, 0xcf, 0x4f, 0xfd, 0xf3, 0xa4, 0xfc]);
    f.emit_jmp(&lbl_done);
    f.emit_label(&lbl_fwd);
    f.code.emit(&[0xf3, 0xa4]); // rep movsb
    f.emit_label(&lbl_done);
    Ok(())
}

fn emit_compare_bytes<'tcx>(
    f: &mut Frame<'_, 'tcx>,
    a: &Operand<'tcx>,
    b: &Operand<'tcx>,
    n: &Operand<'tcx>,
) -> Result<(), String> {
    let lbl_done = f.fresh_label("cmpb_done");
    f.operand(a)?;
    f.code.emit(&[0x50]); // push a
    f.operand(b)?;
    f.code.emit(&[0x50]); // push b
    f.operand(n)?;
    f.code.emit(&[0x89, 0xc1, 0x5f, 0x5e, 0x1e, 0x07]); // mov cx, ax; pop di; pop si; push ds; pop es
    f.code.emit(&[0x31, 0xc0, 0x31, 0xd2, 0x09, 0xc9]); // xor ax, ax; xor dx, dx; or cx, cx
    f.emit_branch(0x74, &lbl_done); // jz done
    f.code.emit(&[0xf3, 0xa6]); // repe cmpsb
    f.emit_branch(0x74, &lbl_done); // je done
    // Mismatch at [si-1] vs [di-1]
    f.code.emit(&[
        0x4e, 0x4f, // dec si; dec di
        0x31, 0xc0, 0x8a, 0x04, // xor ax, ax; mov al, [si]
        0x31, 0xdb, 0x8a, 0x1d, // xor bx, bx; mov bl, [di]
        0x29, 0xd8, 0x99, // sub ax, bx; cwd
    ]);
    f.emit_label(&lbl_done);
    Ok(())
}

/// Borrow a simple frame source for a wide read when the result cannot
/// overwrite it before the last read. Snapshot indirect and overlapping
/// values, including in-place reversals.
fn source_for_wide_result<'tcx>(
    f: &mut Frame<'_, 'tcx>,
    op: &Operand<'tcx>,
    scratch: i16,
    dst: Place<'tcx>,
    words: i16,
) -> Result<i16, String> {
    if let Operand::Copy(src) | Operand::Move(src) = op
        && is_simple_bp_place(&f.slots, *src)
        && is_simple_bp_place(&f.slots, dst)
    {
        let at = address(f.tcx, f.body, &f.slots, *src)?.0;
        let target = address(f.tcx, f.body, &f.slots, dst)?.0;
        if at.abs_diff(target) >= words as u16 * 2 {
            return Ok(at);
        }
    }
    f.eval_wide_to_bp(op, scratch, words)?;
    Ok(scratch)
}

fn emit_integer_minmax<'tcx>(
    f: &mut Frame<'_, 'tcx>,
    destination: Place<'tcx>,
    a: &Operand<'tcx>,
    b: &Operand<'tcx>,
    is_min: bool,
) -> Result<(), String> {
    let ty = a.ty(f.body, f.tcx);
    let width = layout(f.tcx, ty)?.size.bytes();
    let signed = is_signed(ty);
    if matches!(width, 1 | 2 | 4) {
        use crate::integer::CheckedRhs;
        let rhs = f.scalar_operands(a, b, width)?;
        match rhs {
            CheckedRhs::Imm(v) => {
                if width == 4 {
                    f.code.emit(&[0xbb]); // mov bx,lo
                    f.code.word(v as u16);
                    f.code.emit(&[0xb9]); // mov cx,hi
                    f.code.word((v >> 16) as u16);
                } else {
                    f.code.emit(&[0xb9]);
                    f.code.word(v as u16);
                }
            }
            CheckedRhs::Frame(off) => match width {
                1 => f.code.bp_operand(0x8a, 1, off),
                2 => f.code.bp_operand(0x8b, 1, off),
                _ => {
                    f.code.bp_operand(0x8b, 3, off);
                    f.code.bp_operand(0x8b, 1, off + 2);
                }
            },
            CheckedRhs::Register(r) if r != 1 => f.code.emit(&[0x89, 0xc1 | (r << 3)]),
            CheckedRhs::Register(_) | CheckedRhs::Pair => {}
        }
        let start = f.code.bytes.len();
        crate::integer::minmax(f.code, width, signed, is_min);
        f.register_span(start, if width == 4 { 0b1111 } else { 0b0011 });
        return f.store_reg_to_place(destination);
    }
    if !matches!(width, 8 | 16) {
        return Err(format!("unsupported min/max width {width}"));
    }
    let sa = f.slots.scratch_a.ok_or("missing scratch_a for minmax")?;
    let sb = f.slots.scratch_b.ok_or("missing scratch_b for minmax")?;
    let l_take_a = f.fresh_label("mm_a");
    let l_take_b = f.fresh_label("mm_b");
    let l_done = f.fresh_label("mm_d");
    let nwords = (width / 2) as i16;
    let sa = source_for_wide_result(f, a, sa, destination, nwords)?;
    let sb = source_for_wide_result(f, b, sb, destination, nwords)?;
    let step = if f.cpu == 386 { 2 } else { 1 };
    for k in (0..nwords).step_by(step).rev() {
        if step == 2 {
            f.code.emit(&[0x66]);
        }
        f.code.bp_operand(0x8b, 0, sa + k * 2);
        if step == 2 {
            f.code.emit(&[0x66]);
        }
        f.code.bp_operand(0x3b, 0, sb + k * 2);
        let signed_word = k + step as i16 == nwords && signed;
        let lt = if signed_word { 0x7c } else { 0x72 };
        let gt = if signed_word { 0x7f } else { 0x77 };
        if k != 0 {
            f.emit_branch(if is_min { lt } else { gt }, &l_take_a);
        }
        f.emit_branch(if is_min { gt } else { lt }, &l_take_b);
    }
    f.emit_label(&l_take_a);
    f.copy_bp_wide_to_place(sa, destination, nwords)?;
    f.emit_jmp(&l_done);
    f.emit_label(&l_take_b);
    f.copy_bp_wide_to_place(sb, destination, nwords)?;
    f.emit_label(&l_done);
    Ok(())
}

fn emit_saturating<'tcx>(
    f: &mut Frame<'_, 'tcx>,
    destination: Place<'tcx>,
    a: &Operand<'tcx>,
    b: &Operand<'tcx>,
    is_add: bool,
) -> Result<(), String> {
    let ty = a.ty(f.body, f.tcx);
    let width = layout(f.tcx, ty)?.size.bytes();
    let signed = is_signed(ty);
    if matches!(width, 1 | 2 | 4) {
        use crate::integer::{CheckedOp, checked, saturate};
        let op = if is_add {
            CheckedOp::Add
        } else {
            CheckedOp::Sub
        };
        let rhs = f.scalar_operands(a, b, width)?;
        checked(f.code, width, signed, op, rhs);
        let start = f.code.bytes.len();
        saturate(f.code, width, signed, is_add);
        f.register_span(start, if width == 4 { 0b0101 } else { 1 });
        return f.store_reg_to_place(destination);
    }
    if !matches!(width, 8 | 16) {
        return Err(format!("unsupported saturating width {width}"));
    }

    let nw = (width / 2) as i16;
    let done = f.fresh_label("sat_done");
    let target = if is_simple_bp_place(&f.slots, destination) {
        Some(address(f.tcx, f.body, &f.slots, destination)?.0)
    } else {
        None
    };
    let op = if is_add {
        crate::wide::Op::Add
    } else {
        crate::wide::Op::Sub
    };
    let result = f.wide_alu(target, op, a, b, nw)?;
    f.emit_branch(if signed { 0x71 } else { 0x73 }, &done); // jno / jnc
    if signed {
        let min = 1u128 << (width * 8 - 1);
        let lower = f.fresh_label("sat_min");
        f.emit_branch(0x79, &lower); // wrapped non-negative result means underflow
        f.store_const_to_bp(result, width, min - 1)?;
        f.emit_jmp(&done);
        f.emit_label(&lower);
        f.store_const_to_bp(result, width, min)?;
    } else {
        f.store_const_to_bp(result, width, if is_add { u128::MAX } else { 0 })?;
    }
    f.emit_label(&done);
    if target != Some(result) {
        f.copy_bp_wide_to_place(result, destination, nw)?;
    }
    Ok(())
}

/// Address the scratch frame through [bp+si+disp] or [bp+di+disp].
/// Both modes select SS, including when DS differs from SS.
fn indexed_word(f: &mut Frame<'_, '_>, opcode: u8, reg: u8, di: bool, disp: i16) {
    let rm = (reg << 3) | 2 | u8::from(di);
    if let Ok(short) = i8::try_from(disp) {
        f.code.emit(&[opcode, 0x40 | rm, short as u8]);
    } else {
        f.code.emit(&[opcode, 0x80 | rm]);
        f.code.word(disp as u16);
    }
}

fn emit_bitop<'tcx>(
    f: &mut Frame<'_, 'tcx>,
    destination: Place<'tcx>,
    val: &Operand<'tcx>,
    op: BitOp,
) -> Result<(), String> {
    let width = layout(f.tcx, val.ty(f.body, f.tcx))?.size.bytes();
    if matches!(width, 1 | 2 | 4) {
        let scan = f.cpu == 386 && matches!(op, BitOp::Leading | BitOp::Trailing);
        if scan && width == 4 {
            f.load_eax_386(val)?;
        } else {
            f.operand(val)?;
        }
        let start = f.code.bytes.len();
        if scan {
            op.scan_386(f.code, width);
            f.register_span(start, 0b0101);
        } else {
            op.emit(f.code, width);
            f.register_span(start, 0b1111);
        }
        return f.store_reg_to_place(destination);
    }
    if !matches!(width, 8 | 16) {
        return Err(format!("unsupported bit operation width {width}"));
    }

    // Walk whole words through AX. This touches the scratch buffer
    // once per word, independent of the number of nonzero bits.
    let sa = f.slots.scratch_a.ok_or("missing scratch slot")?;
    let nw = (width / 2) as i16;
    f.eval_wide_to_bp(val, sa, nw)?;
    let words = f.fresh_label("bit_words");
    let done = f.fresh_label("bit_done");
    let start_high = op != BitOp::Trailing;
    let reverse = op == BitOp::Reverse;
    let n = width as i16;
    f.code.emit(&[0x56, 0x31, 0xd2, 0xbe]); // push si; xor dx,dx; mov si,...
    f.code.word(if start_high { n - 2 } else { -n } as u16);
    f.emit_label(&words);
    indexed_word(f, 0x8b, 0, false, if start_high { sa } else { sa + n });
    f.code.emit(&[0xb9, 16, 0]); // mov cx,16
    let bits = f.fresh_label("bit_inner");
    f.emit_label(&bits);
    f.code
        .emit(&[0xd1, if op == BitOp::Leading { 0xe0 } else { 0xe8 }]);
    match op {
        BitOp::Leading | BitOp::Trailing => {
            f.emit_branch(0x72, &done); // jc done
            f.code.emit(&[0x42]); // inc dx
        }
        BitOp::Population => f.code.emit(&[0x83, 0xd2, 0]), // adc dx,0
        BitOp::Reverse => f.code.emit(&[0xd1, 0xd2]),       // rcl dx,1
    }
    f.code.emit(&[0x49]);
    f.emit_branch(0x75, &bits);
    if reverse {
        let sb = f.slots.scratch_b.ok_or("missing scratch slot")?;
        f.code.emit(&[0xf7, 0xde]); // neg si
        indexed_word(f, 0x89, 2, false, sb + n - 2);
        f.code.emit(&[0xf7, 0xde]); // neg si
    }
    if start_high {
        f.code.emit(&[0x4e, 0x4e]); // dec si twice
        f.emit_branch(0x79, &words); // jns
    } else {
        f.code.emit(&[0x46, 0x46]); // inc si twice
        f.emit_branch(0x75, &words); // jnz
    }
    f.emit_label(&done);
    f.code.emit(&[0x5e]); // pop si
    if reverse {
        let sb = f.slots.scratch_b.ok_or("missing scratch slot")?;
        f.copy_bp_wide_to_place(sb, destination, nw)
    } else {
        f.code.emit(&[0x92, 0x31, 0xd2]); // xchg ax,dx; xor dx,dx
        f.store_reg_to_place(destination)
    }
}

fn emit_bswap<'tcx>(
    f: &mut Frame<'_, 'tcx>,
    destination: Place<'tcx>,
    val: &Operand<'tcx>,
) -> Result<(), String> {
    let width = layout(f.tcx, val.ty(f.body, f.tcx))?.size.bytes();
    match width {
        1 => f.copy_operand_to_place(val, destination),
        2 => {
            f.operand(val)?;
            f.code.emit(&[0x86, 0xc4]); // xchg al, ah
            f.store_reg_to_place(destination)
        }
        4 => {
            f.operand(val)?;
            // Swap low/high words and swap bytes within each word
            f.code.emit(&[0x86, 0xc4, 0x86, 0xd6, 0x92]); // xchg al, ah; xchg dl, dh; xchg ax, dx
            f.store_reg_to_place(destination)
        }
        8 | 16 => {
            let nw = (width / 2) as i16;
            let sa = f.slots.scratch_a.ok_or("missing scratch slot")?;
            let sb = f.slots.scratch_b.ok_or("missing scratch slot")?;
            f.eval_wide_to_bp(val, sa, nw)?;
            for k in 0..nw {
                f.code.bp_operand(0x8b, 0, sa + k * 2); // mov ax, src[k]
                f.code.emit(&[0x86, 0xc4]); // xchg al, ah
                f.code.bp_operand(0x89, 0, sb + (nw - 1 - k) * 2); // mov dst[nw-1-k], ax
            }
            f.copy_bp_wide_to_place(sb, destination, nw)
        }
        _ => Err(format!("unsupported bswap width {width}")),
    }
}

fn emit_rotate<'tcx>(
    f: &mut Frame<'_, 'tcx>,
    destination: Place<'tcx>,
    val: &Operand<'tcx>,
    shift: &Operand<'tcx>,
    left: bool,
) -> Result<(), String> {
    let width = layout(f.tcx, val.ty(f.body, f.tcx))?.size.bytes();
    let count = match shift {
        Operand::Constant(c) => c
            .const_
            .try_eval_scalar_int(f.tcx, ty::TypingEnv::fully_monomorphized())
            .map(|s| s.to_bits_unchecked() as u8),
        _ => None,
    };
    if matches!(width, 1 | 2 | 4) {
        let eax = width == 4 && f.cpu == 386;
        if eax {
            f.load_eax_386(val)?;
        } else {
            f.operand(val)?;
        }
        if count.is_none() {
            f.load_count(shift, width, eax)?;
        }
        let start = f.code.bytes.len();
        if crate::integer::rotate(f.code, width, left, count, f.cpu, f.tune.speed) {
            f.register_span(start, 0b1111);
        }
        return if eax {
            f.store_eax_386(destination)
        } else {
            f.store_reg_to_place(destination)
        };
    }
    if !matches!(width, 8 | 16) {
        return Err(format!("unsupported rotate width {width}"));
    }
    let sa = f.slots.scratch_a.ok_or("missing scratch slot")?;
    let nw = (width / 2) as i16;
    let direct = match val {
        Operand::Copy(p) | Operand::Move(p) if is_simple_bp_place(&f.slots, *p) => {
            Some(address(f.tcx, f.body, &f.slots, *p)?.0)
        }
        _ => None,
    };
    if f.cpu == 386 && width == 8 {
        // Read both halves before storing, including an in-place turn.
        let src = if let Some(at) = direct {
            at
        } else {
            f.eval_wide_to_bp(val, sa, nw)?;
            sa
        };
        if count.is_none() {
            f.load_count(shift, 0, false)?;
        }
        for reg in [0, 2] {
            f.code.emit(&[0x66]);
            f.code.bp_operand(0x8b, reg, src + i16::from(reg) * 2);
        }
        let start = f.code.bytes.len();
        crate::integer::rotate64_386(f.code, left, count);
        if count.is_none() {
            f.register_span(start, 0b1111);
        }
        let dst = if is_simple_bp_place(&f.slots, destination) {
            address(f.tcx, f.body, &f.slots, destination)?.0
        } else {
            sa
        };
        for reg in [0, 2] {
            f.code.emit(&[0x66]);
            f.code.bp_operand(0x89, reg, dst + i16::from(reg) * 2);
        }
        if dst == sa {
            f.copy_bp_wide_to_place(sa, destination, nw)?;
        }
        return Ok(());
    }

    let mut first = 0;
    let mut direction = left;
    let mut steps = None;
    if let Some(n) = count {
        let turn = crate::integer::WordTurn::new(nw, left, n);
        if turn.steps == 0
            && let Some(src) = direct
            && is_simple_bp_place(&f.slots, destination)
        {
            let dst = address(f.tcx, f.body, &f.slots, destination)?.0;
            if src.abs_diff(dst) >= width as u16 {
                f.copy_words(MemBase::Bp(src), MemBase::Bp(dst), nw, turn.first);
                return Ok(());
            }
        }
        f.eval_wide_to_bp(val, sa, nw)?;
        if turn.steps == 0 {
            return f.copy_rotated_to_place(sa, destination, nw, turn.first);
        }
        first = turn.first;
        direction = turn.left;
        steps = Some(turn.steps);
    } else if let Some(src) = direct
        && (width == 16 || f.tune.speed)
    {
        // Fold the dynamic word part into the copy to scratch. DI runs
        // linearly and SI wraps. Turn left by offsetting the destination,
        // right by offsetting the source. CL retains the residual count.
        f.load_count(shift, 0, false)?;
        let copy = f.fresh_label("rot_words");
        let mask = width as u8 - 2;
        f.code.emit(&[0x56, 0x57, 0x89, 0xce]); // push si; push di; mov si,cx
        if f.cpu >= 186 {
            f.code.emit(&[0xc1, 0xee, 3]); // shr si,3
        } else {
            f.code.emit(&[0xd1, 0xee, 0xd1, 0xee, 0xd1, 0xee]);
        }
        f.code.emit(&[0x83, 0xe6, mask, 0x31, 0xff]); // and si,mask; xor di,di
        f.emit_label(&copy);
        indexed_word(f, 0x8b, 0, left, src);
        indexed_word(f, 0x89, 0, !left, sa);
        f.code.emit(&[0x46, 0x46, 0x83, 0xe6, mask]); // advance and wrap SI
        f.code.emit(&[0x47, 0x47, 0x83, 0xff, width as u8]);
        f.emit_branch(0x72, &copy);
        f.code.emit(&[0x5f, 0x5e, 0x83, 0xe1, 15]); // pop di; pop si; and cx,15
    } else {
        f.eval_wide_to_bp(val, sa, nw)?;
        f.load_count(shift, 0, false)?;
        f.code.emit(&[0x83, 0xe1, (width * 8 - 1) as u8]);
    }
    let lbl_loop = f.fresh_label("rot_loop");
    let lbl_done = f.fresh_label("rot_done");
    match steps {
        Some(1) => {}
        Some(n) => f.code.emit(&[0xb9, n, 0]),
        None => f.emit_branch(0x74, &lbl_done), // ZF from the count mask
    }
    f.emit_label(&lbl_loop);
    if direction {
        f.code.bp_operand(0x8b, 0, sa + (nw - 1) * 2);
        f.code.emit(&[0xd1, 0xe0]);
        for k in 0..nw {
            f.code.bp_operand(0xd1, 2, sa + k * 2);
        }
    } else {
        f.code.bp_operand(0x8b, 0, sa);
        f.code.emit(&[0xd1, 0xe8]);
        for k in (0..nw).rev() {
            f.code.bp_operand(0xd1, 3, sa + k * 2);
        }
    }
    if steps != Some(1) {
        f.code.emit(&[0x49]);
        f.emit_branch(0x75, &lbl_loop);
    }
    f.emit_label(&lbl_done);
    f.copy_rotated_to_place(sa, destination, nw, first)
}

fn load_u64_via_bx_to_bp(f: &mut Frame<'_, '_>, dst: i16) {
    for k in 0..4i16 {
        if k == 0 {
            f.code.emit(&[0x8b, 0x07]); // mov ax, [bx]
        } else {
            f.code.emit(&[0x8b, 0x47, (k * 2) as u8]); // mov ax, [bx+2k]
        }
        f.code.bp_operand(0x89, 0, dst + k * 2);
    }
}

fn store_u64_bp_via_bx(f: &mut Frame<'_, '_>, src: i16) {
    for k in 0..4i16 {
        f.code.bp_operand(0x8b, 0, src + k * 2);
        if k == 0 {
            f.code.emit(&[0x89, 0x07]); // mov [bx], ax
        } else {
            f.code.emit(&[0x89, 0x47, (k * 2) as u8]); // mov [bx+2k], ax
        }
    }
}

fn emit_atomic_cxchg<'tcx>(
    f: &mut Frame<'_, 'tcx>,
    elem_ty: ty::Ty<'tcx>,
    dst: &Operand<'tcx>,
    old: &Operand<'tcx>,
    src: &Operand<'tcx>,
    destination: Place<'tcx>,
) -> Result<(), String> {
    let width = layout(f.tcx, elem_ty)?.size.bytes();
    let dest_layout = layout(f.tcx, destination.ty(f.body, f.tcx).ty)?;
    let off_val = dest_layout.fields.offset(0).bytes() as u16;
    let off_ok = dest_layout.fields.offset(1).bytes() as u16;
    let sa = f
        .slots
        .scratch_a
        .ok_or("missing scratch_a for atomic_cxchg")?;
    let sb = f
        .slots
        .scratch_b
        .ok_or("missing scratch_b for atomic_cxchg")?;

    if width == 8 {
        // 64-bit atomic cxchg: [sa+0..8]=old, [sa+8..16]=src, [sb+0..2]=dst_ptr, [sb+2..10]=cur, [sb+10]=ok
        f.operand(dst)?;
        f.code.bp_operand(0x89, 0, sb);
        f.eval_u64_to_bp(old, sa)?;
        f.eval_u64_to_bp(src, sa + 8)?;

        let l_mismatch = f.fresh_label("cx64_no");
        let l_done = f.fresh_label("cx64_ok");

        f.code.bp_operand(0x8b, 3, sb); // mov bx, dst
        f.code.emit(&[0x9c, 0xfa]); // pushf; cli
        load_u64_via_bx_to_bp(f, sb + 2);
        for k in 0..4i16 {
            f.code.bp_operand(0x8b, 0, sb + 2 + k * 2);
            f.code.bp_operand(0x3b, 0, sa + k * 2);
            f.emit_branch(0x75, &l_mismatch);
        }
        store_u64_bp_via_bx(f, sa + 8);
        f.code.emit(&[0xb1, 1]); // mov cl, 1
        f.emit_jmp(&l_done);
        f.emit_label(&l_mismatch);
        f.code.emit(&[0x30, 0xc9]); // xor cl, cl
        f.emit_label(&l_done);
        f.code.emit(&[0x9d]); // popf
        f.code.bp_operand(0x88, 1, sb + 10); // mov [bp+sb+10], cl

        f.addr(destination)?;
        f.code.bp_operand(0x89, 3, sb); // [bp+sb] = &destination
        if off_val != 0 {
            f.code.arithmetic_word(0xc3, off_val);
        }
        store_u64_bp_via_bx(f, sb + 2);
        f.code.bp_operand(0x8a, 0, sb + 10);
        f.code.bp_operand(0x8b, 3, sb);
        if off_ok == 0 {
            f.code.emit(&[0x88, 0x07]);
        } else if let Ok(d8) = i8::try_from(off_ok as i16) {
            f.code.emit(&[0x88, 0x47, d8 as u8]);
        } else {
            f.code.emit(&[0x88, 0x87]);
            f.code.word(off_ok);
        }
        return Ok(());
    }

    if !matches!(width, 1 | 2 | 4) {
        return Err(format!("unsupported atomic_cxchg width {width}"));
    }

    // Layout: [sa+0..4]=old, [sa+4..8]=src, [sb+0..2]=dst_ptr, [sb+2..6]=cur, [sb+6]=ok
    f.operand(dst)?;
    f.code.bp_operand(0x89, 0, sb);
    f.operand(old)?;
    f.store_reg_to_bp(sa, width)?;
    f.operand(src)?;
    f.store_reg_to_bp(sa + 4, width)?;

    let l_mismatch = f.fresh_label("cx_no");
    let l_done = f.fresh_label("cx_ok");

    f.code.bp_operand(0x8b, 3, sb); // mov bx, [bp+sb]
    f.code.emit(&[0x9c, 0xfa]); // pushf; cli
    f.load_reg_via_bx(width)?;
    f.store_reg_to_bp(sb + 2, width)?; // save cur
    match width {
        1 => {
            f.code.bp_operand(0x3a, 0, sa); // cmp al, [bp+sa]
            f.emit_branch(0x75, &l_mismatch);
        }
        2 => {
            f.code.bp_operand(0x3b, 0, sa); // cmp ax, [bp+sa]
            f.emit_branch(0x75, &l_mismatch);
        }
        4 => {
            f.code.bp_operand(0x3b, 0, sa); // cmp ax, [bp+sa]
            f.emit_branch(0x75, &l_mismatch);
            f.code.bp_operand(0x3b, 2, sa + 2); // cmp dx, [bp+sa+2]
            f.emit_branch(0x75, &l_mismatch);
        }
        _ => unreachable!(),
    }
    f.load_reg_from_bp(sa + 4, width)?;
    f.store_reg_via_bx(width)?;
    f.code.emit(&[0xb1, 1]); // mov cl, 1
    f.emit_jmp(&l_done);
    f.emit_label(&l_mismatch);
    f.code.emit(&[0x30, 0xc9]); // xor cl, cl
    f.emit_label(&l_done);
    f.code.emit(&[0x9d]); // popf
    f.code.bp_operand(0x88, 1, sb + 6); // mov [bp+sb+6], cl

    // Store (cur, ok) into destination
    f.addr(destination)?;
    f.code.bp_operand(0x89, 3, sb); // reuse [bp+sb] = &destination
    f.load_reg_from_bp(sb + 2, width)?;
    f.code.bp_operand(0x8b, 3, sb);
    if off_val != 0 {
        f.code.arithmetic_word(0xc3, off_val);
    }
    f.store_reg_via_bx(width)?;
    f.code.bp_operand(0x8a, 0, sb + 6); // mov al, [bp+sb+6]
    f.code.bp_operand(0x8b, 3, sb);
    if off_ok == 0 {
        f.code.emit(&[0x88, 0x07]); // mov [bx], al
    } else if let Ok(d8) = i8::try_from(off_ok as i16) {
        f.code.emit(&[0x88, 0x47, d8 as u8]);
    } else {
        f.code.emit(&[0x88, 0x87]);
        f.code.word(off_ok);
    }
    Ok(())
}

fn emit_atomic_rmw<'tcx>(
    f: &mut Frame<'_, 'tcx>,
    name: &str,
    elem_ty: ty::Ty<'tcx>,
    dst: &Operand<'tcx>,
    src: &Operand<'tcx>,
    destination: Place<'tcx>,
) -> Result<(), String> {
    let width = layout(f.tcx, elem_ty)?.size.bytes();
    let sa = f
        .slots
        .scratch_a
        .ok_or("missing scratch_a for atomic rmw")?;
    let sb = f
        .slots
        .scratch_b
        .ok_or("missing scratch_b for atomic rmw")?;

    if width == 8 {
        // 64-bit atomic RMW: [sa+0..8]=src, [sa+8..16]=new, [sb+0..2]=dst_ptr, [sb+2..10]=old
        f.operand(dst)?;
        f.code.bp_operand(0x89, 0, sb);
        f.eval_u64_to_bp(src, sa)?;

        f.code.bp_operand(0x8b, 3, sb); // mov bx, dst
        f.code.emit(&[0x9c, 0xfa]); // pushf; cli
        load_u64_via_bx_to_bp(f, sb + 2); // old
        for k in 0..4i16 {
            f.code.bp_operand(0x8b, 0, sb + 2 + k * 2);
            f.code.bp_operand(0x89, 0, sa + 8 + k * 2); // new = old
        }
        match name {
            "atomic_xadd" | "atomic_xsub" => {
                let is_add = name == "atomic_xadd";
                for k in 0..4i16 {
                    f.code.bp_operand(0x8b, 0, sa + k * 2);
                    let op = match (is_add, k == 0) {
                        (true, true) => 0x01,
                        (true, false) => 0x11,
                        (false, true) => 0x29,
                        (false, false) => 0x19,
                    };
                    f.code.bp_operand(op, 0, sa + 8 + k * 2);
                }
            }
            "atomic_and" | "atomic_nand" | "atomic_or" | "atomic_xor" => {
                let op = match name {
                    "atomic_and" | "atomic_nand" => 0x21,
                    "atomic_or" => 0x09,
                    "atomic_xor" => 0x31,
                    _ => unreachable!(),
                };
                for k in 0..4i16 {
                    f.code.bp_operand(0x8b, 0, sa + k * 2);
                    f.code.bp_operand(op, 0, sa + 8 + k * 2);
                }
                if name == "atomic_nand" {
                    for k in 0..4i16 {
                        f.code.bp_operand(0xf7, 2, sa + 8 + k * 2);
                    }
                }
            }
            "atomic_max" | "atomic_min" | "atomic_umax" | "atomic_umin" => {
                let is_min = matches!(name, "atomic_min" | "atomic_umin");
                let signed = matches!(name, "atomic_max" | "atomic_min");
                let l_keep = f.fresh_label("amm64_k");
                let l_take = f.fresh_label("amm64_t");
                for k in (0..4i16).rev() {
                    f.code.bp_operand(0x8b, 0, sa + 8 + k * 2);
                    f.code.bp_operand(0x3b, 0, sa + k * 2);
                    let lt = if k == 3 && signed { 0x7c } else { 0x72 };
                    let gt = if k == 3 && signed { 0x7f } else { 0x77 };
                    if is_min {
                        f.emit_branch(lt, &l_keep);
                        f.emit_branch(gt, &l_take);
                    } else {
                        f.emit_branch(gt, &l_keep);
                        f.emit_branch(lt, &l_take);
                    }
                }
                f.emit_jmp(&l_keep);
                f.emit_label(&l_take);
                for k in 0..4i16 {
                    f.code.bp_operand(0x8b, 0, sa + k * 2);
                    f.code.bp_operand(0x89, 0, sa + 8 + k * 2);
                }
                f.emit_label(&l_keep);
            }
            _ => unreachable!(),
        }
        store_u64_bp_via_bx(f, sa + 8);
        f.code.emit(&[0x9d]); // popf
        return f.copy_bp_u64_to_place(sb + 2, destination);
    }

    if !matches!(width, 1 | 2 | 4) {
        return Err(format!("unsupported {name} width {width}"));
    }

    f.operand(dst)?;
    f.code.bp_operand(0x89, 0, sb); // [bp+sb] = dst ptr
    f.operand(src)?;
    f.store_reg_to_bp(sa, width)?; // [bp+sa] = src operand

    f.code.bp_operand(0x8b, 3, sb); // mov bx, dst
    f.code.emit(&[0x9c, 0xfa]); // pushf; cli
    f.load_reg_via_bx(width)?;
    f.store_reg_to_bp(sb + 2, width)?; // save old

    match name {
        "atomic_xadd" => match width {
            1 => f.code.bp_operand(0x02, 0, sa),
            2 => f.code.bp_operand(0x03, 0, sa),
            4 => {
                f.code.bp_operand(0x03, 0, sa);
                f.code.bp_operand(0x13, 2, sa + 2);
            }
            _ => unreachable!(),
        },
        "atomic_xsub" => match width {
            1 => f.code.bp_operand(0x2a, 0, sa),
            2 => f.code.bp_operand(0x2b, 0, sa),
            4 => {
                f.code.bp_operand(0x2b, 0, sa);
                f.code.bp_operand(0x1b, 2, sa + 2);
            }
            _ => unreachable!(),
        },
        "atomic_and" | "atomic_nand" => {
            match width {
                1 => f.code.bp_operand(0x22, 0, sa),
                2 => f.code.bp_operand(0x23, 0, sa),
                4 => {
                    f.code.bp_operand(0x23, 0, sa);
                    f.code.bp_operand(0x23, 2, sa + 2);
                }
                _ => unreachable!(),
            }
            if name == "atomic_nand" {
                match width {
                    1 => f.code.emit(&[0xf6, 0xd0]),
                    2 => f.code.emit(&[0xf7, 0xd0]),
                    4 => f.code.emit(&[0xf7, 0xd0, 0xf7, 0xd2]),
                    _ => unreachable!(),
                }
            }
        }
        "atomic_or" => match width {
            1 => f.code.bp_operand(0x0a, 0, sa),
            2 => f.code.bp_operand(0x0b, 0, sa),
            4 => {
                f.code.bp_operand(0x0b, 0, sa);
                f.code.bp_operand(0x0b, 2, sa + 2);
            }
            _ => unreachable!(),
        },
        "atomic_xor" => match width {
            1 => f.code.bp_operand(0x32, 0, sa),
            2 => f.code.bp_operand(0x33, 0, sa),
            4 => {
                f.code.bp_operand(0x33, 0, sa);
                f.code.bp_operand(0x33, 2, sa + 2);
            }
            _ => unreachable!(),
        },
        "atomic_max" | "atomic_min" | "atomic_umax" | "atomic_umin" => {
            let is_min = matches!(name, "atomic_min" | "atomic_umin");
            let signed = matches!(name, "atomic_max" | "atomic_min");
            let l_keep = f.fresh_label("amm_k");
            match width {
                1 | 2 => {
                    f.code
                        .bp_operand(if width == 1 { 0x3a } else { 0x3b }, 0, sa);
                    let cc = match (is_min, signed) {
                        (true, true) => 0x7e,   // jle
                        (true, false) => 0x76,  // jbe
                        (false, true) => 0x7d,  // jge
                        (false, false) => 0x73, // jae
                    };
                    f.emit_branch(cc, &l_keep);
                    f.code
                        .bp_operand(if width == 1 { 0x8a } else { 0x8b }, 0, sa);
                    f.emit_label(&l_keep);
                }
                4 => {
                    let l_take = f.fresh_label("amm_t");
                    let lt = if signed { 0x7c } else { 0x72 };
                    let gt = if signed { 0x7f } else { 0x77 };
                    f.code.bp_operand(0x3b, 2, sa + 2); // cmp dx, src_hi
                    if is_min {
                        f.emit_branch(lt, &l_keep);
                        f.emit_branch(gt, &l_take);
                    } else {
                        f.emit_branch(gt, &l_keep);
                        f.emit_branch(lt, &l_take);
                    }
                    f.code.bp_operand(0x3b, 0, sa); // cmp ax, src_lo
                    f.emit_branch(if is_min { 0x76 } else { 0x73 }, &l_keep);
                    f.emit_label(&l_take);
                    f.code.bp_operand(0x8b, 0, sa);
                    f.code.bp_operand(0x8b, 2, sa + 2);
                    f.emit_label(&l_keep);
                }
                _ => unreachable!(),
            }
        }
        _ => unreachable!(),
    }

    f.store_reg_via_bx(width)?;
    f.code.emit(&[0x9d]); // popf
    f.load_reg_from_bp(sb + 2, width)?;
    f.store_reg_to_place(destination)
}
