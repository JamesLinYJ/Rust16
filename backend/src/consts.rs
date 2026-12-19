//! Lowering of `GlobalAlloc` (immutable memory, relocatable constants,
//! `static` / `static mut`, `VTable`, and `Function` thunks) into near
//! `DGROUP` sections (`RODATA`, `DATA`, `BSS`).
use rust16::host_omf::{BssSection, DataSection, RelocKind};
use rustc_hir::def_id::DefId;
use rustc_middle::mir::interpret::{AllocId, GlobalAlloc};
use rustc_middle::ty::{self, Instance, Ty, TyCtxt};
use std::collections::HashMap;

type ExtractedAlloc = (Vec<u8>, Vec<(usize, RelocKind, String, i16)>);

#[derive(Default)]
pub struct DataCollector<'tcx> {
    pub rodata: DataSection,
    pub data: DataSection,
    pub bss: BssSection,
    alloc_syms: HashMap<AllocId, String>,
    static_syms: HashMap<DefId, String>,
    vtable_syms: HashMap<(Ty<'tcx>, Option<ty::ExistentialTraitRef<'tcx>>), String>,
    dedup_rodata: HashMap<(usize, Vec<u8>), String>,
    crate_prefix: String,
    next_id: usize,
}

impl<'tcx> DataCollector<'tcx> {
    pub fn set_crate_prefix(&mut self, prefix: String) {
        self.crate_prefix = prefix;
    }

    pub fn is_empty(&self) -> bool {
        self.rodata.is_empty() && self.data.is_empty() && self.bss.is_empty()
    }

    fn fresh_name(&mut self, prefix: &str) -> String {
        let id = self.next_id;
        self.next_id += 1;
        format!("__r16_{}{prefix}{id}", self.crate_prefix)
    }

    /// Defines an immutable RODATA blob with a single relocation (e.g. a materialized
    /// fat slice pointer or scalar pointer constant), using a short `__r16_*` symbol.
    pub fn intern_reloc_bytes(
        &mut self,
        align: usize,
        bytes: &[u8],
        reloc_off: usize,
        kind: RelocKind,
        target: &str,
        addend: i16,
    ) -> String {
        let sym = self.fresh_name("p");
        let base = self.rodata.define(&sym, align.max(1), bytes);
        self.rodata.reloc(base + reloc_off, kind, target, addend);
        sym
    }

    /// Deduplicates immutable byte constants with no inner relocations in `RODATA`.
    pub fn intern_bytes(&mut self, align: usize, bytes: &[u8]) -> String {
        let align = align.max(1);
        let key = (align, bytes.to_vec());
        if let Some(existing) = self.dedup_rodata.get(&key) {
            return existing.clone();
        }
        let sym = self.fresh_name("r");
        self.rodata.define(&sym, align, bytes);
        self.dedup_rodata.insert(key, sym.clone());
        sym
    }

    /// Lowers any `AllocId` (`Memory`, `Static`, `Function`, `VTable`) and returns
    /// the relocation kind (`Near16` or `Thunk16`) plus symbol name.
    pub fn intern_alloc(
        &mut self,
        tcx: TyCtxt<'tcx>,
        alloc_id: AllocId,
        queue: &mut Vec<Instance<'tcx>>,
    ) -> Result<(RelocKind, String), String> {
        match tcx.global_alloc(alloc_id) {
            GlobalAlloc::Function { instance } => {
                if !tcx.is_foreign_item(instance.def_id()) {
                    queue.push(instance);
                }
                Ok((RelocKind::Thunk16, super::symbol(tcx, instance)))
            }
            GlobalAlloc::Static(def_id) => {
                let sym = self.intern_static(tcx, def_id, queue)?;
                Ok((RelocKind::Near16, sym))
            }
            GlobalAlloc::VTable(ty, dyn_ty) => {
                let principal = dyn_ty
                    .principal()
                    .map(|p| tcx.instantiate_bound_regions_with_erased(p));
                let sym = self.intern_vtable(tcx, ty, principal, queue)?;
                Ok((RelocKind::Near16, sym))
            }
            GlobalAlloc::Memory(const_alloc) => {
                if let Some(existing) = self.alloc_syms.get(&alloc_id) {
                    return Ok((RelocKind::Near16, existing.clone()));
                }
                let inner = const_alloc.inner();
                let align = (inner.align.bytes() as usize).max(1);
                let raw = inner.inspect_with_uninit_and_ptr_outside_interpreter(0..inner.len());
                if inner.provenance().ptrs().is_empty() {
                    let sym = self.intern_bytes(align, raw);
                    self.alloc_syms.insert(alloc_id, sym.clone());
                    return Ok((RelocKind::Near16, sym));
                }
                let sym = self.fresh_name("c");
                self.alloc_syms.insert(alloc_id, sym.clone());
                let (buf, relocs) =
                    self.extract_relocs(tcx, raw, inner.provenance().ptrs(), queue)?;
                if relocs.is_empty() {
                    let dedup_sym = self.intern_bytes(align, &buf);
                    self.alloc_syms.insert(alloc_id, dedup_sym.clone());
                    return Ok((RelocKind::Near16, dedup_sym));
                }
                let base = self.rodata.define(&sym, align, &buf);
                for (pos, kind, target, addend) in relocs {
                    self.rodata.reloc(base + pos, kind, &target, addend);
                }
                Ok((RelocKind::Near16, sym))
            }
            GlobalAlloc::TypeId { .. } => Err("TypeId global allocation unsupported".into()),
        }
    }

    pub fn intern_static(
        &mut self,
        tcx: TyCtxt<'tcx>,
        def_id: DefId,
        queue: &mut Vec<Instance<'tcx>>,
    ) -> Result<String, String> {
        if let Some(existing) = self.static_syms.get(&def_id) {
            return Ok(existing.clone());
        }
        let attrs = tcx.codegen_fn_attrs(def_id);
        let sym = if let Some(name) = attrs.symbol_name {
            name.to_string()
        } else if tcx.is_foreign_item(def_id) || attrs.contains_extern_indicator() {
            tcx.item_name(def_id).to_string()
        } else {
            super::short_symbol(tcx.symbol_name(Instance::mono(tcx, def_id)).name)
        };
        self.static_syms.insert(def_id, sym.clone());

        if tcx.is_foreign_item(def_id) {
            return Ok(sym);
        }

        let const_alloc = tcx
            .eval_static_initializer(def_id)
            .map_err(|e| format!("static initializer {sym}: {e:?}"))?;
        let inner = const_alloc.inner();
        let align = (inner.align.bytes() as usize).max(1);
        let raw = inner.inspect_with_uninit_and_ptr_outside_interpreter(0..inner.len());
        let env = ty::TypingEnv::fully_monomorphized();
        let ty = tcx.normalize_erasing_regions(env, tcx.type_of(def_id).instantiate_identity());
        let is_mutable = tcx.is_mutable_static(def_id) || !ty.is_freeze(tcx, env);

        if is_mutable && inner.provenance().ptrs().is_empty() && raw.iter().all(|&b| b == 0) {
            self.bss.define(&sym, align, raw.len());
            return Ok(sym);
        }

        let (buf, relocs) = self.extract_relocs(tcx, raw, inner.provenance().ptrs(), queue)?;
        let section = if is_mutable {
            &mut self.data
        } else {
            &mut self.rodata
        };
        let base = section.define(&sym, align, &buf);
        for (pos, kind, target, addend) in relocs {
            section.reloc(base + pos, kind, &target, addend);
        }
        Ok(sym)
    }

    pub fn intern_vtable(
        &mut self,
        tcx: TyCtxt<'tcx>,
        ty: Ty<'tcx>,
        principal: Option<ty::ExistentialTraitRef<'tcx>>,
        queue: &mut Vec<Instance<'tcx>>,
    ) -> Result<String, String> {
        let key = (ty, principal);
        if let Some(existing) = self.vtable_syms.get(&key) {
            return Ok(existing.clone());
        }
        let vt_alloc_id = tcx.vtable_allocation((ty, principal));
        let (kind, sym) = self.intern_alloc(tcx, vt_alloc_id, queue)?;
        if kind != RelocKind::Near16 {
            return Err("vtable allocation was not near memory".into());
        }
        self.vtable_syms.insert(key, sym.clone());
        Ok(sym)
    }

    fn extract_relocs(
        &mut self,
        tcx: TyCtxt<'tcx>,
        raw: &[u8],
        ptrs: &rustc_data_structures::sorted_map::SortedMap<
            rustc_abi::Size,
            rustc_middle::mir::interpret::CtfeProvenance,
        >,
        queue: &mut Vec<Instance<'tcx>>,
    ) -> Result<ExtractedAlloc, String> {
        let mut buf = raw.to_vec();
        let mut relocs = Vec::with_capacity(ptrs.len());
        for (offset, prov) in ptrs.iter() {
            let pos = offset.bytes_usize();
            if pos + 2 > buf.len() {
                return Err("pointer provenance exceeds constant allocation".into());
            }
            match tcx.global_alloc(prov.alloc_id()) {
                // TypeId provenance is CTFE/Miri-only; the raw 128-bit hash bytes are already in `buf`.
                GlobalAlloc::TypeId { .. } => continue,
                // Zero-sized const allocations lower to a dangling aligned address without RODATA.
                GlobalAlloc::Memory(alloc) if alloc.inner().len() == 0 => {
                    let addend = i16::from_le_bytes([buf[pos], buf[pos + 1]]);
                    let val = (alloc.inner().align.bytes() as i16).wrapping_add(addend);
                    buf[pos..pos + 2].copy_from_slice(&val.to_le_bytes());
                    continue;
                }
                _ => {}
            }
            let addend = i16::from_le_bytes([buf[pos], buf[pos + 1]]);
            buf[pos] = 0;
            buf[pos + 1] = 0;
            let (kind, target) = self.intern_alloc(tcx, prov.alloc_id(), queue)?;
            let rel_addend = if kind == RelocKind::Thunk16 {
                0
            } else {
                addend
            };
            relocs.push((pos, kind, target, rel_addend));
        }
        Ok((buf, relocs))
    }
}
