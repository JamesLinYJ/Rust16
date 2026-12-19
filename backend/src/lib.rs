#![feature(rustc_private)]
extern crate rustc_abi;
extern crate rustc_ast;
extern crate rustc_attr_ir;
extern crate rustc_codegen_ssa;
extern crate rustc_data_structures;
extern crate rustc_driver;
extern crate rustc_hir;
extern crate rustc_index;
extern crate rustc_metadata;
extern crate rustc_middle;
extern crate rustc_session;
extern crate rustc_span;
extern crate rustc_structures;
extern crate rustc_target;

use rust16::host_omf::{Reloc, RelocKind};
use rust16::machine::{Object, Segment};
use rustc_codegen_ssa::{CompiledModules, CrateInfo, TargetConfig, traits::CodegenBackend};
use rustc_middle::{
    dep_graph::IncrCompSession,
    middle::{codegen_fn_attrs::CodegenFnAttrFlags, exported_symbols::ExportedSymbol},
    ty::{EarlyBinder, Instance, InstanceKind, TyCtxt, TypingEnv},
};
use rustc_session::{
    CodegenBackendInit, EarlySession, Session, config::OutputFilenames, output::OutputType,
};
use std::any::Any;
use std::collections::{BTreeSet, HashMap, HashSet};

mod address;
mod argument;
mod asm16;
mod compare;
mod consts;
mod float_order;
mod flow;
mod helpers;
mod inline_asm;
mod integer;
mod intrinsics;
mod layout;
mod mir;
mod narrow;
mod opt;
mod peephole;
mod product;
mod result;
mod saves;
mod softfloat;
mod storage;
mod transfer;
mod wide;

/// Deterministically shorten long internal mangled symbols to <= 100 bytes so they
/// always fit comfortably in Intel OMF records (both legacy 127-byte and extended 255-byte).
pub(crate) fn short_symbol(name: &str) -> String {
    if name.len() <= 100 {
        return name.to_string();
    }
    // 64-bit FNV-1a hash + readable prefix
    let mut hash: u64 = 0xcbf29ce484222325;
    for &b in name.as_bytes() {
        hash ^= u64::from(b);
        hash = hash.wrapping_mul(0x100000001b3);
    }
    // Secondary salted hash to make collisions astronomically unlikely
    let mut hash2: u64 = 0x84222325cbf29ce4;
    for &b in name.as_bytes().iter().rev() {
        hash2 ^= u64::from(b);
        hash2 = hash2.wrapping_mul(0x100000001b3);
    }
    let mut prefix_end = 60.min(name.len());
    while !name.is_char_boundary(prefix_end) {
        prefix_end -= 1;
    }
    format!("{}_{hash:016x}{hash2:016x}", &name[..prefix_end])
}

/// Finds a monomorphic function `DefId` by name inside a loaded crate (works even when the
/// crate was compiled with `--emit=metadata` and lacks `exported_non_generic_symbols`).
pub(crate) fn find_crate_fn<'tcx>(
    tcx: TyCtxt<'tcx>,
    crate_name: &str,
    fn_name: &str,
) -> Option<rustc_hir::def_id::DefId> {
    use rustc_hir::def::{DefKind, Res};
    use rustc_hir::def_id::{CRATE_DEF_INDEX, DefId};
    let cnum = tcx
        .crates(())
        .iter()
        .copied()
        .find(|&c| tcx.crate_name(c).as_str() == crate_name)?;
    let mut stack = vec![DefId {
        krate: cnum,
        index: CRATE_DEF_INDEX,
    }];
    let mut visited = HashSet::new();
    let mut fallback = None;
    while let Some(mod_id) = stack.pop() {
        if !visited.insert(mod_id) {
            continue;
        }
        for child in tcx.module_children(mod_id) {
            if let Res::Def(kind, def_id) = child.res {
                if def_id.krate != cnum {
                    continue;
                }
                match kind {
                    DefKind::Mod => stack.push(def_id),
                    DefKind::Fn
                        if child.ident.name.as_str() == fn_name
                            && tcx.generics_of(def_id).count() == 0 =>
                    {
                        if tcx.codegen_fn_attrs(def_id).contains_extern_indicator() {
                            return Some(def_id);
                        }
                        if fallback.is_none() {
                            fallback = Some(def_id);
                        }
                    }
                    _ => {}
                }
            }
        }
    }
    fallback
}

pub(crate) fn symbol<'tcx>(tcx: TyCtxt<'tcx>, instance: Instance<'tcx>) -> String {
    let id = instance.def_id();
    if Some(id) == tcx.lang_items().panic_impl() {
        return "rust_begin_unwind".to_string();
    }
    let attrs = tcx.codegen_fn_attrs(id);
    if let Some(name) = attrs.symbol_name {
        return name.to_string();
    }
    if (tcx.is_foreign_item(id)
        || attrs.contains_extern_indicator()
        || attrs
            .flags
            .contains(CodegenFnAttrFlags::RUSTC_STD_INTERNAL_SYMBOL))
        && let Some(name) = tcx.opt_item_name(id)
    {
        return name.to_string();
    }
    short_symbol(tcx.symbol_name(instance).name)
}

/// Extracts any embedded `gasm*.obj` OMF members from a System V `ar` `.rlib` archive.
fn extract_rlib_gasm_objects(archive: &[u8]) -> Vec<Vec<u8>> {
    const MAGIC: &[u8] = b"!<arch>\n";
    if !archive.starts_with(MAGIC) {
        return Vec::new();
    }
    let mut out = Vec::new();
    let mut pos = MAGIC.len();
    while pos + 60 <= archive.len() {
        let hdr = &archive[pos..pos + 60];
        if &hdr[58..60] != b"`\n" {
            break;
        }
        let raw_name = std::str::from_utf8(&hdr[0..16]).unwrap_or("").trim();
        let name = raw_name.trim_end_matches('/');
        let Ok(size) = std::str::from_utf8(&hdr[48..58])
            .unwrap_or("")
            .trim()
            .parse::<usize>()
        else {
            break;
        };
        let data_start = pos + 60;
        let Some(data_end) = data_start.checked_add(size) else {
            break;
        };
        if data_end > archive.len() {
            break;
        }
        if name.starts_with("gasm") && name.ends_with(".obj") {
            out.push(archive[data_start..data_end].to_vec());
        }
        pos = data_end + (size & 1);
    }
    out
}

/// Rewrites intra-segment `CALL FAR` (`9A 00 00 00 00`) into reloc-free
/// `NOP; PUSH CS; CALL NEAR rel16` (`90 0E E8 rel16`), preserving the exact
/// far-return frame and instruction length while eliminating MZ/COM fixups.
fn fold_local_calls(seg: &mut Segment, weak: &std::collections::BTreeSet<String>) {
    if seg.publics.is_empty() || seg.calls.is_empty() || seg.bytes.len() > 65536 {
        return;
    }
    let locals: std::collections::HashMap<&str, usize> = seg
        .publics
        .iter()
        .filter(|(name, _)| !weak.contains(name.as_str()))
        .map(|(name, off)| (name.as_str(), *off))
        .collect();
    let mut external = Vec::with_capacity(seg.calls.len());
    for (at, sym) in std::mem::take(&mut seg.calls) {
        if let Some(&target) = locals.get(sym.as_str())
            && target <= rust16::host_omf::MAX_SEGMENT_BYTES
            && at >= 1
            && at + 4 <= seg.bytes.len()
            && seg.bytes[at - 1] == 0x9a
        {
            seg.bytes[at - 1] = 0x90; // nop
            seg.bytes[at] = 0x0e; // push cs
            seg.bytes[at + 1] = 0xe8; // call near rel16
            let rel = (target as u16).wrapping_sub((at + 4) as u16);
            seg.bytes[at + 2..at + 4].copy_from_slice(&rel.to_le_bytes());
        } else {
            external.push((at, sym));
        }
    }
    seg.calls = external;
}

fn env_flag_enabled(key: &str) -> bool {
    std::env::var(key)
        .map(|v| {
            v == "1"
                || v.eq_ignore_ascii_case("true")
                || v.eq_ignore_ascii_case("yes")
                || v.eq_ignore_ascii_case("on")
        })
        .unwrap_or(false)
}

fn finish_object(mut obj: Object, legacy_only: bool, splittable: bool) -> Result<Vec<u8>, String> {
    obj.code.relax_branches()?;
    if obj.code.bytes.len() > rust16::host_omf::MAX_SEGMENT_BYTES {
        return Err(format!(
            "CODE segment {} exceeds 64 KiB limit ({} B > {} B)",
            obj.name,
            obj.code.bytes.len(),
            rust16::host_omf::MAX_SEGMENT_BYTES
        ));
    }
    let use_legacy = legacy_only
        && obj.rodata.is_empty()
        && obj.data.is_empty()
        && obj.bss.is_empty()
        && obj.code.relocs.is_empty();
    if use_legacy {
        fold_local_calls(&mut obj.code, &obj.weak_publics);
        obj.code.finish()
    } else {
        if splittable {
            obj.splittable_functions = true;
        } else {
            fold_local_calls(&mut obj.code, &obj.weak_publics);
        }
        obj.finish()
    }
}

struct OngoingCodegen {
    objects: Vec<Vec<u8>>,
    outputs: std::sync::Arc<OutputFilenames>,
}

struct Dos16;

impl CodegenBackend for Dos16 {
    fn name(&self) -> &'static str {
        "rust16"
    }

    fn init(&mut self, _: &EarlySession) -> (CodegenBackendInit, TargetConfig) {
        (
            CodegenBackendInit::default(),
            TargetConfig {
                rust_target_features: [rustc_span::Symbol::intern("soft-float")]
                    .into_iter()
                    .collect(),
                has_reliable_f16b: false,
                has_reliable_f16: false,
                has_reliable_f16_math: false,
                has_reliable_f128: false,
                has_reliable_f128_math: false,
            },
        )
    }

    fn target_cpu(&self, sess: &Session) -> String {
        sess.opts
            .cg
            .target_cpu
            .clone()
            .unwrap_or_else(|| sess.target.cpu.to_string())
    }

    fn codegen_crate<'tcx>(&self, tcx: TyCtxt<'tcx>) -> Box<dyn Any> {
        let sess = tcx.sess;
        if sess.target.arch.to_string() != "x86" || sess.target.pointer_width != 16 {
            sess.dcx()
                .fatal("rust16 requires the 16-bit x86 DOS target");
        }
        let cpu = match self.target_cpu(sess).as_str() {
            "8086" | "8088" => 86,
            "186" | "80186" => 186,
            "286" | "80286" => 286,
            "386" | "80386" => 386,
            other => sess
                .dcx()
                .fatal(format!("unsupported real-mode CPU {other}")),
        };
        let outputs = tcx.output_filenames(()).clone();
        let platform = std::env::var("RUST16_PLATFORM").unwrap_or_else(|_| "dos".into());
        let ne_def = std::env::var_os("RUST16_NE_DEF").filter(|v| !v.is_empty());
        let ne_mode = ne_def.is_some() || sess.opts.cg.link_args.iter().any(|a| a == "--ne");
        let no_rt = ne_mode
            || platform == "win16"
            || platform == "none"
            || env_flag_enabled("RUST16_NO_RT");
        let standalone = sess.opts.output_types.contains_key(&OutputType::Object);
        let executable = tcx.crate_types().iter().any(|ct| {
            *ct == rustc_structures::CrateType::Executable
                || (ne_mode && *ct == rustc_structures::CrateType::Cdylib)
        });
        let rlib_gasm_only = !standalone
            && !executable
            && tcx
                .crate_types()
                .contains(&rustc_structures::CrateType::Rlib)
            && inline_asm::has_global_asms(tcx);
        if !standalone && !executable && !rlib_gasm_only {
            return Box::new(OngoingCodegen {
                objects: Vec::new(),
                outputs,
            });
        }

        use rustc_hir::def::DefKind;
        let mut queue = Vec::new();
        let mut has_main16 = false;
        let mut has_rust16_abort = false;
        let mut internal_syms: HashMap<String, Instance<'tcx>> = HashMap::new();
        let mut seeded_statics: Vec<rustc_hir::def_id::DefId> = Vec::new();
        if !rlib_gasm_only {
            for local in tcx.hir_body_owners() {
                let id = local.to_def_id();
                if matches!(tcx.def_kind(id), DefKind::Static { .. }) {
                    let attrs = tcx.codegen_fn_attrs(id);
                    if attrs.contains_extern_indicator()
                        || attrs.symbol_name.is_some()
                        || attrs.flags.intersects(
                            CodegenFnAttrFlags::USED_COMPILER | CodegenFnAttrFlags::USED_LINKER,
                        )
                        || (standalone && tcx.visibility(id).is_public())
                    {
                        seeded_statics.push(id);
                    }
                } else if matches!(tcx.def_kind(id), DefKind::Fn | DefKind::AssocFn)
                    && tcx.generics_of(id).count() == 0
                {
                    let attrs = tcx.codegen_fn_attrs(id);
                    if attrs
                        .flags
                        .contains(CodegenFnAttrFlags::RUSTC_STD_INTERNAL_SYMBOL)
                    {
                        if let Some(name) = tcx.opt_item_name(id) {
                            internal_syms.insert(name.to_string(), Instance::mono(tcx, id));
                        }
                        continue;
                    }
                    if attrs.contains_extern_indicator()
                        || attrs.symbol_name.is_some()
                        || (standalone && tcx.visibility(id).is_public())
                    {
                        let inst = Instance::mono(tcx, id);
                        let sym = symbol(tcx, inst);
                        if sym == "main16" {
                            has_main16 = true;
                        }
                        if sym == "rust16_abort" {
                            has_rust16_abort = true;
                        }
                        queue.push(inst);
                    }
                }
            }
        }
        // Index `#[rustc_std_internal_symbol]` functions exported from upstream rlibs
        // (e.g. `#[global_allocator]` in `dos16` and `__rdl_alloc_error_handler` in `liballoc`).
        if executable {
            for &cnum in tcx.crates(()) {
                for &(sym, _) in tcx.exported_non_generic_symbols(cnum) {
                    if let ExportedSymbol::NonGeneric(def_id) = sym
                        && matches!(tcx.def_kind(def_id), DefKind::Fn | DefKind::AssocFn)
                        && tcx
                            .codegen_fn_attrs(def_id)
                            .flags
                            .contains(CodegenFnAttrFlags::RUSTC_STD_INTERNAL_SYMBOL)
                        && let Some(name) = tcx.opt_item_name(def_id)
                    {
                        internal_syms
                            .entry(name.to_string())
                            .or_insert_with(|| Instance::mono(tcx, def_id));
                    }
                }
            }
        }

        // If building a DOS executable with a standard `fn main()` and no explicit `main16`,
        // seed `main` and synthesize a `main16` entry stub calling it and returning 0.
        let mut synth_main: Option<String> = None;
        if executable
            && !has_main16
            && !ne_mode
            && let Some((entry_id, _)) = tcx.entry_fn(())
        {
            let inst = Instance::mono(tcx, entry_id);
            synth_main = Some(symbol(tcx, inst));
            queue.push(inst);
        }

        let keep_paths = env_flag_enabled("RUST16_KEEP_PATHS");
        let enable_x87 = !no_rt
            && platform == "dos"
            && std::env::var("RUST16_X87")
                .map(|v| {
                    v != "0" && !v.eq_ignore_ascii_case("false") && !v.eq_ignore_ascii_case("off")
                })
                .unwrap_or(true);
        let mut objects = Vec::new();
        let mut emitted = HashSet::new();
        let mut used_helpers = BTreeSet::new();
        let mut used_softfloat = BTreeSet::new();
        let mut sqrt_fallbacks: (Option<String>, Option<String>) = (None, None);
        let mut consts = consts::DataCollector::default();
        if rlib_gasm_only {
            let krate_sym = tcx.crate_name(rustc_hir::def_id::LOCAL_CRATE);
            let krate_name = krate_sym.as_str();
            let mut h: u32 = 0x811c_9dc5;
            for &b in krate_name.as_bytes() {
                h ^= u32::from(b);
                h = h.wrapping_mul(16_777_619);
            }
            consts.set_crate_prefix(format!("g{h:08x}_"));
        }
        let mut seg = Segment::default();
        let mut cgu_index = 0usize;
        let mut referenced_syms: HashSet<String> = HashSet::new();
        let mut seeded_special: HashSet<String> = HashSet::new();

        let gasm_before = seg.bytes.len();
        if let Err(e) = inline_asm::emit_global_asms(tcx, cpu, &mut seg, &mut consts, &mut queue) {
            sess.dcx().fatal(e);
        }
        let gasm_emitted = seg.bytes.len() > gasm_before;
        if seg.publics.iter().any(|(s, _)| s == "rust16_abort") {
            has_rust16_abort = true;
        }
        let mut synth_weak_abort = false;
        let gasm_strong_publics: HashSet<String> = if rlib_gasm_only {
            seg.publics.iter().map(|(s, _)| s.clone()).collect()
        } else {
            HashSet::new()
        };
        let mut seg_splittable = true;
        if gasm_emitted {
            if !standalone {
                for (_, s) in &seg.calls {
                    referenced_syms.insert(s.clone());
                }
                for r in &seg.relocs {
                    referenced_syms.insert(r.symbol.clone());
                }
                let complete = std::mem::take(&mut seg);
                let mut obj = Object::new(format!("dos16-{cgu_index}"));
                obj.code = complete;
                objects
                    .push(finish_object(obj, false, false).unwrap_or_else(|e| sess.dcx().fatal(e)));
                cgu_index += 1;
            } else {
                seg_splittable = false;
            }
        }
        if let Some(main_sym) = synth_main {
            seg.public("main16");
            seg.far_call(&main_sym);
            seg.emit(&[0x31, 0xc0, 0xcb]); // xor ax, ax; retf
        }
        for static_id in seeded_statics {
            if let Err(e) = consts.intern_static(tcx, static_id, &mut queue) {
                sess.dcx().span_fatal(tcx.def_span(static_id), e);
            }
        }

        let dump_stats = std::env::var_os("RUST16_STATS").is_some();
        let mut audit = env_flag_enabled("RUST16_VERIFY_FLOW").then(opt::FlowAudit::default);
        let mut fn_sizes: Vec<(usize, String)> = Vec::new();
        loop {
            while let Some(instance) = queue.pop() {
                if !emitted.insert(instance) {
                    continue;
                }
                if !standalone && seg.bytes.len() >= 48 * 1024 {
                    for (_, s) in &seg.calls {
                        referenced_syms.insert(s.clone());
                    }
                    for r in &seg.relocs {
                        referenced_syms.insert(r.symbol.clone());
                    }
                    let complete = std::mem::take(&mut seg);
                    let mut obj = Object::new(format!("dos16-{cgu_index}"));
                    if rlib_gasm_only {
                        for (sym, _) in &complete.publics {
                            if !gasm_strong_publics.contains(sym) {
                                obj.mark_weak(sym);
                            }
                        }
                    }
                    obj.code = complete;
                    objects.push(
                        finish_object(obj, false, seg_splittable)
                            .unwrap_or_else(|e| sess.dcx().fatal(e)),
                    );
                    seg_splittable = true;
                    cgu_index += 1;
                }
                let id = instance.def_id();
                let name = symbol(tcx, instance);
                if matches!(
                    instance.def,
                    InstanceKind::Intrinsic(_)
                        | InstanceKind::LlvmIntrinsic(_)
                        | InstanceKind::Virtual(_, _)
                ) {
                    continue;
                }
                let body = instance.instantiate_mir_and_normalize_erasing_regions(
                    tcx,
                    TypingEnv::fully_monomorphized(),
                    EarlyBinder::bind(tcx, tcx.instance_mir(instance.def).clone()),
                );
                let before = seg.bytes.len();
                let pubs_before = seg.publics.len();
                if let Err(e) = mir::function(
                    tcx,
                    instance,
                    &body,
                    &name,
                    cpu,
                    enable_x87,
                    keep_paths,
                    &mut seg,
                    &mut consts,
                    &mut used_helpers,
                    &mut used_softfloat,
                    &mut sqrt_fallbacks,
                    &mut queue,
                    audit.as_mut(),
                ) {
                    sess.dcx()
                        .span_fatal(tcx.def_span(id), format!("{name}: {e}"));
                }
                if seg.publics.len() > pubs_before + 1
                    && seg.publics[pubs_before + 1..]
                        .iter()
                        .any(|(_, off)| *off != before)
                {
                    // Inline `asm!` emitted an extra mid-function `.globl` symbol;
                    // keep this CGU monolithic so function splitting never slices mid-body.
                    seg_splittable = false;
                }
                if dump_stats {
                    fn_sizes.push((seg.bytes.len() - before, name));
                }
            }
            if executable {
                for (_, s) in &seg.calls {
                    referenced_syms.insert(s.clone());
                }
                for r in &seg.relocs {
                    referenced_syms.insert(r.symbol.clone());
                }
                for r in &consts.rodata.relocs {
                    referenced_syms.insert(r.symbol.clone());
                }
                for r in &consts.data.relocs {
                    referenced_syms.insert(r.symbol.clone());
                }
                let mut added = false;
                if referenced_syms.contains("rust_begin_unwind")
                    && seeded_special.insert("rust_begin_unwind".into())
                    && let Some(panic_impl) = tcx.lang_items().panic_impl()
                {
                    queue.push(Instance::mono(tcx, panic_impl));
                    added = true;
                }
                if referenced_syms.contains("__rust_no_alloc_shim_is_unstable_v2")
                    && seeded_special.insert("__rust_no_alloc_shim_is_unstable_v2".into())
                {
                    seg.public("__rust_no_alloc_shim_is_unstable_v2");
                    seg.emit(&[0xcb]); // retf
                }
                if no_rt
                    && !has_rust16_abort
                    && referenced_syms.contains("rust16_abort")
                    && seeded_special.insert("rust16_abort".into())
                {
                    // Weak fallback abort when linking without DOS RT.OBJ (e.g. Win16 NE DLLs);
                    // overridden automatically if a linked crate/object defines a strong `rust16_abort`.
                    seg.public("rust16_abort");
                    seg.emit(&[0xcc, 0xeb, 0xfe]); // int 3; jmp $
                    synth_weak_abort = true;
                }
                for alloc_sym in [
                    "__rust_alloc",
                    "__rust_dealloc",
                    "__rust_realloc",
                    "__rust_alloc_zeroed",
                ] {
                    if referenced_syms.contains(alloc_sym)
                        && seeded_special.insert(alloc_sym.into())
                        && let Some(&inst) = internal_syms.get(alloc_sym)
                    {
                        queue.push(inst);
                        added = true;
                    }
                }
                if referenced_syms.contains("__rust_alloc_error_handler")
                    && seeded_special.insert("__rust_alloc_error_handler".into())
                {
                    if let Some(&inst) = internal_syms.get("__rust_alloc_error_handler") {
                        queue.push(inst);
                        added = true;
                    } else if let Some(inst) = internal_syms
                        .get("__rdl_alloc_error_handler")
                        .copied()
                        .or_else(|| {
                            find_crate_fn(tcx, "alloc", "__rdl_alloc_error_handler")
                                .map(|id| Instance::mono(tcx, id))
                        })
                    {
                        // Emit direct far-jump alias `__rust_alloc_error_handler -> __rdl_alloc_error_handler`.
                        seg.public("__rust_alloc_error_handler");
                        seg.emit(&[0xea]); // jmp far ptr16:16
                        let off = seg.bytes.len();
                        seg.relocs.push(Reloc {
                            offset: off,
                            kind: RelocKind::Far32,
                            symbol: "__rdl_alloc_error_handler".into(),
                            addend: 0,
                        });
                        seg.emit(&[0; 4]);
                        queue.push(inst);
                        added = true;
                    }
                }
                if added {
                    continue;
                }
            }
            break;
        }
        if dump_stats && let Some(report) = audit {
            eprintln!(
                "[rust16-flow] verified functions={} blocks={} edges={} constants={} scales={} bounds={} reductions={} transfers={} direct_returns={}",
                report.functions,
                report.blocks,
                report.edges,
                report.constants,
                report.scales,
                report.bounds,
                report.reductions,
                report.transfers,
                report.direct_returns,
            );
        }
        if dump_stats {
            let tune = opt::Tuning::for_crate(tcx);
            eprintln!(
                "[rust16-stats] opt-level={} mir-opt-level={} debug-assertions={} overflow-checks={} peephole-rounds={}",
                tune.name,
                tcx.sess.mir_opt_level(),
                tcx.sess.opts.debug_assertions,
                tcx.sess.overflow_checks(),
                tune.peephole_rounds
            );
            let total_code: usize = fn_sizes.iter().map(|(s, _)| *s).sum();
            fn_sizes.sort_by_key(|a| std::cmp::Reverse(a.0));
            eprintln!(
                "[rust16-stats] funcs={} code={}B rodata={}B data={}B bss={}B helpers={}",
                fn_sizes.len(),
                total_code,
                consts.rodata.bytes.len(),
                consts.data.bytes.len(),
                consts.bss.size,
                used_helpers.len()
            );
            for (sz, nm) in fn_sizes.iter().take(25) {
                eprintln!("[rust16-stats] {sz:6}B  {nm}");
            }
        }

        // Emit any referenced pure-8086 wide-arithmetic & softfloat helpers once for the crate.
        if !used_helpers.is_empty() {
            if !standalone && seg.bytes.len() >= 50 * 1024 {
                let complete = std::mem::take(&mut seg);
                let mut obj = Object::new(format!("dos16-{cgu_index}"));
                if rlib_gasm_only {
                    for (sym, _) in &complete.publics {
                        if !gasm_strong_publics.contains(sym) {
                            obj.mark_weak(sym);
                        }
                    }
                }
                obj.code = complete;
                objects.push(
                    finish_object(obj, false, seg_splittable)
                        .unwrap_or_else(|e| sess.dcx().fatal(e)),
                );
                seg_splittable = true;
                cgu_index += 1;
            }
            helpers::emit_all(&used_helpers, &mut seg);
        }
        if !used_softfloat.is_empty() {
            // `__r16_f32_sub` / `__r16_f64_sub` jump via PC-relative `JMP` into the shared
            // `add/body` label right after them, so flush prior splittable MIR functions first
            // and keep a sub-bearing softfloat helper segment monolithic (`splittable = false`).
            let softfloat_cross_span = used_softfloat.contains(&softfloat::SoftFloatHelper::F32Sub)
                || used_softfloat.contains(&softfloat::SoftFloatHelper::F64Sub);
            if !standalone
                && ((softfloat_cross_span && !seg.bytes.is_empty()) || seg.bytes.len() >= 50 * 1024)
            {
                let complete = std::mem::take(&mut seg);
                let mut obj = Object::new(format!("dos16-{cgu_index}"));
                if rlib_gasm_only {
                    for (sym, _) in &complete.publics {
                        if !gasm_strong_publics.contains(sym) {
                            obj.mark_weak(sym);
                        }
                    }
                }
                obj.code = complete;
                objects.push(
                    finish_object(obj, false, seg_splittable)
                        .unwrap_or_else(|e| sess.dcx().fatal(e)),
                );
                seg_splittable = true;
                cgu_index += 1;
            }
            softfloat::emit_all_with_x87(
                &used_softfloat,
                &mut seg,
                enable_x87,
                sqrt_fallbacks.0.as_deref(),
                sqrt_fallbacks.1.as_deref(),
            );
            if softfloat_cross_span {
                seg_splittable = false;
            }
        }

        if objects.is_empty()
            || !seg.bytes.is_empty()
            || !seg.publics.is_empty()
            || !consts.is_empty()
        {
            let legacy_only = standalone
                && !rlib_gasm_only
                && !ne_mode
                && !synth_weak_abort
                && objects.is_empty()
                && consts.is_empty()
                && seg.relocs.is_empty();
            let mut final_obj = Object::new(format!("dos16-{cgu_index}"));
            if synth_weak_abort {
                final_obj.mark_weak("rust16_abort");
            }
            if rlib_gasm_only {
                for (sym, _) in &seg.publics {
                    if !gasm_strong_publics.contains(sym) {
                        final_obj.mark_weak(sym);
                    }
                }
                for (sym, _) in consts
                    .rodata
                    .publics
                    .iter()
                    .chain(consts.data.publics.iter())
                    .chain(consts.bss.publics.iter())
                {
                    if !gasm_strong_publics.contains(sym) {
                        final_obj.mark_weak(sym);
                    }
                }
            }
            final_obj.code = seg;
            final_obj.rodata = consts.rodata;
            final_obj.data = consts.data;
            final_obj.bss = consts.bss;
            objects.push(
                finish_object(final_obj, legacy_only, !standalone && seg_splittable)
                    .unwrap_or_else(|e| sess.dcx().fatal(e)),
            );
        }

        Box::new(OngoingCodegen { objects, outputs })
    }

    fn join_codegen(
        &self,
        ongoing: Box<dyn Any>,
        _: &Session,
        _: Option<&mut IncrCompSession>,
    ) -> Box<dyn Any> {
        ongoing
    }

    fn perform_lto(
        &self,
        pending: Box<dyn Any>,
        sess: &Session,
        _: Option<&mut IncrCompSession>,
        _: &CrateInfo,
    ) -> CompiledModules {
        let OngoingCodegen {
            objects,
            outputs: out,
        } = *pending.downcast::<OngoingCodegen>().unwrap();
        let standalone = sess.opts.output_types.contains_key(&OutputType::Object);
        let linking = sess.opts.output_types.contains_key(&OutputType::Exe);
        let mut modules = Vec::new();
        for (index, obj) in objects.into_iter().enumerate() {
            let output = out.path(OutputType::Object);
            if standalone && output.is_stdout() {
                use std::io::Write;
                std::io::stdout()
                    .lock()
                    .write_all(&obj)
                    .unwrap_or_else(|e| sess.dcx().fatal(format!("writing OMF: {e}")));
                if !linking {
                    continue;
                }
            }
            let name = format!("dos16-{index}");
            let path = if standalone && !output.is_stdout() {
                output.file_for_writing(&out, OutputType::Object, &name)
            } else {
                out.temp_path_for_cgu(OutputType::Object, &name)
            };
            std::fs::write(&path, obj)
                .unwrap_or_else(|e| sess.dcx().fatal(format!("writing OMF: {e}")));
            modules.push(rustc_codegen_ssa::CompiledModule {
                name,
                kind: rustc_codegen_ssa::ModuleKind::Regular,
                object: Some(path),
                global_asm_object: None,
                dwarf_object: None,
                bytecode: None,
                assembly: None,
                llvm_ir: None,
            });
        }
        CompiledModules {
            modules,
            allocator_module: None,
        }
    }

    fn link(
        &self,
        sess: &Session,
        modules: CompiledModules,
        info: CrateInfo,
        metadata: rustc_metadata::EncodedMetadata,
        out: &OutputFilenames,
    ) {
        if !sess.opts.output_types.contains_key(&OutputType::Exe) {
            return;
        }
        let ne_def = std::env::var_os("RUST16_NE_DEF").filter(|v| !v.is_empty());
        let ne_res = std::env::var_os("RUST16_NE_RES").filter(|v| !v.is_empty());
        let ne_mode = ne_def.is_some() || sess.opts.cg.link_args.iter().any(|a| a == "--ne");
        let com_format = !ne_mode
            && (std::env::var("RUST16_FORMAT")
                .map(|v| v.eq_ignore_ascii_case("com"))
                .unwrap_or(false)
                || sess.opts.cg.link_args.iter().any(|a| a == "--com"));

        for kind in &info.crate_types {
            let exe = rustc_session::output::out_filename(sess, *kind, out, info.local_crate_name);
            if *kind == rustc_structures::CrateType::Rlib {
                let data = metadata.full();
                if data.is_empty() {
                    sess.dcx().fatal("missing encoded Rust library metadata");
                }
                let mut archive = format!(
                    "!<arch>\n{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n",
                    "lib.rmeta/",
                    0,
                    0,
                    0,
                    "644",
                    data.len()
                )
                .into_bytes();
                archive.extend_from_slice(data);
                if data.len() % 2 != 0 {
                    archive.push(b'\n');
                }
                // Embed any compiled `global_asm!` OMF objects so downstream executables link them.
                // SysV `ar` member names must fit in 16 bytes (`gasm{idx}.obj/`).
                for (idx, m) in modules.modules.iter().enumerate() {
                    if let Some(obj_path) = m.object.as_ref() {
                        let obj_bytes = std::fs::read(obj_path).unwrap_or_else(|e| {
                            sess.dcx()
                                .fatal(format!("reading rlib global_asm obj: {e}"))
                        });
                        let member = format!("gasm{idx}.obj/");
                        if member.len() > 16 || obj_bytes.len() > 9_999_999_999 {
                            sess.dcx().fatal(format!(
                                "rlib global_asm member {member} ({} bytes) exceeds SysV ar header limits",
                                obj_bytes.len()
                            ));
                        }
                        archive.extend_from_slice(
                            format!(
                                "{:<16}{:<12}{:<6}{:<6}{:<8}{:<10}`\n",
                                member,
                                0,
                                0,
                                0,
                                "644",
                                obj_bytes.len()
                            )
                            .as_bytes(),
                        );
                        archive.extend_from_slice(&obj_bytes);
                        if obj_bytes.len() % 2 != 0 {
                            archive.push(b'\n');
                        }
                    }
                }
                std::fs::write(exe.as_path(), archive)
                    .unwrap_or_else(|e| sess.dcx().fatal(format!("writing rlib: {e}")));
                continue;
            }
            if *kind != rustc_structures::CrateType::Executable
                && !(ne_mode && *kind == rustc_structures::CrateType::Cdylib)
            {
                sess.dcx().fatal(format!("unsupported DOS output {kind:?}"));
            }
            let mut link_args: Vec<std::ffi::OsString> = Vec::new();
            if ne_mode {
                if !sess.opts.cg.link_args.iter().any(|a| a == "--ne") {
                    link_args.push("--ne".into());
                }
                if let Some(def) = &ne_def
                    && !sess
                        .opts
                        .cg
                        .link_args
                        .iter()
                        .any(|a| a == "--def" || a.starts_with("--def="))
                {
                    link_args.push("--def".into());
                    link_args.push(def.clone());
                }
                if let Some(res) = &ne_res
                    && !sess
                        .opts
                        .cg
                        .link_args
                        .iter()
                        .any(|a| a == "--res" || a.starts_with("--res="))
                {
                    link_args.push("--res".into());
                    link_args.push(res.clone());
                }
            } else if com_format {
                link_args.push("--com".into());
            }
            for arg in &sess.opts.cg.link_args {
                if arg == "--com" && com_format {
                    continue;
                }
                link_args.push(arg.into());
            }
            let platform = std::env::var("RUST16_PLATFORM").unwrap_or_else(|_| "dos".into());
            let no_rt = ne_mode
                || platform == "win16"
                || platform == "none"
                || env_flag_enabled("RUST16_NO_RT");
            let mut generated = None;
            if !no_rt {
                match platform.as_str() {
                    "dos" => {
                        link_args.push(
                            std::env::var_os("RUST16_RUNTIME").unwrap_or_else(|| "RT.OBJ".into()),
                        );
                    }
                    "bios-loader" | "bios-kernel" => {
                        let file = out.temp_path_for_cgu(OutputType::Object, "firmware16");
                        let firmware = rust16::firmware::object(platform == "bios-kernel")
                            .unwrap_or_else(|e| sess.dcx().fatal(e));
                        std::fs::write(&file, firmware)
                            .unwrap_or_else(|e| sess.dcx().fatal(format!("firmware object: {e}")));
                        link_args.push(file.as_os_str().to_os_string());
                        generated = Some(file);
                    }
                    _ => sess
                        .dcx()
                        .fatal(format!("unknown real-mode runtime {platform}")),
                }
            }
            if let Some(objects) = std::env::var_os("RUST16_OBJECTS") {
                for p in std::env::split_paths(&objects).filter(|p| !p.as_os_str().is_empty()) {
                    link_args.push(p.into_os_string());
                }
            }
            let mut upstream_gasm_temps = Vec::new();
            for &cnum in &info.used_crates {
                if let Some(rlib_path) = info
                    .used_crate_source
                    .get(&cnum)
                    .and_then(|src| src.rlib.as_ref())
                    && let Ok(bytes) = std::fs::read(rlib_path)
                {
                    for (idx, obj_bytes) in
                        extract_rlib_gasm_objects(&bytes).into_iter().enumerate()
                    {
                        let tmp = out.temp_path_for_cgu(
                            OutputType::Object,
                            &format!("gasm-{}-{idx}", cnum.as_u32()),
                        );
                        std::fs::write(&tmp, obj_bytes).unwrap_or_else(|e| {
                            sess.dcx()
                                .fatal(format!("extracting upstream global_asm obj: {e}"))
                        });
                        link_args.push(tmp.as_os_str().to_os_string());
                        upstream_gasm_temps.push(tmp);
                    }
                }
            }
            for m in &modules.modules {
                link_args.push(m.object.as_ref().unwrap().as_os_str().to_os_string());
            }
            // A caller may explicitly request FOO.COM. Preserve that spelling
            // and never ask the host to copy the file onto itself.
            let link_out = if com_format
                && !exe
                    .as_path()
                    .extension()
                    .is_some_and(|e| e.eq_ignore_ascii_case("com"))
            {
                exe.as_path().with_extension("com")
            } else {
                exe.as_path().to_path_buf()
            };
            link_args.push("-o".into());
            link_args.push(link_out.as_os_str().to_os_string());

            let explicit_linker = std::env::var_os("RUST16_LINKER").filter(|v| !v.is_empty());
            let (linker_name, status) = if let Some(linker) = explicit_linker {
                let status = std::process::Command::new(&linker)
                    .args(&link_args)
                    .status()
                    .unwrap_or_else(|e| {
                        sess.dcx()
                            .fatal(format!("starting {}: {e}", linker.to_string_lossy()))
                    });
                (linker.to_string_lossy().into_owned(), status)
            } else {
                match std::process::Command::new("rust16-link")
                    .args(&link_args)
                    .status()
                {
                    Ok(status) => ("rust16-link".to_string(), status),
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => {
                        let status = std::process::Command::new("link16")
                            .args(&link_args)
                            .status()
                            .unwrap_or_else(|e2| {
                                sess.dcx()
                                    .fatal(format!("starting rust16-link / link16: {e2}"))
                            });
                        ("link16".to_string(), status)
                    }
                    Err(e) => sess.dcx().fatal(format!("starting rust16-link: {e}")),
                }
            };
            if let Some(path) = generated
                && !sess.opts.cg.save_temps
            {
                let _ = std::fs::remove_file(path);
            }
            if !sess.opts.cg.save_temps {
                for tmp in upstream_gasm_temps {
                    let _ = std::fs::remove_file(tmp);
                }
            }
            if !status.success() {
                sess.dcx().fatal(format!("{linker_name} failed: {status}"));
            }
            // In --com mode, mirror the .com bytes at Cargo's expected `<stem>.exe` path
            // so Cargo's artifact fingerprinting succeeds alongside the `.com` output.
            if com_format
                && link_out != exe.as_path()
                && let Err(e) =
                    std::fs::read(&link_out).and_then(|bytes| std::fs::write(exe.as_path(), bytes))
            {
                sess.dcx().fatal(format!(
                    "mirroring COM artifact to {}: {e}",
                    exe.as_path().display()
                ));
            }
        }
    }
}

#[unsafe(no_mangle)]
pub fn __rustc_codegen_backend() -> Box<dyn CodegenBackend> {
    Box::new(Dos16)
}
