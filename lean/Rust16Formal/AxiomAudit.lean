import Rust16Formal.ISA8086
import Rust16Formal.MultiLimbAndFloat
import Rust16Formal.Relaxation
import Rust16Formal.LinkerAndOMF
import Rust16Formal.ABIAndOptimizations
import Rust16Formal.FreeListHeap
import Rust16Formal.Dos16DriverFirmware
import Rust16Formal.GeneratedLiveBytes
import Rust16Formal.X86Decoder
import Rust16Formal.IEEE754
import Rust16Formal.MIRSemantics
import Rust16Formal.Asm16Encoding
import Rust16Formal.SelfHostAndOracle
import Rust16Formal.RootCauseFixes
import Rust16Formal.HybridAndMemSafety
import Rust16Formal.Win16AndVxD
import Rust16Formal.RegAllocAndSizeOpt
import Rust16Formal.InductiveDataflowOpt
import Rust16Formal.Invariants
import Rust16Formal.Storage

/-!
# Kernel Foundation & Live Constant Parity Audit for `rust16`

Compile-time `#guard_msgs` + `#print axioms` verification for all exported theorems
across all 16 `Rust16Formal` proof modules, ensuring every proof uses exclusively Lean 4's
standard foundational principles (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Rust16Formal.AxiomAudit

/-- Exact compile-time parity check matching live constants across `src/`, `backend/`, `dos16/`, and `driver/`. -/
theorem rust16_constant_parity :
    Rust16Formal.ISA8086.CALL_FAR_OPCODE = 0x9A ∧
    Rust16Formal.ISA8086.RELAXED_CALL_PREFIX = [0x90, 0x0E, 0xE8] ∧
    Rust16Formal.ISA8086.PUSHF_OPCODE = 0x9C ∧
    Rust16Formal.ISA8086.CLI_OPCODE = 0xFA ∧
    Rust16Formal.ISA8086.POPF_OPCODE = 0x9D ∧
    Rust16Formal.ISA8086.REAL_MODE_ADDR_SPACE = 1048576 ∧
    Rust16Formal.LinkerAndOMF.DGROUP_STACK_TOP_OFFSET = 0x04DC ∧
    Rust16Formal.LinkerAndOMF.DGROUP_CTRL_OFFSET = 0x04E0 ∧
    Rust16Formal.LinkerAndOMF.DGROUP_COMPACT_DATA_BASE = 0x0500 ∧
    Rust16Formal.LinkerAndOMF.DGROUP_DATA_BASE = 0x1000 ∧
    Rust16Formal.LinkerAndOMF.DGROUP_DEFAULT_STACK_TOP = 0xFFFE ∧
    Rust16Formal.LinkerAndOMF.DEFAULT_MIN_STACK = 4096 ∧
    Rust16Formal.LinkerAndOMF.EXTENDED_COMENT_CLASS = 0xA1 ∧
    Rust16Formal.LinkerAndOMF.WEAK_COMENT_CLASS = 0xA2 ∧
    Rust16Formal.LinkerAndOMF.SEG_ALIGN_COMENT_CLASS = 0xA3 ∧
    Rust16Formal.LinkerAndOMF.MAX_SEGMENT_BYTES = 65520 ∧
    Rust16Formal.LinkerAndOMF.MAX_COM_BYTES = 65024 ∧
    Rust16Formal.LinkerAndOMF.THUNK_HEADER_BYTES = [0xFF, 0xE0, 0x8C, 0xC8, 0xCB, 0x90] ∧
    (∀ i : Nat, Rust16Formal.LinkerAndOMF.thunkOffset i = 6 + 5 * i) ∧
    Rust16Formal.ABIAndOptimizations.SHORT_SYMBOL_MAX_LEN = 100 ∧
    Rust16Formal.ABIAndOptimizations.LEGACY_OMF_SYMBOL_LIMIT = 127 ∧
    Rust16Formal.ABIAndOptimizations.MAX_DOS_STACK_FRAME = 48000 ∧
    Rust16Formal.ABIAndOptimizations.INLINE_ASM_SAVE_BYTES = 26 ∧
    Rust16Formal.RootCauseFixes.MAX_BP_LOCAL_FRAME = 32768 ∧
    Rust16Formal.RootCauseFixes.MAX_BP_ARG_FRAME = 32767 ∧
    Rust16Formal.HybridAndMemSafety.DGROUP_HAS_X87_OFFSET = 0x0022 ∧
    Rust16Formal.HybridAndMemSafety.X87_CW_F32 = 0x007F#16 ∧
    Rust16Formal.HybridAndMemSafety.X87_CW_F64 = 0x027F#16 ∧
    Rust16Formal.HybridAndMemSafety.X87_CW_DEFAULT_MASKED = 0x037F#16 ∧
    Rust16Formal.HybridAndMemSafety.DOS32_BOOT_INFO_ADDR = 0x00000800 ∧
    Rust16Formal.HybridAndMemSafety.DOS32_ENTRY_ADDR = 0x00001000 ∧
    Rust16Formal.HybridAndMemSafety.DOS32_BOOT_MAGIC = 0x01323344 ∧
    Rust16Formal.HybridAndMemSafety.DOS32_BOOT_INFO_BYTES = 112 ∧
    Rust16Formal.HybridAndMemSafety.DEFAULT_XMS_RESERVE_KB = 64 ∧
    Rust16Formal.HybridAndMemSafety.CONV_640K_PARAS = 40960 ∧
    Rust16Formal.HybridAndMemSafety.DEFAULT_SYSTEM_RESERVE_PARAS = 1024 ∧
    Rust16Formal.HybridAndMemSafety.DOS_MCB_HEADER_PARAS = 1 ∧
    Rust16Formal.HybridAndMemSafety.DOS16_STACK_GUARD_BYTES = 2048 ∧
    Rust16Formal.HybridAndMemSafety.STACK_CANARY_WORD = 0xA55A#16 ∧
    Rust16Formal.HybridAndMemSafety.OOM_PANIC_EXIT_CODE = 101 ∧
    Rust16Formal.FreeListHeap.DEFAULT_STACK_RESERVE = 6144 ∧
    Rust16Formal.FreeListHeap.DOS16_NODE_ALIGN = 2 ∧
    Rust16Formal.FreeListHeap.DOS16_HDR_SIZE = 4 ∧
    Rust16Formal.FreeListHeap.DOS16_MIN_BLOCK_SIZE = 4 ∧
    Rust16Formal.Dos16DriverFirmware.DOS_MAX_PATH = 128 ∧
    Rust16Formal.Dos16DriverFirmware.DOS_MAX_ARGS = 64 ∧
    Rust16Formal.Dos16DriverFirmware.AR_TOTAL_HEADER_LEN = 68 ∧
    Rust16Formal.Dos16DriverFirmware.BOOT_SECTOR_BYTES = 512 ∧
    Rust16Formal.Dos16DriverFirmware.BOOT_CODE_MAX_BYTES = 416 ∧
    Rust16Formal.Dos16DriverFirmware.BOOT_SIGNATURE_BYTES = [0x55, 0xAA] ∧
    Rust16Formal.Dos16DriverFirmware.BOOT_SIGNATURE_LE16 = 0xAA55 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  intro i; rfl

set_option maxRecDepth 8192 in
/-- Phase 2, Phase F, DOS-RS & Phase H live constant & emitted-byte length parity check across `IEEE754`,
    `MIRSemantics`, `SelfHostAndOracle`, and `GeneratedLiveBytes`. -/
theorem rust16_phase2_constant_parity :
    Rust16Formal.IEEE754.F32_EXP_BIAS = 127 ∧
    Rust16Formal.IEEE754.F32_EXP_MAX = 255 ∧
    Rust16Formal.IEEE754.F32_MANT_BITS = 23 ∧
    Rust16Formal.IEEE754.F32_INF_MAG = 0x7F800000 ∧
    Rust16Formal.IEEE754.F64_EXP_BIAS = 1023 ∧
    Rust16Formal.IEEE754.F64_EXP_MAX = 2047 ∧
    Rust16Formal.IEEE754.F64_MANT_BITS = 52 ∧
    Rust16Formal.IEEE754.F64_INF_MAG = 0x7FF0000000000000 ∧
    Rust16Formal.MIRSemantics.MIR_INT_WIDTHS = [8, 16, 32, 64, 128] ∧
    Rust16Formal.SelfHostAndOracle.SELFHOST_MAX_LOCALS = 128 ∧
    Rust16Formal.SelfHostAndOracle.SELFHOST_MAX_CALL_ARGS = 16 ∧
    Rust16Formal.SelfHostAndOracle.SELFHOST_OMF_CODE_LIMIT = 59900 ∧
    Rust16Formal.SelfHostAndOracle.SHA256_BLOCK_BYTES = 64 ∧
    Rust16Formal.SelfHostAndOracle.SHA256_DIGEST_BYTES = 32 ∧
    Rust16Formal.SelfHostAndOracle.RUNWRAP_STACK_TOP = 0x03FE#16 ∧
    Rust16Formal.SelfHostAndOracle.RUNWRAP_MCB_PARAS = 0x0040#16 ∧
    Rust16Formal.SelfHostAndOracle.PSP_MAX_CMD_TAIL = 126 ∧
    Rust16Formal.HybridAndMemSafety.EMS_PAGE_SIZE = 16384 ∧
    Rust16Formal.HybridAndMemSafety.EMS_RESERVE_PAGES = 2 ∧
    Rust16Formal.HybridAndMemSafety.XMS_RESERVE_KB = 64 ∧
    Rust16Formal.HybridAndMemSafety.EMS_IVT_OFF_ADDR = 0x019C ∧
    Rust16Formal.HybridAndMemSafety.MULTIPLEX_IVT_OFF_ADDR = 0x00BC ∧
    Rust16Formal.HybridAndMemSafety.EMS_DEVICE_SIG_OFF = 0x000A ∧
    Rust16Formal.HybridAndMemSafety.MAX_TRACKED_HANDLES = 16 ∧
    Rust16Formal.HybridAndMemSafety.EMB_MOVE_STRUCT_BYTES = 16 ∧
    Rust16Formal.Dos16DriverFirmware.DOS83_MAX_STEM_LEN = 8 ∧
    Rust16Formal.Dos16DriverFirmware.DOS83_MAX_EXT_LEN = 3 ∧
    Rust16Formal.Dos16DriverFirmware.DOS83_MAX_TOTAL_LEN = 12 ∧
    Rust16Formal.Win16AndVxD.NE_HEADER_SIZE = 64 ∧
    Rust16Formal.Win16AndVxD.NE_EXPVER_WIN31 = 0x030A ∧
    Rust16Formal.Win16AndVxD.BMP_FILE_HEADER_BYTES = 14 ∧
    Rust16Formal.Win16AndVxD.LE_HEADER_SIZE = 0xC4 ∧
    Rust16Formal.Win16AndVxD.LE_PAGE_SIZE = 4096 ∧
    Rust16Formal.Win16AndVxD.LE_DDK_VER_WIN31 = 0x030A ∧
    Rust16Formal.Win16AndVxD.ELF_R_386_32 = 1 ∧
    Rust16Formal.Win16AndVxD.ELF_R_386_PC32 = 2 ∧
    Rust16Formal.Win16AndVxD.ELF_R_386_PLT32 = 4 ∧
    Rust16Formal.Win16AndVxD.WIN16_TRAMPOLINE_MAX_DEPTH = 4 ∧
    Rust16Formal.Win16AndVxD.WIN16_THUNK_STACK_SIZE = 4096 ∧
    Rust16Formal.RegAllocAndSizeOpt.OMF_SPLITTABLE_FN_COMENT_CLASS = 0xA4 ∧
    Rust16Formal.RegAllocAndSizeOpt.NE_RELOC_RECORD_BYTES = 8 ∧
    Rust16Formal.RegAllocAndSizeOpt.CODE_SEG_PACK_LIMIT = 65520 ∧
    Rust16Formal.InductiveDataflowOpt.ABS_BP_SLOTS_CAP = 32 ∧
    Rust16Formal.InductiveDataflowOpt.PEEP_DATAFLOW_MAX_PASSES = 4 ∧
    Rust16Formal.GeneratedLiveBytes.LIVE_RT_CODE_BYTES.length = 2191 ∧
    Rust16Formal.GeneratedLiveBytes.LIVE_RT_INT2F_BYTES.length = 139 ∧
    Rust16Formal.GeneratedLiveBytes.LIVE_RT_INT67_BYTES.length = 139 ∧
    Rust16Formal.GeneratedLiveBytes.LIVE_RT_FAR_CALL_REGS_BYTES.length = 153 ∧
    Rust16Formal.GeneratedLiveBytes.LIVE_FW_LOADER_CODE_BYTES.length = 1506 ∧
    Rust16Formal.GeneratedLiveBytes.LIVE_FW_KERNEL_CODE_BYTES.length = 1672 ∧
    Rust16Formal.GeneratedLiveBytes.LIVE_FW_UTILS_CODE_BYTES.length = 864 ∧
    Rust16Formal.GeneratedLiveBytes.LIVE_FW_EDIT_HEAP_BYTES.length = 80 ∧
    Rust16Formal.GeneratedLiveBytes.LIVE_SF_X87_F32_SQRT_BYTES.length = 82 ∧
    Rust16Formal.GeneratedLiveBytes.LIVE_SF_X87_F64_SQRT_BYTES.length = 78 ∧
    Rust16Formal.GeneratedLiveBytes.LIVE_MBR_BYTES.length = 512 ∧
    Rust16Formal.GeneratedLiveBytes.LIVE_VBR_BYTES.length = 512 ∧
    Rust16Formal.GeneratedLiveBytes.LIVE_COM_STUB_MIN_BYTES.length = 83 ∧
    Rust16Formal.GeneratedLiveBytes.LIVE_RUNWRAP_CODE_BYTES.length = 209 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- info: 'Rust16Formal.AxiomAudit.rust16_constant_parity' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.AxiomAudit.rust16_constant_parity

/-- info: 'Rust16Formal.AxiomAudit.rust16_phase2_constant_parity' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.AxiomAudit.rust16_phase2_constant_parity
/-- info: 'Rust16Formal.ISA8086.physAddr_lt_space' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.physAddr_lt_space

/-- info: 'Rust16Formal.ISA8086.physAddr_paragraph_aliasing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.physAddr_paragraph_aliasing

/-- info: 'Rust16Formal.ISA8086.Flags.ofWord_toWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.Flags.ofWord_toWord

/-- info: 'Rust16Formal.ISA8086.word_reconstruct16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.word_reconstruct16

/-- info: 'Rust16Formal.ISA8086.readWord16_writeWord16_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.readWord16_writeWord16_same

/-- info: 'Rust16Formal.ISA8086.readWord16_writeWord16_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.readWord16_writeWord16_disjoint

/-- info: 'Rust16Formal.ISA8086.callFar_eq_relaxedSameSegCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.callFar_eq_relaxedSameSegCall

/-- info: 'Rust16Formal.ISA8086.relaxedSameSegCall_frame_and_ip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.relaxedSameSegCall_frame_and_ip

/-- info: 'Rust16Formal.ISA8086.retf_after_relaxedSameSegCall' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.retf_after_relaxedSameSegCall

/-- info: 'Rust16Formal.ISA8086.pushf_cli_disables_interrupts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.pushf_cli_disables_interrupts

/--
info: 'Rust16Formal.ISA8086.pushf_cli_op_popf_restores_flags_and_sp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.pushf_cli_op_popf_restores_flags_and_sp

/-- info: 'Rust16Formal.ISA8086.repStosb_di' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.repStosb_di

/-- info: 'Rust16Formal.ISA8086.repStosb_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.repStosb_mem

/-- info: 'Rust16Formal.ISA8086.repStosw_uniform_di' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.repStosw_uniform_di

/-- info: 'Rust16Formal.ISA8086.repStosw_uniform_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.repStosw_uniform_mem

/-- info: 'Rust16Formal.ISA8086.wordWideFill_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.wordWideFill_spec

/-- info: 'Rust16Formal.ISA8086.wordWideFill_eq_repStosb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.wordWideFill_eq_repStosb

/-- info: 'Rust16Formal.ISA8086.repMovsbCross_ptrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.repMovsbCross_ptrs

/-- info: 'Rust16Formal.ISA8086.repMovsbCross_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.repMovsbCross_mem

/-- info: 'Rust16Formal.ISA8086.repMovswCross_ptrs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.repMovswCross_ptrs

/-- info: 'Rust16Formal.ISA8086.repMovswCross_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.repMovswCross_mem

/-- info: 'Rust16Formal.ISA8086.wordWideCopyCross_eq_repMovsbCross' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.wordWideCopyCross_eq_repMovsbCross

/-- info: 'Rust16Formal.ISA8086.repMovswSame_eq_Cross_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.repMovswSame_eq_Cross_of_disjoint

/-- info: 'Rust16Formal.ISA8086.wordWideCopySame_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ISA8086.wordWideCopySame_spec

/-- info: 'Rust16Formal.MultiLimbAndFloat.pow_65536_eq_pow2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.pow_65536_eq_pow2

/-- info: 'Rust16Formal.MultiLimbAndFloat.evalLimbs_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.evalLimbs_lt

/-- info: 'Rust16Formal.MultiLimbAndFloat.adc16_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.adc16_spec

/-- info: 'Rust16Formal.MultiLimbAndFloat.adcChain_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.adcChain_length

/-- info: 'Rust16Formal.MultiLimbAndFloat.adcChain_exact_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.adcChain_exact_decomp

/-- info: 'Rust16Formal.MultiLimbAndFloat.adcChain_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.adcChain_sound

/-- info: 'Rust16Formal.MultiLimbAndFloat.sbb16_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.sbb16_spec

/-- info: 'Rust16Formal.MultiLimbAndFloat.sbbChain_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.sbbChain_length

/-- info: 'Rust16Formal.MultiLimbAndFloat.sbbChain_exact_decomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.sbbChain_exact_decomp

/-- info: 'Rust16Formal.MultiLimbAndFloat.sbbChain_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.sbbChain_sound

/-- info: 'Rust16Formal.MultiLimbAndFloat.restoringDivLoop_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.restoringDivLoop_invariant

/-- info: 'Rust16Formal.MultiLimbAndFloat.restoringDiv_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.restoringDiv_sound

/-- info: 'Rust16Formal.MultiLimbAndFloat.restoringDiv_eq_div_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.restoringDiv_eq_div_mod

/-- info: 'Rust16Formal.MultiLimbAndFloat.rneRound_characterization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.rneRound_characterization

/-- info: 'Rust16Formal.MultiLimbAndFloat.rneRound_half_ulp_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.rneRound_half_ulp_bound

/-- info: 'Rust16Formal.MultiLimbAndFloat.rneRound_nearest_of_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.rneRound_nearest_of_all

/-- info: 'Rust16Formal.MultiLimbAndFloat.rneRound_ties_to_even' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.rneRound_ties_to_even

/-- info: 'Rust16Formal.MultiLimbAndFloat.rneRound_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.rneRound_monotone

/-- info: 'Rust16Formal.Relaxation.BranchKind.short_lt_wide' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.BranchKind.short_lt_wide

/-- info: 'Rust16Formal.Relaxation.ItemWidens.refl' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.ItemWidens.refl

/-- info: 'Rust16Formal.Relaxation.ItemWidens.trans' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.ItemWidens.trans

/-- info: 'Rust16Formal.Relaxation.ItemWidens.len_le' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.ItemWidens.len_le

/-- info: 'Rust16Formal.Relaxation.ProgWidens.refl' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.ProgWidens.refl

/-- info: 'Rust16Formal.Relaxation.ProgWidens.trans' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.ProgWidens.trans

/-- info: 'Rust16Formal.Relaxation.ProgWidens.length_eq' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.ProgWidens.length_eq

/-- info: 'Rust16Formal.Relaxation.prefixLen_monotone_of_widens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.prefixLen_monotone_of_widens

/-- info: 'Rust16Formal.Relaxation.numShortBranches_le_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.numShortBranches_le_length

/-- info: 'Rust16Formal.Relaxation.ProgWidens.numShortBranches_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.ProgWidens.numShortBranches_le

/-- info: 'Rust16Formal.Relaxation.relaxPassAux_widens' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.relaxPassAux_widens

/-- info: 'Rust16Formal.Relaxation.stepRelax_widens' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.stepRelax_widens

/-- info: 'Rust16Formal.Relaxation.stepRelax_fixed_or_decreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.stepRelax_fixed_or_decreases

/-- info: 'Rust16Formal.Relaxation.relaxIter_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.relaxIter_sound

/--
info: 'Rust16Formal.Relaxation.relaxToFixedPoint_terminates_at_fixed_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.relaxToFixedPoint_terminates_at_fixed_point

/-- info: 'Rust16Formal.Relaxation.fixedPoint_short_branches_in_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.fixedPoint_short_branches_in_range

/-- info: 'Rust16Formal.Relaxation.near_branch_rel16_lands_on_target' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.near_branch_rel16_lands_on_target

/--
info: 'Rust16Formal.Relaxation.relaxToFixedPoint_all_short_branches_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.relaxToFixedPoint_all_short_branches_valid

/-- info: 'Rust16Formal.LinkerAndOMF.alignUp_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.alignUp_ge

/-- info: 'Rust16Formal.LinkerAndOMF.alignUp_lt_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.alignUp_lt_add

/-- info: 'Rust16Formal.LinkerAndOMF.alignUp_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.alignUp_mod

/-- info: 'Rust16Formal.LinkerAndOMF.alignUp_le_of_aligned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.alignUp_le_of_aligned

/-- info: 'Rust16Formal.LinkerAndOMF.placeSegments_cursor_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.placeSegments_cursor_le

/-- info: 'Rust16Formal.LinkerAndOMF.placeSegments_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.placeSegments_bounds

/-- info: 'Rust16Formal.LinkerAndOMF.placeSegments_exact_alignment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.placeSegments_exact_alignment

/--
info: 'Rust16Formal.LinkerAndOMF.placeSegments_ordered_non_overlapping' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.placeSegments_ordered_non_overlapping

/-- info: 'Rust16Formal.LinkerAndOMF.placeSegments_pairwise_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.placeSegments_pairwise_disjoint

/-- info: 'Rust16Formal.LinkerAndOMF.dgroup_stack_heap_non_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.dgroup_stack_heap_non_overlap

/-- info: 'Rust16Formal.LinkerAndOMF.gcStep_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.gcStep_monotone

/-- info: 'Rust16Formal.LinkerAndOMF.gcStep_only_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.gcStep_only_reachable

/-- info: 'Rust16Formal.LinkerAndOMF.gcMark_exact_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.gcMark_exact_closure

/-- info: 'Rust16Formal.LinkerAndOMF.resolveSymPair_strong_overrides_weak' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.resolveSymPair_strong_overrides_weak

/-- info: 'Rust16Formal.LinkerAndOMF.resolveSymPair_duplicate_strong_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.resolveSymPair_duplicate_strong_rejected

/-- info: 'Rust16Formal.LinkerAndOMF.resolveSymStream_strong_absorbs_all_weaks' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.resolveSymStream_strong_absorbs_all_weaks

/-- info: 'Rust16Formal.LinkerAndOMF.resolveSymStream_unique_strong_wins' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.resolveSymStream_unique_strong_wins

/-- info: 'Rust16Formal.LinkerAndOMF.thunkHeader_len_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.thunkHeader_len_eq

/-- info: 'Rust16Formal.LinkerAndOMF.thunkOffset_ge_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.thunkOffset_ge_six

/-- info: 'Rust16Formal.LinkerAndOMF.thunkOffset_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.thunkOffset_nonzero

/-- info: 'Rust16Formal.LinkerAndOMF.thunkOffset_bv16_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.thunkOffset_bv16_nonzero

/-- info: 'Rust16Formal.LinkerAndOMF.thunkOffset_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.thunkOffset_injective

/-- info: 'Rust16Formal.LinkerAndOMF.thunkOffset_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.thunkOffset_disjoint

/-- info: 'Rust16Formal.LinkerAndOMF.packCodeSegments_bounded' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.packCodeSegments_bounded

/-- info: 'Rust16Formal.LinkerAndOMF.sumBytes8_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.sumBytes8_append

/-- info: 'Rust16Formal.LinkerAndOMF.omf_record_checksum_sum_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.omf_record_checksum_sum_zero

/-- info: 'Rust16Formal.ABIAndOptimizations.pow2_even_of_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.pow2_even_of_pos

/--
info: 'Rust16Formal.ABIAndOptimizations.overAlignedSlot_tight_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.overAlignedSlot_tight_sound

/--
info: 'Rust16Formal.ABIAndOptimizations.layoutSlotBytes_contains_aligned_local' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.layoutSlotBytes_contains_aligned_local

/-- info: 'Rust16Formal.ABIAndOptimizations.widePtrLt_irrefl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.widePtrLt_irrefl

/-- info: 'Rust16Formal.ABIAndOptimizations.widePtrLt_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.widePtrLt_trans

/-- info: 'Rust16Formal.ABIAndOptimizations.widePtrLt_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.widePtrLt_trichotomy

/-- info: 'Rust16Formal.ABIAndOptimizations.widePtrLt_iff_packed32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.widePtrLt_iff_packed32

/-- info: 'Rust16Formal.ABIAndOptimizations.dstSizeOfVal_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.dstSizeOfVal_sound

/-- info: 'Rust16Formal.ABIAndOptimizations.shortSymbolOutLen_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.shortSymbolOutLen_bounded

/-- info: 'Rust16Formal.ABIAndOptimizations.SccpLe.refl' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.SccpLe.refl

/-- info: 'Rust16Formal.ABIAndOptimizations.SccpLe.trans' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.SccpLe.trans

/-- info: 'Rust16Formal.ABIAndOptimizations.SccpLe.antisymm' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.SccpLe.antisymm

/-- info: 'Rust16Formal.ABIAndOptimizations.sccpJoin_is_lub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.sccpJoin_is_lub

/-- info: 'Rust16Formal.ABIAndOptimizations.sccpLiftBin_monotone' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.sccpLiftBin_monotone

/-- info: 'Rust16Formal.ABIAndOptimizations.evalMirConstant_float_never_folded' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.evalMirConstant_float_never_folded

/-- info: 'Rust16Formal.ABIAndOptimizations.execInsnList_append' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.execInsnList_append

/-- info: 'Rust16Formal.ABIAndOptimizations.peephole_window_splice_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.peephole_window_splice_sound

/-- info: 'Rust16Formal.ABIAndOptimizations.applyPeepholePasses_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.applyPeepholePasses_sound

/--
info: 'Rust16Formal.ABIAndOptimizations.peephole_reloc_shift_preserves_byte' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.peephole_reloc_shift_preserves_byte

/-- info: 'Rust16Formal.ABIAndOptimizations.RegUnit.conflicts_refl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.RegUnit.conflicts_refl

/-- info: 'Rust16Formal.ABIAndOptimizations.RegUnit.conflicts_symm' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.RegUnit.conflicts_symm

/--
info: 'Rust16Formal.ABIAndOptimizations.RegUnit.non_conflicting_iff_disjoint_lanes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.RegUnit.non_conflicting_iff_disjoint_lanes

/-- info: 'Rust16Formal.ABIAndOptimizations.x86WordCode_injective_and_preserves_sp_bp' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.x86WordCode_injective_and_preserves_sp_bp

/-- info: 'Rust16Formal.FreeListHeap.FreeListFrom.mono_minStart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.FreeListHeap.FreeListFrom.mono_minStart

/-- info: 'Rust16Formal.FreeListHeap.FreeListFrom.all_ge_minStart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.FreeListHeap.FreeListFrom.all_ge_minStart

/-- info: 'Rust16Formal.FreeListHeap.HeapInv.strictly_coalesced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.FreeListHeap.HeapInv.strictly_coalesced

/-- info: 'Rust16Formal.FreeListHeap.FreeListFrom.totalBytes_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.FreeListHeap.FreeListFrom.totalBytes_le

/-- info: 'Rust16Formal.FreeListHeap.HeapInv.totalBytes_le_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.FreeListHeap.HeapInv.totalBytes_le_capacity

/-- info: 'Rust16Formal.FreeListHeap.initFreeList_establishes_HeapInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.FreeListHeap.initFreeList_establishes_HeapInv

/-- info: 'Rust16Formal.FreeListHeap.coalesceInsert_preserves_HeapInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.FreeListHeap.coalesceInsert_preserves_HeapInv

/-- info: 'Rust16Formal.FreeListHeap.coalesceInsert_conserves_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.FreeListHeap.coalesceInsert_conserves_bytes

/-- info: 'Rust16Formal.FreeListHeap.coalesceInsert_addr_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.FreeListHeap.coalesceInsert_addr_iff

/-- info: 'Rust16Formal.FreeListHeap.allocFromList_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.FreeListHeap.allocFromList_sound

/-- info: 'Rust16Formal.FreeListHeap.alloc_then_dealloc_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.FreeListHeap.alloc_then_dealloc_roundtrip

/-- info: 'Rust16Formal.Dos16DriverFirmware.expandCrlf_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Dos16DriverFirmware.expandCrlf_sound

/-- info: 'Rust16Formal.Dos16DriverFirmware.copyCstr128_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Dos16DriverFirmware.copyCstr128_sound

/-- info: 'Rust16Formal.Dos16DriverFirmware.withLocalDta_restores_caller_dta' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Dos16DriverFirmware.withLocalDta_restores_caller_dta

/--
info: 'Rust16Formal.Dos16DriverFirmware.scanOneArg_bounds_and_decrease' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Dos16DriverFirmware.scanOneArg_bounds_and_decrease

/-- info: 'Rust16Formal.Dos16DriverFirmware.parseTailSpans_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Dos16DriverFirmware.parseTailSpans_sound

/-- info: 'Rust16Formal.Dos16DriverFirmware.nearArenaAlloc_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Dos16DriverFirmware.nearArenaAlloc_sound

/--
info: 'Rust16Formal.Dos16DriverFirmware.nearArenaAlloc_sequential_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Dos16DriverFirmware.nearArenaAlloc_sequential_disjoint

/--
info: 'Rust16Formal.Dos16DriverFirmware.buildSysvAr_even_and_lossless' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Dos16DriverFirmware.buildSysvAr_even_and_lossless

/-- info: 'Rust16Formal.Dos16DriverFirmware.hunkOldPat_invert' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Dos16DriverFirmware.hunkOldPat_invert

/-- info: 'Rust16Formal.Dos16DriverFirmware.hunkNewPat_invert' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Dos16DriverFirmware.hunkNewPat_invert

/-- info: 'Rust16Formal.Dos16DriverFirmware.spliceLines_exact_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Dos16DriverFirmware.spliceLines_exact_length

/--
info: 'Rust16Formal.Dos16DriverFirmware.hunkSplice_reverse_invertible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Dos16DriverFirmware.hunkSplice_reverse_invertible

/-- info: 'Rust16Formal.Dos16DriverFirmware.finalizeBootSector_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Dos16DriverFirmware.finalizeBootSector_sound

/--
info: 'Rust16Formal.Dos16DriverFirmware.dos83_filename_validator_sound_and_examples_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Dos16DriverFirmware.dos83_filename_validator_sound_and_examples_valid

/--
info: 'Rust16Formal.Dos16DriverFirmware.standard_rustlib_sysroot_disjoint_and_multicall_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Dos16DriverFirmware.standard_rustlib_sysroot_disjoint_and_multicall_sound

/-- info: 'Rust16Formal.X86Decoder.popU8_exact_len' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.popU8_exact_len

/-- info: 'Rust16Formal.X86Decoder.popU16_exact_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.popU16_exact_len

/-- info: 'Rust16Formal.X86Decoder.decodeModRMTail_exact_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.decodeModRMTail_exact_len

/-- info: 'Rust16Formal.X86Decoder.takePrefixes8086_exact_len' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.takePrefixes8086_exact_len

/--
info: 'Rust16Formal.X86Decoder.opcodeFormat8086_nonzero_implies_pure8086' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.opcodeFormat8086_nonzero_implies_pure8086

/-- info: 'Rust16Formal.X86Decoder.decodeInsn8086_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.decodeInsn8086_sound

/-- info: 'Rust16Formal.X86Decoder.decodeInsn8086_strict_progress' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.decodeInsn8086_strict_progress

/--
info: 'Rust16Formal.X86Decoder.decodeInsn8086_rejects_286_386_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.decodeInsn8086_rejects_286_386_escape

/--
info: 'Rust16Formal.X86Decoder.decodeInsn8086_rejects_386_opsize_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.decodeInsn8086_rejects_386_opsize_prefix

/--
info: 'Rust16Formal.X86Decoder.decodeInsn8086_rejects_386_addrsize_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.decodeInsn8086_rejects_386_addrsize_prefix

/--
info: 'Rust16Formal.X86Decoder.decodeInsn8086_rejects_186_push_imm16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.decodeInsn8086_rejects_186_push_imm16

/--
info: 'Rust16Formal.X86Decoder.decodeInsn8086_rejects_186_shift_imm8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.decodeInsn8086_rejects_186_shift_imm8

/--
info: 'Rust16Formal.X86Decoder.decodeInsn8086_rejects_186_enter_leave' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.decodeInsn8086_rejects_186_enter_leave

/-- info: 'Rust16Formal.X86Decoder.decodeStream8086_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.decodeStream8086_sound

/-- info: 'Rust16Formal.X86Decoder.decodeStreamFuel_isSome_eq_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.decodeStreamFuel_isSome_eq_check

/-- info: 'Rust16Formal.X86Decoder.isPure8086Stream_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.isPure8086Stream_sound

/-- info: 'Rust16Formal.X86Decoder.checkNoFwait8086Fuel_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.checkNoFwait8086Fuel_sound

/-- info: 'Rust16Formal.X86Decoder.hasNoFwait8086_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.hasNoFwait8086_sound

/-- info: 'Rust16Formal.X86Decoder.live_rt_code_full_pure8086' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_rt_code_full_pure8086

/--
info: 'Rust16Formal.X86Decoder.live_rt_entrypoints_pure8086_and_slice_parity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_rt_entrypoints_pure8086_and_slice_parity

/--
info: 'Rust16Formal.X86Decoder.live_mbr_and_vbr_boot_sector_pure8086' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_mbr_and_vbr_boot_sector_pure8086

/-- info: 'Rust16Formal.X86Decoder.live_com_self_relocator_pure8086' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_com_self_relocator_pure8086

/-- info: 'Rust16Formal.X86Decoder.live_runwrap_oracle_pure8086' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_runwrap_oracle_pure8086

/-- info: 'Rust16Formal.X86Decoder.live_helpers_pure8086' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_helpers_pure8086

/-- info: 'Rust16Formal.X86Decoder.live_softfloat_pure8086' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_softfloat_pure8086

/--
info: 'Rust16Formal.X86Decoder.live_firmware_loader_kernel_and_utils_pure8086' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_firmware_loader_kernel_and_utils_pure8086

/--
info: 'Rust16Formal.X86Decoder.x87_nonwait_probe_and_fastpath_pure8086' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.x87_nonwait_probe_and_fastpath_pure8086

/-- info: 'Rust16Formal.X86Decoder.readWordSeg_writeWordSeg_same' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.readWordSeg_writeWordSeg_same

/-- info: 'Rust16Formal.X86Decoder.readByteSeg_writeWordSeg_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.readByteSeg_writeWordSeg_other

/--
info: 'Rust16Formal.X86Decoder.readWordSeg_writeWordSeg_disjoint_off' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.readWordSeg_writeWordSeg_disjoint_off

/-- info: 'Rust16Formal.X86Decoder.readWordSeg_writeWordSeg_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.readWordSeg_writeWordSeg_other

/-- info: 'Rust16Formal.X86Decoder.readWordSeg_writeByteSeg_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.readWordSeg_writeByteSeg_other

/-- info: 'Rust16Formal.X86Decoder.live_rt_ds_exec_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_rt_ds_exec_sound

/-- info: 'Rust16Formal.X86Decoder.live_rt_sp_exec_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_rt_sp_exec_sound

/-- info: 'Rust16Formal.X86Decoder.live_rt_psp_seg_exec_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_rt_psp_seg_exec_sound

/-- info: 'Rust16Formal.X86Decoder.live_rt_far_peek8_exec_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_rt_far_peek8_exec_sound

/-- info: 'Rust16Formal.X86Decoder.live_rt_far_peek16_exec_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_rt_far_peek16_exec_sound

/-- info: 'Rust16Formal.X86Decoder.live_rt_far_poke8_exec_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_rt_far_poke8_exec_sound

/-- info: 'Rust16Formal.X86Decoder.live_rt_far_poke16_exec_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_rt_far_poke16_exec_sound

/--
info: 'Rust16Formal.X86Decoder.live_sf_f32_sub_prologue_sign_flip_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_sf_f32_sub_prologue_sign_flip_sound

/--
info: 'Rust16Formal.X86Decoder.live_com_reloc_loop_final_iter_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_com_reloc_loop_final_iter_sound

/-- info: 'Rust16Formal.X86Decoder.runBytes8086_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.runBytes8086_add

/--
info: 'Rust16Formal.X86Decoder.live_rt_write_handle_zero_len_guard_exec_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_rt_write_handle_zero_len_guard_exec_sound

/--
info: 'Rust16Formal.X86Decoder.live_mir_idiv16_min_neg1_guard_exec_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_mir_idiv16_min_neg1_guard_exec_sound

/--
info: 'Rust16Formal.X86Decoder.live_mir_idiv16_pos1_guard_exec_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_mir_idiv16_pos1_guard_exec_sound

/-- info: 'Rust16Formal.X86Decoder.live_rt_has_x87_exec_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_rt_has_x87_exec_sound

/-- info: 'Rust16Formal.X86Decoder.live_rt_is_pm32_exec_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_rt_is_pm32_exec_sound

/--
info: 'Rust16Formal.X86Decoder.live_rt_extmem_hooks_pure8086_and_pic_return_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.X86Decoder.live_rt_extmem_hooks_pure8086_and_pic_return_sound

/-- info: 'Rust16Formal.IEEE754.f32Pack_unpack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f32Pack_unpack

/-- info: 'Rust16Formal.IEEE754.f32Sign_pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f32Sign_pack

/-- info: 'Rust16Formal.IEEE754.f32Exp_pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f32Exp_pack

/-- info: 'Rust16Formal.IEEE754.f32Frac_pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f32Frac_pack

/-- info: 'Rust16Formal.IEEE754.f64Pack_unpack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f64Pack_unpack

/-- info: 'Rust16Formal.IEEE754.f64Sign_pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f64Sign_pack

/-- info: 'Rust16Formal.IEEE754.f64Exp_pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f64Exp_pack

/-- info: 'Rust16Formal.IEEE754.f64Frac_pack' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f64Frac_pack

/-- info: 'Rust16Formal.IEEE754.f32_classification_exact_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f32_classification_exact_partition

/-- info: 'Rust16Formal.IEEE754.f64_classification_exact_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f64_classification_exact_partition

/-- info: 'Rust16Formal.IEEE754.f32Classify_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f32Classify_iff

/-- info: 'Rust16Formal.IEEE754.f32Neg_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f32Neg_involutive

/-- info: 'Rust16Formal.IEEE754.f64Neg_involutive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f64Neg_involutive

/-- info: 'Rust16Formal.IEEE754.f32Abs_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f32Abs_idempotent

/-- info: 'Rust16Formal.IEEE754.f32Abs_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f32Abs_neg

/-- info: 'Rust16Formal.IEEE754.f32Sign_neg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f32Sign_neg

/-- info: 'Rust16Formal.IEEE754.f32Sign_abs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f32Sign_abs

/-- info: 'Rust16Formal.IEEE754.f32Copysign_components' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f32Copysign_components

/-- info: 'Rust16Formal.IEEE754.f32Classify_preserved_by_sign_ops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f32Classify_preserved_by_sign_ops

/-- info: 'Rust16Formal.IEEE754.f32Abs_toNat_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f32Abs_toNat_eq

/-- info: 'Rust16Formal.IEEE754.f64Abs_toNat_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f64Abs_toNat_eq

/--
info: 'Rust16Formal.IEEE754.f32_softfloat_magnitude_characterization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f32_softfloat_magnitude_characterization

/--
info: 'Rust16Formal.IEEE754.f64_softfloat_magnitude_characterization' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.f64_softfloat_magnitude_characterization

/-- info: 'Rust16Formal.IEEE754.ieeeCmp32_unordered_iff_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.ieeeCmp32_unordered_iff_nan

/-- info: 'Rust16Formal.IEEE754.ieeeCmp64_unordered_iff_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.ieeeCmp64_unordered_iff_nan

/-- info: 'Rust16Formal.IEEE754.ieeeCmp32_signed_zeros_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.ieeeCmp32_signed_zeros_eq

/-- info: 'Rust16Formal.IEEE754.ieeeCmp64_signed_zeros_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.ieeeCmp64_signed_zeros_eq

/-- info: 'Rust16Formal.IEEE754.ieeeCmp32_refl_iff_not_nan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.ieeeCmp32_refl_iff_not_nan

/-- info: 'Rust16Formal.IEEE754.ieeeCmp32_antisymm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.ieeeCmp32_antisymm

/-- info: 'Rust16Formal.IEEE754.ieeeCmp32_eq_orderKey_cmp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.ieeeCmp32_eq_orderKey_cmp

/-- info: 'Rust16Formal.IEEE754.ieeeCmp32_lt_trans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.ieeeCmp32_lt_trans

/-- info: 'Rust16Formal.IEEE754.ieeeCmp32_neg_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.ieeeCmp32_neg_reverse

/-- info: 'Rust16Formal.IEEE754.saturatingFloatToInt_nan_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.saturatingFloatToInt_nan_zero

/-- info: 'Rust16Formal.IEEE754.saturatingFloatToInt_in_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.saturatingFloatToInt_in_bounds

/-- info: 'Rust16Formal.IEEE754.saturatingFloatToInt_exact_in_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.saturatingFloatToInt_exact_in_range

/-- info: 'Rust16Formal.IEEE754.saturatingFloatToInt_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.saturatingFloatToInt_monotone

/-- info: 'Rust16Formal.IEEE754.normalized_mantissa_product_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.normalized_mantissa_product_bounds

/-- info: 'Rust16Formal.IEEE754.normalizeProductStep_in_binade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.normalizeProductStep_in_binade

/-- info: 'Rust16Formal.IEEE754.stickyShiftRight_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.stickyShiftRight_exact

/-- info: 'Rust16Formal.MIRSemantics.castUnsigned_widen_toNat' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.castUnsigned_widen_toNat

/-- info: 'Rust16Formal.MIRSemantics.castSigned_widen_toInt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.castSigned_widen_toInt

/--
info: 'Rust16Formal.MIRSemantics.castUnsigned_widen_trunc_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.castUnsigned_widen_trunc_roundtrip

/-- info: 'Rust16Formal.MIRSemantics.castSigned_widen_trunc_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.castSigned_widen_trunc_roundtrip

/-- info: 'Rust16Formal.MIRSemantics.castSigned_narrow_eq_castUnsigned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.castSigned_narrow_eq_castUnsigned

/-- info: 'Rust16Formal.MIRSemantics.castUnsigned_widen_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.castUnsigned_widen_compose

/-- info: 'Rust16Formal.MIRSemantics.castSigned_widen_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.castSigned_widen_compose

/-- info: 'Rust16Formal.MIRSemantics.castTrunc_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.castTrunc_compose

/--
info: 'Rust16Formal.MIRSemantics.castSigned_of_msb_false_eq_castUnsigned' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.castSigned_of_msb_false_eq_castUnsigned

/-- info: 'Rust16Formal.MIRSemantics.evalProj_spatial_containment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.evalProj_spatial_containment

/-- info: 'Rust16Formal.MIRSemantics.evalProjChain_spatial_containment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.evalProjChain_spatial_containment

/-- info: 'Rust16Formal.MIRSemantics.evalProjChain_append' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.evalProjChain_append

/-- info: 'Rust16Formal.MIRSemantics.subslice_fromEnd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.subslice_fromEnd_compose

/-- info: 'Rust16Formal.MIRSemantics.evalSwitchCascade_target_valid' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.evalSwitchCascade_target_valid

/-- info: 'Rust16Formal.MIRSemantics.evalSwitchCascade_unique_match' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.evalSwitchCascade_unique_match

/--
info: 'Rust16Formal.MIRSemantics.evalSwitchCascade_otherwise_fallback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.evalSwitchCascade_otherwise_fallback

/-- info: 'Rust16Formal.MIRSemantics.AddrRange.disjoint_not_both' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.AddrRange.disjoint_not_both

/-- info: 'Rust16Formal.MIRSemantics.sret_buffered_call_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.sret_buffered_call_sound

/-- info: 'Rust16Formal.Asm16Encoding.decodeModRMFields_md' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.decodeModRMFields_md

/-- info: 'Rust16Formal.Asm16Encoding.decodeModRMFields_reg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.decodeModRMFields_reg

/-- info: 'Rust16Formal.Asm16Encoding.decodeModRMFields_rm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.decodeModRMFields_rm

/--
info: 'Rust16Formal.Asm16Encoding.decodeModRMFields_encodeModRMByte' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.decodeModRMFields_encodeModRMByte

/--
info: 'Rust16Formal.Asm16Encoding.encodeModRMByte_decodeModRMFields' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.encodeModRMByte_decodeModRMFields

/-- info: 'Rust16Formal.Asm16Encoding.encodeModRMByte_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.encodeModRMByte_injective

/-- info: 'Rust16Formal.Asm16Encoding.BaseIdx16.ofRm_toRm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.BaseIdx16.ofRm_toRm

/-- info: 'Rust16Formal.Asm16Encoding.BaseIdx16.toRm_ofRm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.BaseIdx16.toRm_ofRm

/-- info: 'Rust16Formal.Asm16Encoding.bitVec8_ofNat_uInt8_ofNat' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.bitVec8_ofNat_uInt8_ofNat

/-- info: 'Rust16Formal.Asm16Encoding.popU16_encodeLE16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.popU16_encodeLE16

/--
info: 'Rust16Formal.Asm16Encoding.decodeAddr16Bytes_encodeAddr16Bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.decodeAddr16Bytes_encodeAddr16Bytes

/--
info: 'Rust16Formal.Asm16Encoding.bp_zero_disp_disjoint_from_direct16' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.bp_zero_disp_disjoint_from_direct16

/-- info: 'Rust16Formal.Asm16Encoding.defaultSeg_eq_ss_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.defaultSeg_eq_ss_iff

/-- info: 'Rust16Formal.Asm16Encoding.signExtend8_truncate8_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.signExtend8_truncate8_eq

/-- info: 'Rust16Formal.Asm16Encoding.signExtend8_toInt_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.signExtend8_toInt_bounds

/-- info: 'Rust16Formal.Asm16Encoding.signExtByte16_eq_signExtend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.signExtByte16_eq_signExtend

/-- info: 'Rust16Formal.Asm16Encoding.encodeMachineBpOperand_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.encodeMachineBpOperand_sound

/-- info: 'Rust16Formal.Asm16Encoding.group1_0x83_equiv_0x81_word_alu' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.group1_0x83_equiv_0x81_word_alu

/--
info: 'Rust16Formal.Asm16Encoding.encodeMachineArithmeticWord_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.encodeMachineArithmeticWord_sound

/-- info: 'Rust16Formal.Asm16Encoding.cpuCaps_hierarchy' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.cpuCaps_hierarchy

/-- info: 'Rust16Formal.Asm16Encoding.pure8086_caps_strict_gating' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.pure8086_caps_strict_gating

/-- info: 'Rust16Formal.Asm16Encoding.capsAllows_tier_monotone' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.capsAllows_tier_monotone

/--
info: 'Rust16Formal.Asm16Encoding.pure8086_caps_rejects_all_forbidden_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Asm16Encoding.pure8086_caps_rejects_all_forbidden_bytes

/-- info: 'Rust16Formal.SelfHostAndOracle.runSelfHost_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.SelfHostAndOracle.runSelfHost_append

/-- info: 'Rust16Formal.SelfHostAndOracle.compileExpr_exec_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.SelfHostAndOracle.compileExpr_exec_core

/-- info: 'Rust16Formal.SelfHostAndOracle.compileCallArgs_exec_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.SelfHostAndOracle.compileCallArgs_exec_core

/-- info: 'Rust16Formal.SelfHostAndOracle.evalExprList_length' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.SelfHostAndOracle.evalExprList_length

/-- info: 'Rust16Formal.SelfHostAndOracle.selfhost_compileExpr_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.SelfHostAndOracle.selfhost_compileExpr_sound

/-- info: 'Rust16Formal.SelfHostAndOracle.selfhost_sp_depth_accounting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.SelfHostAndOracle.selfhost_sp_depth_accounting

/-- info: 'Rust16Formal.SelfHostAndOracle.encodeBE64_length' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.SelfHostAndOracle.encodeBE64_length

/-- info: 'Rust16Formal.SelfHostAndOracle.decodeBE64_encodeBE64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.SelfHostAndOracle.decodeBE64_encodeBE64

/-- info: 'Rust16Formal.SelfHostAndOracle.encodeBE64_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.SelfHostAndOracle.encodeBE64_injective

/-- info: 'Rust16Formal.SelfHostAndOracle.sha256PadZeroCount_lt_64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.SelfHostAndOracle.sha256PadZeroCount_lt_64

/--
info: 'Rust16Formal.SelfHostAndOracle.sha256_padded_length_mod_64_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.SelfHostAndOracle.sha256_padded_length_mod_64_zero

/-- info: 'Rust16Formal.SelfHostAndOracle.sha256PadMessage_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.SelfHostAndOracle.sha256PadMessage_injective

/--
info: 'Rust16Formal.SelfHostAndOracle.sha256FeedChunk_preserves_inv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.SelfHostAndOracle.sha256FeedChunk_preserves_inv

/-- info: 'Rust16Formal.SelfHostAndOracle.sha256Ch_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.SelfHostAndOracle.sha256Ch_laws

/-- info: 'Rust16Formal.SelfHostAndOracle.sha256Maj_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.SelfHostAndOracle.sha256Maj_laws

/-- info: 'Rust16Formal.SelfHostAndOracle.runwrap_oracle_protocol_sound' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.SelfHostAndOracle.runwrap_oracle_protocol_sound

/--
info: 'Rust16Formal.SelfHostAndOracle.live_runwrap_post_exec_restore_bytes_verified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.SelfHostAndOracle.live_runwrap_post_exec_restore_bytes_verified

/-- info: 'Rust16Formal.RootCauseFixes.h1_raw_idiv_min_neg1_overflows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.h1_raw_idiv_min_neg1_overflows

/-- info: 'Rust16Formal.RootCauseFixes.h1_idiv_in_range_of_ne_min_neg1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.h1_idiv_in_range_of_ne_min_neg1

/-- info: 'Rust16Formal.RootCauseFixes.h1_guardedSignedDivRem_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.h1_guardedSignedDivRem_sound

/-- info: 'Rust16Formal.RootCauseFixes.h2_unmasked_8086_and_286_mask31_unsound' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.h2_unmasked_8086_and_286_mask31_unsound

/-- info: 'Rust16Formal.RootCauseFixes.h2_mask_pow2_eq_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.h2_mask_pow2_eq_mod

/--
info: 'Rust16Formal.RootCauseFixes.h2_masked_shift_cross_cpu_and_periodic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.h2_masked_shift_cross_cpu_and_periodic

/-- info: 'Rust16Formal.RootCauseFixes.h3_bp_disp16_signed_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.h3_bp_disp16_signed_boundary

/--
info: 'Rust16Formal.RootCauseFixes.h3_full_64k_rel16_wraparound_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.h3_full_64k_rel16_wraparound_sound

/--
info: 'Rust16Formal.RootCauseFixes.a16_checked_fits_sign_ext_i8_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.a16_checked_fits_sign_ext_i8_sound

/-- info: 'Rust16Formal.RootCauseFixes.a16_canonical_8086_prefix_order_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.a16_canonical_8086_prefix_order_sound

/--
info: 'Rust16Formal.RootCauseFixes.h4_peephole_keep_store_zero_ah_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.h4_peephole_keep_store_zero_ah_sound

/--
info: 'Rust16Formal.RootCauseFixes.h4_alias_invalidating_store_forwarding_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.h4_alias_invalidating_store_forwarding_sound

/--
info: 'Rust16Formal.RootCauseFixes.h5_subnormal_and_normal_self_div_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.h5_subnormal_and_normal_self_div_eq_one

/--
info: 'Rust16Formal.RootCauseFixes.h5_underflow_single_sticky_prevents_double_rounding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.h5_underflow_single_sticky_prevents_double_rounding

/-- info: 'Rust16Formal.RootCauseFixes.h5_signed_zero_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.h5_signed_zero_laws

/-- info: 'Rust16Formal.RootCauseFixes.h5_snan_quieting_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.h5_snan_quieting_sound

/--
info: 'Rust16Formal.RootCauseFixes.l1_gc_all_sections_zero_dangling_relocs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.l1_gc_all_sections_zero_dangling_relocs

/--
info: 'Rust16Formal.RootCauseFixes.l2_com_backward_copy_overlap_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.l2_com_backward_copy_overlap_safe

/--
info: 'Rust16Formal.RootCauseFixes.l2_com_initial_dos_stack_headroom_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.l2_com_initial_dos_stack_headroom_sound

/-- info: 'Rust16Formal.RootCauseFixes.l3_int_wrapper_es_bp_clobber_resilient' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.l3_int_wrapper_es_bp_clobber_resilient

/--
info: 'Rust16Formal.RootCauseFixes.l4_d2_guarded_zero_write_never_truncates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.l4_d2_guarded_zero_write_never_truncates

/-- info: 'Rust16Formal.RootCauseFixes.d1_eager_dta_dangles_on_move' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.d1_eager_dta_dangles_on_move

/--
info: 'Rust16Formal.RootCauseFixes.d1_readdir_per_step_dta_bracket_move_and_interleave_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.d1_readdir_per_step_dta_bracket_move_and_interleave_sound

/--
info: 'Rust16Formal.RootCauseFixes.d4_psp_terminator_and_max_args_64_complete' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.d4_psp_terminator_and_max_args_64_complete

/-- info: 'Rust16Formal.RootCauseFixes.d4_near_arena_pow2_guard_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.d4_near_arena_pow2_guard_sound

/--
info: 'Rust16Formal.RootCauseFixes.d3_unabsorbed_remainder_leaks_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.d3_unabsorbed_remainder_leaks_bytes

/--
info: 'Rust16Formal.RootCauseFixes.d3_reallocShrinkAbsorb_exact_byte_conservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.d3_reallocShrinkAbsorb_exact_byte_conservation

/-- info: 'Rust16Formal.RootCauseFixes.d3_zero_orphan_total_recovery_when_all_freed' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.d3_zero_orphan_total_recovery_when_all_freed

/-- info: 'Rust16Formal.RootCauseFixes.dr1_toolchain_fingerprint_prevents_stale_cache' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.dr1_toolchain_fingerprint_prevents_stale_cache

/--
info: 'Rust16Formal.RootCauseFixes.h6_cross_crate_global_asm_weak_strong_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.h6_cross_crate_global_asm_weak_strong_sound

/--
info: 'Rust16Formal.RootCauseFixes.h6_zst_dangling_slice_aligned_nonnull' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.h6_zst_dangling_slice_aligned_nonnull

/-- info: 'Rust16Formal.RootCauseFixes.dr2_concurrent_staging_isolation' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.dr2_concurrent_staging_isolation

/--
info: 'Rust16Formal.RootCauseFixes.dosrs_gap1_firmware_0x3900_partition_disjoint_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.dosrs_gap1_firmware_0x3900_partition_disjoint_sound

/--
info: 'Rust16Formal.RootCauseFixes.dosrs_gap2_split_16k_dgroup_mz_transient_contract_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.dosrs_gap2_split_16k_dgroup_mz_transient_contract_sound

/--
info: 'Rust16Formal.RootCauseFixes.dosrs_gap3_dynamic_edit_heap_and_stack_top_paras_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RootCauseFixes.dosrs_gap3_dynamic_edit_heap_and_stack_top_paras_sound

/--
info: 'Rust16Formal.HybridAndMemSafety.x87_cw_constants_all_masked_and_rne_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.HybridAndMemSafety.x87_cw_constants_all_masked_and_rne_sound

/--
info: 'Rust16Formal.HybridAndMemSafety.x87_nonwait_probe_sound_and_no_false_positive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.HybridAndMemSafety.x87_nonwait_probe_sound_and_no_false_positive

/--
info: 'Rust16Formal.HybridAndMemSafety.x87_fastpath_guarded_fwait_and_ieee_equivalence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.HybridAndMemSafety.x87_fastpath_guarded_fwait_and_ieee_equivalence

/--
info: 'Rust16Formal.HybridAndMemSafety.hybrid_mz_overlay_zero_640k_ram_overhead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.HybridAndMemSafety.hybrid_mz_overlay_zero_640k_ram_overhead

/--
info: 'Rust16Formal.HybridAndMemSafety.hybrid_four_tier_dispatch_complete_and_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.HybridAndMemSafety.hybrid_four_tier_dispatch_complete_and_sound

/--
info: 'Rust16Formal.HybridAndMemSafety.hybrid_dos32_flat_memory_map_disjoint_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.HybridAndMemSafety.hybrid_dos32_flat_memory_map_disjoint_sound

/-- info: 'Rust16Formal.HybridAndMemSafety.hybrid_exit_and_oom_cleanup_restores_dos_clean' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.HybridAndMemSafety.hybrid_exit_and_oom_cleanup_restores_dos_clean

/--
info: 'Rust16Formal.HybridAndMemSafety.never_freeze_640k_os_reserve_ceiling_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.HybridAndMemSafety.never_freeze_640k_os_reserve_ceiling_sound

/--
info: 'Rust16Formal.HybridAndMemSafety.dynamic_live_sp_watermark_and_canary_disjoint_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.HybridAndMemSafety.dynamic_live_sp_watermark_and_canary_disjoint_sound

/--
info: 'Rust16Formal.HybridAndMemSafety.reentrant_zero_alloc_oom_panic_terminates_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.HybridAndMemSafety.reentrant_zero_alloc_oom_panic_terminates_bounded

/--
info: 'Rust16Formal.HybridAndMemSafety.dos16_fpu_isqrt_shift_sub_exact_floor_sqrt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.HybridAndMemSafety.dos16_fpu_isqrt_shift_sub_exact_floor_sqrt

/--
info: 'Rust16Formal.HybridAndMemSafety.dos16_mcb_header_aware_capped_alloc_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.HybridAndMemSafety.dos16_mcb_header_aware_capped_alloc_sound

/--
info: 'Rust16Formal.HybridAndMemSafety.ems_and_xms_safe_ivt_probe_zero_crash_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.HybridAndMemSafety.ems_and_xms_safe_ivt_probe_zero_crash_sound

/--
info: 'Rust16Formal.HybridAndMemSafety.ems_page_chunking_inbounds_and_exact_coverage_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.HybridAndMemSafety.ems_page_chunking_inbounds_and_exact_coverage_sound

/--
info: 'Rust16Formal.HybridAndMemSafety.xms_odd_length_and_offset_staging_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.HybridAndMemSafety.xms_odd_length_and_offset_staging_sound

/--
info: 'Rust16Formal.HybridAndMemSafety.extmem_four_tier_cascade_complete_and_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.HybridAndMemSafety.extmem_four_tier_cascade_complete_and_safe

/--
info: 'Rust16Formal.HybridAndMemSafety.extmem_emergency_handle_registry_zero_leak_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.HybridAndMemSafety.extmem_emergency_handle_registry_zero_leak_sound

/--
info: 'Rust16Formal.HybridAndMemSafety.far_call_regs_abi_preservation_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.HybridAndMemSafety.far_call_regs_abi_preservation_sound

/--
info: 'Rust16Formal.HybridAndMemSafety.dosblock_multiseg_normalized_far_addr_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.HybridAndMemSafety.dosblock_multiseg_normalized_far_addr_sound

/--
info: 'Rust16Formal.Win16AndVxD.ne_sector_shift_alignment_and_disjointness_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Win16AndVxD.ne_sector_shift_alignment_and_disjointness_sound

/--
info: 'Rust16Formal.Win16AndVxD.ne_segment_len_zero_encodes_64k_bijection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Win16AndVxD.ne_segment_len_zero_encodes_64k_bijection

/--
info: 'Rust16Formal.Win16AndVxD.ne_sparse_ordinal_bundle_chunking_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Win16AndVxD.ne_sparse_ordinal_bundle_chunking_sound

/--
info: 'Rust16Formal.Win16AndVxD.ne_resource_id_high_bit_tag_bijection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Win16AndVxD.ne_resource_id_high_bit_tag_bijection

/--
info: 'Rust16Formal.Win16AndVxD.ne_rt_bitmap_14byte_header_strip_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Win16AndVxD.ne_rt_bitmap_14byte_header_strip_sound

/--
info: 'Rust16Formal.Win16AndVxD.le_4k_page_partition_and_bounds_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Win16AndVxD.le_4k_page_partition_and_bounds_sound

/--
info: 'Rust16Formal.Win16AndVxD.le_cross_page_fixup_split_partition_and_idempotent_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Win16AndVxD.le_cross_page_fixup_split_partition_and_idempotent_sound

/--
info: 'Rust16Formal.Win16AndVxD.le_ring0_r386_32_pc32_plt32_reloc_algebra_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Win16AndVxD.le_ring0_r386_32_pc32_plt32_reloc_algebra_sound

/--
info: 'Rust16Formal.Win16AndVxD.win16_far_pascal_retf_and_reentrant_ss_ds_slots_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Win16AndVxD.win16_far_pascal_retf_and_reentrant_ss_ds_slots_sound

/-- info: 'Rust16Formal.Invariants.MachineABIInv_nonvacuous' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.MachineABIInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.MachineABIInv_init' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.MachineABIInv_init

/--
info: 'Rust16Formal.Invariants.MachineABIInv_preserve_relaxedCall_retf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Invariants.MachineABIInv_preserve_relaxedCall_retf

/--
info: 'Rust16Formal.Invariants.MachineABIInv_preserve_atomicCritical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Invariants.MachineABIInv_preserve_atomicCritical

/-- info: 'Rust16Formal.Invariants.MachineABIInv_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.MachineABIInv_safe

/-- info: 'Rust16Formal.Invariants.DGroupMemoryMapInv_nonvacuous' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.DGroupMemoryMapInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.DGroupMemoryMapInv_init' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.DGroupMemoryMapInv_init

/--
info: 'Rust16Formal.Invariants.DGroupMemoryMapInv_preserve_appendSeg' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Invariants.DGroupMemoryMapInv_preserve_appendSeg

/-- info: 'Rust16Formal.Invariants.DGroupMemoryMapInv_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.DGroupMemoryMapInv_safe

/-- info: 'Rust16Formal.Invariants.LinkerClosureInv_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.LinkerClosureInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.LinkerClosureInv_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.LinkerClosureInv_init

/-- info: 'Rust16Formal.Invariants.LinkerClosureInv_preserve_addThunkAndCode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.LinkerClosureInv_preserve_addThunkAndCode

/-- info: 'Rust16Formal.Invariants.LinkerClosureInv_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.LinkerClosureInv_safe

/-- info: 'Rust16Formal.Invariants.FrameLayoutInv_nonvacuous' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.FrameLayoutInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.FrameLayoutInv_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.FrameLayoutInv_init

/-- info: 'Rust16Formal.Invariants.FrameLayoutInv_preserve_pushLocal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.FrameLayoutInv_preserve_pushLocal

/-- info: 'Rust16Formal.Invariants.FrameLayoutInv_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.FrameLayoutInv_safe

/-- info: 'Rust16Formal.Invariants.TypeRepInv_nonvacuous' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.TypeRepInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.TypeRepInv_init' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.TypeRepInv_init

/--
info: 'Rust16Formal.Invariants.TypeRepInv_preserve_boolNeg_and_cycleVariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Invariants.TypeRepInv_preserve_boolNeg_and_cycleVariant

/-- info: 'Rust16Formal.Invariants.TypeRepInv_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.TypeRepInv_safe

/-- info: 'Rust16Formal.Invariants.FreeListHeapInv_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.FreeListHeapInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.FreeListHeapInv_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.FreeListHeapInv_init

/-- info: 'Rust16Formal.Invariants.FreeListHeapInv_preserve_alloc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.FreeListHeapInv_preserve_alloc

/-- info: 'Rust16Formal.Invariants.FreeListHeapInv_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.FreeListHeapInv_safe

/-- info: 'Rust16Formal.Invariants.RestoringDivLoopInv_nonvacuous' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.RestoringDivLoopInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.RestoringDivLoopInv_init' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.RestoringDivLoopInv_init

/-- info: 'Rust16Formal.Invariants.RestoringDivLoopInv_preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.RestoringDivLoopInv_preserve

/-- info: 'Rust16Formal.Invariants.RestoringDivLoopInv_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.RestoringDivLoopInv_safe

/-- info: 'Rust16Formal.Invariants.CarryBorrowChainInv_nonvacuous' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.CarryBorrowChainInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.CarryBorrowChainInv_init' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.CarryBorrowChainInv_init

/-- info: 'Rust16Formal.Invariants.CarryBorrowChainInv_preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.CarryBorrowChainInv_preserve

/-- info: 'Rust16Formal.Invariants.CarryBorrowChainInv_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.CarryBorrowChainInv_safe

/-- info: 'Rust16Formal.Invariants.StickyRNEInv_nonvacuous' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.StickyRNEInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.StickyRNEInv_init' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.StickyRNEInv_init

/-- info: 'Rust16Formal.Invariants.StickyRNEInv_preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.StickyRNEInv_preserve

/-- info: 'Rust16Formal.Invariants.StickyRNEInv_safe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.StickyRNEInv_safe

/-- info: 'Rust16Formal.Invariants.BranchRelaxMonotoneInv_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.BranchRelaxMonotoneInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.BranchRelaxMonotoneInv_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.BranchRelaxMonotoneInv_init

/-- info: 'Rust16Formal.Invariants.BranchRelaxMonotoneInv_preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.BranchRelaxMonotoneInv_preserve

/-- info: 'Rust16Formal.Invariants.BranchRelaxMonotoneInv_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.BranchRelaxMonotoneInv_safe

/-- info: 'Rust16Formal.Invariants.SCCPValuationInv_nonvacuous' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.SCCPValuationInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.SCCPValuationInv_init' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.SCCPValuationInv_init

/-- info: 'Rust16Formal.Invariants.SCCPValuationInv_preserve_assignConst' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.SCCPValuationInv_preserve_assignConst

/-- info: 'Rust16Formal.Invariants.SCCPValuationInv_safe' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.SCCPValuationInv_safe

/-- info: 'Rust16Formal.Invariants.PeepholeTailBoundaryInv_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.PeepholeTailBoundaryInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.PeepholeTailBoundaryInv_init' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.PeepholeTailBoundaryInv_init

/--
info: 'Rust16Formal.Invariants.PeepholeTailBoundaryInv_preserve_shrink' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.Invariants.PeepholeTailBoundaryInv_preserve_shrink

/-- info: 'Rust16Formal.Invariants.PeepholeTailBoundaryInv_safe' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.PeepholeTailBoundaryInv_safe

/-- info: 'Rust16Formal.Invariants.Dos16ResourceInv_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.Dos16ResourceInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.Dos16ResourceInv_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.Dos16ResourceInv_init

/-- info: 'Rust16Formal.Invariants.Dos16ResourceInv_preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.Dos16ResourceInv_preserve

/-- info: 'Rust16Formal.Invariants.Dos16ResourceInv_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.Dos16ResourceInv_safe

/-- info: 'Rust16Formal.Invariants.MirTranslationInv_nonvacuous' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.MirTranslationInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.MirTranslationInv_init' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.MirTranslationInv_init

/-- info: 'Rust16Formal.Invariants.MirTranslationInv_preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.MirTranslationInv_preserve

/-- info: 'Rust16Formal.Invariants.MirTranslationInv_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.MirTranslationInv_safe

/-- info: 'Rust16Formal.Invariants.IEEE754RepInv_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.IEEE754RepInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.IEEE754RepInv_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.IEEE754RepInv_init

/-- info: 'Rust16Formal.Invariants.IEEE754RepInv_preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.IEEE754RepInv_preserve

/-- info: 'Rust16Formal.Invariants.IEEE754RepInv_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.IEEE754RepInv_safe

/-- info: 'Rust16Formal.Invariants.Asm16DecodeInv_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.Asm16DecodeInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.Asm16DecodeInv_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.Asm16DecodeInv_init

/-- info: 'Rust16Formal.Invariants.Asm16DecodeInv_preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.Asm16DecodeInv_preserve

/-- info: 'Rust16Formal.Invariants.Asm16DecodeInv_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.Asm16DecodeInv_safe

/-- info: 'Rust16Formal.Invariants.SelfHostCompilerInv_nonvacuous' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.SelfHostCompilerInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.SelfHostCompilerInv_init' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.SelfHostCompilerInv_init

/-- info: 'Rust16Formal.Invariants.SelfHostCompilerInv_preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.SelfHostCompilerInv_preserve

/-- info: 'Rust16Formal.Invariants.SelfHostCompilerInv_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.SelfHostCompilerInv_safe

/-- info: 'Rust16Formal.Invariants.TestOracleInv_nonvacuous' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.TestOracleInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.TestOracleInv_init' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.TestOracleInv_init

/-- info: 'Rust16Formal.Invariants.TestOracleInv_preserve' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.TestOracleInv_preserve

/-- info: 'Rust16Formal.Invariants.TestOracleInv_safe' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.TestOracleInv_safe

/-- info: 'Rust16Formal.Invariants.CacheDigestInv_nonvacuous' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.CacheDigestInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.CacheDigestInv_init' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.CacheDigestInv_init

/-- info: 'Rust16Formal.Invariants.CacheDigestInv_preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.CacheDigestInv_preserve

/-- info: 'Rust16Formal.Invariants.CacheDigestInv_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.CacheDigestInv_safe

/-- info: 'Rust16Formal.Invariants.HybridDispatchInv_nonvacuous' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.HybridDispatchInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.HybridDispatchInv_init' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.HybridDispatchInv_init

/-- info: 'Rust16Formal.Invariants.HybridDispatchInv_preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.HybridDispatchInv_preserve

/-- info: 'Rust16Formal.Invariants.HybridDispatchInv_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.HybridDispatchInv_safe

/-- info: 'Rust16Formal.Invariants.BoundedMemSafetyInv_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.BoundedMemSafetyInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.BoundedMemSafetyInv_init' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.BoundedMemSafetyInv_init

/-- info: 'Rust16Formal.Invariants.BoundedMemSafetyInv_preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.BoundedMemSafetyInv_preserve

/-- info: 'Rust16Formal.Invariants.BoundedMemSafetyInv_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.BoundedMemSafetyInv_safe

/-- info: 'Rust16Formal.Invariants.ExtMemCascadeInv_nonvacuous' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.ExtMemCascadeInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.ExtMemCascadeInv_init' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.ExtMemCascadeInv_init

/-- info: 'Rust16Formal.Invariants.ExtMemCascadeInv_preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.ExtMemCascadeInv_preserve

/-- info: 'Rust16Formal.Invariants.ExtMemCascadeInv_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.ExtMemCascadeInv_safe

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.zero_path_theadr_basename_and_redacted_location_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.zero_path_theadr_basename_and_redacted_location_sound

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.callee_saved_si_di_bx_reg_promotion_simulation_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.callee_saved_si_di_bx_reg_promotion_simulation_sound

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.stepRegCacheOp_preserves_coherent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.stepRegCacheOp_preserves_coherent

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.intra_block_reg_value_cache_and_invalidation_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.intra_block_reg_value_cache_and_invalidation_sound

/-- info: 'Rust16Formal.RegAllocAndSizeOpt.mir_dead_store_copy_prop_and_jump_thread_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.mir_dead_store_copy_prop_and_jump_thread_sound

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.direct_mem_alu_and_8086_short_encoding_equiv_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.direct_mem_alu_and_8086_short_encoding_equiv_sound

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.i286_leave_push_imm_shift_imm_imul_imm_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.i286_leave_push_imm_shift_imm_imul_imm_sound

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.frameless_leaf_and_tail_call_equiv_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.frameless_leaf_and_tail_call_equiv_sound

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.peephole_branch_inversion_sp_coalesce_and_rel8_shortening_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.peephole_branch_inversion_sp_coalesce_and_rel8_shortening_sound

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.linker_icf_dedup_observational_equiv_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.linker_icf_dedup_observational_equiv_sound

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.zero_path_theadr_idempotent_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.zero_path_theadr_idempotent_sound

/-- info: 'Rust16Formal.RegAllocAndSizeOpt.regalloc_liveness_noninterference_coloring_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.regalloc_liveness_noninterference_coloring_sound

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.regalloc_prologue_epilogue_selective_push_pop_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.regalloc_prologue_epilogue_selective_push_pop_sound

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.single_def_immediate_use_temp_bypass_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.single_def_immediate_use_temp_bypass_sound

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.i286_sar16_arithmetic_shift_imm_equiv_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.i286_sar16_arithmetic_shift_imm_equiv_sound

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.peephole_redundant_store_reload_and_self_mov_elim_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.peephole_redundant_store_reload_and_self_mov_elim_sound

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.peephole_jump_to_next_and_shared_epilogue_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.peephole_jump_to_next_and_shared_epilogue_sound

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.iterative_rel8_branch_shortening_termination_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.iterative_rel8_branch_shortening_termination_sound

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.per_function_gc_and_per_item_rodata_reachability_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.per_function_gc_and_per_item_rodata_reachability_sound

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.safe_icf_fixed_point_termination_and_transitivity_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.safe_icf_fixed_point_termination_and_transitivity_sound

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.ne_same_seg_call_relaxation_5byte_and_ldt_elim_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.ne_same_seg_call_relaxation_5byte_and_ldt_elim_sound

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.binpack_64k_splitted_functions_segment_bound_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.binpack_64k_splitted_functions_segment_bound_sound

/-- info: 'Rust16Formal.Invariants.RegCacheCoherenceInv_nonvacuous' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.RegCacheCoherenceInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.RegCacheCoherenceInv_init' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.RegCacheCoherenceInv_init

/-- info: 'Rust16Formal.Invariants.RegCacheCoherenceInv_preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.RegCacheCoherenceInv_preserve

/-- info: 'Rust16Formal.Invariants.RegCacheCoherenceInv_safe' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.RegCacheCoherenceInv_safe

/-- info: 'Rust16Formal.Invariants.SafeIcfAndPerFnGcInv_nonvacuous' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.SafeIcfAndPerFnGcInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.SafeIcfAndPerFnGcInv_init' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.SafeIcfAndPerFnGcInv_init

/-- info: 'Rust16Formal.Invariants.SafeIcfAndPerFnGcInv_preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.SafeIcfAndPerFnGcInv_preserve

/-- info: 'Rust16Formal.Invariants.SafeIcfAndPerFnGcInv_safe' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.SafeIcfAndPerFnGcInv_safe

/-- info: 'Rust16Formal.Invariants.Win16NeAndLeImageInv_nonvacuous' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.Win16NeAndLeImageInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.Win16NeAndLeImageInv_init' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.Win16NeAndLeImageInv_init

/-- info: 'Rust16Formal.Invariants.Win16NeAndLeImageInv_preserve' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.Win16NeAndLeImageInv_preserve

/-- info: 'Rust16Formal.Invariants.Win16NeAndLeImageInv_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.Win16NeAndLeImageInv_safe

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.host_omf_span_req_align_addend_guard_and_selfref_icf_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.host_omf_span_req_align_addend_guard_and_selfref_icf_sound

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.peephole_p14_through_p20_exact_rules_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.peephole_p14_through_p20_exact_rules_sound

/--
info: 'Rust16Formal.RegAllocAndSizeOpt.native_386_0x66_idiv_guard_membase_and_bxcache_stamp_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.native_386_0x66_idiv_guard_membase_and_bxcache_stamp_sound

/-- info: 'Rust16Formal.InductiveDataflowOpt.optForwardStep_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.optForwardStep_sound

/-- info: 'Rust16Formal.InductiveDataflowOpt.emptyAbsState_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.emptyAbsState_sound

/--
info: 'Rust16Formal.InductiveDataflowOpt.absState_optBlock_sound_by_induction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.absState_optBlock_sound_by_induction

/--
info: 'Rust16Formal.InductiveDataflowOpt.absState_eliminates_redundant_reload_across_arbitrary_distance_N' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.absState_eliminates_redundant_reload_across_arbitrary_distance_N

/--
info: 'Rust16Formal.InductiveDataflowOpt.backward_dead_write_sound_by_induction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.backward_dead_write_sound_by_induction

/--
info: 'Rust16Formal.InductiveDataflowOpt.forward_then_backward_pipeline_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.forward_then_backward_pipeline_sound

/--
info: 'Rust16Formal.InductiveDataflowOpt.i386_edi_esi_32bit_reg_promotion_bisim_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.i386_edi_esi_32bit_reg_promotion_bisim_sound

/--
info: 'Rust16Formal.InductiveDataflowOpt.algebraic_pow2_and_small_const_strength_reduction_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.algebraic_pow2_and_small_const_strength_reduction_sound

/--
info: 'Rust16Formal.InductiveDataflowOpt.prefix_sum_offset_remap_rel8_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.prefix_sum_offset_remap_rel8_sound

/-- info: 'Rust16Formal.InductiveDataflowOpt.decode_insn_len_286_386_prefix_and_0f_escape_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.decode_insn_len_286_386_prefix_and_0f_escape_sound

/-- info: 'Rust16Formal.Invariants.AbsStateDataflowInv_nonvacuous' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.AbsStateDataflowInv_nonvacuous

/-- info: 'Rust16Formal.Invariants.AbsStateDataflowInv_init' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.AbsStateDataflowInv_init

/-- info: 'Rust16Formal.Invariants.AbsStateDataflowInv_preserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.AbsStateDataflowInv_preserve

/-- info: 'Rust16Formal.Invariants.AbsStateDataflowInv_safe' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.AbsStateDataflowInv_safe

/-- info: 'Rust16Formal.Invariants.PrefixRemapRel8Inv_nonvacuous' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.PrefixRemapRel8Inv_nonvacuous

/-- info: 'Rust16Formal.Invariants.PrefixRemapRel8Inv_init' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.PrefixRemapRel8Inv_init

/-- info: 'Rust16Formal.Invariants.PrefixRemapRel8Inv_preserve' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.PrefixRemapRel8Inv_preserve

/-- info: 'Rust16Formal.Invariants.PrefixRemapRel8Inv_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Invariants.PrefixRemapRel8Inv_safe

/--
info: 'Rust16Formal.InductiveDataflowOpt.absState_overlap_slot_invalidation_and_mmio_guard_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.absState_overlap_slot_invalidation_and_mmio_guard_sound

/--
info: 'Rust16Formal.InductiveDataflowOpt.hot_cold_bb_trace_permutation_and_386_0f8x_shortening_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.hot_cold_bb_trace_permutation_and_386_0f8x_shortening_sound

/-- info: 'Rust16Formal.Storage.gen_pass_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Storage.gen_pass_exact

/-- info: 'Rust16Formal.Storage.gen_pass_monotone' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.gen_pass_monotone

/-- info: 'Rust16Formal.Storage.shared_write' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.shared_write

/-- info: 'Rust16Formal.Storage.shared_trace' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.shared_trace

/-- info: 'Rust16Formal.Storage.prune_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.prune_trace

/-- info: 'Rust16Formal.Storage.prune_same_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.prune_same_input

/-- info: 'Rust16Formal.MultiLimbAndFloat.div32_word_cascade' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.div32_word_cascade

/-- info: 'Rust16Formal.MultiLimbAndFloat.div32_prefix_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.div32_prefix_loop

/-- info: 'Rust16Formal.MultiLimbAndFloat.wide_shift_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.wide_shift_split

/-- info: 'Rust16Formal.MultiLimbAndFloat.wide_shift_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.wide_shift_budget

/-- info: 'Rust16Formal.MultiLimbAndFloat.wide_shift_copy_range' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.wide_shift_copy_range

/-- info: 'Rust16Formal.ABIAndOptimizations.mul_plan_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.mul_plan_factor

/-- info: 'Rust16Formal.ABIAndOptimizations.mul_plan_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.mul_plan_lower_bound

/-- info: 'Rust16Formal.ABIAndOptimizations.mul_plan_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.mul_plan_optimal

/-- info: 'Rust16Formal.ABIAndOptimizations.mul_budget_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.mul_budget_bounds

/-- info: 'Rust16Formal.ABIAndOptimizations.product_two_limb_mod' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.product_two_limb_mod

/-- info: 'Rust16Formal.ABIAndOptimizations.product_unit_low_limb' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.product_unit_low_limb

/-- info: 'Rust16Formal.MIRSemantics.forwarder_path_constant' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.forwarder_path_constant

/-- info: 'Rust16Formal.MIRSemantics.forwarder_reaches_header' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.forwarder_reaches_header

/-- info: 'Rust16Formal.MIRSemantics.forwarder_exit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.forwarder_exit_iff

/-- info: 'Rust16Formal.MIRSemantics.forwarder_no_exit_iff_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.forwarder_no_exit_iff_loop

/-- info: 'Rust16Formal.MIRSemantics.demand_is_least_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.demand_is_least_closure

/-- info: 'Rust16Formal.MIRSemantics.demand_coalesce_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MIRSemantics.demand_coalesce_counts

/-- info: 'Rust16Formal.Storage.slot_peak_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.slot_peak_lower_bound

/-- info: 'Rust16Formal.Storage.slot_reuse_envelopes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.slot_reuse_envelopes

/-- info: 'Rust16Formal.Storage.slot_frontier_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.slot_frontier_step

/-- info: 'Rust16Formal.Storage.slot_envelope_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.slot_envelope_separation

/-- info: 'Rust16Formal.Storage.slot_certified_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.slot_certified_optimal

/-- info: 'Rust16Formal.Storage.bp_prepend_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.bp_prepend_max

/-- info: 'Rust16Formal.Storage.bp_prefix_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.bp_prefix_bound

/-- info: 'Rust16Formal.Storage.bp_window_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.bp_window_optimal

/-- info: 'Rust16Formal.Storage.bp_disp8_all_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.bp_disp8_all_bytes

/-- info: 'Rust16Formal.Storage.bp_scratch_unchanged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.bp_scratch_unchanged

/-- info: 'Rust16Formal.Storage.bp_weight_fits_u64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.bp_weight_fits_u64

/-- info: 'Rust16Formal.Storage.register_schedule_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.register_schedule_bound

/-- info: 'Rust16Formal.Storage.register_schedule_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.register_schedule_optimal

/-- info: 'Rust16Formal.Storage.register_pareto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.register_pareto

/-- info: 'Rust16Formal.Storage.pair_forced_skip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.pair_forced_skip

/-- info: 'Rust16Formal.Storage.pair_free_history' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.pair_free_history

/-- info: 'Rust16Formal.Storage.release_preserved' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.release_preserved

/-- info: 'Rust16Formal.Storage.pair_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.pair_upper_bound

/-- info: 'Rust16Formal.Storage.pair_plan_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.pair_plan_optimal

/-- info: 'Rust16Formal.Storage.release_iff_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.release_iff_disjoint

/-- info: 'Rust16Formal.Storage.pair_free_di' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.pair_free_di

/-- info: 'Rust16Formal.Storage.pair_free_si' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.pair_free_si

/-- info: 'Rust16Formal.ABIAndOptimizations.scale_adds_correct' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.scale_adds_correct

/-- info: 'Rust16Formal.ABIAndOptimizations.register_scaled_address' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.register_scaled_address

/-- info: 'Rust16Formal.ABIAndOptimizations.frame_scaled_address' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.frame_scaled_address

/-- info: 'Rust16Formal.ABIAndOptimizations.indexed_store_preserves_other_segment' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.indexed_store_preserves_other_segment

/-- info: 'Rust16Formal.Storage.call_live_widths' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.call_live_widths

/-- info: 'Rust16Formal.Storage.scratch_index_word' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.scratch_index_word

/-- info: 'Rust16Formal.Storage.index_wide_needs_both' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.index_wide_needs_both

/-- info: 'Rust16Formal.Storage.saved_stack_cost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.Storage.saved_stack_cost

/-- info: 'Rust16Formal.RegAllocAndSizeOpt.placement_permutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.placement_permutation

/-- info: 'Rust16Formal.RegAllocAndSizeOpt.checked_segment_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.checked_segment_disjoint

/-- info: 'Rust16Formal.RegAllocAndSizeOpt.placement_renumber_cost' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.placement_renumber_cost

/-- info: 'Rust16Formal.RegAllocAndSizeOpt.placement_cost_decreases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.placement_cost_decreases

/-- info: 'Rust16Formal.RegAllocAndSizeOpt.exchange_site' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.exchange_site

/-- info: 'Rust16Formal.RegAllocAndSizeOpt.exchange_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.exchange_delta

/-- info: 'Rust16Formal.RegAllocAndSizeOpt.exchange_improves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.exchange_improves

/-- info: 'Rust16Formal.RegAllocAndSizeOpt.exchange_capacity_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.exchange_capacity_window

/-- info: 'Rust16Formal.RegAllocAndSizeOpt.exchange_positive_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.exchange_positive_direction

/-- info: 'Rust16Formal.RegAllocAndSizeOpt.exchange_potential_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.RegAllocAndSizeOpt.exchange_potential_bound

/-- info: 'Rust16Formal.Relaxation.span_widening' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.span_widening

/-- info: 'Rust16Formal.Relaxation.short_fit_downward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.short_fit_downward

/-- info: 'Rust16Formal.Relaxation.pass_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.pass_monotone

/-- info: 'Rust16Formal.Relaxation.stepRelax_monotone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.stepRelax_monotone

/-- info: 'Rust16Formal.Relaxation.iteration_below_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.iteration_below_fixed

/-- info: 'Rust16Formal.Relaxation.least_feasible_layout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.least_feasible_layout

/-- info: 'Rust16Formal.Relaxation.prefix_cost_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.prefix_cost_optimal

/-- info: 'Rust16Formal.Relaxation.fixed_iff_displacements_fit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.fixed_iff_displacements_fit

/-- info: 'Rust16Formal.Relaxation.trace_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.trace_sandwich

/-- info: 'Rust16Formal.Relaxation.forced_trace_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.forced_trace_unique

/-- info: 'Rust16Formal.Relaxation.minimum_valid_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.minimum_valid_bytes

/-- info: 'Rust16Formal.Relaxation.elisions_legal' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.elisions_legal

/-- info: 'Rust16Formal.Relaxation.dropped_prefix_monotone' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.dropped_prefix_monotone

/-- info: 'Rust16Formal.Relaxation.elisions_maximal' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.elisions_maximal

/-- info: 'Rust16Formal.Relaxation.elision_has_empty_span' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.elision_has_empty_span

/-- info: 'Rust16Formal.Relaxation.branch_over_jump_inversion' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.branch_over_jump_inversion

/-- info: 'Rust16Formal.Relaxation.rel8_crossing_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.rel8_crossing_bound

/-- info: 'Rust16Formal.Relaxation.queued_slack_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.queued_slack_update

/-- info: 'Rust16Formal.Relaxation.empty_span_requires_elision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.empty_span_requires_elision

/-- info: 'Rust16Formal.Relaxation.short_encoding_lands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.Relaxation.short_encoding_lands

/-- info: 'Rust16Formal.ABIAndOptimizations.address_dot_add' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.address_dot_add

/-- info: 'Rust16Formal.ABIAndOptimizations.address_dot_scale' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.address_dot_scale

/-- info: 'Rust16Formal.ABIAndOptimizations.address_affine_normalize' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.address_affine_normalize

/-- info: 'Rust16Formal.ABIAndOptimizations.address_affine_equal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.address_affine_equal

/-- info: 'Rust16Formal.ABIAndOptimizations.address_imul_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.address_imul_low

/-- info: 'Rust16Formal.ABIAndOptimizations.address_power_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.address_power_shift

/-- info: 'Rust16Formal.ABIAndOptimizations.folded_slice_suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.folded_slice_suffix

/-- info: 'Rust16Formal.ABIAndOptimizations.private_word_twice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.private_word_twice

/-- info: 'Rust16Formal.InductiveDataflowOpt.index_exit_preserves_successor' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.index_exit_preserves_successor

/-- info: 'Rust16Formal.InductiveDataflowOpt.index_exit_preserves_fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.index_exit_preserves_fixed

/-- info: 'Rust16Formal.InductiveDataflowOpt.index_exit_projection_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.index_exit_projection_sound

/-- info: 'Rust16Formal.InductiveDataflowOpt.index_exit_continuation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.index_exit_continuation

/-- info: 'Rust16Formal.InductiveDataflowOpt.folded_alu_commutes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.folded_alu_commutes

/-- info: 'Rust16Formal.InductiveDataflowOpt.folded_alu_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.folded_alu_load

/-- info: 'Rust16Formal.InductiveDataflowOpt.folded_alu_strict_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.folded_alu_strict_size

/-- info: 'Rust16Formal.MultiLimbAndFloat.word_divide_fits_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.word_divide_fits_iff

/-- info: 'Rust16Formal.MultiLimbAndFloat.divide_words_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.divide_words_correct

/-- info: 'Rust16Formal.MultiLimbAndFloat.divide_words_each_step_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.divide_words_each_step_safe

/-- info: 'Rust16Formal.MultiLimbAndFloat.wide_prefix_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.wide_prefix_bounds

/-- info: 'Rust16Formal.MultiLimbAndFloat.wide_prefix_restoring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.wide_prefix_restoring

/-- info: 'Rust16Formal.MultiLimbAndFloat.wide_remainder_has_room' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.wide_remainder_has_room

/-- info: 'Rust16Formal.MultiLimbAndFloat.wide_iteration_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.wide_iteration_bound

/-- info: 'Rust16Formal.MultiLimbAndFloat.wide_scan_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.wide_scan_lower_bound

/-- info: 'Rust16Formal.MultiLimbAndFloat.wide_pack_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.wide_pack_step

/-- info: 'Rust16Formal.MultiLimbAndFloat.wide_packed_recurrence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.wide_packed_recurrence

/-- info: 'Rust16Formal.MultiLimbAndFloat.wide_packed_divmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.wide_packed_divmod

/-- info: 'Rust16Formal.MultiLimbAndFloat.wide_abs_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.wide_abs_zero

/-- info: 'Rust16Formal.MultiLimbAndFloat.wide_signed_result' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.wide_signed_result

/-- info: 'Rust16Formal.MultiLimbAndFloat.wide_each_iteration_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.wide_each_iteration_safe

/-- info: 'Rust16Formal.MultiLimbAndFloat.wide_packed_safe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.wide_packed_safe

/-- info: 'Rust16Formal.MultiLimbAndFloat.word_product_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.word_product_fits

/-- info: 'Rust16Formal.MultiLimbAndFloat.multiply_words_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.multiply_words_correct

/-- info: 'Rust16Formal.MultiLimbAndFloat.multiply_words_mod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.multiply_words_mod

/-- info: 'Rust16Formal.MultiLimbAndFloat.wide_scaled_product' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.wide_scaled_product

/-- info: 'Rust16Formal.MultiLimbAndFloat.wide_scaled_divmod' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.wide_scaled_divmod

/-- info: 'Rust16Formal.MultiLimbAndFloat.wide_scaled_result_bounds' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.wide_scaled_result_bounds

/-- info: 'Rust16Formal.MultiLimbAndFloat.wide_power_of_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.wide_power_of_two

/-- info: 'Rust16Formal.MultiLimbAndFloat.wide_signed_units' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.wide_signed_units

/-- info: 'Rust16Formal.MultiLimbAndFloat.wide_power_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.wide_power_mask

/-- info: 'Rust16Formal.InductiveDataflowOpt.sparse_step_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.sparse_step_exact

/-- info: 'Rust16Formal.InductiveDataflowOpt.sparse_trace_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.sparse_trace_exact

/-- info: 'Rust16Formal.InductiveDataflowOpt.sparse_order_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.sparse_order_independent

/-- info: 'Rust16Formal.InductiveDataflowOpt.sparse_unique_locals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.sparse_unique_locals

/-- info: 'Rust16Formal.InductiveDataflowOpt.sparse_changed_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.sparse_changed_iff

/-- info: 'Rust16Formal.InductiveDataflowOpt.sparse_revisit_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.sparse_revisit_bound

/-- info: 'Rust16Formal.InductiveDataflowOpt.sparse_conflict_retracts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.sparse_conflict_retracts

/-- info: 'Rust16Formal.InductiveDataflowOpt.sparse_selection_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.sparse_selection_correct

/-- info: 'Rust16Formal.InductiveDataflowOpt.region_cut_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.region_cut_iff

/-- info: 'Rust16Formal.InductiveDataflowOpt.region_path_closed' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.region_path_closed

/-- info: 'Rust16Formal.InductiveDataflowOpt.region_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.region_singleton

/-- info: 'Rust16Formal.InductiveDataflowOpt.region_least_closure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.region_least_closure

/-- info: 'Rust16Formal.InductiveDataflowOpt.region_exact_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.region_exact_partition

/-- info: 'Rust16Formal.InductiveDataflowOpt.region_release_safe' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.region_release_safe

/-- info: 'Rust16Formal.InductiveDataflowOpt.stream_fact_meet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.stream_fact_meet

/-- info: 'Rust16Formal.InductiveDataflowOpt.stream_chain_meet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.stream_chain_meet

/-- info: 'Rust16Formal.InductiveDataflowOpt.stream_rank_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.stream_rank_bound

/-- info: 'Rust16Formal.InductiveDataflowOpt.flow_every_visit' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.flow_every_visit

/-- info: 'Rust16Formal.InductiveDataflowOpt.flow_all_concrete_edges' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.flow_all_concrete_edges

/-- info: 'Rust16Formal.InductiveDataflowOpt.flow_selected_correct' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.flow_selected_correct

/-- info: 'Rust16Formal.InductiveDataflowOpt.bounds_logic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.bounds_logic

/-- info: 'Rust16Formal.InductiveDataflowOpt.bounds_and' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.bounds_and

/-- info: 'Rust16Formal.InductiveDataflowOpt.bounds_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.bounds_or

/-- info: 'Rust16Formal.InductiveDataflowOpt.bounds_xor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.bounds_xor

/-- info: 'Rust16Formal.InductiveDataflowOpt.bounds_arithmetic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.bounds_arithmetic

/-- info: 'Rust16Formal.InductiveDataflowOpt.bounds_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.bounds_div

/-- info: 'Rust16Formal.InductiveDataflowOpt.bounds_rem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.bounds_rem

/-- info: 'Rust16Formal.InductiveDataflowOpt.bounds_shift_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.bounds_shift_right

/-- info: 'Rust16Formal.InductiveDataflowOpt.bounds_shift_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.bounds_shift_left

/-- info: 'Rust16Formal.InductiveDataflowOpt.bounds_project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.bounds_project

/-- info: 'Rust16Formal.InductiveDataflowOpt.bounds_store' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.bounds_store

/-- info: 'Rust16Formal.InductiveDataflowOpt.bounds_safe_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.bounds_safe_index

/-- info: 'Rust16Formal.InductiveDataflowOpt.bounds_required_index' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.bounds_required_index

/-- info: 'Rust16Formal.InductiveDataflowOpt.bounds_recheck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.bounds_recheck

/-- info: 'Rust16Formal.InductiveDataflowOpt.bounds_trace' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.InductiveDataflowOpt.bounds_trace

/-- info: 'Rust16Formal.MultiLimbAndFloat.narrow_prefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.narrow_prefix

/-- info: 'Rust16Formal.MultiLimbAndFloat.narrow_div_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.narrow_div_fits

/-- info: 'Rust16Formal.MultiLimbAndFloat.narrow_div_correct' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.narrow_div_correct

/-- info: 'Rust16Formal.MultiLimbAndFloat.narrow_div_each_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.narrow_div_each_step

/-- info: 'Rust16Formal.MultiLimbAndFloat.narrow_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.narrow_minimal

/-- info: 'Rust16Formal.MultiLimbAndFloat.narrow_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.narrow_identity

/-- info: 'Rust16Formal.MultiLimbAndFloat.narrow_mul_fits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.narrow_mul_fits

/-- info: 'Rust16Formal.MultiLimbAndFloat.narrow_mul_correct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.narrow_mul_correct

/-- info: 'Rust16Formal.MultiLimbAndFloat.narrow_mul_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.narrow_mul_width

/-- info: 'Rust16Formal.MultiLimbAndFloat.narrow_top_digit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.narrow_top_digit

/-- info: 'Rust16Formal.MultiLimbAndFloat.narrow_checked_edge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.narrow_checked_edge

/-- info: 'Rust16Formal.MultiLimbAndFloat.narrow_indexed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.narrow_indexed

/-- info: 'Rust16Formal.MultiLimbAndFloat.narrow_word_embed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.narrow_word_embed

/-- info: 'Rust16Formal.MultiLimbAndFloat.narrow_positive_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.narrow_positive_sign

/-- info: 'Rust16Formal.MultiLimbAndFloat.narrow_return_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.narrow_return_pair

/-- info: 'Rust16Formal.MultiLimbAndFloat.transfer_forward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.transfer_forward

/-- info: 'Rust16Formal.MultiLimbAndFloat.transfer_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.transfer_backward

/-- info: 'Rust16Formal.MultiLimbAndFloat.transfer_snapshot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.transfer_snapshot

/-- info: 'Rust16Formal.MultiLimbAndFloat.transfer_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.transfer_tail

/-- info: 'Rust16Formal.MultiLimbAndFloat.transfer_minimal_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.transfer_minimal_reads

/-- info: 'Rust16Formal.MultiLimbAndFloat.transfer_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.transfer_low

/-- info: 'Rust16Formal.MultiLimbAndFloat.transfer_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.transfer_extend

/-- info: 'Rust16Formal.MultiLimbAndFloat.transfer_high_lane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.transfer_high_lane

/-- info: 'Rust16Formal.MultiLimbAndFloat.transfer_zero_fill' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.transfer_zero_fill

/-- info: 'Rust16Formal.MultiLimbAndFloat.transfer_invert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.transfer_invert

/-- info: 'Rust16Formal.MultiLimbAndFloat.transfer_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.transfer_flip

/-- info: 'Rust16Formal.MultiLimbAndFloat.transfer_negate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.transfer_negate

/-- info: 'Rust16Formal.MultiLimbAndFloat.result_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.result_inputs

/-- info: 'Rust16Formal.MultiLimbAndFloat.result_scalar' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.result_scalar

/-- info: 'Rust16Formal.MultiLimbAndFloat.result_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.result_prefix

/-- info: 'Rust16Formal.MultiLimbAndFloat.result_buffer_refinement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.result_buffer_refinement

/-- info: 'Rust16Formal.MultiLimbAndFloat.result_not_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.result_not_sum

/-- info: 'Rust16Formal.MultiLimbAndFloat.result_adc_negation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.result_adc_negation

/-- info: 'Rust16Formal.MultiLimbAndFloat.result_minimal_stores' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.result_minimal_stores

/-- info: 'Rust16Formal.MultiLimbAndFloat.result_one_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.result_one_input

/-- info: 'Rust16Formal.MultiLimbAndFloat.result_word_loop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.result_word_loop

/-- info: 'Rust16Formal.MultiLimbAndFloat.cmp_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.cmp_rank

/-- info: 'Rust16Formal.MultiLimbAndFloat.cmp_signed_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.cmp_signed_order

/-- info: 'Rust16Formal.MultiLimbAndFloat.cmp_signed_low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.cmp_signed_low

/-- info: 'Rust16Formal.MultiLimbAndFloat.cmp_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.cmp_cut

/-- info: 'Rust16Formal.MultiLimbAndFloat.cmp_cut_minimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.cmp_cut_minimal

/-- info: 'Rust16Formal.MultiLimbAndFloat.cmp_rank_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.cmp_rank_succ

/-- info: 'Rust16Formal.MultiLimbAndFloat.cmp_rank_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.cmp_rank_unit

/-- info: 'Rust16Formal.MultiLimbAndFloat.cmp_lex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.cmp_lex

/-- info: 'Rust16Formal.MultiLimbAndFloat.cmp_borrow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.cmp_borrow

/-- info: 'Rust16Formal.MultiLimbAndFloat.cmp_signed_flags' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.cmp_signed_flags

/-- info: 'Rust16Formal.MultiLimbAndFloat.cmp_first_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.cmp_first_difference

/-- info: 'Rust16Formal.MultiLimbAndFloat.cmp_or_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.cmp_or_zero

/-- info: 'Rust16Formal.MultiLimbAndFloat.cmp_order_reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.cmp_order_reverse

/-- info: 'Rust16Formal.MultiLimbAndFloat.cmp_fused_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.cmp_fused_top

/-- info: 'Rust16Formal.MultiLimbAndFloat.cmp_fused_unequal' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.cmp_fused_unequal

/-- info: 'Rust16Formal.MultiLimbAndFloat.cmp_fused_scan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.cmp_fused_scan

/-- info: 'Rust16Formal.MultiLimbAndFloat.cmp_fused_signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.cmp_fused_signed

/-- info: 'Rust16Formal.MultiLimbAndFloat.cmp_fused_conditions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.cmp_fused_conditions

/-- info: 'Rust16Formal.MultiLimbAndFloat.cmp_fused_prefix_sign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.cmp_fused_prefix_sign

/-- info: 'Rust16Formal.MultiLimbAndFloat.cmp_fused_edges' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.cmp_fused_edges

/-- info: 'Rust16Formal.MultiLimbAndFloat.cmp_fused_stop_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.cmp_fused_stop_iff

/-- info: 'Rust16Formal.MultiLimbAndFloat.cmp_fused_swapped' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.MultiLimbAndFloat.cmp_fused_swapped

/-- info: 'Rust16Formal.LinkerAndOMF.pack_align_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.pack_align_mono

/-- info: 'Rust16Formal.LinkerAndOMF.pack_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.pack_mono

/-- info: 'Rust16Formal.LinkerAndOMF.pack_append' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.pack_append

/-- info: 'Rust16Formal.LinkerAndOMF.pack_perm_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.pack_perm_sum

/-- info: 'Rust16Formal.LinkerAndOMF.pack_align_translate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.pack_align_translate

/-- info: 'Rust16Formal.LinkerAndOMF.pack_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.pack_lower_bound

/-- info: 'Rust16Formal.LinkerAndOMF.pack_optimal_at_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.pack_optimal_at_bound

/-- info: 'Rust16Formal.LinkerAndOMF.pack_decompose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.pack_decompose

/-- info: 'Rust16Formal.LinkerAndOMF.pack_gap_residue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.pack_gap_residue

/-- info: 'Rust16Formal.LinkerAndOMF.pack_key_padding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.pack_key_padding

/-- info: 'Rust16Formal.LinkerAndOMF.pack_key_exchange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.pack_key_exchange

/-- info: 'Rust16Formal.LinkerAndOMF.pack_mixed_predecessor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.pack_mixed_predecessor

/-- info: 'Rust16Formal.LinkerAndOMF.pack_table_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.pack_table_lower

/-- info: 'Rust16Formal.LinkerAndOMF.pack_table_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.pack_table_witness

/-- info: 'Rust16Formal.LinkerAndOMF.pack_table_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.pack_table_optimal

/-- info: 'Rust16Formal.LinkerAndOMF.pack_checked_improvement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.pack_checked_improvement

/-- info: 'Rust16Formal.LinkerAndOMF.pack_greedy_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.pack_greedy_gap

/-- info: 'Rust16Formal.LinkerAndOMF.pack_successor_carry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.LinkerAndOMF.pack_successor_carry

/-- info: 'Rust16Formal.ABIAndOptimizations.arg_stack' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.arg_stack

/-- info: 'Rust16Formal.ABIAndOptimizations.arg_balanced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.arg_balanced

/-- info: 'Rust16Formal.ABIAndOptimizations.arg_push_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.arg_push_count

/-- info: 'Rust16Formal.ABIAndOptimizations.arg_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.arg_disjoint

/-- info: 'Rust16Formal.ABIAndOptimizations.arg_dword' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.arg_dword

/-- info: 'Rust16Formal.ABIAndOptimizations.arg_byte_update' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.arg_byte_update

/-- info: 'Rust16Formal.ABIAndOptimizations.arg_adjacent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.arg_adjacent

/-- info: 'Rust16Formal.ABIAndOptimizations.arg_push_short' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.arg_push_short

/-- info: 'Rust16Formal.ABIAndOptimizations.arg_fee_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.arg_fee_mono

/-- info: 'Rust16Formal.ABIAndOptimizations.arg_last_fee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.arg_last_fee

/-- info: 'Rust16Formal.ABIAndOptimizations.arg_greedy_attained' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.arg_greedy_attained

/-- info: 'Rust16Formal.ABIAndOptimizations.arg_greedy_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.arg_greedy_lower

/-- info: 'Rust16Formal.ABIAndOptimizations.arg_frame_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.arg_frame_optimal

/-- info: 'Rust16Formal.ABIAndOptimizations.arg_plan_lower' does not depend on any axioms -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.arg_plan_lower

/-- info: 'Rust16Formal.ABIAndOptimizations.arg_plan_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.arg_plan_minimum

/-- info: 'Rust16Formal.ABIAndOptimizations.arg_plan_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.arg_plan_bounds

/-- info: 'Rust16Formal.ABIAndOptimizations.arg_plan_lex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.arg_plan_lex

/-- info: 'Rust16Formal.ABIAndOptimizations.arg_plan_additive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.ABIAndOptimizations.arg_plan_additive

/-- info: 'Rust16Formal.IEEE754.pred_binary32_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.pred_binary32_raw

/-- info: 'Rust16Formal.IEEE754.pred_binary64_raw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.pred_binary64_raw

/-- info: 'Rust16Formal.IEEE754.pred_key_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.pred_key_exact

/-- info: 'Rust16Formal.IEEE754.pred_binary32_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.pred_binary32_model

/-- info: 'Rust16Formal.IEEE754.pred_binary64_model' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.pred_binary64_model

/-- info: 'Rust16Formal.IEEE754.pred_cut_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.pred_cut_exact

/-- info: 'Rust16Formal.IEEE754.pred_eq_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.pred_eq_exact

/-- info: 'Rust16Formal.IEEE754.pred_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.pred_self

/-- info: 'Rust16Formal.IEEE754.pred_collapse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.pred_collapse

/-- info: 'Rust16Formal.IEEE754.pred_ordered_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.pred_ordered_cut

/-- info: 'Rust16Formal.IEEE754.pred_binary32_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.pred_binary32_all

/-- info: 'Rust16Formal.IEEE754.pred_binary64_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.pred_binary64_all

/-- info: 'Rust16Formal.IEEE754.pred_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.pred_window

/-- info: 'Rust16Formal.IEEE754.pred_sbb_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.pred_sbb_prefix

/-- info: 'Rust16Formal.IEEE754.pred_sub_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.pred_sub_prefix

/-- info: 'Rust16Formal.IEEE754.pred_split_exits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.pred_split_exits

/-- info: 'Rust16Formal.IEEE754.pred_sign_mask' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.pred_sign_mask

/-- info: 'Rust16Formal.IEEE754.pred_shift16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.pred_shift16

/-- info: 'Rust16Formal.IEEE754.pred_shift32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Rust16Formal.IEEE754.pred_shift32

end Rust16Formal.AxiomAudit
