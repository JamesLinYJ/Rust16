import Rust16Formal.ISA8086
import Rust16Formal.X86Decoder

/-!
# 16-Bit x86 ModRM Encoding Bijection, `0x83`/`0x81` ALU Equivalence & `CpuCaps` Gating (`G4`)

Mechanizes the machine-encoding invariants of `backend/src/asm16.rs`, `src/machine.rs`,
and `backend/src/mir.rs`:

1. **ModRM Bit-Field Bijection**:
   `encodeModRMByte (md : BitVec 2) (reg rm : BitVec 3) : BitVec 8` and `decodeModRMFields`
   form an exact two-sided bijection on all 256 byte values.
2. **All 8 16-Bit Effective-Address Modes & Prefix-Free Operand Stream Bijection**:
   Formalizes all 8 architectural 16-bit addressing bases (`[BX+SI]`, `[BX+DI]`, `[BP+SI]`,
   `[BP+DI]`, `[SI]`, `[DI]`, `[BP]`, `[BX]`), default `SS` vs `DS` segment selection,
   the `[disp16]` (`mod=00, rm=110`) vs `[BP+0]` (`mod=01, rm=110, disp8=0`) non-aliasing law,
   prefix-free `encodeAddr16Bytes` / `decodeAddr16Bytes` round-trip soundness, and
   `Segment::bp_operand` (`src/machine.rs`) effective-address soundness.
3. **`0x83` Sign-Extended `imm8` vs `0x81` `imm16` Group-1 Word-ALU + Flags Equivalence**:
   Proves `(imm16.truncate 8).signExtend 16 = imm16` iff `-128 ≤ imm16.toInt ≤ 127`, bridges
   `X86Decoder.signExtByte16` to `BitVec.signExtend 16`, and proves exact 16-bit result and
   `(CF, OF, ZF, SF)` flag equivalence across all 8 Group-1 operations (`ADD, OR, ADC, SBB,
   AND, SUB, XOR, CMP`) for `Segment::arithmetic_word` (`src/machine.rs`).
4. **CPU Feature-Tier Gating (`CpuCaps` in `backend/src/asm16.rs`)**:
   Proves `8086 ⊂ 186 ⊂ 286 ⊂ 386` monotonic tier inclusion and exact rejection of all
   186+/286+/386+ forms under pure-8086 capabilities.
-/

namespace Rust16Formal.Asm16Encoding

open Rust16Formal.ISA8086
open Rust16Formal.X86Decoder

-- ============================================================================
-- Section 1: ModRM Byte Bit-Level Bijection
-- ============================================================================

/-- Pack `(md : 2 bits, reg : 3 bits, rm : 3 bits)` into an x86 ModRM byte `(md << 6) | (reg << 3) | rm`. -/
def encodeModRMByte (md : BitVec 2) (reg rm : BitVec 3) : BitVec 8 :=
  (md.zeroExtend 8 <<< 6) ||| (reg.zeroExtend 8 <<< 3) ||| rm.zeroExtend 8

/-- Unpack an x86 ModRM byte into `(md, reg, rm)`. -/
def decodeModRMFields (b : BitVec 8) : BitVec 2 × BitVec 3 × BitVec 3 :=
  ((b >>> 6).truncate 2, (b >>> 3).truncate 3, b.truncate 3)

private theorem bv2_cases (x : BitVec 2) :
    x = 0#2 ∨ x = 1#2 ∨ x = 2#2 ∨ x = 3#2 := by
  bv_omega

private theorem bv3_cases (x : BitVec 3) :
    x = 0#3 ∨ x = 1#3 ∨ x = 2#3 ∨ x = 3#3 ∨ x = 4#3 ∨ x = 5#3 ∨ x = 6#3 ∨ x = 7#3 := by
  bv_omega

theorem decodeModRMFields_md (md : BitVec 2) (reg rm : BitVec 3) :
    ((encodeModRMByte md reg rm >>> 6).truncate 2) = md := by
  rcases bv2_cases md with rfl | rfl | rfl | rfl <;>
  rcases bv3_cases reg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases bv3_cases rm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem decodeModRMFields_reg (md : BitVec 2) (reg rm : BitVec 3) :
    ((encodeModRMByte md reg rm >>> 3).truncate 3) = reg := by
  rcases bv2_cases md with rfl | rfl | rfl | rfl <;>
  rcases bv3_cases reg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases bv3_cases rm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem decodeModRMFields_rm (md : BitVec 2) (reg rm : BitVec 3) :
    (encodeModRMByte md reg rm).truncate 3 = rm := by
  rcases bv2_cases md with rfl | rfl | rfl | rfl <;>
  rcases bv3_cases reg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases bv3_cases rm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **ModRM Decode-after-Encode Left Inverse Theorem**:
    For all 2-bit `md`, 3-bit `reg`, and 3-bit `rm`, `decodeModRMFields (encodeModRMByte md reg rm) = (md, reg, rm)`. -/
theorem decodeModRMFields_encodeModRMByte (md : BitVec 2) (reg rm : BitVec 3) :
    decodeModRMFields (encodeModRMByte md reg rm) = (md, reg, rm) := by
  unfold decodeModRMFields
  rw [decodeModRMFields_md, decodeModRMFields_reg, decodeModRMFields_rm]

/-- **ModRM Encode-after-Decode Right Inverse Theorem**:
    Every 8-bit ModRM byte `b` re-encodes from its extracted `(md, reg, rm)` fields back to `b`. -/
theorem encodeModRMByte_decodeModRMFields (b : BitVec 8) :
    let (md, reg, rm) := decodeModRMFields b
    encodeModRMByte md reg rm = b := by
  dsimp only [decodeModRMFields]
  unfold encodeModRMByte
  ext i hi
  have hbi : b.getLsbD i = b[i] := BitVec.getLsbD_eq_getElem hi
  by_cases h3 : i < 3
  · simp [BitVec.truncate_eq_setWidth, h3, show i < 6 by omega, hbi]
  · by_cases h6 : i < 6
    · have hg0 : (BitVec.setWidth 3 b).getLsbD i = false := BitVec.getLsbD_of_ge _ i (by omega)
      simp [BitVec.truncate_eq_setWidth, h3, h6, show i - 3 < 3 by omega, show 3 + (i - 3) = i by omega, hg0, hbi]
    · have hg0 : (BitVec.setWidth 3 b).getLsbD i = false := BitVec.getLsbD_of_ge _ i (by omega)
      have hg1 : (BitVec.setWidth 3 (b >>> 3)).getLsbD (i - 3) = false := BitVec.getLsbD_of_ge _ (i - 3) (by omega)
      simp [BitVec.truncate_eq_setWidth, h3, h6, show i - 6 < 2 by omega, show 6 + (i - 6) = i by omega, hg0, hg1, hbi]

/-- **ModRM Byte Encoding Injectivity Theorem**:
    Two ModRM triples `(md1, reg1, rm1)` and `(md2, reg2, rm2)` produce the same byte
    if and only if all three bit-fields are identical. -/
theorem encodeModRMByte_injective
    {md1 md2 : BitVec 2} {reg1 reg2 rm1 rm2 : BitVec 3}
    (h : encodeModRMByte md1 reg1 rm1 = encodeModRMByte md2 reg2 rm2) :
    md1 = md2 ∧ reg1 = reg2 ∧ rm1 = rm2 := by
  have hd := congrArg decodeModRMFields h
  rw [decodeModRMFields_encodeModRMByte, decodeModRMFields_encodeModRMByte] at hd
  injection hd with hmd hrest
  injection hrest with hreg hrm
  exact ⟨hmd, hreg, hrm⟩

-- ============================================================================
-- Section 2: All 8 16-Bit Effective-Address Modes & `[disp16]` vs `[BP+0]`
-- ============================================================================

/-- The 8 architectural 16-bit x86 memory base/index combinations (`rm = 0..7`). -/
inductive BaseIdx16 where
  | bxSi -- `000`: `[BX + SI]` (default `DS`)
  | bxDi -- `001`: `[BX + DI]` (default `DS`)
  | bpSi -- `010`: `[BP + SI]` (default `SS`)
  | bpDi -- `011`: `[BP + DI]` (default `SS`)
  | si   -- `100`: `[SI]`      (default `DS`)
  | di   -- `101`: `[DI]`      (default `DS`)
  | bp   -- `110`: `[BP]`      (default `SS`; requires `disp8` or `disp16`)
  | bx   -- `111`: `[BX]`      (default `DS`)
  deriving DecidableEq, Repr

def BaseIdx16.toRm : BaseIdx16 → BitVec 3
  | .bxSi => 0#3
  | .bxDi => 1#3
  | .bpSi => 2#3
  | .bpDi => 3#3
  | .si   => 4#3
  | .di   => 5#3
  | .bp   => 6#3
  | .bx   => 7#3

def BaseIdx16.ofRm (rm : BitVec 3) : BaseIdx16 :=
  if rm == 0#3 then .bxSi
  else if rm == 1#3 then .bxDi
  else if rm == 2#3 then .bpSi
  else if rm == 3#3 then .bpDi
  else if rm == 4#3 then .si
  else if rm == 5#3 then .di
  else if rm == 6#3 then .bp
  else .bx

theorem BaseIdx16.ofRm_toRm (b : BaseIdx16) : BaseIdx16.ofRm b.toRm = b := by
  cases b <;> rfl

theorem BaseIdx16.toRm_ofRm (rm : BitVec 3) : (BaseIdx16.ofRm rm).toRm = rm := by
  rcases bv3_cases rm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- Default segment register for each 16-bit base/index addressing mode:
    `BP`-based modes (`[BP+SI]`, `[BP+DI]`, `[BP+disp]`) default to `SS`; all others default to `DS`. -/
def BaseIdx16.defaultSeg : BaseIdx16 → SegId
  | .bpSi | .bpDi | .bp => .ss
  | .bxSi | .bxDi | .si | .di | .bx => .ds

/-- Evaluate the base+index 16-bit offset from `Regs`. -/
def BaseIdx16.evalBase (r : Regs) : BaseIdx16 → BitVec 16
  | .bxSi => r.bx + r.si
  | .bxDi => r.bx + r.di
  | .bpSi => r.bp + r.si
  | .bpDi => r.bp + r.di
  | .si   => r.si
  | .di   => r.di
  | .bp   => r.bp
  | .bx   => r.bx

/-- Displacement width attached to an indirect 16-bit memory operand. -/
inductive DispForm16 where
  | none                 -- `mod = 00` (forbidden when `base = .bp`)
  | disp8  (d8  : BitVec 8)  -- `mod = 01` (sign-extended to 16 bits)
  | disp16 (d16 : BitVec 16) -- `mod = 10` (full 16-bit displacement)
  deriving DecidableEq, Repr

def DispForm16.evalDisp : DispForm16 → BitVec 16
  | .none => 0#16
  | .disp8 d8 => d8.signExtend 16
  | .disp16 d16 => d16

/-- Canonical 16-bit ModRM r/m operand specification in `backend/src/asm16.rs`. -/
inductive Addr16Spec where
  | reg      (r : BitVec 3)
  | direct16 (addr : BitVec 16)
  | indirect (base : BaseIdx16) (disp : DispForm16)
  deriving DecidableEq, Repr

/-- Well-formedness predicate: un-displaced `[BP]` (`base = .bp ∧ disp = .none`) is reserved in x86
    hardware for direct `[disp16]` (`mod = 00, rm = 110`); `[BP]` MUST be encoded as `[BP + disp8(0)]`. -/
def Addr16Spec.WellFormed : Addr16Spec → Prop
  | .reg _ => True
  | .direct16 _ => True
  | .indirect base disp => ¬(base = .bp ∧ disp = .none)

/-- Default segment register of a memory operand (`none` for register operands). -/
def Addr16Spec.defaultSeg? : Addr16Spec → Option SegId
  | .reg _ => none
  | .direct16 _ => some .ds
  | .indirect base _ => some base.defaultSeg

/-- Effective 16-bit memory offset of a memory operand (`none` for register operands). -/
def Addr16Spec.evalEffOffset? (r : Regs) : Addr16Spec → Option (BitVec 16)
  | .reg _ => none
  | .direct16 addr => some addr
  | .indirect base disp => some (base.evalBase r + disp.evalDisp)

/-- Encode a 16-bit little-endian word into 2 `UInt8` bytes. -/
def encodeLE16 (w : BitVec 16) : List UInt8 :=
  [UInt8.ofNat (w.truncate 8).toNat, UInt8.ofNat ((w >>> 8).truncate 8).toNat]

/-- Encode `(reg, spec)` into 1..3 ModRM + displacement bytes (`backend/src/asm16.rs`). -/
def encodeAddr16Bytes (reg : BitVec 3) (spec : Addr16Spec) : List UInt8 :=
  match spec with
  | .reg r =>
    [UInt8.ofNat (encodeModRMByte 3#2 reg r).toNat]
  | .direct16 addr =>
    UInt8.ofNat (encodeModRMByte 0#2 reg 6#3).toNat :: encodeLE16 addr
  | .indirect base .none =>
    [UInt8.ofNat (encodeModRMByte 0#2 reg base.toRm).toNat]
  | .indirect base (.disp8 d8) =>
    [UInt8.ofNat (encodeModRMByte 1#2 reg base.toRm).toNat, UInt8.ofNat d8.toNat]
  | .indirect base (.disp16 d16) =>
    UInt8.ofNat (encodeModRMByte 2#2 reg base.toRm).toNat :: encodeLE16 d16

/-- Decode 1..3 ModRM + displacement bytes from the head of byte stream `bs` into `(reg, spec, remainingTail)`. -/
def decodeAddr16Bytes (bs : List UInt8) : Option (BitVec 3 × Addr16Spec × List UInt8) :=
  match bs with
  | [] => none
  | raw :: rest0 =>
    let b8 : BitVec 8 := BitVec.ofNat 8 raw.toNat
    let (md, reg, rm) := decodeModRMFields b8
    if md == 3#2 then
      some (reg, .reg rm, rest0)
    else if md == 0#2 then
      if rm == 6#3 then
        match popU16 rest0 with
        | none => none
        | some (d16, rest2) => some (reg, .direct16 d16, rest2)
      else
        some (reg, .indirect (BaseIdx16.ofRm rm) .none, rest0)
    else if md == 1#2 then
      match rest0 with
      | [] => none
      | d8 :: rest1 =>
        some (reg, .indirect (BaseIdx16.ofRm rm) (.disp8 (BitVec.ofNat 8 d8.toNat)), rest1)
    else
      match popU16 rest0 with
      | none => none
      | some (d16, rest2) =>
        some (reg, .indirect (BaseIdx16.ofRm rm) (.disp16 d16), rest2)

theorem bitVec8_ofNat_uInt8_ofNat (b : BitVec 8) :
    BitVec.ofNat 8 (UInt8.ofNat b.toNat).toNat = b := by
  have hb : b.toNat < 256 := b.isLt
  have hu : (UInt8.ofNat b.toNat).toNat = b.toNat := Nat.mod_eq_of_lt hb
  rw [hu, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem popU16_encodeLE16 (w : BitVec 16) (tail : List UInt8) :
    popU16 (encodeLE16 w ++ tail) = some (w, tail) := by
  unfold encodeLE16 popU16
  dsimp only [List.cons_append, List.nil_append]
  congr 1
  apply Prod.ext
  · have hlo : (UInt8.ofNat (w.truncate 8).toNat).toNat = (w.truncate 8).toNat :=
      Nat.mod_eq_of_lt (w.truncate 8).isLt
    have hhi : (UInt8.ofNat ((w >>> 8).truncate 8).toNat).toNat = ((w >>> 8).truncate 8).toNat :=
      Nat.mod_eq_of_lt ((w >>> 8).truncate 8).isLt
    rw [hlo, hhi]
    have hbyte : ∀ x : BitVec 8, BitVec.ofNat 16 x.toNat = x.zeroExtend 16 := by
      intro x
      apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 256 < 65536))]
    rw [hbyte, hbyte]
    ext i hi
    have hwi : w.getLsbD i = w[i] := BitVec.getLsbD_eq_getElem hi
    by_cases h8 : i < 8
    · simp [BitVec.truncate_eq_setWidth, h8, hwi]
    · have hg0 : (BitVec.setWidth 8 w).getLsbD i = false := BitVec.getLsbD_of_ge _ i (by omega)
      simp [BitVec.truncate_eq_setWidth, h8, show i - 8 < 8 by omega, show 8 + (i - 8) = i by omega, hg0, hwi]
  · rfl

/-- **16-Bit ModRM Operand Stream Prefix-Free Round-Trip Bijection Theorem**:
    For EVERY well-formed 16-bit operand `spec`, 3-bit `reg`, and trailing instruction/code stream `tail`,
    `decodeAddr16Bytes (encodeAddr16Bytes reg spec ++ tail)` uniquely recovers `(reg, spec, tail)`! -/
theorem decodeAddr16Bytes_encodeAddr16Bytes
    (reg : BitVec 3) (spec : Addr16Spec) (tail : List UInt8)
    (hwf : spec.WellFormed) :
    decodeAddr16Bytes (encodeAddr16Bytes reg spec ++ tail) = some (reg, spec, tail) := by
  cases spec with
  | reg r =>
    unfold encodeAddr16Bytes decodeAddr16Bytes
    dsimp only [List.cons_append, List.nil_append]
    rw [bitVec8_ofNat_uInt8_ofNat, decodeModRMFields_encodeModRMByte]
    rfl
  | direct16 addr =>
    unfold encodeAddr16Bytes decodeAddr16Bytes
    dsimp only [List.cons_append]
    rw [bitVec8_ofNat_uInt8_ofNat, decodeModRMFields_encodeModRMByte]
    dsimp only []
    change (match popU16 (encodeLE16 addr ++ tail) with
      | none => none
      | some (d16, rest2) => some (reg, Addr16Spec.direct16 d16, rest2)) = _
    rw [popU16_encodeLE16]
  | indirect base disp =>
    cases disp with
    | none =>
      have hne_bp : base ≠ .bp := fun h => hwf ⟨h, rfl⟩
      have hne_rm : (base.toRm == 6#3) = false := by
        cases base <;> first | (exfalso; exact hne_bp rfl) | rfl
      unfold encodeAddr16Bytes decodeAddr16Bytes
      dsimp only [List.cons_append, List.nil_append]
      rw [bitVec8_ofNat_uInt8_ofNat, decodeModRMFields_encodeModRMByte]
      simp [hne_rm, BaseIdx16.ofRm_toRm]
    | disp8 d8 =>
      unfold encodeAddr16Bytes decodeAddr16Bytes
      dsimp only [List.cons_append, List.nil_append]
      rw [bitVec8_ofNat_uInt8_ofNat, decodeModRMFields_encodeModRMByte]
      dsimp only []
      rw [bitVec8_ofNat_uInt8_ofNat, BaseIdx16.ofRm_toRm]
      rfl
    | disp16 d16 =>
      unfold encodeAddr16Bytes decodeAddr16Bytes
      dsimp only [List.cons_append]
      rw [bitVec8_ofNat_uInt8_ofNat, decodeModRMFields_encodeModRMByte]
      dsimp only []
      change (match popU16 (encodeLE16 d16 ++ tail) with
        | none => none
        | some (d16', rest2) => some (reg, Addr16Spec.indirect (BaseIdx16.ofRm base.toRm) (DispForm16.disp16 d16'), rest2)) = _
      rw [popU16_encodeLE16, BaseIdx16.ofRm_toRm]

/-- **`[BP+0]` vs Direct `[disp16]` Non-Aliasing & Segment Theorem**:
    1. `[BP+0]` (`Addr16Spec.indirect .bp (.disp8 0#8)`) is well-formed, defaults to `SS`,
       evaluates to `regs.bp`, and NEVER decodes as `.direct16`!
    2. Direct `[disp16]` (`Addr16Spec.direct16 addr`) defaults to `DS`, evaluates to `addr`,
       and NEVER decodes as `[BP + ...]`. -/
theorem bp_zero_disp_disjoint_from_direct16 (reg : BitVec 3) (r : Regs) (addr : BitVec 16) :
    let bpZero := Addr16Spec.indirect .bp (.disp8 0#8)
    let dir := Addr16Spec.direct16 addr
    bpZero.WellFormed ∧
    bpZero.defaultSeg? = some .ss ∧
    bpZero.evalEffOffset? r = some r.bp ∧
    dir.defaultSeg? = some .ds ∧
    dir.evalEffOffset? r = some addr ∧
    decodeAddr16Bytes (encodeAddr16Bytes reg bpZero) ≠ decodeAddr16Bytes (encodeAddr16Bytes reg dir) := by
  dsimp only []
  have hwf_bp : (Addr16Spec.indirect .bp (.disp8 0#8)).WellFormed := by
    intro h; exact DispForm16.noConfusion h.2
  have hwf_dir : (Addr16Spec.direct16 addr).WellFormed := trivial
  have hdec_bp := decodeAddr16Bytes_encodeAddr16Bytes reg (.indirect .bp (.disp8 0#8)) [] hwf_bp
  have hdec_dir := decodeAddr16Bytes_encodeAddr16Bytes reg (.direct16 addr) [] hwf_dir
  simp only [List.append_nil] at hdec_bp hdec_dir
  refine ⟨hwf_bp, rfl, ?_, rfl, rfl, ?_⟩
  · simp [Addr16Spec.evalEffOffset?, BaseIdx16.evalBase, DispForm16.evalDisp]
  · rw [hdec_bp, hdec_dir]
    intro h
    injection h with hpair
    injection hpair with _ hrest
    injection hrest with hspec _
    exact Addr16Spec.noConfusion hspec

/-- **Default `SS` Segment Selection Characterization Theorem**:
    A 16-bit ModRM operand selects `SS` by default if and only if it is an indirect memory
    operand with base `.bpSi` (`[BP+SI]`), `.bpDi` (`[BP+DI]`), or `.bp` (`[BP+disp]`). -/
theorem defaultSeg_eq_ss_iff (spec : Addr16Spec) :
    spec.defaultSeg? = some .ss ↔
      ∃ base disp, spec = .indirect base disp ∧ (base = .bpSi ∨ base = .bpDi ∨ base = .bp) := by
  constructor
  · intro h
    cases spec with
    | reg _ => simp [Addr16Spec.defaultSeg?] at h
    | direct16 _ => simp [Addr16Spec.defaultSeg?] at h
    | indirect base disp =>
      refine ⟨base, disp, rfl, ?_⟩
      cases base <;> simp [Addr16Spec.defaultSeg?, BaseIdx16.defaultSeg] at h ⊢
  · rintro ⟨base, disp, rfl, hbase⟩
    rcases hbase with rfl | rfl | rfl <;> rfl

-- ============================================================================
-- Section 3: Sign-Extension Laws, `Segment::bp_operand` & `0x83`/`0x81` Word ALU
-- ============================================================================

/-- True iff 16-bit two's-complement word `w` fits in a signed 8-bit immediate `[-128, 127]`
    (matching `i8::try_from(w as i16).is_ok()` in `src/machine.rs` and `backend/src/mir.rs`). -/
def fitsSignedImm8 (w : BitVec 16) : Bool :=
  decide (-128 ≤ w.toInt ∧ w.toInt ≤ 127)

private theorem toInt_def16 (x : BitVec 16) :
    x.toInt = if 2 * x.toNat < 65536 then (x.toNat : Int) else (x.toNat : Int) - 65536 := rfl

private theorem toInt_def8 (x : BitVec 8) :
    x.toInt = if 2 * x.toNat < 256 then (x.toNat : Int) else (x.toNat : Int) - 256 := rfl

/-- **8-to-16-Bit Sign-Extension Exactness Theorem**:
    Truncating `w : BitVec 16` to 8 bits and sign-extending back to 16 bits equals `w`
    whenever `-128 ≤ w.toInt ≤ 127`. -/
theorem signExtend8_truncate8_eq (w : BitVec 16)
    (hlo : -128 ≤ w.toInt) (hhi : w.toInt ≤ 127) :
    (w.truncate 8).signExtend 16 = w := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide : 8 ≤ 16), toInt_def8, toInt_def16]
  rw [toInt_def16] at hlo hhi
  have hw : w.toNat < 65536 := w.isLt
  have ht : (w.truncate 8).toNat = w.toNat % 256 := BitVec.toNat_setWidth 8 w
  rw [ht]
  by_cases h1 : 2 * w.toNat < 65536
  · simp only [h1, ite_true] at hlo hhi ⊢
    split <;> omega
  · simp only [h1, ite_false] at hlo hhi ⊢
    split <;> omega

/-- Converse of `signExtend8_truncate8_eq`: any sign-extended 8-bit value lies in `[-128, 127]`. -/
theorem signExtend8_toInt_bounds (b : BitVec 8) :
    -128 ≤ (b.signExtend 16).toInt ∧ (b.signExtend 16).toInt ≤ 127 := by
  rw [BitVec.toInt_signExtend_of_le (by decide : 8 ≤ 16), toInt_def8]
  have hlt : b.toNat < 256 := b.isLt
  split <;> omega

/-- **Exact Equivalence Between `X86Decoder.signExtByte16` and `BitVec.signExtend 16`**:
    Proves the fast pure-`Nat` sign-extension in `X86Decoder` is bit-for-bit identical to
    `BitVec.signExtend 16` on all 256 byte inputs! -/
theorem signExtByte16_eq_signExtend (b : BitVec 8) :
    signExtByte16 (UInt8.ofNat b.toNat) = b.signExtend 16 := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide : 8 ≤ 16), toInt_def8, toInt_def16]
  unfold signExtByte16
  have hb : b.toNat < 256 := b.isLt
  have hu : (UInt8.ofNat b.toNat).toNat = b.toNat := Nat.mod_eq_of_lt hb
  have hm : b.toNat % 256 = b.toNat := Nat.mod_eq_of_lt hb
  dsimp only []
  rw [hu, hm]
  by_cases h1 : b.toNat < 128
  · simp only [h1, ite_true, BitVec.toNat_ofNat]
    split <;> split <;> omega
  · simp only [h1, ite_false, BitVec.toNat_ofNat]
    split <;> split <;> omega

/-- Exact model of `Segment::bp_operand(opcode, reg, offset)` (`src/machine.rs:21-28`). -/
def encodeMachineBpOperand (opcode : UInt8) (reg : BitVec 3) (offset : BitVec 16) : List UInt8 :=
  if fitsSignedImm8 offset then
    let modrm : BitVec 8 := 0x46#8 ||| (reg.zeroExtend 8 <<< 3)
    [opcode, UInt8.ofNat modrm.toNat, UInt8.ofNat (offset.truncate 8).toNat]
  else
    let modrm : BitVec 8 := 0x86#8 ||| (reg.zeroExtend 8 <<< 3)
    opcode :: UInt8.ofNat modrm.toNat :: encodeLE16 offset

/-- **`Segment::bp_operand` Encoding & Effective-Address Soundness Theorem (`src/machine.rs:21-28`)**:
    For ALL `opcode`, `reg : BitVec 3`, signed 16-bit `offset` (including `offset = 0`!), and
    register states `r : Regs`:
    1. `encodeMachineBpOperand` emits 3 bytes (`disp8`) when `offset.toInt ∈ [-128, 127]` and 4 bytes (`disp16`) otherwise.
    2. Its operand bytes equal `encodeAddr16Bytes` on a well-formed `[BP + disp]` specification.
    3. Decoding the operand bytes selects default segment `SS` and evaluates to exact effective offset `r.bp + offset`! -/
theorem encodeMachineBpOperand_sound (opcode : UInt8) (reg : BitVec 3) (offset : BitVec 16) (r : Regs) :
    ∃ spec : Addr16Spec,
      spec.WellFormed ∧
      encodeMachineBpOperand opcode reg offset = opcode :: encodeAddr16Bytes reg spec ∧
      decodeAddr16Bytes ((encodeMachineBpOperand opcode reg offset).drop 1) = some (reg, spec, []) ∧
      spec.defaultSeg? = some .ss ∧
      spec.evalEffOffset? r = some (r.bp + offset) := by
  unfold encodeMachineBpOperand
  by_cases hfit : fitsSignedImm8 offset = true
  · simp only [hfit, ↓reduceIte]
    have hbounds : -128 ≤ offset.toInt ∧ offset.toInt ≤ 127 := of_decide_eq_true hfit
    let spec := Addr16Spec.indirect .bp (.disp8 (offset.truncate 8))
    have hwf : spec.WellFormed := fun h => DispForm16.noConfusion h.2
    have hmrm : (0x46#8 ||| (reg.zeroExtend 8 <<< 3)) = encodeModRMByte 1#2 reg 6#3 := by
      rcases bv3_cases reg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have henc : [UInt8.ofNat (0x46#8 ||| (reg.zeroExtend 8 <<< 3)).toNat,
                 UInt8.ofNat (offset.truncate 8).toNat] = encodeAddr16Bytes reg spec := by
      rw [hmrm]; rfl
    refine ⟨spec, hwf, congrArg (List.cons opcode) henc, ?_, rfl, ?_⟩
    · dsimp only [List.drop]
      rw [henc]
      have hd := decodeAddr16Bytes_encodeAddr16Bytes reg spec [] hwf
      simpa using hd
    · dsimp only [spec, Addr16Spec.evalEffOffset?, BaseIdx16.evalBase, DispForm16.evalDisp]
      rw [signExtend8_truncate8_eq offset hbounds.1 hbounds.2]
  · simp only [hfit, Bool.false_eq_true, ↓reduceIte]
    let spec := Addr16Spec.indirect .bp (.disp16 offset)
    have hwf : spec.WellFormed := fun h => DispForm16.noConfusion h.2
    have hmrm : (0x86#8 ||| (reg.zeroExtend 8 <<< 3)) = encodeModRMByte 2#2 reg 6#3 := by
      rcases bv3_cases reg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    have henc : UInt8.ofNat (0x86#8 ||| (reg.zeroExtend 8 <<< 3)).toNat :: encodeLE16 offset =
                encodeAddr16Bytes reg spec := by
      rw [hmrm]; rfl
    refine ⟨spec, hwf, congrArg (List.cons opcode) henc, ?_, rfl, rfl⟩
    dsimp only [List.drop]
    rw [henc]
    have hd := decodeAddr16Bytes_encodeAddr16Bytes reg spec [] hwf
    simpa using hd

/-- Full 16-bit architectural status-flag result `(result, CF, OF, ZF, SF)` for all 8 Group-1 ALU ops
    (`0=ADD, 1=OR, 2=ADC, 3=SBB, 4=AND, 5=SUB, 6=XOR, 7=CMP`). -/
structure Group1AluOut16 where
  result : BitVec 16
  cf     : Bool
  of     : Bool
  zf     : Bool
  sf     : Bool
  deriving DecidableEq, Repr

def evalGroup1WordAlu (aluOp : BitVec 3) (a b : BitVec 16) (cfIn : Bool) : Group1AluOut16 :=
  let cin : Nat := if cfIn then 1 else 0
  let cinInt : Int := if cfIn then 1 else 0
  if aluOp == 0#3 then -- ADD
    let res := a + b
    let cf := decide (a.toNat + b.toNat ≥ 65536)
    let of_ := decide (a.toInt + b.toInt < -32768 ∨ 32767 < a.toInt + b.toInt)
    { result := res, cf, of := of_, zf := res == 0#16, sf := res.msb }
  else if aluOp == 1#3 then -- OR
    let res := a ||| b
    { result := res, cf := false, of := false, zf := res == 0#16, sf := res.msb }
  else if aluOp == 2#3 then -- ADC
    let res := a + b + BitVec.ofNat 16 cin
    let cf := decide (a.toNat + b.toNat + cin ≥ 65536)
    let of_ := decide (a.toInt + b.toInt + cinInt < -32768 ∨ 32767 < a.toInt + b.toInt + cinInt)
    { result := res, cf, of := of_, zf := res == 0#16, sf := res.msb }
  else if aluOp == 3#3 then -- SBB
    let res := a - b - BitVec.ofNat 16 cin
    let cf := decide (a.toNat < b.toNat + cin)
    let of_ := decide (a.toInt - b.toInt - cinInt < -32768 ∨ 32767 < a.toInt - b.toInt - cinInt)
    { result := res, cf, of := of_, zf := res == 0#16, sf := res.msb }
  else if aluOp == 4#3 then -- AND
    let res := a &&& b
    { result := res, cf := false, of := false, zf := res == 0#16, sf := res.msb }
  else if aluOp == 5#3 || aluOp == 7#3 then -- SUB / CMP
    let res := a - b
    let cf := decide (a.toNat < b.toNat)
    let of_ := decide (a.toInt - b.toInt < -32768 ∨ 32767 < a.toInt - b.toInt)
    { result := res, cf, of := of_, zf := res == 0#16, sf := res.msb }
  else -- XOR (`aluOp == 6#3`)
    let res := a ^^^ b
    { result := res, cf := false, of := false, zf := res == 0#16, sf := res.msb }

/-- **`0x83` Sign-Extended `imm8` vs `0x81` `imm16` Group-1 Word-ALU + Flags Equivalence Theorem**:
    For ALL 8 Group-1 operations (`ADD, OR, ADC, SBB, AND, SUB, XOR, CMP`), ALL 16-bit destination
    values `dst`, ALL incoming `CF` flags `cfIn`, and ALL 16-bit immediates `imm16` satisfying
    `-128 ≤ imm16.toInt ≤ 127`, executing `0x83` with sign-extended `imm8 := imm16.truncate 8`
    produces the **exact same 16-bit result AND all four status flags `(CF, OF, ZF, SF)`** as `0x81`! -/
theorem group1_0x83_equiv_0x81_word_alu
    (aluOp : BitVec 3) (dst imm16 : BitVec 16) (cfIn : Bool)
    (hlo : -128 ≤ imm16.toInt) (hhi : imm16.toInt ≤ 127) :
    let imm8 : BitVec 8 := imm16.truncate 8
    evalGroup1WordAlu aluOp dst (signExtByte16 (UInt8.ofNat imm8.toNat)) cfIn =
    evalGroup1WordAlu aluOp dst imm16 cfIn := by
  dsimp only []
  rw [signExtByte16_eq_signExtend, signExtend8_truncate8_eq imm16 hlo hhi]

/-- Exact model of `Segment::arithmetic_word(modrm, value)` (`src/machine.rs:30-37`). -/
def encodeMachineArithmeticWord (modrm : UInt8) (value : BitVec 16) : List UInt8 :=
  if fitsSignedImm8 value then
    [0x83, modrm, UInt8.ofNat (value.truncate 8).toNat]
  else
    0x81 :: modrm :: encodeLE16 value

/-- **`Segment::arithmetic_word` Encoding & Decode-Execution Soundness Theorem (`src/machine.rs:30-37`)**:
    For ALL register ModRM bytes (`md = 3`) and ALL 16-bit constants `value`, `encodeMachineArithmeticWord`
    decodes via `X86Decoder.decodeInsn8086` with exact length (3 bytes when `fitsSignedImm8 value`,
    4 bytes otherwise) and recovers the exact effective 16-bit immediate `value`! -/
theorem encodeMachineArithmeticWord_sound (aluOp rm : BitVec 3) (value : BitVec 16) :
    let modrm := UInt8.ofNat (encodeModRMByte 3#2 aluOp rm).toNat
    let bytes := encodeMachineArithmeticWord modrm value
    ∃ insn,
      decodeInsn8086 bytes = some (insn, []) ∧
      insn.byteLen = bytes.length ∧
      (if insn.opcode == 0x83 then signExtByte16 (UInt8.ofNat insn.imm1.toNat) else insn.imm1) = value := by
  dsimp only []
  unfold encodeMachineArithmeticWord
  by_cases hfit : fitsSignedImm8 value = true
  · simp only [hfit, ↓reduceIte]
    have hbounds : -128 ≤ value.toInt ∧ value.toInt ≤ 127 := of_decide_eq_true hfit
    have hu : UInt8.ofNat (BitVec.ofNat 16 (UInt8.ofNat (value.truncate 8).toNat).toNat).toNat =
              UInt8.ofNat (value.truncate 8).toNat := by
      have h1 : (UInt8.ofNat (value.truncate 8).toNat).toNat < 256 :=
        (UInt8.ofNat (value.truncate 8).toNat).toBitVec.isLt
      have h2 : (BitVec.ofNat 16 (UInt8.ofNat (value.truncate 8).toNat).toNat).toNat =
                (UInt8.ofNat (value.truncate 8).toNat).toNat := by
        simp [BitVec.toNat_ofNat]
        omega
      rw [h2]
      exact UInt8.ofNat_toNat
    have hse : signExtByte16 (UInt8.ofNat (BitVec.ofNat 16 (UInt8.ofNat (value.truncate 8).toNat).toNat).toNat) = value := by
      rw [hu, signExtByte16_eq_signExtend, signExtend8_truncate8_eq value hbounds.1 hbounds.2]
    rcases bv3_cases aluOp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bv3_cases rm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, rfl, rfl, hse⟩
  · simp only [hfit, Bool.false_eq_true, ↓reduceIte]
    have hp16 := popU16_encodeLE16 value []
    simp only [List.append_nil] at hp16
    have hdec0x81 : ∀ mrm : UInt8, (((mrm >>> 6) &&& 3) == 3) = true →
        ∃ insn,
          decodeInsn8086 (0x81 :: mrm :: encodeLE16 value) = some (insn, []) ∧
          insn.byteLen = (0x81 :: mrm :: encodeLE16 value).length ∧
          (if insn.opcode == 0x83 then signExtByte16 (UInt8.ofNat insn.imm1.toNat) else insn.imm1) = value := by
      intro mrm hm
      have hd : decodeInsn8086 (0x81 :: mrm :: encodeLE16 value) =
          (match decodeModRMTail (mrm :: encodeLE16 value) with
           | none => none
           | some (m, rest1) =>
             match popU16 rest1 with
             | none => none
             | some (w, rest2) =>
               some ({ pfx := {}, opcode := 0x81, modrm := some m, imm1 := w, imm2 := 0#16, byteLen := 1 + m.byteLen + 2 }, rest2)) := rfl
      have hmrm_dec : decodeModRMTail (mrm :: encodeLE16 value) =
          some ({ md := (mrm >>> 6) &&& 3, reg := (mrm >>> 3) &&& 7, rm := mrm &&& 7, disp := 0#16, byteLen := 1 }, encodeLE16 value) := by
        unfold decodeModRMTail popU8
        dsimp only []
        simp [hm]
      rw [hd, hmrm_dec]
      dsimp only []
      rw [hp16]
      exact ⟨_, rfl, rfl, rfl⟩
    apply hdec0x81
    rcases bv3_cases aluOp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases bv3_cases rm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

-- ============================================================================
-- Section 4: CPU Feature-Tier Gating (`CpuCaps` in `backend/src/asm16.rs:99-141`)
-- ============================================================================

/-- Target x86 CPU architecture tiers supported by `rust16` (`--cpu 8086|186|286|386`). -/
inductive CpuTier where
  | cpu8086
  | cpu186
  | cpu286
  | cpu386
  deriving DecidableEq, Repr

def CpuTier.rank : CpuTier → Nat
  | .cpu8086 => 0
  | .cpu186  => 1
  | .cpu286  => 2
  | .cpu386  => 3

/-- Exact replica of `struct CpuCaps` (`backend/src/asm16.rs:99-117`). -/
structure CpuCaps where
  allow186 : Bool
  allow286 : Bool
  allow386 : Bool
  deriving DecidableEq, Repr

def CpuCaps.has186 (c : CpuCaps) : Bool :=
  c.allow186 || c.allow286 || c.allow386

def CpuCaps.has286 (c : CpuCaps) : Bool :=
  c.allow286 || c.allow386

def CpuCaps.has386 (c : CpuCaps) : Bool :=
  c.allow386

def capsForTier : CpuTier → CpuCaps
  | .cpu8086 => { allow186 := false, allow286 := false, allow386 := false }
  | .cpu186  => { allow186 := true,  allow286 := false, allow386 := false }
  | .cpu286  => { allow186 := true,  allow286 := true,  allow386 := false }
  | .cpu386  => { allow186 := true,  allow286 := true,  allow386 := true }

/-- Minimum CPU tier required by an instruction or prefix form in `asm16.rs`. -/
inductive InsnTierReq where
  | req8086 -- Pure 8086 base ISA
  | req186  -- `PUSHA/POPA`, `PUSH imm`, `IMUL imm`, `SHL r/m, imm8`, `ENTER/LEAVE`, `INS/OUTS`
  | req286  -- `LGDT/LIDT/SGDT/SIDT`, `LMSW/SMSW`, `CLTS`
  | req386  -- `0x66`/`0x67`, `FS`/`GS`, `MOVZX/MOVSX`, `SETcc`, `Jcc rel16`, `SHLD/SHRD`, `BT*`, `MOV CRn`
  deriving DecidableEq, Repr

def capsAllows (c : CpuCaps) : InsnTierReq → Bool
  | .req8086 => true
  | .req186  => c.has186
  | .req286  => c.has286
  | .req386  => c.has386

/-- **`CpuCaps` Upward Feature Hierarchy Theorem (`backend/src/asm16.rs:106-116`)**:
    Enabling 386 implies 286 and 186; enabling 286 implies 186. -/
theorem cpuCaps_hierarchy (c : CpuCaps) :
    (c.has386 = true → c.has286 = true) ∧
    (c.has286 = true → c.has186 = true) := by
  cases c with
  | mk a1 a2 a3 =>
    cases a1 <;> cases a2 <;> cases a3 <;> decide

/-- **Pure-8086 Strict Non-8086 Rejection Theorem**:
    `capsForTier .cpu8086` accepts `.req8086` and strictly rejects ALL `.req186`, `.req286`, and `.req386` forms! -/
theorem pure8086_caps_strict_gating (req : InsnTierReq) :
    capsAllows (capsForTier .cpu8086) req = (req == .req8086) := by
  cases req <;> rfl

/-- **CPU Tier Monotonicity Theorem**:
    Whenever `t1.rank ≤ t2.rank`, every instruction form accepted under `t1` is accepted under `t2`. -/
theorem capsAllows_tier_monotone (t1 t2 : CpuTier) (req : InsnTierReq)
    (hle : t1.rank ≤ t2.rank)
    (h1 : capsAllows (capsForTier t1) req = true) :
    capsAllows (capsForTier t2) req = true := by
  cases t1 <;> cases t2 <;> cases req <;> simp [CpuTier.rank, capsForTier, capsAllows,
    CpuCaps.has186, CpuCaps.has286, CpuCaps.has386] at hle h1 ⊢

/-- Classify raw primary/prefix byte `b` into its minimum required CPU tier when it is a
    known 186+/286+/386+ byte, or `.req8086` otherwise. -/
def byteMinTierReq (b : UInt8) : InsnTierReq :=
  if is386PrefixByte b then .req386
  else if b == 0x0F then .req286
  else if (0x60 <= b && b <= 0x6F) || b == 0xC0 || b == 0xC1 || b == 0xC8 || b == 0xC9 then .req186
  else .req8086

/-- **Assembler `CpuCaps` vs `X86Decoder` Pure-8086 Gate Consistency Theorem**:
    Every byte flagged by `is386PrefixByte` or `isForbiddenNon8086Opcode` in `X86Decoder`
    is strictly rejected (`capsAllows = false`) under `capsForTier .cpu8086`! -/
theorem pure8086_caps_rejects_all_forbidden_bytes (b : UInt8)
    (hforb : is386PrefixByte b = true ∨ isForbiddenNon8086Opcode b = true) :
    capsAllows (capsForTier .cpu8086) (byteMinTierReq b) = false := by
  unfold byteMinTierReq
  by_cases h386 : is386PrefixByte b = true
  · simp [h386, capsAllows, capsForTier, CpuCaps.has386]
  · simp only [h386, Bool.false_eq_true, ↓reduceIte]
    rcases hforb with h1 | h2
    · exact absurd h1 h386
    · unfold isForbiddenNon8086Opcode at h2
      by_cases h0f : b == 0x0F
      · simp [h0f, capsAllows, capsForTier, CpuCaps.has286]
      · simp only [h0f, Bool.false_or] at h2
        have hcond : ((0x60 <= b && b <= 0x6F) || b == 0xC0 || b == 0xC1 || b == 0xC8 || b == 0xC9) = true := by
          simpa [Bool.or_assoc] using h2
        simp [h0f, hcond, capsAllows, capsForTier, CpuCaps.has186]

end Rust16Formal.Asm16Encoding
