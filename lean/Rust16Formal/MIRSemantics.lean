import Rust16Formal.ABIAndOptimizations

/-!
# MIR-to-8086 Lowering Semantics & Algebraic Proofs for `rust16`

Mechanizes Pillar G2 matching `backend/src/mir.rs`:
1. `IntToInt` width × sign cast algebra (`castUnsigned`, `castSigned`) across arbitrary bit-widths
   (instantiating `{8, 16, 32, 64, 128}`): unsigned `.toNat` value preservation, signed `.toInt`
   two's-complement value preservation, widening-then-truncating exact round-trip identity,
   transitive widening composition (`w1 ≤ w2 ≤ w3`), transitive narrowing composition
   (`w3 ≤ w2 ≤ w1`), signed-vs-unsigned narrowing equivalence, and non-negative sign/zero
   extension coincidence.
2. Chained `ProjectionElem` address & slice-metadata algebra (`addr_with_meta` in `backend/src/mir.rs`):
   `Field`, `Index`, `ConstantIndex` (`from_end = false` and `from_end = true`), and `Subslice`
   (`from_end = false` and `from_end = true`) over arbitrary-length projection chains
   `List MirProj` — proving strict memory-range containment within the root allocation,
   compositional chain concatenation, and `from_end` subslice composition laws.
3. `SwitchInt` multi-arm cascade (`CMP / JE arm_i; ...; JMP otherwise`): totality, determinism,
   order-independence under pairwise-distinct arm keys (`NoDupKeys`), and `otherwise` fallback
   iff no arm matches.
4. `sret` hidden aggregate-return pointer lowering (`x = f(x)` in `backend/src/mir.rs`):
   proving that buffering into a fresh stack temporary `tmpSlot` disjoint from destination and
   caller argument ranges prevents mid-call argument clobbering across arbitrary callee writes
   and delivers the exact aggregate return value upon post-call copy.
-/

namespace Rust16Formal.MIRSemantics

private theorem ite_pos {α : Sort u} {c : Prop} [Decidable c] (h : c) (a b : α) :
    (if c then a else b) = a := by
  split
  · rfl
  · next hnc => exact absurd h hnc

private theorem ite_neg {α : Sort u} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) :
    (if c then a else b) = b := by
  split
  · next hc => exact absurd hc h
  · rfl

/-! ## 1. `IntToInt` Width × Sign Cast Algebra (`8 / 16 / 32 / 64 / 128`-Bit) -/

/-- Supported Rust integer bit-widths lowered by `backend/src/mir.rs`. -/
def MIR_INT_WIDTHS : List Nat := [8, 16, 32, 64, 128]

/-- Unsigned `IntToInt` cast (`zeroExtend` when `wSrc ≤ wDst`, `truncate` when `wDst ≤ wSrc`). -/
def castUnsigned (wSrc wDst : Nat) (x : BitVec wSrc) : BitVec wDst :=
  x.setWidth wDst

/-- Signed `IntToInt` cast (`signExtend` when `wSrc ≤ wDst`, `truncate` when `wDst ≤ wSrc`). -/
def castSigned (wSrc wDst : Nat) (x : BitVec wSrc) : BitVec wDst :=
  x.signExtend wDst

/-- **Unsigned Widening Exact Value Preservation Theorem**:
    Widening `BitVec w1 → BitVec w2` (`w1 ≤ w2`) preserves the exact unsigned integer `.toNat`. -/
theorem castUnsigned_widen_toNat {w1 w2 : Nat} (hle : w1 ≤ w2) (x : BitVec w1) :
    (castUnsigned w1 w2 x).toNat = x.toNat := by
  unfold castUnsigned
  rw [BitVec.toNat_setWidth]
  have hlt1 : x.toNat < 2 ^ w1 := x.isLt
  have hpow : 2 ^ w1 ≤ 2 ^ w2 := Nat.pow_le_pow_right (by decide) hle
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hlt1 hpow)

/-- **Signed Widening Exact Two's-Complement Value Preservation Theorem**:
    Widening `BitVec w1 → BitVec w2` (`w1 ≤ w2`) via sign-extension preserves `.toInt`. -/
theorem castSigned_widen_toInt {w1 w2 : Nat} (hle : w1 ≤ w2) (x : BitVec w1) :
    (castSigned w1 w2 x).toInt = x.toInt := by
  unfold castSigned
  exact BitVec.toInt_signExtend_of_le hle

/-- **Unsigned Widen-Then-Truncate Exact Round-Trip Theorem**:
    Widening `u{w1} → u{w2}` (`w1 ≤ w2`) and truncating back to `w1` is the exact identity! -/
theorem castUnsigned_widen_trunc_roundtrip {w1 w2 : Nat} (hle : w1 ≤ w2) (x : BitVec w1) :
    castUnsigned w2 w1 (castUnsigned w1 w2 x) = x := by
  unfold castUnsigned
  ext i hi
  have hi2 : i < w2 := Nat.lt_of_lt_of_le hi hle
  have hget : x.getLsbD i = x[i] := BitVec.getLsbD_eq_getElem hi
  simp [hi2, hget]

/-- **Signed Widen-Then-Truncate Exact Round-Trip Theorem**:
    Sign-extending `i{w1} → i{w2}` (`w1 ≤ w2`) and truncating back to `w1` is the exact identity! -/
theorem castSigned_widen_trunc_roundtrip {w1 w2 : Nat} (hle : w1 ≤ w2) (x : BitVec w1) :
    castUnsigned w2 w1 (castSigned w1 w2 x) = x := by
  unfold castUnsigned castSigned
  ext i hi
  have hi2 : i < w2 := Nat.lt_of_lt_of_le hi hle
  simp [BitVec.getElem_signExtend, hi, hi2]

/-- **Narrowing Signed-vs-Unsigned Coincidence Theorem**:
    Whenever `wDst ≤ wSrc`, signed `IntToInt` cast (`signExtend`) and unsigned `IntToInt` cast
    (`setWidth` / `truncate`) produce the **exact same bit pattern**! -/
theorem castSigned_narrow_eq_castUnsigned {wSrc wDst : Nat} (hle : wDst ≤ wSrc) (x : BitVec wSrc) :
    castSigned wSrc wDst x = castUnsigned wSrc wDst x := by
  unfold castSigned castUnsigned
  ext i hi
  have hiSrc : i < wSrc := Nat.lt_of_lt_of_le hi hle
  simp [BitVec.getElem_signExtend, hiSrc]

/-- **Unsigned Widening Transitive Composition Theorem**:
    For any `w1 ≤ w2 ≤ w3` (e.g. `u8 → u16 → u32 → u64 → u128`), sequential widening equals
    direct widening `u{w1} → u{w3}`. -/
theorem castUnsigned_widen_compose {w1 w2 w3 : Nat}
    (h12 : w1 ≤ w2) (_h23 : w2 ≤ w3) (x : BitVec w1) :
    castUnsigned w2 w3 (castUnsigned w1 w2 x) = castUnsigned w1 w3 x := by
  unfold castUnsigned
  ext i hi
  by_cases hi1 : i < w1
  · have hi2 : i < w2 := Nat.lt_of_lt_of_le hi1 h12
    simp [hi2]
  · by_cases hi2 : i < w2
    · have hge : x.getLsbD i = false := BitVec.getLsbD_of_ge x i (by omega)
      simp [hi2, hge]
    · have hge1 : (x.setWidth w2).getLsbD i = false := BitVec.getLsbD_of_ge _ i (by omega)
      have hge2 : x.getLsbD i = false := BitVec.getLsbD_of_ge x i (by omega)
      rw [BitVec.getElem_setWidth, BitVec.getElem_setWidth, hge1, hge2]

/-- **Signed Widening Transitive Composition Theorem**:
    For any `w1 ≤ w2 ≤ w3` (e.g. `i8 → i16 → i32 → i64 → i128`), sequential sign-extension
    equals direct sign-extension `i{w1} → i{w3}`! -/
theorem castSigned_widen_compose {w1 w2 w3 : Nat}
    (h12 : w1 ≤ w2) (_h23 : w2 ≤ w3) (x : BitVec w1) :
    castSigned w2 w3 (castSigned w1 w2 x) = castSigned w1 w3 x := by
  unfold castSigned
  ext i hi
  have hmsb : (x.signExtend w2).msb = x.msb := by
    by_cases hw1 : w1 = 0
    · subst hw1
      have hx0 : x = 0#0 := Subsingleton.elim x 0#0
      subst hx0
      by_cases hw2 : w2 = 0
      · subst hw2; rfl
      · have hlt2 : w2 - 1 < w2 := by omega
        rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem hlt2, BitVec.getElem_signExtend]
        simp [BitVec.msb_eq_getLsbD_last]
    · have hw2_pos : 0 < w2 := by omega
      rw [BitVec.msb_eq_getLsbD_last]
      have hlast_lt : w2 - 1 < w2 := by omega
      rw [BitVec.getLsbD_eq_getElem hlast_lt, BitVec.getElem_signExtend]
      by_cases hlt1 : w2 - 1 < w1
      · have heq : w2 = w1 := by omega
        subst heq
        simp only [hlt1, ↓reduceDIte]
        rw [← BitVec.getLsbD_eq_getElem hlt1, ← BitVec.msb_eq_getLsbD_last]
      · simp [hlt1]
  by_cases hi1 : i < w1
  · have hi2 : i < w2 := Nat.lt_of_lt_of_le hi1 h12
    simp [BitVec.getElem_signExtend, hi1, hi2]
  · by_cases hi2 : i < w2
    · simp [BitVec.getElem_signExtend, hi1, hi2]
    · simp [BitVec.getElem_signExtend, hi1, hi2, hmsb]

/-- **Narrowing Transitive Composition Theorem**:
    For any `w3 ≤ w2 ≤ w1` (e.g. `u128 → u64 → u32 → u16 → u8`), sequential truncation equals
    direct truncation `w1 → w3`. -/
theorem castTrunc_compose {w1 w2 w3 : Nat}
    (h32 : w3 ≤ w2) (_h21 : w2 ≤ w1) (x : BitVec w1) :
    castUnsigned w2 w3 (castUnsigned w1 w2 x) = castUnsigned w1 w3 x := by
  unfold castUnsigned
  ext i hi
  have hi2 : i < w2 := Nat.lt_of_lt_of_le hi h32
  simp [hi2]

/-- **Non-Negative Signed-vs-Unsigned Widening Coincidence Theorem**:
    When `x.msb = false` (`x ≥ 0` in two's complement), `castSigned w1 w2 x = castUnsigned w1 w2 x`. -/
theorem castSigned_of_msb_false_eq_castUnsigned {w1 w2 : Nat}
    (x : BitVec w1) (hmsb : x.msb = false) :
    castSigned w1 w2 x = castUnsigned w1 w2 x := by
  unfold castSigned castUnsigned
  ext i hi
  by_cases hi1 : i < w1
  · simp [BitVec.getElem_signExtend, hi1]
  · have hge : x.getLsbD i = false := BitVec.getLsbD_of_ge x i (by omega)
    simp [BitVec.getElem_signExtend, hi1, hmsb, hge]

/-! ## 2. Chained `ProjectionElem` Place Offset & Slice-Metadata Algebra -/

/-- Abstract addressed place state during `Frame::addr_with_meta` (`backend/src/mir.rs` lines 175-347):
    `addr` (`BX` near offset), `byteSize` (live byte extent), and `sliceLen` (optional `DX` metadata). -/
structure PlaceState where
  addr     : Nat
  byteSize : Nat
  sliceLen : Option Nat := none
  deriving DecidableEq, Repr

/-- MIR place projection operators lowered by `Frame::addr_with_meta`. -/
inductive MirProj where
  | field (fieldOff fieldSize : Nat) (unsizedMeta : Option Nat)
  | index (idx stride : Nat)
  | constIndex (offset stride : Nat) (fromEnd : Bool)
  | subslice (fromIdx toIdx stride : Nat) (fromEnd : Bool)
  deriving DecidableEq, Repr

/-- Single-step MIR projection evaluation with exact bounds & metadata discipline. -/
def evalProj (p : MirProj) (st : PlaceState) : Option PlaceState :=
  match p with
  | .field fieldOff fieldSize unsizedMeta =>
    if fieldOff + fieldSize ≤ st.byteSize then
      some { addr := st.addr + fieldOff, byteSize := fieldSize, sliceLen := unsizedMeta }
    else
      none
  | .index idx stride =>
    match st.sliceLen with
    | none => none
    | some len =>
      if idx < len && len * stride ≤ st.byteSize then
        some { addr := st.addr + idx * stride, byteSize := stride, sliceLen := none }
      else
        none
  | .constIndex offset stride fromEnd =>
    match st.sliceLen with
    | none => none
    | some len =>
      if !fromEnd then
        if offset < len && len * stride ≤ st.byteSize then
          some { addr := st.addr + offset * stride, byteSize := stride, sliceLen := none }
        else
          none
      else
        if 0 < offset && offset ≤ len && len * stride ≤ st.byteSize then
          let idx := len - offset
          some { addr := st.addr + idx * stride, byteSize := stride, sliceLen := none }
        else
          none
  | .subslice fromIdx toIdx stride fromEnd =>
    match st.sliceLen with
    | none => none
    | some len =>
      if !fromEnd then
        if fromIdx ≤ toIdx && toIdx ≤ len && len * stride ≤ st.byteSize then
          let newLen := toIdx - fromIdx
          some { addr := st.addr + fromIdx * stride, byteSize := newLen * stride, sliceLen := some newLen }
        else
          none
      else
        if fromIdx + toIdx ≤ len && len * stride ≤ st.byteSize then
          let newLen := len - fromIdx - toIdx
          some { addr := st.addr + fromIdx * stride, byteSize := newLen * stride, sliceLen := some newLen }
        else
          none

/-- Evaluate an arbitrary-length chain of MIR place projections left-to-right. -/
def evalProjChain : List MirProj → PlaceState → Option PlaceState
  | [], st => some st
  | p :: ps, st =>
    match evalProj p st with
    | none => none
    | some st' => evalProjChain ps st'

private theorem idx_plus_one_mul_le (idx len stride : Nat) (hlt : idx < len) :
    idx * stride + stride ≤ len * stride := by
  have hle : idx + 1 ≤ len := by omega
  calc
    idx * stride + stride = (idx + 1) * stride := by rw [Nat.add_mul, Nat.one_mul]
    _                     ≤ len * stride := Nat.mul_le_mul_right stride hle

/-- **Single-Step `ProjectionElem` Spatial Containment Theorem**:
    Every valid MIR projection (`Field`, `Index`, `ConstantIndex` `from_end = false/true`,
    and `Subslice` `from_end = false/true`) produces a sub-place `[st'.addr, st'.addr + st'.byteSize)`
    strictly contained inside `[st.addr, st.addr + st.byteSize)`! -/
theorem evalProj_spatial_containment (p : MirProj) (st st' : PlaceState)
    (h : evalProj p st = some st') :
    st.addr ≤ st'.addr ∧ st'.addr + st'.byteSize ≤ st.addr + st.byteSize := by
  cases p with
  | field fieldOff fieldSize unsizedMeta =>
    unfold evalProj at h
    by_cases hfit : fieldOff + fieldSize ≤ st.byteSize
    · simp only [hfit, ↓reduceIte, Option.some.injEq] at h
      subst h
      dsimp only
      omega
    · simp [hfit] at h
  | index idx stride =>
    unfold evalProj at h
    cases hsl : st.sliceLen with
    | none => simp [hsl] at h
    | some len =>
      simp only [hsl] at h
      by_cases hcond : (decide (idx < len) && decide (len * stride ≤ st.byteSize)) = true
      · simp only [hcond, ↓reduceIte, Option.some.injEq] at h
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hmul := idx_plus_one_mul_le idx len stride hcond.1
        dsimp only
        omega
      · simp [hcond] at h
  | constIndex offset stride fromEnd =>
    unfold evalProj at h
    cases hsl : st.sliceLen with
    | none => simp [hsl] at h
    | some len =>
      simp only [hsl] at h
      cases fromEnd
      · simp only [Bool.not_false, ↓reduceIte] at h
        by_cases hcond : (decide (offset < len) && decide (len * stride ≤ st.byteSize)) = true
        · simp only [hcond, ↓reduceIte, Option.some.injEq] at h
          subst h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hmul := idx_plus_one_mul_le offset len stride hcond.1
          dsimp only
          omega
        · simp [hcond] at h
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hcond : (decide (0 < offset) && decide (offset ≤ len) && decide (len * stride ≤ st.byteSize)) = true
        · simp only [hcond, ↓reduceIte, Option.some.injEq] at h
          subst h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hlt : len - offset < len := by omega
          have hmul := idx_plus_one_mul_le (len - offset) len stride hlt
          dsimp only
          omega
        · simp [hcond] at h
  | subslice fromIdx toIdx stride fromEnd =>
    unfold evalProj at h
    cases hsl : st.sliceLen with
    | none => simp [hsl] at h
    | some len =>
      simp only [hsl] at h
      cases fromEnd
      · simp only [Bool.not_false, ↓reduceIte] at h
        by_cases hcond : (decide (fromIdx ≤ toIdx) && decide (toIdx ≤ len) && decide (len * stride ≤ st.byteSize)) = true
        · simp only [hcond, ↓reduceIte, Option.some.injEq] at h
          subst h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hsum : fromIdx + (toIdx - fromIdx) = toIdx := by omega
          have hmul : fromIdx * stride + (toIdx - fromIdx) * stride ≤ len * stride := by
            rw [← Nat.add_mul, hsum]
            exact Nat.mul_le_mul_right stride hcond.1.2
          dsimp only
          omega
        · simp [hcond] at h
      · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        by_cases hcond : (decide (fromIdx + toIdx ≤ len) && decide (len * stride ≤ st.byteSize)) = true
        · simp only [hcond, ↓reduceIte, Option.some.injEq] at h
          subst h
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          have hle_sum : fromIdx + (len - fromIdx - toIdx) ≤ len := by omega
          have hmul : fromIdx * stride + (len - fromIdx - toIdx) * stride ≤ len * stride := by
            rw [← Nat.add_mul]
            exact Nat.mul_le_mul_right stride hle_sum
          dsimp only
          omega
        · simp [hcond] at h

/-- **Unbounded Chained `ProjectionElem` Spatial Containment Theorem**:
    For ANY projection chain `chain : List MirProj` of arbitrary depth, if
    `evalProjChain chain root = some leaf`, then `[leaf.addr, leaf.addr + leaf.byteSize)`
    lies strictly within `[root.addr, root.addr + root.byteSize)`! -/
theorem evalProjChain_spatial_containment :
    ∀ (chain : List MirProj) (root leaf : PlaceState),
      evalProjChain chain root = some leaf →
      root.addr ≤ leaf.addr ∧ leaf.addr + leaf.byteSize ≤ root.addr + root.byteSize := by
  intro chain
  induction chain with
  | nil =>
    intro root leaf h
    simp only [evalProjChain, Option.some.injEq] at h
    subst h
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons p ps ih =>
    intro root leaf h
    unfold evalProjChain at h
    cases hp : evalProj p root with
    | none => simp [hp] at h
    | some mid =>
      simp only [hp] at h
      have ⟨h1, h2⟩ := evalProj_spatial_containment p root mid hp
      have ⟨h3, h4⟩ := ih mid leaf h
      exact ⟨by omega, by omega⟩

/-- **Chained Projection Associativity (`c1 ++ c2`) Theorem**. -/
theorem evalProjChain_append (c1 c2 : List MirProj) (st : PlaceState) :
    evalProjChain (c1 ++ c2) st =
      match evalProjChain c1 st with
      | none => none
      | some mid => evalProjChain c2 mid := by
  induction c1 generalizing st with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.cons_append, evalProjChain]
    cases evalProj p st with
    | none => rfl
    | some st' => exact ih st'

/-- **Chained `Subslice (from_end = true)` Exact Offset & Metadata Composition Theorem**:
    Composing `s[f1 .. -t1]` followed by `[f2 .. -t2]` over any slice `(base, len * stride, some len)`
    with `f1 + t1 + f2 + t2 ≤ len` is IDENTICAL to the single `Subslice` `s[(f1 + f2) .. -(t1 + t2)]`! -/
theorem subslice_fromEnd_compose (base len stride f1 t1 f2 t2 : Nat)
    (hfit : f1 + t1 + f2 + t2 ≤ len) :
    let root : PlaceState := { addr := base, byteSize := len * stride, sliceLen := some len }
    evalProjChain [.subslice f1 t1 stride true, .subslice f2 t2 stride true] root =
      evalProj (.subslice (f1 + f2) (t1 + t2) stride true) root := by
  dsimp only
  have hc1 : (decide (f1 + t1 ≤ len) && decide (len * stride ≤ len * stride)) = true := by
    simp [show f1 + t1 ≤ len by omega]
  have hc2 : (decide (f2 + t2 ≤ len - f1 - t1) && decide ((len - f1 - t1) * stride ≤ (len - f1 - t1) * stride)) = true := by
    simp [show f2 + t2 ≤ len - f1 - t1 by omega]
  have hc3 : (decide ((f1 + f2) + (t1 + t2) ≤ len) && decide (len * stride ≤ len * stride)) = true := by
    simp [show (f1 + f2) + (t1 + t2) ≤ len by omega]
  simp only [evalProjChain, evalProj, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hc1, hc2, hc3, Option.some.injEq]
  have haddr : (base + f1 * stride) + f2 * stride = base + (f1 + f2) * stride := by
    rw [Nat.add_assoc, ← Nat.add_mul]
  have hlen : (len - f1 - t1) - f2 - t2 = len - (f1 + f2) - (t1 + t2) := by omega
  rw [haddr, hlen]

/-! ## 3. `SwitchInt` Multi-Arm Cascade Completeness & Disjointness -/

abbrev BasicBlockId := Nat

/-- Pairwise-distinct switch arm keys (`SwitchTargets` invariant in Rust MIR). -/
inductive NoDupKeys : List Nat → Prop where
  | nil : NoDupKeys []
  | cons {k : Nat} {ks : List Nat} (hnot : k ∉ ks) (htail : NoDupKeys ks) : NoDupKeys (k :: ks)

/-- Sequential `CMP discr, val_i; JE bb_i; ...; JMP otherwise` cascade emitted by `backend/src/mir.rs`. -/
def evalSwitchCascade (arms : List (Nat × BasicBlockId)) (otherwise : BasicBlockId) (discr : Nat) :
    BasicBlockId :=
  match arms with
  | [] => otherwise
  | (val, bb) :: rest => if discr == val then bb else evalSwitchCascade rest otherwise discr

/-- **`SwitchInt` Cascade Totality & Target-Membership Theorem**:
    For every discriminant `discr`, `evalSwitchCascade` terminates on a valid target basic block
    in `(arms.map Prod.snd) ++ [otherwise]`. -/
theorem evalSwitchCascade_target_valid (arms : List (Nat × BasicBlockId))
    (otherwise : BasicBlockId) (discr : Nat) :
    evalSwitchCascade arms otherwise discr ∈ (arms.map Prod.snd) ++ [otherwise] := by
  induction arms with
  | nil => simp [evalSwitchCascade]
  | cons arm rest ih =>
    rcases arm with ⟨val, bb⟩
    unfold evalSwitchCascade
    by_cases heq : discr == val
    · rw [ite_pos heq]
      simp
    · rw [ite_neg heq]
      simp only [List.map_cons, List.cons_append, List.mem_cons]
      exact Or.inr ih

/-- **`SwitchInt` Unique Arm Match & Order-Independence Theorem**:
    Under `NoDupKeys (arms.map Prod.fst)`, if `(val, bb) ∈ arms`, then `evalSwitchCascade`
    ALWAYS selects `bb` for discriminant `val` — regardless of where `(val, bb)` appears in `arms`! -/
theorem evalSwitchCascade_unique_match :
    ∀ (arms : List (Nat × BasicBlockId)) (otherwise : BasicBlockId) (val : Nat) (bb : BasicBlockId),
      NoDupKeys (arms.map Prod.fst) →
      (val, bb) ∈ arms →
      evalSwitchCascade arms otherwise val = bb := by
  intro arms
  induction arms with
  | nil =>
    intro _ _ _ _ hmem
    cases hmem
  | cons head rest ih =>
    rcases head with ⟨k, b0⟩
    intro otherwise val bb hnodup hmem
    cases hnodup with
    | cons hnot htail =>
      unfold evalSwitchCascade
      rcases List.mem_cons.mp hmem with hhead | hrest
      · cases hhead
        simp
      · have hne : val ≠ k := by
          intro heq
          subst heq
          apply hnot
          exact List.mem_map.mpr ⟨(val, bb), hrest, rfl⟩
        have hbeq_f : (val == k) = false := beq_eq_false_iff_ne.mpr hne
        rw [hbeq_f]
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih otherwise val bb htail hrest

/-- **`SwitchInt` Default `otherwise` Completeness Theorem**:
    Whenever `discr` matches none of the arm values, `evalSwitchCascade` jumps to `otherwise`. -/
theorem evalSwitchCascade_otherwise_fallback :
    ∀ (arms : List (Nat × BasicBlockId)) (otherwise : BasicBlockId) (discr : Nat),
      (∀ k ∈ arms.map Prod.fst, discr ≠ k) →
      evalSwitchCascade arms otherwise discr = otherwise := by
  intro arms
  induction arms with
  | nil => intros; rfl
  | cons head rest ih =>
    rcases head with ⟨k, b0⟩
    intro otherwise discr hall
    unfold evalSwitchCascade
    have hne : discr ≠ k := hall k (by simp)
    have hbeq_f : (discr == k) = false := beq_eq_false_iff_ne.mpr hne
    rw [hbeq_f]
    simp only [Bool.false_eq_true, ↓reduceIte]
    apply ih
    intro k' hk'
    exact hall k' (by simp [hk'])

/-! ## 4. `sret` Hidden Aggregate-Return Buffering & Non-Aliasing (`x = f(x)`) -/

/-- Contiguous near-memory byte range `[base, base + len)` in `DGROUP`. -/
structure AddrRange where
  base : Nat
  len  : Nat
  deriving DecidableEq, Repr

def AddrRange.contains (r : AddrRange) (a : Nat) : Prop :=
  r.base ≤ a ∧ a < r.base + r.len

def AddrRange.disjoint (r1 r2 : AddrRange) : Prop :=
  r1.base + r1.len ≤ r2.base ∨ r2.base + r2.len ≤ r1.base

theorem AddrRange.disjoint_not_both (r1 r2 : AddrRange) (a : Nat)
    (hdisj : r1.disjoint r2) (h1 : r1.contains a) (h2 : r2.contains a) : False := by
  unfold AddrRange.disjoint AddrRange.contains at *
  omega

/-- Abstract flat near-memory (`Nat → UInt8`). -/
abbrev NearMem := Nat → UInt8

/-- Copy `len` bytes from `[srcBase .. srcBase + len)` into `[dstBase .. dstBase + len)`
    (semantic result of `Frame::emit_word_copy` after `sret` callee returns). -/
def copyRange (m : NearMem) (srcBase dstBase len : Nat) : NearMem :=
  fun a =>
    if dstBase ≤ a && a < dstBase + len then
      m (srcBase + (a - dstBase))
    else
      m a

/-- **`sret` Buffered Aggregate Call Soundness Theorem (`x = f(x)` Non-Aliasing)**:
    Suppose a MIR `Call` returns an `n`-byte aggregate into `dest` (`dest.len = n`) while reading
    caller arguments `argRanges`. When `backend/src/mir.rs` passes a fresh temporary frame slot
    `tmpSlot` (`tmpSlot.len = n`, disjoint from every `arg ∈ argRanges`) as the hidden `sret`
    pointer, then for ANY mid-call memory state `mMid` written by the callee **exclusively inside
    `tmpSlot`** (`∀ a, ¬ tmpSlot.contains a → mMid a = mPre a`):
    1. **Mid-Call Argument Integrity**: Every byte of every caller argument `arg ∈ argRanges` in
       `mMid` equals its exact pre-call value `mPre a` (zero `x = f(x)` self-clobbering!).
    2. **Post-Call Aggregate Delivery**: Copying `tmpSlot → dest` via `copyRange` places the exact
       `n` return bytes `[mMid (tmpSlot.base + i)]` into `[dest.base + i]` for all `i < n`, while
       preserving every byte outside `tmpSlot` and `dest`! -/
theorem sret_buffered_call_sound
    (mPre mMid : NearMem)
    (dest tmpSlot : AddrRange)
    (argRanges : List AddrRange)
    (_hlen : dest.len = tmpSlot.len)
    (htmp_disj_args : ∀ arg ∈ argRanges, tmpSlot.disjoint arg)
    (hcallee_frame : ∀ a : Nat, ¬ tmpSlot.contains a → mMid a = mPre a) :
    (∀ arg ∈ argRanges, ∀ a : Nat, arg.contains a → mMid a = mPre a) ∧
    (let mPost := copyRange mMid tmpSlot.base dest.base dest.len
     (∀ i < dest.len, mPost (dest.base + i) = mMid (tmpSlot.base + i)) ∧
     (∀ a : Nat, ¬ tmpSlot.contains a → ¬ dest.contains a → mPost a = mPre a)) := by
  constructor
  · intro arg harg a ha
    apply hcallee_frame a
    intro htmp
    exact AddrRange.disjoint_not_both tmpSlot arg a (htmp_disj_args arg harg) htmp ha
  · dsimp only
    constructor
    · intro i hi
      unfold copyRange
      have hcond : (decide (dest.base ≤ dest.base + i) && decide (dest.base + i < dest.base + dest.len)) = true := by
        simp [hi]
      rw [hcond]
      simp only [↓reduceIte]
      have hsub : (dest.base + i) - dest.base = i := by omega
      rw [hsub]
    · intro a hnot_tmp hnot_dest
      unfold copyRange
      have hcond : (decide (dest.base ≤ a) && decide (a < dest.base + dest.len)) = false := by
        unfold AddrRange.contains at hnot_dest
        by_cases h1 : dest.base ≤ a
        · have h2 : ¬ (a < dest.base + dest.len) := fun hlt => hnot_dest ⟨h1, hlt⟩
          simp [h1, h2]
        · simp [h1]
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hcallee_frame a hnot_tmp

/-- Only edges already identified as effect-free forwarders appear
in this relation. A block with no successor here is observable. -/
inductive ForwardPath {α : Type} (next : α → Option α) : α → α → Prop
  | here (i) : ForwardPath next i i
  | more {i j k} : next i = some j → ForwardPath next j k → ForwardPath next i k

structure ForwardProof {α : Type} (next : α → Option α) (rep : α → α)
    (rank : α → Nat) : Prop where
  terminal : ∀ i, next i = none → rep i = i
  edge : ∀ i j, next i = some j → rep i = rep j
  decrease : ∀ i j, next i = some j → rep i ≠ i → rank j < rank i

def contracted {α : Type} (next : α → Option α) (rep : α → α) (i : α) : Option α :=
  (next i).map rep

theorem forwarder_path_constant {α : Type} {next : α → Option α} {rep : α → α}
    (edge : ∀ i j, next i = some j → rep i = rep j)
    {s t : α} (p : ForwardPath next s t) : rep s = rep t := by
  induction p with
  | here => rfl
  | more e _ ih => exact (edge _ _ e).trans ih

/-- Strict descent proves that a claimed representative really occurs on
the path. Equal labels on edges alone could collapse unrelated cycles. -/
theorem forwarder_reaches_header {α : Type} {next : α → Option α}
    {rep : α → α} {rank : α → Nat} (c : ForwardProof next rep rank) (s : α) :
    ForwardPath next s (rep s) := by
  suffices ∀ n i, rank i ≤ n → ForwardPath next i (rep i) from
    this (rank s) s (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro i bound
    by_cases same : rep i = i
    · rw [same]
      exact .here _
    cases e : next i with
    | none => exact (same (c.terminal i e)).elim
    | some j =>
      have lt := c.decrease i j e same
      omega
  | succ n ih =>
    intro i bound
    by_cases same : rep i = i
    · rw [same]
      exact .here _
    cases e : next i with
    | none => exact (same (c.terminal i e)).elim
    | some j =>
      have lt := c.decrease i j e same
      rw [c.edge i j e]
      exact .more e (ih j (by omega))

/-- For every observable endpoint t the original and redirected paths
reach exactly the same t. Also covers intermediate entries into a chain. -/
theorem forwarder_exit_iff {α : Type} {next : α → Option α} {rep : α → α}
    {rank : α → Nat} (c : ForwardProof next rep rank) (s t : α) (ht : next t = none) :
    ForwardPath next s t ↔ ForwardPath (contracted next rep) (rep s) t := by
  have idem (i) : rep (rep i) = rep i :=
    (forwarder_path_constant c.edge (forwarder_reaches_header c i)).symm
  have edge' : ∀ i j, contracted next rep i = some j → rep i = rep j := by
    intro i j e
    cases h : next i with
    | none => simp [contracted, h] at e
    | some k =>
      simp [contracted, h] at e
      rw [← e, idem]
      exact c.edge i k h
  constructor
  · intro p
    have h := (forwarder_path_constant c.edge p).trans (c.terminal _ ht)
    rw [h]
    exact .here _
  · intro p
    have h := (forwarder_path_constant edge' p).trans (c.terminal _ ht)
    rw [idem] at h
    exact h ▸ forwarder_reaches_header c s

/-- If a sequence of pure jumps cannot reach an observable endpoint,
the retained header takes a self-edge, preserving divergence. -/
theorem forwarder_no_exit_iff_loop {α : Type} {next : α → Option α} {rep : α → α}
    {rank : α → Nat} (c : ForwardProof next rep rank) (s : α) :
    (¬∃ t, next t = none ∧ ForwardPath next s t) ↔
    contracted next rep (rep s) = some (rep s) := by
  have reach := forwarder_reaches_header c s
  have idem := (forwarder_path_constant c.edge reach).symm
  cases h : next (rep s) with
  | none =>
    constructor
    · intro no
      exact (no ⟨rep s, h, reach⟩).elim
    · simp [contracted, h]
  | some j =>
    constructor
    · intro _
      have e := (c.edge _ _ h).symm.trans idem
      simp [contracted, h, e]
    · intro _ ends
      obtain ⟨t, ht, p⟩ := ends
      have e := (forwarder_path_constant c.edge p).trans (c.terminal _ ht)
      rw [e, ht] at h
      contradiction

/-- Roots are mandatory reads. A pure definition contributes an edge
from its destination to each input it would read. -/
inductive Needed {α : Type} (root : α → Prop) (edge : α → α → Prop) : α → Prop
  | seed {i} : root i → Needed root edge i
  | dep {i j} : Needed root edge i → edge i j → Needed root edge j

/-- Closing a worklist is sufficient only with a witness for each
discovery. The earlier producer condition excludes self-supporting
cycles with no mandatory read, proving minimality as well as safety. -/
theorem demand_is_least_closure {α : Type} (root : α → Prop) (edge : α → α → Prop)
    (live : α → Prop) (order : α → Nat)
    (seeded : ∀ i, root i → live i)
    (closed : ∀ i j, live i → edge i j → live j)
    (earlier : ∀ j, live j → root j ∨ ∃ i, live i ∧ edge i j ∧ order i < order j)
    (x : α) : live x ↔ Needed root edge x := by
  constructor
  · intro hx
    suffices ∀ n i, order i ≤ n → live i → Needed root edge i from
      this _ x (Nat.le_refl _) hx
    intro n
    induction n with
    | zero =>
      intro i h hi
      rcases earlier i hi with hr | ⟨j, _, _, hlt⟩
      · exact .seed hr
      · omega
    | succ n ih =>
      intro i h hi
      rcases earlier i hi with hr | ⟨j, hj, e, hlt⟩
      · exact .seed hr
      · exact .dep (ih j (by omega) hj) e
  · intro need
    induction need with
    | seed h => exact seeded _ h
    | dep _ e ih => exact closed _ _ ih e

/-- The dependency list can run in reverse and repeated edges can be
coalesced. This applies to use counts and loop weights even at saturation. -/
theorem demand_coalesce_counts (cap a b c : Nat) :
    min cap (min cap (a + b) + c) = min cap (a + min cap (b + c)) ∧
    min cap (min cap (a + b) + c) = min cap (min cap (a + c) + b) ∧
    (0 < cap → 0 < b → 0 < min cap (a + b)) := by
  omega

end Rust16Formal.MIRSemantics
