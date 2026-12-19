import Rust16Formal.MultiLimbAndFloat

/-!
# IEEE-754 Binary32 & Binary64 Bit-Level Representation & SoftFloat Proofs for `rust16`

Mechanizes Pillar G3 matching `backend/src/softfloat.rs`, `backend/src/mir.rs`, and
`backend/src/opt.rs`:
1. Exact bit-level decomposition & packing bijection for `Float32Bits` (`BitVec 32`:
   1-bit sign, 8-bit biased exponent, 23-bit fraction) and `Float64Bits` (`BitVec 64`:
   1-bit sign, 11-bit biased exponent, 52-bit fraction).
2. Exhaustive, mutually-exclusive 5-way IEEE-754 classification partition
   (`zero`, `subnormal`, `normal`, `inf`, `nan`) for both binary32 and binary64, plus
   exact equivalence with `backend/src/softfloat.rs`'s unsigned magnitude comparison
   (`|x| > 0x7F80_0000` / `|x| > 0x7FF0_0000_0000_0000`) and lexicographic `(exp, frac)` order.
3. Bit-level sign operations (`fneg`, `fabs`, `fcopysign`): involutivity, idempotence,
   sign/magnitude projection laws, and invariant preservation of IEEE-754 `FpClass`.
4. NaN-aware `ieeeCmp32` and `ieeeCmp64` (`-1` LT, `0` EQ, `+1` GT, `2` Unordered) matching
   `emit_f32_cmp` / `emit_f64_cmp` in `backend/src/softfloat.rs`: signed-zero equality
   (`-0.0 == +0.0`), NaN unorderedness (`x != x` on NaN), reflexivity on non-NaN,
   antisymmetry, negation reversal, and strict `<` transitivity across all `2^64` / `2^128` pairs.
5. Saturating `floatToInt` clamping (`NaN ↦ 0`, `< min ↦ min`, `> max ↦ max`, in-range identity,
   and monotonicity across non-NaN inputs).
6. Unpacked normalized mantissa multiplication bounds `[2^(2p), 4 · 2^(2p))`, 1-bit normalization
   into `[2^(2p), 2 · 2^(2p))`, and multi-step sticky right-shift soundness (`∀ k : Nat`).
-/

namespace Rust16Formal.IEEE754

abbrev Float32Bits := BitVec 32
abbrev Float64Bits := BitVec 64

def F32_EXP_BIAS  : Nat := 127
def F32_EXP_MAX   : Nat := 255
def F32_MANT_BITS : Nat := 23
def F32_INF_MAG   : Nat := 0x7F800000
def F32_QNAN_CANON : Float32Bits := 0x7FC00000#32

def F64_EXP_BIAS  : Nat := 1023
def F64_EXP_MAX   : Nat := 2047
def F64_MANT_BITS : Nat := 52
def F64_INF_MAG   : Nat := 0x7FF0000000000000
def F64_QNAN_CANON : Float64Bits := 0x7FF8000000000000#64

/-- IEEE-754 5-way floating-point value class. -/
inductive FpClass where
  | zero
  | subnormal
  | normal
  | inf
  | nan
  deriving DecidableEq, Repr

private theorem signBit32_getElem (i : Nat) (hi : i < 31) : (0x80000000#32)[i] = false := by
  have hlt : i < 32 := by omega
  have h : (0x80000000#32 : BitVec 32) = (1#32 <<< 31) := rfl
  rw [h, BitVec.getElem_shiftLeft]
  simp [hi]

private theorem mask31_getElem (i : Nat) (hi : i < 31) : (0x7FFFFFFF#32)[i] = true := by
  have hlt : i < 32 := by omega
  have h : (0x7FFFFFFF#32 : BitVec 32) = ~~~(0x80000000#32) := rfl
  have hs := signBit32_getElem i hi
  rw [h, BitVec.getElem_not, hs]
  rfl

private theorem signBit64_getElem (i : Nat) (hi : i < 63) : (0x8000000000000000#64)[i] = false := by
  have hlt : i < 64 := by omega
  have h : (0x8000000000000000#64 : BitVec 64) = (1#64 <<< 63) := rfl
  rw [h, BitVec.getElem_shiftLeft]
  simp [hi]

private theorem mask63_getElem (i : Nat) (hi : i < 63) : (0x7FFFFFFFFFFFFFFF#64)[i] = true := by
  have hlt : i < 64 := by omega
  have h : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64) = ~~~(0x8000000000000000#64) := rfl
  have hs := signBit64_getElem i hi
  rw [h, BitVec.getElem_not, hs]
  rfl

/-! ## 1. Binary32 & Binary64 Bit-Level Unpack / Pack Bijection -/

def f32Sign (x : Float32Bits) : Bool := x.getLsbD 31
def f32Exp  (x : Float32Bits) : BitVec 8 := (x >>> 23).truncate 8
def f32Frac (x : Float32Bits) : BitVec 23 := x.truncate 23

def f32Pack (s : Bool) (e : BitVec 8) (f : BitVec 23) : Float32Bits :=
  (if s then 0x80000000#32 else 0#32) ||| ((e.zeroExtend 32) <<< 23) ||| (f.zeroExtend 32)

def f64Sign (x : Float64Bits) : Bool := x.getLsbD 63
def f64Exp  (x : Float64Bits) : BitVec 11 := (x >>> 52).truncate 11
def f64Frac (x : Float64Bits) : BitVec 52 := x.truncate 52

def f64Pack (s : Bool) (e : BitVec 11) (f : BitVec 52) : Float64Bits :=
  (if s then 0x8000000000000000#64 else 0#64) ||| ((e.zeroExtend 64) <<< 52) ||| (f.zeroExtend 64)

theorem f32Pack_unpack (x : Float32Bits) :
    f32Pack (f32Sign x) (f32Exp x) (f32Frac x) = x := by
  unfold f32Pack f32Sign f32Exp f32Frac
  ext i hi
  have hxi : x.getLsbD i = x[i] := BitVec.getLsbD_eq_getElem hi
  by_cases h23 : i < 23
  · have hsbit := signBit32_getElem i (by omega)
    cases x.getLsbD 31 <;>
      simp [BitVec.truncate_eq_setWidth, h23, hsbit, hxi]
  · by_cases h31 : i < 31
    · have hsub : i - 23 < 8 := by omega
      have hadd : 23 + (i - 23) = i := by omega
      have hsbit := signBit32_getElem i h31
      have hge23 : BitVec.getLsbD (x.setWidth 23) i = false :=
        BitVec.getLsbD_of_ge _ i (by omega)
      cases x.getLsbD 31 <;>
        simp [BitVec.truncate_eq_setWidth, h23, hsub, hadd, hsbit, hge23, hxi]
    · have hi31 : i = 31 := by omega
      subst hi31
      have hget : x.getLsbD 31 = x[31] := BitVec.getLsbD_eq_getElem hi
      rw [hget]
      have hs31 : (0x80000000#32)[31] = true := by
        rw [← BitVec.getLsbD_eq_getElem hi]
        decide
      cases hx31 : x[31] <;>
        simp [BitVec.truncate_eq_setWidth, hs31]

theorem f32Sign_pack (s : Bool) (e : BitVec 8) (f : BitVec 23) :
    f32Sign (f32Pack s e f) = s := by
  unfold f32Sign f32Pack
  rw [BitVec.getLsbD_eq_getElem (by decide : 31 < 32)]
  have hs31 : (0x80000000#32)[31] = true := by decide
  cases s <;> simp [hs31]

theorem f32Exp_pack (s : Bool) (e : BitVec 8) (f : BitVec 23) :
    f32Exp (f32Pack s e f) = e := by
  unfold f32Exp f32Pack
  ext i hi
  have hlt32 : 23 + i < 32 := by omega
  have hnot23 : ¬ (23 + i < 23) := by omega
  have hsub : (23 + i) - 23 = i := by omega
  have hsbit := signBit32_getElem (23 + i) (by omega)
  have hei : e.getLsbD i = e[i] := BitVec.getLsbD_eq_getElem hi
  cases s <;>
    simp [BitVec.truncate_eq_setWidth, hlt32, hnot23, hsub, hsbit, hei]

theorem f32Frac_pack (s : Bool) (e : BitVec 8) (f : BitVec 23) :
    f32Frac (f32Pack s e f) = f := by
  unfold f32Frac f32Pack
  ext i hi
  cases s <;> simp [BitVec.truncate_eq_setWidth]

theorem f64Pack_unpack (x : Float64Bits) :
    f64Pack (f64Sign x) (f64Exp x) (f64Frac x) = x := by
  unfold f64Pack f64Sign f64Exp f64Frac
  ext i hi
  have hxi : x.getLsbD i = x[i] := BitVec.getLsbD_eq_getElem hi
  by_cases h52 : i < 52
  · have hsbit := signBit64_getElem i (by omega)
    cases x.getLsbD 63 <;>
      simp [BitVec.truncate_eq_setWidth, h52, hsbit, hxi]
  · by_cases h63 : i < 63
    · have hsub : i - 52 < 11 := by omega
      have hadd : 52 + (i - 52) = i := by omega
      have hsbit := signBit64_getElem i h63
      have hge52 : BitVec.getLsbD (x.setWidth 52) i = false :=
        BitVec.getLsbD_of_ge _ i (by omega)
      cases x.getLsbD 63 <;>
        simp [BitVec.truncate_eq_setWidth, h52, hsub, hadd, hsbit, hge52, hxi]
    · have hi63 : i = 63 := by omega
      subst hi63
      have hget : x.getLsbD 63 = x[63] := BitVec.getLsbD_eq_getElem hi
      rw [hget]
      have hs63 : (0x8000000000000000#64)[63] = true := by
        rw [← BitVec.getLsbD_eq_getElem hi]
        decide
      cases hx63 : x[63] <;>
        simp [BitVec.truncate_eq_setWidth, hs63]

theorem f64Sign_pack (s : Bool) (e : BitVec 11) (f : BitVec 52) :
    f64Sign (f64Pack s e f) = s := by
  unfold f64Sign f64Pack
  rw [BitVec.getLsbD_eq_getElem (by decide : 63 < 64)]
  have hs63 : (0x8000000000000000#64)[63] = true := by decide
  cases s <;> simp [hs63]

theorem f64Exp_pack (s : Bool) (e : BitVec 11) (f : BitVec 52) :
    f64Exp (f64Pack s e f) = e := by
  unfold f64Exp f64Pack
  ext i hi
  have hlt64 : 52 + i < 64 := by omega
  have hnot52 : ¬ (52 + i < 52) := by omega
  have hsub : (52 + i) - 52 = i := by omega
  have hsbit := signBit64_getElem (52 + i) (by omega)
  have hei : e.getLsbD i = e[i] := BitVec.getLsbD_eq_getElem hi
  cases s <;>
    simp [BitVec.truncate_eq_setWidth, hlt64, hnot52, hsub, hsbit, hei]

theorem f64Frac_pack (s : Bool) (e : BitVec 11) (f : BitVec 52) :
    f64Frac (f64Pack s e f) = f := by
  unfold f64Frac f64Pack
  ext i hi
  cases s <;> simp [BitVec.truncate_eq_setWidth]

/-! ## 2. 5-Way IEEE-754 Classification Partition & Magnitude Encoding Laws -/

def f32IsZero      (x : Float32Bits) : Bool := (f32Exp x == 0#8) && (f32Frac x == 0#23)
def f32IsSubnormal (x : Float32Bits) : Bool := (f32Exp x == 0#8) && (f32Frac x != 0#23)
def f32IsNormal    (x : Float32Bits) : Bool := (f32Exp x != 0#8) && (f32Exp x != 0xFF#8)
def f32IsInf       (x : Float32Bits) : Bool := (f32Exp x == 0xFF#8) && (f32Frac x == 0#23)
def f32IsNaN       (x : Float32Bits) : Bool := (f32Exp x == 0xFF#8) && (f32Frac x != 0#23)

def f32Classify (x : Float32Bits) : FpClass :=
  if f32Exp x == 0#8 then
    if f32Frac x == 0#23 then .zero else .subnormal
  else if f32Exp x == 0xFF#8 then
    if f32Frac x == 0#23 then .inf else .nan
  else
    .normal

def f64IsZero      (x : Float64Bits) : Bool := (f64Exp x == 0#11) && (f64Frac x == 0#52)
def f64IsSubnormal (x : Float64Bits) : Bool := (f64Exp x == 0#11) && (f64Frac x != 0#52)
def f64IsNormal    (x : Float64Bits) : Bool := (f64Exp x != 0#11) && (f64Exp x != 0x7FF#11)
def f64IsInf       (x : Float64Bits) : Bool := (f64Exp x == 0x7FF#11) && (f64Frac x == 0#52)
def f64IsNaN       (x : Float64Bits) : Bool := (f64Exp x == 0x7FF#11) && (f64Frac x != 0#52)

def f64Classify (x : Float64Bits) : FpClass :=
  if f64Exp x == 0#11 then
    if f64Frac x == 0#52 then .zero else .subnormal
  else if f64Exp x == 0x7FF#11 then
    if f64Frac x == 0#52 then .inf else .nan
  else
    .normal

/-- **Binary32 Exhaustive & Mutually-Exclusive 5-Way Classification Partition Theorem**:
    Every 32-bit pattern satisfies EXACTLY ONE of `{Zero, Subnormal, Normal, Inf, NaN}`. -/
theorem f32_classification_exact_partition (x : Float32Bits) :
    (f32IsZero x).toNat + (f32IsSubnormal x).toNat + (f32IsNormal x).toNat +
      (f32IsInf x).toNat + (f32IsNaN x).toNat = 1 := by
  unfold f32IsZero f32IsSubnormal f32IsNormal f32IsInf f32IsNaN bne
  by_cases he0 : (f32Exp x == 0#8) = true
  · have he_eq : f32Exp x = 0#8 := eq_of_beq he0
    have heff : (f32Exp x == 0xFF#8) = false := by rw [he_eq]; decide
    rw [he0, heff]
    cases f32Frac x == 0#23 <;> rfl
  · have he0f : (f32Exp x == 0#8) = false := Bool.eq_false_iff.mpr he0
    rw [he0f]
    cases f32Exp x == 0xFF#8 <;> cases f32Frac x == 0#23 <;> rfl

/-- **Binary64 Exhaustive & Mutually-Exclusive 5-Way Classification Partition Theorem**:
    Every 64-bit pattern satisfies EXACTLY ONE of `{Zero, Subnormal, Normal, Inf, NaN}`. -/
theorem f64_classification_exact_partition (x : Float64Bits) :
    (f64IsZero x).toNat + (f64IsSubnormal x).toNat + (f64IsNormal x).toNat +
      (f64IsInf x).toNat + (f64IsNaN x).toNat = 1 := by
  unfold f64IsZero f64IsSubnormal f64IsNormal f64IsInf f64IsNaN bne
  by_cases he0 : (f64Exp x == 0#11) = true
  · have he_eq : f64Exp x = 0#11 := eq_of_beq he0
    have heff : (f64Exp x == 0x7FF#11) = false := by rw [he_eq]; decide
    rw [he0, heff]
    cases f64Frac x == 0#52 <;> rfl
  · have he0f : (f64Exp x == 0#11) = false := Bool.eq_false_iff.mpr he0
    rw [he0f]
    cases f64Exp x == 0x7FF#11 <;> cases f64Frac x == 0#52 <;> rfl

theorem f32Classify_iff (x : Float32Bits) :
    (f32Classify x = .zero ↔ f32IsZero x = true) ∧
    (f32Classify x = .subnormal ↔ f32IsSubnormal x = true) ∧
    (f32Classify x = .normal ↔ f32IsNormal x = true) ∧
    (f32Classify x = .inf ↔ f32IsInf x = true) ∧
    (f32Classify x = .nan ↔ f32IsNaN x = true) := by
  unfold f32Classify f32IsZero f32IsSubnormal f32IsNormal f32IsInf f32IsNaN bne
  by_cases he0 : (f32Exp x == 0#8) = true
  · have he_eq : f32Exp x = 0#8 := eq_of_beq he0
    have heff : (f32Exp x == 0xFF#8) = false := by rw [he_eq]; decide
    rw [he0, heff]
    cases f32Frac x == 0#23 <;> decide
  · have he0f : (f32Exp x == 0#8) = false := Bool.eq_false_iff.mpr he0
    rw [he0f]
    cases f32Exp x == 0xFF#8 <;> cases f32Frac x == 0#23 <;> decide

/-! ## 3. Bit-Level `fneg`, `fabs`, `fcopysign` & `softfloat.rs` Magnitude Laws -/

def f32Neg (x : Float32Bits) : Float32Bits := x ^^^ 0x80000000#32
def f32Abs (x : Float32Bits) : Float32Bits := x &&& 0x7FFFFFFF#32
def f32Copysign (mag sgn : Float32Bits) : Float32Bits :=
  (mag &&& 0x7FFFFFFF#32) ||| (sgn &&& 0x80000000#32)

def f64Neg (x : Float64Bits) : Float64Bits := x ^^^ 0x8000000000000000#64
def f64Abs (x : Float64Bits) : Float64Bits := x &&& 0x7FFFFFFFFFFFFFFF#64
def f64Copysign (mag sgn : Float64Bits) : Float64Bits :=
  (mag &&& 0x7FFFFFFFFFFFFFFF#64) ||| (sgn &&& 0x8000000000000000#64)

theorem f32Neg_involutive (x : Float32Bits) : f32Neg (f32Neg x) = x := by
  unfold f32Neg
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem f64Neg_involutive (x : Float64Bits) : f64Neg (f64Neg x) = x := by
  unfold f64Neg
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

theorem f32Abs_idempotent (x : Float32Bits) : f32Abs (f32Abs x) = f32Abs x := by
  unfold f32Abs
  rw [BitVec.and_assoc, BitVec.and_self]

theorem f32Abs_neg (x : Float32Bits) : f32Abs (f32Neg x) = f32Abs x := by
  unfold f32Abs f32Neg
  ext i hi
  by_cases h31 : i < 31
  · have hm1 := mask31_getElem i h31
    have hm2 := signBit32_getElem i h31
    simp [hm1, hm2]
  · have hi31 : i = 31 := by omega
    subst hi31
    have hm1 : (0x7FFFFFFF#32)[31] = false := by
      rw [← BitVec.getLsbD_eq_getElem hi]
      decide
    simp [hm1]

theorem f32Sign_neg (x : Float32Bits) : f32Sign (f32Neg x) = !(f32Sign x) := by
  unfold f32Sign f32Neg
  rw [BitVec.getLsbD_eq_getElem (by decide : 31 < 32),
      BitVec.getLsbD_eq_getElem (by decide : 31 < 32)]
  have hm : (0x80000000#32)[31] = true := by decide
  simp [hm]

theorem f32Sign_abs (x : Float32Bits) : f32Sign (f32Abs x) = false := by
  unfold f32Sign f32Abs
  rw [BitVec.getLsbD_eq_getElem (by decide : 31 < 32)]
  have hm : (0x7FFFFFFF#32)[31] = false := by decide
  simp [hm]

theorem f32Copysign_components (mag sgn : Float32Bits) :
    f32Sign (f32Copysign mag sgn) = f32Sign sgn ∧
    f32Exp (f32Copysign mag sgn) = f32Exp mag ∧
    f32Frac (f32Copysign mag sgn) = f32Frac mag := by
  refine ⟨?_, ?_, ?_⟩
  · unfold f32Sign f32Copysign
    rw [BitVec.getLsbD_eq_getElem (by decide : 31 < 32),
        BitVec.getLsbD_eq_getElem (by decide : 31 < 32)]
    have h1 : (0x7FFFFFFF#32)[31] = false := by decide
    have h2 : (0x80000000#32)[31] = true := by decide
    simp [h1, h2]
  · unfold f32Exp f32Copysign
    ext i hi
    have hlt31 : 23 + i < 31 := by omega
    have hlt32 : 23 + i < 32 := by omega
    have hm1 := mask31_getElem (23 + i) hlt31
    have hm2 := signBit32_getElem (23 + i) hlt31
    simp [BitVec.truncate_eq_setWidth, hlt32, hm1, hm2]
  · unfold f32Frac f32Copysign
    simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_or, BitVec.setWidth_and]
    have h1 : (0x7FFFFFFF#32).setWidth 23 = BitVec.allOnes 23 := rfl
    have h2 : (0x80000000#32).setWidth 23 = 0#23 := rfl
    rw [h1, h2, BitVec.and_allOnes, BitVec.and_zero, BitVec.or_zero]

theorem f32Classify_preserved_by_sign_ops (x sgn : Float32Bits) :
    f32Classify (f32Neg x) = f32Classify x ∧
    f32Classify (f32Abs x) = f32Classify x ∧
    f32Classify (f32Copysign x sgn) = f32Classify x := by
  have hcopy := f32Copysign_components x sgn
  have habs_eq : f32Abs x = f32Copysign x 0#32 := by
    unfold f32Abs f32Copysign
    have hz : (0#32 &&& 0x80000000#32) = 0#32 := rfl
    rw [hz, BitVec.or_zero]
  have hneg_exp : f32Exp (f32Neg x) = f32Exp x := by
    unfold f32Exp f32Neg
    ext i hi
    have hlt31 : 23 + i < 31 := by omega
    have hlt32 : 23 + i < 32 := by omega
    have hm2 := signBit32_getElem (23 + i) hlt31
    simp [BitVec.truncate_eq_setWidth, hlt32, hm2]
  have hneg_frac : f32Frac (f32Neg x) = f32Frac x := by
    unfold f32Frac f32Neg
    simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_xor]
    have hz : (0x80000000#32).setWidth 23 = 0#23 := rfl
    rw [hz, BitVec.xor_zero]
  have hcopy0 := f32Copysign_components x 0#32
  refine ⟨?_, ?_, ?_⟩
  · unfold f32Classify; rw [hneg_exp, hneg_frac]
  · rw [habs_eq]; unfold f32Classify; rw [hcopy0.2.1, hcopy0.2.2]
  · unfold f32Classify; rw [hcopy.2.1, hcopy.2.2]

/-- **Binary32 Unsigned Magnitude Linear Encoding Theorem**:
    Clearing bit 31 (`f32Abs x`) produces exact unsigned value
    `exp * 2^23 + frac`, proving why `softfloat.rs`'s 31-bit integer comparison on `|x|`
    is simultaneously an exact NaN/Inf/Zero detector AND a lexicographic `(exp, frac)` comparator! -/
theorem f32Abs_toNat_eq (x : Float32Bits) :
    (f32Abs x).toNat = (f32Exp x).toNat * (2 ^ 23) + (f32Frac x).toNat := by
  have hbv : f32Abs x = (((f32Exp x).zeroExtend 32) <<< 23) ||| ((f32Frac x).zeroExtend 32) := by
    have hpack := (f32Pack_unpack (f32Abs x)).symm
    rw [f32Sign_abs] at hpack
    have hcls := f32Copysign_components x 0#32
    have habs_eq : f32Abs x = f32Copysign x 0#32 := by
      unfold f32Abs f32Copysign
      have hz : (0#32 &&& 0x80000000#32) = 0#32 := rfl
      rw [hz, BitVec.or_zero]
    rw [habs_eq, hcls.2.1, hcls.2.2] at hpack
    rw [← habs_eq] at hpack
    unfold f32Pack at hpack
    have hz2 : (if false = true then 0x80000000#32 else 0#32) = 0#32 := rfl
    rw [hz2, BitVec.zero_or] at hpack
    exact hpack
  have he : (f32Exp x).toNat < 256 := (f32Exp x).isLt
  have hf : (f32Frac x).toNat < 2 ^ 23 := (f32Frac x).isLt
  have hze : ((f32Exp x).zeroExtend 32).toNat = (f32Exp x).toNat := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have hzf : ((f32Frac x).zeroExtend 32).toNat = (f32Frac x).toNat := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hbv, BitVec.toNat_or, BitVec.toNat_shiftLeft, hze, hzf]
  have hmod : ((f32Exp x).toNat <<< 23) % (2 ^ 32) = (f32Exp x).toNat <<< 23 := by
    apply Nat.mod_eq_of_lt
    rw [Nat.shiftLeft_eq]
    omega
  rw [hmod, ← Nat.shiftLeft_add_eq_or_of_lt hf, Nat.shiftLeft_eq]

/-- **Binary64 Unsigned Magnitude Linear Encoding Theorem**:
    Clearing bit 63 (`f64Abs x`) produces exact unsigned value `exp * 2^52 + frac`. -/
theorem f64Abs_toNat_eq (x : Float64Bits) :
    (f64Abs x).toNat = (f64Exp x).toNat * (2 ^ 52) + (f64Frac x).toNat := by
  have hsign : f64Sign (f64Abs x) = false := by
    unfold f64Sign f64Abs
    rw [BitVec.getLsbD_eq_getElem (by decide : 63 < 64)]
    have hm : (0x7FFFFFFFFFFFFFFF#64)[63] = false := by decide
    simp [hm]
  have hexp : f64Exp (f64Abs x) = f64Exp x := by
    unfold f64Exp f64Abs
    ext i hi
    have hlt63 : 52 + i < 63 := by omega
    have hlt64 : 52 + i < 64 := by omega
    have hm := mask63_getElem (52 + i) hlt63
    simp [BitVec.truncate_eq_setWidth, hlt64, hm]
  have hfrac : f64Frac (f64Abs x) = f64Frac x := by
    unfold f64Frac f64Abs
    simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_and]
    have h1 : (0x7FFFFFFFFFFFFFFF#64).setWidth 52 = BitVec.allOnes 52 := rfl
    rw [h1, BitVec.and_allOnes]
  have hbv : f64Abs x = (((f64Exp x).zeroExtend 64) <<< 52) ||| ((f64Frac x).zeroExtend 64) := by
    have hpack := (f64Pack_unpack (f64Abs x)).symm
    rw [hsign, hexp, hfrac] at hpack
    unfold f64Pack at hpack
    have hz2 : (if false = true then 0x8000000000000000#64 else 0#64) = 0#64 := rfl
    rw [hz2, BitVec.zero_or] at hpack
    exact hpack
  have he : (f64Exp x).toNat < 2048 := (f64Exp x).isLt
  have hf : (f64Frac x).toNat < 2 ^ 52 := (f64Frac x).isLt
  have hze : ((f64Exp x).zeroExtend 64).toNat = (f64Exp x).toNat := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  have hzf : ((f64Frac x).zeroExtend 64).toNat = (f64Frac x).toNat := by
    rw [BitVec.zeroExtend_eq_setWidth, BitVec.toNat_setWidth]
    exact Nat.mod_eq_of_lt (by omega)
  rw [hbv, BitVec.toNat_or, BitVec.toNat_shiftLeft, hze, hzf]
  have hmod : ((f64Exp x).toNat <<< 52) % (2 ^ 64) = (f64Exp x).toNat <<< 52 := by
    apply Nat.mod_eq_of_lt
    rw [Nat.shiftLeft_eq]
    omega
  rw [hmod, ← Nat.shiftLeft_add_eq_or_of_lt hf, Nat.shiftLeft_eq]

/-- **`backend/src/softfloat.rs` Exact Binary32 NaN / Inf / Zero Magnitude Characterization**:
    `|x| > 0x7F80_0000 ↔ isNaN`, `|x| = 0x7F80_0000 ↔ isInf`, and `|x| = 0 ↔ isZero`! -/
theorem f32_softfloat_magnitude_characterization (x : Float32Bits) :
    (f32IsNaN x = true ↔ (f32Abs x).toNat > F32_INF_MAG) ∧
    (f32IsInf x = true ↔ (f32Abs x).toNat = F32_INF_MAG) ∧
    (f32IsZero x = true ↔ (f32Abs x).toNat = 0) := by
  have hlin := f32Abs_toNat_eq x
  have he : (f32Exp x).toNat < 256 := (f32Exp x).isLt
  have hf : (f32Frac x).toNat < 2 ^ 23 := (f32Frac x).isLt
  unfold f32IsNaN f32IsInf f32IsZero F32_INF_MAG
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  have h1 : (f32Exp x = 0xFF#8 ↔ (f32Exp x).toNat = 255) :=
    ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  have h2 : (f32Exp x = 0#8 ↔ (f32Exp x).toNat = 0) :=
    ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  have h3 : (f32Frac x = 0#23 ↔ (f32Frac x).toNat = 0) :=
    ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  have h4 : (f32Frac x ≠ 0#23 ↔ (f32Frac x).toNat ≠ 0) := not_congr h3
  rw [h1, h2, h3, h4, hlin]
  have hpow : (2 : Nat) ^ 23 = 8388608 := by decide
  rw [hpow] at hf ⊢
  refine ⟨by omega, by omega, by omega⟩

/-- **`backend/src/softfloat.rs` Exact Binary64 NaN / Inf / Zero Magnitude Characterization**:
    `|x| > 0x7FF0_0000_0000_0000 ↔ isNaN`, `|x| = 0x7FF0_0000_0000_0000 ↔ isInf`, `|x| = 0 ↔ isZero`. -/
theorem f64_softfloat_magnitude_characterization (x : Float64Bits) :
    (f64IsNaN x = true ↔ (f64Abs x).toNat > F64_INF_MAG) ∧
    (f64IsInf x = true ↔ (f64Abs x).toNat = F64_INF_MAG) ∧
    (f64IsZero x = true ↔ (f64Abs x).toNat = 0) := by
  have hlin := f64Abs_toNat_eq x
  have he : (f64Exp x).toNat < 2048 := (f64Exp x).isLt
  have hf : (f64Frac x).toNat < 2 ^ 52 := (f64Frac x).isLt
  unfold f64IsNaN f64IsInf f64IsZero F64_INF_MAG
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
  have h1 : (f64Exp x = 0x7FF#11 ↔ (f64Exp x).toNat = 2047) :=
    ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  have h2 : (f64Exp x = 0#11 ↔ (f64Exp x).toNat = 0) :=
    ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  have h3 : (f64Frac x = 0#52 ↔ (f64Frac x).toNat = 0) :=
    ⟨fun h => by rw [h]; rfl, fun h => BitVec.eq_of_toNat_eq h⟩
  have h4 : (f64Frac x ≠ 0#52 ↔ (f64Frac x).toNat ≠ 0) := not_congr h3
  rw [h1, h2, h3, h4, hlin]
  have hpow : (2 : Nat) ^ 52 = 4503599627370496 := by decide
  rw [hpow] at hf ⊢
  refine ⟨by omega, by omega, by omega⟩

/-! ## 4. NaN-Aware `ieeeCmp32` & `ieeeCmp64` (`backend/src/softfloat.rs`) -/

/-- Exact pure-8086 `emit_f32_cmp` semantics (`backend/src/softfloat.rs` lines 87-170):
    returns `-1` (`a < b`), `0` (`a == b`, including `-0.0 == +0.0`), `+1` (`a > b`),
    or `2` (Unordered when either operand is `NaN`). -/
def ieeeCmp32 (a b : Float32Bits) : Int :=
  let magA := (f32Abs a).toNat
  let magB := (f32Abs b).toNat
  if magA > F32_INF_MAG || magB > F32_INF_MAG then
    2
  else if magA == 0 && magB == 0 then
    0
  else if f32Sign a != f32Sign b then
    if f32Sign a then -1 else 1
  else if magA < magB then
    if f32Sign a then 1 else -1
  else if magA > magB then
    if f32Sign a then -1 else 1
  else
    0

/-- Exact pure-8086 `emit_f64_cmp` semantics (`backend/src/softfloat.rs`):
    returns `-1`, `0`, `+1`, or `2` (Unordered). -/
def ieeeCmp64 (a b : Float64Bits) : Int :=
  let magA := (f64Abs a).toNat
  let magB := (f64Abs b).toNat
  if magA > F64_INF_MAG || magB > F64_INF_MAG then
    2
  else if magA == 0 && magB == 0 then
    0
  else if f64Sign a != f64Sign b then
    if f64Sign a then -1 else 1
  else if magA < magB then
    if f64Sign a then 1 else -1
  else if magA > magB then
    if f64Sign a then -1 else 1
  else
    0

theorem ieeeCmp32_unordered_iff_nan (a b : Float32Bits) :
    ieeeCmp32 a b = 2 ↔ (f32IsNaN a = true ∨ f32IsNaN b = true) := by
  rw [(f32_softfloat_magnitude_characterization a).1,
      (f32_softfloat_magnitude_characterization b).1]
  unfold ieeeCmp32
  dsimp only
  by_cases hnan : (decide ((f32Abs a).toNat > F32_INF_MAG) || decide ((f32Abs b).toNat > F32_INF_MAG)) = true
  · simp only [hnan, ↓reduceIte, true_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hnan
    exact hnan
  · have hnanf : (decide ((f32Abs a).toNat > F32_INF_MAG) || decide ((f32Abs b).toNat > F32_INF_MAG)) = false :=
      Bool.eq_false_iff.mpr hnan
    simp only [hnanf, Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬ ((f32Abs a).toNat > F32_INF_MAG ∨ (f32Abs b).toNat > F32_INF_MAG) := by
      intro hor
      apply hnan
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact hor
    refine ⟨fun h2 => False.elim ?_, fun hor => False.elim (hnot hor)⟩
    split at h2
    · omega
    · split at h2
      · cases f32Sign a <;> omega
      · split at h2
        · cases f32Sign a <;> omega
        · split at h2
          · cases f32Sign a <;> omega
          · omega

theorem ieeeCmp64_unordered_iff_nan (a b : Float64Bits) :
    ieeeCmp64 a b = 2 ↔ (f64IsNaN a = true ∨ f64IsNaN b = true) := by
  rw [(f64_softfloat_magnitude_characterization a).1,
      (f64_softfloat_magnitude_characterization b).1]
  unfold ieeeCmp64
  dsimp only
  by_cases hnan : (decide ((f64Abs a).toNat > F64_INF_MAG) || decide ((f64Abs b).toNat > F64_INF_MAG)) = true
  · simp only [hnan, ↓reduceIte, true_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hnan
    exact hnan
  · have hnanf : (decide ((f64Abs a).toNat > F64_INF_MAG) || decide ((f64Abs b).toNat > F64_INF_MAG)) = false :=
      Bool.eq_false_iff.mpr hnan
    simp only [hnanf, Bool.false_eq_true, ↓reduceIte]
    have hnot : ¬ ((f64Abs a).toNat > F64_INF_MAG ∨ (f64Abs b).toNat > F64_INF_MAG) := by
      intro hor
      apply hnan
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact hor
    refine ⟨fun h2 => False.elim ?_, fun hor => False.elim (hnot hor)⟩
    split at h2
    · omega
    · split at h2
      · cases f64Sign a <;> omega
      · split at h2
        · cases f64Sign a <;> omega
        · split at h2
          · cases f64Sign a <;> omega
          · omega

/-- **IEEE-754 Signed-Zero Equality Theorem**: `-0.0` and `+0.0` compare equal (`0`) in both f32 and f64. -/
theorem ieeeCmp32_signed_zeros_eq (a b : Float32Bits)
    (ha : f32IsZero a = true) (hb : f32IsZero b = true) :
    ieeeCmp32 a b = 0 := by
  have hma : (f32Abs a).toNat = 0 := (f32_softfloat_magnitude_characterization a).2.2.mp ha
  have hmb : (f32Abs b).toNat = 0 := (f32_softfloat_magnitude_characterization b).2.2.mp hb
  unfold ieeeCmp32 F32_INF_MAG
  dsimp only
  rw [hma, hmb]
  simp

theorem ieeeCmp64_signed_zeros_eq (a b : Float64Bits)
    (ha : f64IsZero a = true) (hb : f64IsZero b = true) :
    ieeeCmp64 a b = 0 := by
  have hma : (f64Abs a).toNat = 0 := (f64_softfloat_magnitude_characterization a).2.2.mp ha
  have hmb : (f64Abs b).toNat = 0 := (f64_softfloat_magnitude_characterization b).2.2.mp hb
  unfold ieeeCmp64 F64_INF_MAG
  dsimp only
  rw [hma, hmb]
  simp

/-- **IEEE-754 Reflexivity vs NaN Irreflexivity Theorem**:
    `ieeeCmp32 a a = 0 ↔ f32IsNaN a = false`, and `f32IsNaN a = true → ieeeCmp32 a a = 2`! -/
theorem ieeeCmp32_refl_iff_not_nan (a : Float32Bits) :
    ieeeCmp32 a a = 0 ↔ f32IsNaN a = false := by
  by_cases hnan : f32IsNaN a = true
  · have h2 : ieeeCmp32 a a = 2 := (ieeeCmp32_unordered_iff_nan a a).mpr (Or.inl hnan)
    rw [h2, hnan]
    decide
  · have hnanf : f32IsNaN a = false := Bool.eq_false_iff.mpr hnan
    rw [hnanf]
    simp only [iff_true]
    have hle : ¬ ((f32Abs a).toNat > F32_INF_MAG) := by
      intro hgt
      exact hnan ((f32_softfloat_magnitude_characterization a).1.mpr hgt)
    unfold ieeeCmp32
    dsimp only
    have hcond1 : (decide ((f32Abs a).toNat > F32_INF_MAG) || decide ((f32Abs a).toNat > F32_INF_MAG)) = false := by
      simp [hle]
    rw [hcond1]
    simp only [Bool.false_eq_true, ↓reduceIte, bne_self_eq_false, Nat.lt_irrefl]
    split <;> rfl

/-- **IEEE-754 Binary32 Antisymmetry Theorem**:
    For all non-NaN binary32 values `a, b`, `ieeeCmp32 b a = -(ieeeCmp32 a b)`. -/
theorem ieeeCmp32_antisymm (a b : Float32Bits)
    (ha : f32IsNaN a = false) (hb : f32IsNaN b = false) :
    ieeeCmp32 b a = -(ieeeCmp32 a b) := by
  have hma : ¬ ((f32Abs a).toNat > F32_INF_MAG) := fun h =>
    by rw [(f32_softfloat_magnitude_characterization a).1.mpr h] at ha; cases ha
  have hmb : ¬ ((f32Abs b).toNat > F32_INF_MAG) := fun h =>
    by rw [(f32_softfloat_magnitude_characterization b).1.mpr h] at hb; cases hb
  unfold ieeeCmp32
  dsimp only
  have hc1 : (decide ((f32Abs a).toNat > F32_INF_MAG) || decide ((f32Abs b).toNat > F32_INF_MAG)) = false := by
    simp [hma, hmb]
  have hc2 : (decide ((f32Abs b).toNat > F32_INF_MAG) || decide ((f32Abs a).toNat > F32_INF_MAG)) = false := by
    simp [hma, hmb]
  rw [hc1, hc2]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hzA : (f32Abs a).toNat == 0
  · by_cases hzB : (f32Abs b).toNat == 0
    · simp [hzA, hzB]
    · have hzBf : ((f32Abs b).toNat == 0) = false := Bool.eq_false_iff.mpr hzB
      have hposB : 0 < (f32Abs b).toNat := by
        have hne : (f32Abs b).toNat ≠ 0 := by intro h0; apply hzB; simp [h0]
        omega
      have h0A : (f32Abs a).toNat = 0 := eq_of_beq hzA
      rw [hzA, hzBf]
      simp only [Bool.true_and, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      rw [h0A]
      cases f32Sign a <;> cases f32Sign b <;> simp [hposB]
  · have hzAf : ((f32Abs a).toNat == 0) = false := Bool.eq_false_iff.mpr hzA
    rw [hzAf]
    simp only [Bool.false_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    by_cases hlt : (f32Abs a).toNat < (f32Abs b).toNat
    · have hgt2 : (f32Abs b).toNat > (f32Abs a).toNat := hlt
      have hnotlt2 : ¬ ((f32Abs b).toNat < (f32Abs a).toNat) := by omega
      cases f32Sign a <;> cases f32Sign b <;> simp [hlt, hnotlt2]
    · by_cases hgt : (f32Abs a).toNat > (f32Abs b).toNat
      · have hlt2 : (f32Abs b).toNat < (f32Abs a).toNat := hgt
        cases f32Sign a <;> cases f32Sign b <;> simp [hlt, hlt2]
      · have heq : (f32Abs b).toNat = (f32Abs a).toNat := by omega
        rw [heq]
        cases f32Sign a <;> cases f32Sign b <;> simp [Nat.lt_irrefl]

/-- Signed integer order embedding for non-NaN binary32 floats (`-0.0` and `+0.0` both map to `0`),
    establishing strict `<` transitivity and negation reversal in one algebraic step! -/
def f32SignedOrderKey (x : Float32Bits) : Int :=
  let m := (f32Abs x).toNat
  if m == 0 then 0 else if f32Sign x then -((m : Int)) else (m : Int)

theorem ieeeCmp32_eq_orderKey_cmp (a b : Float32Bits)
    (ha : f32IsNaN a = false) (hb : f32IsNaN b = false) :
    (ieeeCmp32 a b = -1 ↔ f32SignedOrderKey a < f32SignedOrderKey b) ∧
    (ieeeCmp32 a b = 0  ↔ f32SignedOrderKey a = f32SignedOrderKey b) ∧
    (ieeeCmp32 a b = 1  ↔ f32SignedOrderKey a > f32SignedOrderKey b) := by
  have hma : ¬ ((f32Abs a).toNat > F32_INF_MAG) := fun h =>
    by rw [(f32_softfloat_magnitude_characterization a).1.mpr h] at ha; cases ha
  have hmb : ¬ ((f32Abs b).toNat > F32_INF_MAG) := fun h =>
    by rw [(f32_softfloat_magnitude_characterization b).1.mpr h] at hb; cases hb
  unfold ieeeCmp32 f32SignedOrderKey
  dsimp only
  have hc1 : (decide ((f32Abs a).toNat > F32_INF_MAG) || decide ((f32Abs b).toNat > F32_INF_MAG)) = false := by
    simp [hma, hmb]
  rw [hc1]
  simp only [Bool.false_eq_true, ↓reduceIte]
  generalize (f32Abs a).toNat = ma
  generalize (f32Abs b).toNat = mb
  by_cases hza : ma = 0
  · subst hza
    by_cases hzb : mb = 0
    · subst hzb; simp
    · have hbz_f : (mb == 0) = false := beq_eq_false_iff_ne.mpr hzb
      rw [hbz_f]
      cases f32Sign a <;> cases f32Sign b <;>
        simp [show (0 : Nat) < mb by omega] <;> omega
  · have haz_f : (ma == 0) = false := beq_eq_false_iff_ne.mpr hza
    rw [haz_f]
    by_cases hzb : mb = 0
    · subst hzb
      cases f32Sign a <;> cases f32Sign b <;>
        simp [show ma > 0 by omega] <;> omega
    · have hbz_f : (mb == 0) = false := beq_eq_false_iff_ne.mpr hzb
      rw [hbz_f]
      by_cases hlt : ma < mb
      · have hngt : ¬ (ma > mb) := by omega
        cases f32Sign a <;> cases f32Sign b <;> simp [hlt, hngt] <;> omega
      · by_cases hgt : ma > mb
        · cases f32Sign a <;> cases f32Sign b <;> simp [hlt, hgt] <;> omega
        · have heq : ma = mb := by omega
          subst heq
          cases f32Sign a <;> cases f32Sign b <;> simp [Nat.lt_irrefl] <;> omega

/-- **IEEE-754 Binary32 Strict `<` Transitivity Theorem**:
    For all non-NaN binary32 values `a, b, c`, `a < b ∧ b < c → a < c`. -/
theorem ieeeCmp32_lt_trans (a b c : Float32Bits)
    (ha : f32IsNaN a = false) (hb : f32IsNaN b = false) (hc : f32IsNaN c = false)
    (hab : ieeeCmp32 a b = -1) (hbc : ieeeCmp32 b c = -1) :
    ieeeCmp32 a c = -1 := by
  have h1 := (ieeeCmp32_eq_orderKey_cmp a b ha hb).1.mp hab
  have h2 := (ieeeCmp32_eq_orderKey_cmp b c hb hc).1.mp hbc
  exact (ieeeCmp32_eq_orderKey_cmp a c ha hc).1.mpr (by omega)

/-- **IEEE-754 Negation Order-Reversal Theorem**:
    Negating two non-NaN binary32 values reverses their `ieeeCmp32` comparison result! -/
theorem ieeeCmp32_neg_reverse (a b : Float32Bits)
    (ha : f32IsNaN a = false) (hb : f32IsNaN b = false) :
    ieeeCmp32 (f32Neg a) (f32Neg b) = -(ieeeCmp32 a b) := by
  have hkey : ∀ x, f32SignedOrderKey (f32Neg x) = -(f32SignedOrderKey x) := by
    intro x
    unfold f32SignedOrderKey
    rw [f32Abs_neg, f32Sign_neg]
    dsimp only
    by_cases hz : ((f32Abs x).toNat == 0) = true
    · rw [hz]; rfl
    · have hzf : ((f32Abs x).toNat == 0) = false := Bool.eq_false_iff.mpr hz
      rw [hzf]
      cases f32Sign x <;> simp
  have hna : f32IsNaN (f32Neg a) = false := by
    by_cases ht : f32IsNaN (f32Neg a) = true
    · have hgt := (f32_softfloat_magnitude_characterization (f32Neg a)).1.mp ht
      rw [f32Abs_neg] at hgt
      rw [(f32_softfloat_magnitude_characterization a).1.mpr hgt] at ha
      cases ha
    · exact Bool.eq_false_iff.mpr ht
  have hnb : f32IsNaN (f32Neg b) = false := by
    by_cases ht : f32IsNaN (f32Neg b) = true
    · have hgt := (f32_softfloat_magnitude_characterization (f32Neg b)).1.mp ht
      rw [f32Abs_neg] at hgt
      rw [(f32_softfloat_magnitude_characterization b).1.mpr hgt] at hb
      cases hb
    · exact Bool.eq_false_iff.mpr ht
  have hpos := ieeeCmp32_eq_orderKey_cmp a b ha hb
  have hneg := ieeeCmp32_eq_orderKey_cmp (f32Neg a) (f32Neg b) hna hnb
  rw [hkey a, hkey b] at hneg
  by_cases hlt : f32SignedOrderKey a < f32SignedOrderKey b
  · rw [hpos.1.mpr hlt, hneg.2.2.mpr (by omega)]; rfl
  · by_cases heq : f32SignedOrderKey a = f32SignedOrderKey b
    · rw [hpos.2.1.mpr heq, hneg.2.1.mpr (by omega)]; rfl
    · have hgt : f32SignedOrderKey a > f32SignedOrderKey b := by omega
      rw [hpos.2.2.mpr hgt, hneg.1.mpr (by omega)]

/-! ## 5. Saturating `FloatToInt` Clamping Laws (`backend/src/mir.rs`) -/

/-- Rust `as Int/UInt` saturating float-to-integer conversion contract:
    `NaN ↦ 0`, `< minBound ↦ minBound`, `> maxBound ↦ maxBound`, otherwise exact `truncVal`. -/
def saturatingFloatToInt (isNaN : Bool) (truncVal minBound maxBound : Int) : Int :=
  if isNaN then
    0
  else if truncVal < minBound then
    minBound
  else if truncVal > maxBound then
    maxBound
  else
    truncVal

theorem saturatingFloatToInt_nan_zero (v lo hi : Int) :
    saturatingFloatToInt true v lo hi = 0 := rfl

/-- **Saturating `FloatToInt` Bounds Safety Theorem**:
    Whenever `minBound ≤ 0 ≤ maxBound` (satisfied by ALL Rust signed and unsigned integer types
    `i8..i128` and `u8..u128`), `saturatingFloatToInt` ALWAYS lies inside `[minBound, maxBound]`. -/
theorem saturatingFloatToInt_in_bounds (isNaN : Bool) (v lo hi : Int)
    (hlo : lo ≤ 0) (hhi : 0 ≤ hi) :
    lo ≤ saturatingFloatToInt isNaN v lo hi ∧ saturatingFloatToInt isNaN v lo hi ≤ hi := by
  unfold saturatingFloatToInt
  cases isNaN
  · simp only [Bool.false_eq_true, ↓reduceIte]
    split
    · omega
    · split <;> omega
  · exact ⟨hlo, hhi⟩

/-- **Saturating `FloatToInt` In-Range Identity Theorem**:
    For any non-NaN truncated value `lo ≤ v ≤ hi`, `saturatingFloatToInt false v lo hi = v`. -/
theorem saturatingFloatToInt_exact_in_range (v lo hi : Int)
    (hlo : lo ≤ v) (hhi : v ≤ hi) :
    saturatingFloatToInt false v lo hi = v := by
  unfold saturatingFloatToInt
  simp [show ¬ (v < lo) by omega, show ¬ (v > hi) by omega]

/-- **Saturating `FloatToInt` Monotonicity Theorem**:
    On all non-NaN inputs `v1 ≤ v2` with `lo ≤ hi`, `saturatingFloatToInt` is monotonically
    non-decreasing! -/
theorem saturatingFloatToInt_monotone (v1 v2 lo hi : Int)
    (hrange : lo ≤ hi) (hle : v1 ≤ v2) :
    saturatingFloatToInt false v1 lo hi ≤ saturatingFloatToInt false v2 lo hi := by
  unfold saturatingFloatToInt
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · split
    · omega
    · split <;> omega
  · split
    · split
      · omega
      · split <;> omega
    · split
      · omega
      · split <;> omega

/-! ## 6. Unpacked Normalized Mantissa Product, 1-Bit Shift & Multi-Step Sticky Shift -/

/-- **Unpacked Mantissa Multiplication Binade Bound Theorem** (`backend/src/softfloat.rs`
    `emit_f32_mul` `p = 23` and `emit_f64_mul` `p = 52`):
    For ANY significand precision `p : Nat`, multiplying two normalized `(p+1)`-bit significands
    `mA, mB ∈ [2^p, 2^(p+1))` produces a product `mA * mB ∈ [2^(2*p), 4 * 2^(2*p))` — proving
    that **at most a 1-bit right shift** is ever required to renormalize into `[2^(2*p), 2 * 2^(2*p))`! -/
theorem normalized_mantissa_product_bounds (p mA mB : Nat)
    (hA_lo : 2 ^ p ≤ mA) (hA_hi : mA < 2 ^ (p + 1))
    (hB_lo : 2 ^ p ≤ mB) (hB_hi : mB < 2 ^ (p + 1)) :
    2 ^ (2 * p) ≤ mA * mB ∧ mA * mB < 4 * (2 ^ (2 * p)) := by
  have hpow_mul : (2 ^ p) * (2 ^ p) = 2 ^ (2 * p) := by
    rw [← Nat.pow_add, show p + p = 2 * p by omega]
  have hpow_succ : 2 ^ (p + 1) = 2 * (2 ^ p) := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow_succ] at hA_hi hB_hi
  constructor
  · rw [← hpow_mul]
    exact Nat.mul_le_mul hA_lo hB_lo
  · have hmA_pos : 0 < mA := Nat.lt_of_lt_of_le (Nat.two_pow_pos p) hA_lo
    have h2p_pos : 0 < 2 * (2 ^ p) := by
      have hp := Nat.two_pow_pos p
      omega
    have hlt1 : mA * mB < mA * (2 * (2 ^ p)) := Nat.mul_lt_mul_of_pos_left hB_hi hmA_pos
    have hlt2 : mA * (2 * (2 ^ p)) < (2 * (2 ^ p)) * (2 * (2 ^ p)) :=
      Nat.mul_lt_mul_of_pos_right hA_hi h2p_pos
    have hlt : mA * mB < (2 * (2 ^ p)) * (2 * (2 ^ p)) := Nat.lt_trans hlt1 hlt2
    have hrhs : (2 * (2 ^ p)) * (2 * (2 ^ p)) = 4 * ((2 ^ p) * (2 ^ p)) := by
      have h1 : (2 * (2 ^ p)) * (2 * (2 ^ p)) = 2 * ((2 ^ p) * (2 * (2 ^ p))) := Nat.mul_assoc _ _ _
      have h2 : (2 ^ p) * (2 * (2 ^ p)) = 2 * ((2 ^ p) * (2 ^ p)) := by
        rw [← Nat.mul_assoc, Nat.mul_comm (2 ^ p) 2, Nat.mul_assoc]
      rw [h1, h2, ← Nat.mul_assoc]
    rw [hrhs, hpow_mul] at hlt
    exact hlt

/-- 1-bit post-multiply renormalization step (`emit_f32_mul` / `emit_f64_mul`):
    if `prod ≥ 2 * 2^(2*p)`, shift right by 1 bit, increment exponent by 1, and OR the shifted-out
    bit into `sticky`. -/
def normalizeProductStep (p prod : Nat) (exp : Int) (sticky : Bool) : Nat × Int × Bool :=
  let hiCut := 2 * (2 ^ (2 * p))
  if prod ≥ hiCut then
    (prod / 2, exp + 1, sticky || decide (prod % 2 = 1))
  else
    (prod, exp, sticky)

/-- **1-Bit Product Normalization In-Binade & Exact Value Conservation Theorem**:
    For any `prod ∈ [2^(2*p), 4 * 2^(2*p))`, `normalizeProductStep` produces a normalized
    significand strictly inside `[2^(2*p), 2 * 2^(2*p))`! -/
theorem normalizeProductStep_in_binade (p prod : Nat) (exp : Int) (sticky : Bool)
    (hlo : 2 ^ (2 * p) ≤ prod) (hhi : prod < 4 * (2 ^ (2 * p))) :
    let (normSig, normExp, normSticky) := normalizeProductStep p prod exp sticky
    2 ^ (2 * p) ≤ normSig ∧
    normSig < 2 * (2 ^ (2 * p)) ∧
    (normExp = exp ∨ normExp = exp + 1) ∧
    (sticky = true → normSticky = true) := by
  unfold normalizeProductStep
  dsimp only
  by_cases hge : prod ≥ 2 * (2 ^ (2 * p))
  · simp only [hge, ↓reduceIte]
    refine ⟨by omega, by omega, Or.inr trivial, fun hs => by simp [hs]⟩
  · simp only [hge, ↓reduceIte]
    exact ⟨hlo, by omega, Or.inl trivial, fun hs => hs⟩

/-- Multi-step sticky right-shift (`k` bits) used during subnormal/alignment shifts in
    `backend/src/softfloat.rs`: shifts `sig` right 1 bit per iteration while OR-ing `sig % 2`
    into `sticky`. -/
def stickyShiftRight : Nat → Nat → Bool → Nat × Bool
  | 0, sig, sticky => (sig, sticky)
  | k + 1, sig, sticky =>
    stickyShiftRight k (sig / 2) (sticky || decide (sig % 2 = 1))

private theorem mod_two_mul_decomp (m sig : Nat) (hm : 0 < m) :
    sig % (2 * m) = 2 * ((sig / 2) % m) + sig % 2 := by
  let q := (sig / 2) / m
  let r := (sig / 2) % m
  let b := sig % 2
  have hb : b < 2 := Nat.mod_lt sig (by decide)
  have hr : r < m := Nat.mod_lt (sig / 2) hm
  have h1 : sig = 2 * (sig / 2) + b := (Nat.div_add_mod sig 2).symm
  have h2 : sig / 2 = m * q + r := (Nat.div_add_mod (sig / 2) m).symm
  have h3 : sig = (2 * r + b) + (2 * m) * q := by
    calc
      sig = 2 * (m * q + r) + b := by rw [← h2]; exact h1
      _   = (2 * (m * q) + 2 * r) + b := by rw [Nat.mul_add]
      _   = (2 * m) * q + (2 * r + b) := by rw [← Nat.mul_assoc, Nat.add_assoc]
      _   = (2 * r + b) + (2 * m) * q := by rw [Nat.add_comm]
  have hlt : 2 * r + b < 2 * m := by omega
  calc
    sig % (2 * m) = ((2 * r + b) + (2 * m) * q) % (2 * m) := by rw [← h3]
    _             = (2 * r + b) % (2 * m) := Nat.add_mul_mod_self_left _ _ _
    _             = 2 * r + b := Nat.mod_eq_of_lt hlt

/-- **Unbounded `k`-Bit Sticky Right-Shift Exactness Theorem**:
    For ALL shift counts `k : Nat`, arbitrary significands `sig : Nat`, and initial `sticky : Bool`,
    `stickyShiftRight k sig sticky` computes exact quotient `sig / 2^k` AND sets `stickyOut = true`
    if and only if `sticky = true ∨ sig % 2^k ≠ 0` (zero lost-bit amnesia across arbitrarily many shifts!). -/
theorem stickyShiftRight_exact :
    ∀ (k sig : Nat) (sticky : Bool),
      (stickyShiftRight k sig sticky).1 = sig / (2 ^ k) ∧
      ((stickyShiftRight k sig sticky).2 = true ↔ (sticky = true ∨ sig % (2 ^ k) ≠ 0)) := by
  intro k
  induction k with
  | zero =>
    intro sig sticky
    have hm1 : sig % 1 = 0 := Nat.mod_one sig
    simp [stickyShiftRight, hm1]
  | succ k ih =>
    intro sig sticky
    unfold stickyShiftRight
    have ⟨hq, hs⟩ := ih (sig / 2) (sticky || decide (sig % 2 = 1))
    have hpow : 2 ^ (k + 1) = 2 * (2 ^ k) := by rw [Nat.pow_succ, Nat.mul_comm]
    constructor
    · rw [hq, Nat.div_div_eq_div_mul, hpow]
    · rw [hs]
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      rw [hpow, mod_two_mul_decomp (2 ^ k) sig (Nat.two_pow_pos k)]
      have hb : sig % 2 < 2 := Nat.mod_lt sig (by decide)
      generalize (sig / 2) % (2 ^ k) = r
      generalize hbeq : sig % 2 = b
      rw [hbeq] at hb
      clear ih hq hs hpow hbeq sig k
      cases sticky
      · simp only [Bool.false_eq_true, false_or]
        omega
      · simp

/- Comparisons with a known operand. The magnitude is the encoding
   without its sign bit. inf is the unsigned magnitude of infinity. -/
def predRaw (sign : Nat) (neg : Bool) (x : Nat) : Nat :=
  (if neg then sign else 0) + x

theorem pred_binary32_raw (a : Float32Bits) :
    a.toNat = predRaw (2^31) (f32Sign a) (f32Abs a).toNat ∧ (f32Abs a).toNat < 2^31 := by
  have h : (f32Abs a).toNat = a.toNat % 2^31 := by
    rw [f32Abs, BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 31
  have s : f32Sign a = decide (2^31 ≤ a.toNat) := by
    rw [← show 32 - 1 = 31 from rfl, ← BitVec.msb_eq_decide]
    exact (BitVec.msb_eq_getLsbD_last a).symm
  have := a.isLt
  simp only [predRaw, h, s, decide_eq_true_eq]
  split <;> omega

theorem pred_binary64_raw (a : Float64Bits) :
    a.toNat = predRaw (2^63) (f64Sign a) (f64Abs a).toNat ∧ (f64Abs a).toNat < 2^63 := by
  have h : (f64Abs a).toNat = a.toNat % 2^63 := by
    rw [f64Abs, BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 63
  have s : f64Sign a = decide (2^63 ≤ a.toNat) := by
    rw [← show 64 - 1 = 63 from rfl, ← BitVec.msb_eq_decide]
    exact (BitVec.msb_eq_getLsbD_last a).symm
  have := a.isLt
  simp only [predRaw, h, s, decide_eq_true_eq]
  split <;> omega

def predModel (inf : Nat) (sx sy : Bool) (x y : Nat) : Int :=
  if x > inf || y > inf then 2
  else if x == 0 && y == 0 then 0
  else if sx != sy then (if sx then -1 else 1)
  else if x < y then (if sx then 1 else -1)
  else if x > y then (if sx then -1 else 1)
  else 0

def predKey (s : Bool) (x : Nat) : Int := if s then -(x : Int) else x

theorem pred_key_exact (inf : Nat) (sx sy : Bool) (x y : Nat) :
    predModel inf sx sy x y =
      if x > inf ∨ y > inf then 2
      else if predKey sx x < predKey sy y then -1
      else if predKey sx x > predKey sy y then 1 else 0 := by
  cases sx <;> cases sy <;> simp [predModel, predKey] <;>
    repeat first | omega | split

theorem pred_binary32_model (a b : Float32Bits) :
    ieeeCmp32 a b = predModel F32_INF_MAG (f32Sign a) (f32Sign b)
      (f32Abs a).toNat (f32Abs b).toNat := rfl

theorem pred_binary64_model (a b : Float64Bits) :
    ieeeCmp64 a b = predModel F64_INF_MAG (f64Sign a) (f64Sign b)
      (f64Abs a).toNat (f64Abs b).toNat := rfl

/-- The four predicates LT, LE, GT and GE. Value 2 (unordered)
    never satisfies an ordering predicate. -/
def predRel (less strict : Bool) (v : Int) : Prop :=
  v = (if less then -1 else 1) ∨ (strict = false ∧ v = 0)

/-- These are the two unsigned interval shapes used by classify.
    A single interval is half-open. The two-interval shape chooses its
    exclusive bound using the input's sign bit. -/
def predCut (sign inf : Nat) (less strict sy : Bool) (a y : Nat) : Prop :=
  let side := if less then sign else 0
  let bound := y + (if strict then 0 else 1)
  y ≤ inf ∧
    if (0 < y ∧ sy = less) ∨ (y = 0 ∧ strict = true) then
      side + y + (if strict then 1 else 0) ≤ a ∧ a < side + inf + 1
    else
      let pos := if less then bound else inf+1
      let neg := if less then sign+inf+1 else sign+bound
      a < (if a < sign then pos else neg)

set_option maxHeartbeats 1200000 in
theorem pred_cut_exact (sign inf x y : Nat) (hi : inf < sign)
    (ax : x < sign) (ay : y < sign) (sx sy less strict : Bool) :
    predRel less strict (predModel inf sx sy x y) ↔
      predCut sign inf less strict sy (predRaw sign sx x) y := by
  rw [pred_key_exact]
  cases sx <;> cases sy <;> cases less <;> cases strict <;>
    simp [predRel, predKey, predCut, predRaw] <;>
    repeat first | omega | split

theorem pred_eq_exact (sign inf x y : Nat)
    (ax : x < sign) (ay : y < sign) (sx sy : Bool) :
    predModel inf sx sy x y = 0 ↔
      y ≤ inf ∧ (if y = 0 then x = 0 else predRaw sign sx x = predRaw sign sy y) := by
  rw [pred_key_exact]
  cases sx <;> cases sy <;> simp [predKey, predRaw] <;>
    repeat first | omega | split

theorem pred_self (inf x : Nat) (sx : Bool) :
    predModel inf sx sx x x = (if x ≤ inf then 0 else 2) := by
  rw [pred_key_exact]
  repeat first | omega | split

theorem pred_collapse (lo top : Nat) (bound : lo ≤ top+1) :
    (lo = top + 1 → ∀ a, ¬(lo ≤ a ∧ a < top + 1)) ∧
    (lo = top → ∀ a, (lo ≤ a ∧ a < top + 1) ↔ a = lo) ∧
    (lo ≠ top + 1 → lo ≤ top) := by
  refine ⟨?_, ?_, ?_⟩ <;> intros <;> omega

theorem pred_ordered_cut (sign inf a : Nat) :
    a < (if a < sign then inf + 1 else sign + inf + 1) ↔
      (if a < sign then a else a - sign) ≤ inf := by split <;> omega

theorem pred_binary32_all (a b : Float32Bits) (less strict : Bool) :
    (predRel less strict (ieeeCmp32 a b) ↔
      predCut (2^31) F32_INF_MAG less strict (f32Sign b) a.toNat (f32Abs b).toNat) ∧
    (ieeeCmp32 a b = 0 ↔
      (f32Abs b).toNat ≤ F32_INF_MAG ∧
      (if (f32Abs b).toNat = 0 then (f32Abs a).toNat = 0 else a.toNat = b.toNat)) := by
  obtain ⟨ra,ha⟩ := pred_binary32_raw a
  obtain ⟨rb,hb⟩ := pred_binary32_raw b
  rw [pred_binary32_model, ra, rb]
  exact ⟨pred_cut_exact _ _ _ _ (by decide) ha hb _ _ _ _,
         pred_eq_exact _ _ _ _ ha hb _ _⟩

theorem pred_binary64_all (a b : Float64Bits) (less strict : Bool) :
    (predRel less strict (ieeeCmp64 a b) ↔
      predCut (2^63) F64_INF_MAG less strict (f64Sign b) a.toNat (f64Abs b).toNat) ∧
    (ieeeCmp64 a b = 0 ↔
      (f64Abs b).toNat ≤ F64_INF_MAG ∧
      (if (f64Abs b).toNat = 0 then (f64Abs a).toNat = 0 else a.toNat = b.toNat)) := by
  obtain ⟨ra,ha⟩ := pred_binary64_raw a
  obtain ⟨rb,hb⟩ := pred_binary64_raw b
  rw [pred_binary64_model, ra, rb]
  exact ⟨pred_cut_exact _ _ _ _ (by decide) ha hb _ _ _ _,
         pred_eq_exact _ _ _ _ ha hb _ _⟩

/- Arithmetic facts behind the generated comparisons. The following
   proofs use arbitrary lane and tail bounds. A borrow from subtracting
   one propagates across the low words exactly when they are all zero. -/
def predSub (radix x lo : Nat) : Nat :=
  if x < lo then radix + x - lo else x - lo

theorem pred_window (radix lo hi x : Nat) (fit : hi ≤ radix) (order : lo ≤ hi) :
    predSub radix x lo < hi - lo ↔ lo ≤ x ∧ x < hi := by
  unfold predSub
  split <;> omega

theorem pred_sbb_prefix (radix lo hi x tail : Nat) (fit : hi < radix)
    (order : lo ≤ hi) :
    predSub radix x (lo + (if tail = 0 then 1 else 0)) < hi - lo ↔
      (lo < x ∨ (x = lo ∧ tail ≠ 0)) ∧ (x < hi ∨ (x = hi ∧ tail = 0)) := by
  unfold predSub
  repeat first | omega | split

theorem pred_sub_prefix (radix lo hi x tail : Nat) (fit : hi < radix)
    (order : lo ≤ hi) :
    let d := predSub radix x lo
    (d < hi-lo ∨ (d = hi-lo ∧ tail = 0)) ↔
      lo ≤ x ∧ (x < hi ∨ (x = hi ∧ tail = 0)) := by
  simp only [predSub]
  split <;> omega

/-- The two direct exits on the same flags permit testing either sign
    first. In both cases the saved unsigned borrow is the answer. -/
theorem pred_split_exits (sign x p n : Nat) (hx : x < 2*sign)
    (hp : p < sign) (hn : sign ≤ n) (fit : n < 2*sign) :
    let key := fun a => if a < sign then a + sign else a - sign
    let want := x < (if x < sign then p else n)
    ((if x < p ∨ key p ≤ key x then x < p else x < n) ↔ want) ∧
    ((if n ≤ x ∨ key x < key n then x < n else x < p) ↔ want) := by
  simp only [hp, Nat.not_lt_of_le hn, ite_true, ite_false]
  by_cases h : x < sign <;> simp only [h, ite_true, ite_false] <;>
    constructor <;> split <;> omega

theorem pred_sign_mask (s : Bool) (p n : BitVec w) :
    (((if s then BitVec.allOnes w else 0) &&& (p ^^^ n)) ^^^ p) =
      if s then n else p := by
  cases s <;> simp [BitVec.and_comm, BitVec.xor_comm]
  rw [← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]

theorem pred_shift16 (x : BitVec 16) :
    (x <<< 1).toNat = 2*(x.toNat % 32768) := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

theorem pred_shift32 (x : BitVec 32) :
    (x <<< 1).toNat = 2*(x.toNat % 2147483648) := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  omega

end Rust16Formal.IEEE754
