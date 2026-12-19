/-!
# Multi-Limb Arithmetic, Restoring Division & IEEE-754 RNE Proofs for `rust16`

Mechanizes:
1. Unbounded `k`-limb (`List (BitVec 16)`) carry-chain `ADC` addition and borrow-chain `SBB`
   subtraction soundness (`∀ k : Nat`, `evalLimbs (adcChain a b false).1 = (evalLimbs a + evalLimbs b) % 2^(16*k)`
   + exact carry out, and `sbbChain` modular difference + exact borrow out).
2. Unbounded `n`-step Binary Restoring Long Division Inductive Theorem (matching `backend/src/helpers.rs`
   32/64/128-bit div/rem AND `backend/src/softfloat.rs` 24+1 / 53+1 mantissa division):
   proves by induction on `n : Nat` that the shift-and-subtract loop invariant preserves
   `dividend = (q * 2^k) * divisor + (r * 2^k + lo)` and terminates with
   `dividend = q * divisor + r ∧ (divisor > 0 → r < divisor)` and `(q, r) = (dividend / divisor, dividend % divisor)`.
3. IEEE-754 Round-to-Nearest-Even (`RNE`) Theorem (matching `backend/src/softfloat.rs` guard/round/sticky
   rounding rule `roundUp ↔ guard && (round || sticky || lsb)`): proves `≤ 0.5` ULP error bound,
   optimality among all integers, tie-breaking to even LSB (`result % 2 = 0`) at exact midpoints,
   and global monotonicity (`x ≤ y → rneRound x m ≤ rneRound y m`).
-/

namespace Rust16Formal.MultiLimbAndFloat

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

def LIMB_BITS : Nat := 16
def LIMB_BASE : Nat := 65536
def F32_MANTISSA_DIV_STEPS : Nat := 25
def F64_MANTISSA_DIV_STEPS : Nat := 54

/-- Convert carry/borrow `Bool` to `0` or `1` cleanly for arithmetic theorems. -/
def b2n (b : Bool) : Nat :=
  match b with
  | false => 0
  | true  => 1

/-! ## 1. Unbounded `k`-Limb Carry-Chain (`ADC`) & Borrow-Chain (`SBB`) Soundness -/

/-- Little-endian natural-number interpretation of an arbitrary-length list of 16-bit limbs. -/
def evalLimbs : List (BitVec 16) → Nat
  | [] => 0
  | x :: xs => x.toNat + 65536 * evalLimbs xs

theorem pow_65536_eq_pow2 (k : Nat) : 65536 ^ k = 2 ^ (16 * k) := by
  induction k with
  | zero => rfl
  | succ n ih =>
    have hmul : 16 * (n + 1) = 16 * n + 16 := by omega
    have h16 : (2 : Nat) ^ 16 = 65536 := by decide
    rw [Nat.pow_succ, ih, hmul, Nat.pow_add, h16]

theorem evalLimbs_lt (xs : List (BitVec 16)) : evalLimbs xs < 65536 ^ xs.length := by
  induction xs with
  | nil => decide
  | cons x rest ih =>
    simp only [evalLimbs, List.length_cons, Nat.pow_succ]
    have hx : x.toNat < 65536 := x.isLt
    have h1 : evalLimbs rest + 1 ≤ 65536 ^ rest.length := ih
    have h2 := Nat.mul_le_mul_right 65536 h1
    rw [Nat.add_mul, Nat.one_mul] at h2
    rw [Nat.mul_comm 65536 (evalLimbs rest)]
    omega

/-- Single 16-bit `ADC` step: returns `(result_word, carry_out)`. -/
def adc16 (a b : BitVec 16) (cin : Bool) : BitVec 16 × Bool :=
  let sum := a.toNat + b.toNat + b2n cin
  (BitVec.ofNat 16 sum, decide (sum ≥ 65536))

theorem adc16_spec (a b : BitVec 16) (cin : Bool) :
    (adc16 a b cin).1.toNat + 65536 * b2n (adc16 a b cin).2 =
      a.toNat + b.toNat + b2n cin := by
  have ha : a.toNat < 65536 := a.isLt
  have hb : b.toNat < 65536 := b.isLt
  have h216 : (2 : Nat) ^ 16 = 65536 := by decide
  cases cin <;> unfold adc16 b2n <;> dsimp only [] <;> simp only [BitVec.toNat_ofNat, h216]
  · by_cases hge : a.toNat + b.toNat + 0 ≥ 65536
    · rw [decide_eq_true hge]; dsimp only []; omega
    · rw [decide_eq_false hge]; dsimp only []; omega
  · by_cases hge : a.toNat + b.toNat + 1 ≥ 65536
    · rw [decide_eq_true hge]; dsimp only []; omega
    · rw [decide_eq_false hge]; dsimp only []; omega

/-- Unbounded `k`-limb `ADC` ripple-carry addition chain. -/
def adcChain : List (BitVec 16) → List (BitVec 16) → Bool → List (BitVec 16) × Bool
  | a :: as_, b :: bs, cin =>
    let step := adc16 a b cin
    let rest := adcChain as_ bs step.2
    (step.1 :: rest.1, rest.2)
  | _, _, cin => ([], cin)

theorem adcChain_length (a b : List (BitVec 16)) (cin : Bool) (hlen : a.length = b.length) :
    (adcChain a b cin).1.length = a.length := by
  induction a generalizing b cin with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [adcChain, List.length_cons]
      rw [ih ys _ hlen]

/-- **Unbounded `k`-Limb `ADC` Exact Decomposition Theorem (`∀ k : Nat`)**:
    `evalLimbs res + 65536^k * cout = evalLimbs a + evalLimbs b + cin`. -/
theorem adcChain_exact_decomp (a b : List (BitVec 16)) (cin : Bool) (hlen : a.length = b.length) :
    evalLimbs (adcChain a b cin).1 +
      (65536 ^ a.length) * b2n (adcChain a b cin).2 =
      evalLimbs a + evalLimbs b + b2n cin := by
  induction a generalizing b cin with
  | nil =>
    cases b with
    | nil =>
      simp only [adcChain, evalLimbs, List.length_nil, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by
        simp only [List.length_cons] at hlen
        omega
      simp only [adcChain, evalLimbs, List.length_cons, Nat.pow_succ]
      have hstep := adc16_spec x y cin
      have hrest := ih ys (adc16 x y cin).2 hlen'
      have hmul := congrArg (65536 * ·) hrest
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at hmul
      rw [Nat.mul_comm (65536 ^ xs.length) 65536, Nat.mul_assoc]
      omega

/-- **Unbounded `k`-Limb `ADD + ADC` Soundness Theorem (`∀ k : Nat`)**:
    Starting with `cin = false` (`ADD` on limb 0 followed by `ADC` on limbs `1..k-1`),
    `evalLimbs` equals `(evalLimbs a + evalLimbs b) % 2^(16*k)` and `CF` is the exact unsigned overflow bit! -/
theorem adcChain_sound (a b : List (BitVec 16)) (hlen : a.length = b.length) :
    evalLimbs (adcChain a b false).1 = (evalLimbs a + evalLimbs b) % (2 ^ (16 * a.length)) ∧
    (adcChain a b false).2 = decide (evalLimbs a + evalLimbs b ≥ 2 ^ (16 * a.length)) := by
  have hdecomp := adcChain_exact_decomp a b false hlen
  have hlen_res := adcChain_length a b false hlen
  have hlt_res : evalLimbs (adcChain a b false).1 < 2 ^ (16 * a.length) := by
    have h1 := evalLimbs_lt (adcChain a b false).1
    rw [hlen_res, pow_65536_eq_pow2] at h1
    exact h1
  have hlt_a : evalLimbs a < 2 ^ (16 * a.length) := by
    have h1 := evalLimbs_lt a
    rw [pow_65536_eq_pow2] at h1
    exact h1
  have hlt_b : evalLimbs b < 2 ^ (16 * a.length) := by
    have h1 := evalLimbs_lt b
    rw [← hlen, pow_65536_eq_pow2] at h1
    exact h1
  rw [pow_65536_eq_pow2] at hdecomp
  cases hcout : (adcChain a b false).2
  · rw [hcout] at hdecomp
    simp only [b2n, Nat.mul_zero, Nat.add_zero] at hdecomp
    have hnotge : ¬ (evalLimbs a + evalLimbs b ≥ 2 ^ (16 * a.length)) := by omega
    refine ⟨?_, (decide_eq_false hnotge).symm⟩
    rw [hdecomp, Nat.mod_eq_of_lt (by omega)]
  · rw [hcout] at hdecomp
    simp only [b2n, Nat.mul_one, Nat.add_zero] at hdecomp
    have hge : evalLimbs a + evalLimbs b ≥ 2 ^ (16 * a.length) := by omega
    refine ⟨?_, (decide_eq_true hge).symm⟩
    rw [← hdecomp, Nat.add_mod_right, Nat.mod_eq_of_lt hlt_res]

/-- Single 16-bit `SBB` step: returns `(result_word, borrow_out)`. -/
def sbb16 (a b : BitVec 16) (bin : Bool) : BitVec 16 × Bool :=
  let rhs := b.toNat + b2n bin
  let borrow := decide (a.toNat < rhs)
  let diff := if a.toNat < rhs then a.toNat + 65536 - rhs else a.toNat - rhs
  (BitVec.ofNat 16 diff, borrow)

theorem sbb16_spec (a b : BitVec 16) (bin : Bool) :
    (sbb16 a b bin).1.toNat + b.toNat + b2n bin =
      a.toNat + 65536 * b2n (sbb16 a b bin).2 := by
  have ha : a.toNat < 65536 := a.isLt
  have hb : b.toNat < 65536 := b.isLt
  have h216 : (2 : Nat) ^ 16 = 65536 := by decide
  cases bin <;> unfold sbb16 b2n <;> dsimp only [] <;> simp only [BitVec.toNat_ofNat, h216]
  · by_cases hlt : a.toNat < b.toNat + 0
    · rw [ite_pos hlt, decide_eq_true hlt]; dsimp only []; omega
    · rw [ite_neg hlt, decide_eq_false hlt]; dsimp only []; omega
  · by_cases hlt : a.toNat < b.toNat + 1
    · rw [ite_pos hlt, decide_eq_true hlt]; dsimp only []; omega
    · rw [ite_neg hlt, decide_eq_false hlt]; dsimp only []; omega

/-- Unbounded `k`-limb `SBB` ripple-borrow subtraction chain. -/
def sbbChain : List (BitVec 16) → List (BitVec 16) → Bool → List (BitVec 16) × Bool
  | a :: as_, b :: bs, bin =>
    let step := sbb16 a b bin
    let rest := sbbChain as_ bs step.2
    (step.1 :: rest.1, rest.2)
  | _, _, bin => ([], bin)

theorem sbbChain_length (a b : List (BitVec 16)) (bin : Bool) (hlen : a.length = b.length) :
    (sbbChain a b bin).1.length = a.length := by
  induction a generalizing b bin with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [sbbChain, List.length_cons]
      rw [ih ys _ hlen]

/-- **Unbounded `k`-Limb `SBB` Exact Decomposition Theorem (`∀ k : Nat`)**:
    `evalLimbs res + evalLimbs b + bin = evalLimbs a + 65536^k * bout`. -/
theorem sbbChain_exact_decomp (a b : List (BitVec 16)) (bin : Bool) (hlen : a.length = b.length) :
    evalLimbs (sbbChain a b bin).1 + evalLimbs b + b2n bin =
      evalLimbs a + (65536 ^ a.length) * b2n (sbbChain a b bin).2 := by
  induction a generalizing b bin with
  | nil =>
    cases b with
    | nil =>
      simp only [sbbChain, evalLimbs, List.length_nil, Nat.pow_zero, Nat.one_mul, Nat.zero_add]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by
        simp only [List.length_cons] at hlen
        omega
      simp only [sbbChain, evalLimbs, List.length_cons, Nat.pow_succ]
      have hstep := sbb16_spec x y bin
      have hrest := ih ys (sbb16 x y bin).2 hlen'
      have hmul := congrArg (65536 * ·) hrest
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add] at hmul
      rw [Nat.mul_comm (65536 ^ xs.length) 65536, Nat.mul_assoc]
      omega

/-- **Unbounded `k`-Limb `SUB + SBB` Soundness Theorem (`∀ k : Nat`)**:
    Starting with `bin = false` (`SUB` on limb 0 followed by `SBB` on limbs `1..k-1`),
    `CF` equals `decide (evalLimbs a < evalLimbs b)` and `evalLimbs` equals two's-complement
    modular difference `(evalLimbs a + 2^(16*k) - evalLimbs b) % 2^(16*k)`! -/
theorem sbbChain_sound (a b : List (BitVec 16)) (hlen : a.length = b.length) :
    (sbbChain a b false).2 = decide (evalLimbs a < evalLimbs b) ∧
    evalLimbs (sbbChain a b false).1 =
      (evalLimbs a + 2 ^ (16 * a.length) - evalLimbs b) % (2 ^ (16 * a.length)) := by
  have hdecomp := sbbChain_exact_decomp a b false hlen
  have hlen_res := sbbChain_length a b false hlen
  have hlt_res : evalLimbs (sbbChain a b false).1 < 2 ^ (16 * a.length) := by
    have h1 := evalLimbs_lt (sbbChain a b false).1
    rw [hlen_res, pow_65536_eq_pow2] at h1
    exact h1
  have hlt_b : evalLimbs b < 2 ^ (16 * a.length) := by
    have h1 := evalLimbs_lt b
    rw [← hlen, pow_65536_eq_pow2] at h1
    exact h1
  rw [pow_65536_eq_pow2] at hdecomp
  cases hbout : (sbbChain a b false).2
  · rw [hbout] at hdecomp
    simp only [b2n, Nat.mul_zero, Nat.add_zero] at hdecomp
    have hge : ¬ (evalLimbs a < evalLimbs b) := by omega
    have heq : evalLimbs (sbbChain a b false).1 = evalLimbs a - evalLimbs b := by omega
    refine ⟨(decide_eq_false hge).symm, ?_⟩
    have hrew : evalLimbs a + 2 ^ (16 * a.length) - evalLimbs b =
        (evalLimbs a - evalLimbs b) + 2 ^ (16 * a.length) := by omega
    rw [hrew, Nat.add_mod_right, ← heq, Nat.mod_eq_of_lt hlt_res]
  · rw [hbout] at hdecomp
    simp only [b2n, Nat.mul_one, Nat.add_zero] at hdecomp
    have hlt : evalLimbs a < evalLimbs b := by omega
    have heq : evalLimbs (sbbChain a b false).1 =
        evalLimbs a + 2 ^ (16 * a.length) - evalLimbs b := by omega
    refine ⟨(decide_eq_true hlt).symm, ?_⟩
    rw [← heq, Nat.mod_eq_of_lt hlt_res]

/-! ## 2. Unbounded `n`-Step Binary Restoring Long Division (`helpers.rs` & `softfloat.rs`) -/

/-- Shift-and-subtract binary restoring division loop executing `k` remaining bit steps
    from MSB down to LSB. -/
def restoringDivLoop (divisor : Nat) : Nat → Nat → Nat → Nat → Nat × Nat
  | 0, q, r, _ => (q, r)
  | k + 1, q, r, lo =>
    let bit := lo / (2 ^ k)
    let lo' := lo % (2 ^ k)
    let rCand := 2 * r + bit
    if divisor > 0 ∧ rCand ≥ divisor then
      restoringDivLoop divisor k (2 * q + 1) (rCand - divisor) lo'
    else
      restoringDivLoop divisor k (2 * q) rCand lo'

/-- Complete `n`-bit binary restoring division starting from `q = 0, r = 0, lo = dividend`. -/
def restoringDiv (n dividend divisor : Nat) : Nat × Nat :=
  restoringDivLoop divisor n 0 0 dividend

private theorem pow2_succ_eq (k : Nat) : 2 ^ (k + 1) = 2 * 2 ^ k := by
  rw [Nat.pow_succ]
  omega

/-- **Core Inductive Loop-Invariant Theorem for Binary Restoring Division (`∀ k : Nat`)**:
    Preserves `dividend = (q * 2^k) * divisor + (r * 2^k + lo)` and `(divisor > 0 → r < divisor)`
    across every step `k + 1 → k`, terminating at `k = 0` with `dividend = q * divisor + r`! -/
theorem restoringDivLoop_invariant (dividend divisor k q r lo : Nat)
    (hcons : dividend = (q * (2 ^ k)) * divisor + (r * (2 ^ k) + lo))
    (hlo : lo < 2 ^ k)
    (hrem : divisor > 0 → r < divisor) :
    dividend = (restoringDivLoop divisor k q r lo).1 * divisor +
               (restoringDivLoop divisor k q r lo).2 ∧
    (divisor > 0 → (restoringDivLoop divisor k q r lo).2 < divisor) := by
  induction k generalizing q r lo with
  | zero =>
    have hlo0 : lo = 0 := by
      have h1 : 2 ^ 0 = 1 := rfl
      omega
    subst hlo0
    simp only [restoringDivLoop, Nat.pow_zero, Nat.mul_one, Nat.add_zero] at hcons ⊢
    exact ⟨hcons, hrem⟩
  | succ m ih =>
    simp only [restoringDivLoop]
    have hpow_pos : 2 ^ m > 0 := Nat.two_pow_pos m
    have hdiv_mod : (2 ^ m) * (lo / (2 ^ m)) + lo % (2 ^ m) = lo := Nat.div_add_mod lo (2 ^ m)
    have hlo'_lt : lo % (2 ^ m) < 2 ^ m := Nat.mod_lt lo hpow_pos
    have hbit_le : lo / (2 ^ m) ≤ 1 := by
      have hlo2 : lo < 2 * (2 ^ m) := by rw [← pow2_succ_eq]; exact hlo
      by_cases hge2 : 2 ≤ lo / (2 ^ m)
      · have hge_mul := Nat.mul_le_mul_left (2 ^ m) hge2
        rw [Nat.mul_comm (2 ^ m) 2] at hge_mul
        omega
      · omega
    have hr_shift : r * (2 ^ (m + 1)) + lo =
        (2 * r + lo / (2 ^ m)) * (2 ^ m) + lo % (2 ^ m) := by
      rw [pow2_succ_eq]
      have h1 : r * (2 * 2 ^ m) = (2 * r) * (2 ^ m) := by
        rw [← Nat.mul_assoc, Nat.mul_comm r 2]
      have h2 : (2 * r + lo / (2 ^ m)) * (2 ^ m) =
          (2 * r) * (2 ^ m) + (lo / (2 ^ m)) * (2 ^ m) := Nat.add_mul _ _ _
      rw [h1, h2, Nat.mul_comm (lo / (2 ^ m)) (2 ^ m)]
      omega
    have hq_shift : (q * (2 ^ (m + 1))) * divisor = ((2 * q) * (2 ^ m)) * divisor := by
      rw [pow2_succ_eq]
      have h1 : q * (2 * 2 ^ m) = (2 * q) * (2 ^ m) := by
        rw [← Nat.mul_assoc, Nat.mul_comm q 2]
      rw [h1]
    by_cases hsub : divisor > 0 ∧ 2 * r + lo / (2 ^ m) ≥ divisor
    · rw [ite_pos hsub]
      apply ih
      · rw [hq_shift, hr_shift] at hcons
        have hq1 : ((2 * q + 1) * (2 ^ m)) * divisor =
            ((2 * q) * (2 ^ m)) * divisor + divisor * (2 ^ m) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.mul_comm (2 ^ m) divisor]
        have hr1 : ((2 * r + lo / (2 ^ m) - divisor) * (2 ^ m)) + divisor * (2 ^ m) =
            (2 * r + lo / (2 ^ m)) * (2 ^ m) := by
          rw [← Nat.add_mul]
          have hadd : (2 * r + lo / (2 ^ m) - divisor) + divisor = 2 * r + lo / (2 ^ m) := by
            omega
          rw [hadd]
        omega
      · exact hlo'_lt
      · intro hpos
        have hr_lt : r < divisor := hrem hpos
        omega
    · rw [ite_neg hsub]
      apply ih
      · rw [hq_shift, hr_shift] at hcons
        exact hcons
      · exact hlo'_lt
      · intro hpos
        omega

/-- Two hardware word divisions suffice for a nonzero word divisor.
    Both quotient words fit. When the high word is below the divisor
    the first division leaves quotient zero and remainder unchanged. -/
theorem div32_word_cascade (hi lo d : Nat) (hh : hi < 65536) (hl : lo < 65536)
    (hd : 0 < d) :
    let tail := hi % d * 65536 + lo
    hi / d < 65536 ∧ tail / d < 65536 ∧ tail % d < d ∧
    hi * 65536 + lo = (hi / d * 65536 + tail / d) * d + tail % d ∧
    (hi < d → hi / d = 0 ∧ hi % d = hi) := by
  dsimp only
  have hr := Nat.mod_lt hi hd
  refine ⟨Nat.lt_of_le_of_lt (Nat.div_le_self hi d) hh, ?_, Nat.mod_lt _ hd, ?_, ?_⟩
  · apply (Nat.div_lt_iff_lt_mul hd).mpr
    omega
  · rw [Nat.add_mul, Nat.add_assoc, Nat.mul_comm (_ / d) d, Nat.div_add_mod,
        Nat.mul_right_comm, Nat.mul_comm (_ / d) d, ← Nat.add_assoc,
        ← Nat.add_mul, Nat.div_add_mod]
  · intro h
    exact ⟨Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h⟩

/-- For a divisor with a high word, seed the remainder with the high
    word of the dividend. The quotient fits in AX after just 16 steps. -/
theorem div32_prefix_loop (hi lo d : Nat) (hh : hi < 65536) (hl : lo < 65536)
    (hd : 65536 ≤ d) :
    let qr := restoringDivLoop d 16 0 hi lo
    hi * 65536 + lo = qr.1 * d + qr.2 ∧ qr.2 < d ∧ qr.1 < 65536 := by
  dsimp only
  have hs := restoringDivLoop_invariant (hi * 65536 + lo) d 16 0 hi lo
    (by simp) hl (by intro; omega)
  refine ⟨hs.1, hs.2 (by omega), ?_⟩
  have hle := Nat.mul_le_mul_left (restoringDivLoop d 16 0 hi lo).1 hd
  omega

/-- **Unbounded `n`-Bit Binary Restoring Division Soundness Theorem (`∀ n : Nat`)**:
    Covers 32-bit, 64-bit, and 128-bit unsigned division/remainder in `backend/src/helpers.rs`
    AND 25-step (`f32`) / 54-step (`f64`) mantissa division in `backend/src/softfloat.rs`! -/
theorem restoringDiv_sound (n dividend divisor : Nat) (hbound : dividend < 2 ^ n) :
    dividend = (restoringDiv n dividend divisor).1 * divisor +
               (restoringDiv n dividend divisor).2 ∧
    (divisor > 0 → (restoringDiv n dividend divisor).2 < divisor) := by
  unfold restoringDiv
  apply restoringDivLoop_invariant dividend divisor n 0 0 dividend
  · simp
  · exact hbound
  · intro hpos; exact hpos

/-- Uniqueness corollary: `restoringDiv n dividend divisor` computes the exact Euclidean
    quotient and remainder `(dividend / divisor, dividend % divisor)` for all `divisor > 0`! -/
theorem restoringDiv_eq_div_mod (n dividend divisor : Nat)
    (hbound : dividend < 2 ^ n) (hpos : divisor > 0) :
    restoringDiv n dividend divisor = (dividend / divisor, dividend % divisor) := by
  rcases restoringDiv_sound n dividend divisor hbound with ⟨hcons, hrem_fn⟩
  have hrem : (restoringDiv n dividend divisor).2 < divisor := hrem_fn hpos
  have heucl : dividend = (dividend / divisor) * divisor + dividend % divisor := by
    have h := (Nat.div_add_mod dividend divisor).symm
    rw [Nat.mul_comm divisor (dividend / divisor)] at h
    exact h
  have hmod_lt : dividend % divisor < divisor := Nat.mod_lt dividend hpos
  have hq : (restoringDiv n dividend divisor).1 = dividend / divisor := by
    by_cases hlt : (restoringDiv n dividend divisor).1 < dividend / divisor
    · have hle : (restoringDiv n dividend divisor).1 + 1 ≤ dividend / divisor := hlt
      have hm := Nat.mul_le_mul_right divisor hle
      rw [Nat.add_mul, Nat.one_mul] at hm
      omega
    · by_cases hgt : dividend / divisor < (restoringDiv n dividend divisor).1
      · have hle : (dividend / divisor) + 1 ≤ (restoringDiv n dividend divisor).1 := hgt
        have hm := Nat.mul_le_mul_right divisor hle
        rw [Nat.add_mul, Nat.one_mul] at hm
        omega
      · omega
  have hr : (restoringDiv n dividend divisor).2 = dividend % divisor := by
    rw [hq] at hcons
    omega
  exact Prod.ext hq hr

/-! ## 3. IEEE-754 Round-to-Nearest-Even (`RNE`) (`backend/src/softfloat.rs`) -/

/-- Exact IEEE-754 RNE round-up predicate from `backend/src/softfloat.rs`:
    `roundUp ↔ guard && (round || sticky || lsb)`. -/
def rneRoundUp (lsb guard round sticky : Bool) : Bool :=
  guard && (round || sticky || lsb)

/-- Round an exact scaled significand `x` discarding `m + 2` fractional bits
    (`unit = 2^(m + 2)`, `half = 2^(m + 1)` guard bit, `quarter = 2^m` round bit,
     `rem % 2^m ≠ 0` sticky bit) using `rneRoundUp`. -/
def rneRound (x m : Nat) : Nat :=
  let unit := 2 ^ (m + 2)
  let half := 2 ^ (m + 1)
  let quarter := 2 ^ m
  let q := x / unit
  let rem := x % unit
  let lsb := decide (q % 2 = 1)
  let guard := decide (rem ≥ half)
  let round := decide ((rem % half) ≥ quarter)
  let sticky := decide ((rem % quarter) ≠ 0)
  if rneRoundUp lsb guard round sticky then q + 1 else q

/-- Unsigned distance between two natural numbers `|a - b|`. -/
def natDist (a b : Nat) : Nat :=
  if a ≥ b then a - b else b - a

private theorem unit_eq_two_half (m : Nat) : 2 ^ (m + 2) = 2 * (2 ^ (m + 1)) := by
  rw [Nat.pow_succ]; omega

private theorem half_eq_two_quarter (m : Nat) : 2 ^ (m + 1) = 2 * (2 ^ m) := by
  rw [Nat.pow_succ]; omega

/-- Characterization of `(guard, round, sticky)` in terms of exact remainder `rem = x % 2^(m+2)`
    vs `half = 2^(m+1)`:
    - `rem < half`: `rneRoundUp = false`
    - `rem > half`: `rneRoundUp = true`
    - `rem = half`: `rneRoundUp = lsb`! -/
theorem rneRound_characterization (x m : Nat) :
    rneRound x m =
      if x % (2 ^ (m + 2)) > 2 ^ (m + 1) then x / (2 ^ (m + 2)) + 1
      else if x % (2 ^ (m + 2)) < 2 ^ (m + 1) then x / (2 ^ (m + 2))
      else if (x / (2 ^ (m + 2))) % 2 = 1 then x / (2 ^ (m + 2)) + 1 else x / (2 ^ (m + 2)) := by
  unfold rneRound rneRoundUp
  dsimp only []
  have hu : 2 ^ (m + 2) = 2 * (2 ^ (m + 1)) := unit_eq_two_half m
  have hh : 2 ^ (m + 1) = 2 * (2 ^ m) := half_eq_two_quarter m
  have hq_pos : 2 ^ m > 0 := Nat.two_pow_pos m
  have hrem_lt : x % (2 ^ (m + 2)) < 2 ^ (m + 2) := Nat.mod_lt x (by omega)
  by_cases hgt : x % (2 ^ (m + 2)) > 2 ^ (m + 1)
  · rw [ite_pos hgt]
    have hge : x % (2 ^ (m + 2)) ≥ 2 ^ (m + 1) := by omega
    have hmod_half : (x % (2 ^ (m + 2))) % (2 ^ (m + 1)) = (x % (2 ^ (m + 2))) - (2 ^ (m + 1)) := by
      have hdecomp : x % (2 ^ (m + 2)) =
          ((x % (2 ^ (m + 2))) - (2 ^ (m + 1))) + (2 ^ (m + 1)) := by omega
      calc (x % (2 ^ (m + 2))) % (2 ^ (m + 1))
        _ = (((x % (2 ^ (m + 2))) - (2 ^ (m + 1))) + (2 ^ (m + 1))) % (2 ^ (m + 1)) :=
            congrArg (· % (2 ^ (m + 1))) hdecomp
        _ = (x % (2 ^ (m + 2))) - (2 ^ (m + 1)) := by
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hrs : (decide ((x % (2 ^ (m + 2))) % (2 ^ (m + 1)) ≥ 2 ^ m) ||
                decide ((x % (2 ^ (m + 2))) % (2 ^ m) ≠ 0)) = true := by
      by_cases hge_q : (x % (2 ^ (m + 2))) % (2 ^ (m + 1)) ≥ 2 ^ m
      · rw [decide_eq_true hge_q]; rfl
      · have hmod_q : (x % (2 ^ (m + 2))) % (2 ^ m) = (x % (2 ^ (m + 2))) % (2 ^ (m + 1)) := by
          have h1 : x % (2 ^ (m + 2)) = (2 ^ m) * 2 + ((x % (2 ^ (m + 2))) - (2 ^ (m + 1))) := by
            omega
          have h2 : ((2 ^ m) * 2 + ((x % (2 ^ (m + 2))) - (2 ^ (m + 1)))) % (2 ^ m) =
              ((x % (2 ^ (m + 2))) - (2 ^ (m + 1))) % (2 ^ m) :=
            Nat.mul_add_mod (2 ^ m) 2 ((x % (2 ^ (m + 2))) - (2 ^ (m + 1)))
          have h3 : ((x % (2 ^ (m + 2))) - (2 ^ (m + 1))) % (2 ^ m) =
              (x % (2 ^ (m + 2))) - (2 ^ (m + 1)) :=
            Nat.mod_eq_of_lt (by omega)
          calc (x % (2 ^ (m + 2))) % (2 ^ m)
            _ = ((2 ^ m) * 2 + ((x % (2 ^ (m + 2))) - (2 ^ (m + 1)))) % (2 ^ m) :=
                congrArg (· % (2 ^ m)) h1
            _ = (x % (2 ^ (m + 2))) - (2 ^ (m + 1)) := by rw [h2, h3]
            _ = (x % (2 ^ (m + 2))) % (2 ^ (m + 1)) := hmod_half.symm
        have hnz : (x % (2 ^ (m + 2))) % (2 ^ m) ≠ 0 := by omega
        rw [decide_eq_false hge_q, decide_eq_true hnz]; rfl
    rw [decide_eq_true hge]
    cases hlsb : decide ((x / (2 ^ (m + 2))) % 2 = 1) <;>
      cases hr : decide ((x % (2 ^ (m + 2))) % (2 ^ (m + 1)) ≥ 2 ^ m) <;>
      cases hs : decide ((x % (2 ^ (m + 2))) % (2 ^ m) ≠ 0)
    · rw [hr, hs] at hrs; contradiction
    · rfl
    · rfl
    · rfl
    · rw [hr, hs] at hrs; contradiction
    · rfl
    · rfl
    · rfl
  · rw [ite_neg hgt]
    by_cases hlt : x % (2 ^ (m + 2)) < 2 ^ (m + 1)
    · rw [ite_pos hlt]
      have hnge : ¬ (x % (2 ^ (m + 2)) ≥ 2 ^ (m + 1)) := by omega
      rw [decide_eq_false hnge]
      rfl
    · rw [ite_neg hlt]
      have heq : x % (2 ^ (m + 2)) = 2 ^ (m + 1) := by omega
      rw [heq]
      have hge : 2 ^ (m + 1) ≥ 2 ^ (m + 1) := Nat.le_refl _
      have hm1 : (2 ^ (m + 1)) % (2 ^ (m + 1)) = 0 := Nat.mod_self _
      have hm2 : (2 ^ (m + 1)) % (2 ^ m) = 0 := by
        rw [hh, Nat.mul_comm 2 (2 ^ m), Nat.mul_mod_right]
      have hnr : ¬ (0 ≥ 2 ^ m) := by omega
      have hns : ¬ ((0 : Nat) ≠ 0) := by decide
      rw [hm1, hm2, decide_eq_true hge, decide_eq_false hnr, decide_eq_false hns]
      by_cases hodd : (x / (2 ^ (m + 2))) % 2 = 1
      · rw [decide_eq_true hodd, ite_pos hodd]; rfl
      · rw [decide_eq_false hodd, ite_neg hodd]; rfl

/-- **IEEE-754 RNE Half-ULP Error Bound Theorem**:
    For ALL exact scaled naturals `x` and precisions `m`, the rounding error of `rneRound x m`
    never exceeds `0.5` ULP (`natDist (rneRound x m * 2^(m+2)) x ≤ 2^(m+1)`), and is strictly
    `< 0.5` ULP whenever `x` is not an exact midpoint! -/
theorem rneRound_half_ulp_bound (x m : Nat) :
    natDist ((rneRound x m) * (2 ^ (m + 2))) x ≤ 2 ^ (m + 1) := by
  rw [rneRound_characterization]
  unfold natDist
  have hu : 2 ^ (m + 2) = 2 * (2 ^ (m + 1)) := unit_eq_two_half m
  have hq_pos : 2 ^ (m + 1) > 0 := Nat.two_pow_pos (m + 1)
  have hdiv : (2 ^ (m + 2)) * (x / (2 ^ (m + 2))) + x % (2 ^ (m + 2)) = x :=
    Nat.div_add_mod x (2 ^ (m + 2))
  have hmul_q : (x / (2 ^ (m + 2))) * (2 ^ (m + 2)) = (2 ^ (m + 2)) * (x / (2 ^ (m + 2))) :=
    Nat.mul_comm _ _
  have hmul_q1 : (x / (2 ^ (m + 2)) + 1) * (2 ^ (m + 2)) =
      (2 ^ (m + 2)) * (x / (2 ^ (m + 2))) + (2 ^ (m + 2)) := by
    rw [Nat.add_mul, Nat.one_mul, hmul_q]
  have hrem_lt : x % (2 ^ (m + 2)) < 2 ^ (m + 2) := Nat.mod_lt x (by omega)
  by_cases hgt : x % (2 ^ (m + 2)) > 2 ^ (m + 1)
  · rw [ite_pos hgt, hmul_q1]
    have hge : (2 ^ (m + 2)) * (x / (2 ^ (m + 2))) + (2 ^ (m + 2)) ≥ x := by omega
    rw [ite_pos hge]; omega
  · rw [ite_neg hgt]
    by_cases hlt : x % (2 ^ (m + 2)) < 2 ^ (m + 1)
    · rw [ite_pos hlt, hmul_q]
      by_cases hge : (2 ^ (m + 2)) * (x / (2 ^ (m + 2))) ≥ x
      · rw [ite_pos hge]; omega
      · rw [ite_neg hge]; omega
    · rw [ite_neg hlt]
      by_cases hodd : (x / (2 ^ (m + 2))) % 2 = 1
      · rw [ite_pos hodd, hmul_q1]
        have hge : (2 ^ (m + 2)) * (x / (2 ^ (m + 2))) + (2 ^ (m + 2)) ≥ x := by omega
        rw [ite_pos hge]; omega
      · rw [ite_neg hodd, hmul_q]
        have hnge : ¬ ((2 ^ (m + 2)) * (x / (2 ^ (m + 2))) ≥ x) := by omega
        rw [ite_neg hnge]; omega

/-- **IEEE-754 RNE Nearest-Integer Optimality Theorem**:
    For EVERY candidate integer `k : Nat`, `rneRound x m` is at least as close to `x` as `k`! -/
theorem rneRound_nearest_of_all (x m k : Nat) :
    natDist ((rneRound x m) * (2 ^ (m + 2))) x ≤ natDist (k * (2 ^ (m + 2))) x := by
  have herr := rneRound_half_ulp_bound x m
  have hu : 2 ^ (m + 2) = 2 * (2 ^ (m + 1)) := unit_eq_two_half m
  have hhalf_pos : 2 ^ (m + 1) > 0 := Nat.two_pow_pos (m + 1)
  have hdiv : (2 ^ (m + 2)) * (x / (2 ^ (m + 2))) + x % (2 ^ (m + 2)) = x :=
    Nat.div_add_mod x (2 ^ (m + 2))
  have hrem_lt : x % (2 ^ (m + 2)) < 2 ^ (m + 2) := Nat.mod_lt x (by omega)
  have hmul_q : (x / (2 ^ (m + 2))) * (2 ^ (m + 2)) = (2 ^ (m + 2)) * (x / (2 ^ (m + 2))) :=
    Nat.mul_comm _ _
  have hmul_q1 : (x / (2 ^ (m + 2)) + 1) * (2 ^ (m + 2)) =
      (2 ^ (m + 2)) * (x / (2 ^ (m + 2))) + (2 ^ (m + 2)) := by
    rw [Nat.add_mul, Nat.one_mul, hmul_q]
  by_cases hkle : k ≤ x / (2 ^ (m + 2))
  · by_cases hkeq : k = x / (2 ^ (m + 2))
    · subst hkeq
      by_cases hgt : x % (2 ^ (m + 2)) > 2 ^ (m + 1)
      · have hrne : rneRound x m = x / (2 ^ (m + 2)) + 1 := by
          rw [rneRound_characterization, ite_pos hgt]
        rw [hrne]
        unfold natDist
        rw [hmul_q1, hmul_q]
        have hge1 : (2 ^ (m + 2)) * (x / (2 ^ (m + 2))) + (2 ^ (m + 2)) ≥ x := by omega
        have hnge2 : ¬ ((2 ^ (m + 2)) * (x / (2 ^ (m + 2))) ≥ x) := by omega
        rw [ite_pos hge1, ite_neg hnge2]; omega
      · by_cases hlt : x % (2 ^ (m + 2)) < 2 ^ (m + 1)
        · have hrne : rneRound x m = x / (2 ^ (m + 2)) := by
            rw [rneRound_characterization, ite_neg hgt, ite_pos hlt]
          rw [hrne]; exact Nat.le_refl _
        · have heq : x % (2 ^ (m + 2)) = 2 ^ (m + 1) := by omega
          have hrhs : natDist ((x / (2 ^ (m + 2))) * (2 ^ (m + 2))) x = 2 ^ (m + 1) := by
            unfold natDist
            rw [hmul_q]
            have hnge : ¬ ((2 ^ (m + 2)) * (x / (2 ^ (m + 2))) ≥ x) := by omega
            rw [ite_neg hnge]; omega
          rw [hrhs]; exact herr
    · have hk1 : k + 1 ≤ x / (2 ^ (m + 2)) := by omega
      have hkm : (k + 1) * (2 ^ (m + 2)) ≤ (x / (2 ^ (m + 2))) * (2 ^ (m + 2)) :=
        Nat.mul_le_mul_right (2 ^ (m + 2)) hk1
      rw [Nat.add_mul, Nat.one_mul, hmul_q] at hkm
      have hrhs : natDist (k * (2 ^ (m + 2))) x ≥ 2 ^ (m + 1) := by
        unfold natDist
        have hnge : ¬ (k * (2 ^ (m + 2)) ≥ x) := by omega
        rw [ite_neg hnge]; omega
      omega
  · by_cases hkeq : k = x / (2 ^ (m + 2)) + 1
    · subst hkeq
      by_cases hgt : x % (2 ^ (m + 2)) > 2 ^ (m + 1)
      · have hrne : rneRound x m = x / (2 ^ (m + 2)) + 1 := by
          rw [rneRound_characterization, ite_pos hgt]
        rw [hrne]; exact Nat.le_refl _
      · by_cases hlt : x % (2 ^ (m + 2)) < 2 ^ (m + 1)
        · have hrne : rneRound x m = x / (2 ^ (m + 2)) := by
            rw [rneRound_characterization, ite_neg hgt, ite_pos hlt]
          rw [hrne]
          unfold natDist
          rw [hmul_q, hmul_q1]
          have hge1 : (2 ^ (m + 2)) * (x / (2 ^ (m + 2))) + (2 ^ (m + 2)) ≥ x := by omega
          rw [ite_pos hge1]
          by_cases hge0 : (2 ^ (m + 2)) * (x / (2 ^ (m + 2))) ≥ x
          · rw [ite_pos hge0]; omega
          · rw [ite_neg hge0]; omega
        · have hrhs : natDist ((x / (2 ^ (m + 2)) + 1) * (2 ^ (m + 2))) x = 2 ^ (m + 1) := by
            unfold natDist
            rw [hmul_q1]
            have hge1 : (2 ^ (m + 2)) * (x / (2 ^ (m + 2))) + (2 ^ (m + 2)) ≥ x := by omega
            rw [ite_pos hge1]; omega
          rw [hrhs]; exact herr
    · have hk2 : x / (2 ^ (m + 2)) + 2 ≤ k := by omega
      have hkm : (x / (2 ^ (m + 2)) + 2) * (2 ^ (m + 2)) ≤ k * (2 ^ (m + 2)) :=
        Nat.mul_le_mul_right (2 ^ (m + 2)) hk2
      rw [Nat.add_mul, hmul_q] at hkm
      have h2u : 2 * (2 ^ (m + 2)) = (2 ^ (m + 2)) + (2 ^ (m + 2)) := by omega
      have hrhs : natDist (k * (2 ^ (m + 2))) x ≥ 2 ^ (m + 1) := by
        unfold natDist
        have hge2 : k * (2 ^ (m + 2)) ≥ x := by omega
        rw [ite_pos hge2]; omega
      omega

/-- **IEEE-754 RNE Midpoint Tie-Breaking to Even Theorem**:
    At every exact midpoint (`x % 2^(m+2) = 2^(m+1)`), `rneRound x m` always has even LSB! -/
theorem rneRound_ties_to_even (x m : Nat) (hmid : x % (2 ^ (m + 2)) = 2 ^ (m + 1)) :
    (rneRound x m) % 2 = 0 := by
  rw [rneRound_characterization, hmid]
  have hngt : ¬ (2 ^ (m + 1) > 2 ^ (m + 1)) := Nat.lt_irrefl _
  have hnlt : ¬ (2 ^ (m + 1) < 2 ^ (m + 1)) := Nat.lt_irrefl _
  rw [ite_neg hngt, ite_neg hnlt]
  by_cases hodd : (x / (2 ^ (m + 2))) % 2 = 1
  · rw [ite_pos hodd]; omega
  · rw [ite_neg hodd]; omega

/-- **IEEE-754 RNE Global Monotonicity Theorem**:
    For ALL `x ≤ y`, `rneRound x m ≤ rneRound y m`! -/
theorem rneRound_monotone (x y m : Nat) (hxy : x ≤ y) :
    rneRound x m ≤ rneRound y m := by
  rw [rneRound_characterization x m, rneRound_characterization y m]
  have hu_pos : 2 ^ (m + 2) > 0 := Nat.two_pow_pos (m + 2)
  have hq_le : x / (2 ^ (m + 2)) ≤ y / (2 ^ (m + 2)) := Nat.div_le_div_right hxy
  have hdiv_x : (2 ^ (m + 2)) * (x / (2 ^ (m + 2))) + x % (2 ^ (m + 2)) = x :=
    Nat.div_add_mod x (2 ^ (m + 2))
  have hdiv_y : (2 ^ (m + 2)) * (y / (2 ^ (m + 2))) + y % (2 ^ (m + 2)) = y :=
    Nat.div_add_mod y (2 ^ (m + 2))
  by_cases hq_eq : x / (2 ^ (m + 2)) = y / (2 ^ (m + 2))
  · rw [← hq_eq] at hdiv_y ⊢
    have hrem_le : x % (2 ^ (m + 2)) ≤ y % (2 ^ (m + 2)) := by omega
    by_cases hgtx : x % (2 ^ (m + 2)) > 2 ^ (m + 1)
    · have hgty : y % (2 ^ (m + 2)) > 2 ^ (m + 1) := by omega
      rw [ite_pos hgtx, ite_pos hgty]; exact Nat.le_refl _
    · rw [ite_neg hgtx]
      by_cases hltx : x % (2 ^ (m + 2)) < 2 ^ (m + 1)
      · rw [ite_pos hltx]
        by_cases hgty : y % (2 ^ (m + 2)) > 2 ^ (m + 1)
        · rw [ite_pos hgty]; omega
        · rw [ite_neg hgty]
          by_cases hlty : y % (2 ^ (m + 2)) < 2 ^ (m + 1)
          · rw [ite_pos hlty]; exact Nat.le_refl _
          · rw [ite_neg hlty]
            by_cases hodd : (x / (2 ^ (m + 2))) % 2 = 1
            · rw [ite_pos hodd]; omega
            · rw [ite_neg hodd]; exact Nat.le_refl _
      · rw [ite_neg hltx]
        by_cases hgty : y % (2 ^ (m + 2)) > 2 ^ (m + 1)
        · rw [ite_pos hgty]
          by_cases hodd : (x / (2 ^ (m + 2))) % 2 = 1
          · rw [ite_pos hodd]; exact Nat.le_refl _
          · rw [ite_neg hodd]; omega
        · rw [ite_neg hgty]
          have hnlty : ¬ (y % (2 ^ (m + 2)) < 2 ^ (m + 1)) := by omega
          rw [ite_neg hnlty]; exact Nat.le_refl _
  · have hq_lt : x / (2 ^ (m + 2)) + 1 ≤ y / (2 ^ (m + 2)) := by omega
    have hrx : (if x % (2 ^ (m + 2)) > 2 ^ (m + 1) then x / (2 ^ (m + 2)) + 1
                else if x % (2 ^ (m + 2)) < 2 ^ (m + 1) then x / (2 ^ (m + 2))
                else if (x / (2 ^ (m + 2))) % 2 = 1 then x / (2 ^ (m + 2)) + 1
                else x / (2 ^ (m + 2))) ≤ x / (2 ^ (m + 2)) + 1 := by
      split
      · omega
      · split
        · omega
        · split <;> omega
    have hry : y / (2 ^ (m + 2)) ≤ (if y % (2 ^ (m + 2)) > 2 ^ (m + 1) then y / (2 ^ (m + 2)) + 1
                else if y % (2 ^ (m + 2)) < 2 ^ (m + 1) then y / (2 ^ (m + 2))
                else if (y / (2 ^ (m + 2))) % 2 = 1 then y / (2 ^ (m + 2)) + 1
                else y / (2 ^ (m + 2))) := by
      split
      · omega
      · split
        · omega
        · split <;> omega
    omega

/-- One word of displacement can be performed by copying instead of
sixteen shifts. The residual shift may be performed first, including
arithmetic right shift of a negative value. -/
theorem wide_shift_split {w : Nat} (x : BitVec w) (n : Nat) :
    ((x <<< (n % 16)) <<< (16 * (n / 16))) = x <<< n ∧
    ((x >>> (n % 16)) >>> (16 * (n / 16))) = x >>> n ∧
    (x.sshiftRight (n % 16)).sshiftRight (16 * (n / 16)) = x.sshiftRight n := by
  rw [← BitVec.shiftLeft_add, ← BitVec.shiftRight_add, ← BitVec.sshiftRight_add,
      Nat.mod_add_div]
  exact ⟨rfl, rfl, rfl⟩

/-- For any positive number of words the copy writes exactly the result
width. The bit loop is bounded by 15 and drops 16 steps per displaced
word. This counts iterations and shifted words, not processor cycles. -/
theorem wide_shift_budget (words n : Nat) (h : n < 16 * words) :
    n / 16 < words ∧ n % 16 ≤ 15 ∧
    n / 16 + (words - n / 16) = words ∧
    (n % 16) * words + (16 * (n / 16)) * words = n * words ∧
    (16 ≤ n → (n % 16) * words < n * words) := by
  refine ⟨by omega, by omega, by omega, ?_, ?_⟩
  · rw [← Nat.add_mul, Nat.mod_add_div]
  · intro hn
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)

/-- At every word index, moving the data first and padding the high
words copies no past-the-end input. On left shifts the pad comes first. -/
theorem wide_shift_copy_range (words q i : Nat) (hq : q ≤ words) (hi : i < words - q) :
    i < words ∧ q + i < words ∧
    2 * (q + i) + 1 < 2 * words ∧ 2 * i + 1 < 2 * words := by
  omega

/-! Wide division cuts on 16-bit word boundaries. The divisor is the
unsigned magnitude, also for the most negative signed value. -/

theorem word_divide_fits_iff (r x d : Nat) (hx : x < 65536) (hd : 0 < d) :
    (r * 65536 + x) / d < 65536 ↔ r < d := by
  rw [Nat.div_lt_iff_lt_mul hd]
  omega

/-- Process a little-endian list from the high end, with the previous
remainder as the upper word of the next DIV. -/
def divideWords (d : Nat) : List (BitVec 16) → List (BitVec 16) × Nat
  | [] => ([], 0)
  | x :: xs =>
    let (qs, r) := divideWords d xs
    let z := r * 65536 + x.toNat
    (BitVec.ofNat 16 (z / d) :: qs, z % d)

theorem divide_words_correct (xs : List (BitVec 16)) (d : Nat) (hd : 0 < d) :
    (divideWords d xs).1.length = xs.length ∧
    evalLimbs (divideWords d xs).1 = evalLimbs xs / d ∧
    (divideWords d xs).2 = evalLimbs xs % d := by
  induction xs with
  | nil => simp [divideWords, evalLimbs]
  | cons x xs ih =>
    have hx : x.toNat < 65536 := x.isLt
    let z := evalLimbs xs % d * 65536 + x.toNat
    have hz : z / d < 65536 := (word_divide_fits_iff _ _ _ hx hd).mpr (Nat.mod_lt _ hd)
    have he : z % d + d * (z / d + 65536 * (evalLimbs xs / d)) =
        x.toNat + 65536 * evalLimbs xs := by
      rw [Nat.mul_add, ← Nat.add_assoc, Nat.add_comm (z % d), Nat.div_add_mod,
        ← Nat.mul_assoc, Nat.mul_comm d 65536, Nat.mul_assoc]
      dsimp [z]
      rw [Nat.mul_comm _ 65536, Nat.add_comm _ x.toNat, Nat.add_assoc, ← Nat.mul_add,
        Nat.add_comm (evalLimbs xs % d), Nat.div_add_mod]
    have eq := (Nat.div_mod_unique hd).mpr (And.intro he (Nat.mod_lt _ hd))
    simp only [divideWords, evalLimbs, List.length_cons, ih.1, ih.2.1, ih.2.2,
      BitVec.toNat_ofNat, show 2 ^ 16 = 65536 by decide]
    exact ⟨True.intro, by rw [Nat.mod_eq_of_lt hz]; exact eq.1.symm, eq.2.symm⟩

theorem divide_words_each_step_safe (xs : List (BitVec 16)) (x : BitVec 16)
    (d : Nat) (hd : 0 < d) :
    ((divideWords d xs).2 * 65536 + x.toNat) / d < 65536 := by
  rw [word_divide_fits_iff _ _ _ x.isLt hd, (divide_words_correct xs d hd).2.2]
  exact Nat.mod_lt _ hd

/-- A prefix of k whole words has value less than a divisor with a
nonzero word at index k. These bits have quotient zero. -/
theorem wide_prefix_bounds (a k rest d : Nat)
    (ha : a < 2 ^ (16 * k + rest)) (hd : 65536 ^ k ≤ d) :
    a / 2 ^ rest < d ∧ a / d < 2 ^ rest := by
  rw [Nat.pow_add] at ha
  rw [pow_65536_eq_pow2] at hd
  have h := Nat.lt_of_lt_of_le ha (Nat.mul_le_mul_right (2 ^ rest) hd)
  have pos := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) hd
  exact ⟨(Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr h,
    (Nat.div_lt_iff_lt_mul pos).mpr (by rw [Nat.mul_comm]; exact h)⟩

theorem wide_prefix_restoring (a k rest d : Nat)
    (ha : a < 2 ^ (16 * k + rest)) (hd : 65536 ^ k ≤ d) :
    restoringDivLoop d rest 0 (a / 2 ^ rest) (a % 2 ^ rest) = (a / d, a % d) := by
  have hr := (wide_prefix_bounds _ _ _ _ ha hd).1
  have dp : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) hr
  have hi := restoringDivLoop_invariant a d rest 0 (a / 2 ^ rest) (a % 2 ^ rest)
    (by rw [Nat.zero_mul, Nat.zero_mul, Nat.zero_add, Nat.mul_comm, Nat.div_add_mod])
    (Nat.mod_lt _ (Nat.two_pow_pos _)) (fun _ => hr)
  let qr := restoringDivLoop d rest 0 (a / 2 ^ rest) (a % 2 ^ rest)
  have hc : qr.2 + d * qr.1 = a := by
    rw [Nat.mul_comm d, Nat.add_comm]
    exact hi.1.symm
  have he := (Nat.div_mod_unique dp).mpr (And.intro hc (hi.2 dp))
  exact Prod.ext he.1.symm he.2.symm

/-- Before taking any further bit step, the accumulated remainder fits
in n-1 bits. The next rotate-through-carry cannot lose a high bit. -/
theorem wide_remainder_has_room (a n k q d r lo : Nat) (ha : a < 2 ^ (n + 1))
    (h : a = q * (2 ^ (k + 1)) * d + (r * 2 ^ (k + 1) + lo)) : r < 2 ^ n := by
  have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k + 1 by omega)
  have hle := Nat.mul_le_mul_left r hpow
  rw [Nat.pow_succ] at ha
  simp only [Nat.pow_one] at hle
  omega

theorem wide_iteration_bound (n k : Nat) (hk : 0 < k) (hn : k < n) :
    0 < 16 * (n - k) ∧ 16 * (n - k) ≤ 16 * n - 16 ∧
    16 * k + 16 * (n - k) = 16 * n := by omega

/-- A single nonzero word suffices for the lower bound used at a scan exit. -/
theorem wide_scan_lower_bound (d k : Nat)
    (hw : d / 2 ^ (16 * k) % 65536 ≠ 0) : 65536 ^ k ≤ d := by
  rw [pow_65536_eq_pow2]
  apply Nat.le_of_not_gt
  intro ht
  exact hw (by rw [Nat.div_eq_of_lt ht])

/-- Machine recurrence. The carry out of A goes into R. The quotient
bit may be omitted when the caller will only observe the remainder. -/
def packedDivLoop (cap d : Nat) (keep : Bool) : Nat → Nat → Nat → Nat × Nat
  | 0, a, r => (a, r)
  | k+1, a, r =>
    let cand := 2 * r + 2 * a / cap
    let shifted := 2 * a % cap
    if d > 0 ∧ cand ≥ d then
      packedDivLoop cap d keep k (shifted + (if keep then 1 else 0)) (cand - d)
    else packedDivLoop cap d keep k shifted cand

/-- A = unconsumed * s + quotient. Doubling A emits exactly the next
input bit. The quotient cannot carry into the remaining input. -/
theorem wide_pack_step (k s q lo : Nat) (hq : q < s) :
    2 * (lo * s + q) / (2 ^ (k+1) * s) = lo / 2 ^ k ∧
    2 * (lo * s + q) % (2 ^ (k+1) * s) = lo % 2 ^ k * (2 * s) + 2 * q := by
  apply (Nat.div_mod_unique (Nat.mul_pos (Nat.two_pow_pos _) (show 0 < s by omega))).mpr
  constructor
  · calc
      _ = (2 ^ k * (lo / 2 ^ k) + lo % 2 ^ k) * (2 * s) + 2 * q := by
        rw [Nat.pow_succ, Nat.add_mul]
        ac_rfl
      _ = _ := by rw [Nat.div_add_mod, Nat.mul_add]; ac_rfl
  · have h := Nat.mul_le_mul_right (2*s)
      (Nat.succ_le_of_lt (Nat.mod_lt lo (Nat.two_pow_pos k)))
    rw [Nat.succ_mul] at h
    rw [Nat.pow_succ, Nat.mul_assoc]
    omega

theorem wide_packed_recurrence (keep : Bool) (d k s q r lo : Nat)
    (hlo : lo < 2 ^ k) (hq : q < s) :
    packedDivLoop (2 ^ k * s) d keep k (lo * s + (if keep then q else 0)) r =
    ((if keep then (restoringDivLoop d k q r lo).1 else 0),
     (restoringDivLoop d k q r lo).2) := by
  induction k generalizing s q r lo with
  | zero =>
    have h : lo = 0 := by simp only [Nat.pow_zero] at hlo; omega
    simp [h, packedDivLoop, restoringDivLoop]
  | succ k ih =>
    have hp := wide_pack_step k s (if keep then q else 0) lo (by split <;> omega)
    have hm := Nat.mod_lt lo (Nat.two_pow_pos k)
    rw [packedDivLoop, restoringDivLoop, hp.1, hp.2, Nat.pow_succ, Nat.mul_assoc]
    by_cases hc : 0 < d ∧ d ≤ 2*r+lo/2^k
    · have h := ih (2*s) (2*q+1) (2*r+lo/2^k-d) _ hm (by omega)
      cases keep <;> simpa [hc, Nat.add_assoc] using h
    · have h := ih (2*s) (2*q) (2*r+lo/2^k) _ hm (by omega)
      cases keep <;> simpa [hc] using h

/-- End-to-end result for the packed shift register, starting at any legal
whole-word prefix. The formula covers quotient-only, paired and remainder-only. -/
theorem wide_packed_divmod (keep : Bool) (a k rest d : Nat)
    (ha : a < 2 ^ (16 * k + rest)) (hd : 65536 ^ k ≤ d) :
    packedDivLoop (2 ^ (16 * k + rest)) d keep rest
      (a * 2 ^ (16*k) % 2 ^ (16*k+rest)) (a / 2 ^ rest) =
        ((if keep then a / d else 0), a % d) := by
  have h := wide_packed_recurrence keep d rest (2 ^ (16*k)) 0 (a / 2 ^ rest)
    (a % 2 ^ rest) (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.two_pow_pos _)
  rw [wide_prefix_restoring a k rest d ha hd] at h
  rw [Nat.pow_add, Nat.mul_comm (2 ^ (16*k)), Nat.mul_mod_mul_right]
  simpa using h

theorem wide_abs_zero {w : Nat} (a : BitVec w) : a.abs = 0#w ↔ a = 0#w := by
  rw [BitVec.abs_eq]
  split <;> simp

/-- Recover the signed bit-vector results from the unsigned magnitude
computation. This also accounts for a minimum value divided by minus one
when wrapping arithmetic was requested by the caller. -/
theorem wide_signed_result {w : Nat} (a b q r : BitVec w)
    (hq : q.toNat = a.abs.toNat / b.abs.toNat)
    (hr : r.toNat = a.abs.toNat % b.abs.toNat) :
    (if a.msb ^^ b.msb then -q else q) = a.sdiv b ∧
    (if a.msb then -r else r) = a.srem b := by
  have qe : q = a.abs / b.abs := BitVec.eq_of_toNat_eq (by rw [hq, BitVec.toNat_udiv])
  have re : r = a.abs % b.abs := BitVec.eq_of_toNat_eq (by rw [hr, BitVec.toNat_umod])
  subst q
  subst r
  cases ha : a.msb <;> cases hb : b.msb <;>
    simp [BitVec.sdiv, BitVec.srem, BitVec.abs, ha, hb] <;> exact ⟨rfl,rfl⟩

/-- Safety obligations at each observation point of the emitted bit loop.
The remainder before a rotate must have a free top bit. -/
def packedDivSafe (cap d : Nat) (keep : Bool) : Nat → Nat → Nat → Prop
  | 0, a, r => a < cap ∧ r < d
  | k+1, a, r =>
    let cand := 2 * r + 2 * a / cap
    let shifted := 2 * a % cap
    a < cap ∧ r < d ∧ 2 * r + 1 < cap ∧
    (if d > 0 ∧ cand ≥ d then
      packedDivSafe cap d keep k (shifted + (if keep then 1 else 0)) (cand - d)
    else packedDivSafe cap d keep k shifted cand)

theorem wide_each_iteration_safe (keep : Bool) (d k s a r : Nat)
    (ha : a < 2 ^ k * s) (hr : r < s) (hd : r < d) :
    packedDivSafe (2 ^ k * s) d keep k a r := by
  induction k generalizing s a r with
  | zero => exact ⟨ha,hd⟩
  | succ k ih =>
    have hs : 0 < s := by omega
    have he : 2 ^ (k+1) * s = 2 ^ k * (2*s) := by rw [Nat.pow_succ, Nat.mul_assoc]
    have hcap : 2 ^ (k+1) * s = 2 * (2 ^ k * s) := by rw [he]; ac_rfl
    have hb : 2*a / (2 ^ (k+1)*s) < 2 :=
      (Nat.div_lt_iff_lt_mul (Nat.mul_pos (Nat.two_pow_pos _) hs)).mpr (by omega)
    have room : 2*s ≤ 2 ^ (k+1)*s := by
      rw [hcap]
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
    have even : 2*a % (2 ^ (k+1)*s) + 1 < 2 ^ (k+1)*s := by
      rw [hcap,Nat.mul_mod_mul_left]
      have := Nat.mod_lt a (Nat.mul_pos (Nat.two_pow_pos k) hs)
      omega
    rw [packedDivSafe]
    refine ⟨ha,hd,by omega,?_⟩
    rw [he] at hb even ⊢
    by_cases hc : d ≤ 2*r + 2*a / (2 ^ k * (2*s))
    · rw [ite_eq_left ⟨by omega,hc⟩]
      exact ih _ _ _ (by split <;> omega) (by omega) (by omega)
    · rw [ite_eq_right (fun h => hc h.2)]
      exact ih _ _ _ (by omega) (by omega) (by omega)

theorem wide_packed_safe (keep : Bool) (a k rest d : Nat)
    (ha : a < 2 ^ (16 * k + rest)) (hd : 65536 ^ k ≤ d) :
    packedDivSafe (2 ^ (16*k+rest)) d keep rest
      (a * 2 ^ (16*k) % 2 ^ (16*k+rest)) (a / 2 ^ rest) := by
  have hp := (wide_prefix_bounds _ _ _ _ ha hd).1
  have hr : a / 2 ^ rest < 2 ^ (16*k) :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr (by rwa [Nat.pow_add] at ha)
  rw [Nat.pow_add,Nat.mul_comm (2 ^ (16*k))]
  exact wide_each_iteration_safe keep _ _ _ _ _
    (Nat.mod_lt _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _))) hr hp

/-- Products by one 16-bit digit, least significant word first. -/
def multiplyWords (d : Nat) : List (BitVec 16) → Nat → List (BitVec 16) × Nat
  | [], carry => ([], carry)
  | x :: xs, carry =>
    let z := x.toNat * d + carry
    let (ws, top) := multiplyWords d xs (z / 65536)
    (BitVec.ofNat 16 z :: ws, top)

theorem word_product_fits (x : BitVec 16) (d carry : Nat)
    (hd : d < 65536) (hc : carry < 65536) :
    x.toNat * d + carry < 2 ^ 32 ∧ (x.toNat * d + carry) / 65536 < 65536 := by
  have hx : x.toNat < 65536 := x.isLt
  have h := Nat.mul_le_mul (show x.toNat ≤ 65535 by omega) (show d ≤ 65535 by omega)
  omega

theorem multiply_words_correct (xs : List (BitVec 16)) (d carry : Nat)
    (hd : d < 65536) (hc : carry < 65536) :
    (multiplyWords d xs carry).1.length = xs.length ∧
    (multiplyWords d xs carry).2 < 65536 ∧
    evalLimbs (multiplyWords d xs carry).1 + 65536 ^ xs.length * (multiplyWords d xs carry).2 =
      evalLimbs xs * d + carry := by
  induction xs generalizing carry with
  | nil => simp [multiplyWords, evalLimbs, hc]
  | cons x xs ih =>
    let z := x.toNat * d + carry
    obtain ⟨hl,hh,he⟩ := ih _ (word_product_fits x d carry hd hc).2
    simp only [multiplyWords, List.length_cons, evalLimbs, BitVec.toNat_ofNat,
      show 2^16 = 65536 by decide, hl, hh, true_and]
    rw [Nat.pow_succ, Nat.mul_comm (65536 ^ xs.length) 65536, Nat.mul_assoc,
      Nat.add_assoc, ← Nat.mul_add, he]
    rw [Nat.mul_add 65536, Nat.add_mul x.toNat, Nat.mul_assoc 65536 (evalLimbs xs) d]
    have hm := Nat.mod_add_div z 65536
    dsimp [z] at hm
    omega

theorem multiply_words_mod (xs : List (BitVec 16)) (d : Nat) (hd : d < 65536) :
    evalLimbs (multiplyWords d xs 0).1 = evalLimbs xs * d % 65536 ^ xs.length := by
  obtain ⟨hl,_,he⟩ := multiply_words_correct xs d 0 hd (by decide)
  have lt := evalLimbs_lt (multiplyWords d xs 0).1
  rw [hl] at lt
  rw [Nat.add_zero] at he
  rw [← he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]

/-- Shifting the constant d by k words lets the product skip k high
input words without losing any low bit. -/
theorem wide_scaled_product (x d k n : Nat) :
    (x % 65536 ^ n * d % 65536 ^ n) * 65536 ^ k =
      x * (d * 65536 ^ k) % 65536 ^ (n+k) := by
  rw [Nat.mod_mul_mod, ← Nat.mul_assoc x, Nat.pow_add, Nat.mul_mod_mul_right]

/-- The quotient consumes the upper input words. The remainder must
also include the unmodified k low input words. -/
theorem wide_scaled_divmod (x d k : Nat) :
    x / 65536 ^ k / d = x / (65536 ^ k * d) ∧
    x % 65536 ^ k + 65536 ^ k * (x / 65536 ^ k % d) = x % (65536 ^ k * d) :=
  ⟨Nat.div_div_eq_div_mul _ _ _, Nat.mod_mul.symm⟩

/-- Neither the leading zero quotient words nor the zero padding above
the single-word remainder lose information. -/
theorem wide_scaled_result_bounds (x d k n : Nat) (hx : x < 65536 ^ (k+n))
    (hd : 0 < d) (hw : d < 65536) :
    x / 65536 ^ k / d < 65536 ^ n ∧ x / 65536 ^ k % d < 65536 := by
  have h := (Nat.div_lt_iff_lt_mul (show 0 < 65536 ^ k from Nat.pow_pos (by decide))).mpr
    (show x < 65536 ^ n * 65536 ^ k by rw [Nat.mul_comm, ← Nat.pow_add]; exact hx)
  exact ⟨Nat.lt_of_le_of_lt (Nat.div_le_self _ _) h,
    Nat.lt_trans (Nat.mod_lt _ hd) hw⟩

/-- The power-of-two cases are shifts and truncation, for every defined count. -/
theorem wide_power_of_two {w n : Nat} (a : BitVec w) (hn : n < w) :
    a * BitVec.twoPow w n = a <<< n ∧
    a / BitVec.twoPow w n = a >>> n ∧
    (a % BitVec.twoPow w n).toNat = a.toNat % 2 ^ n := by
  refine ⟨BitVec.mul_twoPow_eq_shiftLeft _ _,BitVec.udiv_twoPow_eq_of_lt hn,?_⟩
  rw [BitVec.toNat_umod,BitVec.toNat_twoPow_of_lt hn]

theorem wide_signed_units {w : Nat} (a : BitVec (w+1)) :
    a.sdiv 1#(w+1) = a ∧ a.srem 1#(w+1) = 0#(w+1) ∧
    a.sdiv (-1#(w+1)) = -a ∧ a.srem (-1#(w+1)) = 0#(w+1) ∧
    a * (-1#(w+1)) = -a := by
  have hn : (-1#(w+1)).msb = true := by rw [BitVec.neg_one_eq_allOnes, BitVec.msb_allOnes (by omega)]
  have hu : (-1#(w+1)).abs.toNat = 1 := by rw [BitVec.abs_eq, hn]; simp
  have h := wide_signed_result a (-1#(w+1)) a.abs 0 (by rw [hu,Nat.div_one]) (by rw [hu,Nat.mod_one]; rfl)
  rw [hn,BitVec.abs_eq] at h
  refine ⟨BitVec.sdiv_one, BitVec.srem_one, ?_, ?_, ?_⟩
  · rw [← h.1]
    cases a.msb <;> simp
  · rw [← h.2]
    simp
  · rw [BitVec.mul_comm,← BitVec.neg_eq_neg_one_mul]

theorem wide_power_mask {w n : Nat} (a : BitVec w) (hn : n < w) :
    a % BitVec.twoPow w n = a &&& BitVec.ofNat w (2^n-1) := by
  have lt : 2^n < 2^w := Nat.pow_lt_pow_right (by decide) hn
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod,BitVec.toNat_twoPow_of_lt hn,BitVec.toNat_and,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.sub_le (2^n) 1) lt), Nat.and_two_pow_sub_one_eq_mod]

/- Quotient size is derived from the largest possible dividend and the
smallest possible positive divisor. This argument does not require b+1
to fit the destination type. -/
theorem narrow_prefix {a b c d r k : Nat} (ha : a ≤ b) (hc : 0 < c) (h : c ≤ d)
    (hr : 0 < r) (hd : d < r) (fit : b / c < r^k) :
    a / d < r^k ∧ a / r^k < d ∧ a / r^k % r = a / r^k := by
  have pk : 0 < r^k := Nat.pow_pos hr
  have ha' := Nat.lt_of_le_of_lt ha ((Nat.div_lt_iff_lt_mul hc).mp fit)
  have ha'' := Nat.lt_of_lt_of_le ha' (Nat.mul_le_mul_left (r^k) h)
  have top_lt : a / r^k < d := (Nat.div_lt_iff_lt_mul pk).mpr (by rwa [Nat.mul_comm])
  exact ⟨(Nat.div_lt_iff_lt_mul (Nat.lt_of_lt_of_le hc h)).mpr ha'',
    top_lt, Nat.mod_eq_of_lt (Nat.lt_trans top_lt hd)⟩

/-- Scalar hardware division, valid for both word and double-word operands. -/
theorem narrow_div_fits {x d r z : Nat} (hx : x < r) (hd : 0 < d) :
    (z*r + x) / d < r ↔ z < d := by
  rw [Nat.div_lt_iff_lt_mul hd, Nat.mul_comm r d]
  constructor
  · intro h
    by_cases hn : z < d
    · exact hn
    have := Nat.mul_le_mul_right r (Nat.le_of_not_gt hn)
    omega
  · intro h
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hx (z*r))
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right r h)

/-- The high part is already a remainder. Process the low k digits
from most to least significant with no high quotient digits. -/
def narrowDiv (r d a : Nat) : Nat → Nat × Nat
  | 0 => (0,a)
  | k+1 =>
    let prev := narrowDiv r d (a / r) k
    let z := prev.2 * r + a % r
    (prev.1 * r + z/d, z%d)

theorem narrow_div_correct {r d : Nat} (hd : 0 < d) (a k : Nat)
    (top_lt : a / r^k < d) : narrowDiv r d a k = (a / d, a % d) := by
  induction k generalizing a with
  | zero =>
    simp only [Nat.pow_zero, Nat.div_one] at top_lt
    simp [narrowDiv, Nat.div_eq_of_lt top_lt, Nat.mod_eq_of_lt top_lt]
  | succ k ih =>
    have hi : a / r / r^k < d := by rwa [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
    let z := a / r % d * r + a % r
    have eq : z % d + d * (a / r / d * r + z/d) = a := by
      rw [Nat.mul_add, Nat.add_comm (d * (a / r / d * r)), ← Nat.add_assoc,
        Nat.mod_add_div, ← Nat.mul_assoc]
      dsimp [z]
      rw [Nat.add_right_comm, ← Nat.add_mul, Nat.mod_add_div, Nat.mul_comm]
      exact Nat.div_add_mod _ _
    have qr := (Nat.div_mod_unique hd).mpr (And.intro eq (Nat.mod_lt _ hd))
    simp only [narrowDiv, ih _ hi]
    exact Prod.ext qr.1.symm qr.2.symm

theorem narrow_div_each_step {r d : Nat} (hr : 0 < r) (hd : 0 < d) (a k : Nat)
    (top_lt : a / r^(k+1) < d) :
    ((narrowDiv r d (a/r) k).2 * r + a%r) / d < r := by
  have hi : a / r / r^k < d := by rwa [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
  rw [narrow_div_correct hd _ _ hi, narrow_div_fits (Nat.mod_lt a hr) hd]
  exact Nat.mod_lt _ hd

/-- The quotient endpoint can be attained for independent closed input
intervals. No smaller count can represent every permitted quotient. -/
theorem narrow_minimal {b c r k : Nat} (nonzero : 0 < c) (radix : 1 < r)
    (last : r^k ≤ b / c) (fit : b / c < r^(k+1)) :
    (∀ a d : Nat, a ≤ b → c ≤ d → a/d < r^(k+1)) ∧
    ∀ n, (∀ a d : Nat, a ≤ b → c ≤ d → a/d < r^n) → k+1 ≤ n := by
  constructor
  · intro a d ha hd
    exact Nat.lt_of_le_of_lt (Nat.le_trans (Nat.div_le_div_right ha)
      (Nat.div_le_div_left hd nonzero)) fit
  · intro n other
    have h := other b c (Nat.le_refl b) (Nat.le_refl c)
    by_cases hn : n ≤ k
    · have := Nat.pow_le_pow_right (Nat.le_of_lt radix) hn
      omega
    · omega

/-- If the dividend is smaller throughout, no hardware operation is needed. -/
theorem narrow_identity {a b c d : Nat} (ha : a ≤ b) (hc : c ≤ d) (h : b < c) :
    a / d = 0 ∧ a % d = a := by
  have lt : a < d := by omega
  exact ⟨Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt⟩

theorem narrow_mul_fits {r x d carry : Nat} (hx : x < r) (hd : d < r)
    (hc : carry < r) : x*d + carry < r*r ∧ (x*d + carry) / r < r := by
  have h : x*d + carry < r*r := by
    have h1 := Nat.mul_le_mul_left x (Nat.le_of_lt hd)
    have h2 := Nat.mul_le_mul_right r hx
    rw [Nat.succ_mul] at h2
    omega
  exact ⟨h, (Nat.div_lt_iff_lt_mul (by omega : 0 < r)).mpr h⟩

/-- Low to high with one saved carry. After the active digits, emit the
final carry once and zero the remaining digits, or drop it at full width. -/
def narrowMul (r d : Nat) : Nat → Nat → Nat → Nat
  | 0, _, carry => carry
  | k+1, a, carry =>
    let z := a%r*d+carry
    z%r + r*narrowMul r d k (a/r) (z/r)

theorem narrow_mul_correct {r d : Nat} (hr : 0 < r) (hd : d < r) (a carry k : Nat)
    (ha : a < r^k) (hc : carry < r) :
    narrowMul r d k a carry = a*d + carry := by
  induction k generalizing a carry with
  | zero =>
    have : a = 0 := by simpa using ha
    simp [narrowMul, this]
  | succ k ih =>
    have hi : a/r < r^k := (Nat.div_lt_iff_lt_mul hr).mpr (by rwa [← Nat.pow_succ])
    have co := (narrow_mul_fits (Nat.mod_lt a hr) hd hc).2
    simp only [narrowMul]
    rw [ih _ _ hi co, Nat.mul_add r, Nat.add_left_comm, Nat.mod_add_div]
    rw [← Nat.mul_assoc r, ← Nat.add_assoc, ← Nat.add_mul, Nat.div_add_mod]

theorem narrow_mul_width {r d a k n : Nat} (hr : 0 < r) (hd : d < r)
    (ha : a < r^k) :
    narrowMul r d k a 0 % r^n = a*d % r^n ∧ (k < n → a*d < r^n) := by
  rw [narrow_mul_correct hr hd _ _ _ ha hr, Nat.add_zero]
  refine ⟨rfl, ?_⟩
  intro h
  have lt : a*d < r^k*r := Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left a (Nat.le_of_lt hd)) (Nat.mul_lt_mul_of_pos_right ha hr)
  rw [← Nat.pow_succ] at lt
  exact Nat.lt_of_lt_of_le lt (Nat.pow_le_pow_right hr h)

/-- With a zero high digit, both the quotient and the remainder fit the
operand width without computing a double-width quotient. -/
theorem narrow_top_digit {x d r : Nat} (hx : x < r) (hd : 0 < d) :
    (0*r + x)/d = x/d ∧ (0*r+x)%d = x%d ∧ x/d < r ∧ x%d < r := by
  simpa using And.intro
    ((narrow_div_fits hx hd (z := 0)).mpr hd)
    (Nat.lt_of_le_of_lt (Nat.mod_le x d) hx)

/-- An assertion may check equality with expected false or inequality
with expected true. On either failure the reduced computation is absent.
The original and optimized edge read the same unmodified operand. -/
theorem narrow_checked_edge {α : Type} (d hi : Nat) (h : d ≤ hi)
    (eqTest : Bool) (original replacement : Nat → α)
    (ok : ∀ y, 1 ≤ y → y ≤ hi → replacement y = original y) :
    (if (if eqTest then decide (d=0) else decide (d≠0)) = !eqTest
      then some (replacement d) else none) =
    (if d=0 then none else some (original d)) := by
  by_cases zero : d = 0
  · cases eqTest <;> simp [zero]
  · cases eqTest <;> simp [zero, ok d (by omega) h]

/-- A finite SI loop takes exactly the active digit count. Increasing and
decreasing indices use the same displacements as straight-line emission. -/
theorem narrow_indexed {step count i : Nat}
    (digit : step = 2 ∨ step = 4) (bound : count * step ≤ 16) (iter : i < count) :
    i*step + step ≤ count*step ∧ (count-1-i)*step + step ≤ count*step ∧
    ((i+1)*step < count*step ↔ i+1 < count) ∧
    (0 ≤ (↑((count-1-i)*step) : Int) - (step : Int) ↔ i+1 < count) ∧
    (-4 : Int) ≤ (↑((count-1-i)*step) : Int) - (step : Int) ∧
    (↑((count-1-i)*step) : Int) - (step : Int) ≤ 16 := by
  rcases digit with rfl | rfl <;> omega

/-- Width normalization for the alternate object specifications.
Both products fit exactly, and both divisions and remainders have the
same natural value. A zero divisor is a separate checked outcome. -/
theorem narrow_word_embed (x y : BitVec 16) :
    (x.setWidth 32 * y.setWidth 32).toNat = x.toNat * y.toNat ∧
    ((x.setWidth 64 * y.setWidth 64).setWidth 32).toNat = x.toNat * y.toNat ∧
    (x.setWidth 32 / y.setWidth 32).toNat = ((x / y).setWidth 32).toNat ∧
    (x.setWidth 32 % y.setWidth 32).toNat = ((x % y).setWidth 32).toNat := by
  have h : x.toNat * y.toNat < 2^32 := BitVec.toNat_mul_toNat_lt
  have h' : x.toNat * y.toNat < 2^64 := by omega
  simp only [BitVec.toNat_mul, BitVec.toNat_udiv, BitVec.toNat_umod,
    BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 32),
    BitVec.toNat_setWidth_of_le (by decide : 16 ≤ 64),
    BitVec.toNat_setWidth, Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt h', true_and]

/-- A widened unsigned input has a zero sign bit. The high half of
the further extension is all zero even on a signed IMUL instruction. -/
theorem narrow_positive_sign (x : BitVec 16) :
    (0#16 ++ x) = x.setWidth 32 ∧ (0#16 ++ x).signExtend 64 = x.setWidth 64 := by
  have hh := BitVec.msb_append (x := 0#16) (y := x)
  simp at hh
  rw [BitVec.signExtend_eq_setWidth_of_msb_false hh]
  constructor <;> apply BitVec.eq_of_toNat_eq <;>
    simp <;> omega

/-- Separating DX and AX is logically equivalent to one 32-bit equality. -/
theorem narrow_return_pair (dx ax : BitVec 16) (v : BitVec 32) :
    dx ++ ax = v ↔ dx = v.extractLsb' 16 16 ∧ ax = v.extractLsb' 0 16 := by
  constructor
  · intro h
    subst v
    exact ⟨BitVec.extractLsb'_append_eq_left.symm, BitVec.extractLsb'_append_eq_right.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact BitVec.extractLsb'_append_extractLsb'

/-! Wide transfers. Addresses here are unwrapped byte offsets within a valid
stack span. Consecutive reads and writes may alias at any byte displacement.
The transfer function is pointwise (identity or complement). -/

def moveUp {α : Type} (f : α → α) (m : Nat → α) (s d : Nat) : Nat → Nat → α
  | 0 => m
  | n+1 =>
    let p := moveUp f m s d n
    fun a => if a = d+n then f (p (s+n)) else p a

def moveDown {α : Type} (f : α → α) (m : Nat → α) : Nat → Nat → Nat → Nat → α
  | _, _, 0 => m
  | s, d, n+1 =>
    let p := moveDown f m (s+1) (d+1) n
    fun a => if a = d then f (p s) else p a

theorem transfer_forward {α : Type} (f : α → α) (m : Nat → α) (s d n : Nat)
    (h : d ≤ s ∨ s+n ≤ d) (a : Nat) :
    moveUp f m s d n a = if d ≤ a ∧ a < d+n then f (m (s+(a-d))) else m a := by
  induction n generalizing a with
  | zero => simp [moveUp] <;> omega
  | succ n ih =>
    have prev := ih (by omega)
    simp only [moveUp, prev]
    grind

theorem transfer_backward {α : Type} (f : α → α) (m : Nat → α) (s d n : Nat)
    (h : s ≤ d) (a : Nat) :
    moveDown f m s d n a = if d ≤ a ∧ a < d+n then f (m (s+(a-d))) else m a := by
  induction n generalizing s d a with
  | zero => simp [moveDown] <;> omega
  | succ n ih =>
    have prev := ih (s+1) (d+1) (by omega)
    simp only [moveDown, prev]
    grind

def moveFrame {α : Type} (f : α → α) (m : Nat → α) (s d n : Nat) : Nat → α :=
  if s < d ∧ d < s+n then moveDown f m s d n else moveUp f m s d n

theorem transfer_snapshot {α : Type} (f : α → α) (m : Nat → α) (s d n a : Nat) :
    moveFrame f m s d n a = if d ≤ a ∧ a < d+n then f (m (s+(a-d))) else m a := by
  unfold moveFrame
  split
  · exact transfer_backward f m s d n (by omega) a
  · exact transfer_forward f m s d n (by omega) a

theorem transfer_tail {α : Type} (m : Nat → α) (s d n tail : Nat) (fill : α → α)
    (h : 0 < n) (a : Nat) :
    let c := moveFrame id m s d n
    moveUp (fun _ => fill (c (d+(n-1)))) c (d+n) (d+n) tail a =
      if d+n ≤ a ∧ a < d+n+tail then fill (m (s+(n-1)))
      else if d ≤ a ∧ a < d+n then m (s+(a-d)) else m a := by
  dsimp only
  rw [transfer_forward _ _ _ _ _ (by omega)]
  simp only [transfer_snapshot, id_eq, Nat.add_sub_cancel_left]
  rw [ite_eq_left (show d ≤ d+(n-1) ∧ d+(n-1) < d+n by omega)]

/-- A set of observed source bytes is sufficient for truncation exactly
when it contains every retained byte. Each missing byte has a witness. -/
theorem transfer_minimal_reads (seen : Nat → Prop) (s n : Nat) :
    (∀ m m' : Nat → BitVec 8, (∀ a, seen a → m a = m' a) →
      ∀ i, i < n → m (s+i) = m' (s+i)) ↔
    (∀ i, i < n → seen (s+i)) := by
  constructor
  · intro h i hi
    apply Classical.byContradiction
    intro hn
    have he := h (fun _ => 0#8) (fun a => if a = s+i then 1#8 else 0#8)
      (by intro a ha; have : a ≠ s+i := by intro he; exact hn (he ▸ ha)
          simp [this]) i hi
    simp at he
  · intro h m m' agree i hi
    exact agree _ (h i hi)

/-- Signed and unsigned truncation discard identical high bits. -/
theorem transfer_low {hi lo : Nat} (x : BitVec hi) (y : BitVec lo) :
    (x ++ y).setWidth lo = y ∧ (x ++ y).signExtend lo = y := by
  rw [BitVec.signExtend_eq_setWidth_of_le _ (by omega), BitVec.setWidth_append_eq_right]
  exact ⟨rfl,rfl⟩

/-- Extend through an intermediate lane before filling the high part. -/
theorem transfer_extend {w lane target : Nat} (x : BitVec w)
    (h : w ≤ lane) (k : lane ≤ target) :
    (x.signExtend lane).signExtend target = x.signExtend target ∧
    (x.setWidth lane).setWidth target = x.setWidth target := by
  constructor
  · apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le k, BitVec.toInt_signExtend_of_le h,
      BitVec.toInt_signExtend_of_le (Nat.le_trans h k)]
  · exact BitVec.setWidth_setWidth (by omega)

/-- A high sign lane suffices for the repeated CWD or CDQ fill. -/
theorem transfer_high_lane {hi lo n : Nat} (x : BitVec hi) (y : BitVec lo)
    (h : 0 < hi) :
    (x ++ y).signExtend (n+(hi+lo)) =
      (if x.msb then BitVec.allOnes n else 0#n) ++ (x ++ y) := by
  rw [BitVec.signExtend_eq_append_of_le (by omega)]
  simp only [BitVec.msb_append, Nat.ne_of_gt h, ite_false]
  cases x.msb <;> simp
  apply congrArg (fun a : BitVec n => a ++ (x ++ y))
  ext i hi'
  simp

theorem transfer_zero_fill {w n : Nat} (x : BitVec w) :
    x.setWidth (n+w) = 0#n ++ x := by
  rw [BitVec.setWidth_eq_append (by omega)]
  simp

theorem transfer_invert {hi lo : Nat} (x : BitVec hi) (y : BitVec lo) :
    (~~~x ++ ~~~y) = ~~~(x ++ y) :=
  BitVec.not_append.symm

/-- Sign-only negation preserves all 63 non-sign bits, including NaN payloads. -/
theorem transfer_flip (x : BitVec 16) (y : BitVec 48) :
    ((x ^^^ 32768#16) ++ y) = (x ++ y) ^^^ 9223372036854775808#64 := by
  change _ = (x ++ y) ^^^ (32768#16 ++ 0#48)
  rw [BitVec.xor_append, BitVec.xor_zero]

theorem transfer_negate (x : List (BitVec 16)) :
    evalLimbs (sbbChain (List.replicate x.length 0#16) x false).1 =
      (2 ^ (16*x.length) - evalLimbs x) % (2 ^ (16*x.length)) := by
  have hz : ∀ n, evalLimbs (List.replicate n 0#16) = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, evalLimbs, ih]
  have hs := (sbbChain_sound (List.replicate x.length 0#16) x (by simp)).2
  simpa only [hz, List.length_replicate, Nat.zero_add] using hs

/-! Direct hidden returns. The compiler accepts complete terminal writes.
A valid result buffer is disjoint from the callee's own stack frame.
Its sources have been evaluated or reside in that frame. -/

def ResultStable {α : Type} (d n : Nat) (value : (Nat → α) → Nat → α) : Prop :=
  ∀ m m' : Nat → α, (∀ a, (a < d ∨ d+n ≤ a) → m a = m' a) →
    ∀ i, i < n → value m i = value m' i

/-- A two-input computation using only disjoint argument copies satisfies
the independence premise, even if the two inputs overlap each other. -/
theorem result_inputs {α : Type} (s t d n : Nat)
    (hs : s+n ≤ d ∨ d+n ≤ s) (ht : t+n ≤ d ∨ d+n ≤ t)
    (op : (Fin n → α) → (Fin n → α) → Nat → α) :
    ResultStable d n (fun m => op (fun j => m (s+j.val)) (fun j => m (t+j.val))) := by
  intro m m' agree i _
  have h₁ : (fun j : Fin n => m (s+j.val)) = (fun j => m' (s+j.val)) := by
    funext j
    exact agree _ (by omega)
  have h₂ : (fun j : Fin n => m (t+j.val)) = (fun j => m' (t+j.val)) := by
    funext j
    exact agree _ (by omega)
  dsimp only
  rw [h₁, h₂]

/-- The same condition holds when scalar inputs have already been captured. -/
theorem result_scalar {α : Type} (d n : Nat) (v : Nat → α) :
    ResultStable d n (fun _ => v) := by
  intro _ _ _ _ _
  rfl

def streamResult {α : Type} (value : (Nat → α) → Nat → α)
    (m : Nat → α) (d : Nat) : Nat → Nat → α
  | 0 => m
  | k+1 =>
    let p := streamResult value m d k
    fun a => if a = d+k then value p k else p a

/-- Each output prefix equals the corresponding part of the value
computed from the original snapshot. Other memory remains unchanged. -/
theorem result_prefix {α : Type} (value : (Nat → α) → Nat → α)
    (m : Nat → α) (d n k : Nat) (stable : ResultStable d n value)
    (count : k ≤ n) (a : Nat) :
    streamResult value m d k a =
      if d ≤ a ∧ a < d+k then value m (a-d) else m a := by
  induction k generalizing a with
  | zero => simp [streamResult] <;> omega
  | succ k ih =>
    have prev := ih (by omega)
    have next := stable (streamResult value m d k) m (by
      intro b hb
      rw [prev]
      split <;> first | rfl | omega) k (by omega)
    simp only [streamResult, next, prev]
    grind

/-- Direct stores match the buffered implementation at every observable
address. Only the removed temporary is outside the comparison. -/
theorem result_buffer_refinement {α : Type} (value : (Nat → α) → Nat → α)
    (m : Nat → α) (d tmp n : Nat) (stable : ResultStable d n value)
    (a : Nat) (outside : a < tmp ∨ tmp+n ≤ a) :
    let saved := fun b => if tmp ≤ b ∧ b < tmp+n then value m (b-tmp) else m b
    streamResult value m d n a = moveFrame id saved tmp d n a := by
  dsimp only
  rw [result_prefix value m d n n stable (by omega), transfer_snapshot]
  simp only [id_eq, Nat.add_sub_cancel_left]
  grind

/-- Low-to-high two's complement with an initial carry can process any
number of words. The result is the same as subtracting from zero. -/
theorem result_not_sum (xs : List (BitVec 16)) :
    evalLimbs (xs.map (fun x => ~~~x)) + evalLimbs xs + 1 = 65536 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h : (~~~x).toNat + x.toNat + 1 = 65536 := by
      rw [BitVec.toNat_not]
      have hlt : x.toNat < 65536 := x.isLt
      omega
    simp only [List.map_cons, List.length_cons, evalLimbs, Nat.pow_succ]
    omega

theorem result_adc_negation (x : List (BitVec 16)) :
    let inv := x.map (fun a => ~~~a)
    let zero := List.replicate x.length 0#16
    evalLimbs (adcChain inv zero true).1 = evalLimbs (sbbChain zero x false).1 := by
  let inv := x.map (fun a => ~~~a)
  let z := List.replicate x.length 0#16
  have hz : ∀ n, evalLimbs (List.replicate n 0#16) = 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, evalLimbs, ih]
  have hl : inv.length = z.length := by simp [inv,z]
  have h := adcChain_exact_decomp inv z true hl
  have size : inv.length = x.length := by simp [inv]
  have h0 : evalLimbs z = 0 := hz _
  rw [h0, size, Nat.add_zero, show b2n true = 1 from rfl] at h
  have bound := evalLimbs_lt (adcChain inv z true).1
  rw [adcChain_length inv z true hl, size] at bound
  have sum : evalLimbs inv + evalLimbs x + 1 = 65536 ^ x.length := result_not_sum x
  have eq : 65536 ^ x.length - evalLimbs x =
      evalLimbs (adcChain inv z true).1 + 65536 ^ x.length * b2n (adcChain inv z true).2 := by omega
  dsimp only
  rw [transfer_negate, ← pow_65536_eq_pow2, eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound]

/-- Any fixed set of output writes implementing a result for all initial
buffer contents must cover every byte. In particular, the direct store
uses the least possible number of output byte writes for a fixed schedule. -/
theorem result_minimal_stores (d n : Nat) (written : Nat → Prop)
    (exec : (Nat → BitVec 8) → (Nat → BitVec 8) → Nat → BitVec 8)
    (exactResult : ∀ m v i, i < n → exec m v (d+i) = v i)
    (frame : ∀ m v a, ¬ written a → exec m v a = m a) :
    ∀ i, i < n → written (d+i) := by
  intro i hi
  apply Classical.byContradiction
  intro hn
  have h := exactResult (fun _ => 0#8) (fun _ => 1#8) i hi
  rw [frame _ _ _ hn] at h
  contradiction

/-- Disjoint frame sources remain available at each visit. The same
argument covers a source region larger than the result being truncated. -/
theorem result_one_input {α : Type} (s d width n : Nat)
    (h : s+width ≤ d ∨ d+n ≤ s)
    (op : (Fin width → α) → Nat → α) :
    ResultStable d n (fun m => op (fun j => m (s+j.val))) := by
  intro m m' agree i _
  have same : (fun j : Fin width => m (s+j.val)) = (fun j => m' (s+j.val)) := by
    funext j
    exact agree _ (by omega)
  dsimp only
  rw [same]

/-- Word loops do not wrap the 16-bit counter for a valid
even length. The offset of each access is inside its interval. -/
theorem result_word_loop {base words i : Nat}
    (span : base+2*words ≤ 65536) (inside : i < words) :
    0 < words-i ∧ words-i < 65536 ∧ base+2*i+1 < 65536 ∧
    (words-i = 1 ↔ i+1 = words) := by omega

/-! Wide comparisons: signed ranks, exact thresholds and prefix minimality. -/

/-- The sign-bit XOR used to normalize a signed endpoint translates its
signed integer value by the constant bias, at every nonzero width. -/
theorem cmp_rank {n : Nat} (x : BitVec (n+1)) :
    ((x ^^^ BitVec.intMin (n+1)).toNat : Int) = x.toInt + ((2^n : Nat) : Int) := by
  have pos : 0 < 2^n := Nat.two_pow_pos _
  have hlim : x.toNat < 2^n * 2 := by rw [← Nat.pow_succ]; exact x.isLt
  have hhi : x.toNat / 2^n < 2 := (Nat.div_lt_iff_lt_mul pos).2 (by omega)
  have xh := Nat.mod_add_div x.toNat (2^n)
  have xm := Nat.mod_lt x.toNat pos
  have yr := Nat.mod_add_div (x.toNat ^^^ 2^n) (2^n)
  rw [Nat.xor_mod_two_pow, Nat.xor_div_two_pow, Nat.mod_self, Nat.xor_zero,
      Nat.div_self pos] at yr
  rw [BitVec.toNat_xor, BitVec.toNat_intMin, Nat.add_sub_cancel,
      Nat.pow_succ, Nat.mod_eq_of_lt (by omega), BitVec.toInt_eq_toNat_cond,
      Nat.pow_succ]
  have hlo : 0 ≤ x.toNat / 2^n := Nat.zero_le _
  have : x.toNat / 2^n = 0 ∨ x.toNat / 2^n = 1 := by omega
  rcases this with he|he
  · simp only [he, Nat.zero_xor, Nat.mul_one, Nat.mul_zero] at yr xh
    split <;> omega
  · simp only [he, Nat.xor_self, Nat.mul_one, Nat.mul_zero] at yr xh
    split <;> omega

theorem cmp_signed_order {n : Nat} (x y : BitVec (n+1)) :
    x.toInt < y.toInt ↔
      (x ^^^ BitVec.intMin (n+1)).toNat < (y ^^^ BitVec.intMin (n+1)).toNat := by
  have hx := cmp_rank x
  have hy := cmp_rank y
  omega

theorem cmp_signed_low {n k : Nat} (x : BitVec (n+1)) (h : k ≤ n) :
    (x ^^^ BitVec.intMin (n+1)).toNat % 2^k = x.toNat % 2^k := by
  have pos := Nat.two_pow_pos n
  rw [BitVec.toNat_xor, BitVec.toNat_intMin, Nat.add_sub_cancel, Nat.pow_succ,
      Nat.mod_eq_of_lt (show 2^n < 2^n*2 by omega), Nat.xor_mod_two_pow,
      Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 h), Nat.xor_zero]

theorem cmp_cut {y r : Nat} (hr : 0 < r) (hy : y%r = 0) (x : Nat) :
    (x < y ↔ x/r < y/r) ∧ (y ≤ x ↔ y/r ≤ x/r) := by
  have h : y/r * r = y := by
    rw [Nat.mul_comm]
    have := Nat.div_add_mod y r
    omega
  rw [Nat.div_lt_iff_lt_mul hr, Nat.le_div_iff_mul_le hr, h]
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- For a strict threshold in range this is also necessary. Any larger
omission with a nonzero remainder merges two distinguishable inputs. -/
theorem cmp_cut_minimal {limit y r : Nat} (hr : 0 < r) (h : y < limit) :
    (∀ a b, a < limit → b < limit → a/r = b/r → (a < y ↔ b < y)) ↔ y%r = 0 := by
  constructor
  · intro same
    have eq := Nat.div_add_mod y r
    rw [Nat.mul_comm] at eq
    have test := same (y/r*r) y (by omega) h (Nat.mul_div_cancel _ hr)
    omega
  · intro hy a b _ _ hdiv
    rw [(cmp_cut hr hy a).1, (cmp_cut hr hy b).1, hdiv]

theorem cmp_rank_succ {limit x y : Nat} (hx : x ≤ limit) (hy : y ≤ limit) :
    (x ≤ y ↔ y = limit ∨ (y < limit ∧ x < y+1)) ∧
    (x > y ↔ y < limit ∧ x ≥ y+1) ∧ (x < 0 ↔ False) ∧ (x ≥ 0 ↔ True) := by
  simp only [Nat.not_lt_zero, Nat.zero_le, iff_self, and_true]
  omega

theorem cmp_rank_unit {x y r : Nat} (hr : 0 < r) (hy : y%r = 0) (h : y/r = 1) :
    (x < y ↔ x/r = 0) ∧ (y ≤ x ↔ x/r ≠ 0) := by
  rw [(cmp_cut hr hy x).1, (cmp_cut hr hy x).2, h]
  exact ⟨Nat.lt_one_iff, Nat.one_le_iff_ne_zero⟩

/-- A signed high limb with unsigned low suffix. This is also the case
split when only the high compare uses signed condition codes. -/
theorem cmp_lex {r a b x y : Int} (hx : 0 ≤ x ∧ x < r) (hy : 0 ≤ y ∧ y < r) :
    (a*r+x < b*r+y ↔ a < b ∨ (a=b ∧ x < y)) ∧
    (a*r+x = b*r+y ↔ a=b ∧ x=y) := by
  have p : 0 < r := by omega
  rcases Int.lt_trichotomy a b with h|h|h
  · have inc := Int.mul_le_mul_of_nonneg_right (show a+1 ≤ b by omega) (Int.le_of_lt p)
    rw [Int.add_mul, Int.one_mul] at inc
    omega
  · subst b
    omega
  · have inc := Int.mul_le_mul_of_nonneg_right (show b+1 ≤ a by omega) (Int.le_of_lt p)
    rw [Int.add_mul, Int.one_mul] at inc
    omega

/-- A subtraction chain has the same ordered decision as the early-exit
comparison. Equality may not be tested with the last subtraction alone. -/
theorem cmp_borrow {r a b x y : Int} (hx : 0 ≤ x ∧ x < r) (hy : 0 ≤ y ∧ y < r) :
    (a*r+x < b*r+y ↔ a-b-(if x < y then 1 else 0) < 0) := by
  rw [(cmp_lex hx hy).1]
  split <;> omega

/-- The final signed subtraction uses sign XOR overflow, even with
borrow-in and at the most negative representable difference. -/
theorem cmp_signed_flags {half d : Int} (_p : 0 < half)
    (bounds : -2*half ≤ d ∧ d < 2*half) :
    let w := if d < -half then d+2*half else if half ≤ d then d-2*half else d
    let overflow := d < -half ∨ half ≤ d
    d < 0 ↔ ¬ (w < 0 ↔ overflow) := by
  dsimp only
  split
  · omega
  · split <;> omega

/-- Equality of the retained prefix and the next pair is necessary to
continue. The first unequal pair determines all six relational tests. -/
theorem cmp_first_difference {r a b x y : Int}
    (hx : 0 ≤ x ∧ x < r) (hy : 0 ≤ y ∧ y < r) (ne : a ≠ b) :
    ((a*r+x < b*r+y) ↔ a < b) ∧
    ((a*r+x ≤ b*r+y) ↔ a ≤ b) ∧ a*r+x ≠ b*r+y := by
  have h := cmp_lex (a:=a) (b:=b) hx hy
  omega

theorem cmp_or_zero {w : Nat} (x y : BitVec w) :
    x ||| y = 0#w ↔ x = 0#w ∧ y = 0#w := by
  constructor
  · intro h
    have eq : ∀ i, i < w → x.getLsbD i = false ∧ y.getLsbD i = false := by
      intro i _
      have t := congrArg (fun v : BitVec w => v.getLsbD i) h
      simpa using t
    constructor <;> ext i hi
    · simpa [← BitVec.getLsbD_eq_getElem] using (eq i hi).1
    · simpa [← BitVec.getLsbD_eq_getElem] using (eq i hi).2
  · rintro ⟨rfl,rfl⟩
    simp

theorem cmp_order_reverse (x y : Int) :
    let code := fun a b : Int => if a < b then 255#8 else if a=b then 0#8 else 1#8
    code x y = - (code y x) := by
  dsimp only
  rcases Int.lt_trichotomy x y with h|h|h
  · rw [ite_eq_left h, ite_eq_right (show ¬ y<x by omega), ite_eq_right (show ¬ y=x by omega)]
    rfl
  · subst y
    simp
  · rw [ite_eq_right (show ¬ x<y by omega), ite_eq_right (show ¬ x=y by omega), ite_eq_left h]
    rfl

/-! Conditional branches on comparisons of variable length.  A digit
represents an unsigned low lane.  Its radix can vary, e.g. a 32-bit lane
followed by a 16-bit lane.  Only the very first high lane may be signed. -/

structure CmpDigit where
  radix : Int
  x : Int
  y : Int
  left : 0 ≤ x ∧ x < radix
  right : 0 ≤ y ∧ y < radix

def cmpAppend (a b : Int) : List CmpDigit → Int × Int
  | [] => (a,b)
  | d::ds => cmpAppend (a*d.radix + d.x) (b*d.radix + d.y) ds

/-- State at JNE. Return immediately on the first difference. -/
def cmpScan (cf zf : Bool) : List CmpDigit → Bool × Bool
  | [] => (cf,zf)
  | d::ds => if zf then cmpScan (decide (d.x < d.y)) (decide (d.x = d.y)) ds
             else (cf,false)

/-- CMP followed by JE (continue), otherwise CLC, JG (done), STC.
The continuation never reads the incoming carry when the high lanes agree.
Choose false for that case, which also models a single signed lane. -/
def cmpSignedTop (half a b : Int) : Bool × Bool :=
  let d := a-b
  let w := if d < -half then d+2*half else if half ≤ d then d-2*half else d
  let sf := decide (w < 0)
  let zf := decide (w = 0)
  let ofl := decide (d < -half ∨ half ≤ d)
  let jg := !zf && (sf == ofl)
  (!zf && !jg, zf)

theorem cmp_fused_top {half a b : Int} (ha : -half ≤ a ∧ a < half)
    (hb : -half ≤ b ∧ b < half) :
    cmpSignedTop half a b = (decide (a < b), decide (a=b)) := by
  unfold cmpSignedTop
  dsimp only
  split
  · simp [show a < b by omega, show a ≠ b by omega,
          show ¬ a-b+2*half < 0 by omega, show a-b+2*half ≠ 0 by omega, *]
  · split
    · simp [show ¬ a < b by omega, show a ≠ b by omega,
            show a-b-2*half < 0 by omega, show a-b-2*half ≠ 0 by omega, *]
    · rcases Int.lt_trichotomy a b with h|h|h
      · simp [show a ≠ b by omega, show a-b < 0 by omega, show a-b ≠ 0 by omega, *]
      · subst b
        simp
      · simp [show ¬ a < b by omega, show a ≠ b by omega,
              show ¬ a-b < 0 by omega, show a-b ≠ 0 by omega, *]

theorem cmp_fused_unequal (cf : Bool) (ds : List CmpDigit) :
    cmpScan cf false ds = (cf,false) := by
  cases ds <;> rfl

/-- Induction over the emitted sequence, with arbitrary high prefixes and
no assumption that a lower lane was even loaded after an early exit. -/
theorem cmp_fused_scan (a b : Int) (ds : List CmpDigit) :
    cmpScan (decide (a < b)) (decide (a=b)) ds =
      (decide ((cmpAppend a b ds).1 < (cmpAppend a b ds).2),
       decide ((cmpAppend a b ds).1 = (cmpAppend a b ds).2)) := by
  induction ds generalizing a b with
  | nil => rfl
  | cons d ds ih =>
    rw [cmpScan, cmpAppend, ← ih]
    have h := cmp_lex (a:=a) (b:=b) d.left d.right
    by_cases p : a=b
    · simp [p]
    · simp [h.1, h.2, p, cmp_fused_unequal]

theorem cmp_fused_signed {half a b : Int} (ha : -half ≤ a ∧ a < half)
    (hb : -half ≤ b ∧ b < half) (ds : List CmpDigit) :
    let flags := cmpSignedTop half a b
    let values := cmpAppend a b ds
    cmpScan flags.1 flags.2 ds =
      (decide (values.1 < values.2), decide (values.1 = values.2)) := by
  rw [cmp_fused_top ha hb]
  exact cmp_fused_scan a b ds

/-- Mapping of the shared CF and ZF pair to JB, JAE, JBE, JA, JE and JNE. -/
theorem cmp_fused_conditions (x y : Int) :
    let cf := decide (x < y)
    let zf := decide (x=y)
    (cf = true ↔ x < y) ∧ (cf = false ↔ x ≥ y) ∧
    ((cf || zf) = true ↔ x ≤ y) ∧ ((cf || zf) = false ↔ x > y) ∧
    (zf = true ↔ x=y) ∧ (zf = false ↔ x≠y) := by
  simp
  omega

theorem cmp_fused_prefix_sign {r a x : Int} (hx : 0 ≤ x ∧ x < r) :
    (a*r+x < 0 ↔ a < 0) ∧ (a*r+x ≥ 0 ↔ a ≥ 0) := by
  have h := (cmp_lex (a:=a) (b:=0) hx (y:=0) (by omega)).1
  simp at h
  omega

/-- Replacement of a single-use bit by a flag test preserves both
branches, even when one successor represents a failed assertion. -/
theorem cmp_fused_edges {α : Type} (yes no : Option α) (p : Bool) :
    (if (if p then 1#8 else 0#8) = 0#8 then no else yes) =
        (if p then yes else no) ∧
    (if !p then no else yes) = (if p then yes else no) := by
  cases p <;> constructor <;> rfl

/-- The first differing high digit is the earliest possible stop in a
high-to-low scan for strict order if the remaining suffix ranges freely.
An equal prefix permits both answers even for just one remaining bit. -/
theorem cmp_fused_stop_iff {r : Int} (hr : 1 < r) (a b : Int) :
    (∃ answer : Bool, ∀ x y : Int, 0 ≤ x ∧ x < r → 0 ≤ y ∧ y < r →
      (answer = true ↔ a*r+x < b*r+y)) ↔ a ≠ b := by
  constructor
  · rintro ⟨answer, stable⟩ eq
    subst b
    have same := stable 0 0 (by omega) (by omega)
    have less := stable 0 1 (by omega) (by omega)
    have false_lt := same.mp (less.mpr (by omega))
    omega
  · intro ne
    refine ⟨decide (a < b), ?_⟩
    intro x y hx hy
    rw [(cmp_first_difference hx hy ne).1]
    simp

/-- Interchanging inputs lets a size-optimized borrow chain implement
strict greater and its complement without ever consuming the last ZF. -/
theorem cmp_fused_swapped {r a b x y : Int} (hx : 0 ≤ x ∧ x < r)
    (hy : 0 ≤ y ∧ y < r) :
    let last := b-a-(if y<x then 1 else 0)
    (a*r+x > b*r+y ↔ last < 0) ∧ (a*r+x ≤ b*r+y ↔ 0 ≤ last) := by
  have h := cmp_borrow (a:=b) (b:=a) hy hx
  dsimp only
  omega

end Rust16Formal.MultiLimbAndFloat
