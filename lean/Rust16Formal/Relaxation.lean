/-!
# Unbounded Branch Relaxation Fixed-Point & Termination Proofs for `rust16`

Mechanizes branch relaxation for `src/machine.rs` and `backend/src/asm16.rs` over an arbitrary
program `List Item` of `k` items (fixed-length code/data blocks + conditional/unconditional
branches that widen monotonically from short `2B` to near `3B`/`4B`/`5B`):
1. **Offset Monotonicity**: instruction and label offsets increase monotonically on any widening step.
2. **Bounded-Pass Termination**: iterative relaxation terminates at an exact fixed point in at most
   `numShortBranches p ≤ p.length` passes (proved by induction on the count of un-widened branches).
3. **Fixed-Point Displacement Soundness**: at fixed point, every remaining short branch satisfies
   `-128 ≤ target - next_pc ≤ 127` (exact signed `rel8` range), and every near branch encodes the
   exact modular 16-bit displacement `(target - next_pc) mod 2^16` so `(next_pc + rel16) = target`
   in `BitVec 16`.
-/

namespace Rust16Formal.Relaxation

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

/-- Branch instruction families in `rust16`:
    - `uncond`: `EB rel8` (2B) -> `E9 rel16` (3B)
    - `cond8086`: `7x rel8` (2B) -> `(7x^1) 03 E9 rel16` (5B, `src/machine.rs` & `asm16.rs`)
    - `cond386`: `7x rel8` (2B) -> `0F 8x rel16` (4B, `backend/src/asm16.rs` 386 mode). -/
inductive BranchKind where
  | uncond
  | cond8086
  | cond386
  deriving DecidableEq, Repr

def BranchKind.shortLen (_ : BranchKind) : Nat := 2

def BranchKind.wideLen : BranchKind → Nat
  | .uncond   => 3
  | .cond8086 => 5
  | .cond386  => 4

theorem BranchKind.short_lt_wide (k : BranchKind) : k.shortLen < k.wideLen := by
  cases k <;> decide

/-- An item in a relocatable segment: either an opaque fixed-size byte block or a relaxable branch
    targeting item boundary `targetIdx` (`0 .. prog.length`). -/
inductive Item where
  | block  (len : Nat)
  | branch (kind : BranchKind) (targetIdx : Nat) (isWide : Bool)
  deriving DecidableEq, Repr

/-- Byte length of a single `Item` at its current widening state. -/
def itemLen : Item → Nat
  | .block len => len
  | .branch kind _ false => kind.shortLen
  | .branch kind _ true  => kind.wideLen

/-- Cumulative byte offset of item boundary `idx` from the start of `p`. -/
def prefixLen : List Item → Nat → Nat
  | [], _ => 0
  | _, 0 => 0
  | it :: rest, n + 1 => itemLen it + prefixLen rest n

/-- Pointwise monotonic widening order on `Item`. -/
def ItemWidens : Item → Item → Prop
  | .block n, .block m => n = m
  | .branch k1 t1 w1, .branch k2 t2 w2 => k1 = k2 ∧ t1 = t2 ∧ (w1 = true → w2 = true)
  | _, _ => False

theorem ItemWidens.refl (it : Item) : ItemWidens it it := by
  cases it with
  | block n => rfl
  | branch k t w => exact ⟨rfl, rfl, fun h => h⟩

theorem ItemWidens.trans {a b c : Item} (hab : ItemWidens a b) (hbc : ItemWidens b c) :
    ItemWidens a c := by
  cases a <;> cases b <;> cases c <;> simp only [ItemWidens] at hab hbc ⊢
  · exact Eq.trans hab hbc
  · exact ⟨Eq.trans hab.1 hbc.1, Eq.trans hab.2.1 hbc.2.1, fun hw => hbc.2.2 (hab.2.2 hw)⟩

theorem ItemWidens.len_le {a b : Item} (h : ItemWidens a b) : itemLen a ≤ itemLen b := by
  cases a with
  | block n =>
    cases b with
    | block m =>
      simp only [ItemWidens] at h
      subst h
      exact Nat.le_refl _
    | branch _ _ _ => contradiction
  | branch k1 t1 w1 =>
    cases b with
    | block _ => contradiction
    | branch k2 t2 w2 =>
      rcases h with ⟨hk, _, hw⟩
      subst hk
      cases w1 <;> cases w2
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (BranchKind.short_lt_wide k1)
      · have : false = true := hw rfl; contradiction
      · exact Nat.le_refl _

/-- Pointwise monotonic widening order on programs `List Item`. -/
def ProgWidens : List Item → List Item → Prop
  | [], [] => True
  | a :: as_, b :: bs => ItemWidens a b ∧ ProgWidens as_ bs
  | _, _ => False

theorem ProgWidens.refl (p : List Item) : ProgWidens p p := by
  induction p with
  | nil => trivial
  | cons a rest ih => exact ⟨ItemWidens.refl a, ih⟩

theorem ProgWidens.trans {p1 p2 p3 : List Item}
    (h12 : ProgWidens p1 p2) (h23 : ProgWidens p2 p3) : ProgWidens p1 p3 := by
  induction p1 generalizing p2 p3 with
  | nil =>
    cases p2 with
    | nil =>
      cases p3 with
      | nil => trivial
      | cons _ _ => contradiction
    | cons _ _ => contradiction
  | cons a as_ ih =>
    cases p2 with
    | nil => contradiction
    | cons b bs =>
      cases p3 with
      | nil => contradiction
      | cons c cs =>
        exact ⟨ItemWidens.trans h12.1 h23.1, ih h12.2 h23.2⟩

theorem ProgWidens.length_eq {p1 p2 : List Item} (h : ProgWidens p1 p2) :
    p1.length = p2.length := by
  induction p1 generalizing p2 with
  | nil =>
    cases p2 with
    | nil => rfl
    | cons _ _ => contradiction
  | cons a as_ ih =>
    cases p2 with
    | nil => contradiction
    | cons b bs =>
      simp only [List.length_cons]
      rw [ih h.2]

/-- **(a) Unbounded Offset Monotonicity Theorem (`∀ k idx : Nat`)**:
    Whenever `p2` widens `p1`, every instruction and label offset `prefixLen p idx`
    increases monotonically (`prefixLen p1 idx ≤ prefixLen p2 idx`)! -/
theorem prefixLen_monotone_of_widens {p1 p2 : List Item} (h : ProgWidens p1 p2) (idx : Nat) :
    prefixLen p1 idx ≤ prefixLen p2 idx := by
  induction p1 generalizing p2 idx with
  | nil =>
    cases p2 with
    | nil => exact Nat.le_refl _
    | cons _ _ => contradiction
  | cons a as_ ih =>
    cases p2 with
    | nil => contradiction
    | cons b bs =>
      cases idx with
      | zero => exact Nat.le_refl 0
      | succ n =>
        simp only [prefixLen]
        have h1 := ItemWidens.len_le h.1
        have h2 := ih h.2 n
        omega

/-- Signed byte displacement from end of instruction `i` (`prefixLen p (i + 1)`) to `targetIdx`. -/
def branchDisp (p : List Item) (i targetIdx : Nat) : Int :=
  (Int.ofNat (prefixLen p targetIdx)) - (Int.ofNat (prefixLen p (i + 1)))

/-- Signed 8-bit `rel8` range test `-128 ≤ d ≤ 127`. -/
def fitsShort (d : Int) : Bool :=
  decide (-128 ≤ d ∧ d ≤ 127)

/-- Modular 16-bit `rel16` displacement encoding `(target - next_pc) mod 2^16`. -/
def encodeRel16 (d : Int) : BitVec 16 :=
  BitVec.ofInt 16 d

/-- Number of remaining un-widened (short `2B`) branches in `p`. -/
def numShortBranches : List Item → Nat
  | [] => 0
  | .branch _ _ false :: rest => 1 + numShortBranches rest
  | _ :: rest => numShortBranches rest

theorem numShortBranches_le_length (p : List Item) : numShortBranches p ≤ p.length := by
  induction p with
  | nil => exact Nat.le_refl 0
  | cons it rest ih =>
    cases it with
    | block _ =>
      simp only [numShortBranches, List.length_cons]
      omega
    | branch _ _ w =>
      cases w <;> simp only [numShortBranches, List.length_cons] <;> omega

theorem ProgWidens.numShortBranches_le {p1 p2 : List Item} (h : ProgWidens p1 p2) :
    numShortBranches p2 ≤ numShortBranches p1 ∧
    (numShortBranches p2 = numShortBranches p1 → p1 = p2) := by
  induction p1 generalizing p2 with
  | nil =>
    cases p2 with
    | nil => exact ⟨Nat.le_refl 0, fun _ => rfl⟩
    | cons _ _ => contradiction
  | cons a as_ ih =>
    cases p2 with
    | nil => contradiction
    | cons b bs =>
      rcases h with ⟨hab, hbs⟩
      rcases ih hbs with ⟨hle_rest, heq_rest⟩
      cases a with
      | block n =>
        cases b with
        | block m =>
          simp only [ItemWidens] at hab
          subst hab
          simp only [numShortBranches]
          refine ⟨hle_rest, fun heq => ?_⟩
          rw [heq_rest heq]
        | branch _ _ _ => contradiction
      | branch k1 t1 w1 =>
        cases b with
        | block _ => contradiction
        | branch k2 t2 w2 =>
          rcases hab with ⟨hk, ht, hw⟩
          subst hk; subst ht
          cases w1 <;> cases w2
          · simp only [numShortBranches]
            refine ⟨by omega, fun heq => ?_⟩
            rw [heq_rest (by omega)]
          · simp only [numShortBranches]
            refine ⟨by omega, fun heq => by omega⟩
          · have : false = true := hw rfl; contradiction
          · simp only [numShortBranches]
            refine ⟨hle_rest, fun heq => ?_⟩
            rw [heq_rest heq]

/-- Auxiliary pass scanning `items` starting at item index `idx` against full program `fullProg`. -/
def relaxPassAux (fullProg : List Item) : Nat → List Item → List Item
  | _, [] => []
  | idx, .block n :: rest =>
    .block n :: relaxPassAux fullProg (idx + 1) rest
  | idx, .branch k t true :: rest =>
    .branch k t true :: relaxPassAux fullProg (idx + 1) rest
  | idx, .branch k t false :: rest =>
    let w' := !(fitsShort (branchDisp fullProg idx t))
    .branch k t w' :: relaxPassAux fullProg (idx + 1) rest

/-- One global branch-relaxation pass over program `p`. -/
def stepRelax (p : List Item) : List Item :=
  relaxPassAux p 0 p

theorem relaxPassAux_widens (fullProg : List Item) (idx : Nat) (items : List Item) :
    ProgWidens items (relaxPassAux fullProg idx items) := by
  induction items generalizing idx with
  | nil => trivial
  | cons it rest ih =>
    cases it with
    | block n =>
      exact ⟨rfl, ih (idx + 1)⟩
    | branch k t w =>
      cases w
      · exact ⟨⟨rfl, rfl, fun h => by contradiction⟩, ih (idx + 1)⟩
      · exact ⟨⟨rfl, rfl, fun h => h⟩, ih (idx + 1)⟩

theorem stepRelax_widens (p : List Item) : ProgWidens p (stepRelax p) :=
  relaxPassAux_widens p 0 p

/-- Strict progress lemma: every relaxation pass EITHER reaches an exact fixed point (`stepRelax p = p`)
    OR strictly decreases `numShortBranches`! -/
theorem stepRelax_fixed_or_decreases (p : List Item) :
    stepRelax p = p ∨ numShortBranches (stepRelax p) < numShortBranches p := by
  rcases (stepRelax_widens p).numShortBranches_le with ⟨hle, heq_imp⟩
  by_cases heq : numShortBranches (stepRelax p) = numShortBranches p
  · exact Or.inl (heq_imp heq).symm
  · exact Or.inr (by omega)

/-- Iterative relaxation loop running for at most `fuel` passes. -/
def relaxIter : Nat → List Item → List Item
  | 0, p => p
  | fuel + 1, p =>
    let p' := stepRelax p
    if p' = p then p else relaxIter fuel p'

/-- Complete branch-relaxation solver running at most `numShortBranches p` (`≤ p.length`) passes. -/
def relaxToFixedPoint (p : List Item) : List Item :=
  relaxIter (numShortBranches p) p

theorem relaxIter_sound (fuel : Nat) (p : List Item) (hfuel : numShortBranches p ≤ fuel) :
    ProgWidens p (relaxIter fuel p) ∧
    stepRelax (relaxIter fuel p) = relaxIter fuel p := by
  induction fuel generalizing p with
  | zero =>
    have hns : numShortBranches p = 0 := by omega
    rcases (stepRelax_widens p).numShortBranches_le with ⟨hle, heq_imp⟩
    have h0 : numShortBranches (stepRelax p) = numShortBranches p := by omega
    have hfix : stepRelax p = p := (heq_imp h0).symm
    exact ⟨ProgWidens.refl p, hfix⟩
  | succ n ih =>
    unfold relaxIter
    dsimp only []
    by_cases hfix : stepRelax p = p
    · rw [ite_pos hfix]
      exact ⟨ProgWidens.refl p, hfix⟩
    · rw [ite_neg hfix]
      rcases stepRelax_fixed_or_decreases p with hfp | hlt
      · exact absurd hfp hfix
      · have hfuel' : numShortBranches (stepRelax p) ≤ n := by omega
        rcases ih (stepRelax p) hfuel' with ⟨hw_rest, hfp_rest⟩
        exact ⟨ProgWidens.trans (stepRelax_widens p) hw_rest, hfp_rest⟩

/-- **(b) Unbounded Branch-Relaxation Termination & Fixed-Point Theorem (`∀ p : List Item`)**:
    For ANY program `p` of `k = p.length` items, `relaxToFixedPoint p` terminates in at most
    `numShortBranches p ≤ p.length` passes at a genuine fixed point (`stepRelax p* = p*`),
    preserving program length and monotonically increasing all offsets! -/
theorem relaxToFixedPoint_terminates_at_fixed_point (p : List Item) :
    numShortBranches p ≤ p.length ∧
    ProgWidens p (relaxToFixedPoint p) ∧
    (relaxToFixedPoint p).length = p.length ∧
    stepRelax (relaxToFixedPoint p) = relaxToFixedPoint p ∧
    ∀ idx : Nat, prefixLen p idx ≤ prefixLen (relaxToFixedPoint p) idx := by
  have hbound := numShortBranches_le_length p
  rcases relaxIter_sound (numShortBranches p) p (Nat.le_refl _) with ⟨hw, hfp⟩
  refine ⟨hbound, hw, hw.length_eq.symm, hfp, ?_⟩
  intro idx
  exact prefixLen_monotone_of_widens hw idx

private theorem relaxPassAux_fixed_at (fullProg : List Item) (idx : Nat) (items : List Item)
    (hfix : relaxPassAux fullProg idx items = items)
    (j : Nat) (hj : j < items.length) :
    match items[j] with
    | .branch _ t false => -128 ≤ branchDisp fullProg (idx + j) t ∧ branchDisp fullProg (idx + j) t ≤ 127
    | _ => True := by
  induction items generalizing idx j with
  | nil => simp at hj
  | cons it rest ih =>
    cases j with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero]
      cases it with
      | block _ => trivial
      | branch k t w =>
        cases w
        · simp only [relaxPassAux, List.cons.injEq] at hfix
          rcases hfix with ⟨hhead, _⟩
          have hw_false : (!(fitsShort (branchDisp fullProg idx t))) = false := by
            injection hhead
          have hfits : fitsShort (branchDisp fullProg idx t) = true := by
            cases h : fitsShort (branchDisp fullProg idx t)
            · rw [h] at hw_false; contradiction
            · rfl
          unfold fitsShort at hfits
          exact of_decide_eq_true hfits
        · trivial
    | succ j' =>
      simp only [List.length_cons] at hj
      have hj' : j' < rest.length := by omega
      have htail : relaxPassAux fullProg (idx + 1) rest = rest := by
        cases it with
        | block _ =>
          simp only [relaxPassAux, List.cons.injEq] at hfix
          exact hfix.2
        | branch _ _ w =>
          cases w <;> simp only [relaxPassAux, List.cons.injEq] at hfix <;> exact hfix.2
      have hrec := ih (idx + 1) htail j' hj'
      have hidx : (idx + 1) + j' = idx + (j' + 1) := by omega
      rw [hidx] at hrec
      simpa only [List.getElem_cons_succ] using hrec

/-- **(c.1) Fixed-Point Short-Branch Range Soundness Theorem**:
    At ANY fixed point (`stepRelax p = p`, and hence for `p = relaxToFixedPoint p0`),
    EVERY remaining `2B` short branch at index `i < p.length` satisfies `-128 ≤ disp ≤ 127`! -/
theorem fixedPoint_short_branches_in_range (p : List Item) (hfix : stepRelax p = p)
    (i : Nat) (hi : i < p.length) (k : BranchKind) (t : Nat)
    (hitem : p[i] = Item.branch k t false) :
    -128 ≤ branchDisp p i t ∧ branchDisp p i t ≤ 127 := by
  have h := relaxPassAux_fixed_at p 0 p hfix i hi
  simp only [Nat.zero_add, hitem] at h
  exact h

/-- **(c.2) Near-Branch Modular 16-Bit Displacement Soundness Theorem**:
    For EVERY wide (`3B`/`4B`/`5B` near) branch at index `i` targeting `t`, adding the encoded
    16-bit displacement `encodeRel16 (branchDisp p i t)` to `next_pc = BitVec.ofNat 16 (prefixLen p (i + 1))`
    lands on the **exact** 16-bit target offset `BitVec.ofNat 16 (prefixLen p t)`! -/
theorem near_branch_rel16_lands_on_target (p : List Item) (i t : Nat) :
    BitVec.ofNat 16 (prefixLen p (i + 1)) + encodeRel16 (branchDisp p i t) =
      BitVec.ofNat 16 (prefixLen p t) := by
  unfold encodeRel16 branchDisp
  have hsub : BitVec.ofInt 16 (Int.ofNat (prefixLen p t) - Int.ofNat (prefixLen p (i + 1))) =
      BitVec.ofNat 16 (prefixLen p t) - BitVec.ofNat 16 (prefixLen p (i + 1)) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofInt, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have h216 : (2 : Nat) ^ 16 = 65536 := by decide
    have hc : (Nat.cast (2 ^ 16) : Int) = 65536 := by decide
    rw [hc, h216]
    have hint : (Int.ofNat (prefixLen p t) - Int.ofNat (prefixLen p (i + 1))) % 65536 =
        Int.ofNat ((65536 - (prefixLen p (i + 1)) % 65536 + (prefixLen p t) % 65536) % 65536) := by
      simp only [Int.ofNat_eq_natCast]
      omega
    rw [hint]
    rfl
  rw [hsub]
  bv_omega

/-- Combined end-to-end fixed-point theorem for `relaxToFixedPoint p0`. -/
theorem relaxToFixedPoint_all_short_branches_valid (p0 : List Item)
    (i : Nat) (hi : i < (relaxToFixedPoint p0).length) (k : BranchKind) (t : Nat)
    (hitem : (relaxToFixedPoint p0)[i] = Item.branch k t false) :
    -128 ≤ branchDisp (relaxToFixedPoint p0) i t ∧
    branchDisp (relaxToFixedPoint p0) i t ≤ 127 := by
  have hfp := (relaxToFixedPoint_terminates_at_fixed_point p0).2.2.2.1
  exact fixedPoint_short_branches_in_range (relaxToFixedPoint p0) hfp i hi k t hitem

/-- Prefix monotonicity alone does not order the difference of two
prefixes. Widening increases the byte count of every interval. -/
theorem span_widening {p q : List Item} (h : ProgWidens p q)
    (a b : Nat) (hab : a ≤ b) :
    prefixLen p a ≤ prefixLen p b ∧
    prefixLen p b + prefixLen q a ≤ prefixLen q b + prefixLen p a := by
  induction p generalizing q a b with
  | nil =>
    cases q with
    | nil => simp [prefixLen]
    | cons _ _ => contradiction
  | cons x xs ih =>
    cases q with
    | nil => contradiction
    | cons y ys =>
      cases a with
      | zero =>
        have hh := prefixLen_monotone_of_widens h b
        simp only [prefixLen]
        omega
      | succ a =>
        cases b with
        | zero => omega
        | succ b =>
          rcases ih h.2 a b (by omega) with ⟨h1, h2⟩
          simp only [prefixLen]
          omega

/-- If a short displacement fits in a wider layout it fits in the
smaller layout. Backward displacements include the branch itself. -/
theorem short_fit_downward {p q : List Item} (h : ProgWidens p q) (i t : Nat)
    (fits : fitsShort (branchDisp q i t) = true) :
    fitsShort (branchDisp p i t) = true := by
  unfold fitsShort at fits ⊢
  have bound := of_decide_eq_true fits
  apply decide_eq_true
  simp only [branchDisp, Int.ofNat_eq_natCast] at bound ⊢
  by_cases ht : i + 1 ≤ t
  · have := span_widening h (i + 1) t ht
    omega
  · have := span_widening h t (i + 1) (by omega)
    omega

theorem pass_monotone {p q xs ys : List Item} (h : ProgWidens p q)
    (hs : ProgWidens xs ys) (i : Nat) :
    ProgWidens (relaxPassAux p i xs) (relaxPassAux q i ys) := by
  induction xs generalizing ys i with
  | nil =>
    cases ys with
    | nil => trivial
    | cons _ _ => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rcases hs with ⟨hh, ht⟩
      have tail := ih ht (i + 1)
      cases x with
      | block n =>
        cases y with
        | block m => exact ⟨hh, tail⟩
        | branch _ _ _ => contradiction
      | branch k t w =>
        cases y with
        | block _ => contradiction
        | branch l u v =>
          rcases hh with ⟨rfl, rfl, hv⟩
          cases w <;> cases v
          · refine ⟨⟨rfl, rfl, ?_⟩, tail⟩
            intro hw
            cases hf : fitsShort (branchDisp q i t)
            · rfl
            · rw [short_fit_downward h i t hf] at hw
              contradiction
          · exact ⟨⟨rfl, rfl, fun _ => rfl⟩, tail⟩
          · have := hv rfl
            contradiction
          · exact ⟨⟨rfl, rfl, fun _ => rfl⟩, tail⟩

theorem stepRelax_monotone {p q : List Item} (h : ProgWidens p q) :
    ProgWidens (stepRelax p) (stepRelax q) :=
  pass_monotone h h 0

theorem iteration_below_fixed {p q : List Item} (h : ProgWidens p q)
    (fixed : stepRelax q = q) (n : Nat) : ProgWidens (relaxIter n p) q := by
  induction n generalizing p with
  | zero => exact h
  | succ n ih =>
    simp only [relaxIter]
    split
    · exact h
    · apply ih
      have hs := stepRelax_monotone h
      rw [fixed] at hs
      exact hs

/-- Among all feasible widenings of the same sequence, the result is
componentwise least. A feasible layout never needs a further upgrade. -/
theorem least_feasible_layout {p q : List Item} (h : ProgWidens p q)
    (fixed : stepRelax q = q) : ProgWidens (relaxToFixedPoint p) q :=
  iteration_below_fixed h fixed (numShortBranches p)

/-- In particular this minimizes the final byte count (choose i = p.length)
and every prefix, with block order and the set of omitted jumps fixed. -/
theorem prefix_cost_optimal {p q : List Item} (h : ProgWidens p q)
    (fixed : stepRelax q = q) (i : Nat) :
    prefixLen (relaxToFixedPoint p) i ≤ prefixLen q i :=
  prefixLen_monotone_of_widens (least_feasible_layout h fixed) i

/-- No failed rel8 range checks in a candidate program. -/
def DisplacementsFit (p : List Item) : Prop :=
  ∀ (i : Nat) (hi : i < p.length) (k : BranchKind) (t : Nat),
    p[i] = .branch k t false → -128 ≤ branchDisp p i t ∧ branchDisp p i t ≤ 127

private theorem pass_fixed_of_fits (p : List Item) (xs : List Item) (base : Nat)
    (ok : ∀ (j : Nat) (hj : j < xs.length) (k : BranchKind) (t : Nat),
      xs[j] = .branch k t false →
      -128 ≤ branchDisp p (base + j) t ∧ branchDisp p (base + j) t ≤ 127) :
    relaxPassAux p base xs = xs := by
  induction xs generalizing base with
  | nil => rfl
  | cons x xs ih =>
    have tail : relaxPassAux p (base + 1) xs = xs := by
      apply ih
      intro j hj k t hb
      have h := ok (j+1) (by simp; omega) k t (by simpa using hb)
      rw [show base + (j + 1) = base + 1 + j by omega] at h
      exact h
    cases x with
    | block n => simp only [relaxPassAux, tail]
    | branch k t w =>
      cases w
      · have h := ok 0 (by simp) k t rfl
        have hf : fitsShort (branchDisp p base t) = true := by
          unfold fitsShort
          exact decide_eq_true h
        simp only [relaxPassAux, hf, Bool.not_true, tail]
      · simp only [relaxPassAux, tail]

theorem fixed_iff_displacements_fit (p : List Item) :
    stepRelax p = p ↔ DisplacementsFit p := by
  constructor
  · exact fixedPoint_short_branches_in_range p
  · intro ok
    apply pass_fixed_of_fits
    intro j hj k t hb
    simpa only [Nat.zero_add] using ok j hj k t hb

/-- One asynchronous round can update any subset of already forced
branches, as long as it neither retracts a width nor widens speculatively. -/
inductive ForcedTrace (p : List Item) : List Item → Prop where
  | start : ForcedTrace p p
  | next {r s : List Item} (prior : ForcedTrace p r)
      (progress : ProgWidens r s) (forced : ProgWidens s (stepRelax r)) :
      ForcedTrace p s

theorem trace_sandwich {p r q : List Item} (trace : ForcedTrace p r)
    (hq : ProgWidens p q) (ok : DisplacementsFit q) :
    ProgWidens p r ∧ ProgWidens r q := by
  have fixed := (fixed_iff_displacements_fit q).mpr ok
  induction trace with
  | start => exact ⟨ProgWidens.refl _, hq⟩
  | next _ progress forced ih =>
    have step := stepRelax_monotone ih.2
    rw [fixed] at step
    exact ⟨ProgWidens.trans ih.1 progress, ProgWidens.trans forced step⟩

/-- A checked worklist reaching any valid result computes the exact same
layout as global iteration. In particular queue order cannot affect size. -/
theorem forced_trace_unique {p r : List Item} (trace : ForcedTrace p r)
    (valid : DisplacementsFit r) : r = relaxToFixedPoint p := by
  rcases relaxIter_sound (numShortBranches p) p (Nat.le_refl _) with ⟨hw, fixed⟩
  have bounds := trace_sandwich trace hw ((fixed_iff_displacements_fit _).mp fixed)
  have converse := least_feasible_layout bounds.1 ((fixed_iff_displacements_fit _).mpr valid)
  have lo := bounds.2.numShortBranches_le
  have hi := converse.numShortBranches_le
  exact lo.2 (Nat.le_antisymm lo.1 hi.1)

/-- A valid schedule of forced upgrades has minimum total encoded size
among every assignment of short and wide forms that passes the range test. -/
theorem minimum_valid_bytes {p r q : List Item} (trace : ForcedTrace p r)
    (valid : DisplacementsFit r) (hq : ProgWidens p q) (ok : DisplacementsFit q) :
    prefixLen r r.length ≤ prefixLen q q.length := by
  rw [forced_trace_unique trace valid]
  have h := least_feasible_layout hq ((fixed_iff_displacements_fit q).mpr ok)
  rw [h.length_eq]
  exact prefixLen_monotone_of_widens h _

/-- One entry per template after conditional inversion. None is a fixed
instruction, a backward edge, or a target separated by opaque bytes.
Some n represents a forward edge over precisely n adjacent templates.
A true bit means omitted. -/
def droppedPrefix : List Bool → Nat
  | true :: xs => droppedPrefix xs + 1
  | _ => 0

def canDrop (entry : Option Nat) (suffix : List Bool) : Bool :=
  match entry with
  | none => false
  | some n => decide (n ≤ droppedPrefix suffix)

def elisions : List (Option Nat) → List Bool
  | [] => []
  | e :: es => let rest := elisions es; canDrop e rest :: rest

def LegalDrops : List (Option Nat) → List Bool → Prop
  | [], [] => True
  | e :: es, b :: bs => (b = true → canDrop e bs = true) ∧ LegalDrops es bs
  | _, _ => False

def DropsIncluded : List Bool → List Bool → Prop
  | [], [] => True
  | a :: as', b :: bs => (a = true → b = true) ∧ DropsIncluded as' bs
  | _, _ => False

theorem elisions_legal (es : List (Option Nat)) : LegalDrops es (elisions es) := by
  induction es with
  | nil => trivial
  | cons e es ih => exact ⟨fun h => h, ih⟩

theorem dropped_prefix_monotone {xs ys : List Bool} (h : DropsIncluded xs ys) :
    droppedPrefix xs ≤ droppedPrefix ys := by
  induction xs generalizing ys with
  | nil => simp [droppedPrefix]
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      cases x with
      | false => simp [droppedPrefix]
      | true =>
        have hy := h.1 rfl
        subst y
        exact Nat.succ_le_succ (ih h.2)

/-- A backward scan includes every elision in any legal simultaneous
choice. No repeated scans of collapsed forward chains are necessary. -/
theorem elisions_maximal {es : List (Option Nat)} {bs : List Bool}
    (h : LegalDrops es bs) : DropsIncluded bs (elisions es) := by
  induction es generalizing bs with
  | nil => cases bs with
           | nil => trivial
           | cons _ _ => contradiction
  | cons e es ih =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      have tail := ih h.2
      refine ⟨?_, tail⟩
      intro hb
      have ok := h.1 hb
      cases e with
      | none => contradiction
      | some n =>
        unfold canDrop at ok ⊢
        exact decide_eq_true (Nat.le_trans (of_decide_eq_true ok) (dropped_prefix_monotone tail))

/-- Actual encoded lengths for an arbitrary choice of surviving widths. -/
def survivingSpan : Nat → List Bool → List Nat → Nat
  | n+1, b::bs, w::ws => (if b then 0 else w) + survivingSpan n bs ws
  | _, _, _ => 0

theorem elision_has_empty_span {n : Nat} {bs : List Bool}
    (h : canDrop (some n) bs = true) (ws : List Nat) :
    survivingSpan n bs ws = 0 := by
  have bound : n ≤ droppedPrefix bs := of_decide_eq_true h
  clear h
  induction n generalizing bs ws with
  | zero => simp [survivingSpan]
  | succ n ih =>
    cases bs with
    | nil => simp [droppedPrefix] at bound
    | cons b bs =>
      cases b with
      | false => simp [droppedPrefix] at bound
      | true =>
        cases ws with
        | nil => rfl
        | cons w ws =>
          simp only [droppedPrefix] at bound
          simp [survivingSpan, ih (bs := bs) ws (by omega)]

theorem branch_over_jump_inversion {α : Type} (taken : Bool) (fall target : α) :
    (if taken then fall else target) = (if !taken then target else fall) := by
  cases taken <;> rfl

/-- An all-short crossing fits only inside the bounded neighborhood
traversed by the worklist. Reverse displacements include the source. -/
theorem rel8_crossing_bound (others gap : Nat) (back : Bool)
    (fits : if back then 2 * others + gap + 2 ≤ 128 else 2 * others + gap ≤ 127) :
    others ≤ 63 := by
  split at fits <;> omega

/-- Each widening adds to the span independently of queue order.
Subtraction of the available slack is valid exactly when the new span fits. -/
theorem queued_slack_update (limit span extra : Nat) (fits : span ≤ limit) :
    (extra ≤ limit - span ↔ span + extra ≤ limit) ∧
    (limit - span) - extra = limit - (span + extra) := by
  omega

/-- With honest (positive) widths on retained instructions, a zero-byte
interval must consist of omitted instructions. Covers self targets only
when the target is a forward boundary after the current instruction. -/
theorem empty_span_requires_elision (n : Nat) (bs : List Bool) (ws : List Nat)
    (hb : n ≤ bs.length) (hw : n ≤ ws.length) (positive : ∀ w ∈ ws, 0 < w)
    (empty : survivingSpan n bs ws = 0) : canDrop (some n) bs = true := by
  change decide (n ≤ droppedPrefix bs) = true
  apply decide_eq_true
  induction n generalizing bs ws with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases bs with
    | nil => simp at hb
    | cons b bs =>
      cases ws with
      | nil => simp at hw
      | cons w ws =>
        simp only [List.length_cons] at hb hw
        have pos := positive w (by simp)
        have tail : ∀ v ∈ ws, 0 < v := fun v hv => positive v (by simp [hv])
        cases b with
        | false => simp [survivingSpan] at empty; omega
        | true =>
          simp [survivingSpan] at empty
          simp only [droppedPrefix]
          exact Nat.succ_le_succ (ih bs ws (by omega) (by omega) tail empty)

/-- The next IP and target may straddle either signed boundary. Test
the displacement before truncating either endpoint to machine width. -/
theorem short_encoding_lands (pc target : Int)
    (h : -128 ≤ target - pc ∧ target - pc ≤ 127) :
    BitVec.ofInt 16 pc + (BitVec.ofInt 8 (target - pc)).signExtend 16 =
      BitVec.ofInt 16 target := by
  have ext : (BitVec.ofInt 8 (target - pc)).signExtend 16 = BitVec.ofInt 16 (target - pc) := by
    apply BitVec.eq_of_toInt_eq
    rw [BitVec.toInt_signExtend_of_le (by decide)]
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by simp; omega) (by simp; omega)]
    rw [BitVec.toInt_ofInt_eq_self (by decide) (by simp; omega) (by simp; omega)]
  rw [ext, ← BitVec.ofInt_add, show pc + (target - pc) = target by omega]

end Rust16Formal.Relaxation
