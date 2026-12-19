/-!
# Unbounded Linker, `DGROUP` Layout, `--gc` Closure & Intel OMF-86 Proofs for `rust16`

Mechanizes `src/host_link.rs` and `src/host_omf.rs`:
1. **Unbounded Segment Layout & Over-Alignment Theorem (`SEG_ALIGN_COMENT_CLASS = 0xA3`)**:
   For any arbitrary list of segments `[(size_i, align_i)]` placed via `base_i = alignUp cursor_i align_i`,
   proves exact alignment `base_i % align_i = 0`, monotonic ordering, pairwise interval disjointness
   `∀ i < j, base_i + size_i ≤ base_j`, and `DGROUP` control/data/BSS/heap/stack non-overlap
   when `bss_end + min_stack ≤ stack_top ≤ 0xFFFE`.
2. **Unbounded Object-Graph `--gc` Reachability Closure Theorem**:
   Proves that the executable fixed-point reachability pass from roots (`{_start, main16}`)
   terminates in at most `n` rounds, keeps ALL transitively reachable objects, drops ALL
   unreachable objects, and leaves ZERO dangling relocation edges from kept to dropped objects.
3. **Weak/Strong Symbol Resolution Determinism (`WEAK_COMENT_CLASS = 0xA2`)**:
   Determinism, unique-strong dominance across arbitrary symbol streams, and duplicate-strong rejection.
4. **`Thunk16` (`6 + 5 * idx`) Non-Zero Niche & Injectivity**:
   Matches `[0xFF, 0xE0, 0x8C, 0xC8, 0xCB, 0x90]` header + 5-byte `JMP FAR` trampolines; proves
   `6 + 5 * idx ≠ 0` (and `BitVec 16` non-zero niche when `6 + 5 * idx + 5 ≤ 65520`), injectivity,
   and pairwise trampoline disjointness.
5. **64 KiB Greedy `CODE` Segment Packing Bound (`≤ 65520`)** & **OMF Modular Checksum Zero Theorem**
   (`∀ bytes : List UInt8`).
-/

namespace Rust16Formal.LinkerAndOMF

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

/-! ## Exact Constants from `src/host_link.rs` and `src/host_omf.rs` -/

def LEGACY_MAX_PARAS : Nat := 11520
def LEGACY_MAX_RELOCS : Nat := 4000
def EXTENDED_MAX_TOTAL_PARAS : Nat := 38400
def MAX_COM_BYTES : Nat := 65024

def DGROUP_STACK_TOP_OFFSET : Nat := 0x04DC
def DGROUP_CTRL_OFFSET : Nat := 0x04E0
def DGROUP_CTRL_END : Nat := 0x0500
def DGROUP_COMPACT_DATA_BASE : Nat := 0x0500
def DGROUP_DATA_BASE : Nat := 0x1000
def DGROUP_DEFAULT_STACK_TOP : Nat := 0xFFFE
def DEFAULT_MIN_STACK : Nat := 4096

def CTRL_FLAG_COM : Nat := 1
def CTRL_FLAG_NO_LEGACY_LITERALS : Nat := 2

def EXTENDED_COMENT_CLASS : UInt8 := 0xA1
def WEAK_COMENT_CLASS : UInt8 := 0xA2
def SEG_ALIGN_COMENT_CLASS : UInt8 := 0xA3
def MAX_SEGMENT_BYTES : Nat := 65520

def THUNK_HEADER_BYTES : List UInt8 := [0xFF, 0xE0, 0x8C, 0xC8, 0xCB, 0x90]
def THUNK_HEADER_LEN : Nat := 6
def THUNK_TRAMPOLINE_LEN : Nat := 5
def MZ_MAGIC : Nat := 0x5A4D

/-! ## 1. `alignUp` & Unbounded Segment Layout / `DGROUP` Non-Overlap -/

/-- Upward alignment matching `src/host_omf.rs` `DataSection::append` and `src/host_link.rs` `align_up`. -/
def alignUp (addr align : Nat) : Nat :=
  if align = 0 then addr
  else
    let rem := addr % align
    if rem = 0 then addr else addr + (align - rem)

theorem alignUp_ge (addr align : Nat) : addr ≤ alignUp addr align := by
  unfold alignUp
  by_cases ha : align = 0
  · rw [ite_pos ha]; exact Nat.le_refl _
  · rw [ite_neg ha]
    dsimp only []
    by_cases hr : addr % align = 0
    · rw [ite_pos hr]; exact Nat.le_refl _
    · rw [ite_neg hr]; omega

theorem alignUp_lt_add (addr align : Nat) (ha : align > 0) :
    alignUp addr align < addr + align := by
  unfold alignUp
  have hne : align ≠ 0 := by omega
  rw [ite_neg hne]
  dsimp only []
  have hmod : addr % align < align := Nat.mod_lt addr ha
  by_cases hr : addr % align = 0
  · rw [ite_pos hr]; omega
  · rw [ite_neg hr]; omega

theorem alignUp_mod (addr align : Nat) (ha : align > 0) :
    (alignUp addr align) % align = 0 := by
  unfold alignUp
  have hne : align ≠ 0 := by omega
  rw [ite_neg hne]
  dsimp only []
  by_cases hr : addr % align = 0
  · rw [ite_pos hr]; exact hr
  · rw [ite_neg hr]
    have hmod_lt : addr % align < align := Nat.mod_lt addr ha
    have hdiv : align * (addr / align) + addr % align = addr := Nat.div_add_mod addr align
    have hmul : addr + (align - addr % align) = (addr / align + 1) * align := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (addr / align) align]
      omega
    rw [hmul, Nat.mul_mod_left]

theorem alignUp_le_of_aligned (addr bound align : Nat)
    (ha : align > 0) (hle : addr ≤ bound) (hb : bound % align = 0) :
    alignUp addr align ≤ bound := by
  unfold alignUp
  have hne : align ≠ 0 := by omega
  rw [ite_neg hne]
  dsimp only []
  by_cases hr : addr % align = 0
  · rw [ite_pos hr]; exact hle
  · rw [ite_neg hr]
    have hmod_lt : addr % align < align := Nat.mod_lt addr ha
    have hdiv_a : align * (addr / align) + addr % align = addr := Nat.div_add_mod addr align
    have hdiv_b : align * (bound / align) + bound % align = bound := Nat.div_add_mod bound align
    rw [hb, Nat.add_zero] at hdiv_b
    by_cases hq : addr / align + 1 ≤ bound / align
    · have hm := Nat.mul_le_mul_left align hq
      rw [Nat.mul_add, Nat.mul_one, hdiv_b] at hm
      omega
    · have hge : bound / align ≤ addr / align := by omega
      have hm := Nat.mul_le_mul_left align hge
      rw [hdiv_b] at hm
      omega

/-- Input segment specification `(size, align)`. -/
structure SegSpec where
  size  : Nat
  align : Nat
  deriving DecidableEq, Repr

/-- Placed segment `(base, size, align)` with effective alignment `≥ 1`. -/
structure PlacedSeg where
  base  : Nat
  size  : Nat
  align : Nat
  deriving DecidableEq, Repr

/-- Sequentially place an arbitrary list of segments starting at `cursor`. -/
def placeSegments (cursor : Nat) : List SegSpec → List PlacedSeg × Nat
  | [] => ([], cursor)
  | s :: rest =>
    let effAlign := if s.align = 0 then 1 else s.align
    let base := alignUp cursor effAlign
    let tail := placeSegments (base + s.size) rest
    ({ base := base, size := s.size, align := effAlign } :: tail.1, tail.2)

theorem placeSegments_cursor_le (cursor : Nat) (segs : List SegSpec) :
    cursor ≤ (placeSegments cursor segs).2 := by
  induction segs generalizing cursor with
  | nil => exact Nat.le_refl _
  | cons s rest ih =>
    simp only [placeSegments]
    have h1 : cursor ≤ alignUp cursor (if s.align = 0 then 1 else s.align) :=
      alignUp_ge cursor _
    have h2 := ih (alignUp cursor (if s.align = 0 then 1 else s.align) + s.size)
    omega

theorem placeSegments_bounds (cursor : Nat) (segs : List SegSpec)
    (i : Nat) (hi : i < (placeSegments cursor segs).1.length) :
    let p := (placeSegments cursor segs).1[i]
    cursor ≤ p.base ∧ p.base + p.size ≤ (placeSegments cursor segs).2 := by
  induction segs generalizing cursor i with
  | nil => simp [placeSegments] at hi
  | cons s rest ih =>
    cases i with
    | zero =>
      simp only [placeSegments, List.getElem_cons_zero]
      have h1 : cursor ≤ alignUp cursor (if s.align = 0 then 1 else s.align) :=
        alignUp_ge cursor _
      have h2 := placeSegments_cursor_le
        (alignUp cursor (if s.align = 0 then 1 else s.align) + s.size) rest
      exact ⟨h1, h2⟩
    | succ j =>
      simp only [placeSegments, List.length_cons] at hi
      have hj : j < (placeSegments (alignUp cursor (if s.align = 0 then 1 else s.align) + s.size) rest).1.length := by
        omega
      rcases ih (alignUp cursor (if s.align = 0 then 1 else s.align) + s.size) j hj with ⟨hlo, hhi⟩
      have h1 : cursor ≤ alignUp cursor (if s.align = 0 then 1 else s.align) :=
        alignUp_ge cursor _
      simp only [placeSegments, List.getElem_cons_succ]
      exact ⟨by omega, hhi⟩

/-- **Unbounded Segment Exact Over-Alignment Theorem (`∀ segs : List SegSpec`)**:
    Every placed segment (including `SEG_ALIGN_COMENT_CLASS` `0xA3` `#[repr(align(N))]` sections)
    has `align > 0` and exact aligned base `base % align = 0`! -/
theorem placeSegments_exact_alignment (cursor : Nat) (segs : List SegSpec)
    (i : Nat) (hi : i < (placeSegments cursor segs).1.length) :
    let p := (placeSegments cursor segs).1[i]
    p.align > 0 ∧ p.base % p.align = 0 := by
  induction segs generalizing cursor i with
  | nil => simp [placeSegments] at hi
  | cons s rest ih =>
    cases i with
    | zero =>
      simp only [placeSegments, List.getElem_cons_zero]
      have ha : (if s.align = 0 then 1 else s.align) > 0 := by
        by_cases h0 : s.align = 0
        · rw [ite_pos h0]; decide
        · rw [ite_neg h0]; omega
      exact ⟨ha, alignUp_mod cursor _ ha⟩
    | succ j =>
      simp only [placeSegments, List.length_cons] at hi
      have hj : j < (placeSegments (alignUp cursor (if s.align = 0 then 1 else s.align) + s.size) rest).1.length := by
        omega
      simpa only [placeSegments, List.getElem_cons_succ] using
        ih (alignUp cursor (if s.align = 0 then 1 else s.align) + s.size) j hj

/-- **Unbounded Segment Monotonic Ordering & Pairwise Disjointness Theorem (`∀ i < j`)**:
    For any list of segments and any `i < j`, `placed[i].base + placed[i].size ≤ placed[j].base`,
    so `[base_i, base_i + size_i) ∩ [base_j, base_j + size_j) = ∅`! -/
theorem placeSegments_ordered_non_overlapping (cursor : Nat) (segs : List SegSpec)
    (i j : Nat) (hij : i < j) (hj : j < (placeSegments cursor segs).1.length) :
    let placed := (placeSegments cursor segs).1
    placed[i].base + placed[i].size ≤ placed[j].base := by
  induction segs generalizing cursor i j with
  | nil => simp [placeSegments] at hj
  | cons s rest ih =>
    simp only [placeSegments, List.length_cons] at hj
    cases j with
    | zero => omega
    | succ j' =>
      have hj' : j' < (placeSegments (alignUp cursor (if s.align = 0 then 1 else s.align) + s.size) rest).1.length := by
        omega
      cases i with
      | zero =>
        simp only [placeSegments, List.getElem_cons_zero, List.getElem_cons_succ]
        exact (placeSegments_bounds
          (alignUp cursor (if s.align = 0 then 1 else s.align) + s.size) rest j' hj').1
      | succ i' =>
        simp only [placeSegments, List.getElem_cons_succ]
        exact ih (alignUp cursor (if s.align = 0 then 1 else s.align) + s.size) i' j' (by omega) hj'

theorem placeSegments_pairwise_disjoint (cursor : Nat) (segs : List SegSpec)
    (i j : Nat) (hij : i < j) (hj : j < (placeSegments cursor segs).1.length)
    (addr : Nat) :
    let placed := (placeSegments cursor segs).1
    ¬ ((placed[i].base ≤ addr ∧ addr < placed[i].base + placed[i].size) ∧
       (placed[j].base ≤ addr ∧ addr < placed[j].base + placed[j].size)) := by
  have hord := placeSegments_ordered_non_overlapping cursor segs i j hij hj
  dsimp only [] at hord ⊢
  omega

/-- **`DGROUP` Full 64 KiB Memory-Map Non-Overlap Theorem (`src/host_link.rs`)**:
    When `DGROUP_CTRL_END ≤ dataBase` (`0x0500` compact or `0x1000` legacy),
    `bssEnd = alignUp (placeSegments dataBase segs).2 2`, and
    `bssEnd + minStack ≤ stackTop ≤ DGROUP_DEFAULT_STACK_TOP` (`0xFFFE`),
    the control region `[0, 0x0500)`, every placed `RODATA`/`DATA`/`BSS` segment,
    the dynamic near heap `[bssEnd, stackTop - minStack)`, and the stack `[stackTop - minStack, stackTop)`
    are strictly ordered, pairwise non-overlapping, even-bounded, and fit in 16-bit `DGROUP` (`< 65536`)! -/
theorem dgroup_stack_heap_non_overlap
    (dataBase minStack stackTop : Nat) (segs : List SegSpec)
    (hbase : DGROUP_CTRL_END ≤ dataBase)
    (hfit : alignUp (placeSegments dataBase segs).2 2 + minStack ≤ stackTop)
    (htop : stackTop ≤ DGROUP_DEFAULT_STACK_TOP) :
    let rawEnd := (placeSegments dataBase segs).2
    let bssEnd := alignUp rawEnd 2
    let heapStart := bssEnd
    let heapLimit := stackTop - minStack
    DGROUP_CTRL_END ≤ dataBase ∧
    dataBase ≤ rawEnd ∧
    rawEnd ≤ bssEnd ∧
    bssEnd % 2 = 0 ∧
    heapStart ≤ heapLimit ∧
    heapLimit + minStack = stackTop ∧
    stackTop < 65536 := by
  dsimp only []
  unfold DGROUP_CTRL_END DGROUP_DEFAULT_STACK_TOP at *
  have h1 := placeSegments_cursor_le dataBase segs
  have h2 := alignUp_ge (placeSegments dataBase segs).2 2
  have h3 := alignUp_mod (placeSegments dataBase segs).2 2 (by decide)
  refine ⟨hbase, h1, h2, h3, by omega, by omega, by omega⟩

/-! ## 2. Unbounded Object-Graph `--gc` Reachability Closure (`src/host_link.rs`) -/

/-- Inductive transitive reachability from `roots` (`{_start, main16}`) along object relocation `edges`. -/
inductive Reachable (edges : Nat → List Nat) (roots : List Nat) : Nat → Prop where
  | root {r : Nat} : r ∈ roots → Reachable edges roots r
  | step {u v : Nat} : Reachable edges roots u → v ∈ edges u → Reachable edges roots v

/-- A relocation graph on `n` input objects `0 .. n - 1` is well-scoped when all roots and
    relocation targets index valid objects `< n`. -/
def ValidObjGraph (n : Nat) (edges : Nat → List Nat) (roots : List Nat) : Prop :=
  (∀ r, r ∈ roots → r < n) ∧
  (∀ u v, u < n → v ∈ edges u → v < n)

/-- One monotonic relaxation pass of `--gc` reachability over `0 .. n - 1`. -/
def gcStep (n : Nat) (edges : Nat → List Nat) (keep : Nat → Bool) : Nat → Bool :=
  fun v =>
    keep v || (List.range n).any (fun u => keep u && decide (v ∈ edges u))

/-- Iterate `gcStep` for `rounds` passes. -/
def gcIter (n : Nat) (edges : Nat → List Nat) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, keep => keep
  | r + 1, keep =>
    let keep' := gcStep n edges keep
    if (List.range n).all (fun v => keep' v == keep v) then keep
    else gcIter n edges r keep'

/-- Executable `--gc` object marker starting from `roots` (`{_start, main16}`). -/
def gcMark (n : Nat) (edges : Nat → List Nat) (roots : List Nat) : Nat → Bool :=
  gcIter n edges n (fun v => decide (v ∈ roots))

theorem gcStep_monotone (n : Nat) (edges : Nat → List Nat) (keep : Nat → Bool)
    (v : Nat) (h : keep v = true) :
    gcStep n edges keep v = true := by
  unfold gcStep
  rw [h]; rfl

theorem gcStep_only_reachable (n : Nat) (edges : Nat → List Nat) (roots : List Nat)
    (keep : Nat → Bool)
    (hinv : ∀ v, keep v = true → Reachable edges roots v) :
    ∀ v, gcStep n edges keep v = true → Reachable edges roots v := by
  intro v hv
  unfold gcStep at hv
  cases hkv : keep v
  · rw [hkv, Bool.false_or, List.any_eq_true] at hv
    rcases hv with ⟨u, _, hand⟩
    cases hku : keep u
    · rw [hku] at hand; contradiction
    · rw [hku, Bool.true_and] at hand
      exact Reachable.step (hinv u hku) (of_decide_eq_true hand)
  · exact hinv v hkv

private theorem countP_unkept_le_len (l : List Nat) (keep : Nat → Bool) :
    l.countP (fun v => !(keep v)) ≤ l.length :=
  List.countP_le_length

private theorem countP_unkept_monotone (l : List Nat) (keep keep' : Nat → Bool)
    (hmono : ∀ v, keep v = true → keep' v = true) :
    l.countP (fun v => !(keep' v)) ≤ l.countP (fun v => !(keep v)) := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons y ys ih =>
    simp only [List.countP_cons]
    cases hky : keep y
    · cases hky' : keep' y
      · simp; exact ih
      · simp; omega
    · rw [hmono y hky]; simp; exact ih

private theorem countP_strict_decrease_of_witness (l : List Nat) (keep keep' : Nat → Bool)
    (hmono : ∀ v, keep v = true → keep' v = true)
    (hnodup : l.Nodup)
    {w : Nat} (hw_in : w ∈ l) (hw_old : keep w = false) (hw_new : keep' w = true) :
    l.countP (fun v => !(keep' v)) < l.countP (fun v => !(keep v)) := by
  induction l with
  | nil => simp at hw_in
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨_, hxs_nodup⟩
    rw [List.mem_cons] at hw_in
    simp only [List.countP_cons]
    rcases hw_in with rfl | hw_xs
    · rw [hw_old, hw_new]
      have hle := countP_unkept_monotone xs keep keep' hmono
      simp
      omega
    · have hlt := ih hxs_nodup hw_xs
      cases hkx : keep x
      · cases hkx' : keep' x
        · simp; omega
        · simp; omega
      · rw [hmono x hkx]; simp; exact hlt

private theorem gcIter_sound (n : Nat) (edges : Nat → List Nat) (roots : List Nat)
    (fuel : Nat) (keep : Nat → Bool)
    (hvalid : ValidObjGraph n edges roots)
    (hfuel : (List.range n).countP (fun v => !(keep v)) ≤ fuel)
    (honly : ∀ v, keep v = true → Reachable edges roots v)
    (hscope : ∀ v, keep v = true → v < n) :
    let finalKeep := gcIter n edges fuel keep
    (∀ v, keep v = true → finalKeep v = true) ∧
    (∀ v, finalKeep v = true → Reachable edges roots v) ∧
    (∀ u v, finalKeep u = true → v ∈ edges u → finalKeep v = true) := by
  induction fuel generalizing keep with
  | zero =>
    have hall_kept : ∀ v, v < n → keep v = true := by
      intro v hv
      have h0 : (List.range n).countP (fun x => !(keep x)) = 0 := by omega
      rw [List.countP_eq_zero] at h0
      have hmem : v ∈ List.range n := List.mem_range.mpr hv
      have hfn := h0 v hmem
      cases hkv : keep v
      · rw [hkv] at hfn; contradiction
      · rfl
    simp only [gcIter]
    refine ⟨fun _ h => h, honly, ?_⟩
    intro u v hu hv_edge
    have hu_lt : u < n := hscope u hu
    have hv_lt : v < n := hvalid.2 u v hu_lt hv_edge
    exact hall_kept v hv_lt
  | succ r ih =>
    unfold gcIter
    dsimp only []
    by_cases hdone : (List.range n).all (fun v => gcStep n edges keep v == keep v) = true
    · rw [ite_pos hdone]
      refine ⟨fun _ h => h, honly, ?_⟩
      intro u v hu hv_edge
      have hu_lt : u < n := hscope u hu
      have hv_lt : v < n := hvalid.2 u v hu_lt hv_edge
      rw [List.all_eq_true] at hdone
      have hbeq := hdone v (List.mem_range.mpr hv_lt)
      have heq_v : gcStep n edges keep v = keep v := eq_of_beq hbeq
      have hstep_v : gcStep n edges keep v = true := by
        unfold gcStep
        apply Bool.or_eq_true_iff.mpr
        apply Or.inr
        rw [List.any_eq_true]
        exact ⟨u, List.mem_range.mpr hu_lt, by rw [hu, decide_eq_true hv_edge]; rfl⟩
      rw [← heq_v, hstep_v]
    · rw [ite_neg hdone]
      have hnotall : (List.range n).all (fun v => gcStep n edges keep v == keep v) = false := by
        cases h : (List.range n).all (fun v => gcStep n edges keep v == keep v)
        · rfl
        · exact absurd h hdone
      rw [List.all_eq_false] at hnotall
      rcases hnotall with ⟨w, hw_mem, hw_neq⟩
      have hw_old_new : keep w = false ∧ gcStep n edges keep w = true := by
        cases hkw : keep w
        · cases hsw : gcStep n edges keep w
          · rw [hkw, hsw] at hw_neq; contradiction
          · exact ⟨rfl, rfl⟩
        · have hsw : gcStep n edges keep w = true := gcStep_monotone n edges keep w hkw
          rw [hkw, hsw] at hw_neq; contradiction
      have hdec := countP_strict_decrease_of_witness (List.range n) keep (gcStep n edges keep)
        (gcStep_monotone n edges keep) List.nodup_range hw_mem hw_old_new.1 hw_old_new.2
      have hfuel' : (List.range n).countP (fun v => !(gcStep n edges keep v)) ≤ r := by omega
      have honly' := gcStep_only_reachable n edges roots keep honly
      have hscope' : ∀ v, gcStep n edges keep v = true → v < n := by
        intro v hv
        unfold gcStep at hv
        cases hkv : keep v
        · rw [hkv, Bool.false_or, List.any_eq_true] at hv
          rcases hv with ⟨u, hu_mem, hand⟩
          have hu_lt : u < n := List.mem_range.mp hu_mem
          cases hku : keep u
          · rw [hku] at hand; contradiction
          · rw [hku, Bool.true_and] at hand
            exact hvalid.2 u v hu_lt (of_decide_eq_true hand)
        · exact hscope v hkv
      rcases ih (gcStep n edges keep) hfuel' honly' hscope' with ⟨hm_rest, ho_rest, hcl_rest⟩
      refine ⟨fun v hv => hm_rest v (gcStep_monotone n edges keep v hv), ho_rest, hcl_rest⟩

/-- **Unbounded `--gc` Reachability Closure Soundness Theorem (`∀ n : Nat`)**:
    For ANY well-scoped relocation graph of `n` objects:
    1. **Completeness**: `Reachable edges roots v → gcMark n edges roots v = true`
    2. **Exact Pruning**: `gcMark n edges roots v = true → Reachable edges roots v`
    3. **Zero Dangling Relocations**: `gcMark n edges roots u = true → v ∈ edges u → gcMark n edges roots v = true`! -/
theorem gcMark_exact_closure (n : Nat) (edges : Nat → List Nat) (roots : List Nat)
    (hvalid : ValidObjGraph n edges roots) :
    (∀ v, Reachable edges roots v ↔ gcMark n edges roots v = true) ∧
    (∀ u v, gcMark n edges roots u = true → v ∈ edges u → gcMark n edges roots v = true) := by
  unfold gcMark
  have hlen : (List.range n).countP (fun v => !(decide (v ∈ roots))) ≤ n := by
    have h1 := List.countP_le_length (p := fun v => !(decide (v ∈ roots))) (l := List.range n)
    rw [List.length_range] at h1
    exact h1
  have honly0 : ∀ v, decide (v ∈ roots) = true → Reachable edges roots v :=
    fun _ h => Reachable.root (of_decide_eq_true h)
  have hscope0 : ∀ v, decide (v ∈ roots) = true → v < n :=
    fun v h => hvalid.1 v (of_decide_eq_true h)
  rcases gcIter_sound n edges roots n (fun v => decide (v ∈ roots)) hvalid hlen honly0 hscope0
    with ⟨hinit_kept, honly_final, hclosed⟩
  refine ⟨fun v => ⟨?_, honly_final v⟩, hclosed⟩
  intro hreach
  induction hreach with
  | root hr => exact hinit_kept _ (decide_eq_true hr)
  | step _ hedge ih => exact hclosed _ _ ih hedge

/-! ## 3. Weak / Strong Symbol Resolution Determinism (`WEAK_COMENT_CLASS = 0xA2`) -/

/-- A public symbol definition with payload address/source `loc` and COMDAT/weak flag `isWeak`. -/
structure SymDef (α : Type) where
  loc    : α
  isWeak : Bool
  deriving DecidableEq, Repr

/-- Exact resolution rule of `insert_public` in `src/host_link.rs`:
    - Existing weak + incoming strong => incoming strong wins (`some incoming`).
    - Existing strong + incoming weak => existing strong stays (`some existing`).
    - Existing weak + incoming weak   => first weak definition stays (`some existing`).
    - Existing strong + incoming strong => duplicate public symbol link error (`none`). -/
def resolveSymPair {α : Type} (existing incoming : SymDef α) : Option (SymDef α) :=
  match existing.isWeak, incoming.isWeak with
  | true,  false => some incoming
  | false, true  => some existing
  | true,  true  => some existing
  | false, false => none

def resolveSymStream {α : Type} : Option (SymDef α) → List (SymDef α) → Option (SymDef α)
  | acc, [] => acc
  | none, _ :: _ => none
  | some cur, next :: rest =>
    match resolveSymPair cur next with
    | none => none
    | some merged => resolveSymStream (some merged) rest

/-- Strong symbol strictly overrides weak regardless of arrival order! -/
theorem resolveSymPair_strong_overrides_weak {α : Type} (wLoc sLoc : α) :
    resolveSymPair { loc := wLoc, isWeak := true } { loc := sLoc, isWeak := false } =
      some { loc := sLoc, isWeak := false } ∧
    resolveSymPair { loc := sLoc, isWeak := false } { loc := wLoc, isWeak := true } =
      some { loc := sLoc, isWeak := false } :=
  ⟨rfl, rfl⟩

/-- Duplicate strong symbols always fail deterministically with `none` (linker error 54). -/
theorem resolveSymPair_duplicate_strong_rejected {α : Type} (a b : α) :
    resolveSymPair { loc := a, isWeak := false } { loc := b, isWeak := false } = none := rfl

theorem resolveSymStream_strong_absorbs_all_weaks {α : Type} (sLoc : α) (defs : List (SymDef α))
    (hallWeak : ∀ d, d ∈ defs → d.isWeak = true) :
    resolveSymStream (some { loc := sLoc, isWeak := false }) defs =
      some { loc := sLoc, isWeak := false } := by
  induction defs with
  | nil => rfl
  | cons d rest ih =>
    have hd : d.isWeak = true := hallWeak d (List.mem_cons_self ..)
    cases d with
    | mk loc isWeak =>
      simp only at hd
      subst hd
      simp only [resolveSymStream, resolveSymPair]
      exact ih (fun x hx => hallWeak x (List.mem_cons_of_mem _ hx))

/-- **Unique-Strong Dominance Theorem across Arbitrary Object Streams**:
    For ANY prefix of weak definitions `pre`, ANY unique strong definition `sLoc`, and ANY suffix
    of weak definitions `post`, linking `pre ++ [strong sLoc] ++ post` deterministically resolves
    to `some (strong sLoc)`! -/
theorem resolveSymStream_unique_strong_wins {α : Type}
    (pre post : List (SymDef α)) (sLoc : α)
    (hpre : ∀ d, d ∈ pre → d.isWeak = true)
    (hpost : ∀ d, d ∈ post → d.isWeak = true) :
    let allDefs := pre ++ [{ loc := sLoc, isWeak := false }] ++ post
    match allDefs with
    | [] => False
    | first :: tail => resolveSymStream (some first) tail = some { loc := sLoc, isWeak := false } := by
  cases pre with
  | nil =>
    simp only [List.nil_append, List.singleton_append]
    exact resolveSymStream_strong_absorbs_all_weaks sLoc post hpost
  | cons first preTail =>
    simp only [List.cons_append, List.append_assoc]
    have hfirst : first.isWeak = true := hpre first (List.mem_cons_self ..)
    have hpreTail : ∀ d, d ∈ preTail → d.isWeak = true :=
      fun d hd => hpre d (List.mem_cons_of_mem _ hd)
    -- Any weak prefix collapses to a single weak accumulator `{ loc := first.loc, isWeak := true }`
    have hcollapse : ∀ (accLoc : α) (ws : List (SymDef α)),
        (∀ d, d ∈ ws → d.isWeak = true) →
        resolveSymStream (some { loc := accLoc, isWeak := true })
          (ws ++ ({ loc := sLoc, isWeak := false } :: post)) =
          some { loc := sLoc, isWeak := false } := by
      intro accLoc ws hws
      induction ws generalizing accLoc with
      | nil =>
        simp only [List.nil_append, resolveSymStream, resolveSymPair]
        exact resolveSymStream_strong_absorbs_all_weaks sLoc post hpost
      | cons w wsRest ih =>
        have hw : w.isWeak = true := hws w (List.mem_cons_self ..)
        cases w with
        | mk wloc wflag =>
          simp only at hw; subst hw
          simp only [List.cons_append, resolveSymStream, resolveSymPair]
          exact ih accLoc (fun d hd => hws d (List.mem_cons_of_mem _ hd))
    cases first with
    | mk floc fflag =>
      simp only at hfirst; subst hfirst
      exact hcollapse floc preTail hpreTail

/-! ## 4. `Thunk16` (`6 + 5 * idx`) Non-Zero Niche, Injectivity & Disjointness -/

/-- Offset of the `idx`-th 5-byte `JMP FAR` trampoline in the linker-synthesized `THUNK` segment
    after the 6-byte header `[0xFF, 0xE0, 0x8C, 0xC8, 0xCB, 0x90]`. -/
def thunkOffset (idx : Nat) : Nat :=
  THUNK_HEADER_LEN + THUNK_TRAMPOLINE_LEN * idx

theorem thunkHeader_len_eq : THUNK_HEADER_BYTES.length = THUNK_HEADER_LEN := rfl

theorem thunkOffset_ge_six (idx : Nat) : 6 ≤ thunkOffset idx := by
  unfold thunkOffset THUNK_HEADER_LEN THUNK_TRAMPOLINE_LEN
  omega

theorem thunkOffset_nonzero (idx : Nat) : thunkOffset idx ≠ 0 := by
  have h := thunkOffset_ge_six idx
  omega

/-- **16-Bit `Option<fn()>` Non-Zero Niche Preservation Theorem**:
    Every trampoline fitting within `MAX_SEGMENT_BYTES` (`65520`) produces a strictly non-zero
    `BitVec 16` `Thunk16` pointer (`≠ 0#16`), guaranteeing `Some(fn_ptr)` is never confused with `None`! -/
theorem thunkOffset_bv16_nonzero (idx : Nat)
    (hfit : thunkOffset idx + THUNK_TRAMPOLINE_LEN ≤ MAX_SEGMENT_BYTES) :
    BitVec.ofNat 16 (thunkOffset idx) ≠ 0#16 := by
  unfold thunkOffset THUNK_HEADER_LEN THUNK_TRAMPOLINE_LEN MAX_SEGMENT_BYTES at *
  intro heq
  have hnat := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat] at hnat
  have h216 : (2 : Nat) ^ 16 = 65536 := by decide
  rw [h216] at hnat
  omega

/-- **`Thunk16` Injectivity Theorem**: Distinct functions receive distinct `Thunk16` addresses! -/
theorem thunkOffset_injective (i j : Nat) (h : thunkOffset i = thunkOffset j) : i = j := by
  unfold thunkOffset THUNK_HEADER_LEN THUNK_TRAMPOLINE_LEN at h
  omega

/-- **`Thunk16` Trampoline Disjointness Theorem**: Every 5-byte `EA off16 seg16` trampoline is
    disjoint from the 6-byte helper header `[0..6)` and from all subsequent trampolines! -/
theorem thunkOffset_disjoint (i j : Nat) (hij : i < j) :
    thunkOffset i + THUNK_TRAMPOLINE_LEN ≤ thunkOffset j := by
  unfold thunkOffset THUNK_HEADER_LEN THUNK_TRAMPOLINE_LEN
  omega

/-! ## 5. 64 KiB Greedy `CODE` Segment Packing Bound (`≤ 65520`) -/

/-- Greedy multi-segment `CODE` packer (`src/host_link.rs`): packs module `CODE` sections
    (each `≤ MAX_SEGMENT_BYTES`) into segments without ever exceeding `MAX_SEGMENT_BYTES` (`65520`). -/
def packCodeLoop (cur : Nat) : List Nat → List Nat
  | [] => if cur = 0 then [] else [cur]
  | sz :: rest =>
    let aligned := alignUp cur 2
    if cur > 0 ∧ aligned + sz ≤ MAX_SEGMENT_BYTES then
      packCodeLoop (aligned + sz) rest
    else if cur = 0 then
      packCodeLoop sz rest
    else
      cur :: packCodeLoop sz rest

def packCodeSegments (sizes : List Nat) : List Nat :=
  packCodeLoop 0 sizes

private theorem packCodeLoop_bounded (cur : Nat) (sizes : List Nat)
    (hcur : cur ≤ MAX_SEGMENT_BYTES)
    (hall : ∀ sz, sz ∈ sizes → sz ≤ MAX_SEGMENT_BYTES) :
    ∀ g, g ∈ packCodeLoop cur sizes → g ≤ MAX_SEGMENT_BYTES := by
  induction sizes generalizing cur with
  | nil =>
    intro g hg
    unfold packCodeLoop at hg
    by_cases hc0 : cur = 0
    · rw [ite_pos hc0] at hg; simp at hg
    · rw [ite_neg hc0] at hg
      rw [List.mem_singleton] at hg
      subst hg; exact hcur
  | cons sz rest ih =>
    intro g hg
    have hsz : sz ≤ MAX_SEGMENT_BYTES := hall sz (List.mem_cons_self ..)
    have hrest : ∀ x, x ∈ rest → x ≤ MAX_SEGMENT_BYTES :=
      fun x hx => hall x (List.mem_cons_of_mem _ hx)
    unfold packCodeLoop at hg
    dsimp only [] at hg
    by_cases hfit : cur > 0 ∧ alignUp cur 2 + sz ≤ MAX_SEGMENT_BYTES
    · rw [ite_pos hfit] at hg
      exact ih (alignUp cur 2 + sz) hfit.2 hrest g hg
    · rw [ite_neg hfit] at hg
      by_cases hc0 : cur = 0
      · rw [ite_pos hc0] at hg
        exact ih sz hsz hrest g hg
      · rw [ite_neg hc0] at hg
        rw [List.mem_cons] at hg
        rcases hg with rfl | hg_tail
        · exact hcur
        · exact ih sz hsz hrest g hg_tail

/-- **Unbounded Greedy `CODE` Segment Packing Theorem (`∀ sizes : List Nat`)**:
    Whenever every input object's `CODE` section has size `≤ MAX_SEGMENT_BYTES` (`65520`),
    every packed output `CODE` segment has size `≤ 65520 < 65536` (never overflowing 16-bit offsets
    or paragraph rounding)! -/
theorem packCodeSegments_bounded (sizes : List Nat)
    (hall : ∀ sz, sz ∈ sizes → sz ≤ MAX_SEGMENT_BYTES) :
    ∀ g, g ∈ packCodeSegments sizes → g ≤ MAX_SEGMENT_BYTES ∧ g < 65536 := by
  intro g hg
  have hle := packCodeLoop_bounded 0 sizes (Nat.zero_le _) hall g hg
  have hlt : MAX_SEGMENT_BYTES < 65536 := by decide
  exact ⟨hle, Nat.lt_of_le_of_lt hle hlt⟩

/-! ## 6. Intel OMF-86 Record Checksum Modular Zero Theorem (`∀ bytes : List UInt8`) -/

/-- Sum of an arbitrary list of bytes modulo 256 (`UInt8` wrapping addition). -/
def sumBytes8 : List UInt8 → UInt8
  | [] => 0
  | b :: bs => b + sumBytes8 bs

/-- Intel OMF-86 trailing checksum byte: two's-complement negation of the record prefix sum. -/
def omfChecksumByte (recordPrefix : List UInt8) : UInt8 :=
  0 - sumBytes8 recordPrefix

theorem sumBytes8_append (xs ys : List UInt8) :
    sumBytes8 (xs ++ ys) = sumBytes8 xs + sumBytes8 ys := by
  induction xs with
  | nil =>
    simp only [List.nil_append, sumBytes8]
    have h0 : (0 : UInt8) + sumBytes8 ys = sumBytes8 ys := by
      apply UInt8.eq_of_toBitVec_eq
      simp only [UInt8.toBitVec_add, UInt8.toBitVec_ofNat]
      bv_omega
    rw [h0]
  | cons x rest ih =>
    simp only [List.cons_append, sumBytes8, ih]
    apply UInt8.eq_of_toBitVec_eq
    simp only [UInt8.toBitVec_add]
    bv_omega

/-- **Unbounded Intel OMF-86 Checksum Modular Zero Theorem (`∀ recordPrefix : List UInt8`)**:
    Appending `omfChecksumByte recordPrefix` makes the full OMF record's 8-bit modular byte sum
    identically `0` for **every** record type, payload, and length! -/
theorem omf_record_checksum_sum_zero (recordPrefix : List UInt8) :
    sumBytes8 (recordPrefix ++ [omfChecksumByte recordPrefix]) = 0 := by
  rw [sumBytes8_append]
  have hsingle : sumBytes8 [omfChecksumByte recordPrefix] = 0 - sumBytes8 recordPrefix := by
    simp only [sumBytes8, omfChecksumByte]
    apply UInt8.eq_of_toBitVec_eq
    simp only [UInt8.toBitVec_add, UInt8.toBitVec_sub, UInt8.toBitVec_ofNat]
    bv_omega
  rw [hsingle]
  apply UInt8.eq_of_toBitVec_eq
  simp only [UInt8.toBitVec_add, UInt8.toBitVec_sub, UInt8.toBitVec_ofNat]
  bv_omega

/-! Within-segment function placement. A shared minimum alignment gives
a lower bound independent of order. A common period groups payloads that
have the same effect on every subsequent alignment gap. -/

structure PackBlock where
  size : Nat
  alignment : Nat
  positive : 0 < alignment

def packNext (p : Nat) (b : PackBlock) := alignUp p b.alignment + b.size

def packEnd (p : Nat) : List PackBlock → Nat
  | [] => p
  | b :: bs => packEnd (packNext p b) bs

theorem pack_align_mono {a x y : Nat} (ha : 0 < a) (h : x ≤ y) :
    alignUp x a ≤ alignUp y a :=
  alignUp_le_of_aligned _ _ _ ha (Nat.le_trans h (alignUp_ge y a)) (alignUp_mod y a ha)

theorem pack_mono (bs : List PackBlock) {x y : Nat} (h : x ≤ y) :
    packEnd x bs ≤ packEnd y bs := by
  induction bs generalizing x y with
  | nil => exact h
  | cons b bs ih =>
    exact ih (Nat.add_le_add_right (pack_align_mono b.positive h) b.size)

theorem pack_append (p : Nat) (xs ys : List PackBlock) :
    packEnd p (xs ++ ys) = packEnd (packEnd p xs) ys := by
  induction xs generalizing p with
  | nil => rfl
  | cons b bs ih => exact ih (packNext p b)

theorem pack_perm_sum {xs ys : List PackBlock} (perm : xs.Perm ys)
    (f : PackBlock → Nat) : (xs.map f).sum = (ys.map f).sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.map_cons, List.sum_cons]; omega
  | trans _ _ ih jh => exact ih.trans jh

theorem pack_align_translate {addr k a : Nat} (div : a ∣ k) :
    alignUp (addr + k) a = alignUp addr a + k := by
  have hm : (addr+k)%a = addr%a := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd div, Nat.add_zero, Nat.mod_mod]
  unfold alignUp
  rw [hm]
  split
  · rfl
  · dsimp only
    split <;> omega

/-- All blocks except the last must pay for rounding their sizes to m.
The largest saving possible at the last position is bounded by slack. -/
theorem pack_lower_bound {m slack : Nat} (hm : 0 < m) (p : Nat)
    (xs : List PackBlock) (ne : xs ≠ [])
    (valid : ∀ b ∈ xs, m ∣ b.alignment ∧ alignUp b.size m ≤ b.size + slack) :
    alignUp p m + (xs.map (fun b => alignUp b.size m)).sum ≤ packEnd p xs + slack := by
  induction xs generalizing p with
  | nil => contradiction
  | cons b bs ih =>
    obtain ⟨div,hsl⟩ := valid b (by simp)
    have divided := Nat.dvd_trans div
      (Nat.dvd_of_mod_eq_zero (alignUp_mod p b.alignment b.positive))
    have pos := alignUp_le_of_aligned _ _ _ hm (alignUp_ge p b.alignment)
      (Nat.mod_eq_zero_of_dvd divided)
    simp only [List.map_cons, List.sum_cons, packEnd, packNext]
    by_cases h : bs = []
    · subst bs
      simp only [List.map_nil, List.sum_nil, packEnd]
      omega
    · have tail := ih (alignUp p b.alignment + b.size) h
        (fun d hd => valid d (List.mem_cons_of_mem _ hd))
      rw [Nat.add_comm (alignUp p b.alignment) b.size, pack_align_translate divided,
          Nat.add_comm b.size (alignUp p b.alignment)] at tail
      omega

/-- A candidate attaining the rounded lower bound is optimal even when
the search over counter states was skipped. -/
theorem pack_optimal_at_bound {m slack unit p endPos : Nat} (hm : 0 < m) (hu : 0 < unit)
    {xs ys : List PackBlock} (perm : xs.Perm ys) (ne : ys ≠ [])
    (valid : ∀ b ∈ xs, m ∣ b.alignment ∧ alignUp b.size m ≤ b.size + slack)
    (hit : alignUp endPos unit =
      alignUp (alignUp p m + (xs.map (fun b => alignUp b.size m)).sum - slack) unit) :
    alignUp endPos unit ≤ alignUp (packEnd p ys) unit := by
  rw [hit, pack_perm_sum perm]
  apply pack_align_mono hu
  have lower := pack_lower_bound (slack:=slack) hm p ys ne
    (fun b h => valid b (perm.mem_iff.mpr h))
  omega

def packGap (p a : Nat) := alignUp p a - p
def packPadding (p : Nat) : List PackBlock → Nat
  | [] => 0
  | b :: bs => packGap p b.alignment + packPadding (packNext p b) bs

def packKey (period : Nat) (b : PackBlock) := (b.alignment, b.size % period)

theorem pack_decompose (p : Nat) (bs : List PackBlock) :
    packEnd p bs = p + (bs.map PackBlock.size).sum + packPadding p bs := by
  induction bs generalizing p with
  | nil => simp [packEnd, packPadding]
  | cons b bs ih =>
    simp only [packEnd, List.map_cons, List.sum_cons, packPadding, packGap]
    rw [ih]
    unfold packNext
    have := alignUp_ge p b.alignment
    omega

theorem pack_gap_residue {x y a : Nat} (same : x%a = y%a) :
    packGap x a = packGap y a := by
  unfold packGap alignUp
  rw [same]
  by_cases za : a = 0
  · simp [za]
  · simp only [za, ↓reduceIte]
    split <;> omega

/-- The positions of corresponding functions agree modulo the period,
so even different-sized members of a class need identical padding. -/
theorem pack_key_padding {period p q : Nat} {xs ys : List PackBlock}
    (div : ∀ b ∈ xs, b.alignment ∣ period)
    (pos : p%period = q%period)
    (keys : xs.map (packKey period) = ys.map (packKey period)) :
    packPadding p xs = packPadding q ys := by
  induction xs generalizing ys p q with
  | nil =>
    cases ys
    · rfl
    · simp at keys
  | cons b bs ih =>
    cases ys with
    | nil => simp at keys
    | cons c cs =>
      simp only [List.map_cons, List.cons.injEq, packKey, Prod.mk.injEq] at keys
      obtain ⟨⟨align,len⟩,rest⟩ := keys
      have d := div b (by simp)
      have r : p%b.alignment = q%b.alignment := by
        rw [← Nat.mod_mod_of_dvd p d, ← Nat.mod_mod_of_dvd q d, pos]
      have same : packGap p b.alignment = packGap q c.alignment := by
        rw [← align]
        exact pack_gap_residue r
      have next : (packNext p b)%period = (packNext q c)%period := by
        have base (a t : Nat) : alignUp t a = t + packGap t a := by
          unfold packGap
          have := alignUp_ge t a
          omega
        unfold packNext
        rw [base b.alignment p, base c.alignment q, same]
        rw [Nat.add_mod, Nat.add_mod (q + _) c.size, len]
        rw [Nat.add_mod p, Nat.add_mod q, pos]
      simp only [packPadding, same]
      rw [ih (ys:=cs) (fun x h => div x (List.mem_cons_of_mem _ h)) next rest]

theorem pack_key_exchange {period p : Nat} {xs ys : List PackBlock}
    (perm : xs.Perm ys) (div : ∀ b ∈ xs, b.alignment ∣ period)
    (keys : xs.map (packKey period) = ys.map (packKey period)) :
    packEnd p xs = packEnd p ys := by
  rw [pack_decompose, pack_decompose p ys, pack_perm_sum perm,
      pack_key_padding div (p:=p) (q:=p) rfl keys]

/-- Subtracting a class's stride removes its last item with neither a
borrow from a higher digit nor any change to lower digits. -/
theorem pack_mixed_predecessor {state stride radix : Nat}
    (hs : 0 < stride) (hr : 0 < radix)
    (live : 0 < (state / stride) % radix) :
    state - stride < state ∧ (state-stride)%stride = state%stride ∧
    (state-stride)/stride/radix = state/stride/radix ∧
    (state-stride)/stride%radix + 1 = state/stride%radix := by
  have lo : stride ≤ state := by
    apply Decidable.byContradiction
    intro h
    rw [Nat.div_eq_of_lt (by omega), Nat.zero_mod] at live
    omega
  have decomp : (state-stride)/stride + 1 = state/stride := by
    rw [← Nat.add_div_right _ hs, Nat.sub_add_cancel lo]
  have recLo : (state-stride)%stride = state%stride :=
    (Nat.mod_eq_sub_mod lo).symm
  let q := (state-stride)/stride
  have step : q%radix + 1 < radix := by
    have r := Nat.mod_lt q hr
    apply Decidable.byContradiction
    intro h
    have turn : q%radix+1 = radix := by omega
    have z : (q+1)%radix = 0 := by
      rw [← Nat.mod_add_mod, turn, Nat.mod_self]
    rw [decomp] at z
    omega
  have digit : (q+1)%radix = q%radix+1 := by
    rw [← Nat.mod_add_mod, Nat.mod_eq_of_lt step]
  have carry : (q+1)/radix = q/radix := by
    have a := Nat.div_add_mod q radix
    have b := Nat.div_add_mod (q+1) radix
    rw [digit] at b
    apply Nat.eq_of_mul_eq_mul_left hr
    omega
  exact ⟨by omega, recLo, by rw [← decomp]; exact carry.symm,
         by rw [← decomp]; exact digit.symm⟩

/-- A placement history is a sequence of transitions adding one member of
an available class. State zero contains no placed members. -/
inductive PackHistory (step : Nat → PackBlock → Nat → Prop) : Nat → List PackBlock → Prop where
  | empty : PackHistory step 0 []
  | push {i j b bs} : PackHistory step i bs → step i b j → PackHistory step j (bs ++ [b])

def packTight (step : Nat → PackBlock → Nat → Prop) (cost : Nat → Nat) (cap : Nat)
    (i : Nat) (b : PackBlock) (j : Nat) :=
  step i b j ∧ cost j = min cap (packNext (cost i) b)

/-- A table satisfying every predecessor inequality lower-bounds all
histories, including those with a prefix beyond the saturation sentinel. -/
theorem pack_table_lower {step : Nat → PackBlock → Nat → Prop} {cost : Nat → Nat}
    {start cap state : Nat} {bs : List PackBlock} (root : cost 0 = start)
    (edges : ∀ i b j, step i b j → cost j ≤ min cap (packNext (cost i) b))
    (path : PackHistory step state bs) :
    cost state ≤ packEnd start bs := by
  induction path with
  | empty => exact Nat.le_of_eq root
  | @push i j b bs _ h ih =>
    rw [pack_append]
    have bound := Nat.le_trans (edges i b j h) (Nat.min_le_right _ _)
    exact Nat.le_trans bound (Nat.add_le_add_right (pack_align_mono b.positive ih) b.size)

/-- Backtracking along tight predecessors from a finite endpoint reproduces
that endpoint exactly. A saturated state cannot occur on this path. -/
theorem pack_table_witness {step : Nat → PackBlock → Nat → Prop} {cost : Nat → Nat}
    {start cap state : Nat} {bs : List PackBlock} (root : cost 0 = start)
    (path : PackHistory (packTight step cost cap) state bs) (finite : cost state < cap) :
    cost state = packEnd start bs := by
  induction path with
  | empty => exact root
  | @push i j b bs _ h ih =>
    have tight := h.2
    have better : packNext (cost i) b < cap := by omega
    rw [Nat.min_eq_right (Nat.le_of_lt better)] at tight
    have small : cost i < cap := by
      unfold packNext at better
      have := alignUp_ge (cost i) b.alignment
      omega
    rw [pack_append, tight, ih small]
    rfl

/-- Combining the replay certificate and class symmetry compares the chosen
order to any competitor represented by the counter table. -/
theorem pack_table_optimal {step : Nat → PackBlock → Nat → Prop} {cost : Nat → Nat}
    {start cap state period unit : Nat} {chosen canonical competitor : List PackBlock}
    (hu : 0 < unit) (root : cost 0 = start)
    (edges : ∀ i b j, step i b j → cost j ≤ min cap (packNext (cost i) b))
    (path : PackHistory (packTight step cost cap) state chosen)
    (finite : cost state < cap) (other : PackHistory step state canonical)
    (perm : canonical.Perm competitor) (div : ∀ b ∈ canonical, b.alignment ∣ period)
    (keys : canonical.map (packKey period) = competitor.map (packKey period)) :
    alignUp (packEnd start chosen) unit ≤ alignUp (packEnd start competitor) unit := by
  apply pack_align_mono hu
  rw [← pack_table_witness root path finite, ← pack_key_exchange perm div keys]
  exact pack_table_lower root edges other

theorem pack_checked_improvement {before after unit limit : Nat}
    (hu : 0 < unit) (legal : before ≤ limit)
    (better : alignUp after unit < alignUp before unit) :
    after < before ∧ after ≤ limit := by
  have dec : after < before := by
    apply Decidable.byContradiction
    intro bad
    have := pack_align_mono hu (show before ≤ after by omega)
    omega
  omega

/-- Any pending power-of-two alignment is a multiple of the least one.
It ties the earliest start exactly when it divides that position. -/
theorem pack_greedy_gap {p a m : Nat} (hm : 0 < m) (ha : 0 < a) (div : m ∣ a) :
    alignUp p m ≤ alignUp p a ∧
    (alignUp p a = alignUp p m ↔ a ∣ alignUp p m) := by
  have lower := alignUp_le_of_aligned _ _ _ hm (alignUp_ge p a)
    (Nat.mod_eq_zero_of_dvd (Nat.dvd_trans div (Nat.dvd_of_mod_eq_zero (alignUp_mod p a ha))))
  refine ⟨lower, ?_⟩
  constructor
  · intro eq
    rw [← eq]
    exact Nat.dvd_of_mod_eq_zero (alignUp_mod p a ha)
  · intro divides
    exact Nat.le_antisymm (alignUp_le_of_aligned _ _ _ ha (alignUp_ge p m)
      (Nat.mod_eq_zero_of_dvd divides)) lower

/-- Counting in a mixed radix: only a full digit generates a carry.
The same identity applies recursively to the remaining digits. -/
theorem pack_successor_carry (q : Nat) {r : Nat} (hr : 0 < r) :
    (q+1)%r = (if q%r+1 = r then 0 else q%r+1) ∧
    (q+1)/r = q/r + (if q%r+1 = r then 1 else 0) := by
  have rem : (q+1)%r = (if q%r+1 = r then 0 else q%r+1) := by
    rw [← Nat.mod_add_mod]
    split
    · rename_i h
      rw [h, Nat.mod_self]
    · have := Nat.mod_lt q hr
      exact Nat.mod_eq_of_lt (by omega)
  refine ⟨rem, ?_⟩
  have h := Nat.div_add_mod (q+1) r
  rw [rem] at h
  have := Nat.div_add_mod q r
  apply Nat.eq_of_mul_eq_mul_left hr
  rw [Nat.mul_add]
  by_cases carry : q%r+1 = r
  · rw [ite_eq_left carry] at h ⊢
    rw [Nat.mul_one]
    omega
  · rw [ite_eq_right carry] at h ⊢
    rw [Nat.mul_zero]
    omega

end Rust16Formal.LinkerAndOMF
