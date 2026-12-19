import Rust16Formal.LinkerAndOMF

/-!
# Unbounded `dos16::heap::FreeListHeap` Mechanized Proofs for `rust16`

Mechanizes `dos16/src/heap.rs` over arbitrary-length `List FreeBlock`:
1. **`HeapInv`**: address-sorted, positive block sizes (`size > 0`), strictly non-adjacent /
   maximally coalesced (`b_i.endAddr < b_{i+1}.start`), and in-bounds within `[heapStart, heapEnd)`.
2. **`coalesceInsert` (`FreeListHeap::insert_free` / `dealloc`)**: implements all 4 merge cases
   (standalone insert, forward coalesce, backward coalesce, and simultaneous 3-way backward+forward
   coalesce), proving by induction on `List FreeBlock`:
   - `HeapInv` preservation (no touching free blocks can ever remain!),
   - exact byte conservation (`totalFreeBytes' = totalFreeBytes + sz`), and
   - exact free-address point-set union.
3. **`allocFromList` (`FreeListHeap::alloc`)**: implements header reservation (`userAddr - hdrSize`),
   arbitrary alignment `reqAlign > 0`, and conditional prefix/suffix free-block splitting (`≥ minBlock`),
   proving by induction on `List FreeBlock`:
   - `HeapInv` preservation across all 4 split combinations,
   - exact user alignment (`userAddr % reqAlign = 0`) and header/payload bounds containment,
   - strict disjointness of the allocated `[blockStart, blockStart + blockSize)` from all remaining
     free space,
   - exact byte conservation (`totalFreeBytes' + blockSize = totalFreeBytes`), and
   - round-trip `alloc` followed by `dealloc` (`coalesceInsert`) restores `HeapInv` and exact byte count!
-/

namespace Rust16Formal.FreeListHeap

open Rust16Formal.LinkerAndOMF (alignUp alignUp_ge alignUp_mod)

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

/-! ## Exact Constants from `dos16/src/heap.rs` (16-bit DOS target: `usize = u16`) -/

def DEFAULT_STACK_RESERVE : Nat := 6144
def DOS16_NODE_ALIGN : Nat := 2
def DOS16_HDR_SIZE : Nat := 4
def DOS16_HDR_ALIGN : Nat := 2
def DOS16_MIN_BLOCK_SIZE : Nat := 4

/-- A contiguous free memory block `[start .. start + size)`. -/
structure FreeBlock where
  start : Nat
  size  : Nat
  deriving DecidableEq, Repr

def FreeBlock.endAddr (b : FreeBlock) : Nat :=
  b.start + b.size

/-- Total free bytes across an arbitrary free list. -/
def totalFreeBytes : List FreeBlock → Nat
  | [] => 0
  | b :: bs => b.size + totalFreeBytes bs

/-- Point-set membership of byte address `addr` in `blocks`. -/
def addrInFreeList (addr : Nat) : List FreeBlock → Prop
  | [] => False
  | b :: bs => (b.start ≤ addr ∧ addr < b.start + b.size) ∨ addrInFreeList addr bs

/-- Interval `[s, s + sz)` does not overlap any free block in `blocks`. -/
def DisjointFromList (s sz : Nat) : List FreeBlock → Prop
  | [] => True
  | b :: bs => (s + sz ≤ b.start ∨ b.start + b.size ≤ s) ∧ DisjointFromList s sz bs

/-! ## 1. `FreeListFrom` & `HeapInv` Structural Invariant -/

/-- Inductive well-formedness of an address-ordered, maximally-coalesced free list in `[minStart, heapEnd)`:
    Requiring `FreeListFrom (b.start + b.size + 1) heapEnd bs` guarantees at least 1 allocated byte
    separates `b` from the next free block (`b.endAddr < next.start`)! -/
def FreeListFrom (minStart heapEnd : Nat) : List FreeBlock → Prop
  | [] => True
  | b :: bs =>
    minStart ≤ b.start ∧
    b.size > 0 ∧
    b.start + b.size ≤ heapEnd ∧
    FreeListFrom (b.start + b.size + 1) heapEnd bs

/-- Full `FreeListHeap` structural invariant over `[heapStart, heapEnd)`. -/
def HeapInv (heapStart heapEnd : Nat) (blocks : List FreeBlock) : Prop :=
  heapStart ≤ heapEnd ∧ FreeListFrom heapStart heapEnd blocks

theorem FreeListFrom.mono_minStart {m1 m2 heapEnd : Nat} {blocks : List FreeBlock}
    (hle : m1 ≤ m2) (h : FreeListFrom m2 heapEnd blocks) :
    FreeListFrom m1 heapEnd blocks := by
  cases blocks with
  | nil => trivial
  | cons b bs =>
    rcases h with ⟨hmin, hpos, hend, htail⟩
    exact ⟨by omega, hpos, hend, htail⟩

theorem FreeListFrom.all_ge_minStart {minStart heapEnd : Nat} {blocks : List FreeBlock}
    (h : FreeListFrom minStart heapEnd blocks) :
    ∀ b, b ∈ blocks → minStart ≤ b.start ∧ b.size > 0 ∧ b.start + b.size ≤ heapEnd := by
  induction blocks generalizing minStart with
  | nil => intro _ hmem; simp at hmem
  | cons hd tl ih =>
    rcases h with ⟨hmin, hpos, hend, htail⟩
    intro b hmem
    rw [List.mem_cons] at hmem
    rcases hmem with rfl | htl
    · exact ⟨hmin, hpos, hend⟩
    · rcases ih htail b htl with ⟨hm2, hp2, he2⟩
      exact ⟨by omega, hp2, he2⟩

private theorem FreeListFrom.strictly_coalesced_aux {minStart heapEnd : Nat} {blocks : List FreeBlock}
    (hfl : FreeListFrom minStart heapEnd blocks)
    (i : Nat) (hi : i + 1 < blocks.length) :
    blocks[i].endAddr < blocks[i + 1].start := by
  induction blocks generalizing minStart i with
  | nil => simp at hi
  | cons b rest ih =>
    rcases hfl with ⟨_, _, _, htail⟩
    cases i with
    | zero =>
      cases rest with
      | nil => simp at hi
      | cons b2 tl =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ, FreeBlock.endAddr]
        rcases htail with ⟨hmin2, _, _, _⟩
        omega
    | succ j =>
      simp only [List.length_cons] at hi
      simp only [List.getElem_cons_succ]
      exact ih htail j (by omega)

/-- Every adjacent pair in a `HeapInv` list satisfies `blocks[i].endAddr < blocks[i+1].start`
    (strictly sorted AND maximally coalesced — zero unmerged adjacent blocks!). -/
theorem HeapInv.strictly_coalesced {heapStart heapEnd : Nat} {blocks : List FreeBlock}
    (hinv : HeapInv heapStart heapEnd blocks)
    (i : Nat) (hi : i + 1 < blocks.length) :
    blocks[i].endAddr < blocks[i + 1].start :=
  FreeListFrom.strictly_coalesced_aux hinv.2 i hi

/-- Total free bytes never exceed the arena capacity `heapEnd - heapStart`. -/
theorem FreeListFrom.totalBytes_le {minStart heapEnd : Nat} {blocks : List FreeBlock}
    (hle : minStart ≤ heapEnd) (h : FreeListFrom minStart heapEnd blocks) :
    totalFreeBytes blocks ≤ heapEnd - minStart := by
  induction blocks generalizing minStart with
  | nil => simp [totalFreeBytes]
  | cons b bs ih =>
    rcases h with ⟨hmin, hpos, hend, htail⟩
    simp only [totalFreeBytes]
    by_cases hlt : b.start + b.size + 1 ≤ heapEnd
    · have hrec := ih hlt htail
      omega
    · cases bs with
      | nil =>
        simp only [totalFreeBytes]
        omega
      | cons b2 tl =>
        rcases htail with ⟨hm2, hp2, he2, _⟩
        omega

theorem HeapInv.totalBytes_le_capacity {heapStart heapEnd : Nat} {blocks : List FreeBlock}
    (hinv : HeapInv heapStart heapEnd blocks) :
    totalFreeBytes blocks ≤ heapEnd - heapStart :=
  FreeListFrom.totalBytes_le hinv.1 hinv.2

/-- Initializing `FreeListHeap` over `[start, start + size)` establishes `HeapInv`. -/
def initFreeList (start size : Nat) : List FreeBlock :=
  if size = 0 then [] else [{ start := start, size := size }]

theorem initFreeList_establishes_HeapInv (start size : Nat) :
    HeapInv start (start + size) (initFreeList start size) := by
  unfold HeapInv initFreeList
  refine ⟨by omega, ?_⟩
  by_cases h0 : size = 0
  · rw [ite_pos h0]; trivial
  · rw [ite_neg h0]
    simp only [FreeListFrom]
    exact ⟨Nat.le_refl start, by omega, Nat.le_refl _, trivial⟩

/-! ## 2. `coalesceInsert` (`FreeListHeap::insert_free` / `dealloc`) — All 4 Merge Cases -/

/-- Insert a freed block `[s, s + sz)` into an address-sorted coalesced free list, performing
    immediate forward, backward, or 3-way (`prev + blk + next`) coalescing. -/
def coalesceInsert (s sz : Nat) : List FreeBlock → List FreeBlock
  | [] => [{ start := s, size := sz }]
  | b :: rest =>
    if s + sz < b.start then
      -- Case 1: Standalone insert strictly before `b`
      { start := s, size := sz } :: b :: rest
    else if s + sz = b.start then
      -- Case 2: Forward coalesce with `b`
      { start := s, size := sz + b.size } :: rest
    else if b.start + b.size = s then
      match rest with
      | next :: tail =>
        if s + sz = next.start then
          -- Case 4: Simultaneous 3-way backward + forward coalesce (`b + blk + next`)
          { start := b.start, size := b.size + sz + next.size } :: tail
        else
          -- Case 3a: Backward-only coalesce with `b` (`next` remains separated)
          { start := b.start, size := b.size + sz } :: next :: tail
      | [] =>
        -- Case 3b: Backward-only coalesce at tail of free list
        [{ start := b.start, size := b.size + sz }]
    else
      -- `b.start + b.size < s`: advance down sorted list
      b :: coalesceInsert s sz rest

private theorem coalesceInsert_preserves_FreeListFrom
    (minStart heapEnd s sz : Nat) (blocks : List FreeBlock)
    (hfl : FreeListFrom minStart heapEnd blocks)
    (hs_min : minStart ≤ s) (hsz : sz > 0) (hs_end : s + sz ≤ heapEnd)
    (hdisj : DisjointFromList s sz blocks) :
    FreeListFrom minStart heapEnd (coalesceInsert s sz blocks) := by
  induction blocks generalizing minStart with
  | nil =>
    simp only [coalesceInsert, FreeListFrom]
    exact ⟨hs_min, hsz, hs_end, trivial⟩
  | cons b rest ih =>
    rcases hfl with ⟨hb_min, hb_pos, hb_end, hrest⟩
    rcases hdisj with ⟨hb_disj, hrest_disj⟩
    unfold coalesceInsert
    by_cases hlt : s + sz < b.start
    · rw [ite_pos hlt]
      simp only [FreeListFrom]
      exact ⟨hs_min, hsz, hs_end, by omega, hb_pos, hb_end, hrest⟩
    · rw [ite_neg hlt]
      by_cases heq_fwd : s + sz = b.start
      · rw [ite_pos heq_fwd]
        simp only [FreeListFrom]
        have hend_eq : s + (sz + b.size) + 1 = b.start + b.size + 1 := by omega
        refine ⟨hs_min, by omega, by omega, ?_⟩
        rw [hend_eq]
        exact hrest
      · rw [ite_neg heq_fwd]
        have hb_before : b.start + b.size ≤ s := by omega
        by_cases heq_bwd : b.start + b.size = s
        · rw [ite_pos heq_bwd]
          cases rest with
          | nil =>
            simp only [FreeListFrom]
            exact ⟨hb_min, by omega, by omega, trivial⟩
          | cons next tail =>
            dsimp only []
            rcases hrest with ⟨hn_min, hn_pos, hn_end, htail⟩
            rcases hrest_disj with ⟨hn_disj, _⟩
            have hle_next : s + sz ≤ next.start := by omega
            by_cases heq_3way : s + sz = next.start
            · rw [ite_pos heq_3way]
              simp only [FreeListFrom]
              have hend3 : b.start + (b.size + sz + next.size) + 1 = next.start + next.size + 1 := by
                omega
              refine ⟨hb_min, by omega, by omega, ?_⟩
              rw [hend3]
              exact htail
            · rw [ite_neg heq_3way]
              simp only [FreeListFrom]
              exact ⟨hb_min, by omega, by omega, by omega, hn_pos, hn_end, htail⟩
        · rw [ite_neg heq_bwd]
          have hstrict : b.start + b.size + 1 ≤ s := by omega
          simp only [FreeListFrom]
          exact ⟨hb_min, hb_pos, hb_end,
            ih (b.start + b.size + 1) hrest hstrict hrest_disj⟩

/-- **Unbounded `coalesceInsert` `HeapInv` Preservation Theorem (`∀ blocks : List FreeBlock`)**:
    Deallocating ANY valid in-bounds block `[s, s + sz)` disjoint from existing free blocks
    preserves `HeapInv` (sorted, positive sizes, maximally coalesced, in-bounds)! -/
theorem coalesceInsert_preserves_HeapInv
    (heapStart heapEnd s sz : Nat) (blocks : List FreeBlock)
    (hinv : HeapInv heapStart heapEnd blocks)
    (hs_lo : heapStart ≤ s) (hsz : sz > 0) (hs_hi : s + sz ≤ heapEnd)
    (hdisj : DisjointFromList s sz blocks) :
    HeapInv heapStart heapEnd (coalesceInsert s sz blocks) :=
  ⟨hinv.1, coalesceInsert_preserves_FreeListFrom heapStart heapEnd s sz blocks
    hinv.2 hs_lo hsz hs_hi hdisj⟩

/-- **Unbounded `coalesceInsert` Exact Byte Conservation Theorem (`∀ blocks : List FreeBlock`)**:
    Across all 4 coalescing cases, total free bytes increase by exactly `sz`! -/
theorem coalesceInsert_conserves_bytes (s sz : Nat) (blocks : List FreeBlock) :
    totalFreeBytes (coalesceInsert s sz blocks) = totalFreeBytes blocks + sz := by
  induction blocks with
  | nil =>
    simp only [coalesceInsert, totalFreeBytes]
    omega
  | cons b rest ih =>
    unfold coalesceInsert
    by_cases hlt : s + sz < b.start
    · rw [ite_pos hlt]; simp only [totalFreeBytes]; omega
    · rw [ite_neg hlt]
      by_cases heq_fwd : s + sz = b.start
      · rw [ite_pos heq_fwd]; simp only [totalFreeBytes]; omega
      · rw [ite_neg heq_fwd]
        by_cases heq_bwd : b.start + b.size = s
        · rw [ite_pos heq_bwd]
          cases rest with
          | nil => simp only [totalFreeBytes]; omega
          | cons next tail =>
            dsimp only []
            by_cases heq_3way : s + sz = next.start
            · rw [ite_pos heq_3way]; simp only [totalFreeBytes]; omega
            · rw [ite_neg heq_3way]; simp only [totalFreeBytes]; omega
        · rw [ite_neg heq_bwd]
          simp only [totalFreeBytes, ih]
          omega

/-- **Unbounded `coalesceInsert` Exact Point-Set Free-Space Union Theorem**:
    For every byte address `addr`, `addr` is free after `coalesceInsert` iff `addr ∈ [s, s + sz)`
    or `addr` was already free in `blocks`! -/
theorem coalesceInsert_addr_iff
    (minStart heapEnd s sz : Nat) (blocks : List FreeBlock)
    (hfl : FreeListFrom minStart heapEnd blocks)
    (hsz : sz > 0) (hdisj : DisjointFromList s sz blocks) (addr : Nat) :
    addrInFreeList addr (coalesceInsert s sz blocks) ↔
      (s ≤ addr ∧ addr < s + sz) ∨ addrInFreeList addr blocks := by
  induction blocks generalizing minStart with
  | nil =>
    simp [coalesceInsert, addrInFreeList]
  | cons b rest ih =>
    rcases hfl with ⟨_, hb_pos, _, hrest⟩
    rcases hdisj with ⟨hb_disj, hrest_disj⟩
    unfold coalesceInsert
    by_cases hlt : s + sz < b.start
    · rw [ite_pos hlt]
      simp only [addrInFreeList]
    · rw [ite_neg hlt]
      by_cases heq_fwd : s + sz = b.start
      · rw [ite_pos heq_fwd]
        simp only [addrInFreeList]
        constructor
        · intro h
          rcases h with hmerged | htl
          · by_cases h1 : addr < s + sz
            · exact Or.inl ⟨hmerged.1, h1⟩
            · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
          · exact Or.inr (Or.inr htl)
        · intro h
          rcases h with hnew | (hb_in | htl)
          · exact Or.inl ⟨hnew.1, by omega⟩
          · exact Or.inl ⟨by omega, by omega⟩
          · exact Or.inr htl
      · rw [ite_neg heq_fwd]
        by_cases heq_bwd : b.start + b.size = s
        · rw [ite_pos heq_bwd]
          cases rest with
          | nil =>
            simp only [addrInFreeList, or_false]
            constructor
            · intro h
              by_cases h1 : addr < b.start + b.size
              · exact Or.inr ⟨h.1, h1⟩
              · exact Or.inl ⟨by omega, by omega⟩
            · intro h
              rcases h with hnew | hb_in <;> omega
          | cons next tail =>
            dsimp only []
            rcases hrest with ⟨hn_min, hn_pos, _, _⟩
            rcases hrest_disj with ⟨hn_disj, _⟩
            by_cases heq_3way : s + sz = next.start
            · rw [ite_pos heq_3way]
              simp only [addrInFreeList]
              constructor
              · intro h
                rcases h with h3 | htl
                · by_cases h1 : addr < b.start + b.size
                  · exact Or.inr (Or.inl ⟨h3.1, h1⟩)
                  · by_cases h2 : addr < s + sz
                    · exact Or.inl ⟨by omega, h2⟩
                    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))
                · exact Or.inr (Or.inr (Or.inr htl))
              · intro h
                rcases h with hnew | (hb_in | (hn_in | htl))
                · exact Or.inl ⟨by omega, by omega⟩
                · exact Or.inl ⟨hb_in.1, by omega⟩
                · exact Or.inl ⟨by omega, by omega⟩
                · exact Or.inr htl
            · rw [ite_neg heq_3way]
              simp only [addrInFreeList]
              constructor
              · intro h
                rcases h with h2 | (hn_in | htl)
                · by_cases h1 : addr < b.start + b.size
                  · exact Or.inr (Or.inl ⟨h2.1, h1⟩)
                  · exact Or.inl ⟨by omega, by omega⟩
                · exact Or.inr (Or.inr (Or.inl hn_in))
                · exact Or.inr (Or.inr (Or.inr htl))
              · intro h
                rcases h with hnew | (hb_in | (hn_in | htl))
                · exact Or.inl ⟨by omega, by omega⟩
                · exact Or.inl ⟨hb_in.1, by omega⟩
                · exact Or.inr (Or.inl hn_in)
                · exact Or.inr (Or.inr htl)
        · rw [ite_neg heq_bwd]
          simp only [addrInFreeList]
          rw [ih (b.start + b.size + 1) hrest hrest_disj]
          constructor
          · intro h
            rcases h with hb_in | (hnew | htl)
            · exact Or.inr (Or.inl hb_in)
            · exact Or.inl hnew
            · exact Or.inr (Or.inr htl)
          · intro h
            rcases h with hnew | (hb_in | htl)
            · exact Or.inr (Or.inl hnew)
            · exact Or.inl hb_in
            · exact Or.inr (Or.inr htl)

/-! ## 3. `allocFromList` (`FreeListHeap::alloc`) — Alignment Padding + Prefix/Suffix Splitting -/

/-- Allocation record returned by `allocFromList`, tracking both the raw physical block
    `[blockStart, blockStart + blockSize)` stored in `AllocHeader` and the aligned `[userAddr, userAddr + userSize)`. -/
structure AllocRecord where
  blockStart : Nat
  blockSize  : Nat
  hdrAddr    : Nat
  userAddr   : Nat
  userSize   : Nat
  deriving DecidableEq, Repr

/-- First-fit aligned allocator with header reservation and prefix/suffix free-block splitting
    matching `dos16/src/heap.rs` `FreeListHeap::alloc`. -/
def allocFromList (reqSize reqAlign hdrSize minBlock : Nat) :
    List FreeBlock → Option (AllocRecord × List FreeBlock)
  | [] => none
  | b :: rest =>
    let effAlign := if reqAlign = 0 then 1 else reqAlign
    let userAddr := alignUp (b.start + hdrSize) effAlign
    let hdrAddr := userAddr - hdrSize
    let prefixLen := hdrAddr - b.start
    let hasPrefix := decide (prefixLen ≥ minBlock ∧ prefixLen > 0)
    let allocStart := if hasPrefix then hdrAddr else b.start
    let rawEnd := userAddr + reqSize
    let minEnd := if rawEnd - allocStart < minBlock then allocStart + minBlock else rawEnd
    if minEnd ≤ b.start + b.size then
      let suffixLen := (b.start + b.size) - minEnd
      let hasSuffix := decide (suffixLen ≥ minBlock ∧ suffixLen > 0)
      let allocEnd := if hasSuffix then minEnd else b.start + b.size
      let remBlocks : List FreeBlock :=
        match hasPrefix, hasSuffix with
        | true,  true  =>
          { start := b.start, size := prefixLen } ::
          { start := allocEnd, size := suffixLen } :: rest
        | true,  false =>
          { start := b.start, size := prefixLen } :: rest
        | false, true  =>
          { start := allocEnd, size := suffixLen } :: rest
        | false, false =>
          rest
      let out : AllocRecord :=
        { blockStart := allocStart
          blockSize  := allocEnd - allocStart
          hdrAddr    := hdrAddr
          userAddr   := userAddr
          userSize   := reqSize }
      some (out, remBlocks)
    else
      match allocFromList reqSize reqAlign hdrSize minBlock rest with
      | none => none
      | some (out, rest') => some (out, b :: rest')

private theorem disjoint_of_all_ge {s sz minStart heapEnd : Nat} {blocks : List FreeBlock}
    (hfl : FreeListFrom minStart heapEnd blocks) (hle : s + sz ≤ minStart) :
    DisjointFromList s sz blocks := by
  induction blocks generalizing minStart with
  | nil => trivial
  | cons b bs ih =>
    rcases hfl with ⟨hmin, _, _, htail⟩
    exact ⟨Or.inl (by omega), ih htail (by omega)⟩

private theorem allocFromList_core_sound
    (minStart heapEnd reqSize reqAlign hdrSize minBlock : Nat)
    (blocks : List FreeBlock)
    (hfl : FreeListFrom minStart heapEnd blocks)
    (hreq_pos : reqSize > 0) (halign_pos : reqAlign > 0) :
    match allocFromList reqSize reqAlign hdrSize minBlock blocks with
    | none => True
    | some (out, blocks') =>
      FreeListFrom minStart heapEnd blocks' ∧
      minStart ≤ out.blockStart ∧
      out.blockSize > 0 ∧
      out.blockStart ≤ out.hdrAddr ∧
      out.hdrAddr + hdrSize = out.userAddr ∧
      out.userAddr % reqAlign = 0 ∧
      out.userSize = reqSize ∧
      out.userAddr + reqSize ≤ out.blockStart + out.blockSize ∧
      out.blockStart + out.blockSize ≤ heapEnd ∧
      DisjointFromList out.blockStart out.blockSize blocks' ∧
      totalFreeBytes blocks' + out.blockSize = totalFreeBytes blocks := by
  induction blocks generalizing minStart with
  | nil =>
    simp [allocFromList]
  | cons b rest ih =>
    rcases hfl with ⟨hb_min, hb_pos, hb_end, hrest⟩
    unfold allocFromList
    have ha0 : ¬ (reqAlign = 0) := by omega
    rw [ite_neg ha0]
    dsimp only []
    have huser_ge : b.start + hdrSize ≤ alignUp (b.start + hdrSize) reqAlign :=
      alignUp_ge (b.start + hdrSize) reqAlign
    have huser_mod : (alignUp (b.start + hdrSize) reqAlign) % reqAlign = 0 :=
      alignUp_mod (b.start + hdrSize) reqAlign halign_pos
    generalize hu : alignUp (b.start + hdrSize) reqAlign = userAddr at huser_ge huser_mod ⊢
    cases hpre : decide (userAddr - hdrSize - b.start ≥ minBlock ∧ userAddr - hdrSize - b.start > 0)
    · -- `hasPrefix = false`: `allocStart = b.start`
      simp only [Bool.false_eq_true, ite_false]
      generalize hm : (if userAddr + reqSize - b.start < minBlock then b.start + minBlock else userAddr + reqSize) = minEnd
      have hminEnd_ge : userAddr + reqSize ≤ minEnd := by
        rw [← hm]
        by_cases hlt : userAddr + reqSize - b.start < minBlock
        · rw [ite_pos hlt]; omega
        · rw [ite_neg hlt]; exact Nat.le_refl _
      by_cases hfits : minEnd ≤ b.start + b.size
      · rw [ite_pos hfits]
        dsimp only []
        cases hsuf : decide (b.start + b.size - minEnd ≥ minBlock ∧ b.start + b.size - minEnd > 0)
        · simp only [Bool.false_eq_true, ite_false]
          have hrest_min : FreeListFrom minStart heapEnd rest :=
            FreeListFrom.mono_minStart (by omega) hrest
          refine ⟨hrest_min, hb_min, by omega, by omega, by omega, huser_mod, trivial,
                  by omega, by omega, disjoint_of_all_ge hrest (by omega), ?_⟩
          simp only [totalFreeBytes]; omega
        · have hsuf_prop : b.start + b.size - minEnd ≥ minBlock ∧ b.start + b.size - minEnd > 0 :=
            of_decide_eq_true hsuf
          simp only [ite_true]
          have hsuf_end : minEnd + (b.start + b.size - minEnd) + 1 = b.start + b.size + 1 := by omega
          have hfl' : FreeListFrom minStart heapEnd
              ({ start := minEnd, size := b.start + b.size - minEnd } :: rest) := by
            simp only [FreeListFrom]
            refine ⟨by omega, hsuf_prop.2, by omega, ?_⟩
            rw [hsuf_end]; exact hrest
          refine ⟨hfl', hb_min, by omega, by omega, by omega, huser_mod, trivial,
                  by omega, by omega, ?_, ?_⟩
          · simp only [DisjointFromList]
            exact ⟨Or.inl (by omega), disjoint_of_all_ge hrest (by omega)⟩
          · simp only [totalFreeBytes]; omega
      · rw [ite_neg hfits]
        have hrec := ih (b.start + b.size + 1) hrest
        cases halloc : allocFromList reqSize reqAlign hdrSize minBlock rest with
        | none => trivial
        | some pair =>
          rcases pair with ⟨out, rest'⟩
          rw [halloc] at hrec
          rcases hrec with ⟨hfl_r, hmin_r, hsz_r, hhdr_lo, hhdr_eq, hmod_r, husz_r,
                            hpay_hi, hend_r, hdisj_r, hbytes_r⟩
          dsimp only []
          simp only [FreeListFrom, DisjointFromList, totalFreeBytes]
          exact ⟨⟨hb_min, hb_pos, hb_end, hfl_r⟩, by omega, hsz_r, hhdr_lo, hhdr_eq,
                 hmod_r, husz_r, hpay_hi, hend_r, ⟨Or.inr (by omega), hdisj_r⟩, by omega⟩
    · -- `hasPrefix = true`: `allocStart = userAddr - hdrSize`
      have hpre_prop : userAddr - hdrSize - b.start ≥ minBlock ∧ userAddr - hdrSize - b.start > 0 :=
        of_decide_eq_true hpre
      simp only [ite_true]
      generalize hm : (if userAddr + reqSize - (userAddr - hdrSize) < minBlock
                       then (userAddr - hdrSize) + minBlock else userAddr + reqSize) = minEnd
      have hminEnd_ge : userAddr + reqSize ≤ minEnd := by
        rw [← hm]
        by_cases hlt : userAddr + reqSize - (userAddr - hdrSize) < minBlock
        · rw [ite_pos hlt]; omega
        · rw [ite_neg hlt]; exact Nat.le_refl _
      by_cases hfits : minEnd ≤ b.start + b.size
      · rw [ite_pos hfits]
        dsimp only []
        cases hsuf : decide (b.start + b.size - minEnd ≥ minBlock ∧ b.start + b.size - minEnd > 0)
        · simp only [Bool.false_eq_true, ite_false]
          have hfl' : FreeListFrom minStart heapEnd
              ({ start := b.start, size := userAddr - hdrSize - b.start } :: rest) := by
            simp only [FreeListFrom]
            refine ⟨hb_min, hpre_prop.2, by omega, ?_⟩
            exact FreeListFrom.mono_minStart (by omega) hrest
          refine ⟨hfl', by omega, by omega, Nat.le_refl _, by omega, huser_mod, trivial,
                  by omega, by omega, ?_, ?_⟩
          · simp only [DisjointFromList]
            exact ⟨Or.inr (by omega), disjoint_of_all_ge hrest (by omega)⟩
          · simp only [totalFreeBytes]; omega
        · have hsuf_prop : b.start + b.size - minEnd ≥ minBlock ∧ b.start + b.size - minEnd > 0 :=
            of_decide_eq_true hsuf
          simp only [ite_true]
          have hsuf_end : minEnd + (b.start + b.size - minEnd) + 1 = b.start + b.size + 1 := by omega
          have hfl' : FreeListFrom minStart heapEnd
              ({ start := b.start, size := userAddr - hdrSize - b.start } ::
               { start := minEnd, size := b.start + b.size - minEnd } :: rest) := by
            simp only [FreeListFrom]
            refine ⟨hb_min, hpre_prop.2, by omega, by omega, hsuf_prop.2, by omega, ?_⟩
            rw [hsuf_end]; exact hrest
          refine ⟨hfl', by omega, by omega, Nat.le_refl _, by omega, huser_mod, trivial,
                  by omega, by omega, ?_, ?_⟩
          · simp only [DisjointFromList]
            exact ⟨Or.inr (by omega), Or.inl (by omega), disjoint_of_all_ge hrest (by omega)⟩
          · simp only [totalFreeBytes]; omega
      · rw [ite_neg hfits]
        have hrec := ih (b.start + b.size + 1) hrest
        cases halloc : allocFromList reqSize reqAlign hdrSize minBlock rest with
        | none => trivial
        | some pair =>
          rcases pair with ⟨out, rest'⟩
          rw [halloc] at hrec
          rcases hrec with ⟨hfl_r, hmin_r, hsz_r, hhdr_lo, hhdr_eq, hmod_r, husz_r,
                            hpay_hi, hend_r, hdisj_r, hbytes_r⟩
          dsimp only []
          simp only [FreeListFrom, DisjointFromList, totalFreeBytes]
          exact ⟨⟨hb_min, hb_pos, hb_end, hfl_r⟩, by omega, hsz_r, hhdr_lo, hhdr_eq,
                 hmod_r, husz_r, hpay_hi, hend_r, ⟨Or.inr (by omega), hdisj_r⟩, by omega⟩

/-- **Main Unbounded `allocFromList` Soundness Theorem (`∀ blocks : List FreeBlock`)**:
    Whenever `allocFromList` returns `some (out, blocks')` from a `HeapInv` free list:
    1. `HeapInv heapStart heapEnd blocks'` is preserved,
    2. `out.userAddr % reqAlign = 0` (exact requested alignment) and `out.hdrAddr + hdrSize = out.userAddr`,
    3. `heapStart ≤ out.blockStart ≤ out.hdrAddr ≤ out.userAddr` and
       `out.userAddr + reqSize ≤ out.blockStart + out.blockSize ≤ heapEnd`,
    4. `[out.blockStart, out.blockStart + out.blockSize)` is strictly disjoint from all remaining free blocks,
    5. `totalFreeBytes blocks' + out.blockSize = totalFreeBytes blocks` (exact byte conservation)! -/
theorem allocFromList_sound
    (heapStart heapEnd reqSize reqAlign hdrSize minBlock : Nat)
    (blocks : List FreeBlock)
    (hinv : HeapInv heapStart heapEnd blocks)
    (hreq_pos : reqSize > 0) (halign_pos : reqAlign > 0)
    (out : AllocRecord) (blocks' : List FreeBlock)
    (hres : allocFromList reqSize reqAlign hdrSize minBlock blocks = some (out, blocks')) :
    HeapInv heapStart heapEnd blocks' ∧
    heapStart ≤ out.blockStart ∧
    out.blockSize > 0 ∧
    out.blockStart ≤ out.hdrAddr ∧
    out.hdrAddr + hdrSize = out.userAddr ∧
    out.userAddr % reqAlign = 0 ∧
    out.userSize = reqSize ∧
    out.userAddr + reqSize ≤ out.blockStart + out.blockSize ∧
    out.blockStart + out.blockSize ≤ heapEnd ∧
    DisjointFromList out.blockStart out.blockSize blocks' ∧
    totalFreeBytes blocks' + out.blockSize = totalFreeBytes blocks := by
  have hcore := allocFromList_core_sound heapStart heapEnd reqSize reqAlign hdrSize minBlock
    blocks hinv.2 hreq_pos halign_pos
  rw [hres] at hcore
  rcases hcore with ⟨hfl', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
  exact ⟨⟨hinv.1, hfl'⟩, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- **Alloc-Then-Dealloc Round-Trip Theorem**:
    Allocating `out` via `allocFromList` and subsequently freeing `(out.blockStart, out.blockSize)`
    via `coalesceInsert` preserves `HeapInv` and restores the exact original `totalFreeBytes`! -/
theorem alloc_then_dealloc_roundtrip
    (heapStart heapEnd reqSize reqAlign hdrSize minBlock : Nat)
    (blocks : List FreeBlock)
    (hinv : HeapInv heapStart heapEnd blocks)
    (hreq_pos : reqSize > 0) (halign_pos : reqAlign > 0)
    (out : AllocRecord) (blocks' : List FreeBlock)
    (hres : allocFromList reqSize reqAlign hdrSize minBlock blocks = some (out, blocks')) :
    let restored := coalesceInsert out.blockStart out.blockSize blocks'
    HeapInv heapStart heapEnd restored ∧
    totalFreeBytes restored = totalFreeBytes blocks := by
  rcases allocFromList_sound heapStart heapEnd reqSize reqAlign hdrSize minBlock
    blocks hinv hreq_pos halign_pos out blocks' hres
    with ⟨hinv', hlo, hsz, _, _, _, _, _, hhi, hdisj, hbytes⟩
  refine ⟨coalesceInsert_preserves_HeapInv heapStart heapEnd out.blockStart out.blockSize
            blocks' hinv' hlo hsz hhi hdisj, ?_⟩
  rw [coalesceInsert_conserves_bytes, hbytes]

end Rust16Formal.FreeListHeap
