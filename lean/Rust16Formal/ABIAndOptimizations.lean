import Rust16Formal.LinkerAndOMF

/-!
# ABI Frame Layout, DST/Wide-Pointer Semantics & Compiler Optimization Proofs for `rust16`

Mechanizes `backend/src/layout.rs`, `backend/src/lib.rs`, `backend/src/mir.rs`,
`backend/src/opt.rs`, `backend/src/peephole.rs`, and `backend/src/inline_asm.rs`:
1. **Stack Frame & Dynamic Over-Alignment Soundness (`layout.rs`, `A2`)**:
   For any `align = 2^m` (`m ≥ 1`), any 2-byte-aligned slot base `lo` (`lo % 2 = 0`, derived from
   `bp % 2 = 0` and even word offsets), and any payload `size`, proves `(alignUp lo align) % align = 0`
   AND `[alignUp lo align, alignUp lo align + size) ⊆ [lo, lo + size + align - 2)` (tight bound)
   AND `⊆ [lo, lo + layoutSlotBytes size align)` (exact `layout.rs` word-padded allocation formula),
   guaranteeing zero overlap with neighboring BP locals, scratch slots, or return/arg slots!
2. **Wide-Pointer Lexicographical Order (`A1`)**:
   Strict total order on `(data_ptr, meta)` pairs and equivalence to packed 32-bit unsigned comparison.
3. **Custom DST `size_of_val` Two-Stage Alignment (`A3`)**:
   `alignUp (alignUp headSize tailAlign + tailSize) (max headAlign tailAlign)` contains both head and
   aligned tail without overlap and is divisible by both `headAlign` and `tailAlign`.
4. **FNV-1a Dual-Hash Symbol Shortener Determinism & Length Bound (`lib.rs`)**:
   Shortened symbol length is always `≤ 100 < 127 < 255`.
5. **SCCP Lattice Monotonicity & NaN-Safe Float Exclusion (`opt.rs`)**.
6. **Peephole Sequential Composition & Relocation-Shift Byte-Preservation (`peephole.rs`)**.
7. **Inline-Asm Physical Register Allocator Non-Aliasing & ModRM Injectivity (`inline_asm.rs`)**.
-/

namespace Rust16Formal.ABIAndOptimizations

open Rust16Formal.LinkerAndOMF (alignUp alignUp_ge alignUp_lt_add alignUp_mod)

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

/-! ## Exact Constants from `backend/src/` -/

def SHORT_SYMBOL_MAX_LEN : Nat := 100
def LEGACY_OMF_SYMBOL_LIMIT : Nat := 127
def EXTENDED_OMF_SYMBOL_LIMIT : Nat := 255
def SHORT_SYMBOL_PREFIX_CAP : Nat := 60
def SHORT_SYMBOL_HASH_SUFFIX_LEN : Nat := 33

def FNV1A_OFFSET_BASIS : UInt64 := 0xcbf29ce484222325
def FNV1A_ALT_BASIS : UInt64 := 0x84222325cbf29ce4
def FNV1A_PRIME : UInt64 := 0x100000001b3

def MAX_DOS_STACK_FRAME : Nat := 48000
def INLINE_ASM_SAVE_BYTES : Nat := 26
def FAR_CALL_ARG_BASE_BP : Nat := 6
def FAR_CALL_SRET_ARG_BASE_BP : Nat := 8

/-! ## 1. Stack Frame & Dynamic Over-Alignment Soundness (`backend/src/layout.rs`, `A2`) -/

theorem pow2_even_of_pos (m : Nat) (hm : m ≥ 1) : (2 ^ m) % 2 = 0 ∧ 2 ^ m ≥ 2 := by
  cases m with
  | zero => omega
  | succ k =>
    rw [Nat.pow_succ]
    have hk : 2 ^ k ≥ 1 := Nat.two_pow_pos k
    exact ⟨Nat.mul_mod_left (2 ^ k) 2, by omega⟩

/-- **Tight Over-Aligned Stack Slot Containment Theorem (`∀ m ≥ 1, bp % 2 = 0`)**:
    For ANY power-of-two alignment `align = 2^m` (`m ≥ 1`), ANY 2-byte-aligned slot base `lo`
    (`lo % 2 = 0`, e.g. `lo = bp - 2 * frameWords` when `bp % 2 = 0`), and ANY `size : Nat`,
    the runtime aligned address `addr = alignUp lo (2^m)` satisfies:
    1. `addr % (2^m) = 0` (exact requested alignment), and
    2. `lo ≤ addr ∧ addr + size ≤ lo + size + (2^m - 2)`
       (i.e. `[addr, addr + size) ⊆ [lo, lo + size + align - 2)` — never spilling past `align - 2` padding)! -/
theorem overAlignedSlot_tight_sound (lo size m : Nat)
    (hm : m ≥ 1) (hlo_even : lo % 2 = 0) :
    let align := 2 ^ m
    let addr := alignUp lo align
    addr % align = 0 ∧
    lo ≤ addr ∧
    addr + size ≤ lo + size + (align - 2) := by
  dsimp only []
  rcases pow2_even_of_pos m hm with ⟨halign_even, halign_ge2⟩
  have halign_pos : 2 ^ m > 0 := Nat.two_pow_pos m
  refine ⟨alignUp_mod lo (2 ^ m) halign_pos, alignUp_ge lo (2 ^ m), ?_⟩
  unfold alignUp
  have hne0 : 2 ^ m ≠ 0 := by omega
  rw [ite_neg hne0]
  dsimp only []
  by_cases hrem0 : lo % (2 ^ m) = 0
  · rw [ite_pos hrem0]; omega
  · rw [ite_neg hrem0]
    -- Since both `lo` and `2^m` are even, `lo % (2^m)` is even; being non-zero, `lo % (2^m) ≥ 2`!
    have hdiv : (2 ^ m) * (lo / (2 ^ m)) + lo % (2 ^ m) = lo := Nat.div_add_mod lo (2 ^ m)
    have hq_even : ((2 ^ m) * (lo / (2 ^ m))) % 2 = 0 := by
      cases m with
      | zero => omega
      | succ k =>
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
        exact Nat.mul_mod_right 2 _
    have hrem_even : (lo % (2 ^ m)) % 2 = 0 := by omega
    have hrem_ge2 : lo % (2 ^ m) ≥ 2 := by omega
    omega

/-- Exact slot-allocation byte formula from `backend/src/layout.rs` lines 327-329:
    `extra = if align > 2 then align - 1 else 0; words = (size + extra + 1) / 2; words * 2`. -/
def layoutSlotBytes (size align : Nat) : Nat :=
  let extra := if align > 2 then align - 1 else 0
  ((size + extra + 1) / 2) * 2

/-- **`layout.rs` Exact Slot Formula Non-Overlap Theorem**:
    For ALL `m ≥ 1` (`align = 2^m`), ALL even `lo` (`lo % 2 = 0`), and ALL `size : Nat`,
    `layoutSlotBytes size (2^m)` is an even multiple of 2 bytes and strictly contains
    `[alignUp lo (2^m), alignUp lo (2^m) + size)`! -/
theorem layoutSlotBytes_contains_aligned_local (lo size m : Nat)
    (hm : m ≥ 1) (hlo_even : lo % 2 = 0) :
    let align := 2 ^ m
    let addr := alignUp lo align
    let allocBytes := layoutSlotBytes size align
    allocBytes % 2 = 0 ∧
    addr % align = 0 ∧
    lo ≤ addr ∧
    addr + size ≤ lo + allocBytes := by
  dsimp only []
  rcases overAlignedSlot_tight_sound lo size m hm hlo_even with ⟨hmod, hge, htight⟩
  unfold layoutSlotBytes
  dsimp only []
  rcases pow2_even_of_pos m hm with ⟨_, halign_ge2⟩
  by_cases hgt2 : 2 ^ m > 2
  · rw [ite_pos hgt2]
    refine ⟨Nat.mul_mod_left _ 2, hmod, hge, ?_⟩
    omega
  · rw [ite_neg hgt2]
    have heq2 : 2 ^ m = 2 := by omega
    rw [heq2] at hmod hge htight ⊢
    refine ⟨Nat.mul_mod_left _ 2, hmod, hge, ?_⟩
    omega

/-! ## 2. Wide-Pointer Lexicographical Order (`A1`) -/

/-- A 32-bit wide pointer on 16-bit real-mode DOS (`(data_ptr, metadata)`). -/
structure WidePtr16 where
  ptr      : BitVec 16
  metadata : BitVec 16
  deriving DecidableEq, Repr

/-- Lexicographical comparison: primary `ptr`, tie-broken by `metadata`. -/
def widePtrLt (a b : WidePtr16) : Prop :=
  a.ptr.toNat < b.ptr.toNat ∨ (a.ptr = b.ptr ∧ a.metadata.toNat < b.metadata.toNat)

/-- Pack `(ptr, metadata)` into a 32-bit unsigned integer with `ptr` in the high 16 bits. -/
def packWidePtr32 (w : WidePtr16) : BitVec 32 :=
  ((w.ptr.zeroExtend 32) <<< 16) ||| (w.metadata.zeroExtend 32)

theorem widePtrLt_irrefl (a : WidePtr16) : ¬ widePtrLt a a := by
  unfold widePtrLt
  intro h
  rcases h with h1 | ⟨_, h2⟩ <;> omega

theorem widePtrLt_trans {a b c : WidePtr16}
    (hab : widePtrLt a b) (hbc : widePtrLt b c) : widePtrLt a c := by
  unfold widePtrLt at *
  rcases hab with h1 | ⟨heq1, h2⟩ <;> rcases hbc with h3 | ⟨heq2, h4⟩
  · exact Or.inl (by omega)
  · rw [← heq2]; exact Or.inl h1
  · rw [heq1]; exact Or.inl h3
  · exact Or.inr ⟨Eq.trans heq1 heq2, by omega⟩

theorem widePtrLt_trichotomy (a b : WidePtr16) :
    widePtrLt a b ∨ a = b ∨ widePtrLt b a := by
  unfold widePtrLt
  by_cases hp : a.ptr.toNat < b.ptr.toNat
  · exact Or.inl (Or.inl hp)
  · by_cases hp2 : b.ptr.toNat < a.ptr.toNat
    · exact Or.inr (Or.inr (Or.inl hp2))
    · have hpeq : a.ptr = b.ptr := BitVec.eq_of_toNat_eq (by omega)
      by_cases hm : a.metadata.toNat < b.metadata.toNat
      · exact Or.inl (Or.inr ⟨hpeq, hm⟩)
      · by_cases hm2 : b.metadata.toNat < a.metadata.toNat
        · exact Or.inr (Or.inr (Or.inr ⟨hpeq.symm, hm2⟩))
        · have hmeq : a.metadata = b.metadata := BitVec.eq_of_toNat_eq (by omega)
          cases a; cases b
          simp only at hpeq hmeq
          subst hpeq; subst hmeq
          exact Or.inr (Or.inl rfl)

theorem widePtrLt_iff_packed32 (a b : WidePtr16) :
    widePtrLt a b ↔ (packWidePtr32 a).toNat < (packWidePtr32 b).toNat := by
  have hpack : ∀ w : WidePtr16, (packWidePtr32 w).toNat = w.ptr.toNat * 65536 + w.metadata.toNat := by
    intro w
    unfold packWidePtr32
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth]
    have hp_lt : w.ptr.toNat < 65536 := w.ptr.isLt
    have hm_lt : w.metadata.toNat < 65536 := w.metadata.isLt
    have hm_pow : w.metadata.toNat % (2 ^ 32) < 2 ^ 16 := by
      have h232 : (2 : Nat) ^ 32 = 4294967296 := by decide
      have h216 : (2 : Nat) ^ 16 = 65536 := by decide
      rw [h232, h216]; omega
    have hshift_mod : ((w.ptr.toNat % (2 ^ 32)) <<< 16) % (2 ^ 32) = w.ptr.toNat <<< 16 := by
      rw [Nat.shiftLeft_eq]
      have h232 : (2 : Nat) ^ 32 = 4294967296 := by decide
      have h216 : (2 : Nat) ^ 16 = 65536 := by decide
      rw [h232, h216]; omega
    rw [hshift_mod, ← Nat.shiftLeft_add_eq_or_of_lt hm_pow, Nat.shiftLeft_eq]
    have h232 : (2 : Nat) ^ 32 = 4294967296 := by decide
    have h216 : (2 : Nat) ^ 16 = 65536 := by decide
    rw [h232, h216]
    omega
  rw [hpack a, hpack b]
  unfold widePtrLt
  have ha_m : a.metadata.toNat < 65536 := a.metadata.isLt
  have hb_m : b.metadata.toNat < 65536 := b.metadata.isLt
  constructor
  · intro h
    rcases h with hp | ⟨hpeq, hm⟩
    · omega
    · rw [hpeq]; omega
  · intro h
    by_cases hp : a.ptr.toNat < b.ptr.toNat
    · exact Or.inl hp
    · have hpeq_nat : a.ptr.toNat = b.ptr.toNat := by omega
      exact Or.inr ⟨BitVec.eq_of_toNat_eq hpeq_nat, by omega⟩

/-! ## 3. Custom DST `size_of_val` Two-Stage Alignment (`A3`) -/

/-- Two-stage custom DST `size_of_val` computation (`backend/src/mir.rs`):
    `tailOffset = alignUp headSize tailAlign`,
    `total = alignUp (tailOffset + tailElemSize * tailLen) (max headAlign tailAlign)`. -/
def dstTailOffset (headSize tailAlign : Nat) : Nat :=
  alignUp headSize tailAlign

def dstSizeOfVal (headSize headAlign tailElemSize tailLen tailAlign : Nat) : Nat :=
  let tailOff := dstTailOffset headSize tailAlign
  alignUp (tailOff + tailElemSize * tailLen) (Nat.max headAlign tailAlign)

private theorem pow2_dvd_pow2_of_le (a b : Nat) (hab : a ≤ b) :
    (2 ^ b) % (2 ^ a) = 0 := by
  have hsplit : b = a + (b - a) := by omega
  rw [hsplit, Nat.pow_add, Nat.mul_mod_right]

private theorem mod_pow2_of_mod_max (x kh kt : Nat)
    (hmod : x % (Nat.max (2 ^ kh) (2 ^ kt)) = 0) :
    x % (2 ^ kh) = 0 ∧ x % (2 ^ kt) = 0 := by
  by_cases hle : kh ≤ kt
  · have hpow_le : 2 ^ kh ≤ 2 ^ kt := Nat.pow_le_pow_right (by decide) hle
    have hmax : Nat.max (2 ^ kh) (2 ^ kt) = 2 ^ kt := Nat.max_eq_right hpow_le
    rw [hmax] at hmod
    refine ⟨?_, hmod⟩
    have hdiv : (2 ^ kt) * (x / (2 ^ kt)) + x % (2 ^ kt) = x := Nat.div_add_mod x (2 ^ kt)
    rw [hmod, Nat.add_zero] at hdiv
    have hsplit : kt = kh + (kt - kh) := by omega
    rw [← hdiv, hsplit, Nat.pow_add, Nat.mul_assoc, Nat.mul_mod_right]
  · have hle2 : kt ≤ kh := by omega
    have hpow_le : 2 ^ kt ≤ 2 ^ kh := Nat.pow_le_pow_right (by decide) hle2
    have hmax : Nat.max (2 ^ kh) (2 ^ kt) = 2 ^ kh := Nat.max_eq_left hpow_le
    rw [hmax] at hmod
    refine ⟨hmod, ?_⟩
    have hdiv : (2 ^ kh) * (x / (2 ^ kh)) + x % (2 ^ kh) = x := Nat.div_add_mod x (2 ^ kh)
    rw [hmod, Nat.add_zero] at hdiv
    have hsplit : kh = kt + (kh - kt) := by omega
    rw [← hdiv, hsplit, Nat.pow_add, Nat.mul_assoc, Nat.mul_mod_right]

/-- **Custom DST `size_of_val` Two-Stage Alignment Soundness Theorem (`A3`)**:
    For ANY struct with sized header `(headSize, 2^kh)` and unsized slice tail `(tailElemSize, tailLen, 2^kt)`:
    1. `headSize ≤ tailOffset` (head `[0, headSize)` and tail `[tailOffset, ...)` never overlap),
    2. `tailOffset % 2^kt = 0` (tail starts at an exact `tailAlign`-aligned offset),
    3. `tailOffset + tailElemSize * tailLen ≤ totalSize` (total size covers both head and entire tail),
    4. `totalSize` is divisible by `max(headAlign, tailAlign)`, `headAlign`, AND `tailAlign`! -/
theorem dstSizeOfVal_sound (headSize kh tailElemSize tailLen kt : Nat) :
    let headAlign := 2 ^ kh
    let tailAlign := 2 ^ kt
    let tailOff := dstTailOffset headSize tailAlign
    let total := dstSizeOfVal headSize headAlign tailElemSize tailLen tailAlign
    headSize ≤ tailOff ∧
    tailOff % tailAlign = 0 ∧
    tailOff + tailElemSize * tailLen ≤ total ∧
    total % (Nat.max headAlign tailAlign) = 0 ∧
    total % headAlign = 0 ∧
    total % tailAlign = 0 := by
  dsimp only []
  unfold dstSizeOfVal dstTailOffset
  dsimp only []
  have hkt_pos : 2 ^ kt > 0 := Nat.two_pow_pos kt
  have hkh_pos : 2 ^ kh > 0 := Nat.two_pow_pos kh
  have hmax_pos : Nat.max (2 ^ kh) (2 ^ kt) > 0 := by
    have : 2 ^ kh ≤ Nat.max (2 ^ kh) (2 ^ kt) := Nat.le_max_left _ _
    omega
  have hmod_max := alignUp_mod (alignUp headSize (2 ^ kt) + tailElemSize * tailLen)
    (Nat.max (2 ^ kh) (2 ^ kt)) hmax_pos
  rcases mod_pow2_of_mod_max _ kh kt hmod_max with ⟨hmod_h, hmod_t⟩
  exact ⟨alignUp_ge headSize (2 ^ kt),
         alignUp_mod headSize (2 ^ kt) hkt_pos,
         alignUp_ge _ _,
         hmod_max, hmod_h, hmod_t⟩

/-! ## 4. FNV-1a Dual-Hash Symbol Shortener (`backend/src/lib.rs` `short_symbol`) -/

/-- Exact 64-bit FNV-1a forward hash (`0xcbf29ce484222325`, prime `0x100000001b3`). -/
def fnv1a64 (bytes : List UInt8) : UInt64 :=
  bytes.foldl (fun h b => (h ^^^ b.toUInt64) * FNV1A_PRIME) FNV1A_OFFSET_BASIS

/-- Exact 64-bit FNV-1a salted reverse hash (`0x84222325cbf29ce4`, prime `0x100000001b3`). -/
def fnv1a64RevSalted (bytes : List UInt8) : UInt64 :=
  bytes.reverse.foldl (fun h b => (h ^^^ b.toUInt64) * FNV1A_PRIME) FNV1A_ALT_BASIS

/-- Output byte length of `backend/src/lib.rs` `short_symbol` given input byte length `rawLen`
    and UTF-8 char-boundary prefix length `prefixEnd ≤ min 60 rawLen`:
    - If `rawLen ≤ 100`, kept verbatim (`rawLen`).
    - If `rawLen > 100`, formatted as `"{prefix}_{hash:016x}{hash2:016x}"` (`prefixEnd + 33` bytes). -/
def shortSymbolOutLen (rawLen prefixEnd : Nat) : Nat :=
  if rawLen ≤ SHORT_SYMBOL_MAX_LEN then rawLen
  else prefixEnd + SHORT_SYMBOL_HASH_SUFFIX_LEN

/-- **Symbol Shortener OMF Length Bound Theorem (`∀ rawLen : Nat`)**:
    Whenever `prefixEnd ≤ min 60 rawLen` (as enforced by `let mut prefix_end = 60.min(name.len())`
    decremented to a UTF-8 char boundary in `backend/src/lib.rs`), the shortened symbol length
    ALWAYS satisfies `len ≤ 100 < 127 < 255`, fitting both legacy 127-byte and extended 255-byte OMF! -/
theorem shortSymbolOutLen_bounded (rawLen prefixEnd : Nat)
    (hpre : prefixEnd ≤ SHORT_SYMBOL_PREFIX_CAP) :
    shortSymbolOutLen rawLen prefixEnd ≤ SHORT_SYMBOL_MAX_LEN ∧
    shortSymbolOutLen rawLen prefixEnd < LEGACY_OMF_SYMBOL_LIMIT ∧
    shortSymbolOutLen rawLen prefixEnd < EXTENDED_OMF_SYMBOL_LIMIT := by
  unfold shortSymbolOutLen SHORT_SYMBOL_MAX_LEN SHORT_SYMBOL_PREFIX_CAP
    SHORT_SYMBOL_HASH_SUFFIX_LEN LEGACY_OMF_SYMBOL_LIMIT EXTENDED_OMF_SYMBOL_LIMIT at *
  by_cases hle : rawLen ≤ 100
  · rw [ite_pos hle]; omega
  · rw [ite_neg hle]; omega

/-! ## 5. SCCP Constant-Propagation Lattice & NaN-Safe Float Exclusion (`backend/src/opt.rs`) -/

/-- Three-element flat constant-propagation lattice (`bot ⊑ constBits v ⊑ unknown`). -/
inductive SccpVal where
  | bot
  | constBits (bits : BitVec 128)
  | unknown
  deriving DecidableEq, Repr

/-- Information partial order `⊑` on `SccpVal`. -/
def SccpLe : SccpVal → SccpVal → Prop
  | .bot, _ => True
  | .constBits a, .constBits b => a = b
  | .constBits _, .unknown => True
  | .unknown, .unknown => True
  | _, _ => False

/-- Lattice join `⊔` merging dataflow facts at CFG merge points. -/
def sccpJoin : SccpVal → SccpVal → SccpVal
  | .bot, y => y
  | x, .bot => x
  | .constBits a, .constBits b => if a == b then .constBits a else .unknown
  | _, _ => .unknown

theorem SccpLe.refl (x : SccpVal) : SccpLe x x := by
  cases x <;> simp [SccpLe]

theorem SccpLe.trans {a b c : SccpVal} (hab : SccpLe a b) (hbc : SccpLe b c) :
    SccpLe a c := by
  cases a <;> cases b <;> cases c <;> simp only [SccpLe] at hab hbc ⊢ <;>
    first | trivial | exact Eq.trans hab hbc

theorem SccpLe.antisymm {a b : SccpVal} (hab : SccpLe a b) (hba : SccpLe b a) :
    a = b := by
  cases a <;> cases b <;> simp only [SccpLe] at hab hba
  · rfl
  · subst hab; rfl
  · rfl

/-- **SCCP Join Least-Upper-Bound (Semilattice) Theorem**:
    `sccpJoin` is an exact least upper bound w.r.t. `SccpLe`! -/
theorem sccpJoin_is_lub (a b c : SccpVal) :
    SccpLe a (sccpJoin a b) ∧
    SccpLe b (sccpJoin a b) ∧
    (SccpLe a c → SccpLe b c → SccpLe (sccpJoin a b) c) := by
  cases a <;> cases b
  · refine ⟨trivial, trivial, fun _ h => h⟩
  · refine ⟨trivial, SccpLe.refl _, fun _ h => h⟩
  · refine ⟨trivial, trivial, fun _ h => h⟩
  · refine ⟨SccpLe.refl _, trivial, fun h _ => h⟩
  · rename_i va vb
    simp only [sccpJoin]
    by_cases heq : va = vb
    · subst heq
      have hbeq : (va == va) = true := beq_self_eq_true va
      rw [ite_pos hbeq]
      refine ⟨rfl, rfl, fun h _ => h⟩
    · have hbeq : ¬ ((va == vb) = true) := fun h => heq (eq_of_beq h)
      rw [ite_neg hbeq]
      refine ⟨trivial, trivial, ?_⟩
      intro hac hbc
      cases c <;> simp only [SccpLe] at hac hbc ⊢
      exact absurd (Eq.trans hac hbc.symm) heq
  · refine ⟨trivial, trivial, fun _ h => h⟩
  · refine ⟨trivial, trivial, fun h _ => h⟩
  · refine ⟨trivial, trivial, fun h _ => h⟩
  · refine ⟨trivial, trivial, fun h _ => h⟩

/-- Monotone lifted binary integer transfer function over `SccpVal`. -/
def sccpLiftBin (op : BitVec 128 → BitVec 128 → BitVec 128) (x y : SccpVal) : SccpVal :=
  match x, y with
  | .bot, _ => .bot
  | _, .bot => .bot
  | .constBits a, .constBits b => .constBits (op a b)
  | _, _ => .unknown

/-- **SCCP Transfer Function Monotonicity Theorem** (guarantees finite-height worklist convergence!). -/
theorem sccpLiftBin_monotone (op : BitVec 128 → BitVec 128 → BitVec 128)
    {x1 x2 y1 y2 : SccpVal} (hx : SccpLe x1 x2) (hy : SccpLe y1 y2) :
    SccpLe (sccpLiftBin op x1 y1) (sccpLiftBin op x2 y2) := by
  cases x1 <;> cases y1 <;> simp only [sccpLiftBin, SccpLe]
  · rename_i a b
    cases x2 <;> simp only [SccpLe] at hx
    · subst hx
      cases y2 <;> simp only [SccpLe] at hy
      · subst hy; rfl
      · trivial
    · cases y2 <;> simp only [SccpLe] at hy
      · subst hy; trivial
      · trivial
  · rename_i a
    cases y2 <;> simp only [SccpLe] at hy
    cases x2 <;> simp only [SccpLe] at hx
    · subst hx; trivial
    · trivial
  · rename_i b
    cases x2 <;> simp only [SccpLe] at hx
    cases y2 <;> simp only [SccpLe] at hy
    · subst hy; trivial
    · trivial
  · cases x2 <;> simp only [SccpLe] at hx
    cases y2 <;> simp only [SccpLe] at hy
    trivial

/-- Classification of MIR constant types in `backend/src/opt.rs` `eval_operand`:
    floating-point constants (`f32`/`f64`) are explicitly excluded from raw-bit constant folding! -/
inductive MirConstTy where
  | intScalar (byteWidth : Nat)
  | floatScalar
  | aggregate
  deriving DecidableEq, Repr

def evalMirConstant (ty : MirConstTy) (rawBits : BitVec 128) : SccpVal :=
  match ty with
  | .floatScalar => .unknown
  | .aggregate   => .unknown
  | .intScalar w =>
    if w = 1 ∨ w = 2 ∨ w = 4 ∨ w = 8 then .constBits rawBits else .unknown

/-- **NaN-Safe Float Exclusion Theorem (`opt.rs` lines 97-99)**:
    Every `f32`/`f64` constant (including `NaN` and `-0.0`) evaluates to `SccpVal.unknown`,
    so SCCP never folds floating-point comparisons using integer bitwise equality! -/
theorem evalMirConstant_float_never_folded (rawBits : BitVec 128) :
    evalMirConstant .floatScalar rawBits = .unknown := rfl

/-! ## 6. Peephole Sequential Composition & Relocation-Shift Preservation (`peephole.rs`) -/

/-- Sequential execution of a basic-block tail made of abstract instruction transformers `State → State`. -/
def execInsnList {State : Type} : List (State → State) → State → State
  | [], s => s
  | f :: fs, s => execInsnList fs (f s)

theorem execInsnList_append {State : Type} (xs ys : List (State → State)) (s : State) :
    execInsnList (xs ++ ys) s = execInsnList ys (execInsnList xs s) := by
  induction xs generalizing s with
  | nil => rfl
  | cons f rest ih =>
    simp only [List.cons_append, execInsnList]
    exact ih (f s)

/-- **Peephole Context-Splice Soundness Theorem**:
    Replacing ANY instruction window `pat` with an observationally equivalent `repl`
    (`∀ s, execInsnList repl s = execInsnList pat s`) inside `pre ++ pat ++ post`
    preserves exact machine-state semantics of the entire basic block! -/
theorem peephole_window_splice_sound {State : Type}
    (pre pat repl post : List (State → State))
    (hrule : ∀ s : State, execInsnList repl s = execInsnList pat s)
    (s0 : State) :
    execInsnList (pre ++ repl ++ post) s0 = execInsnList (pre ++ pat ++ post) s0 := by
  simp only [List.append_assoc, execInsnList_append]
  rw [hrule (execInsnList pre s0)]

/-- **Unbounded Multi-Pass Peephole Composition Theorem (`∀ passes`)**:
    Applying any arbitrary-length sequence of sound peephole transformations preserves semantics! -/
def applyPeepholePasses {Prog : Type}
    (passes : List (Prog → Prog)) (p : Prog) : Prog :=
  passes.foldl (fun acc pass => pass acc) p

theorem applyPeepholePasses_sound {Prog State : Type}
    (sem : Prog → State → State)
    (passes : List (Prog → Prog))
    (hsound : ∀ pass, pass ∈ passes → ∀ p s, sem (pass p) s = sem p s)
    (p0 : Prog) (s : State) :
    sem (applyPeepholePasses passes p0) s = sem p0 s := by
  unfold applyPeepholePasses
  induction passes generalizing p0 with
  | nil => rfl
  | cons pass rest ih =>
    simp only [List.foldl_cons]
    have h1 := ih (fun q hq => hsound q (List.mem_cons_of_mem _ hq)) (pass p0)
    have h2 := hsound pass (List.mem_cons_self ..) p0 s
    exact Eq.trans h1 h2

/-- Relocation offset adjustment when a non-protected window `[pre.length .. pre.length + pat.length)`
    shrinks from `pat.length` bytes to `repl.length` bytes (`repl.length ≤ pat.length`). -/
def shiftRelocOffset (winStart oldLen newLen off : Nat) : Nat :=
  if off < winStart then off
  else off - (oldLen - newLen)

/-- **Peephole Relocation-Shift Byte-Preservation Theorem (`backend/src/peephole.rs`)**:
    For ANY byte buffer `orig = pre ++ pat ++ post`, ANY shrunk replacement `repl`
    (`repl.length ≤ pat.length`), and ANY protected relocation byte at `off` outside the
    rewritten window (`off < pre.length ∨ pre.length + pat.length ≤ off`) with `off < orig.length`,
    the shifted offset `off' = shiftRelocOffset pre.length pat.length repl.length off` stays in bounds
    of `spliced = pre ++ repl ++ post` AND reads the **exact same placeholder byte**! -/
theorem peephole_reloc_shift_preserves_byte
    (pre pat repl post : List UInt8)
    (hshrink : repl.length ≤ pat.length)
    (off : Nat)
    (hin : off < (pre ++ pat ++ post).length)
    (hprot : off < pre.length ∨ pre.length + pat.length ≤ off) :
    let off' := shiftRelocOffset pre.length pat.length repl.length off
    ∃ (h' : off' < (pre ++ repl ++ post).length),
      (pre ++ repl ++ post)[off']'h' = (pre ++ pat ++ post)[off]'hin := by
  dsimp only []
  unfold shiftRelocOffset
  simp only [List.length_append] at hin
  rcases hprot with hbefore | hafter
  · rw [ite_pos hbefore]
    have h' : off < (pre ++ repl ++ post).length := by
      simp only [List.length_append]; omega
    refine ⟨h', ?_⟩
    have hpre_cat1 : off < (pre ++ repl).length := by
      simp only [List.length_append]; omega
    have hpre_cat2 : off < (pre ++ pat).length := by
      simp only [List.length_append]; omega
    rw [List.getElem_append_left hpre_cat1, List.getElem_append_left hbefore,
        List.getElem_append_left hpre_cat2, List.getElem_append_left hbefore]
  · have hnbefore : ¬ (off < pre.length) := by omega
    rw [ite_neg hnbefore]
    have h' : off - (pat.length - repl.length) < (pre ++ repl ++ post).length := by
      simp only [List.length_append]; omega
    refine ⟨h', ?_⟩
    have hge1 : (pre ++ repl).length ≤ off - (pat.length - repl.length) := by
      simp only [List.length_append]; omega
    have hge2 : (pre ++ pat).length ≤ off := by
      simp only [List.length_append]; omega
    rw [List.getElem_append_right hge1, List.getElem_append_right hge2]
    congr 1
    simp only [List.length_append]
    omega

/-! ## 7. Inline-Asm Register Allocator Non-Aliasing & Injectivity (`backend/src/inline_asm.rs`) -/

/-- Physical register allocation unit from `backend/src/inline_asm.rs` (`RegUnit`):
    - `word p`: `p ∈ Fin 6` (`0=AX, 1=CX, 2=DX, 3=BX, 4=SI, 5=DI`; `SP` and `BP` are excluded!)
    - `byte p high`: `p ∈ Fin 4`, `high ∈ Bool` (`AL/CL/DL/BL` and `AH/CH/DH/BH`). -/
inductive RegUnit where
  | word (parent : Fin 6)
  | byte (parent : Fin 4) (high : Bool)
  deriving DecidableEq, Repr

/-- Exact `RegUnit::conflicts` predicate from `backend/src/inline_asm.rs` lines 23-29. -/
def RegUnit.conflicts : RegUnit → RegUnit → Bool
  | .word a, .word b => a.val == b.val
  | .word a, .byte b _ => a.val == b.val
  | .byte a _, .word b => a.val == b.val
  | .byte a ha, .byte b hb => (a.val == b.val) && (ha == hb)

/-- Physical 8-bit hardware sub-register lanes occupied by a `RegUnit`
    (parent `p` owns low byte lane `2*p` and high byte lane `2*p + 1`). -/
def RegUnit.lanes : RegUnit → List Nat
  | .word p => [2 * p.val, 2 * p.val + 1]
  | .byte p false => [2 * p.val]
  | .byte p true  => [2 * p.val + 1]

/-- Exact x86 16-bit ModRM `reg` field encoding from `RegUnit::x86_word_code`. -/
def x86WordCode (parent : Fin 6) : UInt8 :=
  match parent.val with
  | 0 => 0 -- AX
  | 1 => 1 -- CX
  | 2 => 2 -- DX
  | 3 => 3 -- BX
  | 4 => 6 -- SI
  | _ => 7 -- DI

theorem RegUnit.conflicts_refl (u : RegUnit) : u.conflicts u = true := by
  cases u with
  | word a => simp [RegUnit.conflicts]
  | byte a h => simp [RegUnit.conflicts]

theorem RegUnit.conflicts_symm (u1 u2 : RegUnit) : u1.conflicts u2 = u2.conflicts u1 := by
  cases u1 with
  | word a =>
    cases u2 with
    | word b =>
      rcases a with ⟨ia, ha⟩; rcases b with ⟨ib, hb⟩
      revert ia ib; decide
    | byte b hb2 =>
      rcases a with ⟨ia, ha⟩; rcases b with ⟨ib, hb⟩
      revert ia ib hb2; decide
  | byte a ha2 =>
    cases u2 with
    | word b =>
      rcases a with ⟨ia, ha⟩; rcases b with ⟨ib, hb⟩
      revert ia ib ha2; decide
    | byte b hb2 =>
      rcases a with ⟨ia, ha⟩; rcases b with ⟨ib, hb⟩
      revert ia ib ha2 hb2; decide

/-- **Inline-Asm Physical Register Lane Non-Aliasing Theorem (`inline_asm.rs`)**:
    Two `RegUnit`s have `conflicts u1 u2 = false` if and only if their physical 8-bit hardware
    sub-register lanes are completely disjoint (preventing `AX` vs `AL`/`AH` clobbers while
    allowing `AL` and `AH` simultaneously)! -/
theorem RegUnit.non_conflicting_iff_disjoint_lanes (u1 u2 : RegUnit) :
    u1.conflicts u2 = false ↔ (∀ lane, ¬ (lane ∈ u1.lanes ∧ lane ∈ u2.lanes)) := by
  cases u1 with
  | word a =>
    cases u2 with
    | word b =>
      simp only [RegUnit.conflicts, RegUnit.lanes, List.mem_cons, List.not_mem_nil, or_false]
      by_cases heq : a.val = b.val
      · have hb : (a.val == b.val) = true := beq_iff_eq.mpr heq
        rw [hb]
        constructor
        · intro h; contradiction
        · intro h
          exfalso
          exact h (2 * a.val) ⟨Or.inl rfl, Or.inl (by omega)⟩
      · have hb : (a.val == b.val) = false := beq_eq_false_iff_ne.mpr heq
        rw [hb]
        exact ⟨fun _ lane ⟨h1, h2⟩ => by omega, fun _ => rfl⟩
    | byte b hb2 =>
      cases hb2 <;>
        simp only [RegUnit.conflicts, RegUnit.lanes, List.mem_cons, List.not_mem_nil, or_false]
      · by_cases heq : a.val = b.val
        · rw [beq_iff_eq.mpr heq]
          exact ⟨fun h => by contradiction, fun h => False.elim (h (2 * a.val) ⟨Or.inl rfl, by omega⟩)⟩
        · rw [beq_eq_false_iff_ne.mpr heq]
          exact ⟨fun _ lane ⟨h1, h2⟩ => by omega, fun _ => rfl⟩
      · by_cases heq : a.val = b.val
        · rw [beq_iff_eq.mpr heq]
          exact ⟨fun h => by contradiction, fun h => False.elim (h (2 * a.val + 1) ⟨Or.inr rfl, by omega⟩)⟩
        · rw [beq_eq_false_iff_ne.mpr heq]
          exact ⟨fun _ lane ⟨h1, h2⟩ => by omega, fun _ => rfl⟩
  | byte a ha2 =>
    cases u2 with
    | word b =>
      cases ha2 <;>
        simp only [RegUnit.conflicts, RegUnit.lanes, List.mem_cons, List.not_mem_nil, or_false]
      · by_cases heq : a.val = b.val
        · rw [beq_iff_eq.mpr heq]
          exact ⟨fun h => by contradiction, fun h => False.elim (h (2 * a.val) ⟨rfl, Or.inl (by omega)⟩)⟩
        · rw [beq_eq_false_iff_ne.mpr heq]
          exact ⟨fun _ lane ⟨h1, h2⟩ => by omega, fun _ => rfl⟩
      · by_cases heq : a.val = b.val
        · rw [beq_iff_eq.mpr heq]
          exact ⟨fun h => by contradiction, fun h => False.elim (h (2 * a.val + 1) ⟨rfl, Or.inr (by omega)⟩)⟩
        · rw [beq_eq_false_iff_ne.mpr heq]
          exact ⟨fun _ lane ⟨h1, h2⟩ => by omega, fun _ => rfl⟩
    | byte b hb2 =>
      cases ha2 <;> cases hb2 <;>
        simp only [RegUnit.conflicts, RegUnit.lanes, List.mem_cons, List.not_mem_nil, or_false]
      · by_cases heq : a.val = b.val
        · simp [heq]
        · have hne : (a.val == b.val) = false := beq_eq_false_iff_ne.mpr heq
          rw [hne]; simp
          intro h; omega
      · have hh : (false == true) = false := rfl
        rw [hh, Bool.and_false]
        exact ⟨fun _ lane ⟨h1, h2⟩ => by omega, fun _ => rfl⟩
      · have hh : (true == false) = false := rfl
        rw [hh, Bool.and_false]
        exact ⟨fun _ lane ⟨h1, h2⟩ => by omega, fun _ => rfl⟩
      · by_cases heq : a.val = b.val
        · simp [heq]
        · have hne : (a.val == b.val) = false := beq_eq_false_iff_ne.mpr heq
          rw [hne]; simp
          intro h; omega

/-- **Inline-Asm ModRM Encoding Injectivity & `SP`/`BP` Frame Protection Theorem**:
    `x86WordCode` is strictly injective across all 6 allocatable GP registers AND never emits
    ModRM code `4` (`SP`) or `5` (`BP`), guaranteeing stack/frame pointers are protected! -/
theorem x86WordCode_injective_and_preserves_sp_bp :
    (∀ p1 p2 : Fin 6, x86WordCode p1 = x86WordCode p2 → p1 = p2) ∧
    (∀ p : Fin 6, x86WordCode p ≠ 4 ∧ x86WordCode p ≠ 5) := by
  decide

/-- A unit operation on the accumulator with the original input saved. -/
inductive MulOp where
  | twice | plus | minus

def mulStep {w : Nat} (x a : BitVec w) : MulOp → BitVec w
  | .twice => a + a
  | .plus => a + x
  | .minus => a - x

/-- Interpreting the same operations on 1 computes a coefficient. This
factorization is valid for all register widths, with wrapping arithmetic. -/
theorem mul_plan_factor {w : Nat} (p : List MulOp) (x c : BitVec w) :
    p.foldl (mulStep x) (c * x) = p.foldl (mulStep 1#w) c * x := by
  induction p generalizing c with
  | nil => rfl
  | cons op p ih =>
    have h : mulStep x (c * x) op = mulStep 1#w c op * x := by
      cases op <;> simp [mulStep, BitVec.add_mul, BitVec.sub_eq_add_neg]
    rw [List.foldl_cons, List.foldl_cons, h, ih]

/-- A distance table on fewer bits lower-bounds every path in the full
register graph. The check needs only three inequalities per vertex. -/
theorem mul_plan_lower_bound {w k : Nat} (hk : k ≤ w) (d : BitVec k → Nat)
    (localBound : ∀ a op, d (mulStep 1#k a op) ≤ d a + 1)
    (p : List MulOp) (c : BitVec w) :
    d ((p.foldl (mulStep 1#w) c).setWidth k) ≤ d (c.setWidth k) + p.length := by
  induction p generalizing c with
  | nil => simp
  | cons op p ih =>
    have proj : (mulStep 1#w c op).setWidth k = mulStep 1#k (c.setWidth k) op := by
      cases op <;> simp only [mulStep, BitVec.sub_eq_add_neg, BitVec.setWidth_add _ _ hk,
        BitVec.setWidth_neg_of_le hk, BitVec.setWidth_ofNat_of_le hk]
    have h := ih (mulStep 1#w c op)
    rw [proj] at h
    have e := localBound (c.setWidth k) op
    rw [List.foldl_cons, List.length_cons]
    omega

/-- An accepted plan is correct on every input and shortest in this
instruction grammar. Equal-size steps also give minimum encoded size
for a fixed register representation and a fixed save sequence. -/
theorem mul_plan_optimal {w k : Nat} (hk : k ≤ w) (d : BitVec k → Nat)
    (start : d 1#k = 0)
    (localBound : ∀ a op, d (mulStep 1#k a op) ≤ d a + 1)
    (p : List MulOp) (target : BitVec w)
    (valid : p.foldl (mulStep 1#w) 1#w = target)
    (tight : p.length = d (target.setWidth k)) :
    (∀ x, p.foldl (mulStep x) x = target * x) ∧
    (∀ q : List MulOp, q.foldl (mulStep 1#w) 1#w = target →
        ∀ save step : Nat, save + step * p.length ≤ save + step * q.length) := by
  constructor
  · intro x
    have h := mul_plan_factor p x 1#w
    rw [BitVec.one_mul, valid] at h
    exact h
  · intro q hq save step
    have bound := mul_plan_lower_bound hk d localBound q 1#w
    rw [hq, BitVec.setWidth_ofNat_of_le hk, start, Nat.zero_add, ← tight] at bound
    exact Nat.add_le_add_left (Nat.mul_le_mul_left step bound) save

/-- Entry cost includes saves, restores and any correction step. The
speed policy may spend at most one two-byte basic instruction per removed
multiply. The score assumes one unit per instruction plus a nonnegative
multiply premium of at least one. It is not elapsed time. -/
theorem mul_budget_bounds (bytes ops oldBytes oldOps removed extra discount : Nat)
    (size : bytes + discount = 2 * ops)
    (allow : extra ≤ removed)
    (fits : bytes ≤ min (oldBytes + 2 * extra) (2 * (oldOps + extra) - discount))
    (legal : discount ≤ 2 * oldOps) :
    bytes ≤ oldBytes + 2 * extra ∧ ops ≤ oldOps + extra ∧
    (extra = 0 → bytes ≤ oldBytes ∧ ops ≤ oldOps) ∧
    (∀ penalty : Nat, 1 ≤ penalty → ops ≤ oldOps + penalty * removed) := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro penalty hp
  have h := Nat.mul_le_mul_right removed hp
  rw [Nat.one_mul] at h
  omega

/-- The two high limbs do not contribute to the low two result limbs.
Only the low limb of each cross product contributes. -/
theorem product_two_limb_mod (r a b c d : Nat) :
    (a + r * b) * (c + r * d) % (r * r) =
    (a * c + r * (b * c + a * d)) % (r * r) := by
  have h : (a + r * b) * (c + r * d) =
      a * c + r * (b * c + a * d) + r * r * (b * d) := by
    simp only [Nat.add_mul, Nat.mul_add]
    ac_rfl
  rw [h, Nat.add_mul_mod_self_left]

/-- A unit low multiplier leaves the low input unchanged. For a
multiplier with upper limb h the only correction is b + a*h. -/
theorem product_unit_low_limb (r a b h : Nat) :
    (a + r * b) * (1 + r * h) % (r * r) = (a + r * ((b + a * h) % r)) % (r * r) := by
  rw [product_two_limb_mod, Nat.mul_one, Nat.mul_one]
  generalize b + a * h = z
  have e : a + r * z = a + r * (z % r) + r * r * (z / r) := by
    calc
      _ = a + r * (z % r + r * (z / r)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc]
  rw [e, Nat.add_mul_mod_self_left]

/-- ADDs before the memory operation can use the unmodified index
repeatedly. Arithmetic is over 16-bit offsets, including wraparound. -/
def scaleAdds (base idx : BitVec 16) : Nat → BitVec 16
  | 0 => base
  | n + 1 => scaleAdds base idx n + idx

theorem scale_adds_correct (base idx : BitVec 16) (count : Nat) :
    scaleAdds base idx count = base + BitVec.ofNat 16 count * idx := by
  induction count with
  | zero => simp [scaleAdds]
  | succ n ih =>
    rw [scaleAdds, ih, BitVec.ofNat_add, BitVec.add_mul]
    simp [BitVec.add_assoc]

/-- For a register base the final unit of the stride is the index
in ModRM. The carried displacement and the field offset may both wrap. -/
theorem register_scaled_address (base idx disp field : BitVec 16) (n : Nat) :
    (scaleAdds base idx n + idx) + (disp + field) =
    (base + disp) + BitVec.ofNat 16 (n+1) * idx + field := by
  change scaleAdds base idx (n+1) + (disp + field) = _
  rw [scale_adds_correct]
  ac_rfl

/-- LEA consumes the first unit of a stack-relative stride without a
memory access. The last unit can still be folded into a BX-relative read. -/
theorem frame_scaled_address (bp idx disp field : BitVec 16) (n : Nat) :
    scaleAdds (bp + idx + disp) idx n + idx + field =
    (bp + disp) + BitVec.ofNat 16 (n+2) * idx + field := by
  change scaleAdds (bp + idx + disp) idx (n+1) + field = _
  rw [scale_adds_correct, BitVec.ofNat_add (n+1) 1, BitVec.add_mul]
  simp only [show BitVec.ofNat 16 1 = (1 : BitVec 16) by rfl]
  ac_rfl

/-- The low address calculation cannot silently switch memory segments. -/
theorem indexed_store_preserves_other_segment
    (mem : Nat → BitVec 16 → BitVec 8) (ds ss : Nat) (distinct : ss ≠ ds)
    (addr probe : BitVec 16) (value : BitVec 8) :
    (if ss = ds ∧ probe = addr then value else mem ss probe) = mem ss probe := by
  simp [distinct]

/-- A coefficient vector stands for a modular dot product over the
initial registers and memory input. One slot can be fixed to one for
the constant term. The width and number of variables are independent. -/
def addressDot (c v : Nat → BitVec 16) : Nat → BitVec 16
  | 0 => 0
  | n+1 => addressDot c v n + c n * v n

theorem address_dot_add (a b v : Nat → BitVec 16) (n : Nat) :
    addressDot (fun i => a i + b i) v n = addressDot a v n + addressDot b v n := by
  induction n with
  | zero => simp [addressDot]
  | succ n ih =>
    simp only [addressDot, ih, BitVec.add_mul]
    ac_rfl

theorem address_dot_scale (c v : Nat → BitVec 16) (k : BitVec 16) (n : Nat) :
    addressDot (fun i => k * c i) v n = k * addressDot c v n := by
  induction n with
  | zero => simp [addressDot]
  | succ n ih =>
    simp only [addressDot, ih, BitVec.mul_add, BitVec.mul_assoc]

inductive AddressTree where
  | input (c : Nat → BitVec 16)
  | plus (a b : AddressTree)
  | times (k : BitVec 16) (x : AddressTree)

def AddressTree.value (v : Nat → BitVec 16) (n : Nat) : AddressTree → BitVec 16
  | .input c => addressDot c v n
  | .plus a b => value v n a + value v n b
  | .times k a => k * value v n a

def AddressTree.coeff : AddressTree → Nat → BitVec 16
  | .input c => c
  | .plus a b => fun i => coeff a i + coeff b i
  | .times k a => fun i => k * coeff a i

/-- Arbitrary compositions of constant multiplication, subtraction
(scale by -1) and addition normalize without sampling any input values. -/
theorem address_affine_normalize (e : AddressTree) (v : Nat → BitVec 16) (n : Nat) :
    addressDot e.coeff v n = e.value v n := by
  induction e with
  | input c => rfl
  | plus a b ha hb =>
    rw [AddressTree.coeff, address_dot_add, ha, hb, AddressTree.value]
  | times k x hx =>
    rw [AddressTree.coeff, address_dot_scale, hx, AddressTree.value]

theorem address_affine_equal (a b : AddressTree) (n : Nat)
    (eq : ∀ i < n, a.coeff i = b.coeff i) (v : Nat → BitVec 16) :
    a.value v n = b.value v n := by
  rw [← address_affine_normalize, ← address_affine_normalize]
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [addressDot, eq n (by omega), ih (fun i h => eq i (by omega))]

/-- Both widening conventions agree on the low word for all products,
including IMUL with a sign-extended immediate. -/
theorem address_imul_low (i n : BitVec 16) :
    ((i.signExtend 32) * (n.signExtend 32)).setWidth 16 =
      ((i.setWidth 32) * (n.setWidth 32)).setWidth 16 := by
  have keep (x : BitVec 16) : (x.signExtend 32).setWidth 16 = x := by
    ext k h
    simp [BitVec.getElem_signExtend, h, show k < 32 by omega]
  rw [BitVec.setWidth_mul _ _ (by decide), BitVec.setWidth_mul _ _ (by decide), keep, keep]
  simp

theorem address_power_shift (base idx : BitVec 16) (k : Nat) :
    base + (idx <<< k) = base + idx * BitVec.twoPow 16 k := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]

/-- A from-end slice access can defer its suffix as a signed address
displacement, even if the length or the product wraps at 16 bits. -/
theorem folded_slice_suffix (base length suffix : BitVec 16) (n : Nat) :
    scaleAdds base length n - (BitVec.ofNat 16 n * suffix) =
      base + BitVec.ofNat 16 n * (length - suffix) := by
  rw [scale_adds_correct, BitVec.mul_sub]
  bv_omega

theorem private_word_twice (base i : BitVec 16) :
    base + i + i = base + (i <<< 1) := by
  bv_omega

/- Outgoing arguments. The source is listed from low word to high word.
   Instructions run in the opposite direction. A dword still lays its
   own two words down in little-endian order. -/
inductive ArgPushes : List (BitVec 16) → List (List (BitVec 16)) → Prop where
  | done : ArgPushes [] []
  | word {xs steps} (h : ArgPushes xs steps) (hi) :
      ArgPushes (xs ++ [hi]) ([hi] :: steps)
  | pair {xs steps} (h : ArgPushes xs steps) (lo hi) :
      ArgPushes (xs ++ [lo, hi]) ([lo, hi] :: steps)

theorem arg_stack {xs steps} (h : ArgPushes xs steps) (before : List (BitVec 16)) :
    steps.foldl (fun stack chunk => chunk ++ stack) before = xs ++ before := by
  induction h generalizing before with
  | done => rfl
  | word _ hi ih => simp [ih]
  | pair _ lo hi ih => simp [ih]

theorem arg_balanced {xs steps} (h : ArgPushes xs steps) (sp : Nat)
    (enough : 2 * xs.length ≤ sp) :
    steps.foldl (fun p chunk => p - 2 * chunk.length) sp + 2 * xs.length = sp := by
  induction h generalizing sp with
  | done => simp
  | word h hi ih =>
    simp at enough ⊢
    have := ih (sp - 2) (by omega)
    omega
  | pair h lo hi ih =>
    simp at enough ⊢
    have := ih (sp - 4) (by omega)
    omega

theorem arg_push_count {xs steps} (h : ArgPushes xs steps) :
    (xs.length + 1) / 2 ≤ steps.length ∧ steps.length ≤ xs.length := by
  induction h <;> simp_all <;> omega

/-- Every byte in an outgoing argument is below every byte in the
    initial BP home, even with other arguments already on the stack. -/
theorem arg_disjoint (sp base n m i j : Nat) (space : n ≤ sp) (home : sp ≤ base)
    (frame : base + m ≤ 65536) (hi : i < n) (hj : j < m) :
    sp - n + i < base + j ∧ base + j < 65536 := by omega

theorem arg_dword (x : BitVec 32) :
    (x.extractLsb' 16 16) ++ (x.extractLsb' 0 16) = x := by
  exact BitVec.extractLsb'_append_extractLsb' (w := 16) (len := 16)

theorem arg_byte_update (x y : BitVec 16) :
    ((x &&& 0xff00) = (y &&& 0xff00) →
      (x &&& 0xff00) ||| (y &&& 0xff) = y) ∧
    ((x &&& 0xff) = (y &&& 0xff) →
      (x &&& 0xff) ||| (y &&& 0xff00) = y) := by
  constructor <;> intro h <;> rw [h, ← BitVec.and_or_distrib_left] <;> exact BitVec.and_allOnes

theorem arg_adjacent (x : BitVec 16) (y : BitVec 32) :
    (x - 1) + 1 = x ∧ (x + 1) - 1 = x ∧
    (y - 1) + 1 = y ∧ (y + 1) - 1 = y := by bv_omega

theorem arg_push_short (x : BitVec 32) (y : BitVec 16) :
    (x.toInt ≥ -128 ∧ x.toInt ≤ 127 → (x.setWidth 8).signExtend 32 = x) ∧
    (y.toInt ≥ -128 ∧ y.toInt ≤ 127 → (y.setWidth 8).signExtend 16 = y) := by
  constructor <;> intro h <;> apply BitVec.eq_of_toInt_eq <;>
    rw [BitVec.toInt_signExtend_of_le (by decide)] <;>
    simp only [BitVec.toInt_eq_toNat_cond, BitVec.toNat_setWidth] at * <;>
    split <;> split <;> split at h <;> omega

/- A BP-relative PUSH of k words on 386 takes k bytes plus a fixed
   opcode-addressing charge (2 for disp8, 3 for disp16). Strip off the
   sum of widths, common to every legal partition. Enumerate from the
   low end for negative bases, from the high end for nonnegative bases.
   In the latter case d counts words above the next chunk. -/
def argFee (base : Int) (n d k : Nat) : Nat :=
  let i := if base < 0 then min n d else n - d - k
  let x := base + 2 * (i : Int)
  if -128 ≤ x ∧ x ≤ 127 then 2 else 3

inductive ArgCharge (base : Int) (n : Nat) : Nat → Nat → Nat → Prop where
  | done (d) : ArgCharge base n d 0 0
  | next {d k r c} (width : k = 1 ∨ k = 2) (tail : ArgCharge base n (d+k) r c) :
      ArgCharge base n d (r+k) (argFee base n d k + c)

def argGreedy (base : Int) (n d : Nat) : Nat → Nat
  | 0 => 0
  | 1 => argFee base n d 1
  | r+2 => argFee base n d 2 + argGreedy base n (d+2) r

/-- Within 32 bytes the two disp8 boundaries cannot both be crossed.
    Among eligible current words a pair moves the address at least as
    close to the short interval as a single word does. -/
theorem arg_fee_mono (base : Int) (n d e k : Nat)
    (limit : n ≤ 16) (order : d ≤ e) (hw : k = 1 ∨ k = 2) :
    argFee base n e 2 ≤ argFee base n d k := by
  by_cases h : base < 0 <;> simp only [argFee, h, ite_true, ite_false] <;>
    split <;> split <;> omega

theorem arg_last_fee (base : Int) (n d : Nat) (last : n ≤ d + 1) :
    argFee base n d 1 = argFee base n d 2 := by
  have eq : n - d - 1 = n - d - 2 := by omega
  simp [argFee, eq]

theorem arg_greedy_attained (base : Int) (n d r : Nat) :
    ArgCharge base n d r (argGreedy base n d r) := by
  match r with
  | 0 => exact .done _
  | 1 => exact .next (r := 0) (k := 1) (.inl rfl) (.done _)
  | r+2 => exact .next (k := 2) (.inr rfl) (arg_greedy_attained base n (d+2) r)

theorem arg_greedy_lower {base : Int} {n d r c : Nat}
    (h : ArgCharge base n d r c) (limit : n ≤ 16)
    (e s : Nat) (order : d ≤ e) (fit : s ≤ r) (ends : n ≤ e+s) :
    argGreedy base n e s ≤ c := by
  induction h generalizing e s with
  | done d => have : s = 0 := by omega
              simp [this, argGreedy]
  | @next d k r c hw tail ih =>
    have fee := arg_fee_mono base n d e k limit order hw
    match s with
    | 0 => simp [argGreedy]
    | 1 =>
      rw [argGreedy, arg_last_fee base n e ends]
      omega
    | s+2 =>
      rw [argGreedy]
      exact Nat.add_le_add fee (ih (e+2) s (by omega) (by omega) (by omega))

/-- Shortest encoding among all word/dword BP push sequences. The
    common n includes every operand-size prefix, one per pair. -/
theorem arg_frame_optimal (base : Int) (n : Nat) (limit : n ≤ 16) :
    ArgCharge base n 0 n (argGreedy base n 0 n) ∧
      ∀ c, ArgCharge base n 0 n c → n + argGreedy base n 0 n ≤ n + c := by
  refine ⟨arg_greedy_attained _ _ _ _, ?_⟩
  intro c h
  exact Nat.add_le_add_left (arg_greedy_lower h limit 0 n (by omega) (by omega) (by omega)) _

/- Cost of a literal plan. A vertex is (remaining words, known AX/EAX).
   An edge is an eligible encoding of the next high word or pair. The
   decision whether to keep a previously materialized register is part
   of the target state. -/
inductive ArgPlan {σ : Type} (edge : Nat → σ → Nat → σ → Nat → Prop) :
    Nat → σ → Nat → Prop where
  | done (reg) : ArgPlan edge 0 reg 0
  | push {n r k t w c} (legal : edge n r k t w) (tail : ArgPlan edge k t c) :
      ArgPlan edge n r (w+c)

/-- The local conditions on a table checked from the bottom row up. -/
structure ArgTable {σ : Type} (edge : Nat → σ → Nat → σ → Nat → Prop)
    (cost : Nat → σ → Nat) : Prop where
  leaf : ∀ r, cost 0 r = 0
  lower : ∀ n r k t w, edge n r k t w → cost n r ≤ w + cost k t
  pick : ∀ n r, n > 0 → ∃ k t w, k < n ∧ edge n r k t w ∧ cost n r = w + cost k t

theorem arg_plan_lower {σ : Type} {edge : Nat → σ → Nat → σ → Nat → Prop}
    {cost : Nat → σ → Nat} (h : ArgTable edge cost)
    {n c : Nat} {r : σ} (p : ArgPlan edge n r c) : cost n r ≤ c := by
  induction p with
  | done r => exact Nat.le_of_eq (h.leaf r)
  | push legal _ ih =>
    exact Nat.le_trans (h.lower _ _ _ _ _ legal) (Nat.add_le_add_left ih _)

theorem arg_plan_minimum {σ : Type} {edge : Nat → σ → Nat → σ → Nat → Prop}
    {cost : Nat → σ → Nat} (h : ArgTable edge cost) (n : Nat) (r : σ) :
    ArgPlan edge n r (cost n r) ∧ ∀ c, ArgPlan edge n r c → cost n r ≤ c := by
  refine ⟨?_, fun _ p => arg_plan_lower h p⟩
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
    by_cases small : n = 0
    · subst n
      rw [h.leaf]
      exact .done _
    · obtain ⟨k,t,w,smaller,e,eq⟩ := h.pick n r (by omega)
      rw [eq]
      exact .push e (ih k smaller t)

/-- Every edge is at most eight bytes and two instructions. The cost
    components and indices fit in the fixed tables and byte counters. -/
theorem arg_plan_bounds (n left width bytes steps : Nat) (limit : n ≤ 8)
    (widths : width = 1 ∨ width = 2) (fits : left + width ≤ n)
    (b : bytes ≤ 8*n) (s : steps ≤ 2*n) :
    0 < 2*left+width ∧ 2*left+width < 16 ∧
    (2*left+width-1)/2 = left ∧ ((2*left+width)%2 = 0 ↔ width = 2) ∧
    bytes < 256 ∧ steps < 256 := by omega

/-- On these bounds both lexicographic keys are additive path costs.
    65 dominates every possible secondary component. -/
theorem arg_plan_lex (a b c d : Nat) (hb : b ≤ 64) (hd : d ≤ 64) :
    65*a+b < 65*c+d ↔ a < c ∨ (a = c ∧ b < d) := by omega

theorem arg_plan_additive (a b c d : Nat) :
    65*(a+c)+(b+d) = (65*a+b)+(65*c+d) := by omega

end Rust16Formal.ABIAndOptimizations
