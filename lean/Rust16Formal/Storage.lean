/-!
# Storage reuse at MIR instruction boundaries

Each bit of a backwards block transfer is independent of the other bits.
An allocation covers all reads, live-outs and definitions at a point.
The proof below allows the physical location to change owners between
points and explicitly includes dead definitions in the interference check.
-/

namespace Rust16Formal.Storage

inductive Access where
  | read | write | untouched

def transfer : List Access → Bool → Bool
  | [], b => b
  | .read :: _, _ => true
  | .write :: _, _ => false
  | .untouched :: rest, b => transfer rest b

/-- Two endpoint evaluations determine a block's transfer for every successor set. -/
theorem gen_pass_exact (ops : List Access) (b : Bool) :
    transfer ops b = (transfer ops false || (b && transfer ops true)) := by
  induction ops with
  | nil => cases b <;> rfl
  | cons a rest ih =>
    cases a with
    | read => rfl
    | write => cases b <;> rfl
    | untouched => exact ih

/-- Propagating just the additional live-out bits never erases a live-in bit. -/
theorem gen_pass_monotone (ops : List Access) (a b : Bool)
    (h : a = true → b = true) (old : transfer ops a = true) :
    transfer ops b = true := by
  rw [gen_pass_exact] at old ⊢
  cases a <;> cases b <;> simp_all

abbrev Live := Nat → Prop
abbrev Loc := Nat → Nat
abbrev Store := Nat → BitVec 32

def put (s : Store) (l : Nat) (v : BitVec 32) : Store :=
  fun i => if i = l then v else s i

def agrees (atLoc : Loc) (live : Live) (s t : Store) : Prop :=
  ∀ i, live i → t (atLoc i) = s i

/-- This is a per-point property. No injectivity is required between locals
    which never coexist. -/
def separated (atLoc : Loc) (atPoint : Live) : Prop :=
  ∀ i j, atPoint i → atPoint j → atLoc i = atLoc j → i = j

def touches (before after : Live) (dst : Nat) : Live :=
  fun i => before i ∨ after i ∨ i = dst

/-- Writing either a register or a shared slot preserves all live values,
    even if the written variable itself is absent from the live-out set. -/
theorem shared_write (atLoc : Loc) (before after : Live) (s t : Store)
    (dst : Nat) (value : BitVec 32)
    (sep : separated atLoc (touches before after dst))
    (need : ∀ i, after i → i ≠ dst → before i)
    (prev : agrees atLoc before s t) :
    agrees atLoc after (put s dst value) (put t (atLoc dst) value) := by
  intro i hi
  by_cases same : i = dst
  · subst i
    simp [put]
  · have different : atLoc i ≠ atLoc dst :=
      fun eq => same (sep i dst (Or.inr (Or.inl hi)) (Or.inr (Or.inr rfl)) eq)
    simp [put, same, different, prev i (need i hi same)]

structure Step where
  dst : Nat
  src : Nat
  op : BitVec 32 → BitVec 32
  after : Live

def valid (atLoc : Loc) : Live → List Step → Prop
  | _, [] => True
  | before, a :: rest =>
      before a.src ∧
      separated atLoc (touches before a.after a.dst) ∧
      (∀ i, a.after i → i ≠ a.dst → before i) ∧
      valid atLoc a.after rest

def finalLive : Live → List Step → Live
  | start, [] => start
  | _, a :: rest => finalLive a.after rest

def run (atLoc : Loc) : Store → List Step → Store
  | s, [] => s
  | s, a :: rest => run atLoc (put s (atLoc a.dst) (a.op (s (atLoc a.src)))) rest

/-- Trace induction for arbitrary unary computations with an explicit read and
    destination. Source execution uses one slot per local; target execution
    may reuse locations provided the pointwise premise holds. -/
theorem shared_trace (atLoc : Loc) (program : List Step) (start : Live) (s t : Store)
    (ok : valid atLoc start program) (init : agrees atLoc start s t) :
    agrees atLoc (finalLive start program) (run id s program) (run atLoc t program) := by
  induction program generalizing start s t with
  | nil => exact init
  | cons a rest ih =>
    obtain ⟨read, sep, need, more⟩ := ok
    simp only [run, finalLive, id_eq, init a.src read]
    exact ih a.after _ _ more (shared_write atLoc start a.after s t a.dst _ sep need init)

/-- The suffix records byte reads, including partial overlaps. Stores
    conservatively do not kill demand. Live outputs are additional reads. -/
inductive ByteOp where
  | load (pos : Nat)
  | store (pos : Nat) (v : BitVec 8)

abbrev Bytes := Nat → BitVec 8
abbrev Required := Nat → Bool

def needed (out : Required) : List ByteOp → Required
  | [] => out
  | .load p :: rest => fun a => a == p || needed out rest a
  | .store _ _ :: rest => needed out rest

def prune (out : Required) : List ByteOp → List ByteOp
  | [] => []
  | .load p :: rest => .load p :: prune out rest
  | .store p v :: rest =>
      if needed out rest p then .store p v :: prune out rest else prune out rest

def writeByte (m : Bytes) (p : Nat) (v : BitVec 8) : Bytes :=
  fun a => if a = p then v else m a

/-- The trace contains every value loaded, followed by one chosen live-out byte. -/
def observe (i : Nat) (m : Bytes) : List ByteOp → List (BitVec 8)
  | [] => [m i]
  | .load p :: rest => m p :: observe i m rest
  | .store p v :: rest => observe i (writeByte m p v) rest

/-- A backwards pass may remove stores to bytes not read by the suffix,
    provided the inputs agree on the suffix demand. Applies to each
    byte of a multi-byte store and every live output. -/
theorem prune_trace (out : Required) (i : Nat) (live : out i = true)
    (ops : List ByteOp) (m t : Bytes)
    (agree : ∀ a, needed out ops a = true → m a = t a) :
    observe i m ops = observe i t (prune out ops) := by
  induction ops generalizing m t with
  | nil => exact congrArg (fun x => [x]) (agree i live)
  | cons op rest ih =>
    cases op with
    | load p =>
      have hp : m p = t p := agree p (by simp [needed])
      simp only [observe, prune, hp]
      exact congrArg (List.cons (t p)) (ih m t (by
        intro a ha
        exact agree a (by simp [needed, ha])))
    | store p v =>
      simp only [prune, observe]
      cases h : needed out rest p with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply ih
        intro a ha
        have ne : a ≠ p := by
          intro eq
          subst a
          rw [h] at ha
          contradiction
        simp only [writeByte, ne, ↓reduceIte, agree a ha]
      | true =>
        simp only [↓reduceIte, observe]
        apply ih
        intro a ha
        simp only [writeByte, agree a ha]

theorem prune_same_input (out : Required) (i : Nat) (live : out i = true)
    (ops : List ByteOp) (m : Bytes) :
    observe i m ops = observe i m (prune out ops) :=
  prune_trace out i live ops m m (fun _ _ => rfl)

/-- At a single point an allocation into n slots injects the live variables
into [0,n). This gives a lower bound independent of the chosen coloring. -/
theorem slot_peak_lower_bound {α : Type} (atPoint : α → Prop) (active : List α)
    (nd : active.Nodup) (all : ∀ x ∈ active, atPoint x)
    (slot : α → Nat) (n : Nat) (within : ∀ x ∈ active, slot x < n)
    (safe : ∀ x y, atPoint x → atPoint y → x ≠ y → slot x ≠ slot y) :
    active.length ≤ n := by
  have unique : (active.map slot).Nodup := by
    unfold List.Nodup at *
    rw [List.pairwise_map]
    exact nd.imp_of_mem (fun ha hb ne => safe _ _ (all _ ha) (all _ hb) ne)
  have sub : (active.map slot) ⊆ List.range n := by
    intro a h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (within x hx)
  simpa using unique.length_le_of_subset sub

/-- Independently of holes in a lifetime, ending the old envelope before
the new one starts excludes every simultaneous use, including dead writes. -/
theorem slot_reuse_envelopes (left right : Nat → Prop) (finish start : Nat)
    (oldBound : ∀ t, left t → t < finish) (newBound : ∀ t, right t → start ≤ t)
    (reuse : finish ≤ start) : ∀ t, ¬(left t ∧ right t) := by
  rintro t ⟨hl, hr⟩
  have := oldBound t hl
  have := newBound t hr
  omega

/-- A proposed assignment can be checked one envelope at a time. For
each slot, its frontier bounds *all* previously assigned end points. -/
theorem slot_frontier_step (old : Nat → Nat → Prop) (frontier : Nat → Nat)
    (bounded : ∀ s t, old s t → t < frontier s)
    (slot start finish : Nat) (free : frontier slot ≤ start)
    (valid : start ≤ finish) :
    (∀ t, start ≤ t → t < finish → ¬old slot t) ∧
    (∀ s t, old s t ∨ (s = slot ∧ start ≤ t ∧ t < finish) →
      t < if s = slot then finish else frontier s) := by
  constructor
  · intro t ht _ h
    have := bounded slot t h
    omega
  · intro s t h
    rcases h with h | ⟨rfl, _, h⟩
    · have := bounded s t h
      split
      · subst s
        omega
      · assumption
    · simpa using h

/-- Separating envelopes suffices for the actual live-in, live-out and
definition sets, which may have holes. Used by shared_write and shared_trace. -/
theorem slot_envelope_separation (start finish : Nat → Nat) (slot : Loc)
    (points : Nat → Live)
    (contains : ∀ t i, points t i → start i ≤ t ∧ t < finish i)
    (ordered : ∀ i j, i ≠ j → slot i = slot j →
      finish i ≤ start j ∨ finish j ≤ start i) :
    ∀ t, separated slot (points t) := by
  intro t i j hi hj h
  by_cases same : i = j
  · exact same
  · have := contains t i hi
    have := contains t j hj
    have := ordered i j same h
    omega

/-- Equality of the verified slot count and a witnessed point pressure
certifies a global minimum, even against assignments in unrelated orders. -/
theorem slot_certified_optimal (points : Nat → Live) (t : Nat) (users : List Nat)
    (nd : users.Nodup) (actual : ∀ i ∈ users, points t i)
    (chosen : Loc) (n : Nat) (valid : ∀ p, separated chosen (points p))
    (range : ∀ i p, points p i → chosen i < n) (peak : users.length = n) :
    (∀ p, separated chosen (points p)) ∧
    (∀ i p, points p i → chosen i < n) ∧
    (∀ (alternative : Loc) (m : Nat), (∀ p, separated alternative (points p)) →
      (∀ i p, points p i → alternative i < m) → n ≤ m) := by
  refine ⟨valid, range, ?_⟩
  intro alt m sep within
  rw [← peak]
  exact slot_peak_lower_bound _ users nd actual alt m
    (fun i hi => within i t (actual i hi))
    (fun i j hi hj ne eq => ne (sep t i j hi hj eq))

/-- For nonincreasing weights, inserting a new maximum does not
reduce the value of any fixed-size prefix. -/
theorem bp_prepend_max (xs : List Nat) (x n : Nat)
    (largest : ∀ y ∈ xs, x ≥ y) :
    (xs.take n).sum ≤ ((x :: xs).take n).sum := by
  cases n with
  | zero => simp
  | succ n =>
    rw [List.take_succ_cons, List.sum_cons]
    by_cases h : n < xs.length
    · rw [List.take_succ_eq_append_getElem h, List.sum_append]
      have hx := largest _ (List.getElem_mem h)
      simp only [List.sum_cons, List.sum_nil, Nat.add_zero]
      omega
    · rw [List.take_of_length_le (show xs.length ≤ n+1 by omega),
          List.take_of_length_le (show xs.length ≤ n by omega)]
      omega

/-- An arbitrary subset, listed in the original weight order, cannot
outscore the highest n weights of its class. Equal weights are allowed. -/
theorem bp_prefix_bound {xs ys : List Nat} (sub : ys.Sublist xs)
    (sorted : xs.Pairwise (· ≥ ·)) (n : Nat) (capacity : ys.length ≤ n) :
    ys.sum ≤ (xs.take n).sum := by
  induction sub generalizing n with
  | slnil => simp
  | @cons small large x _ ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp sorted
    exact Nat.le_trans (ih tail n capacity) (bp_prepend_max large x n head)
  | cons_cons x _ ih =>
    cases n with
    | zero => simp at capacity
    | succ n =>
      rw [List.sum_cons, List.take_succ_cons, List.sum_cons]
      exact Nat.add_le_add_left (ih (List.pairwise_cons.mp sorted).2 n
        (by simpa using capacity)) _

/-- The compact BP window has one-word and two-word candidates. Checking
every feasible count of two-word slots and filling with the top remaining
one-word slots yields an upper bound against *all* fitting subsets. -/
theorem bp_window_optimal (ones twos : List Nat)
    (order1 : ones.Pairwise (· ≥ ·)) (order2 : twos.Pairwise (· ≥ ·))
    (capacity score : Nat)
    (checked : ∀ j, j ≤ twos.length → 2 * j ≤ capacity →
      (ones.take (capacity - 2 * j)).sum + (twos.take j).sum ≤ score)
    (small large : List Nat) (one : small.Sublist ones) (two : large.Sublist twos)
    (fits : small.length + 2 * large.length ≤ capacity) :
    small.sum + large.sum ≤ score := by
  exact Nat.le_trans
    (Nat.add_le_add (bp_prefix_bound one order1 (capacity - 2 * large.length) (by omega))
      (bp_prefix_bound two order2 large.length (Nat.le_refl _)))
    (checked large.length two.length_le (by omega))

/-- Every byte of a fully covered slot is addressable with a signed
byte displacement from BP. This includes the -128 endpoint. -/
theorem bp_disp8_all_bytes (frame words byte : Nat) (base : frame ≤ 128)
    (budget : words ≤ (128 - frame) / 2) (inside : byte < 2 * words) :
    (-128 : Int) ≤ (byte : Int) - (frame + 2 * words : Nat) ∧
      (byte : Int) - (frame + 2 * words : Nat) < 0 := by
  omega

/-- Permuting fully word-padded, statically aligned slots preserves
the base offset for every trailing large or dynamically aligned slot. -/
theorem bp_scratch_unchanged (frame : Nat) (before after : List Nat)
    (reorder : before.Perm after) :
    frame + 2 * before.sum = frame + 2 * after.sum := by
  induction reorder with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons]; omega
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ ih ih' => exact ih.trans ih'

/-- Even when use counters saturate individually, no aggregation of a
u32-indexed set of u32 counts can overflow the u64 prefix sums. -/
theorem bp_weight_fits_u64 (weights : List Nat)
    (count : weights.length ≤ 2^32) (each : ∀ w ∈ weights, w < 2^32) :
    weights.sum < 2^64 := by
  have bound (ws : List Nat) (ok : ∀ w ∈ ws, w < 2^32) :
      ws.sum ≤ ws.length * (2^32 - 1) := by
    induction ws with
    | nil => simp
    | cons w rest ih =>
      have hw := ok w (by simp)
      have hr := ih (fun y hy => ok y (by simp [hy]))
      rw [List.sum_cons, List.length_cons]
      omega
  have := bound weights each
  omega

/-- The profit of a register promotion over a half-open lifetime.
The other register and all multi-run allocations are fixed during a sweep. -/
structure Offer where
  start : Nat
  finish : Nat
  gain : Nat

def fitsFrom (limit : Nat) : Nat → List Offer → Prop
  | t, [] => t ≤ limit
  | t, x :: xs => t ≤ x.start ∧ x.start < x.finish ∧ fitsFrom limit x.finish xs

def registerProfit (xs : List Offer) : Nat := (xs.map Offer.gain).sum

/-- The monotone prefix values form a potential. Every feasible register
schedule, even one never visited by the search, is bounded by its rise. -/
theorem register_schedule_bound (jobs : List Offer) (p : Nat → Nat)
    (mon : ∀ i j, i ≤ j → p i ≤ p j)
    (covers : ∀ x ∈ jobs, p x.start + x.gain ≤ p x.finish)
    (limit t : Nat) (xs : List Offer) (sub : xs ⊆ jobs)
    (ok : fitsFrom limit t xs) :
    p t + registerProfit xs ≤ p limit := by
  induction xs generalizing t with
  | nil => simpa [registerProfit] using mon t limit ok
  | cons x xs ih =>
    obtain ⟨ht, _, more⟩ := ok
    have ht' := mon t x.start ht
    have step := covers x (sub (by simp))
    have tail := ih x.finish (fun _ h => sub (List.mem_cons_of_mem _ h)) more
    simp only [registerProfit, List.map_cons, List.sum_cons] at *
    omega

/-- When the reconstruction realizes that bound, no disjoint subset of
the admissible jobs can have a greater score on this register. -/
theorem register_schedule_optimal (jobs : List Offer) (p : Nat → Nat)
    (mon : ∀ i j, i ≤ j → p i ≤ p j)
    (covers : ∀ x ∈ jobs, p x.start + x.gain ≤ p x.finish)
    (limit : Nat) (chosen : List Offer) (members : chosen ⊆ jobs)
    (ok : fitsFrom limit 0 chosen) (tight : p 0 + registerProfit chosen = p limit) :
    chosen ⊆ jobs ∧ fitsFrom limit 0 chosen ∧
    ∀ ys, ys ⊆ jobs → fitsFrom limit 0 ys → registerProfit ys ≤ registerProfit chosen := by
  refine ⟨members, ok, ?_⟩
  intro ys sub fit
  have := register_schedule_bound jobs p mon covers limit 0 ys sub fit
  omega

/-- Non-regression in both static and weighted merits composes with
the frozen allocations, even if the two goals use different units. -/
theorem register_pareto (old new fixed : Nat × Nat)
    (primary : old.1 ≤ new.1) (secondary : old.2 ≤ new.2)
    (strict : old ≠ new) :
    fixed.1 + old.1 ≤ fixed.1 + new.1 ∧ fixed.2 + old.2 ≤ fixed.2 + new.2 ∧
    (fixed.1 + old.1 < fixed.1 + new.1 ∨ fixed.2 + old.2 < fixed.2 + new.2) := by
  have different : old.1 ≠ new.1 ∨ old.2 ≠ new.2 := by
    by_cases h : old.1 = new.1
    · exact Or.inr (fun h' => strict (Prod.ext h h'))
    · exact Or.inl h
  omega

/-- With jobs sorted by start, a register is ready at index d precisely
when the next job index is at least d. Both busy means all intervening
jobs are forced skips. Drop the identity of a released occupant. -/
def pairPrice (p : Nat → Nat → Nat → Nat) (i d s : Nat) : Nat :=
  let t := max i (min d s)
  p t (max t d) (max t s)

theorem pair_forced_skip (p : Nat → Nat → Nat → Nat) (i d s : Nat)
    (hd : i < d) (hs : i < s) :
    pairPrice p i d s = pairPrice p (i + 1) d s := by
  have h : max i (min d s) = max (i + 1) (min d s) := by omega
  simp only [pairPrice, h]

theorem pair_free_history (p : Nat → Nat → Nat → Nat) (i d s : Nat)
    (hd : d ≤ i) (hs : s ≤ i) : pairPrice p i d s = p i i i := by
  dsimp [pairPrice]
  rw [show max i (min d s) = i by omega,
      show max i d = i by omega, show max i s = i by omega]

/-- The two active release indices suffice to describe the future. -/
structure RegisterJobs where
  count : Nat
  release : Nat → Nat
  di : Nat → Nat
  si : Nat → Nat
  allowD : Nat → Prop
  allowS : Nat → Prop

def knownRelease (j : RegisterJobs) (i d : Nat) : Prop :=
  d ≤ i ∨ ∃ h, h < i ∧ j.release h = d

/-- Any sequence of spills, DI choices and SI choices. Each job is used
at most once. Either register can be unavailable for a given job. -/
inductive PairPlan (j : RegisterJobs) : Nat → Nat → Nat → Nat → Prop
  | done (d s) : PairPlan j j.count d s 0
  | spill {i d s score} (early : i < j.count)
      (rest : PairPlan j (i+1) d s score) : PairPlan j i d s score
  | takeD {i d s score} (early : i < j.count) (ok : j.allowD i) (ready : d ≤ i)
      (rest : PairPlan j (i+1) (j.release i) s score) :
      PairPlan j i d s (j.di i + score)
  | takeS {i d s score} (early : i < j.count) (ok : j.allowS i) (ready : s ≤ i)
      (rest : PairPlan j (i+1) d (j.release i) score) :
      PairPlan j i d s (j.si i + score)

/-- The checker needs only the rows with at least one idle register.
Every other state is accounted for by pair_forced_skip. -/
def pairCover (j : RegisterJobs) (p : Nat → Nat → Nat → Nat) : Prop :=
  ∀ i d s, i < j.count → knownRelease j i d → knownRelease j i s →
    (d ≤ i ∨ s ≤ i) →
      pairPrice p (i+1) d s ≤ pairPrice p i d s ∧
      (j.allowD i → d ≤ i →
        j.di i + pairPrice p (i+1) (j.release i) s ≤ pairPrice p i d s) ∧
      (j.allowS i → s ≤ i →
        j.si i + pairPrice p (i+1) d (j.release i) ≤ pairPrice p i d s)

theorem release_preserved (j : RegisterJobs) (i d : Nat) (h : knownRelease j i d) :
    knownRelease j (i+1) d := by
  rcases h with h | ⟨k, hk, he⟩
  · exact Or.inl (by omega)
  · exact Or.inr ⟨k, by omega, he⟩

/-- A certificate bounds arbitrary two-register traces by induction over
the choices. The terminal value is a natural number. -/
theorem pair_upper_bound (j : RegisterJobs) (p : Nat → Nat → Nat → Nat)
    (bounds : pairCover j p) (i d s gain : Nat) (plan : PairPlan j i d s gain)
    (hd : knownRelease j i d) (hs : knownRelease j i s) :
    gain ≤ pairPrice p i d s := by
  induction plan with
  | done => exact Nat.zero_le _
  | @spill i d s score early _ ih =>
    have tail := ih (release_preserved j i d hd) (release_preserved j i s hs)
    by_cases free : d ≤ i ∨ s ≤ i
    · exact Nat.le_trans tail (bounds i d s early hd hs free).1
    · rw [pair_forced_skip p i d s (by omega) (by omega)]
      exact tail
  | @takeD i d s score early ok ready _ ih =>
    have tail := ih (Or.inr ⟨i, by omega, rfl⟩) (release_preserved j i s hs)
    have step := (bounds i d s early hd hs (Or.inl ready)).2.1 ok ready
    omega
  | @takeS i d s score early ok ready _ ih =>
    have tail := ih (release_preserved j i d hd) (Or.inr ⟨i, by omega, rfl⟩)
    have step := (bounds i d s early hd hs (Or.inr ready)).2.2 ok ready
    omega

/-- In a checked region the reconstructed plan attains the largest legal
gain across both registers, including assignments that swap their roles. -/
theorem pair_plan_optimal (j : RegisterJobs) (p : Nat → Nat → Nat → Nat)
    (bounds : pairCover j p) (score : Nat) (plan : PairPlan j 0 0 0 score)
    (tight : score = pairPrice p 0 0 0) :
    PairPlan j 0 0 0 score ∧ ∀ alt, PairPlan j 0 0 0 alt → alt ≤ score := by
  refine ⟨plan, ?_⟩
  intro alt other
  rw [tight]
  exact pair_upper_bound j p bounds _ _ _ _ other (Or.inl (Nat.le_refl _))
    (Or.inl (Nat.le_refl _))

/-- A checked binary-search boundary is sufficient to test non-overlap
against every later start, including adjacent lifetimes and equal starts. -/
theorem release_iff_disjoint (start : Nat → Nat) (count finish release : Nat)
    (sorted : ∀ a b, a ≤ b → b < count → start a ≤ start b)
    (inside : release ≤ count)
    (first : release < count → finish ≤ start release)
    (prev : 0 < release → start (release - 1) < finish)
    (i : Nat) (hi : i < count) : release ≤ i ↔ finish ≤ start i := by
  constructor
  · intro h
    exact Nat.le_trans (first (by omega)) (sorted release i h hi)
  · intro h
    by_cases h' : release ≤ i
    · exact h'
    · have := prev (by omega)
      have := sorted i (release - 1) (by omega) (by omega)
      omega

/-- With DI free, only the SI release matters. -/
theorem pair_free_di (p : Nat → Nat → Nat → Nat) (i d s : Nat) (hd : d ≤ i) :
    pairPrice p i d s = p i i (max i s) := by
  dsimp [pairPrice]
  rw [show max i (min d s) = i by omega, show max i d = i by omega]

/-- With SI free, only the DI release matters. -/
theorem pair_free_si (p : Nat → Nat → Nat → Nat) (i d s : Nat) (hs : s ≤ i) :
    pairPrice p i d s = p i (max i d) i := by
  dsimp [pairPrice]
  rw [show max i (min d s) = i by omega, show max i s = i by omega]

/-- Width at the call site, independently for each index register. -/
inductive SaveWidth where
  | dead | word | dword

abbrev IndexValue := BitVec 16 × BitVec 16
abbrev SavedStack := List (BitVec 16)

def saveIndex (w : SaveWidth) (old : IndexValue) (s : SavedStack) : SavedStack :=
  match w with
  | .dead => s
  | .word => old.1 :: s
  | .dword => old.1 :: old.2 :: s

def restoreIndex (w : SaveWidth) (after : IndexValue) (s : SavedStack) :
    IndexValue × SavedStack :=
  match w, s with
  | .word, lo :: rest => ((lo, after.2), rest)
  | .dword, lo :: hi :: rest => ((lo, hi), rest)
  | _, _ => (after, s)

def liveParts (w : SaveWidth) (before after : IndexValue) : Prop :=
  match w with
  | .dead => True
  | .word => after.1 = before.1
  | .dword => after = before

/-- Save DI then SI, let the callee replace both registers arbitrarily
while preserving the caller's stack, and restore in reverse order. -/
theorem call_live_widths (di si : SaveWidth) (a b x y : IndexValue) (s : SavedStack) :
    let stack := saveIndex si b (saveIndex di a s)
    let restoredS := restoreIndex si y stack
    let restoredD := restoreIndex di x restoredS.2
    liveParts si b restoredS.1 ∧ liveParts di a restoredD.1 ∧ restoredD.2 = s := by
  cases di <;> cases si <;> simp [liveParts, saveIndex, restoreIndex]

/-- The upper half of ESI survives a sequence of word-only index
operations. A single saved stack word then suffices for the entire ESI. -/
theorem scratch_index_word (before after : IndexValue) (s : SavedStack)
    (onlyLow : after.2 = before.2) :
    restoreIndex .word after (saveIndex .word before s) = (before,s) := by
  simp [restoreIndex, saveIndex, onlyLow]

/-- No smaller prefix than the two saved words suffices for an arbitrary
call when the high word is live. -/
theorem index_wide_needs_both (before after : IndexValue) (s : SavedStack)
    (changed : after.2 ≠ before.2) :
    ¬ liveParts .dword before
      (restoreIndex .word after (saveIndex .word before s)).1 := by
  intro h
  apply changed
  change (before.1, after.2) = before at h
  have eq := congrArg Prod.snd h
  exact eq

def stackWords : SaveWidth → Nat
  | .dead => 0
  | .word => 1
  | .dword => 2

theorem saved_stack_cost (di si : SaveWidth) (a b : IndexValue) (s : SavedStack) :
    (saveIndex si b (saveIndex di a s)).length =
      s.length + stackWords di + stackWords si := by
  cases di <;> cases si <;> simp [saveIndex, stackWords]

end Rust16Formal.Storage
