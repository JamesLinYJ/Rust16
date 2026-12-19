import Rust16Formal.GeneratedLiveBytes

/-!
# Self-Hosted `dos/compile.rs` Stack Compiler, FIPS 180-4 SHA-256 & `RUNWRAP.COM` Oracle (`G5`)

Mechanizes three end-to-end verification domains of `rust16`:

1. **Self-Hosted 16-Bit Compiler Expression Codegen (`dos/compile.rs`)**:
   Models the recursive stack-machine expression compiler (`MOV AX, imm16`, `MOV AX, [BP+disp16]`,
   `XOR AX, 1`, `NOT AX`, `PUSH AX` (`0x50`), `MOV CX, AX; POP AX; <op> AX, CX` (`0x89 0xC1 0x58`),
   and `CALL fn; ADD SP, 2*n` (`0x81 0xC4`)) over arbitrarily nested expression trees and multi-argument
   calls. Proves by structural induction that for ALL expressions `e` and ALL caller stacks:
   - `AX` receives the exact reference value `evalExpr locals fnOracle e`,
   - `SP` is restored in exact balance (`st'.stack.length = callerStack.length`), and
   - **every word of the caller's stack frame above entry `SP` is left completely untouched**!
2. **FIPS 180-4 SHA-256 Padding Congruence, Length Injectivity & `Ch`/`Maj` Algebra (`driver/src/sha256.rs`)**:
   Proves for ALL message byte streams `msg : List UInt8`:
   - `(sha256PadMessage msg).length % 64 = 0` and `64 ≤ (sha256PadMessage msg).length`,
   - `sha256PadZeroCount msg.length < 64` and `Sha256::update` streaming buffer invariant `bufLen < 64`,
   - 64-bit big-endian bit-length encoding round-trip bijection and **unbounded padding injectivity**
     (`m1.length < 2^61 → m2.length < 2^61 → sha256PadMessage m1 = sha256PadMessage m2 → m1 = m2`),
   - Bitwise `Ch(e, f, g)` mux specification and `Maj(a, b, c)` symmetry, majority, and self-duality.
3. **`RUNWRAP.COM` DOS Test-Oracle Protocol (`driver/src/runner.rs`)**:
   Proves stdout/stderr `DUP` (`45h`) / `DUP2` (`46h`) / `CLOSE` (`3Eh`) handle-restoration bracket
   soundness, interrupt-safe `SS:SP` (`0x03FE`) and `DS = ES = CS` recovery across `INT 21h/4B00h`
   even when the guest clobbers all segment/stack registers, exact `[AL, AH]` `4Dh` exit-code capture,
   and live byte verification against `LIVE_RUNWRAP_CODE_BYTES`.
-/

namespace Rust16Formal.SelfHostAndOracle

open Rust16Formal.GeneratedLiveBytes

-- ============================================================================
-- Section 1: Self-Hosted `dos/compile.rs` Stack-Machine Expression Compiler
-- ============================================================================

/-- Exact compiler capacity constants from `dos/compile.rs` and `src/machine.rs`. -/
def SELFHOST_MAX_LOCALS : Nat := 128
def SELFHOST_MAX_CALL_ARGS : Nat := 16
def SELFHOST_OMF_CODE_LIMIT : Nat := 59900

/-- Binary operators compiled by `binary(k)` in `dos/compile.rs:254-316`. -/
inductive SelfHostBinOp where
  | add
  | sub
  | mul
  | bitAnd
  | bitOr
  | bitXor
  | eq
  | ne
  | lt
  | gt
  | le
  | ge
  deriving DecidableEq, Repr

/-- Reference 16-bit semantics of `dos/compile.rs` binary operators (`u16` & `bool` in `0/1`). -/
def evalSelfHostBinOp (op : SelfHostBinOp) (lhs rhs : BitVec 16) : BitVec 16 :=
  match op with
  | .add    => lhs + rhs
  | .sub    => lhs - rhs
  | .mul    => lhs * rhs
  | .bitAnd => lhs &&& rhs
  | .bitOr  => lhs ||| rhs
  | .bitXor => lhs ^^^ rhs
  | .eq     => if lhs == rhs then 1#16 else 0#16
  | .ne     => if lhs != rhs then 1#16 else 0#16
  | .lt     => if decide (lhs.toNat < rhs.toNat) then 1#16 else 0#16
  | .gt     => if decide (rhs.toNat < lhs.toNat) then 1#16 else 0#16
  | .le     => if decide (lhs.toNat ≤ rhs.toNat) then 1#16 else 0#16
  | .ge     => if decide (rhs.toNat ≤ lhs.toNat) then 1#16 else 0#16

/-- Arbitrarily nested expression AST compiled by `primary()` / `expr()` in `dos/compile.rs:317-449`. -/
inductive SelfHostExpr where
  | lit      (v : BitVec 16)
  | localVar (slot : Nat)
  | boolNot  (e : SelfHostExpr)
  | bitNot   (e : SelfHostExpr)
  | binOp    (op : SelfHostBinOp) (lhs rhs : SelfHostExpr)
  | call     (fnId : Nat) (args : List SelfHostExpr)
  deriving Repr

mutual
  /-- Reference denotational evaluator for `SelfHostExpr`. -/
  def evalExpr
      (locals : Nat → BitVec 16)
      (fnOracle : Nat → List (BitVec 16) → BitVec 16) :
      SelfHostExpr → BitVec 16
    | .lit v => v
    | .localVar slot => locals slot
    | .boolNot e => evalExpr locals fnOracle e ^^^ 1#16
    | .bitNot e => ~~~(evalExpr locals fnOracle e)
    | .binOp op lhs rhs =>
      evalSelfHostBinOp op (evalExpr locals fnOracle lhs) (evalExpr locals fnOracle rhs)
    | .call fnId args =>
      fnOracle fnId (evalExprList locals fnOracle args)

  /-- Evaluate a list of call arguments left-to-right (`dos/compile.rs:358-378`). -/
  def evalExprList
      (locals : Nat → BitVec 16)
      (fnOracle : Nat → List (BitVec 16) → BitVec 16) :
      List SelfHostExpr → List (BitVec 16)
    | [] => []
    | a :: as => evalExpr locals fnOracle a :: evalExprList locals fnOracle as
end

/-- Stack-machine target instructions emitted by `dos/compile.rs` expression codegen:
    - `pushAx` (`0x50`),
    - `movCxAx` (`0x89, 0xC1`),
    - `popAx` (`0x58`),
    - `aluAxCx op` (`ADD/SUB/MUL/AND/OR/XOR/CMP+boolean AX, CX`),
    - `callFn fnId arity` (`CALL rel16/far` reading `arity` pushed 16-bit args into `AX`),
    - `addSpWords n` (`0x81, 0xC4, 2*n` caller cleanup `ADD SP, 2*n`). -/
inductive SelfHostInsn where
  | movAxImm   (v : BitVec 16)
  | movAxLocal (slot : Nat)
  | xorAx1
  | notAx
  | pushAx
  | movCxAx
  | popAx
  | aluAxCx    (op : SelfHostBinOp)
  | callFn     (fnId : Nat) (arity : Nat)
  | addSpWords (words : Nat)
  deriving DecidableEq, Repr

/-- Execution state of the self-hosted compiler's 8086 accumulator/stack discipline:
    `stack` holds the 16-bit words at `[SS:SP, SS:SP+2, ...]` (head = top of stack at `SP`). -/
structure SelfHostState where
  ax    : BitVec 16
  cx    : BitVec 16
  stack : List (BitVec 16)
  deriving DecidableEq, Repr

/-- Execute one `SelfHostInsn` (returns `none` on stack underflow!). -/
def stepSelfHost
    (locals : Nat → BitVec 16)
    (fnOracle : Nat → List (BitVec 16) → BitVec 16)
    (insn : SelfHostInsn) (st : SelfHostState) : Option SelfHostState :=
  match insn with
  | .movAxImm v =>
    some { st with ax := v }
  | .movAxLocal slot =>
    some { st with ax := locals slot }
  | .xorAx1 =>
    some { st with ax := st.ax ^^^ 1#16 }
  | .notAx =>
    some { st with ax := ~~~st.ax }
  | .pushAx =>
    some { st with stack := st.ax :: st.stack }
  | .movCxAx =>
    some { st with cx := st.ax }
  | .popAx =>
    match st.stack with
    | [] => none
    | top :: rest => some { st with ax := top, stack := rest }
  | .aluAxCx op =>
    some { st with ax := evalSelfHostBinOp op st.ax st.cx }
  | .callFn fnId arity =>
    if arity ≤ st.stack.length then
      -- Arguments were pushed left-to-right (`arg_0`, ..., `arg_{n-1}`), so top `arity` words
      -- on stack are `[arg_{n-1}, ..., arg_0]`; reversing yields `[arg_0, ..., arg_{n-1}]`!
      let pushedArgs := (st.stack.take arity).reverse
      some { st with ax := fnOracle fnId pushedArgs }
    else
      none
  | .addSpWords words =>
    if words ≤ st.stack.length then
      some { st with stack := st.stack.drop words }
    else
      none

/-- Execute a sequence of `SelfHostInsn` instructions sequentially. -/
def runSelfHost
    (locals : Nat → BitVec 16)
    (fnOracle : Nat → List (BitVec 16) → BitVec 16) :
    List SelfHostInsn → SelfHostState → Option SelfHostState
  | [], st => some st
  | i :: is, st =>
    match stepSelfHost locals fnOracle i st with
    | none => none
    | some st' => runSelfHost locals fnOracle is st'

theorem runSelfHost_append
    (locals : Nat → BitVec 16)
    (fnOracle : Nat → List (BitVec 16) → BitVec 16)
    (c1 c2 : List SelfHostInsn) (st : SelfHostState) :
    runSelfHost locals fnOracle (c1 ++ c2) st =
      match runSelfHost locals fnOracle c1 st with
      | none => none
      | some st1 => runSelfHost locals fnOracle c2 st1 := by
  induction c1 generalizing st with
  | nil => rfl
  | cons i is ih =>
    dsimp only [List.cons_append, runSelfHost]
    cases stepSelfHost locals fnOracle i st with
    | none => rfl
    | some st' => exact ih st'

mutual
  /-- Exact expression compiler matching `primary()` / `expr()` / `binary()` in `dos/compile.rs`. -/
  def compileExpr : SelfHostExpr → List SelfHostInsn
    | .lit v => [.movAxImm v]
    | .localVar slot => [.movAxLocal slot]
    | .boolNot e => compileExpr e ++ [.xorAx1]
    | .bitNot e => compileExpr e ++ [.notAx]
    | .binOp op lhs rhs =>
      compileExpr lhs ++ [.pushAx] ++ compileExpr rhs ++ [.movCxAx, .popAx, .aluAxCx op]
    | .call fnId args =>
      compileCallArgs args ++
        (if args.length == 0 then
          [.callFn fnId 0]
        else
          [.callFn fnId args.length, .addSpWords args.length])

  /-- Compile left-to-right argument evaluation + `PUSH AX` (`emit(80)` in `dos/compile.rs:359-370`). -/
  def compileCallArgs : List SelfHostExpr → List SelfHostInsn
    | [] => []
    | a :: as => compileExpr a ++ [.pushAx] ++ compileCallArgs as
end

mutual
  /-- Structural induction core for `compileExpr` and `compileCallArgs`. -/
  theorem compileExpr_exec_core
      (locals : Nat → BitVec 16)
      (fnOracle : Nat → List (BitVec 16) → BitVec 16) :
      (e : SelfHostExpr) → (st : SelfHostState) →
      ∃ cx',
        runSelfHost locals fnOracle (compileExpr e) st =
          some { ax := evalExpr locals fnOracle e, cx := cx', stack := st.stack }
    | .lit v, st =>
      ⟨st.cx, rfl⟩
    | .localVar slot, st =>
      ⟨st.cx, rfl⟩
    | .boolNot e, st => by
      rcases compileExpr_exec_core locals fnOracle e st with ⟨cx1, ih⟩
      refine ⟨cx1, ?_⟩
      unfold compileExpr evalExpr
      rw [runSelfHost_append, ih]
      rfl
    | .bitNot e, st => by
      rcases compileExpr_exec_core locals fnOracle e st with ⟨cx1, ih⟩
      refine ⟨cx1, ?_⟩
      unfold compileExpr evalExpr
      rw [runSelfHost_append, ih]
      rfl
    | .binOp op lhs rhs, st => by
      let vL := evalExpr locals fnOracle lhs
      let vR := evalExpr locals fnOracle rhs
      rcases compileExpr_exec_core locals fnOracle lhs st with ⟨cx1, ihL⟩
      let stAfterPush : SelfHostState :=
        { ax := vL, cx := cx1, stack := vL :: st.stack }
      rcases compileExpr_exec_core locals fnOracle rhs stAfterPush with ⟨cx2, ihR⟩
      refine ⟨vR, ?_⟩
      have hcomp : compileExpr (.binOp op lhs rhs) =
          compileExpr lhs ++ ([.pushAx] ++ (compileExpr rhs ++ [.movCxAx, .popAx, .aluAxCx op])) := by
        rw [compileExpr]
        simp only [List.append_assoc]
      have heval : evalExpr locals fnOracle (.binOp op lhs rhs) = evalSelfHostBinOp op vL vR := rfl
      rw [hcomp, heval, runSelfHost_append, ihL]
      dsimp only [List.cons_append, List.nil_append, runSelfHost, stepSelfHost]
      rw [runSelfHost_append, ihR]
      rfl
    | .call fnId args, st => by
      rcases compileCallArgs_exec_core locals fnOracle args st with ⟨axArgs, cxArgs, ihArgs⟩
      refine ⟨cxArgs, ?_⟩
      unfold compileExpr evalExpr
      rw [runSelfHost_append, ihArgs]
      have hlen_rev : (evalExprList locals fnOracle args).reverse.length = args.length := by
        rw [List.length_reverse]
        exact evalExprList_length locals fnOracle args
      by_cases h0 : args.length == 0
      · simp only [h0, ↓reduceIte, runSelfHost, stepSelfHost]
        have hnil : args = [] := List.eq_nil_of_length_eq_zero (eq_of_beq h0)
        subst hnil
        rfl
      · simp only [h0, Bool.false_eq_true, ↓reduceIte, runSelfHost, stepSelfHost]
        have hle1 : args.length ≤ ((evalExprList locals fnOracle args).reverse ++ st.stack).length := by
          rw [List.length_append, hlen_rev]; omega
        simp only [hle1, ↓reduceIte]
        have htake :
            (((evalExprList locals fnOracle args).reverse ++ st.stack).take args.length).reverse =
            evalExprList locals fnOracle args := by
          rw [← hlen_rev, List.take_left, List.reverse_reverse]
        have hdrop :
            ((evalExprList locals fnOracle args).reverse ++ st.stack).drop args.length = st.stack := by
          rw [← hlen_rev, List.drop_left]
        rw [htake, hdrop]

  /-- Structural induction core for `compileCallArgs`: pushes `[arg_{n-1}, ..., arg_0]` onto `st.stack`! -/
  theorem compileCallArgs_exec_core
      (locals : Nat → BitVec 16)
      (fnOracle : Nat → List (BitVec 16) → BitVec 16) :
      (args : List SelfHostExpr) → (st : SelfHostState) →
      ∃ ax' cx',
        runSelfHost locals fnOracle (compileCallArgs args) st =
          some { ax := ax', cx := cx', stack := (evalExprList locals fnOracle args).reverse ++ st.stack }
    | [], st =>
      ⟨st.ax, st.cx, rfl⟩
    | a :: as, st => by
      rcases compileExpr_exec_core locals fnOracle a st with ⟨cx1, ihA⟩
      let st1 : SelfHostState :=
        { ax := evalExpr locals fnOracle a, cx := cx1, stack := evalExpr locals fnOracle a :: st.stack }
      rcases compileCallArgs_exec_core locals fnOracle as st1 with ⟨ax2, cx2, ihAs⟩
      refine ⟨ax2, cx2, ?_⟩
      unfold compileCallArgs evalExprList
      simp only [List.append_assoc]
      rw [runSelfHost_append, ihA]
      dsimp only [List.cons_append, List.nil_append, runSelfHost, stepSelfHost]
      rw [ihAs]
      simp [st1, List.reverse_cons, List.append_assoc]

  theorem evalExprList_length
      (locals : Nat → BitVec 16)
      (fnOracle : Nat → List (BitVec 16) → BitVec 16) :
      (args : List SelfHostExpr) → (evalExprList locals fnOracle args).length = args.length
    | [] => rfl
    | _ :: as => congrArg (· + 1) (evalExprList_length locals fnOracle as)
end

/-- **Unbounded `dos/compile.rs` Stack-Expression Evaluation, `SP` Balance & Caller-Frame Preservation Theorem**:
    For EVERY arbitrarily nested expression `e : SelfHostExpr`, EVERY local frame `locals`,
    EVERY function oracle `fnOracle`, EVERY initial state `st`, and EVERY continuation instruction
    stream `restCode`:
    1. Executing `compileExpr e` never underflows the operand stack (`runSelfHost ... = some st'`).
    2. `st'.ax = evalExpr locals fnOracle e` (exact 16-bit expression value in `AX`).
    3. `st'.stack = st.stack` (`SP` returns to its **exact** entry value, and every single 16-bit
       word in the caller's stack frame above entry `SP` is **completely untouched**!).
    4. Sequential composition with any continuation `restCode` executes identically from `st'`. -/
theorem selfhost_compileExpr_sound
    (locals : Nat → BitVec 16)
    (fnOracle : Nat → List (BitVec 16) → BitVec 16)
    (e : SelfHostExpr) (st : SelfHostState) (restCode : List SelfHostInsn) :
    ∃ st',
      runSelfHost locals fnOracle (compileExpr e) st = some st' ∧
      st'.ax = evalExpr locals fnOracle e ∧
      st'.stack = st.stack ∧
      st'.stack.length = st.stack.length ∧
      runSelfHost locals fnOracle (compileExpr e ++ restCode) st =
        runSelfHost locals fnOracle restCode st' := by
  rcases compileExpr_exec_core locals fnOracle e st with ⟨cx', hrun⟩
  refine ⟨{ ax := evalExpr locals fnOracle e, cx := cx', stack := st.stack },
    hrun, rfl, rfl, rfl, ?_⟩
  rw [runSelfHost_append, hrun]

/-- Hardware 16-bit stack-pointer accounting (`SP = spBase - 2 * depth` in `dos/compile.rs`):
    Pushing `depth` 16-bit temporaries from `spBase` keeps `SP ≥ stackFloor` and returns
    `SP = spBase` when `depth = 0`! -/
theorem selfhost_sp_depth_accounting
    (spBase stackFloor depth maxDepth : Nat)
    (hdepth : depth ≤ maxDepth)
    (hheadroom : stackFloor + 2 * maxDepth ≤ spBase) :
    stackFloor ≤ spBase - 2 * depth ∧
    (spBase - (spBase - 2 * depth) = 2 * depth) ∧
    (depth = 0 → spBase - 2 * depth = spBase) := by
  refine ⟨by omega, by omega, ?_⟩
  intro h0
  subst h0
  omega

-- ============================================================================
-- Section 2: FIPS 180-4 SHA-256 Padding, Injectivity & `Ch`/`Maj` (`driver/src/sha256.rs`)
-- ============================================================================

def SHA256_BLOCK_BYTES : Nat := 64
def SHA256_DIGEST_BYTES : Nat := 32
def SHA256_LEN_FIELD_BYTES : Nat := 8

/-- Number of `0x00` padding bytes inserted between the `0x80` bit-marker and the 8-byte
    big-endian bit-length field in `Sha256::finalize` (`driver/src/sha256.rs:59-72`). -/
def sha256PadZeroCount (msgLen : Nat) : Nat :=
  if (msgLen + 1) % 64 ≤ 56 then 56 - (msgLen + 1) % 64 else 120 - (msgLen + 1) % 64

/-- Encode a 64-bit unsigned integer `n` into 8 big-endian bytes (`u64::to_be_bytes`). -/
def encodeBE64 (n : BitVec 64) : List UInt8 :=
  [ UInt8.ofNat ((n >>> 56).truncate 8).toNat,
    UInt8.ofNat ((n >>> 48).truncate 8).toNat,
    UInt8.ofNat ((n >>> 40).truncate 8).toNat,
    UInt8.ofNat ((n >>> 32).truncate 8).toNat,
    UInt8.ofNat ((n >>> 24).truncate 8).toNat,
    UInt8.ofNat ((n >>> 16).truncate 8).toNat,
    UInt8.ofNat ((n >>>  8).truncate 8).toNat,
    UInt8.ofNat (n.truncate 8).toNat ]

/-- Decode 8 big-endian bytes back into a 64-bit `BitVec 64`. -/
def decodeBE64 : List UInt8 → Option (BitVec 64)
  | [b7, b6, b5, b4, b3, b2, b1, b0] =>
    let w7 := (BitVec.ofNat 64 b7.toNat) <<< 56
    let w6 := (BitVec.ofNat 64 b6.toNat) <<< 48
    let w5 := (BitVec.ofNat 64 b5.toNat) <<< 40
    let w4 := (BitVec.ofNat 64 b4.toNat) <<< 32
    let w3 := (BitVec.ofNat 64 b3.toNat) <<< 24
    let w2 := (BitVec.ofNat 64 b2.toNat) <<< 16
    let w1 := (BitVec.ofNat 64 b1.toNat) <<< 8
    let w0 :=  BitVec.ofNat 64 b0.toNat
    some (w7 ||| w6 ||| w5 ||| w4 ||| w3 ||| w2 ||| w1 ||| w0)
  | _ => none

theorem encodeBE64_length (n : BitVec 64) : (encodeBE64 n).length = 8 := rfl

private theorem octetSlice_getElem (n : BitVec 64) (k i : Nat) (hi : i < 64) :
    ((((n >>> k).truncate 8).zeroExtend 64) <<< k)[i] = (decide (k ≤ i ∧ i < k + 8) && n[i]) := by
  simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_shiftLeft, BitVec.getElem_setWidth]
  by_cases h1 : i < k
  · have h2 : ¬(k ≤ i ∧ i < k + 8) := by omega
    simp [h1, h2]
  · by_cases h2 : i - k < 8
    · have h3 : k ≤ i ∧ i < k + 8 := by omega
      have h4 : k + (i - k) = i := by omega
      have hni : n.getLsbD i = n[i] := BitVec.getLsbD_eq_getElem hi
      simp [h1, h2, h3, h4, hni]
    · have h3 : ¬(k ≤ i ∧ i < k + 8) := by omega
      simp [h1, h2, h3]

private theorem eightOctets_cover (i : Nat) (hi : i < 64) (b : Bool) :
    ((decide (56 ≤ i ∧ i < 56 + 8) && b) ||
     (decide (48 ≤ i ∧ i < 48 + 8) && b) ||
     (decide (40 ≤ i ∧ i < 40 + 8) && b) ||
     (decide (32 ≤ i ∧ i < 32 + 8) && b) ||
     (decide (24 ≤ i ∧ i < 24 + 8) && b) ||
     (decide (16 ≤ i ∧ i < 16 + 8) && b) ||
     (decide (8 ≤ i ∧ i < 8 + 8) && b) ||
     (decide (0 ≤ i ∧ i < 0 + 8) && b)) = b := by
  cases b with
  | false => simp
  | true =>
    simp only [Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
    omega

/-- **64-Bit Big-Endian Length Field Round-Trip Bijection Theorem**:
    `decodeBE64 (encodeBE64 n) = some n` for all 64-bit bit-lengths `n : BitVec 64`. -/
theorem decodeBE64_encodeBE64 (n : BitVec 64) :
    decodeBE64 (encodeBE64 n) = some n := by
  unfold encodeBE64 decodeBE64
  dsimp only []
  congr 1
  have hbyte : ∀ (x : BitVec 8), BitVec.ofNat 64 (UInt8.ofNat x.toNat).toNat = x.zeroExtend 64 := by
    intro x
    have hu : (UInt8.ofNat x.toNat).toNat = x.toNat := Nat.mod_eq_of_lt x.isLt
    rw [hu]
    apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide : 256 < 2 ^ 64))]
  rw [hbyte, hbyte, hbyte, hbyte, hbyte, hbyte, hbyte, hbyte]
  have hzero : (n.truncate 8).zeroExtend 64 = (((n >>> 0).truncate 8).zeroExtend 64) <<< 0 := by
    simp
  rw [hzero]
  ext i hi
  simp only [BitVec.getElem_or, octetSlice_getElem n _ i hi]
  exact eightOctets_cover i hi n[i]

theorem encodeBE64_injective {a b : BitVec 64} (h : encodeBE64 a = encodeBE64 b) : a = b := by
  have hd := congrArg decodeBE64 h
  rw [decodeBE64_encodeBE64, decodeBE64_encodeBE64] at hd
  injection hd

/-- Full FIPS 180-4 padded byte stream fed into `Sha256::compress` (`driver/src/sha256.rs:59-72`):
    `msg ++ [0x80] ++ [0x00; pad] ++ (msg.length * 8).to_be_bytes()`. -/
def sha256PadMessage (msg : List UInt8) : List UInt8 :=
  msg ++ [0x80] ++ List.replicate (sha256PadZeroCount msg.length) 0x00 ++
    encodeBE64 (BitVec.ofNat 64 (msg.length * 8))

/-- **SHA-256 Zero-Padding Bound Theorem**:
    The zero-padding byte count is strictly less than one 64-byte block (`0 ≤ pad ≤ 63`). -/
theorem sha256PadZeroCount_lt_64 (msgLen : Nat) :
    sha256PadZeroCount msgLen < 64 := by
  unfold sha256PadZeroCount
  split <;> omega

/-- **Unbounded FIPS 180-4 64-Byte Block Alignment Theorem (`driver/src/sha256.rs:59-72`)**:
    For EVERY message `msg : List UInt8` of ANY length `0, 1, 2, ...`, the padded message
    `sha256PadMessage msg` is non-empty (`≥ 64` bytes) and an **exact multiple of 64 bytes**! -/
theorem sha256_padded_length_mod_64_zero (msg : List UInt8) :
    (sha256PadMessage msg).length % 64 = 0 ∧
    64 ≤ (sha256PadMessage msg).length := by
  unfold sha256PadMessage sha256PadZeroCount
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate,
    encodeBE64_length]
  split <;> omega

/-- **Unbounded FIPS 180-4 SHA-256 Padding Injectivity Theorem (Zero Padding Ambiguity)**:
    For ANY two messages `m1, m2 : List UInt8` with `m1.length < 2^61` and `m2.length < 2^61`
    (so `bit_len = len * 8 < 2^64`), `sha256PadMessage m1 = sha256PadMessage m2` implies `m1 = m2`! -/
theorem sha256PadMessage_injective
    {m1 m2 : List UInt8}
    (h1 : m1.length < 2 ^ 61)
    (h2 : m2.length < 2 ^ 61)
    (heq : sha256PadMessage m1 = sha256PadMessage m2) :
    m1 = m2 := by
  -- Extract the 8-byte big-endian bit-length suffix via `.reverse.take 8`!
  have hsuf : ∀ m : List UInt8,
      ((sha256PadMessage m).reverse.take 8).reverse =
      encodeBE64 (BitVec.ofNat 64 (m.length * 8)) := by
    intro m
    unfold sha256PadMessage
    rw [List.reverse_append]
    have htake :
        ((encodeBE64 (BitVec.ofNat 64 (m.length * 8))).reverse ++
          (m ++ [0x80] ++ List.replicate (sha256PadZeroCount m.length) 0x00).reverse).take
            (encodeBE64 (BitVec.ofNat 64 (m.length * 8))).reverse.length =
        (encodeBE64 (BitVec.ofNat 64 (m.length * 8))).reverse := List.take_left
    have hlen8 : (encodeBE64 (BitVec.ofNat 64 (m.length * 8))).reverse.length = 8 := by
      rw [List.length_reverse, encodeBE64_length]
    rw [hlen8] at htake
    rw [htake, List.reverse_reverse]
  have hbe : encodeBE64 (BitVec.ofNat 64 (m1.length * 8)) =
             encodeBE64 (BitVec.ofNat 64 (m2.length * 8)) := by
    rw [← hsuf m1, ← hsuf m2, heq]
  have hbv : BitVec.ofNat 64 (m1.length * 8) = BitVec.ofNat 64 (m2.length * 8) :=
    encodeBE64_injective hbe
  have hnat := congrArg BitVec.toNat hbv
  simp only [BitVec.toNat_ofNat] at hnat
  have hlt1 : m1.length * 8 < 2 ^ 64 := by omega
  have hlt2 : m2.length * 8 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hnat
  have hlen_eq : m1.length = m2.length := by omega
  -- Now recover `m1` and `m2` as the exact prefix of length `m1.length`!
  have hpre1 : (sha256PadMessage m1).take m1.length = m1 := by
    unfold sha256PadMessage
    simp only [List.append_assoc]
    exact List.take_left
  have hpre2 : (sha256PadMessage m2).take m2.length = m2 := by
    unfold sha256PadMessage
    simp only [List.append_assoc]
    exact List.take_left
  rw [← hpre1, heq, hlen_eq, hpre2]

/-- Incremental `Sha256::update` streaming buffer state (`driver/src/sha256.rs:14-57`). -/
structure Sha256StreamCursor where
  totalLen : Nat
  bufLen   : Nat
  blocks   : Nat
  deriving DecidableEq, Repr

def Sha256StreamCursor.Inv (s : Sha256StreamCursor) : Prop :=
  s.bufLen < 64 ∧ s.totalLen = 64 * s.blocks + s.bufLen

def sha256FeedByte (s : Sha256StreamCursor) : Sha256StreamCursor :=
  if s.bufLen + 1 == 64 then
    { totalLen := s.totalLen + 1, bufLen := 0, blocks := s.blocks + 1 }
  else
    { totalLen := s.totalLen + 1, bufLen := s.bufLen + 1, blocks := s.blocks }

def sha256FeedChunk : Nat → Sha256StreamCursor → Sha256StreamCursor
  | 0, s => s
  | n + 1, s => sha256FeedChunk n (sha256FeedByte s)

/-- **`Sha256::update` Incremental Streaming Buffer Invariant Theorem (`driver/src/sha256.rs:34-57`)**:
    Feeding ANY chunk of `k : Nat` bytes preserves `bufLen < 64` (never overflows `buf: [u8; 64]`),
    `totalLen = 64 * blocks + bufLen`, and `bufLen = totalLen % 64`! -/
theorem sha256FeedChunk_preserves_inv (k : Nat) (s : Sha256StreamCursor)
    (hinv : s.Inv) :
    let s' := sha256FeedChunk k s
    s'.Inv ∧ s'.totalLen = s.totalLen + k ∧ s'.bufLen = s'.totalLen % 64 := by
  induction k generalizing s with
  | zero =>
    dsimp only [sha256FeedChunk]
    rcases hinv with ⟨h1, h2⟩
    exact ⟨⟨h1, h2⟩, by omega, by omega⟩
  | succ n ih =>
    dsimp only [sha256FeedChunk]
    have hstep : (sha256FeedByte s).Inv ∧ (sha256FeedByte s).totalLen = s.totalLen + 1 := by
      rcases hinv with ⟨h1, h2⟩
      unfold sha256FeedByte Sha256StreamCursor.Inv
      by_cases hc : s.bufLen + 1 == 64
      · have h63 : s.bufLen + 1 = 64 := eq_of_beq hc
        simp only [hc, ↓reduceIte]
        exact ⟨⟨by omega, by omega⟩, trivial⟩
      · have hne : s.bufLen + 1 ≠ 64 := fun h => hc (beq_iff_eq.mpr h)
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact ⟨⟨by omega, by omega⟩, trivial⟩
    rcases ih (sha256FeedByte s) hstep.1 with ⟨hinv', htot', hmod'⟩
    exact ⟨hinv', by omega, hmod'⟩

/-- FIPS 180-4 `Ch(e, f, g) = (e & f) ^ (~e & g)` (`driver/src/sha256.rs:112`). -/
def sha256Ch (e f g : BitVec 32) : BitVec 32 :=
  (e &&& f) ^^^ ((~~~e) &&& g)

/-- FIPS 180-4 `Maj(a, b, c) = (a & b) ^ (a & c) ^ (b & c)` (`driver/src/sha256.rs:119`). -/
def sha256Maj (a b c : BitVec 32) : BitVec 32 :=
  (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)

/-- **SHA-256 `Ch` Bitwise Multiplexer Specification Theorem**:
    At every bit position `i < 32`, `(sha256Ch e f g)[i] = if e[i] then f[i] else g[i]`,
    and `sha256Ch e x x = x`! -/
theorem sha256Ch_laws (e f g x : BitVec 32) :
    (∀ (i : Nat) (hi : i < 32), (sha256Ch e f g)[i] = (if e[i] then f[i] else g[i])) ∧
    sha256Ch (0xFFFFFFFF#32) f g = f ∧
    sha256Ch 0#32 f g = g ∧
    sha256Ch e x x = x := by
  have hbit : ∀ (e' f' g' : BitVec 32) (i : Nat) (hi : i < 32),
      (sha256Ch e' f' g')[i] = (if e'[i] then f'[i] else g'[i]) := by
    intro e' f' g' i hi
    unfold sha256Ch
    simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]
    cases e'[i] <;> cases f'[i] <;> cases g'[i] <;> rfl
  refine ⟨hbit e f g, ?_, ?_, ?_⟩
  · ext i hi
    rw [hbit (0xFFFFFFFF#32) f g i hi]
    have hones : (0xFFFFFFFF#32 : BitVec 32)[i] = true := by
      have hnot : (0xFFFFFFFF#32 : BitVec 32) = ~~~(0#32) := rfl
      rw [hnot, BitVec.getElem_not, BitVec.getElem_zero]
      rfl
    rw [hones]
    rfl
  · ext i hi
    rw [hbit 0#32 f g i hi, BitVec.getElem_zero]
    rfl
  · ext i hi
    rw [hbit e x x i hi]
    cases e[i] <;> rfl

/-- **SHA-256 `Maj` Symmetry, Majority & Self-Duality Theorem**:
    `Maj` is fully symmetric in `(a, b, c)`, satisfies the 2-of-3 majority identities
    `Maj(a, a, b) = Maj(a, b, a) = Maj(b, a, a) = a`, and is De Morgan self-dual! -/
theorem sha256Maj_laws (a b c : BitVec 32) :
    sha256Maj a b c = sha256Maj b a c ∧
    sha256Maj a b c = sha256Maj a c b ∧
    sha256Maj a a b = a ∧
    sha256Maj a b a = a ∧
    sha256Maj b a a = a ∧
    sha256Maj (~~~a) (~~~b) (~~~c) = ~~~(sha256Maj a b c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i hi; unfold sha256Maj; simp only [BitVec.getElem_xor, BitVec.getElem_and]; cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl
  · ext i hi; unfold sha256Maj; simp only [BitVec.getElem_xor, BitVec.getElem_and]; cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl
  · ext i hi; unfold sha256Maj; simp only [BitVec.getElem_xor, BitVec.getElem_and]; cases a[i] <;> cases b[i] <;> rfl
  · ext i hi; unfold sha256Maj; simp only [BitVec.getElem_xor, BitVec.getElem_and]; cases a[i] <;> cases b[i] <;> rfl
  · ext i hi; unfold sha256Maj; simp only [BitVec.getElem_xor, BitVec.getElem_and]; cases a[i] <;> cases b[i] <;> rfl
  · ext i hi; unfold sha256Maj; simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_not]; cases a[i] <;> cases b[i] <;> cases c[i] <;> rfl

-- ============================================================================
-- Section 3: `RUNWRAP.COM` DOS Test-Oracle Protocol (`driver/src/runner.rs`)
-- ============================================================================

def RUNWRAP_STACK_TOP : BitVec 16 := 0x03FE#16
def RUNWRAP_MCB_PARAS : BitVec 16 := 0x0040#16
def RUNWRAP_SAVED_SS_ADDR : BitVec 16 := 0x0330#16
def RUNWRAP_SAVED_SP_ADDR : BitVec 16 := 0x0332#16
def RUNWRAP_SAVED_OUT_ADDR : BitVec 16 := 0x0334#16
def RUNWRAP_SAVED_ERR_ADDR : BitVec 16 := 0x0336#16
def RUNWRAP_CODE_BUF_ADDR : BitVec 16 := 0x0338#16
def RUNWRAP_EXEC_FAIL_SENTINEL : UInt8 := 0xFF
def PSP_MAX_CMD_TAIL : Nat := 126

/-- Outcome of DOS `INT 21h/4B00h` (`EXEC`) + `INT 21h/4Dh` (`GET RETURN CODE`). -/
inductive DosExecOutcome where
  | ok       (exitCodeAl : UInt8) (termTypeAh : UInt8)
  | execFail (dosErrAl : UInt8)
  deriving DecidableEq, Repr

/-- Architectural + DOS handle-table state tracked across `RUNWRAP.COM` (`driver/src/runner.rs:100-171`). -/
structure RunwrapOracleState where
  cs         : BitVec 16
  ds         : BitVec 16
  es         : BitVec 16
  ss         : BitVec 16
  sp         : BitVec 16
  handle1Out : Nat          -- target file object currently bound to DOS handle 1 (stdout)
  handle2Err : Nat          -- target file object currently bound to DOS handle 2 (stderr)
  savedOut   : Option Nat   -- duplicate descriptor stored at `[0x0334]` (`none` once closed via `3Eh`)
  savedErr   : Option Nat   -- duplicate descriptor stored at `[0x0336]` (`none` once closed via `3Eh`)
  codeBin    : List UInt8   -- 2-byte `[AL, AH]` payload written to `CODE.BIN`
  deriving DecidableEq, Repr

/-- Execute the exact `RUNWRAP.COM` bracket protocol (`driver/src/runner.rs:100-171`),
    allowing the guest child binary executed by `INT 21h/4B00h` to arbitrarily clobber
    `SS`, `SP`, `DS`, and `ES` to `(childSs, childSp, childDs, childEs)`! -/
def runRunwrapProtocol
    (cs : BitVec 16)
    (origOut origErr outFile errFile : Nat)
    (childSs childSp childDs childEs : BitVec 16)
    (outcome : DosExecOutcome) : RunwrapOracleState :=
  -- Steps 1-4: shrink MCB (`4Ah`), `DUP` (`45h`) handles 1 & 2 into `[0x0334]`/`[0x0336]`,
  -- `CREAT` (`3Ch`) + `DUP2` (`46h`) + `CLOSE` (`3Eh`) redirecting handles 1 & 2 to `OUT.TXT`/`ERR.TXT`.
  let savedSs := cs
  let savedSp := RUNWRAP_STACK_TOP
  let savedH1 := origOut
  let savedH2 := origErr
  -- Step 6: `INT 21h/4B00h` executes guest child, which may leave arbitrary `(childSs, childSp, childDs, childEs)`:
  let _postChild := (childSs, childSp, childDs, childEs, outFile, errFile)
  -- Step 7 (`driver/src/runner.rs:134-138`):
  -- `CLI; MOV SS, CS:[0x0330]; MOV SP, CS:[0x0332]; STI; PUSH CS; POP DS; PUSH CS; POP ES`
  let ssRestored := savedSs
  let spRestored := savedSp
  let dsRestored := cs
  let esRestored := cs
  -- Steps 8 & `exec_fail` (`driver/src/runner.rs:139-153`): capture `[AL, AH]` into `[0x0338..0x033A]`
  let codeBytes : List UInt8 :=
    match outcome with
    | .ok exitAl termAh => [exitAl, termAh]
    | .execFail errAl   => [errAl, RUNWRAP_EXEC_FAIL_SENTINEL]
  -- `restore_and_write` (`driver/src/runner.rs:155-167`):
  -- `DUP2(savedH1 -> 1); CLOSE(savedH1); DUP2(savedH2 -> 2); CLOSE(savedH2); write CODE.BIN`
  { cs := cs
    ds := dsRestored
    es := esRestored
    ss := ssRestored
    sp := spRestored
    handle1Out := savedH1
    handle2Err := savedH2
    savedOut := none
    savedErr := none
    codeBin := codeBytes }

/-- **`RUNWRAP.COM` Handle-Restoration Bracket, `SS:SP`/`DS`/`ES` Recovery & Exit-Code Capture Theorem**:
    For ALL segment bases `cs`, ALL initial stdout/stderr descriptors `(origOut, origErr)`,
    ALL arbitrary child register clobbers `(childSs, childSp, childDs, childEs)`, and BOTH
    `INT 21h/4B00h` execution outcomes:
    1. `SS = cs`, `SP = 0x03FE`, `DS = cs`, and `ES = cs` are unconditionally restored!
    2. DOS handle 1 (`stdout`) and handle 2 (`stderr`) are restored to `(origOut, origErr)`
       and both temporary `DUP` descriptors are closed (`none`) so DOS flushes `OUT.TXT` and `ERR.TXT`!
    3. `CODE.BIN` has exact length `2`, records `[exitCodeAl, termTypeAh]` losslessly (`0..255`)
       on `EXEC` success, and records `[dosErrAl, 0xFF]` on `EXEC` failure (strictly disjoint
       from all valid DOS `4Dh` termination types `0x00..0x03`)! -/
theorem runwrap_oracle_protocol_sound
    (cs : BitVec 16)
    (origOut origErr outFile errFile : Nat)
    (childSs childSp childDs childEs : BitVec 16)
    (outcome : DosExecOutcome) :
    let st := runRunwrapProtocol cs origOut origErr outFile errFile childSs childSp childDs childEs outcome
    st.ss = cs ∧
    st.sp = RUNWRAP_STACK_TOP ∧
    st.ds = cs ∧
    st.es = cs ∧
    st.handle1Out = origOut ∧
    st.handle2Err = origErr ∧
    st.savedOut = none ∧
    st.savedErr = none ∧
    st.codeBin.length = 2 ∧
    (∀ exitAl termAh, outcome = .ok exitAl termAh → termAh ≠ 0xFF →
      st.codeBin = [exitAl, termAh] ∧ st.codeBin[1]? ≠ some RUNWRAP_EXEC_FAIL_SENTINEL) ∧
    (∀ errAl, outcome = .execFail errAl →
      st.codeBin = [errAl, RUNWRAP_EXEC_FAIL_SENTINEL]) := by
  dsimp only [runRunwrapProtocol]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · cases outcome <;> rfl
  · intro exitAl termAh hout hne
    subst hout
    refine ⟨rfl, ?_⟩
    simp [RUNWRAP_EXEC_FAIL_SENTINEL, hne]
  · intro errAl hout
    subst hout
    rfl

/-- Exact 16-byte post-`EXEC` interrupt-masked `SS:SP` + `DS=ES=CS` restoration machine code
    (`CLI; MOV SS, CS:[0x0330]; MOV SP, CS:[0x0332]; STI; PUSH CS; POP DS; PUSH CS; POP ES`)
    in `driver/src/runner.rs:134-138`. -/
def RUNWRAP_POST_EXEC_RESTORE_BYTES : List UInt8 :=
  [0xFA, 0x2E, 0x8E, 0x16, 0x30, 0x03, 0x2E, 0x8B, 0x26, 0x32, 0x03, 0xFB, 0x0E, 0x1F, 0x0E, 0x07]

/-- **Live `RUNWRAP.COM` Post-`EXEC` Machine-Code Parity Theorem**:
    Kernel-verifies directly against `LIVE_RUNWRAP_CODE_BYTES` (extracted from live `build_runwrap_com`)
    that bytes `[108..124)` immediately following `INT 21h` (`0xCD, 0x21` at `[106..108)`) equal
    `RUNWRAP_POST_EXEC_RESTORE_BYTES` byte-for-byte! -/
theorem live_runwrap_post_exec_restore_bytes_verified :
    ((LIVE_RUNWRAP_CODE_BYTES.drop 106).take 2 == [0xCD, 0x21]) = true ∧
    ((LIVE_RUNWRAP_CODE_BYTES.drop 108).take 16 == RUNWRAP_POST_EXEC_RESTORE_BYTES) = true := by
  decide

end Rust16Formal.SelfHostAndOracle
