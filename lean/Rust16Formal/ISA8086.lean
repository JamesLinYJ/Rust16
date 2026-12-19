/-!
# 8086 Real-Mode ISA Mechanization for `rust16`

Mechanizes:
1. 16-bit x86 machine state (`Regs`, `SegRegs`, `Flags`, byte memory `BitVec 16 → BitVec 8`)
   and 20-bit real-mode physical addressing `(seg.toNat * 16 + off.toNat) % 2^20`.
2. Linker call relaxation equivalence (`src/host_link.rs`):
   `CALL FAR seg:off` (`0x9A`) vs same-segment `NOP; PUSH CS; CALL NEAR rel16` (`90 0E E8 rel16`)
   produces the exact same `CpuState` (stack return frame `[SP]=next_ip, [SP+2]=CS`, `IP`, `CS`, `SP`,
   all registers, all flags, and all memory bytes) for all 16-bit offsets.
3. Interrupt-masked atomic critical sections (`backend/src/intrinsics.rs`):
   `PUSHF; CLI; op; POPF` (`9C FA ... 9D`) executes `op` with `IF = false` and restores the exact
   pre-sequence `Flags` (including `IF` and all status flags) and `SP`.
4. Unbounded (`∀ n : Nat`) word-wide `REP STOSW` (`n / 2` words) + odd-byte `STOSB` (`n % 2 == 1`)
   equivalence to `n`-byte memory fill (`src/runtime.rs` `_start` BSS zeroing & `mir.rs` `emit_word_zero`),
   and word-wide `REP MOVSW` + odd-byte `MOVSB` equivalence to `n`-byte non-overlapping memory copy
   (`rust16_far_copy` & `mir.rs` `emit_word_copy`).
-/

namespace Rust16Formal.ISA8086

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

/-- Exact opcode constants matching `src/host_link.rs`, `src/runtime.rs`, and `backend/src/`. -/
def CALL_FAR_OPCODE : UInt8 := 0x9A
def RELAXED_CALL_NOP : UInt8 := 0x90
def RELAXED_CALL_PUSH_CS : UInt8 := 0x0E
def RELAXED_CALL_NEAR : UInt8 := 0xE8
def RELAXED_CALL_PREFIX : List UInt8 := [0x90, 0x0E, 0xE8]
def RETF_OPCODE : UInt8 := 0xCB

def PUSHF_OPCODE : UInt8 := 0x9C
def CLI_OPCODE : UInt8 := 0xFA
def POPF_OPCODE : UInt8 := 0x9D

def REP_PREFIX : UInt8 := 0xF3
def MOVSB_OPCODE : UInt8 := 0xA4
def MOVSW_OPCODE : UInt8 := 0xA5
def STOSB_OPCODE : UInt8 := 0xAA
def STOSW_OPCODE : UInt8 := 0xAB

def REAL_MODE_ADDR_SPACE : Nat := 2 ^ 20

/-- 8086 general-purpose 16-bit registers. -/
structure Regs where
  ax : BitVec 16
  bx : BitVec 16
  cx : BitVec 16
  dx : BitVec 16
  sp : BitVec 16
  bp : BitVec 16
  si : BitVec 16
  di : BitVec 16
  deriving DecidableEq, Repr

/-- 8086 16-bit segment registers. -/
structure SegRegs where
  cs : BitVec 16
  ds : BitVec 16
  es : BitVec 16
  ss : BitVec 16
  deriving DecidableEq, Repr

/-- 8086 architectural status and control flags (`intr` models the Interrupt Enable Flag `IF`). -/
structure Flags where
  cf   : Bool
  pf   : Bool
  af   : Bool
  zf   : Bool
  sf   : Bool
  tf   : Bool
  intr : Bool
  df   : Bool
  of   : Bool
  deriving DecidableEq, Repr

/-- 64 KiB segment-local byte-addressable memory (`BitVec 16 → BitVec 8`). -/
abbrev Mem16 := BitVec 16 → BitVec 8

/-- Real-mode 20-bit physical address `(seg * 16 + off) mod 2^20`. -/
def physAddr (seg off : BitVec 16) : Nat :=
  (seg.toNat * 16 + off.toNat) % REAL_MODE_ADDR_SPACE

theorem physAddr_lt_space (seg off : BitVec 16) :
    physAddr seg off < REAL_MODE_ADDR_SPACE := by
  unfold physAddr REAL_MODE_ADDR_SPACE
  exact Nat.mod_lt _ (by decide)

theorem physAddr_paragraph_aliasing (seg off : BitVec 16) (k : Nat)
    (hoff : off.toNat + 16 * k < 65536) :
    physAddr (BitVec.ofNat 16 (seg.toNat + k)) off =
      physAddr seg (BitVec.ofNat 16 (off.toNat + 16 * k)) := by
  unfold physAddr REAL_MODE_ADDR_SPACE
  simp only [BitVec.toNat_ofNat]
  have h216 : (2 : Nat) ^ 16 = 65536 := by decide
  have h220 : (2 : Nat) ^ 20 = 1048576 := by decide
  rw [h216, h220]
  omega

/-- Encode 8086 `Flags` into a 16-bit FLAGS register word at architectural bit positions
    (bit 0=CF, bit 1=1 reserved, bit 2=PF, bit 4=AF, bit 6=ZF, bit 7=SF,
     bit 8=TF, bit 9=IF, bit 10=DF, bit 11=OF, bits 12..15=1 on 8086). -/
def Flags.toWord (f : Flags) : BitVec 16 :=
  let b (cond : Bool) (shift : Nat) : BitVec 16 :=
    if cond then (1#16 <<< shift) else 0#16
  0xF002#16 |||
    b f.cf 0 |||
    b f.pf 2 |||
    b f.af 4 |||
    b f.zf 6 |||
    b f.sf 7 |||
    b f.tf 8 |||
    b f.intr 9 |||
    b f.df 10 |||
    b f.of 11

/-- Decode 8086 `Flags` from a 16-bit FLAGS register word. -/
def Flags.ofWord (w : BitVec 16) : Flags :=
  { cf   := w.getLsbD 0
    pf   := w.getLsbD 2
    af   := w.getLsbD 4
    zf   := w.getLsbD 6
    sf   := w.getLsbD 7
    tf   := w.getLsbD 8
    intr := w.getLsbD 9
    df   := w.getLsbD 10
    of   := w.getLsbD 11 }

theorem Flags.ofWord_toWord (f : Flags) : Flags.ofWord (Flags.toWord f) = f := by
  cases f with
  | mk cf pf af zf sf tf intr df of =>
    cases cf <;> cases pf <;> cases af <;> cases zf <;> cases sf <;>
      cases tf <;> cases intr <;> cases df <;> cases of <;> decide

/-- Read a single byte from `Mem16`. -/
def readByte16 (m : Mem16) (addr : BitVec 16) : BitVec 8 :=
  m addr

/-- Write a single byte to `Mem16`. -/
def writeByte16 (m : Mem16) (addr : BitVec 16) (val : BitVec 8) : Mem16 :=
  fun a => if a == addr then val else m a

/-- Little-endian 16-bit word read from `Mem16`. -/
def readWord16 (m : Mem16) (addr : BitVec 16) : BitVec 16 :=
  let lo := (m addr).zeroExtend 16
  let hi := ((m (addr + 1#16)).zeroExtend 16) <<< 8
  hi ||| lo

/-- Little-endian 16-bit word write to `Mem16` (low byte at `addr`, high byte at `addr + 1`). -/
def writeWord16 (m : Mem16) (addr : BitVec 16) (val : BitVec 16) : Mem16 :=
  let lo : BitVec 8 := val.truncate 8
  let hi : BitVec 8 := (val >>> 8).truncate 8
  writeByte16 (writeByte16 m addr lo) (addr + 1#16) hi

theorem word_reconstruct16 (val : BitVec 16) :
    (((val >>> 8).truncate 8).zeroExtend 16 <<< 8) ||| (val.truncate 8).zeroExtend 16 = val := by
  ext i hi
  simp only [BitVec.truncate_eq_setWidth, BitVec.getElem_or, BitVec.getElem_shiftLeft,
    BitVec.getElem_setWidth]
  by_cases h8 : i < 8
  · simp [h8, BitVec.getLsbD_eq_getElem, hi]
  · have hlt8 : i - 8 < 8 := by omega
    have hadd : 8 + (i - 8) = i := by omega
    simp [h8, hlt8, hadd, BitVec.getLsbD_eq_getElem, hi]

theorem readWord16_writeWord16_same (m : Mem16) (addr val : BitVec 16) :
    readWord16 (writeWord16 m addr val) addr = val := by
  unfold readWord16 writeWord16 writeByte16
  have hne : (addr == addr + 1#16) = false := beq_eq_false_iff_ne.mpr (by bv_omega)
  have hself : (addr == addr) = true := beq_self_eq_true addr
  have hself1 : (addr + 1#16 == addr + 1#16) = true := beq_self_eq_true (addr + 1#16)
  rw [ite_neg (by rw [hne]; decide), ite_pos hself, ite_pos hself1]
  exact word_reconstruct16 val

theorem readWord16_writeWord16_disjoint (m : Mem16) (a b val : BitVec 16)
    (h00 : (b == a) = false)
    (h01 : (b == a + 1#16) = false)
    (h10 : (b + 1#16 == a) = false)
    (h11 : (b + 1#16 == a + 1#16) = false) :
    readWord16 (writeWord16 m a val) b = readWord16 m b := by
  unfold readWord16 writeWord16 writeByte16
  rw [ite_neg (by rw [h01]; decide), ite_neg (by rw [h00]; decide),
      ite_neg (by rw [h11]; decide), ite_neg (by rw [h10]; decide)]

/-- Full 16-bit x86 architectural CPU state. -/
structure CpuState where
  regs  : Regs
  segs  : SegRegs
  flags : Flags
  ip    : BitVec 16
  mem   : Mem16

/-- Push a 16-bit word onto the 8086 stack (`SP := SP - 2; [SP] := val`). -/
def pushWord (s : CpuState) (val : BitVec 16) : CpuState :=
  let sp' := s.regs.sp - 2#16
  { s with
    regs := { s.regs with sp := sp' }
    mem  := writeWord16 s.mem sp' val }

/-- Pop a 16-bit word from the 8086 stack (`val := [SP]; SP := SP + 2`). -/
def popWord (s : CpuState) : BitVec 16 × CpuState :=
  let val := readWord16 s.mem s.regs.sp
  let sp' := s.regs.sp + 2#16
  (val, { s with regs := { s.regs with sp := sp' } })

/-! ## 1. `CALL FAR seg:off` vs Relaxed `NOP; PUSH CS; CALL NEAR rel16` (`90 0E E8 rel16`) -/

/-- `CALL FAR ptr16:16` (`9A off16 seg16`, 5 bytes): pushes `CS`, pushes `IP + 5`,
    loads `CS := targetSeg` and `IP := targetOff`. -/
def execCallFar (s : CpuState) (targetSeg targetOff : BitVec 16) : CpuState :=
  let nextIp := s.ip + 5#16
  let s1 := pushWord s s.segs.cs
  let s2 := pushWord s1 nextIp
  { s2 with
    segs := { s2.segs with cs := targetSeg }
    ip   := targetOff }

/-- `NOP` (`0x90`, 1 byte). -/
def execNop (s : CpuState) : CpuState :=
  { s with ip := s.ip + 1#16 }

/-- `PUSH CS` (`0x0E`, 1 byte). -/
def execPushCs (s : CpuState) : CpuState :=
  let s1 := pushWord s s.segs.cs
  { s1 with ip := s.ip + 1#16 }

/-- `CALL NEAR rel16` (`0xE8 rel16`, 3 bytes): pushes `IP + 3`, sets `IP := (IP + 3) + rel16`. -/
def execCallNear (s : CpuState) (rel16 : BitVec 16) : CpuState :=
  let nextIp := s.ip + 3#16
  let s1 := pushWord s nextIp
  { s1 with ip := nextIp + rel16 }

/-- Relaxed same-segment 5-byte call sequence `NOP; PUSH CS; CALL NEAR rel16` (`90 0E E8 rel16`)
    emitted by `src/host_link.rs` (`apply_reloc`). -/
def execRelaxedSameSegCall (s : CpuState) (rel16 : BitVec 16) : CpuState :=
  execCallNear (execPushCs (execNop s)) rel16

/-- `RETF` (`0xCB`, 1 byte): pops `IP`, then pops `CS`. -/
def execRetf (s : CpuState) : CpuState :=
  let p1 := popWord s
  let p2 := popWord p1.2
  { p2.2 with
    segs := { p2.2.segs with cs := p2.1 }
    ip   := p1.1 }

/-- **Main Linker Call-Relaxation Equivalence Theorem**:
    For ALL initial 8086 states `s` and ALL 16-bit target offsets `targetOff`,
    when `rel16 = targetOff - (s.ip + 5)` (matching `offset.wrapping_sub((at + 4) as u16)`
    where `at = call_ip + 1` in `src/host_link.rs`), executing `NOP; PUSH CS; CALL NEAR rel16`
    yields the **exact same `CpuState`** as `CALL FAR CS:targetOff`! -/
theorem callFar_eq_relaxedSameSegCall (s : CpuState) (targetOff : BitVec 16) :
    execRelaxedSameSegCall s (targetOff - (s.ip + 5#16)) =
      execCallFar s s.segs.cs targetOff := by
  unfold execRelaxedSameSegCall execNop execPushCs execCallNear execCallFar pushWord
  have hip : (s.ip + 1#16 + 1#16 + 3#16) = s.ip + 5#16 := by bv_omega
  have htarget : (s.ip + 5#16) + (targetOff - (s.ip + 5#16)) = targetOff := by bv_omega
  simp only [hip, htarget]

/-- Exact stack frame layout produced by both `CALL FAR CS:targetOff` and `90 0E E8 rel16`:
    `SP' = SP - 4`, `[SP'] = IP + 5`, `[SP' + 2] = CS`, and `IP' = targetOff`. -/
theorem relaxedSameSegCall_frame_and_ip (s : CpuState) (targetOff : BitVec 16) :
    let s' := execRelaxedSameSegCall s (targetOff - (s.ip + 5#16))
    s'.regs.sp = s.regs.sp - 4#16 ∧
    s'.ip = targetOff ∧
    s'.segs.cs = s.segs.cs ∧
    s'.flags = s.flags ∧
    readWord16 s'.mem s'.regs.sp = s.ip + 5#16 ∧
    readWord16 s'.mem (s'.regs.sp + 2#16) = s.segs.cs := by
  rw [callFar_eq_relaxedSameSegCall]
  unfold execCallFar pushWord
  have hsp : s.regs.sp - 2#16 - 2#16 = s.regs.sp - 4#16 := by bv_omega
  have hsp_plus2 : (s.regs.sp - 2#16 - 2#16) + 2#16 = s.regs.sp - 2#16 := by bv_omega
  refine ⟨hsp, rfl, rfl, rfl, readWord16_writeWord16_same _ _ _, ?_⟩
  rw [hsp_plus2, readWord16_writeWord16_disjoint]
  · exact readWord16_writeWord16_same _ _ _
  · exact beq_eq_false_iff_ne.mpr (by bv_omega)
  · exact beq_eq_false_iff_ne.mpr (by bv_omega)
  · exact beq_eq_false_iff_ne.mpr (by bv_omega)
  · exact beq_eq_false_iff_ne.mpr (by bv_omega)

/-- `RETF` after the relaxed call sequence restores `CS`, `SP`, and lands at `s.ip + 5`. -/
theorem retf_after_relaxedSameSegCall (s : CpuState) (targetOff : BitVec 16) :
    let s' := execRetf (execRelaxedSameSegCall s (targetOff - (s.ip + 5#16)))
    s'.ip = s.ip + 5#16 ∧
    s'.segs.cs = s.segs.cs ∧
    s'.regs.sp = s.regs.sp := by
  rw [callFar_eq_relaxedSameSegCall]
  unfold execCallFar execRetf pushWord popWord
  dsimp only []
  have hretIp : readWord16 (writeWord16 (writeWord16 s.mem (s.regs.sp - 2#16) s.segs.cs)
      (s.regs.sp - 2#16 - 2#16) (s.ip + 5#16)) (s.regs.sp - 2#16 - 2#16) = s.ip + 5#16 :=
    readWord16_writeWord16_same _ _ _
  have hsp1 : (s.regs.sp - 2#16 - 2#16) + 2#16 = s.regs.sp - 2#16 := by bv_omega
  have hsp2 : (s.regs.sp - 2#16) + 2#16 = s.regs.sp := by bv_omega
  have hretCs : readWord16 (writeWord16 (writeWord16 s.mem (s.regs.sp - 2#16) s.segs.cs)
      (s.regs.sp - 2#16 - 2#16) (s.ip + 5#16)) (s.regs.sp - 2#16) = s.segs.cs := by
    rw [readWord16_writeWord16_disjoint]
    · exact readWord16_writeWord16_same _ _ _
    · exact beq_eq_false_iff_ne.mpr (by bv_omega)
    · exact beq_eq_false_iff_ne.mpr (by bv_omega)
    · exact beq_eq_false_iff_ne.mpr (by bv_omega)
    · exact beq_eq_false_iff_ne.mpr (by bv_omega)
  rw [hretIp, hsp1, hretCs, hsp2]
  exact ⟨rfl, rfl, rfl⟩

/-! ## 2. `PUSHF; CLI; op; POPF` Interrupt-Safe Atomic Sequence (`backend/src/intrinsics.rs`) -/

/-- `PUSHF` (`0x9C`, 1 byte): pushes encoded 16-bit FLAGS register onto the stack. -/
def execPushf (s : CpuState) : CpuState :=
  let s1 := pushWord s (Flags.toWord s.flags)
  { s1 with ip := s.ip + 1#16 }

/-- `CLI` (`0xFA`, 1 byte): clears `IF` (`flags.intr := false`), masking maskable interrupts. -/
def execCli (s : CpuState) : CpuState :=
  { s with
    flags := { s.flags with intr := false }
    ip    := s.ip + 1#16 }

/-- `POPF` (`0x9D`, 1 byte): pops 16-bit FLAGS word from the stack and restores all flags. -/
def execPopf (s : CpuState) : CpuState :=
  let p := popWord s
  { p.2 with
    flags := Flags.ofWord p.1
    ip    := s.ip + 1#16 }

/-- Complete interrupt-masked atomic wrapper `PUSHF; CLI; op; POPF`. -/
def execAtomicCritical (op : CpuState → CpuState) (s : CpuState) : CpuState :=
  execPopf (op (execCli (execPushf s)))

/-- Upon entering `op` after `PUSHF; CLI`, interrupts are strictly disabled (`IF = false`),
    regardless of whether interrupts were enabled or disabled before the sequence. -/
theorem pushf_cli_disables_interrupts (s : CpuState) :
    (execCli (execPushf s)).flags.intr = false := rfl

/-- **Interrupt-Safe Atomic Flag & Stack Restoration Theorem**:
    For ANY body operation `op` (e.g., load/ALU/store/cmpxchg mutating GP registers, target memory,
    and arithmetic flags `CF/PF/AF/ZF/SF/OF`) that leaves `SP` balanced and does not clobber the
    2-byte saved flags slot at `[s.regs.sp - 2 .. s.regs.sp - 1]`, `PUSHF; CLI; op; POPF`
    restores the **exact** pre-sequence `Flags` (both `IF` and all status flags) and `SP`! -/
theorem pushf_cli_op_popf_restores_flags_and_sp
    (op : CpuState → CpuState) (s : CpuState)
    (hsp : (op (execCli (execPushf s))).regs.sp = (execCli (execPushf s)).regs.sp)
    (hmem_lo : (op (execCli (execPushf s))).mem (s.regs.sp - 2#16) =
               (execCli (execPushf s)).mem (s.regs.sp - 2#16))
    (hmem_hi : (op (execCli (execPushf s))).mem ((s.regs.sp - 2#16) + 1#16) =
               (execCli (execPushf s)).mem ((s.regs.sp - 2#16) + 1#16)) :
    (execAtomicCritical op s).flags = s.flags ∧
    (execAtomicCritical op s).regs.sp = s.regs.sp := by
  unfold execAtomicCritical execPopf popWord
  dsimp only []
  have hsp_cli : (execCli (execPushf s)).regs.sp = s.regs.sp - 2#16 := rfl
  rw [hsp, hsp_cli]
  have hword : readWord16 (op (execCli (execPushf s))).mem (s.regs.sp - 2#16) =
      Flags.toWord s.flags := by
    unfold readWord16
    rw [hmem_lo, hmem_hi]
    exact readWord16_writeWord16_same s.mem (s.regs.sp - 2#16) (Flags.toWord s.flags)
  rw [hword, Flags.ofWord_toWord]
  have hsp_restore : (s.regs.sp - 2#16) + 2#16 = s.regs.sp := by bv_omega
  exact ⟨rfl, hsp_restore⟩

/-! ## 3. Unbounded (`∀ n : Nat`) Word-Wide `REP STOSW` + Odd-Byte `STOSB` -/

/-- Unbounded byte-addressable linear memory for `∀ n : Nat` string-instruction inductions. -/
abbrev LinearMem := Nat → UInt8

def writeLinByte (m : LinearMem) (addr : Nat) (val : UInt8) : LinearMem :=
  fun a => if a = addr then val else m a

/-- Operational semantics of `REP STOSB` (`DF = 0`) for `count` bytes starting at `di`. -/
def repStosb (m : LinearMem) (di count : Nat) (val : UInt8) : LinearMem × Nat :=
  match count with
  | 0 => (m, di)
  | k + 1 => repStosb (writeLinByte m di val) (di + 1) k val

/-- Operational semantics of `REP STOSW` (`DF = 0`) for `wordCount` 16-bit words `(lo, hi)`. -/
def repStosw (m : LinearMem) (di wordCount : Nat) (lo hi : UInt8) : LinearMem × Nat :=
  match wordCount with
  | 0 => (m, di)
  | k + 1 =>
    let m1 := writeLinByte m di lo
    let m2 := writeLinByte m1 (di + 1) hi
    repStosw m2 (di + 2) k lo hi

/-- Exact `src/runtime.rs` `_start` BSS zeroing & `backend/src/mir.rs` `emit_word_zero` sequence:
    `SHR CX, 1; REP STOSW; JNC +1; STOSB` with `AL = AH = val`. -/
def wordWideFill (m : LinearMem) (di n : Nat) (val : UInt8) : LinearMem × Nat :=
  let p := repStosw m di (n / 2) val val
  if n % 2 = 1 then
    (writeLinByte p.1 p.2 val, p.2 + 1)
  else
    p

theorem repStosb_di (m : LinearMem) (di count : Nat) (val : UInt8) :
    (repStosb m di count val).2 = di + count := by
  induction count generalizing m di with
  | zero => rfl
  | succ k ih =>
    simp only [repStosb, ih]
    omega

theorem repStosb_mem (m : LinearMem) (di count : Nat) (val : UInt8) (addr : Nat) :
    (repStosb m di count val).1 addr =
      if di ≤ addr ∧ addr < di + count then val else m addr := by
  induction count generalizing m di with
  | zero =>
    have h : ¬ (di ≤ addr ∧ addr < di + 0) := by omega
    rw [repStosb, ite_neg h]
  | succ k ih =>
    rw [repStosb, ih]
    by_cases h1 : di + 1 ≤ addr ∧ addr < (di + 1) + k
    · have h2 : di ≤ addr ∧ addr < di + (k + 1) := by omega
      rw [ite_pos h1, ite_pos h2]
    · rw [ite_neg h1]
      unfold writeLinByte
      by_cases heq : addr = di
      · have h2 : di ≤ addr ∧ addr < di + (k + 1) := by omega
        rw [ite_pos heq, ite_pos h2]
      · have h2 : ¬ (di ≤ addr ∧ addr < di + (k + 1)) := by omega
        rw [ite_neg heq, ite_neg h2]

theorem repStosw_uniform_di (m : LinearMem) (di words : Nat) (val : UInt8) :
    (repStosw m di words val val).2 = di + 2 * words := by
  induction words generalizing m di with
  | zero =>
    change di = di + 2 * 0
    omega
  | succ k ih =>
    simp only [repStosw, ih]
    omega

theorem repStosw_uniform_mem (m : LinearMem) (di words : Nat) (val : UInt8) (addr : Nat) :
    (repStosw m di words val val).1 addr =
      if di ≤ addr ∧ addr < di + 2 * words then val else m addr := by
  induction words generalizing m di with
  | zero =>
    have h : ¬ (di ≤ addr ∧ addr < di + 2 * 0) := by omega
    rw [repStosw, ite_neg h]
  | succ k ih =>
    rw [repStosw, ih]
    by_cases h1 : di + 2 ≤ addr ∧ addr < (di + 2) + 2 * k
    · have h2 : di ≤ addr ∧ addr < di + 2 * (k + 1) := by omega
      rw [ite_pos h1, ite_pos h2]
    · rw [ite_neg h1]
      unfold writeLinByte
      by_cases heq1 : addr = di + 1
      · have h2 : di ≤ addr ∧ addr < di + 2 * (k + 1) := by omega
        rw [ite_pos heq1, ite_pos h2]
      · rw [ite_neg heq1]
        by_cases heq0 : addr = di
        · have h2 : di ≤ addr ∧ addr < di + 2 * (k + 1) := by omega
          rw [ite_pos heq0, ite_pos h2]
        · have h2 : ¬ (di ≤ addr ∧ addr < di + 2 * (k + 1)) := by omega
          rw [ite_neg heq0, ite_neg h2]

/-- **Unbounded Word-Wide Fill Specification Theorem (`∀ n : Nat`)**:
    `SHR CX, 1; REP STOSW; JNC +1; STOSB` writes `val` to `[di .. di + n)`, leaves all other
    addresses untouched, and advances `DI` to `di + n` for **every** `n : Nat`! -/
theorem wordWideFill_spec (m : LinearMem) (di n : Nat) (val : UInt8) :
    (wordWideFill m di n val).2 = di + n ∧
    ∀ addr : Nat,
      (wordWideFill m di n val).1 addr =
        if di ≤ addr ∧ addr < di + n then val else m addr := by
  unfold wordWideFill
  dsimp only []
  have hdi := repStosw_uniform_di m di (n / 2) val
  by_cases hodd : n % 2 = 1
  · rw [ite_pos hodd]
    constructor
    · dsimp only []; rw [hdi]; omega
    · intro addr
      dsimp only []
      unfold writeLinByte
      rw [hdi, repStosw_uniform_mem]
      by_cases heq : addr = di + 2 * (n / 2)
      · have hin : di ≤ addr ∧ addr < di + n := by omega
        rw [ite_pos heq, ite_pos hin]
      · rw [ite_neg heq]
        by_cases hw : di ≤ addr ∧ addr < di + 2 * (n / 2)
        · have hin : di ≤ addr ∧ addr < di + n := by omega
          rw [ite_pos hw, ite_pos hin]
        · have hout : ¬ (di ≤ addr ∧ addr < di + n) := by omega
          rw [ite_neg hw, ite_neg hout]
  · rw [ite_neg hodd]
    have h2 : 2 * (n / 2) = n := by omega
    constructor
    · rw [hdi, h2]
    · intro addr
      rw [repStosw_uniform_mem, h2]

/-- **Unbounded Word-Wide Fill Equivalence to `REP STOSB` (`∀ n : Nat`)**:
    `wordWideFill` and `repStosb` produce extensionally identical memory and identical final `DI`! -/
theorem wordWideFill_eq_repStosb (m : LinearMem) (di n : Nat) (val : UInt8) :
    wordWideFill m di n val = repStosb m di n val := by
  rcases wordWideFill_spec m di n val with ⟨hdi, hmem⟩
  apply Prod.ext
  · funext addr
    rw [hmem, repStosb_mem]
  · rw [hdi, repStosb_di]

/-! ## 4. Unbounded (`∀ n : Nat`) Word-Wide `REP MOVSW` + Odd-Byte `MOVSB` -/

/-- Operational semantics of cross-segment `REP MOVSB` (`DS:SI -> ES:DI`, `DF = 0`). -/
def repMovsbCross (srcMem dstMem : LinearMem) (si di count : Nat) : LinearMem × Nat × Nat :=
  match count with
  | 0 => (dstMem, si, di)
  | k + 1 =>
    repMovsbCross srcMem (writeLinByte dstMem di (srcMem si)) (si + 1) (di + 1) k

/-- Operational semantics of cross-segment `REP MOVSW` (`DS:SI -> ES:DI`, `DF = 0`). -/
def repMovswCross (srcMem dstMem : LinearMem) (si di words : Nat) : LinearMem × Nat × Nat :=
  match words with
  | 0 => (dstMem, si, di)
  | k + 1 =>
    let d1 := writeLinByte dstMem di (srcMem si)
    let d2 := writeLinByte d1 (di + 1) (srcMem (si + 1))
    repMovswCross srcMem d2 (si + 2) (di + 2) k

/-- Exact `rust16_far_copy` (`dos16`) word-wide copy sequence:
    `SHR CX, 1; REP MOVSW; JNC +1; MOVSB`. -/
def wordWideCopyCross (srcMem dstMem : LinearMem) (si di n : Nat) : LinearMem × Nat × Nat :=
  let p := repMovswCross srcMem dstMem si di (n / 2)
  if n % 2 = 1 then
    (writeLinByte p.1 p.2.2 (srcMem p.2.1), p.2.1 + 1, p.2.2 + 1)
  else
    p

theorem repMovsbCross_ptrs (srcMem dstMem : LinearMem) (si di count : Nat) :
    (repMovsbCross srcMem dstMem si di count).2 = (si + count, di + count) := by
  induction count generalizing dstMem si di with
  | zero =>
    change (si, di) = (si + 0, di + 0)
    simp
  | succ k ih =>
    rw [repMovsbCross, ih]
    apply Prod.ext <;> dsimp only [] <;> omega

theorem repMovsbCross_mem (srcMem dstMem : LinearMem) (si di count : Nat) (addr : Nat) :
    (repMovsbCross srcMem dstMem si di count).1 addr =
      if di ≤ addr ∧ addr < di + count then srcMem (si + (addr - di)) else dstMem addr := by
  induction count generalizing dstMem si di with
  | zero =>
    have h : ¬ (di ≤ addr ∧ addr < di + 0) := by omega
    rw [repMovsbCross, ite_neg h]
  | succ k ih =>
    rw [repMovsbCross, ih]
    by_cases h1 : di + 1 ≤ addr ∧ addr < (di + 1) + k
    · have h2 : di ≤ addr ∧ addr < di + (k + 1) := by omega
      have hidx : (si + 1) + (addr - (di + 1)) = si + (addr - di) := by omega
      rw [ite_pos h1, ite_pos h2, hidx]
    · rw [ite_neg h1]
      unfold writeLinByte
      by_cases heq : addr = di
      · have h2 : di ≤ addr ∧ addr < di + (k + 1) := by omega
        subst heq
        have hsub : si + (addr - addr) = si := by omega
        rw [ite_pos rfl, ite_pos h2, hsub]
      · have h2 : ¬ (di ≤ addr ∧ addr < di + (k + 1)) := by omega
        rw [ite_neg heq, ite_neg h2]

theorem repMovswCross_ptrs (srcMem dstMem : LinearMem) (si di words : Nat) :
    (repMovswCross srcMem dstMem si di words).2 = (si + 2 * words, di + 2 * words) := by
  induction words generalizing dstMem si di with
  | zero =>
    change (si, di) = (si + 2 * 0, di + 2 * 0)
    apply Prod.ext <;> dsimp only [] <;> omega
  | succ k ih =>
    rw [repMovswCross, ih]
    apply Prod.ext <;> dsimp only [] <;> omega

theorem repMovswCross_mem (srcMem dstMem : LinearMem) (si di words : Nat) (addr : Nat) :
    (repMovswCross srcMem dstMem si di words).1 addr =
      if di ≤ addr ∧ addr < di + 2 * words then srcMem (si + (addr - di)) else dstMem addr := by
  induction words generalizing dstMem si di with
  | zero =>
    have h : ¬ (di ≤ addr ∧ addr < di + 2 * 0) := by omega
    rw [repMovswCross, ite_neg h]
  | succ k ih =>
    rw [repMovswCross, ih]
    by_cases h1 : di + 2 ≤ addr ∧ addr < (di + 2) + 2 * k
    · have h2 : di ≤ addr ∧ addr < di + 2 * (k + 1) := by omega
      have hidx : (si + 2) + (addr - (di + 2)) = si + (addr - di) := by omega
      rw [ite_pos h1, ite_pos h2, hidx]
    · rw [ite_neg h1]
      unfold writeLinByte
      by_cases heq1 : addr = di + 1
      · have h2 : di ≤ addr ∧ addr < di + 2 * (k + 1) := by omega
        subst heq1
        have hsub : si + ((di + 1) - di) = si + 1 := by omega
        rw [ite_pos rfl, ite_pos h2, hsub]
      · rw [ite_neg heq1]
        by_cases heq0 : addr = di
        · have h2 : di ≤ addr ∧ addr < di + 2 * (k + 1) := by omega
          subst heq0
          have hsub : si + (addr - addr) = si := by omega
          rw [ite_pos rfl, ite_pos h2, hsub]
        · have h2 : ¬ (di ≤ addr ∧ addr < di + 2 * (k + 1)) := by omega
          rw [ite_neg heq0, ite_neg h2]

/-- **Unbounded Cross-Segment Word-Wide Copy Theorem (`∀ n : Nat`)**:
    `wordWideCopyCross` (`rust16_far_copy`) equals exact `n`-byte `repMovsbCross`! -/
theorem wordWideCopyCross_eq_repMovsbCross (srcMem dstMem : LinearMem) (si di n : Nat) :
    wordWideCopyCross srcMem dstMem si di n = repMovsbCross srcMem dstMem si di n := by
  unfold wordWideCopyCross
  dsimp only []
  have hptrs := repMovswCross_ptrs srcMem dstMem si di (n / 2)
  have hsi1 : (repMovswCross srcMem dstMem si di (n / 2)).2.1 = si + 2 * (n / 2) :=
    congrArg Prod.fst hptrs
  have hdi1 : (repMovswCross srcMem dstMem si di (n / 2)).2.2 = di + 2 * (n / 2) :=
    congrArg Prod.snd hptrs
  by_cases hodd : n % 2 = 1
  · rw [ite_pos hodd]
    apply Prod.ext
    · funext addr
      dsimp only []
      unfold writeLinByte
      rw [hsi1, hdi1, repMovswCross_mem, repMovsbCross_mem]
      by_cases heq : addr = di + 2 * (n / 2)
      · have hin : di ≤ addr ∧ addr < di + n := by omega
        subst heq
        have hsub : si + ((di + 2 * (n / 2)) - di) = si + 2 * (n / 2) := by omega
        rw [ite_pos rfl, ite_pos hin, hsub]
      · rw [ite_neg heq]
        by_cases hw : di ≤ addr ∧ addr < di + 2 * (n / 2)
        · have hin : di ≤ addr ∧ addr < di + n := by omega
          rw [ite_pos hw, ite_pos hin]
        · have hout : ¬ (di ≤ addr ∧ addr < di + n) := by omega
          rw [ite_neg hw, ite_neg hout]
    · dsimp only []
      rw [repMovsbCross_ptrs, hsi1, hdi1]
      apply Prod.ext <;> dsimp only [] <;> omega
  · rw [ite_neg hodd]
    have h2 : 2 * (n / 2) = n := by omega
    apply Prod.ext
    · funext addr
      rw [repMovswCross_mem, repMovsbCross_mem, h2]
    · rw [hptrs, repMovsbCross_ptrs, h2]

/-- Operational semantics of same-segment (`DS = ES`) `REP MOVSW` + odd `MOVSB`
    (`backend/src/mir.rs` `emit_word_copy`), where each step reads and writes the SAME memory `m`. -/
def repMovswSame (m : LinearMem) (si di words : Nat) : LinearMem × Nat × Nat :=
  match words with
  | 0 => (m, si, di)
  | k + 1 =>
    let lo := m si
    let hi := m (si + 1)
    let m1 := writeLinByte m di lo
    let m2 := writeLinByte m1 (di + 1) hi
    repMovswSame m2 (si + 2) (di + 2) k

def wordWideCopySame (m : LinearMem) (si di n : Nat) : LinearMem × Nat × Nat :=
  let p := repMovswSame m si di (n / 2)
  if n % 2 = 1 then
    (writeLinByte p.1 p.2.2 (p.1 p.2.1), p.2.1 + 1, p.2.2 + 1)
  else
    p

theorem repMovswSame_eq_Cross_of_disjoint (srcOrig m : LinearMem) (si di words : Nat)
    (hdisj : si + 2 * words ≤ di ∨ di + 2 * words ≤ si)
    (hagree : ∀ a, si ≤ a → a < si + 2 * words → m a = srcOrig a) :
    repMovswSame m si di words = repMovswCross srcOrig m si di words := by
  induction words generalizing m si di with
  | zero => rfl
  | succ k ih =>
    rw [repMovswSame, repMovswCross]
    have hlo : m si = srcOrig si := hagree si (by omega) (by omega)
    have hhi : m (si + 1) = srcOrig (si + 1) := hagree (si + 1) (by omega) (by omega)
    rw [hlo, hhi]
    apply ih
    · omega
    · intro a hlo_a hhi_a
      unfold writeLinByte
      have hne1 : a ≠ di + 1 := by omega
      have hne0 : a ≠ di := by omega
      rw [ite_neg hne1, ite_neg hne0]
      exact hagree a (by omega) (by omega)

/-- **Unbounded Same-Segment Non-Overlapping Word-Wide Copy Theorem (`∀ n : Nat`)**:
    Whenever `[si, si + n)` and `[di, di + n)` are non-overlapping (`si + n ≤ di ∨ di + n ≤ si`),
    same-segment `REP MOVSW` + odd `MOVSB` (`emit_word_copy`) copies all `n` bytes from the
    original `[si .. si + n)` into `[di .. di + n)` without self-clobbering! -/
theorem wordWideCopySame_spec (m : LinearMem) (si di n : Nat)
    (hdisj : si + n ≤ di ∨ di + n ≤ si) :
    (wordWideCopySame m si di n).2 = (si + n, di + n) ∧
    ∀ addr : Nat,
      (wordWideCopySame m si di n).1 addr =
        if di ≤ addr ∧ addr < di + n then m (si + (addr - di)) else m addr := by
  unfold wordWideCopySame
  dsimp only []
  have hdisj_w : si + 2 * (n / 2) ≤ di ∨ di + 2 * (n / 2) ≤ si := by omega
  have hsame : repMovswSame m si di (n / 2) = repMovswCross m m si di (n / 2) :=
    repMovswSame_eq_Cross_of_disjoint m m si di (n / 2) hdisj_w (fun _ _ _ => rfl)
  rw [hsame]
  have hptrs := repMovswCross_ptrs m m si di (n / 2)
  have hsi1 : (repMovswCross m m si di (n / 2)).2.1 = si + 2 * (n / 2) :=
    congrArg Prod.fst hptrs
  have hdi1 : (repMovswCross m m si di (n / 2)).2.2 = di + 2 * (n / 2) :=
    congrArg Prod.snd hptrs
  by_cases hodd : n % 2 = 1
  · rw [ite_pos hodd]
    have htail_src : (repMovswCross m m si di (n / 2)).1 (si + 2 * (n / 2)) =
        m (si + 2 * (n / 2)) := by
      rw [repMovswCross_mem]
      have hout : ¬ (di ≤ si + 2 * (n / 2) ∧ si + 2 * (n / 2) < di + 2 * (n / 2)) := by omega
      rw [ite_neg hout]
    constructor
    · dsimp only []
      rw [hsi1, hdi1]
      apply Prod.ext <;> dsimp only [] <;> omega
    · intro addr
      dsimp only []
      rw [hsi1, hdi1, htail_src]
      unfold writeLinByte
      rw [repMovswCross_mem]
      by_cases heq : addr = di + 2 * (n / 2)
      · have hin : di ≤ addr ∧ addr < di + n := by omega
        subst heq
        rw [ite_pos rfl, ite_pos hin]
        have hsub : si + ((di + 2 * (n / 2)) - di) = si + 2 * (n / 2) := by omega
        rw [hsub]
      · rw [ite_neg heq]
        by_cases hw : di ≤ addr ∧ addr < di + 2 * (n / 2)
        · have hin : di ≤ addr ∧ addr < di + n := by omega
          rw [ite_pos hw, ite_pos hin]
        · have hout : ¬ (di ≤ addr ∧ addr < di + n) := by omega
          rw [ite_neg hw, ite_neg hout]
  · rw [ite_neg hodd]
    have h2 : 2 * (n / 2) = n := by omega
    constructor
    · rw [hptrs, h2]
    · intro addr
      rw [repMovswCross_mem, h2]

end Rust16Formal.ISA8086
