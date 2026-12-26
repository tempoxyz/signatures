/-
Process semantics for the static, single-threaded Linux x86-64 harness.

An ordinary stretch is exactly Janus Program.Steps. At a decoded 0f 05 the
kernel can service only read(0), write(1), or exit. We use finite, blocking
stdin and successful full transfers (matching the Arm process proofs).
Registers RCX/R11 and flags may be arbitrary on every syscall return.
No return-address sentinel, callee hooks or successful stuck states.
-/
import HarnessX86.Image
import Janus.Amd64.Tactic

namespace HarnessX86.Process
open Janus.Amd64 Janus.Amd64.Tactic

abbrev Bytes := List (BitVec 8)
abbrev inputBase : Nat := 0x1228db8
abbrev inputSize : Nat := 0x100000
abbrev bssBase : Nat := 0x228db0
abbrev bssEnd : Nat := inputBase + inputSize
abbrev stackSize : Nat := 0x40000

/-- Process-entry registers and stack contents are not chosen by the proof.
The section directory (not used in loading) can be anywhere in the file. -/
structure Boot where
  raw : State
  shoff : BitVec 64

def Boot.Valid (b : Boot) : Prop :=
  bssEnd + stackSize ≤ (b.raw.regs 4).toNat ∧ (b.raw.regs 4).toNat < 2 ^ 47 ∧
  (b.raw.regs 4).toNat % 16 = 0

/-- Regions of the four validated PT_LOADs, including zero-fill, plus stack
headroom. The harness never needs to modify the GOT. -/
def regions (sp : Nat) : List Region :=
  [⟨sp - stackSize, stackSize, true⟩, ⟨bssBase, 0x1100008, true⟩,
   ⟨0x200000, 0x34ec, false⟩, ⟨0x2044f0, 0x228ad, false⟩,
   ⟨0x227da0, 0x260, false⟩]

/-- RX data reads use the same bytes as instruction fetch. -/
private def otherByte (b : Boot) (a : Nat) : BitVec 8 :=
  if a < 0x200000 then 0
  else if a < 0x200200 then BitVec.ofNat 8 ((header b.shoff)[a - 0x200000]?.getD 0)
  else if a < 0x2034ec then BitVec.ofNat 8 (roTail[a - 0x200260]?.getD 0)
  else if a < 0x226d9d then BitVec.ofNat 8 (((image.fetch a).getD []).headD 0)
  else if a < 0x227db0 then BitVec.ofNat 8 (got[a - 0x227da0]?.getD 0)
  else if a < bssEnd then 0
  else b.raw.mem.bytes a

def tableBytes (a : Nat) : BitVec 8 := BitVec.ofNat 8 (jumps[a - 0x200200]?.getD 0)

def mappedByte (b : Boot) (a : Nat) : BitVec 8 :=
  if 0x200200 ≤ a ∧ a < 0x200260 then tableBytes a else otherByte b a

theorem table_byte (b : Boot) (a : Nat) (h : 0x200200 ≤ a ∧ a < 0x200260) :
    mappedByte b a = tableBytes a :=
  ite_eq_left h

def load (b : Boot) : State :=
  { b.raw with
    rip := BitVec.ofNat 64 entry, df := false,
    mem := ⟨mappedByte b, regions (b.raw.regs 4).toNat⟩ }

/-- Kernel-side buffer transfers. Memory access checks are premises of the
corresponding transition; the size cap is Linux MAX_RW_COUNT. -/
def putBytes (m : Memory) (addr : Nat) (xs : Bytes) : Memory :=
  { m with bytes := fun a =>
      if addr ≤ a ∧ a < addr + xs.length then xs[a - addr]?.getD 0 else m.bytes a }

def getBytes (m : Memory) (addr n : Nat) : Bytes :=
  (List.range n).map fun i => m.bytes (addr + i)

structure Clobber where
  rcx : W64
  r11 : W64
  flags : Flags

def resume (s : State) (c : Clobber) (n : Nat) (m : Memory) : State :=
  { s with
    rip := s.rip + 2, mem := m, flags := c.flags,
    regs := fun r => if r = 0 then BitVec.ofNat 64 n else if r = 1 then c.rcx
      else if r = 11 then c.r11 else s.regs r }

def isSyscall (p : Program) (s : State) : Prop :=
  (p.fetch s.rip.toNat).bind decode = some (.syscall, 2)

def port (s : State) (op fd : W64) (addr n : Nat) : Prop :=
  s.regs 0 = op ∧ s.regs 7 = fd ∧ (s.regs 6).toNat = addr ∧ (s.regs 2).toNat = n

/-- An inductive, finite derivation, not a partial-correctness implication.
All possible syscall clobbers have to lead to the very same observation. -/
inductive Runs (p : Program) : State → Bytes → Bytes → Nat → Prop where
  | cpu {s t : State} {i o : Bytes} {status k : Nat} :
      Program.Steps p s k t → Runs p t i o status → Runs p s i o status
  | read {s : State} {i o : Bytes} {status a n : Nat} :
      isSyscall p s → port s 0 0 a n → n ≤ 0x7ffff000 →
      s.mem.accessible a n true = true →
      (∀ c, Runs p (resume s c (i.take n).length (putBytes s.mem a (i.take n)))
        (i.drop n) o status) → Runs p s i o status
  | write {s : State} {i o : Bytes} {status a n : Nat} :
      isSyscall p s → port s 1 1 a n → n ≤ 0x7ffff000 →
      s.mem.accessible a n false = true →
      (∀ c, Runs p (resume s c n s.mem) i o status) →
      Runs p s i (getBytes s.mem a n ++ o) status
  | exit {s : State} {i : Bytes} {status : Nat} :
      isSyscall p s → s.regs 0 = 60 → s.regs 7 = BitVec.ofNat 64 status → status < 256 →
      Runs p s i [] status

def ElfCorrect (i o : Bytes) (status : Nat) : Prop :=
  ∀ b : Boot, b.Valid → Runs image (load b) i o status

/-- A concrete process-entry witness; no hypothesis about code behaviour. -/
def exampleBoot : Boot :=
  ⟨{ (default : State) with regs := fun r => if r = 4 then 0x7fffffffe000 else 0 }, 0⟩

theorem boot_valid : exampleBoot.Valid := by
  unfold Boot.Valid; decide +kernel

theorem via {s : State} {pc : W64} {P : State → Prop} {i o : Bytes} {status : Nat}
    (h : ReachesRet image pc s P)
    (k : ∀ t, t.rip = pc → P t → Runs image t i o status) :
    Runs image s i o status := by
  obtain ⟨_, t, ht, hr, hp⟩ := h
  exact .cpu ht (k t hr hp)

theorem syscallAt {s : State} {pc : W64} (hr : s.rip = pc)
    (h : (front.fetch pc.toNat).bind decode = some (.syscall, 2)) : isSyscall image s := by
  unfold isSyscall image
  rw [hr]
  cases hf : front.fetch pc.toNat with
  | none => simp [hf] at h
  | some bs =>
    rw [Program.fetch_link rest hf]
    rwa [hf] at h

end HarnessX86.Process
