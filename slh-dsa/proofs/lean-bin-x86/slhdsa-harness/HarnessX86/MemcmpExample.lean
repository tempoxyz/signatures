/-
The hypotheses of memcmp_correct are satisfiable: a concrete state (two mapped 3-byte strings
and a stack slot holding the return address 0) meets CmpPre, and the theorem then says the
code returns a negative int for "abc" vs "abd".
-/
import HarnessX86.Memcmp

namespace HarnessX86
open Janus Janus.Amd64 Janus.Amd64.Tactic
open Janus.Arm64.Memory

def cmpA : Nat := 0x50000000
def cmpB : Nat := 0x50001000
def cmpSp : Nat := 0x70000000

def cmpMem : Memory :=
  { bytes := fun a =>
      if a = cmpA then 0x61 else if a = cmpA + 1 then 0x62 else if a = cmpA + 2 then 0x63
      else if a = cmpB then 0x61 else if a = cmpB + 1 then 0x62 else if a = cmpB + 2 then 0x64
      else 0,
    regions := [⟨cmpA, 3, false⟩, ⟨cmpB, 3, false⟩, ⟨cmpSp, 8, true⟩] }

def cmpState : State :=
  { regs := fun r => if r = 4 then BitVec.ofNat 64 cmpSp
      else if r = 7 then BitVec.ofNat 64 cmpA
      else if r = 6 then BitVec.ofNat 64 cmpB
      else if r = 2 then 3 else 0,
    rip := BitVec.ofNat 64 memcmpBase,
    flags := ⟨none, none, none, none, none, none⟩,
    xmm := fun _ => 0,
    mem := cmpMem }

theorem cmp_pre : CmpPre cmpState := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem cmp_lex : lexCmp (bytesAt cmpMem cmpA 3) (bytesAt cmpMem cmpB 3) = .lt := by
  decide +kernel

/-- The concrete call returns to address 0 with a negative int in EAX, memory untouched. -/
theorem memcmp_nonvacuous : ∃ k s', Program.Steps program cmpState k s' ∧ s'.rip = 0 ∧
    (s'.regs 0 |>.setWidth 32).toInt < 0 ∧ s'.mem = cmpMem := by
  obtain ⟨k, s', hst, hrip, hres, hm, -⟩ := memcmp_correct cmpState rfl cmp_pre
  refine ⟨k, s', hst, ?_, ?_, hm⟩
  · rw [hrip]; decide +kernel
  · have h : lexCmp (bytesAt cmpState.mem (cmpState.regs 7).toNat (cmpState.regs 2).toNat)
        (bytesAt cmpState.mem (cmpState.regs 6).toNat (cmpState.regs 2).toNat) = .lt := cmp_lex
    rw [h] at hres
    exact hres

end HarnessX86
