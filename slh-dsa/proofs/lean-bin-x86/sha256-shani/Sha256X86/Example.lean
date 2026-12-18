/-
The hypotheses of `compress_correct` are satisfiable: a concrete machine state (the
round-constant table mapped read-only, a writable 32-byte state buffer, a read-only 64-byte
block and an 8-byte stack slot holding the return address) meets all of them, so the theorem
is not vacuous.
-/
import Sha256X86.Main

namespace Sha256X86
open Janus.Arm64.Memory

def exD : Nat := 0x60000000
def exB : Nat := 0x50000000
def exSP : Nat := 0x70000000

def exMem : Janus.Arm64.Memory :=
  { bytes := fun a => if rodataBase ≤ a ∧ a < rodataBase + 272
      then BitVec.ofNat 8 (rodata.getD (a - rodataBase) 0)
      else if exB ≤ a ∧ a < exB + 64 then BitVec.ofNat 8 (a - exB) else 0,
    regions := [⟨rodataBase, 272, false⟩, ⟨exD, 32, true⟩, ⟨exB, 64, false⟩, ⟨exSP, 8, false⟩] }

def exState : Janus.Amd64.State :=
  { regs := fun r => if r = 4 then BitVec.ofNat 64 exSP
      else if r = 7 then BitVec.ofNat 64 exD
      else if r = 6 then BitVec.ofNat 64 exB else 0,
    rip := BitVec.ofNat 64 base,
    flags := ⟨none, none, none, none, none, none⟩,
    xmm := fun _ => 0,
    mem := exMem }

set_option maxRecDepth 20000 in
theorem ex_data : program.DataLoaded exMem := by
  intro d hd
  simp only [program, List.mem_cons, List.not_mem_nil, or_false] at hd
  subst hd
  refine ⟨by decide +kernel, ?_⟩
  have : ∀ i, i < 272 → (exMem.bytes (rodataBase + i)).toNat = rodata.getD i 0 := by decide +kernel
  intro i hi
  have hi' : i < 272 := by rw [rodata_len] at hi; exact hi
  rw [this i hi', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem ex_setup : Setup exD exB exSP exMem :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ex_data⟩

theorem ex_ret : exMem.readLE exSP 8 = 0 := by decide +kernel

/-- The concrete state runs to its return address with the buffer compressed. -/
theorem compress_nonvacuous : ∃ n s', (program.withExit 0).run n exState = .ok (.returned s') ∧
    stAt s'.mem exD = Spec.SHA256.compress (stAt exMem exD) (blockAt exMem exB) := by
  have h := compress_correct exState exD exB exSP ex_setup rfl rfl rfl rfl
    (by show OutCode (exMem.readLE exSP 8); rw [ex_ret]; left; decide)
    (by show exMem.readLE exSP 8 < 2 ^ 47; rw [ex_ret]; decide)
  obtain ⟨n, s', hrun, hl, -⟩ := h
  refine ⟨n, s', ?_, hl⟩
  have : exState.mem.readLE exSP 8 = 0 := ex_ret
  rw [this] at hrun
  exact hrun

end Sha256X86
