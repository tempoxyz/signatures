/-
The hypotheses of `permute_correct` are satisfiable: a concrete machine state (the
round-constant table mapped read-only, a stack window and a buffer mapped writable) meets all of
them, so the theorem is not vacuous.
-/
import HarnessX86.Main

namespace HarnessX86
open Janus.Amd64
open Janus.Arm64.Memory

def exF : Nat := 0x70000000
def exP : Nat := 0x60000000

def exMem : Memory :=
  { bytes := fun a => if rodataBase ≤ a ∧ a < rodataBase + 192
      then BitVec.ofNat 8 (rodata.getD (a - rodataBase) 0) else 0,
    regions := [⟨rodataBase, 192, false⟩, ⟨exF, 248, true⟩, ⟨exP, 200, true⟩] }

def exState : State :=
  { regs := fun r => if r = 4 then BitVec.ofNat 64 (exF + 240)
      else if r = 7 then BitVec.ofNat 64 exP else 0,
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
  have : ∀ i, i < 192 → (exMem.bytes (rodataBase + i)).toNat = rodata.getD i 0 := by decide +kernel
  intro i hi
  have hi' : i < 192 := by rw [rodata_len] at hi; exact hi
  rw [this i hi', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem ex_setup : Setup exF exP exMem :=
  ⟨by decide +kernel, by decide +kernel, by decide +kernel, ex_data⟩

theorem ex_ret : exMem.readLE (exF + 240) 8 = 0 := by decide +kernel

/-- The concrete state runs to its return address with the buffer permuted. -/
theorem permute_nonvacuous : ∃ n s', (program.withExit 0).run n exState = .ok (.returned s') ∧
    lanesAt s'.mem exP = Spec.Keccak.permute (lanesAt exMem exP) := by
  have h := permute_correct exState exF exP ex_setup rfl rfl rfl
    (by show OutCode (exMem.readLE (exF + 240) 8); rw [ex_ret]; left; decide)
    (by show exMem.readLE (exF + 240) 8 < 2 ^ 47; rw [ex_ret]; decide)
  obtain ⟨n, s', hrun, hl, -⟩ := h
  refine ⟨n, s', ?_, hl⟩
  have : exState.mem.readLE (exF + 240) 8 = 0 := ex_ret
  rw [this] at hrun
  exact hrun

end HarnessX86
