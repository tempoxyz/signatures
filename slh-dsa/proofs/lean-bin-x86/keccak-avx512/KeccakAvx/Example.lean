/-
The hypotheses of absorb_correct are satisfiable: a concrete machine state (.rodata mapped
read-only, a writable state buffer, one readable input block and a return-address slot) meets
all of them, so the theorem is not vacuous.
-/
import KeccakAvx.Main

namespace KeccakAvx
open Janus.Amd64
open Janus.Arm64.Memory

def exP : Nat := 0x60000000
def exI : Nat := 0x61000000
def exF : Nat := 0x70000000

def exMem : Memory :=
  { bytes := fun a => if rodataBase ≤ a ∧ a < rodataBase + 1792
      then BitVec.ofNat 8 (rodata.getD (a - rodataBase) 0) else 0,
    regions := [⟨rodataBase, 1792, false⟩, ⟨exP, 200, true⟩, ⟨exI, 136, false⟩, ⟨exF, 8, false⟩] }

def exState : State :=
  { regs := fun r => if r = 4 then BitVec.ofNat 64 exF
      else if r = 7 then BitVec.ofNat 64 exP
      else if r = 6 then BitVec.ofNat 64 exI
      else if r = 2 then BitVec.ofNat 64 136 else 0,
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
  intro i hi
  have hi' : i < 1792 := by rw [rodata_len] at hi; exact hi
  have hlt : rodata.all (fun b => decide (b < 256)) = true := by decide +kernel
  have hm : rodata.getD i 0 ∈ rodata := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi
  have hb : rodata.getD i 0 < 256 := of_decide_eq_true (List.all_eq_true.1 hlt _ hm)
  have e : exMem.bytes (rodataBase + i) = BitVec.ofNat 8 (rodata.getD i 0) := by
    simp only [exMem, Nat.le_add_right, Nat.add_lt_add_iff_left, hi', and_self, ↓reduceIte,
      Nat.add_sub_cancel_left]
  rw [e, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi]
  rfl

theorem ex_setup : Setup exP exI 136 exF exMem where
  buf := by decide +kernel
  inp := by
    intro t ht
    rw [show t = 0 by omega]
    decide +kernel
  ret := by decide +kernel
  bP := by unfold exP; omega
  bI := by unfold exI; omega
  disjI := by unfold exP exI; omega
  disjF := by unfold exP exF; omega
  data := ex_data

theorem ex_ret : exMem.readLE exF 8 = 0 := by decide +kernel

/-- The concrete state runs to its return address with one block absorbed into the buffer. -/
theorem absorb_nonvacuous : ∃ k s', (program.withExit 0).run k exState = .ok (.returned s') ∧
    lanesAt s'.mem exP = absorbN exMem exI (lanesAt exMem exP) 1 := by
  have h := absorb_correct exState exP exI 136 exF ex_setup rfl rfl rfl rfl (by decide) rfl
    (by show OutCode (exMem.readLE exF 8); rw [ex_ret]; left; decide)
    (by show exMem.readLE exF 8 < 2 ^ 47; rw [ex_ret]; decide)
  obtain ⟨k, s', hrun, hl, -⟩ := h
  refine ⟨k, s', ?_, hl⟩
  have : exState.mem.readLE exF 8 = 0 := ex_ret
  rw [this] at hrun
  exact hrun

end KeccakAvx



