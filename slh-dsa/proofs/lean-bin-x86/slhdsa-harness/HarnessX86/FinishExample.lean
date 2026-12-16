/-
The hypotheses of sponge_finish_shake256 are satisfiable: a concrete state (the round-constant
table mapped read-only, a 296-byte stack window, a zeroed sponge at absorb position 0 and a
32-byte output buffer) meets them, so the theorem says this call writes SHAKE256("") into the
buffer and returns to address 0; shake256_empty_kat ties that to the FIPS 202 known answer.
-/
import HarnessX86.FinishProof

namespace HarnessX86
open Janus Janus.Amd64 Janus.Amd64.Tactic
open Janus.Arm64.Memory

def finF : Nat := 0x70000000
def finP : Nat := 0x60000000
def finO : Nat := 0x50000000

def finMem : Memory :=
  { bytes := fun a => if rodataBase ≤ a ∧ a < rodataBase + 192
      then BitVec.ofNat 8 (rodata.getD (a - rodataBase) 0) else 0,
    regions := [⟨rodataBase, 192, false⟩, ⟨finF, 296, true⟩, ⟨finP, 200, true⟩,
      ⟨finP + 200, 8, false⟩, ⟨finO, 32, true⟩] }

def finState : State :=
  { regs := fun r => if r = 4 then BitVec.ofNat 64 (finF + 288)
      else if r = 7 then BitVec.ofNat 64 finP
      else if r = 6 then BitVec.ofNat 64 finO
      else if r = 2 then 32 else 0,
    rip := BitVec.ofNat 64 finishBase,
    flags := ⟨none, none, none, none, none, none⟩,
    xmm := fun _ => 0,
    mem := finMem }

set_option maxRecDepth 20000 in
theorem fin_data : program.DataLoaded finMem := by
  intro d hd
  simp only [program, List.mem_cons, List.not_mem_nil, or_false] at hd
  subst hd
  refine ⟨by decide +kernel, ?_⟩
  have : ∀ i, i < 192 → (finMem.bytes (rodataBase + i)).toNat = rodata.getD i 0 := by
    decide +kernel
  intro i hi
  have hi' : i < 192 := by rw [rodata_len] at hi; exact hi
  rw [this i hi', List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  rfl

theorem fin_pre : FinPre finState := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fin_data⟩ <;> decide +kernel

theorem fin_empty : (lanesAt finState.mem (finState.regs 7).toNat,
    finState.mem.readLE ((finState.regs 7).toNat + 200) 8) =
    ([] : Spec.Bytes).foldl Spec.Keccak.feed Spec.Keccak.initial := by
  decide +kernel

/-- The concrete call returns to address 0 with SHAKE256("", 32) in the output buffer. -/
theorem sponge_finish_nonvacuous : ∃ k s', Program.Steps program finState k s' ∧ s'.rip = 0 ∧
    outBytes s'.mem finO 32 = Spec.shake256 [] 32 := by
  obtain ⟨k, s', hst, hrip, hout⟩ := sponge_finish_shake256 [] finState rfl ⟨fin_pre, fin_empty⟩
  refine ⟨k, s', hst, ?_, hout⟩
  rw [hrip]; decide +kernel

/-- The specification agrees with the FIPS 202 known answer for SHAKE256("", 32). -/
theorem shake256_empty_kat : Spec.shake256 [] 32 =
    [0x46, 0xb9, 0xdd, 0x2b, 0x0b, 0xa8, 0x8d, 0x13, 0x23, 0x3b, 0x3f, 0xeb, 0x74, 0x3e, 0xeb, 0x24,
    0x3f, 0xcd, 0x52, 0xea, 0x62, 0xb8, 0x1b, 0x82, 0xb5, 0x0c, 0x27, 0x64, 0x6e, 0xd5, 0x76, 0x2f] := by
  decide +kernel

/-- So the compiled code writes the FIPS 202 known answer. -/
theorem sponge_finish_kat : ∃ k s', Program.Steps program finState k s' ∧ s'.rip = 0 ∧
    outBytes s'.mem finO 32 =
    [0x46, 0xb9, 0xdd, 0x2b, 0x0b, 0xa8, 0x8d, 0x13, 0x23, 0x3b, 0x3f, 0xeb, 0x74, 0x3e, 0xeb, 0x24,
    0x3f, 0xcd, 0x52, 0xea, 0x62, 0xb8, 0x1b, 0x82, 0xb5, 0x0c, 0x27, 0x64, 0x6e, 0xd5, 0x76, 0x2f] := by
  obtain ⟨k, s', hst, hrip, hout⟩ := sponge_finish_nonvacuous
  exact ⟨k, s', hst, hrip, hout.trans shake256_empty_kat⟩

end HarnessX86
