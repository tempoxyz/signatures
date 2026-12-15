/-
Non-vacuity certificate: constructs a concrete initial x86-64 state satisfying every
hypothesis of `MldsaX86.mldsa_butterfly_correct`.
-/
import MldsaX86.Main

namespace MldsaX86
open Janus.Amd64
open Janus.Arm64.Memory

/-- Concrete non-vacuity witness showing the preconditions of `mldsa_butterfly_correct` are
inhabited for arbitrary `u v zeta : BitVec 32`. -/
theorem mldsa_butterfly_nonvacuous (u v zeta : BitVec 32) :
    ∃ (s0 s1 : State),
      program.run 20 s0 = .ok (.returned s1) ∧
      (s1.regs 0).truncate 32 = (butterflySpec u v zeta).2.2 ∧
      BitVec.ofNat 32 (s1.mem.readLE 0x10000 4) = (butterflySpec u v zeta).1 ∧
      BitVec.ofNat 32 (s1.mem.readLE 0x10004 4) = (butterflySpec u v zeta).2.1 := by
  let mem : Memory :=
    { bytes := fun _ => 0
      regions := [{ base := 0x10000, size := 0x1000, writable := true }] }
  let regs : Nat → W64 := fun r =>
    if r = 7 then u.zeroExtend 64
    else if r = 6 then v.zeroExtend 64
    else if r = 2 then zeta.zeroExtend 64
    else if r = 1 then BitVec.ofNat 64 0x10000
    else if r = 4 then BitVec.ofNat 64 0x10100
    else 0
  let s0 : State := { (default : State) with rip := BitVec.ofNat 64 base, regs := regs, mem := mem }
  have h := mldsa_butterfly_correct s0 u v zeta 0x10000 0x10100
    rfl
    (by simp [s0, regs, BitVec.truncate_eq_setWidth, BitVec.zeroExtend])
    (by simp [s0, regs, BitVec.truncate_eq_setWidth, BitVec.zeroExtend])
    (by simp [s0, regs, BitVec.truncate_eq_setWidth, BitVec.zeroExtend])
    (by simp [s0, regs])
    (by simp [s0, regs])
    (by dsimp [s0]; decide)
    (by dsimp [s0]; decide)
    (Or.inl (by omega))
    (by dsimp [s0]; decide)
  obtain ⟨s1, hrun, h0, h1, h2, _, _, _⟩ := h
  exact ⟨s0, s1, hrun, h0, h1, h2⟩

end MldsaX86
