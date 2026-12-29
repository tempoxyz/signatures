/-
Non-vacuity certificates: construct concrete initial x86-64 states satisfying every
hypothesis of the ML-DSA binary correctness theorems (including all 5 live-linked
`ml_dsa::proof_harness` kernels).
-/
import MldsaX86.Main
import MldsaX86.HighBits
import MldsaX86.UseHint
import MldsaX86.ModPlusMinus
import MldsaX86.Power2RoundNorm
import MldsaX86.Decompose

namespace MldsaX86
open Janus Janus.Amd64 Janus.Amd64.Tactic
open Janus.Arm64.Memory

private def testMem : Memory :=
  { bytes := fun _ => 0
    regions := [{ base := 0x10000, size := 0x1000, writable := true }] }

/-- 1. Non-vacuity witness for mldsa_butterfly_correct. -/
theorem mldsa_butterfly_nonvacuous (u v zeta : BitVec 32) :
    ∃ (s0 s1 : State),
      program.run 20 s0 = .ok (.returned s1) ∧
      (s1.regs 0).truncate 32 = (butterflySpec u v zeta).2.2 ∧
      BitVec.ofNat 32 (s1.mem.readLE 0x10000 4) = (butterflySpec u v zeta).1 ∧
      BitVec.ofNat 32 (s1.mem.readLE 0x10004 4) = (butterflySpec u v zeta).2.1 := by
  let regs : Nat → W64 := fun r =>
    if r = 7 then u.zeroExtend 64
    else if r = 6 then v.zeroExtend 64
    else if r = 2 then zeta.zeroExtend 64
    else if r = 1 then BitVec.ofNat 64 0x10000
    else if r = 4 then BitVec.ofNat 64 0x10100
    else 0
  let s0 : State := { (default : State) with rip := BitVec.ofNat 64 base_butterfly, regs := regs, mem := testMem }
  have h := mldsa_butterfly_correct s0 u v zeta 0x10000 0x10100
    rfl
    (by simp [s0, regs, BitVec.truncate_eq_setWidth, BitVec.zeroExtend])
    (by simp [s0, regs, BitVec.truncate_eq_setWidth, BitVec.zeroExtend])
    (by simp [s0, regs, BitVec.truncate_eq_setWidth, BitVec.zeroExtend])
    (by simp [s0, regs])
    (by simp [s0, regs])
    (by dsimp [s0, testMem]; decide)
    (by dsimp [s0, testMem]; decide)
    (Or.inl (by omega))
    (by dsimp [s0, testMem]; decide)
  obtain ⟨s1, hrun, h0, h1, h2, _, _, _⟩ := h
  exact ⟨s0, s1, hrun, h0, h1, h2⟩

/-- 2. Non-vacuity witness for mldsa_high_bits_44_correct. -/
theorem mldsa_high_bits_44_nonvacuous (x : BitVec 32) :
    ∃ (s0 s1 : State),
      program.run 11 s0 = .ok (.returned s1) ∧
      (s1.regs 0).truncate 32 = highBits44Spec x := by
  let regs : Nat → W64 := fun r =>
    if r = 7 then x.zeroExtend 64
    else if r = 4 then BitVec.ofNat 64 0x10100
    else 0
  let s0 : State := { (default : State) with rip := BitVec.ofNat 64 base_highBits44, regs := regs, mem := testMem }
  have h := mldsa_high_bits_44_correct s0 x 0x10100 rfl
    (by simp [s0, regs, BitVec.truncate_eq_setWidth, BitVec.zeroExtend])
    (by simp [s0, regs])
    (by dsimp [s0, testMem]; decide)
    (by dsimp [s0, testMem]; decide)
  obtain ⟨s1, hrun, h0, _, _, _⟩ := h
  exact ⟨s0, s1, hrun, h0⟩

/-- 3. Non-vacuity witness for mldsa_high_bits_6587_correct. -/
theorem mldsa_high_bits_6587_nonvacuous (x : BitVec 32) :
    ∃ (s0 s1 : State),
      program.run 10 s0 = .ok (.returned s1) ∧
      (s1.regs 0).truncate 32 = highBits6587Spec x := by
  let regs : Nat → W64 := fun r =>
    if r = 7 then x.zeroExtend 64
    else if r = 4 then BitVec.ofNat 64 0x10100
    else 0
  let s0 : State := { (default : State) with rip := BitVec.ofNat 64 base_highBits6587, regs := regs, mem := testMem }
  have h := mldsa_high_bits_6587_correct s0 x 0x10100 rfl
    (by simp [s0, regs, BitVec.truncate_eq_setWidth, BitVec.zeroExtend])
    (by simp [s0, regs])
    (by dsimp [s0, testMem]; decide)
    (by dsimp [s0, testMem]; decide)
  obtain ⟨s1, hrun, h0, _, _, _⟩ := h
  exact ⟨s0, s1, hrun, h0⟩

/-- 4. Non-vacuity witness for mldsa_use_hint_44_correct. -/
theorem mldsa_use_hint_44_nonvacuous (h r : BitVec 32) :
    ∃ (s0 s1 : State),
      program.run 28 s0 = .ok (.returned s1) ∧
      (s1.regs 0).truncate 32 = useHint44Spec h r := by
  let regs : Nat → W64 := fun reg =>
    if reg = 7 then h.zeroExtend 64
    else if reg = 6 then r.zeroExtend 64
    else if reg = 4 then BitVec.ofNat 64 0x10100
    else 0
  let s0 : State := { (default : State) with rip := BitVec.ofNat 64 base_useHint44, regs := regs, mem := testMem }
  have hc := mldsa_use_hint_44_correct s0 h r 0x10100 rfl
    (by simp [s0, regs, BitVec.truncate_eq_setWidth, BitVec.zeroExtend])
    (by simp [s0, regs, BitVec.truncate_eq_setWidth, BitVec.zeroExtend])
    (by simp [s0, regs])
    (by dsimp [s0, testMem]; decide)
    (by dsimp [s0, testMem]; decide)
  obtain ⟨s1, hrun, h0, _, _, _⟩ := hc
  exact ⟨s0, s1, hrun, h0⟩

/-- 5. Non-vacuity witness for mldsa_use_hint_6587_correct. -/
theorem mldsa_use_hint_6587_nonvacuous (h r : BitVec 32) :
    ∃ (s0 s1 : State),
      program.run 27 s0 = .ok (.returned s1) ∧
      (s1.regs 0).truncate 32 = useHint6587Spec h r := by
  let regs : Nat → W64 := fun reg =>
    if reg = 7 then h.zeroExtend 64
    else if reg = 6 then r.zeroExtend 64
    else if reg = 4 then BitVec.ofNat 64 0x10100
    else 0
  let s0 : State := { (default : State) with rip := BitVec.ofNat 64 base_useHint6587, regs := regs, mem := testMem }
  have hc := mldsa_use_hint_6587_correct s0 h r 0x10100 rfl
    (by simp [s0, regs, BitVec.truncate_eq_setWidth, BitVec.zeroExtend])
    (by simp [s0, regs, BitVec.truncate_eq_setWidth, BitVec.zeroExtend])
    (by simp [s0, regs])
    (by dsimp [s0, testMem]; decide)
    (by dsimp [s0, testMem]; decide)
  obtain ⟨s1, hrun, h0, _, _, _⟩ := hc
  exact ⟨s0, s1, hrun, h0⟩

/-- 6. Non-vacuity witness for live-linked `mldsa_mod_plus_minus_correct`. -/
theorem mldsa_mod_plus_minus_nonvacuous (x : BitVec 32) :
    ∃ (s0 : State), Reaches program s0 (IsReturn fun s1 =>
      (s1.regs 0).truncate 32 = modPlusMinusSpec x) := by
  let regs : Nat → W64 := fun r =>
    if r = 7 then x.zeroExtend 64
    else if r = 4 then BitVec.ofNat 64 0x10100
    else 0
  let s0 : State := { (default : State) with rip := BitVec.ofNat 64 base_modPlusMinus, regs := regs, mem := testMem }
  have h := mldsa_mod_plus_minus_correct s0 x 0x10100 rfl
    (by simp [s0, regs, BitVec.truncate_eq_setWidth, BitVec.zeroExtend])
    (by simp [s0, regs])
    (by omega)
    (by dsimp [s0, testMem]; decide)
    (by dsimp [s0, testMem]; decide)
    (by dsimp [s0, testMem]; decide)
  exact ⟨s0, Reaches.mono h (fun o ho => by cases o with | returned s1 => exact ho.1 | stub _ _ _ => cases ho)⟩

/-- 7. Non-vacuity witness for live-linked `mldsa_power2round_correct`. -/
theorem mldsa_power2round_nonvacuous (x : BitVec 32) (hxq : x.toNat < q) :
    ∃ (s0 : State), Reaches program s0 (IsReturn fun s1 =>
      s1.regs 0 = power2RoundSpec x) := by
  let regs : Nat → W64 := fun r =>
    if r = 7 then x.zeroExtend 64
    else if r = 4 then BitVec.ofNat 64 0x10100
    else 0
  let s0 : State := { (default : State) with rip := BitVec.ofNat 64 base_power2round, regs := regs, mem := testMem }
  have h := mldsa_power2round_correct s0 x 0x10100 hxq rfl
    (by simp [s0, regs, BitVec.zeroExtend])
    (by simp [s0, regs])
    (by omega)
    (by dsimp [s0, testMem]; decide)
    (by dsimp [s0, testMem]; decide)
    (by dsimp [s0, testMem]; decide)
  exact ⟨s0, Reaches.mono h (fun o ho => by cases o with | returned s1 => exact ho.1 | stub _ _ _ => cases ho)⟩

/-- 9. Non-vacuity witness for live-linked `mldsa_elem_infinity_norm_correct`. -/
theorem mldsa_elem_infinity_norm_nonvacuous (x : BitVec 32) :
    ∃ (s0 : State), Reaches program s0 (IsReturn fun s1 =>
      (s1.regs 0).setWidth 32 = elemInfinityNormSpec x) := by
  let regs : Nat → W64 := fun r =>
    if r = 7 then x.zeroExtend 64
    else if r = 4 then BitVec.ofNat 64 0x10100
    else 0
  let s0 : State := { (default : State) with rip := BitVec.ofNat 64 base_elemInfinityNorm, regs := regs, mem := testMem }
  have h := mldsa_elem_infinity_norm_correct s0 x 0x10100 rfl
    (by simp [s0, regs, BitVec.zeroExtend])
    (by simp [s0, regs])
    (by omega)
    (by dsimp [s0, testMem]; decide)
    (by dsimp [s0, testMem]; decide)
    (by dsimp [s0, testMem]; decide)
  exact ⟨s0, Reaches.mono h (fun o ho => by cases o with | returned s1 => exact ho.1 | stub _ _ _ => cases ho)⟩

/-- 10. Non-vacuity witness for live-linked `mldsa_elem_decompose_44_correct`. -/
theorem mldsa_elem_decompose_44_nonvacuous (x : BitVec 32) (hxq : x.toNat < q) :
    ∃ (s0 : State), Reaches program s0 (IsReturn fun s1 =>
      s1.regs 0 = elemDecompose44Spec x) := by
  let regs : Nat → W64 := fun r =>
    if r = 7 then x.zeroExtend 64
    else if r = 4 then BitVec.ofNat 64 0x10100
    else 0
  let s0 : State := { (default : State) with rip := BitVec.ofNat 64 base_elemDecompose44, regs := regs, mem := testMem }
  have h := mldsa_elem_decompose_44_correct s0 x 0x10100 hxq rfl
    (by simp [s0, regs, BitVec.zeroExtend])
    (by simp [s0, regs])
    (by omega)
    (by dsimp [s0, testMem]; decide)
    (by dsimp [s0, testMem]; decide)
    (by dsimp [s0, testMem]; decide)
  exact ⟨s0, Reaches.mono h (fun o ho => by cases o with | returned s1 => exact ho.1 | stub _ _ _ => cases ho)⟩

/-- 11. Non-vacuity witness for live-linked `mldsa_elem_decompose_65_87_correct`. -/
theorem mldsa_elem_decompose_65_87_nonvacuous (x : BitVec 32) (hxq : x.toNat < q) :
    ∃ (s0 : State), Reaches program s0 (IsReturn fun s1 =>
      s1.regs 0 = elemDecompose6587Spec x) := by
  let regs : Nat → W64 := fun r =>
    if r = 7 then x.zeroExtend 64
    else if r = 4 then BitVec.ofNat 64 0x10100
    else 0
  let s0 : State := { (default : State) with rip := BitVec.ofNat 64 base_elemDecompose6587, regs := regs, mem := testMem }
  have h := mldsa_elem_decompose_65_87_correct s0 x 0x10100 hxq rfl
    (by simp [s0, regs, BitVec.zeroExtend])
    (by simp [s0, regs])
    (by omega)
    (by dsimp [s0, testMem]; decide)
    (by dsimp [s0, testMem]; decide)
    (by dsimp [s0, testMem]; decide)
  exact ⟨s0, Reaches.mono h (fun o ho => by cases o with | returned s1 => exact ho.1 | stub _ _ _ => cases ho)⟩

end MldsaX86
