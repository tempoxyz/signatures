import Release.Funs

open Aeneas Aeneas.Std Result ml_dsa_gate_a CoreArch.Raw
open module_lattice.simd.avx2

namespace MlReleaseAvx2
set_option linter.internalConstructors false
set_option maxHeartbeats 1200000

abbrev Reg := CoreArch.core.core_arch.x86.__m256i

/-- Hardware preconditions of the two instruction families, not CPUID decisions. -/
structure Features : Prop where
  avx : target_feature_enabled "avx" = true
  avx2 : target_feature_enabled "avx2" = true

def lane (v : Reg) (i : Nat) : I32 := ⟨getLane v.bits 32 i⟩
def wide (v : Reg) (i : Nat) : BitVec 64 := getLane v.bits 64 i
def byte (v : Reg) (i : Fin 32) : U8 := ⟨getLane v.bits 8 i.val⟩

def product (x y : I32) : BitVec 64 := x.bv.signExtend 64 * y.bv.signExtend 64

theorem wide_even (v : Reg) (k : Nat) :
    (lane v (2*k)).bv = (wide v k).extractLsb' 0 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane, I32.bv, wide, getLane, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, Nat.zero_add, hi, show i < 64 by omega, show 2*k*32 = k*64 by omega]

theorem wide_odd (v : Reg) (k : Nat) :
    (lane v (2*k+1)).bv = (wide v k).extractLsb' 32 32 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [lane, I32.bv, wide, getLane, BitVec.getLsbD_extractLsb', decide_true, Bool.true_and, hi, show 32+i < 64 by omega,
    show (2*k+1)*32 = k*64+32 by omega, Nat.add_assoc]

theorem low_product (x y : I32) :
    (product x y).extractLsb' 0 32 = x.bv * y.bv := by
  have e (a : BitVec 32) : (a.signExtend 64).extractLsb' 0 32 = a := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, hi, Nat.zero_add, show i < 64 by omega, decide_true, Bool.true_and, ↓reduceIte]
  unfold product
  rw [BitVec.extractLsb'_mul (by decide), e, e]

theorem high_product (x y : I32) :
    module_lattice.montgomery.LaneI32.fqmul.closure.Insts.CoreOpsFunctionFnPairI32I32.call
      () (x,y) = ok ⟨(product x y).extractLsb' 32 32⟩ := by
  unfold module_lattice.montgomery.LaneI32.fqmul.closure.Insts.CoreOpsFunctionFnPairI32I32.call
    module_lattice.montgomery.mul_i32 core.num.I32.BITS
  simp only [lift, bind_ok]
  change ok (⟨((product x y).sshiftRight 32).signExtend 32⟩ : I32) = _
  congr 2
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_signExtend, BitVec.getLsbD_sshiftRight,
    hi, show 32+i < 64 by omega, show i < 64 by omega, show ¬64 ≤ i by omega, decide_true,
    decide_false, Bool.not_false, Bool.true_and, ↓reduceIte]

theorem vpmuldq (h : Features) (a b : Reg) :
    ∃ r, core.core_arch.x86.avx2._mm256_mul_epi32 a b = ok r ∧
      ∀ k, k < 4 → wide r k = product (lane a (2*k)) (lane b (2*k)) := by
  simp [core.core_arch.x86.avx2._mm256_mul_epi32, TargetFeature.require, h.avx2]
  intro k hk
  exact getLane_packLanes _ k hk (by omega)

theorem sub32 (h : Features) (a b : Reg) :
    ∃ r, core.core_arch.x86.avx2._mm256_sub_epi32 a b = ok r ∧
      ∀ i, i < 8 → lane r i = (lane a i).wrapping_sub (lane b i) := by
  simp [core.core_arch.x86.avx2._mm256_sub_epi32, TargetFeature.require, h.avx2]
  intro i hi
  unfold lane
  rw [getLane_packLanes _ i hi (by omega)]
  rfl

theorem add32 (h : Features) (a b : Reg) :
    ∃ r, CoreArch.core.core_arch.x86.avx2._mm256_add_epi32 a b = ok r ∧
      ∀ i, i < 8 → lane r i = (lane a i).wrapping_add (lane b i) := by
  simp [CoreArch.core.core_arch.x86.avx2._mm256_add_epi32, TargetFeature.require, h.avx2]
  intro i hi
  unfold lane X86.mm256_add_epi32
  rw [getLane_packLanes _ i hi (by omega)]
  rfl

theorem odd_dup (h : Features) (a : Reg) :
    ∃ r, odd_lanes a = ok r ∧
      ∀ k, k < 4 → lane r (2*k) = lane a (2*k+1) := by
  simp [odd_lanes, core.core_arch.x86.avx._mm256_castps_si256,
    core.core_arch.x86.avx._mm256_castsi256_ps, core.core_arch.x86.avx._mm256_movehdup_ps,
    massert, TargetFeature.require, h.avx2, h.avx]
  intro k hk
  unfold lane
  rw [getLane_packLanes _ _ (by omega) (by omega), Nat.mul_div_cancel_left _ (by decide)]

theorem blend (h : Features) (a b : Reg) :
    ∃ r, core.core_arch.x86.avx2._mm256_blend_epi32 a b = ok r ∧
      ∀ k, k < 4 → lane r (2*k) = lane a (2*k) ∧ lane r (2*k+1) = lane b (2*k+1) := by
  simp [core.core_arch.x86.avx2._mm256_blend_epi32, TargetFeature.require, h.avx2]
  intro k hk
  unfold lane
  constructor
  · rw [getLane_packLanes _ _ (by omega) (by omega), ite_eq_left (by omega)]
  · rw [getLane_packLanes _ _ (by omega) (by omega), ite_eq_right (by omega)]

theorem splat_q (h : Features) :
    ∃ r, CoreArch.core.core_arch.x86.avx._mm256_set1_epi32 8380417#i32 = ok r ∧
      ∀ k, k < 4 → lane r (2*k) = 8380417#i32 := by
  simp [CoreArch.core.core_arch.x86.avx._mm256_set1_epi32, TargetFeature.require, h.avx]
  intro k hk
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> rfl

end MlReleaseAvx2
