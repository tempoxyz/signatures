import MlReleaseAvx2.Table

open Aeneas Aeneas.Std Result ml_dsa_gate_a CoreArch.Raw
open module_lattice.simd.avx2 ml_dsa.ntt.kernel.avx2
open MlRelease.Montgomery
namespace MlReleaseAvx2
set_option maxHeartbeats 1200000

private theorem sar (h : Features) (v : Reg) :
    ∃ r, core.core_arch.x86.avx2._mm256_srai_epi32 v = ok r ∧ ∀ i, i < 8 →
      lane r i = (lane v i).wrapping_shr (IScalar.hcast .U32 23#i32) := by
  simp [core.core_arch.x86.avx2._mm256_srai_epi32,TargetFeature.require,h.avx2]
  intro i hi
  unfold lane
  rw [getLane_packLanes _ _ hi (by omega)]; rfl

private theorem low_mul (h : Features) (a b : Reg) :
    ∃ r, CoreArch.core.core_arch.x86.avx2._mm256_mullo_epi32 a b = ok r ∧ ∀ i, i < 8 →
      lane r i = (lane a i).wrapping_mul (lane b i) := by
  simp [CoreArch.core.core_arch.x86.avx2._mm256_mullo_epi32,TargetFeature.require,h.avx2]
  intro i hi
  unfold lane X86.mm256_mullo_epi32
  rw [getLane_packLanes _ _ hi (by omega)]; rfl

theorem ntt_reduce_agrees (h : Features) (a : Reg) :
    ∃ r, ml_dsa.ntt.kernel.avx2.reduce a = ok r ∧ ∀ i, i < 8 →
      ml_dsa.algebra.BaseField.Insts.Module_latticeMontgomeryMontgomeryField.reduce
        (lane a i) = ok (lane r i) := by
  obtain ⟨c,hc,ec⟩ := splat h (I32.wrapping_shl 1#i32 (IScalar.hcast .U32 22#i32))
  obtain ⟨b,hb,eb⟩ := add32 h a c
  obtain ⟨t,ht,et⟩ := sar h b
  obtain ⟨q,hq,eq⟩ := splat h 8380417#i32
  obtain ⟨u,hu,eu⟩ := low_mul h t q
  obtain ⟨r,hr,er⟩ := sub32 h a u
  have prime : ml_dsa.ntt.kernel.avx2.Q = ok 8380417#i32 := by
    rw [ml_dsa.ntt.kernel.avx2.Q,MlRelease.montgomery_constants,bind_ok]; rfl
  refine ⟨r,?_,fun i hi => ?_⟩
  · simp only [ml_dsa.ntt.kernel.avx2.reduce,massert,h.avx2,↓reduceIte,bind_ok,lift,
      hc,hb,ht,prime,hq,hu,hr]
  rw [er i hi,eu i hi,eq i hi,et i hi,eb i hi,ec i hi]
  unfold ml_dsa.algebra.BaseField.Insts.Module_latticeMontgomeryMontgomeryField.reduce
    ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q module_lattice.montgomery.wrapping_mul_u32
  simp only [module_lattice.montgomery.USE_SOFT_MUL,Bool.false_eq_true,↓reduceIte,lift,bind_ok,
    core.num.I32.cast_unsigned,core.num.U32.cast_signed]
  rfl

private theorem min_unsigned (x : I32) (hx : -8380416 ≤ x.val ∧ x.val ≤ 8380416) :
    (min x.bv (x.wrapping_add 8380417#i32).bv).toNat = residue x := by
  have h : x.bv.toInt = x.val := rfl
  have e : (x.wrapping_add 8380417#i32).bv.toNat = (x.bv.toNat + 8380417) % 2^32 :=
    BitVec.toNat_add _ _
  have lt := x.bv.isLt
  rw [BitVec.toInt_eq_toNat_cond] at h
  unfold residue
  simp only [BitVec.min_def,BitVec.le_def]
  split <;> split at h <;> omega

theorem canonical_refines (h : Features) (v : Reg) (hv : Bounded v 8380416) :
    ∃ r, canonical v = ok r ∧ ∀ i, i < 8 → (lane r i).bv.toNat = residue (lane v i) := by
  obtain ⟨q,hq,eq⟩ := splat h 8380417#i32
  obtain ⟨u,hu,eu⟩ := add32 h v q
  simp [canonical,canonical32,massert,h.avx2,hq,hu,core.core_arch.x86.avx2._mm256_min_epu32,
    TargetFeature.require]
  intro i hi
  change (getLane (packLanes 256 32 8 _) 32 i).toNat = _
  rw [getLane_packLanes _ i hi (by omega)]
  change (min (lane v i).bv (lane u i).bv).toNat = _
  rw [eu i hi,eq i hi]; exact min_unsigned _ (hv i hi)

theorem finish_forward_refines (h : Features) (a : Reg) (ha : Bounded a (20 * 8380417)) :
    ∃ x y, ml_dsa.ntt.kernel.avx2.reduce a = ok x ∧ canonical x = ok y ∧
      ∀ i, i < 8 → (lane y i).bv.toNat = residue (lane a i) := by
  obtain ⟨x,hx,ex⟩ := ntt_reduce_agrees h a
  have step (i : Nat) (hi : i < 8) :
      (-8380416 ≤ (lane x i).val ∧ (lane x i).val ≤ 8380416) ∧
      residue (lane x i) = residue (lane a i) := by
    obtain ⟨r,hr,l,u,e⟩ := basefield_reduce_spec (lane a i) (ha i hi)
    rw [ex i hi,ok.injEq] at hr
    subst r
    exact ⟨⟨by omega,by omega⟩,congrArg Int.toNat e⟩
  obtain ⟨y,hy,ey⟩ := canonical_refines h x (fun i hi => (step i hi).1)
  exact ⟨x,y,hx,hy,fun i hi => (ey i hi).trans (step i hi).2⟩

end MlReleaseAvx2
