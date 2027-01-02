import MlReleaseAvx2.Butterflies
import MlReleaseAvx2.Wide

open Aeneas Aeneas.Std Result ml_dsa_gate_a CoreArch.Raw Spec.Ntt
open module_lattice.simd.avx2 MlRelease.Montgomery

namespace MlReleaseAvx2
set_option maxHeartbeats 1300000

private theorem low_zero (h : Features) (a : Reg) (f : Factor32) (r : Reg)
    (hr : multiply_even32 a f = ok r) (k : Nat) (hk : k < 4)
    (hc : (lane f.qinv_multiple (2*k)).bv = (lane f.value (2*k)).bv * QINV_I32.bv) :
    lane r (2*k) = 0#i32 := by
  obtain ⟨t,ht,et⟩ := vpmuldq h a f.qinv_multiple
  obtain ⟨p,hp,ep⟩ := vpmuldq h a f.value
  obtain ⟨q,hq,eq⟩ := splat_q h
  obtain ⟨u,hu,eu⟩ := vpmuldq h t q
  obtain ⟨v,hv,ev⟩ := sub32 h p u
  simp [multiply_even32,h.avx2,massert,ht,hp,hq,hu,hv] at hr
  subst r
  rw [ev _ (by omega)]
  change (⟨(lane p (2*k)).bv - (lane u (2*k)).bv⟩ : I32) = _
  rw [wide_even,wide_even,ep k hk,eu k hk,low_product,low_product,wide_even t,et k hk,
    low_product,eq k hk,hc,← BitVec.mul_assoc (lane a (2*k)).bv,BitVec.mul_assoc,
    show QINV_I32.bv * I32.bv 8380417#i32 = 1#32 by decide,BitVec.mul_one,BitVec.sub_self]
  rfl

private theorem even_dup (h : Features) (a : Reg) :
    ∃ r, (do
      let m ← core.core_arch.x86.avx._mm256_castsi256_ps a
      let u ← core.core_arch.x86.avx._mm256_moveldup_ps m
      core.core_arch.x86.avx._mm256_castps_si256 u) = ok r ∧
      ∀ k, k < 4 → lane r (2*k) = lane a (2*k) ∧ lane r (2*k+1) = lane a (2*k) := by
  simp [core.core_arch.x86.avx._mm256_castsi256_ps,core.core_arch.x86.avx._mm256_moveldup_ps,
    core.core_arch.x86.avx._mm256_castps_si256,TargetFeature.require,h.avx]
  intro k hk
  unfold lane
  constructor
  · rw [getLane_packLanes _ _ (by omega) (by omega),Nat.mul_div_cancel_left _ (by decide)]
  · rw [getLane_packLanes _ _ (by omega) (by omega),show (2*k+1)/2 = k by omega]

private theorem odd_shift_zero (h : Features) (a r : Reg) (hr : Mono.mm256_srli_epi64_32 a = ok r)
    (k : Nat) (hk : k < 4) : lane r (2*k+1) = 0#i32 := by
  obtain ⟨v,hv,ev⟩ := shr32_full h a
  rw [hr,ok.injEq] at hv
  subst v
  suffices (lane r (2*k+1)).bv = 0#32 from congrArg (fun b => (⟨b⟩ : I32)) this
  rw [wide_odd,ev k hk]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb',BitVec.getLsbD_ushiftRight,
    BitVec.getLsbD_of_ge (wide a k) (32 + (32 + i)) (by omega),Bool.and_false,BitVec.getLsbD_zero]

private theorem scalar_match (h : Features) (a : Reg) (f : Factor32) :
    ∃ t r, multiply_even32 a f = ok t ∧ multiply32 a f = ok r ∧
      ∀ k, k < 4 → lane t (2*k+1) = lane r (2*k) := by
  obtain ⟨t,ht,et⟩ := even_agrees h a f
  obtain ⟨r,hr,er⟩ := multiply_agrees h a f
  refine ⟨t,r,ht,hr,fun k hk => ?_⟩
  have e := er (2*k) (by omega)
  unfold factor companion at e
  rw [Nat.mul_div_cancel_left _ (by decide),et k hk,ok.injEq] at e
  exact e

theorem forward_adjacent_refines (h : Features) (a : Reg) (f : Factor32)
    (w : Nat → Nat) (hw : Twiddles f w) (B : Int) (hB : B ≤ 10*8380417) (ha : Bounded a B) :
    ∃ r, ml_dsa.ntt.kernel.avx2.butterfly_adjacent a f = ok r ∧ ∀ k, k < 4 →
      nttButterflyPair (w (2*k)) [residue (lane a (2*k))] [residue (lane a (2*k+1))] =
        ([residue (lane r (2*k))],[residue (lane r (2*k+1))]) := by
  obtain ⟨d,hd,ed⟩ := odd_dup h a
  obtain ⟨t,p,ht,hp,et⟩ := scalar_match h d f
  obtain ⟨u,hu,eu⟩ := even_dup h a
  obtain ⟨s,hs,es⟩ := shr32 h t
  obtain ⟨m,hm,em⟩ := sub32 h s t
  obtain ⟨r,hr,er⟩ := add32 h u m
  obtain ⟨x,hx,ex⟩ := add32 h a p
  obtain ⟨y,hy,ey⟩ := sub32 h a p
  obtain ⟨x',y',e,_,_,ref⟩ := forward_butterfly_refines h a d f w hw B hB ha
  simp [butterfly32,h.avx2,massert,hp,hx,hy] at e
  rcases e with ⟨rfl,rfl⟩
  refine ⟨r,?_,fun k hk => ?_⟩
  · unfold odd_lanes at hd
    simp only [ml_dsa.ntt.kernel.avx2.butterfly_adjacent,ml_dsa.ntt.kernel.avx2.odd_lanes,
      massert,h.avx2,↓reduceIte,bind_ok]
    simp [massert,h.avx2] at hd
    simp [core.core_arch.x86.avx._mm256_castsi256_ps,core.core_arch.x86.avx._mm256_moveldup_ps,
      core.core_arch.x86.avx._mm256_movehdup_ps,core.core_arch.x86.avx._mm256_castps_si256,
      TargetFeature.require,h.avx] at hu hd ⊢
    subst u; subst d
    simp [ht,hs,hm,hr]
  have hc := (hw (2*k) (by omega)).1
  unfold factor companion at hc
  rw [Nat.mul_div_cancel_left _ (by decide)] at hc
  have a0 := low_zero h d f t ht k hk hc
  have a1 := odd_shift_zero h t s hs k hk
  have e0 : lane r (2*k) = lane x (2*k) := by
    rw [er _ (by omega),em _ (by omega),(eu k hk).1,es k hk,a0,et k hk,ex _ (by omega)]
    change (⟨(lane a (2*k)).bv + ((lane p (2*k)).bv - 0#32)⟩ : I32) = _
    rw [BitVec.sub_zero]; rfl
  have e1 : lane r (2*k+1) = lane y (2*k) := by
    rw [er _ (by omega),em _ (by omega),(eu k hk).2,a1,et k hk,ey _ (by omega)]
    change (⟨(lane a (2*k)).bv + (0#32 - (lane p (2*k)).bv)⟩ : I32) =
      ⟨(lane a (2*k)).bv - (lane p (2*k)).bv⟩
    rw [BitVec.zero_sub,BitVec.sub_eq_add_neg]
  rw [e0,e1,← ed k hk]
  exact ref _ (by omega)


theorem inverse_adjacent_refines (h : Features) (a : Reg) (f : Factor32)
    (w : Nat → Nat) (hw : Twiddles f w) (B : Int) (hB : 2*B < 2^31) (ha : Bounded a B) :
    ∃ r, ml_dsa.ntt.kernel.avx2.inverse_butterfly_adjacent a f = ok r ∧ ∀ k, k < 4 →
      invNttButterflyPair (w (2*k)) [residue (lane a (2*k))] [residue (lane a (2*k+1))] =
        ([residue (lane r (2*k))],[residue (lane r (2*k+1))]) := by
  obtain ⟨d,hd,ed⟩ := odd_dup h a
  have hd' : ml_dsa.ntt.kernel.avx2.odd_lanes a = ok d := hd
  have bd : Bounded d B := by
    intro i hi
    simp [odd_lanes,core.core_arch.x86.avx._mm256_castps_si256,
      core.core_arch.x86.avx._mm256_movehdup_ps,core.core_arch.x86.avx._mm256_castsi256_ps,
      TargetFeature.require,h.avx,h.avx2,massert] at hd
    subst d
    unfold lane
    rw [getLane_packLanes _ _ hi (by omega)]
    exact ha (2*(i/2)+1) (by omega)
  obtain ⟨diff,hdiff,_⟩ := sub32 h a d
  obtain ⟨t,p,ht,hp,et⟩ := scalar_match h diff f
  obtain ⟨x,hx,_⟩ := add32 h a d
  obtain ⟨r,hr,er⟩ := blend h x t
  obtain ⟨x',y',e,_,_,ref⟩ := inverse_butterfly_refines h a d f w hw B hB ha bd
  simp [ml_dsa.ntt.kernel.avx2.inverse_butterfly,inverse_butterfly32,
    h.avx2,massert,hdiff,hp,hx] at e
  rcases e with ⟨rfl,rfl⟩
  refine ⟨r,?_,fun k hk => ?_⟩
  · simp [ml_dsa.ntt.kernel.avx2.inverse_butterfly_adjacent,massert,h.avx2,hd',hdiff,ht,hx,hr]
  rw [(er k hk).1,(er k hk).2,et k hk,← ed k hk]
  exact ref _ (by omega)

end MlReleaseAvx2
