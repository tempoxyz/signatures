import MlReleaseAvx2.Lanes
import Release.Montgomery

open Aeneas Aeneas.Std Result ml_dsa_gate_a CoreArch.Raw
open module_lattice.simd.avx2 MlRelease.Montgomery

namespace MlReleaseAvx2
set_option maxHeartbeats 1400000

/-- AVX2 PMULDQ uses the low dword of each of the four qwords. -/
def factor (f : Factor32) (i : Nat) := lane f.value (2*(i/2))
def companion (f : Factor32) (i : Nat) := lane f.qinv_multiple (2*(i/2))

theorem even_agrees (h : Features) (a : Reg) (f : Factor32) :
    ∃ r, multiply_even32 a f = ok r ∧ ∀ k, k < 4 →
      I32.Insts.Module_latticeMontgomeryLane.fqmul (lane a (2*k))
        (lane f.value (2*k)) (lane f.qinv_multiple (2*k)) 8380417#i32 =
        ok (lane r (2*k+1)) := by
  obtain ⟨t,ht,et⟩ := vpmuldq h a f.qinv_multiple
  obtain ⟨p,hp,ep⟩ := vpmuldq h a f.value
  obtain ⟨q,hq,eq⟩ := splat_q h
  obtain ⟨u,hu,eu⟩ := vpmuldq h t q
  obtain ⟨r,hr,er⟩ := sub32 h p u
  refine ⟨r, ?_, fun k hk => ?_⟩
  · simp [multiply_even32, h.avx2, massert, ht, hp, hq, hu, hr]
  have low : lane t (2*k) = (⟨(lane a (2*k)).bv * (lane f.qinv_multiple (2*k)).bv⟩ : I32) := by
    rw [← low_product, ← et k hk, ← wide_even]
  rw [I32.Insts.Module_latticeMontgomeryLane.fqmul, high_product, bind_ok,
    mul_i32_low_spec, bind_ok, high_product, bind_ok, er _ (by omega),
    ← ep k hk, ← low, ← eq k hk, ← eu k hk, ← wide_odd, ← wide_odd]

/-- Bit-exact agreement with eight extracted scalar calls, even for arbitrary
factor bits. Only the even words in the two factor registers are read. -/
theorem multiply_agrees (h : Features) (a : Reg) (f : Factor32) :
    ∃ r, multiply32 a f = ok r ∧ ∀ i, i < 8 →
      I32.Insts.Module_latticeMontgomeryLane.fqmul (lane a i)
        (factor f i) (companion f i) 8380417#i32 = ok (lane r i) := by
  obtain ⟨e,he,ee⟩ := even_agrees h a f
  obtain ⟨d,hd,ed⟩ := odd_dup h a
  obtain ⟨o,ho,eo⟩ := even_agrees h d f
  obtain ⟨v,hv,ev⟩ := odd_dup h e
  obtain ⟨r,hr,er⟩ := blend h v o
  refine ⟨r, ?_, fun i hi => ?_⟩
  · simp [multiply32, h.avx2, massert, he, hd, ho, hv, hr]
  let k := i/2
  have hk : k < 4 := by unfold k; omega
  change I32.Insts.Module_latticeMontgomeryLane.fqmul (lane a i) (lane f.value (2*k)) (lane f.qinv_multiple (2*k)) _ = _
  rcases show i = 2*k ∨ i = 2*k+1 by unfold k; omega with e | e
  · rw [e, (er k hk).1, ev k hk]; exact ee k hk
  · rw [e, (er k hk).2, ← ed k hk]; exact eo k hk

/-- Bounded result and the Montgomery congruence modulo the shared FIPS prime. -/
theorem multiply_refines (h : Features) (a : Reg) (f : Factor32)
    (hf : ∀ i, i < 8 → (companion f i).bv = (factor f i).bv * QINV_I32.bv ∧
      -4190208 ≤ (factor f i).val ∧ (factor f i).val ≤ 4190208) :
    ∃ r, multiply32 a f = ok r ∧ ∀ i, i < 8 →
      -8380416 ≤ (lane r i).val ∧ (lane r i).val ≤ 8380416 ∧
      ((lane r i).val * 2^32) % (Spec.Ntt.q : Int) =
        ((lane a i).val * (factor f i).val) % (Spec.Ntt.q : Int) := by
  obtain ⟨r,hr,er⟩ := multiply_agrees h a f
  refine ⟨r, hr, fun i hi => ?_⟩
  obtain ⟨x,hx,ex⟩ := fqmul_lane_spec (lane a i) _ _ (hf i hi).1 (hf i hi).2
  rw [er i hi, ok.injEq] at hx
  exact hx.symm ▸ ex

end MlReleaseAvx2
