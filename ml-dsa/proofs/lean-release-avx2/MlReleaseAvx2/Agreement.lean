import MlReleaseAvx2.Permutation
import MlReleaseAvx2.Row
import MlReleaseAvx2.Butterflies
import Release.WideDot
import Release.Butterfly

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open module_lattice.algebra

namespace MlReleaseAvx2

theorem keccak_agrees (h : Features) (sse : target_feature_enabled "sse2" = true)
    (s : Keccak.States) :
    ∃ t, keccak.backends.x86.times4.permute (Keccak.registers s) = ok (Keccak.registers t) ∧
      ∀ k, keccak.backends.soft.keccak_p (MlRelease.words (s k)) = ok (MlRelease.words (t k)) := by
  refine ⟨_, Keccak.permute_refines h sse s, fun k => ?_⟩
  rw [MlRelease.keccak_soft_refines, MlRelease.state_words]


private theorem canonical_at (p : NttPolynomial) (hp : MlRelease.DecodeStrict.canonicalPoly p) :
    Row.canonicalPoly p := by
  intro j hj
  rw [coeff,getElem!_pos _ _ (by simp;omega)]
  exact hp _ (List.getElem_mem _)

/-- Scalar and vector row outputs agree after removing the vector
representation's inverse Montgomery radix. -/
theorem row_agrees (h : Features) (a b : Row.Polys) (c d : NttPolynomial)
    (la : a.val.length = Spec.Fips204.mlDsa44.l) (lb : b.val.length = Spec.Fips204.mlDsa44.l)
    (ha : ∀ x ∈ a.val, MlRelease.DecodeStrict.canonicalPoly x)
    (hb : ∀ y ∈ b.val, MlRelease.DecodeStrict.canonicalPoly y)
    (hc : MlRelease.DecodeStrict.canonicalPoly c) (hd : MlRelease.DecodeStrict.canonicalPoly d) :
    ∃ out, ml_dsa.ntt.kernel.wide.dot_minus a b (some (c,d)) = ok out ∧
      ∀ i : Usize, i.val < 32 → ∃ r, ml_dsa.ntt.kernel.avx2.dot_minus_montgomery
        a b (some (c,d)) i = ok r ∧ ∀ j, j < 8 →
          (lane r j).val * 2^32 % (Spec.Ntt.q : Int) = ↑(MlRelease.residues out)[8*i.val+j]! := by
  obtain ⟨out,ho,_,eo⟩ := MlRelease.Wide.dot_minus_refines a b c d la lb ha hb hc hd
  refine ⟨out,ho,fun i hi => ?_⟩
  obtain ⟨r,hr,er⟩ := Row.dot_minus_montgomery_refines h a b c d la lb
    (fun p hp => canonical_at p (ha p hp)) (fun p hp => canonical_at p (hb p hp))
    (canonical_at c hc) (canonical_at d hd) i hi
  exact ⟨r,hr,fun j hj => by rw [eo]; exact (er j hj).2.2⟩

end MlReleaseAvx2
