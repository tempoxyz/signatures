import Spec.Rounding
import LatticeCrypto.MLDSA.Concrete.Encoding
import LatticeCrypto.MLDSA.Concrete.LawBounds

/-!
# ML-DSA Encoding Specification Bridge

Bridges FIPS 204 bit-packing / byte-encoding algorithms (Algorithms 16–28) with VCVio's
`MLDSA.Concrete.Encoding` and `MLDSA.Concrete.LawBounds`.
-/

namespace MlDsaSpec

open MLDSA MLDSA.Concrete

/-- `SimpleBitUnpack ∘ SimpleBitPack = id` when every coefficient fits in `simpleWidth b` bits. -/
theorem fips_simpleBitPack_roundtrip (f : Rq) (b : Nat)
    (hb : ∀ i : Fin N, (f.get i).val < 2 ^ simpleWidth b) :
    simpleBitUnpackPoly (simpleBitPackPoly f b) b = f :=
  simpleBitUnpackPoly_simpleBitPackPoly f b hb

/-- Every coefficient of `polyZUnpack` lies in `[-γ₁ + 1, γ₁]` for approved parameter sets. -/
theorem fips_polyZUnpack_mem (p : Params) (hp : p.isApproved) (bytes : ByteArray) (i : Fin N) :
    -(p.gamma1 : ℤ) < LatticeCrypto.centeredRepr ((polyZUnpack p bytes).get i) ∧
    LatticeCrypto.centeredRepr ((polyZUnpack p bytes).get i) ≤ p.gamma1 := by
  obtain ⟨hw, hq⟩ := approved_gamma1_width p hp
  exact bitUnpackPoly_z_coeff_mem bytes p.gamma1 hw hq i

/-- Every polynomial unpacked by `polyZUnpack` has infinity norm `≤ γ₁`. -/
theorem fips_polyZUnpack_norm_le (p : Params) (hp : p.isApproved) (bytes : ByteArray) :
    polyNorm (polyZUnpack p bytes) ≤ p.gamma1 := by
  rw [MLDSA.polyNorm_eq_cInfNorm]
  obtain ⟨hw, _⟩ := approved_gamma1_width p hp
  exact bitUnpackPoly_z_cInfNorm_le bytes p.gamma1 hw

/-- `w1Encode` is injective on valid `highBits` commitment vectors for approved parameters. -/
theorem fips_w1Encode_injective (p : Params) (hp : p.isApproved)
    (w1 w1' : Vector Rq p.k)
    (hw1 : ∀ j : Fin p.k, ∃ r : Rq, w1.get j = highBits p r)
    (hw1' : ∀ j : Fin p.k, ∃ r : Rq, w1'.get j = highBits p r)
    (heq : w1Encode p w1 = w1Encode p w1') :
    w1 = w1' := by
  have hmem : ∀ v : Vector Rq p.k, (∀ j : Fin p.k, ∃ r : Rq, v.get j = highBits p r) →
      v ∈ { w : Vector High p.k | ∀ (j : Fin p.k) (i : Fin ringDegree),
        ((w.get j).get i).val < 2 ^ simpleWidth ((modulus - 1) / (2 * p.gamma2) - 1) } := by
    intro v hv j i
    obtain ⟨r, hr⟩ := hv j
    rw [hr]
    exact highBits_coeff_val_lt_width p hp r i
  exact w1Encode_injOn p (hmem w1 hw1) (hmem w1' hw1') heq

end MlDsaSpec
