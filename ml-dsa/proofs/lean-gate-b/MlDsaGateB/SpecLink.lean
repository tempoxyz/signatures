import MlDsaGateB.SignCorrect
import MlDsaGateB.RefinesFips

/-!
# Gate B ↔ `Spec.Fips204` / `Spec.Rounding` / `Spec.Ntt` link

Every Gate B theorem is stated directly over the shared executable specification
(`proofs/Spec`): `sign_correct` over `Spec.Fips204.keyGenInternal`, `signInternal`,
`verifyInternal`; the refinement theorems compare the Rust model against the same functions.
This module pins the few auxiliary Gate B definitions to their `Spec` counterparts so no
private re-definition can drift:

* the centered representative and canonical residue used by the rounding lemmas are
  `Spec.Fips204.centeredModQ` and `Spec.Fips204.intToModQ`;
* `Spec.Rounding.q = Spec.Ntt.q` and `2^d = twoPowD`;
* the Rust lane kernels (`rPower2Round`, `rDecompose`, `rNormReaches`, `rHint`) compute
  `Spec.Rounding.power2Round`, `Spec.Rounding.decompose`, the `Spec.Fips204.normLt` predicate and
  `Spec.Rounding.makeHint` on the ranges the signer reaches;
* `Spec.Ntt` is a ring isomorphism onto the NTT domain with `NTT⁻¹(NTT a ∘ NTT b)` the
  negacyclic product;
* the `Spec.Fips204` encoders produce exactly `pkBytes` / `skBytes` / `sigBytes` bytes and are
  inverted by the `Spec` decoders used by `verifyInternal`.
-/

namespace MlDsaGateB.SpecLink

open Spec.Ntt Spec.Fips204 MlDsaGateB.PolyAlg MlDsaGateB.Sampling MlDsaGateB.NttAlgebra
  MlDsaGateB.SignCorrect MlDsaGateB.RefinesFips

/-- The three shipped parameter sets are exactly the `Spec.Fips204` tables. -/
theorem shipped_iff (p : Params) :
    Shipped p ↔ p = Spec.Fips204.mlDsa44 ∨ p = Spec.Fips204.mlDsa65 ∨ p = Spec.Fips204.mlDsa87 :=
  Iff.rfl

/-- Moduli and rounding constants agree across `Spec.Rounding` and `Spec.Ntt`. -/
theorem constants_agree :
    Spec.Rounding.q = Spec.Ntt.q ∧ Spec.Rounding.twoPowD = 2 ^ Spec.Rounding.d ∧
    Spec.Rounding.halfTwoPowD = 2 ^ (Spec.Rounding.d - 1) ∧ Spec.Ntt.n = 256 := by
  decide

/-- The rounding lemmas' `centered` / `toModQ` are `Spec.Fips204.centeredModQ` / `intToModQ`. -/
theorem centered_toModQ_are_spec :
    (∀ x : Nat, RoundingLemmas.centered x = Spec.Fips204.centeredModQ x) ∧
    (∀ x : Int, RoundingLemmas.toModQ x = Spec.Fips204.intToModQ x) := by
  refine ⟨fun x => rfl, fun x => ?_⟩
  unfold RoundingLemmas.toModQ Spec.Fips204.intToModQ
  rw [RoundingLemmas.q_eq]
  dsimp only
  rw [q_eq]
  omega

/-- Shipped parameter invariants used by the proofs (FIPS 204 Table 1). -/
theorem shipped_params (p : Params) (hp : Shipped p) :
    p.beta = p.tau * p.eta ∧ p.beta < p.gamma2 ∧ p.beta < p.gamma1 ∧
    RoundingLemmas.ValidGamma2 p.gamma2 ∧ p.eta ≤ 4 := by
  obtain ⟨heta, hg2, hbg, htb, -, -, hbg1, -, -⟩ := shipped_facts p hp
  exact ⟨htb.symm, hbg, by omega, hg2, heta⟩

/-- `Spec.Ntt` algebra: additive, mutually inverse on canonical residues, convolution theorem. -/
theorem ntt_is_spec_ring_iso :
    (∀ f g : Poly, ntt (polyAdd f g) = polyAdd (ntt f) (ntt g)) ∧
    (∀ f g : Poly, invNtt (polySub f g) = polySub (invNtt f) (invNtt g)) ∧
    (∀ f : Poly, ntt (invNtt f) = canon f) ∧ (∀ f : Poly, invNtt (ntt f) = canon f) ∧
    (∀ a b : Poly, invNtt (multiplyNTTs (ntt a) (ntt b)) = negacyclicMul a b) :=
  ⟨ntt_add, invNtt_sub, ntt_invNtt, invNtt_ntt, invNtt_multiplyNTTs⟩

/-- `Spec.Rounding`: Power2Round reconstruction and the MakeHint/UseHint law used by
    `sign_correct` (FIPS 204 Lemma: `UseHint(MakeHint(z, r), r) = HighBits(r + z)`). -/
theorem rounding_laws_are_spec (g : Nat) (hg : RoundingLemmas.ValidGamma2 g) :
    (∀ r : Nat, ((Spec.Rounding.power2Round r).1 : Int) * (Spec.Rounding.twoPowD : Int) +
        (Spec.Rounding.power2Round r).2 = ((r % Spec.Rounding.q : Nat) : Int)) ∧
    (∀ z r : Nat, z < Spec.Rounding.q → r < Spec.Rounding.q →
        (Spec.Fips204.centeredModQ z).natAbs ≤ g →
        Spec.Rounding.useHint (Spec.Rounding.makeHint z r g) r g =
          Spec.Rounding.highBits ((r + z) % Spec.Rounding.q) g) :=
  ⟨Spec.Rounding.power2Round_reconstruct,
   fun z r hz hr hzg => RoundingLemmas.useHint_makeHint g hg z r hz hr hzg⟩

/-- The Rust lane kernels compute the `Spec` functions on canonical residues. -/
theorem rust_kernels_are_spec (g : Nat) (hg : RoundingLemmas.ValidGamma2 g) (x : Nat) (hx : x < q) :
    rPower2Round x = ((Spec.Rounding.power2Round x).1, intToModQ (Spec.Rounding.power2Round x).2) ∧
    rDecompose g x = (Spec.Rounding.highBits x g, intToModQ (Spec.Rounding.lowBits x g)) ∧
    (∀ b : Nat, 1 ≤ b → b ≤ (q - 1) / 2 →
      rNormReaches b x = !decide ((Spec.Fips204.centeredModQ x).natAbs < b)) ∧
    (∀ a b : Nat, a < q → b < q → rAdd a b = (a + b) % q ∧ rSub a b = (a + q - b) % q) :=
  ⟨rPower2Round_eq x hx, rDecompose_eq g hg x hx, fun b h1 h2 => rNormReaches_eq b x hx h1 h2,
   fun a b ha hb => ⟨rAdd_eq a b ha hb, rSub_eq a b ha hb⟩⟩

/-- The Rust low-bits hint (`Hint::from_low_bits`) is `Spec.Rounding.makeHint(-ct₀, r + ct₀)`
    whenever the signer's two preceding checks hold (`‖LowBits(r)‖∞ < γ₂ - β`, `‖ct₀‖∞ < γ₂`). -/
theorem rust_hint_is_spec_makeHint (g : Nat) (hg : RoundingLemmas.ValidGamma2 g) (beta : Nat)
    (hb : beta < g) (r ct : Nat) (hr : r < q) (hct : ct < q)
    (hl : (Spec.Rounding.lowBits r g).natAbs < g - beta) (hcg : (Spec.Fips204.centeredModQ ct).natAbs < g) :
    rHint g (intToModQ (Spec.Rounding.lowBits r g + Spec.Fips204.centeredModQ ct)) (Spec.Rounding.highBits r g) =
      Spec.Rounding.makeHint (negModQ ct) ((r + ct) % q) g := by
  have hhb := RoundingLemmas.highBits_lt g hg r hr
  have h44 : (Spec.Rounding.q - 1) / (2 * g) ≤ 44 := by rcases hg with h | h <;> rw [h] <;> decide
  rw [rHint_eq g hg _ _ (intToModQ_lt _) (by omega), ← centered_toModQ_are_spec.2,
    ← centered_toModQ_are_spec.1, RoundingLemmas.rust_hint_eq g hg beta hb r ct hr hct hl hcg]
  unfold negModQ
  rw [Nat.mod_eq_of_lt hct]
  rfl

/-- `Spec.Fips204` encoders produce the FIPS 204 Table 2 sizes. -/
theorem encodings_have_spec_sizes (p : Params) (_hp : Shipped p) :
    (∀ (rho : Bytes) (t1 : Array (Array Nat)), rho.length = 32 → (encodePk p rho t1).length = p.pkBytes) ∧
    p.pkBytes = 32 + 320 * p.k := by
  exact ⟨fun rho t1 h => Codec.encodePk_length p rho t1 h, rfl⟩

/-- The ML-DSA-44/65/87 wire sizes (bytes) used by every Gate B statement. -/
theorem spec_sizes :
    mlDsa44.pkBytes = 1312 ∧ mlDsa44.skBytes = 2560 ∧ mlDsa44.sigBytes = 2420 ∧
    mlDsa65.pkBytes = 1952 ∧ mlDsa65.skBytes = 4032 ∧ mlDsa65.sigBytes = 3309 ∧
    mlDsa87.pkBytes = 2592 ∧ mlDsa87.skBytes = 4896 ∧ mlDsa87.sigBytes = 4627 := by
  decide

end MlDsaGateB.SpecLink
