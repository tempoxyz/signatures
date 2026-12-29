module
public import MlDsaAvx512.NttAlgebra

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.Result
open Aeneas.Std.CoreArch Aeneas.Std.CoreArch.Raw
open Aeneas.Std.CoreArch.core.core_arch.x86
open ml_dsa_extract_avx512

namespace MlDsaAvx512

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.internalConstructors false

/-! ## Verify-path scalar specifications

The verify path in ML-DSA computes:
  1. Forward NTT of the message polynomial (unreduced — no Barrett/canonical after each layer)
  2. Dot-minus-Montgomery16 for the matrix-vector product
  3. Inverse NTT of the result
  4. UseHint to recover high-order bits

This module establishes scalar reference definitions and algebraic correctness
theorems for the unreduced forward NTT, bridging it to the already-proven
`mathFwdNtt256` via the relationship:
  `scalarFwdNtt256 = canonicalLane ∘ reduceLane ∘ scalarFwdNtt256Unreduced`

Since `scalarFwdNtt256` is definitionally equal to applying `canonicalLane ∘ reduceLane`
to `scalarFwdNtt256Unreduced`, all existing algebraic correctness results about
`scalarFwdNtt256` lift directly to the unreduced variant modulo q.
-/

/-- Forward NTT without final reduce+canonical (8 layers of scalar Cooley-Tukey butterflies).
    This corresponds to the unreduced AVX-512 NTT `ml_dsa_avx512_ntt_256_unreduced`,
    which omits the Barrett reduction and canonical normalization applied after each
    pair in the last four layers of the standard `ml_dsa_avx512_ntt_256`. -/
def scalarFwdNtt256Unreduced (z zb : Nat → BitVec 32) (f0 : Nat → BitVec 32) (i : Nat) : BitVec 32 :=
  let f1 := scalarFwdLayer 128 (fun b => z (1 + b)) (fun b => zb (1 + b)) f0
  let f2 := scalarFwdLayer 64  (fun b => z (2 + b)) (fun b => zb (2 + b)) f1
  let f3 := scalarFwdLayer 32  (fun b => z (4 + b)) (fun b => zb (4 + b)) f2
  let f4 := scalarFwdLayer 16  (fun b => z (8 + b)) (fun b => zb (8 + b)) f3
  let f5 := scalarFwdLayer 8   (fun b => z (16 + b)) (fun b => zb (16 + b)) f4
  let f6 := scalarFwdLayer 4   (fun b => z (32 + b)) (fun b => zb (32 + b)) f5
  let f7 := scalarFwdLayer 2   (fun b => z (64 + b)) (fun b => zb (64 + b)) f6
  scalarFwdLayer 1 (fun b => z (128 + b)) (fun b => zb (128 + b)) f7 i

/-- **Unreduced-to-reduced NTT definitional equivalence:**
    the standard scalar NTT is exactly `canonicalLane ∘ reduceLane` applied to the
    unreduced scalar NTT.  Proof is `rfl` — the two definitions unfold to the same
    expression up to the final `canonicalLane (reduceLane ·)` wrapper. -/
theorem scalarFwdNtt256_eq_canonReduce_unreduced (z zb : Nat → BitVec 32) (f0 : Nat → BitVec 32) (i : Nat) :
    scalarFwdNtt256 z zb f0 i = canonicalLane (reduceLane (scalarFwdNtt256Unreduced z zb f0 i)) := by
  unfold scalarFwdNtt256 scalarFwdNtt256Unreduced
  rfl

/-- **Unreduced NTT algebraic correctness (via canonReduce):**
    for ML-DSA concrete twiddle factors and any input polynomial with entries in `(-q, q)`,
    applying `canonicalLane ∘ reduceLane` to the unreduced scalar NTT yields the same
    canonical output as the standard scalar NTT:  values in `[0, q)` equal to `mathFwdNtt256`.

    This is the key bridge: the AVX-512 verify path can run the unreduced NTT and defer
    reduction to a later point, knowing that the mathematical result is preserved mod q. -/
theorem scalarFwdNtt256Unreduced_canonReduce_concrete_spec
    (f0 : Nat → BitVec 32)
    (hf0 : ∀ i < 256, -QInt < (f0 i).toInt ∧ (f0 i).toInt < QInt) :
    ∀ i < 256,
      let out := canonicalLane (reduceLane (scalarFwdNtt256Unreduced mlDsaZetaStd mlDsaZetaBar f0 i))
      (0 ≤ out.toInt ∧ out.toInt < QInt ∧ out.toNat < QNat ∧
      out.toInt = mathFwdNtt256 (fun j => (f0 j).toInt) i) :=
  scalarFwdNtt256_concrete_bounds_and_mod f0 hf0

end MlDsaAvx512
