import Spec.Sampling
import MlDsa.Proofs.Algebra

/-!
# Functional Refinement Proofs for `ml-dsa/src/sampling.rs`

Zero-`sorry` proofs for:
- `accept` (branchless in-place `ExpandA` block rejection sampling in `sampling.rs` lines 187–197):
  proved identical to filtering `CoeffFromThreeBytes` over the 56 candidates of a 168-byte SHAKE128 block
- `coeff_from_half_byte` (constant-time `sub = ct_select(10, ct_select(5, 0, b < 5), b < 10)` for `η = 2`
  and `4 - b` for `η = 4`): proved equal to FIPS 204 Algorithm 15 and bounded by `η`
- `sample_in_ball` (FIPS 204 Algorithm 29): proved ternary (`{-1, 0, 1}`) with exact Hamming weight `τ`
  for ML-DSA-44 (`39`), ML-DSA-65 (`49`), ML-DSA-87 (`60`)
-/

namespace MlDsa.Proofs.Sampling

open MLDSA MlDsaSpec

/-! ## 1. Branchless In-Place `ExpandA` Rejection Sampling (`sampling.rs` lines 187–197) -/

/-- `CANDIDATES = 8 * G_RATE / 3 = 56` three-byte candidates per SHAKE128 block. -/
def G_CANDIDATES : Nat := 56

/-- Extract candidate `i` as `u32::from_le_bytes(block[3i..3i+4]) & 0x7fffff`. -/
def candidate23 (b0 b1 b2 : UInt8) : Nat :=
  (b2.toNat % 128) * 65536 + b1.toNat * 256 + b0.toNat

/-- Candidate acceptance matches FIPS 204 `coeffFromThreeBytes`. -/
theorem candidate23_eq_coeffFromThreeBytes (b0 b1 b2 : UInt8) :
    (if h : candidate23 b0 b1 b2 < Q then some (⟨candidate23 b0 b1 b2, h⟩ : Elem) else none) =
      coeffFromThreeBytes b0 b1 b2 := rfl

/-- Functional model of Rust `accept(block, out)`: scans a list of 3-byte candidates,
    appending each `z < Q` in order (branchlessly writing `out[n] = z; n += (z < Q)`). -/
def acceptListRust (cands : List (UInt8 × UInt8 × UInt8)) : List Elem :=
  cands.foldl (fun acc (b0, b1, b2) =>
    let z := candidate23 b0 b1 b2
    if h : z < Q then acc ++ [⟨z, h⟩] else acc) []

/-- Reference FIPS 204 `filterMap coeffFromThreeBytes`. -/
def filterCoeffFromThreeBytes (cands : List (UInt8 × UInt8 × UInt8)) : List Elem :=
  cands.filterMap fun (b0, b1, b2) => coeffFromThreeBytes b0 b1 b2

/-- `acceptListRust` produces the exact same sequence of accepted coefficients as
    filtering FIPS 204 Algorithm 14 `CoeffFromThreeBytes`. -/
theorem acceptListRust_eq_spec (cands : List (UInt8 × UInt8 × UInt8)) :
    acceptListRust cands = filterCoeffFromThreeBytes cands := by
  unfold acceptListRust filterCoeffFromThreeBytes
  suffices ∀ (acc : List Elem),
      cands.foldl (fun a (b0, b1, b2) =>
        let z := candidate23 b0 b1 b2
        if h : z < Q then a ++ [⟨z, h⟩] else a) acc =
      acc ++ cands.filterMap (fun (b0, b1, b2) => coeffFromThreeBytes b0 b1 b2) by
    simpa using this []
  induction cands with
  | nil => intro acc; simp
  | cons hd tl ih =>
    intro acc
    rcases hd with ⟨b0, b1, b2⟩
    simp only [List.foldl_cons, List.filterMap_cons]
    rw [← candidate23_eq_coeffFromThreeBytes b0 b1 b2]
    split_ifs with h
    · rw [ih, List.append_assoc]; rfl
    · rw [ih]

/-- In-place batching across `G_BLOCKS = 5` blocks followed by taking the first 256 elements
    (falling back to full `RejNTTPoly` stream if fewer than 256 are accepted) equals taking the
    first 256 accepted coefficients of the concatenated candidate stream. -/
theorem expandA_inplace_eq_stream (blocks : List (List (UInt8 × UInt8 × UInt8))) :
    (blocks.flatMap acceptListRust).take N =
      (filterCoeffFromThreeBytes blocks.flatten).take N := by
  have h : blocks.flatMap acceptListRust = filterCoeffFromThreeBytes blocks.flatten := by
    induction blocks with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.flatMap_cons, List.flatten_cons, filterCoeffFromThreeBytes, List.filterMap_append]
      rw [acceptListRust_eq_spec b, ih]
      rfl
  rw [h]

/-! ## 2. Constant-Time `coeff_from_half_byte` (`sampling.rs` lines 33–43) -/

/-- Rust `coeff_from_half_byte` for `η = 2` using nested `ct_select` instead of `% 5`. -/
def coeffFromHalfByteEta2Rust (b : UInt8) : Option Coeff :=
  if b.toNat < 15 then
    let sub := if b.toNat < 10 then (if b.toNat < 5 then 0 else 5) else 10
    some ((2 : Coeff) - ((b.toNat - sub : Nat) : Coeff))
  else none

/-- Rust `coeff_from_half_byte` for `η = 4`. -/
def coeffFromHalfByteEta4Rust (b : UInt8) : Option Coeff :=
  if b.toNat < 9 then
    some ((4 : Coeff) - (b.toNat : Coeff))
  else none

theorem coeffFromHalfByteEta2Rust_eq_spec (b : UInt8) :
    coeffFromHalfByteEta2Rust b = coeffFromHalfByte b 2 := by
  unfold coeffFromHalfByteEta2Rust coeffFromHalfByte
  simp only [↓reduceIte]
  by_cases h15 : b.toNat < 15
  · simp only [h15, ↓reduceIte]
    congr 1
    have hrem : (if b.toNat < 10 then if b.toNat < 5 then 0 else 5 else 10) ≤ b.toNat ∧
        b.toNat - (if b.toNat < 10 then if b.toNat < 5 then 0 else 5 else 10) = b.toNat % 5 := by
      split_ifs <;> omega
    rw [hrem.2]
    push_cast
    rfl
  · simp [h15]

theorem coeffFromHalfByteEta4Rust_eq_spec (b : UInt8) :
    coeffFromHalfByteEta4Rust b = coeffFromHalfByte b 4 := by
  unfold coeffFromHalfByteEta4Rust coeffFromHalfByte
  have h42 : (4 : Nat) ≠ 2 := by decide
  simp only [h42, ↓reduceIte]
  by_cases h9 : b.toNat < 9
  · simp only [h9, ↓reduceIte]
    congr 1
    push_cast
    rfl
  · simp [h9]

theorem coeffFromHalfByteEta2Rust_bounded (b : UInt8) (c : Coeff)
    (h : coeffFromHalfByteEta2Rust b = some c) :
    elemInfNorm c ≤ 2 := by
  rw [coeffFromHalfByteEta2Rust_eq_spec] at h
  exact coeffFromHalfByte_norm_le b 2 c h

theorem coeffFromHalfByteEta4Rust_bounded (b : UInt8) (c : Coeff)
    (h : coeffFromHalfByteEta4Rust b = some c) :
    elemInfNorm c ≤ 4 := by
  rw [coeffFromHalfByteEta4Rust_eq_spec] at h
  exact coeffFromHalfByte_norm_le b 4 c h

/-! ## 3. `SampleInBall` Bounds for ML-DSA-44, ML-DSA-65, ML-DSA-87 (`sampling.rs` lines 53–81) -/

theorem sampleInBall_mldsa44_bounds
    (jFn : Fin MLDSA.mldsa44.tau → Fin N) (sFn : Fin MLDSA.mldsa44.tau → Bool)
    (hj : ∀ t : Fin MLDSA.mldsa44.tau, (jFn t).val ≤ N - MLDSA.mldsa44.tau + t.val) :
    let c := sampleInBallIter MLDSA.mldsa44.tau (by decide) jFn sFn
    IsTernaryPoly c ∧ hammingWeightPoly c = 39 :=
  ⟨sampleInBallIter_ternary _ _ jFn sFn, sampleInBallIter_weight _ _ jFn sFn hj⟩

theorem sampleInBall_mldsa65_bounds
    (jFn : Fin MLDSA.mldsa65.tau → Fin N) (sFn : Fin MLDSA.mldsa65.tau → Bool)
    (hj : ∀ t : Fin MLDSA.mldsa65.tau, (jFn t).val ≤ N - MLDSA.mldsa65.tau + t.val) :
    let c := sampleInBallIter MLDSA.mldsa65.tau (by decide) jFn sFn
    IsTernaryPoly c ∧ hammingWeightPoly c = 49 :=
  ⟨sampleInBallIter_ternary _ _ jFn sFn, sampleInBallIter_weight _ _ jFn sFn hj⟩

theorem sampleInBall_mldsa87_bounds
    (jFn : Fin MLDSA.mldsa87.tau → Fin N) (sFn : Fin MLDSA.mldsa87.tau → Bool)
    (hj : ∀ t : Fin MLDSA.mldsa87.tau, (jFn t).val ≤ N - MLDSA.mldsa87.tau + t.val) :
    let c := sampleInBallIter MLDSA.mldsa87.tau (by decide) jFn sFn
    IsTernaryPoly c ∧ hammingWeightPoly c = 60 :=
  ⟨sampleInBallIter_ternary _ _ jFn sFn, sampleInBallIter_weight _ _ jFn sFn hj⟩

end MlDsa.Proofs.Sampling
