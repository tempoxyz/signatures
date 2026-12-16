import Spec.Correctness
import MlDsa.Proofs.Algebra
import MlDsa.Proofs.Ntt
import MlDsa.Proofs.NttAvx2
import MlDsa.Proofs.Hint
import MlDsa.Proofs.Encode
import MlDsa.Proofs.Sampling

/-!
# Headline Functional & Conformance Theorems for Rust `ml-dsa` Models

**Scope / Trust Boundary**: Hand-written Lean 4 models of FIPS 204 and RustCrypto `ml-dsa`
(including dignifiedquire PRs `#1553`/`#1555` and Tempo branches `avx2-row-product`,
`use-hint-dispatch`, `expand-a-sampler`), proved to refine VCVio's FIPS 204 specification.
(For Aeneas-extracted live Rust proofs see `lean-extracted/`; for compiled x86-64 ELF binary
proofs see `lean-bin-x86/`.)

Top-level audited theorems covering ML-DSA-44, ML-DSA-65, and ML-DSA-87:
1. Parameter conformance to FIPS 204 / VCVio (`mldsa_params_conform`)
2. Algebra refinement: `div_rem`, `mod_plus_minus`, `high_bits_array`, `decompose_array`,
   `power2round`, `t1_shift`, and `infinity_norm_array` (`mldsa_algebra_refinement`)
3. `#1555` NTT & AVX2 refinement: `avx2::multiply`, shift-add `avx2::reduce`, fused short-stride
   forward & inverse AVX2 NTT layers, and full-width 64-bit `avx2::dot_minus`
   (`mldsa_ntt_avx2_refinement`)
4. `avx2-row-product` refinement: `NttMatrix::mul_sub_row` reduced once matches FIPS 204
   `A * z - c * t1` and verifier `NTT⁻¹(Â·ẑ - ĉ·t̂₁,2d)` (`mldsa_avx2_row_product_refinement`)
5. `use-hint-dispatch` & Hint refinement: `make_hint_polynomial`, `use_hint_polynomial` under
   AVX2 runtime dispatch (`has_avx2 = true/false`) across polynomials & `K`-vectors
   (`mldsa_hint_refinement`, `mldsa_use_hint_dispatch_refinement`)
6. Encoding refinement: direct 64-bit `unpack_z`, `simple_bit_pack` round-trip on `t₁` & `w₁`
   (`mldsa_encode_refinement`)
7. `#1553` & `expand-a-sampler` Sampling refinement: 8-wide AVX2 `rej_ntt_coeffs` + branchless
   scalar tail, incremental parallel rejection, Barrett `coeff_from_half_byte`, and
   `rej_bounded_coeffs` (`mldsa_sampling_refinement`)
8. End-to-end FIPS 204 Sign/Verify correctness for ML-DSA-44, ML-DSA-65, ML-DSA-87
   (`mldsa44_correctness`, `mldsa65_correctness`, `mldsa87_correctness`)
-/

namespace MlDsa.Proofs

open MLDSA MLDSA.Concrete MlDsaSpec
open MlDsa.Proofs.Algebra MlDsa.Proofs.Ntt MlDsa.Proofs.NttAvx2
open MlDsa.Proofs.Hint MlDsa.Proofs.Encode MlDsa.Proofs.Sampling

/-- Headline Theorem 1: Rust `MlDsa44`, `MlDsa65`, `MlDsa87` parameters and byte sizes match
    FIPS 204 / VCVio exactly. -/
theorem mldsa_params_conform :
    rustMlDsa44 = ofVCVioParams MLDSA.mldsa44 ∧
    rustMlDsa65 = ofVCVioParams MLDSA.mldsa65 ∧
    rustMlDsa87 = ofVCVioParams MLDSA.mldsa87 ∧
    MLDSA.mldsa44.signatureBytes = 2420 ∧
    MLDSA.mldsa65.signatureBytes = 3309 ∧
    MLDSA.mldsa87.signatureBytes = 4627 :=
  ⟨rustMlDsa44_eq_vcvio, rustMlDsa65_eq_vcvio, rustMlDsa87_eq_vcvio,
   mldsa44_sizes.2.2, mldsa65_sizes.2.2, mldsa87_sizes.2.2⟩

/-- Headline Theorem 2: Rust algebra primitives (`div_rem`, `decompose_array`, `power2round`,
    unreduced `t1_shift`, `infinity_norm_array`) refine FIPS 204 / VCVio for all approved sets. -/
theorem mldsa_algebra_refinement (p : Params) (hp : p.isApproved) (r : Rq) (i : Fin N) :
    (decomposeArrayRust p (r.get i).val).1 = highBitsCoeff (r.get i) p.gamma2 ∧
    ((decomposeArrayRust p (r.get i).val).2 : Coeff) = (lowBitsCoeff (r.get i) p.gamma2 : Coeff) ∧
    (power2RoundRust (r.get i)).1 = (power2RoundCoeff (r.get i)).1 ∧
    t1ShiftRust ((power2RoundHigh r).get i).val < Q ∧
    infinityNormArrayRust r = polyNorm r := by
  obtain ⟨h1, h2⟩ := decomposeArrayRust_eq_spec p hp (r.get i)
  obtain ⟨h3, _⟩ := power2RoundRust_eq_spec (r.get i)
  obtain ⟨h4, _⟩ := t1ShiftRust_eq_spec r i
  exact ⟨h1, h2, h3, h4, infinityNormArrayRust_eq_polyNorm r⟩

/-- Headline Theorem 3: `#1555` AVX2 NTT (shift-add `reduce`, fused short-stride forward &
    inverse NTT layers) and full-width 64-bit `avx2::dot_minus` refine scalar Montgomery
    arithmetic and VCVio's `dotMinusTq`. -/
theorem mldsa_ntt_avx2_refinement (a b : List Tq) (minus : Option (Tq × Tq)) (hlen : a.length ≤ 7)
    (v : Fin 16 → ℤ) (z4_0 z4_1 : ℤ) (z2 : Fin 4 → ℤ) (z1 : Fin 8 → ℤ)
    (vec : Vec8) (lane : Fin 8) :
    avx2DotMinusPoly a b minus = dotMinusTq a b minus ∧
    avx2DotMinusPoly a b minus = dotMinusInnerPoly a b minus ∧
    avx2Reduce vec lane = baseFieldReduce (vec lane) ∧
    (let z4Vec : Vec8 := fun l => if l.val < 4 then z4_0 else z4_1
     let z2Vec : Vec8 := fun l => z2 ⟨l.val / 2, by omega⟩
     let p0 := swapHalves (unpack16 v)
     let p1 := avx2Butterfly p0.1 p0.2 z4Vec
     let p2 := swapPairs p1
     let p3 := avx2Butterfly p2.1 p2.2 z2Vec
     let p4 := splitLanes p3
     let p5 := avx2Butterfly p4.1 p4.2 z1
     pack16 (swapHalves (interleaveLanes p5)) =
       scalarLayer1 (scalarLayer2 (scalarLayer4 v z4_0 z4_1) z2) z1) ∧
    (let z2Vec : Vec8 := fun l => z2 ⟨l.val / 2, by omega⟩
     let z4Vec : Vec8 := fun l => if l.val < 4 then z4_0 else z4_1
     let p0 := splitLanes (swapPairs (swapHalves (unpack16 v)))
     let p1 := avx2InverseButterfly p0.1 p0.2 z1
     let p2 := swapPairs (interleaveLanes p1)
     let p3 := avx2InverseButterfly p2.1 p2.2 z2Vec
     let p4 := swapPairs p3
     let p5 := avx2InverseButterfly p4.1 p4.2 z4Vec
     pack16 (swapHalves p5) =
       scalarInvLayer4 (scalarInvLayer2 (scalarInvLayer1 v z1) z2) z4_0 z4_1) :=
  ⟨avx2DotMinusPoly_eq_dotMinusTq a b minus (by omega),
   avx2DotMinusPoly_eq_portable a b minus hlen,
   avx2Reduce_eq_scalar vec lane,
   avx2_fused_short_layers_eq_scalar v z4_0 z4_1 z2 z1,
   avx2_fused_short_inv_layers_eq_scalar v z1 z2 z4_0 z4_1⟩

/-- Headline Theorem 3b (`avx2-row-product` `6c63b7e`):
    `NttMatrix::mul_sub_row` computing `A * z - c * t1` reduced once via 64-bit `avx2::dot_minus`
    matches FIPS 204 polynomial matrix-vector product minus `c * t1` (both in `T_q` and after
    `NTT⁻¹`) for any row width `L ≤ 255` (covering ML-DSA-44 `L=4`, ML-DSA-65 `L=5`, ML-DSA-87 `L=7`). -/
theorem mldsa_avx2_row_product_refinement {K L : Nat} (hL : L ≤ 255)
    (A : Fin K → Fin L → Tq) (z : Fin L → Tq) (c : Tq) (t1_i : Tq) (i : Fin K) :
    avx2MulSubRow A z c t1_i i = fipsMulSubRow A z c t1_i i ∧
    invNTT (avx2MulSubRow A z c t1_i i) = invNTT (fipsMulSubRow A z c t1_i i) :=
  ⟨avx2MulSubRow_eq_fips hL A z c t1_i i, avx2MulSubRow_invNTT_eq_fips hL A z c t1_i i⟩

/-- Headline Theorem 4: Rust `MakeHint` and `UseHint` (portable & AVX2 dispatch) refine
    VCVio's FIPS 204 hint operations and satisfy the hint-recovery law. -/
theorem mldsa_hint_refinement (p : Params) (hp : p.isApproved) (hasAvx2 : Bool)
    (z r : Rq) (hz : LatticeCrypto.cInfNorm z ≤ p.gamma2) (i : Fin N) :
    makeHintCoeffRust p (z.get i) (r.get i) = makeHintCoeff (z.get i) (r.get i) p.gamma2 ∧
    useHintPolyRust p hasAvx2 (makeHint p z r) r = highBits p (r + z) := by
  refine ⟨makeHintCoeffRust_eq_spec p hp (z.get i) (r.get i), ?_⟩
  rw [useHintPolyRust_eq_spec p hp hasAvx2 (makeHint p z r) r]
  exact fips_useHint_correct p hp z r hz

/-- Headline Theorem 4b (`use-hint-dispatch` `33515f9`):
    `use_hint_polynomial` and `Hint::use_hint` under AVX2 runtime dispatch (`hasAvx2 = true/false`)
    match scalar FIPS 204 `UseHint` for all approved ML-DSA parameter sets. -/
theorem mldsa_use_hint_dispatch_refinement {K : Nat} (p : Params) (hp : p.isApproved)
    (hasAvx2 : Bool) (h : Fin K → Hint) (r : Fin K → Rq) (idx : Fin K) :
    useHintPolyRust p true (h idx) (r idx) = useHintPolyRust p false (h idx) (r idx) ∧
    useHintVecRust p hasAvx2 h r = fun i => useHint p (h i) (r i) :=
  ⟨useHintPolyRust_avx2_eq_scalar p (h idx) (r idx),
   useHintVecRust_eq_spec p hp hasAvx2 h r⟩

/-- Headline Theorem 5: Rust direct 64-bit `unpack_z` produces coefficients in `[-γ₁ + 1, γ₁]`
    with norm `≤ γ₁`, and `SimpleBitPack` round-trips losslessly on `t₁` and `w₁`. -/
theorem mldsa_encode_refinement (p : Params) (hp : p.isApproved) (bytes : ByteArray) (r : Rq) :
    polyNorm (unpackZPolyRust p bytes) ≤ p.gamma1 ∧
    simpleBitUnpackPoly (simpleBitPackPoly (power2RoundHigh r) (2 ^ 10 - 1)) (2 ^ 10 - 1) =
      power2RoundHigh r ∧
    simpleBitUnpackPoly (simpleBitPackPoly (highBits p r) ((Q - 1) / (2 * p.gamma2) - 1))
      ((Q - 1) / (2 * p.gamma2) - 1) = highBits p r :=
  ⟨unpackZPolyRust_norm_le p hp bytes,
   simpleBitPack_t1_roundtrip r,
   simpleBitPack_w1_roundtrip p hp r⟩

/-- Headline Theorem 6 (`#1553` & `expand-a-sampler` `77c6bda`):
    8-wide AVX2 `rej_ntt_coeffs` + branchless scalar tail, incremental parallel rejection,
    Barrett `coeff_from_half_byte`, and `rej_bounded_coeffs` refine FIPS 204 Algorithms 14, 15, 30, 31. -/
theorem mldsa_sampling_refinement
    (blocks : List (List (UInt8 × UInt8 × UInt8)))
    (avx2Chunks : List (Fin 32 → UInt8))
    (tailChunks : List (UInt8 × UInt8 × UInt8))
    (bytes : List UInt8) (b : UInt8) (start : Nat) :
    (blocks.flatMap acceptListRust).take N = (filterCoeffFromThreeBytes blocks.flatten).take N ∧
    rejNttCoeffsAvx2AndTail avx2Chunks tailChunks start =
      (filterCoeffFromThreeBytes
        ((avx2Chunks.flatMap fun raw =>
          (List.finRange 8).map fun l =>
            (raw ⟨3 * l.val, by omega⟩, raw ⟨3 * l.val + 1, by omega⟩, raw ⟨3 * l.val + 2, by omega⟩))
        ++ tailChunks)).take (N - start) ∧
    coeffFromHalfByteEta2Rust b = coeffFromHalfByte b 2 ∧
    coeffFromHalfByteEta4Rust b = coeffFromHalfByte b 4 ∧
    rejBoundedCoeffsRust bytes 2 start =
      ((bytes.flatMap byteHalfBytes).filterMap fun x => coeffFromHalfByte x 2).take (N - start) ∧
    rejBoundedCoeffsRust bytes 4 start =
      ((bytes.flatMap byteHalfBytes).filterMap fun x => coeffFromHalfByte x 4).take (N - start) :=
  ⟨expandA_inplace_eq_stream blocks,
   rejNttCoeffsAvx2AndTail_eq_spec avx2Chunks tailChunks start,
   coeffFromHalfByteEta2Rust_eq_spec b,
   coeffFromHalfByteEta4Rust_eq_spec b,
   rejBoundedCoeffsRust_eq_spec bytes 2 (Or.inl rfl) start,
   rejBoundedCoeffsRust_eq_spec bytes 4 (Or.inr rfl) start⟩

/-- Headline Theorem 7a: End-to-end FIPS 204 correctness for ML-DSA-44. -/
theorem mldsa44_correctness (prims : Primitives MLDSA.mldsa44)
    (hlaws : prims.Laws concreteNTTRingOps)
    (seed : Bytes 32) (msg : List Byte) (rhoDoublePrime : Bytes 64) (maxAttempts : Nat)
    (sig : FIPSSignature MLDSA.mldsa44 prims)
    (hsign : MLDSA.fipsSignLoop MLDSA.mldsa44 prims concreteNTTRingOps
      (MLDSA.keyGenFromSeed MLDSA.mldsa44 prims concreteNTTRingOps seed).2
      (prims.expandA (MLDSA.keyGenFromSeed MLDSA.mldsa44 prims concreteNTTRingOps seed).1.rho)
      (prims.hashMessage (MLDSA.keyGenFromSeed MLDSA.mldsa44 prims concreteNTTRingOps seed).2.tr msg)
      rhoDoublePrime maxAttempts = some sig) :
    MLDSA.fipsVerify MLDSA.mldsa44 prims concreteNTTRingOps
      (MLDSA.keyGenFromSeed MLDSA.mldsa44 prims concreteNTTRingOps seed).1 msg sig = true :=
  fips_sign_verify_correct_mldsa44 prims hlaws seed msg rhoDoublePrime maxAttempts sig hsign

/-- Headline Theorem 7b: End-to-end FIPS 204 correctness for ML-DSA-65. -/
theorem mldsa65_correctness (prims : Primitives MLDSA.mldsa65)
    (hlaws : prims.Laws concreteNTTRingOps)
    (seed : Bytes 32) (msg : List Byte) (rhoDoublePrime : Bytes 64) (maxAttempts : Nat)
    (sig : FIPSSignature MLDSA.mldsa65 prims)
    (hsign : MLDSA.fipsSignLoop MLDSA.mldsa65 prims concreteNTTRingOps
      (MLDSA.keyGenFromSeed MLDSA.mldsa65 prims concreteNTTRingOps seed).2
      (prims.expandA (MLDSA.keyGenFromSeed MLDSA.mldsa65 prims concreteNTTRingOps seed).1.rho)
      (prims.hashMessage (MLDSA.keyGenFromSeed MLDSA.mldsa65 prims concreteNTTRingOps seed).2.tr msg)
      rhoDoublePrime maxAttempts = some sig) :
    MLDSA.fipsVerify MLDSA.mldsa65 prims concreteNTTRingOps
      (MLDSA.keyGenFromSeed MLDSA.mldsa65 prims concreteNTTRingOps seed).1 msg sig = true :=
  fips_sign_verify_correct_mldsa65 prims hlaws seed msg rhoDoublePrime maxAttempts sig hsign

/-- Headline Theorem 7c: End-to-end FIPS 204 correctness for ML-DSA-87. -/
theorem mldsa87_correctness (prims : Primitives MLDSA.mldsa87)
    (hlaws : prims.Laws concreteNTTRingOps)
    (seed : Bytes 32) (msg : List Byte) (rhoDoublePrime : Bytes 64) (maxAttempts : Nat)
    (sig : FIPSSignature MLDSA.mldsa87 prims)
    (hsign : MLDSA.fipsSignLoop MLDSA.mldsa87 prims concreteNTTRingOps
      (MLDSA.keyGenFromSeed MLDSA.mldsa87 prims concreteNTTRingOps seed).2
      (prims.expandA (MLDSA.keyGenFromSeed MLDSA.mldsa87 prims concreteNTTRingOps seed).1.rho)
      (prims.hashMessage (MLDSA.keyGenFromSeed MLDSA.mldsa87 prims concreteNTTRingOps seed).2.tr msg)
      rhoDoublePrime maxAttempts = some sig) :
    MLDSA.fipsVerify MLDSA.mldsa87 prims concreteNTTRingOps
      (MLDSA.keyGenFromSeed MLDSA.mldsa87 prims concreteNTTRingOps seed).1 msg sig = true :=
  fips_sign_verify_correct_mldsa87 prims hlaws seed msg rhoDoublePrime maxAttempts sig hsign

end MlDsa.Proofs
