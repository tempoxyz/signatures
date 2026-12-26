/-
Multi-query adaptive QROM reprogramming bounds and key-recovery security bounds for
FIPS 204 ML-DSA-44, ML-DSA-65, and ML-DSA-87.
-/

module

public import VCVio.Quantum.Oracle.ParallelHybrid
public import VCVio.Quantum.Comp.TotalQueryBound
public import VCVio.OracleComp.QueryTracking.LoggingOracle.Relabel
public import PQ.FiatShamirQrom
public import PQ.PostQuantumEufCma

public section

namespace MldsaQuantum.PQ

open MeasureTheory OracleComp OracleSpec Matrix Quantum LatticeCrypto MLDSA MLDSA.Concrete
open scoped ENNReal ComplexOrder Kronecker

universe u v w

/-! ### 1. Multi-query adaptive QROM reprogramming bounds -/

/-- **Multi-query adaptive QROM reprogramming bound for ML-DSA Fiat-Shamir-with-Abort.**
For any adaptive parallel-query quantum adversary `x` querying the ML-DSA commitment-hash
oracle `H : X → CommitHashBytes p`, reprogramming `H` to `H'` on a subset `S` of transcript
inputs shifts the root probability of any measurable event `s` by at most the sum over all
query rounds `j` of `√(4 · queryWeight(S, j))` charged to the reference execution `H'`. -/
theorem mldsa_fiat_shamir_adaptive_reprogramming_le (p : Params)
    {X : Type} [Fintype X] [DecidableEq X]
    {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}
    {γ : Type*} [MeasurableSpace γ]
    (I : L.Interp) (H H' : X → CommitHashBytes p) (S : Set X)
    (h : ∀ x ∉ S, H x = H' x)
    (x : QuantumComp L (qromBatchSpec X (CommitHashBytes p)) W A)
    (ρ : SubState A) (f : (Σ B, W B) → γ) {s : Set γ} (hs : MeasurableSet s) :
    (parallelOracleRuntime H).evalDistMap I x ρ f s ^ (2⁻¹ : ℝ) ≤
      (parallelOracleRuntime H').evalDistMap I x ρ f s ^ (2⁻¹ : ℝ) +
        ∑' j, (4 * (parallelOracleRuntime H').queryWeight I
          (parallelInputWeight (D := (parallelOracleRuntime H').D) S) x
          (ρ.matrix ⊗ₖ (SubState.basis ()).matrix) j) ^ (2⁻¹ : ℝ) :=
  rpow_inv_two_evalDistMap_parallel_le_support I H H' S h x ρ f hs

/-- **Finite-round (`q`-query) QROM reprogramming bound for ML-DSA.**
When the quantum adversary `x` satisfies `x.IsTotalQueryBound q` and each round's
hit weight on `S` is at most `ε`, the total root-probability shift is at most `q · √(4 · ε)`. -/
theorem mldsa_fiat_shamir_q_round_reprogramming_le (p : Params)
    {X : Type} [Fintype X] [DecidableEq X]
    {L : LocalSig.{u, v}} {W : QReg → Type w} {A : QReg}
    {γ : Type*} [MeasurableSpace γ]
    (I : L.Interp) (H H' : X → CommitHashBytes p) (S : Set X)
    (h : ∀ x ∉ S, H x = H' x)
    {x : QuantumComp L (qromBatchSpec X (CommitHashBytes p)) W A} {q : ℕ}
    (hq : x.IsTotalQueryBound q)
    (ε : ℝ≥0∞)
    (ρ : SubState A)
    (hε : ∀ j < q, (parallelOracleRuntime H').queryWeight I
      (parallelInputWeight (D := (parallelOracleRuntime H').D) S) x
      (ρ.matrix ⊗ₖ (SubState.basis ()).matrix) j ≤ ε)
    (f : (Σ B, W B) → γ) {s : Set γ} (hs : MeasurableSet s) :
    (parallelOracleRuntime H).evalDistMap I x ρ f s ^ (2⁻¹ : ℝ) ≤
      (parallelOracleRuntime H').evalDistMap I x ρ f s ^ (2⁻¹ : ℝ) +
        (q : ℝ≥0∞) * (4 * ε) ^ (2⁻¹ : ℝ) := by
  have hbase := mldsa_fiat_shamir_adaptive_reprogramming_le p I H H' S h x ρ f hs
  refine hbase.trans (add_le_add le_rfl ?_)
  have hzero : ∀ j ≥ q,
      (4 * (parallelOracleRuntime H').queryWeight I
        (parallelInputWeight (D := (parallelOracleRuntime H').D) S) x
        (ρ.matrix ⊗ₖ (SubState.basis ()).matrix) j) ^ (2⁻¹ : ℝ) = 0 := by
    intro j hj
    have hqw : (parallelOracleRuntime H').queryWeight I
        (parallelInputWeight (D := (parallelOracleRuntime H').D) S) x
        (ρ.matrix ⊗ₖ (SubState.basis ()).matrix) j = 0 :=
      (parallelOracleRuntime H').queryWeight_eq_zero_of_isTotalQueryBound I hq hj _
    rw [hqw, mul_zero, ENNReal.zero_rpow_of_pos (by norm_num)]
  rw [tsum_eq_sum (s := Finset.range q) (fun j hj => hzero j (Nat.le_of_not_lt (Finset.mem_range.not.mp hj)))]
  calc
    ∑ j ∈ Finset.range q,
        (4 * (parallelOracleRuntime H').queryWeight I
          (parallelInputWeight (D := (parallelOracleRuntime H').D) S) x
          (ρ.matrix ⊗ₖ (SubState.basis ()).matrix) j) ^ (2⁻¹ : ℝ)
      ≤ ∑ _j ∈ Finset.range q, (4 * ε) ^ (2⁻¹ : ℝ) := by
          refine Finset.sum_le_sum fun j hj => ?_
          exact ENNReal.rpow_le_rpow
            (mul_le_mul_of_nonneg_left (hε j (Finset.mem_range.mp hj)) zero_le) (by norm_num)
    _ = (q : ℝ≥0∞) * (4 * ε) ^ (2⁻¹ : ℝ) := by simp

/-! ### 2. Key-recovery security bounds for ML-DSA-44, ML-DSA-65, and ML-DSA-87 -/

/-- A key-recovery adversary against a `SignatureAlg`: given `pk` and a signing oracle,
it outputs a candidate secret key `sk'`. -/
structure MldsaKeyRecoveryAdversary {ι : Type} {spec : OracleSpec ι} {M PK SK S : Type}
    (_sigAlg : SignatureAlg (OracleComp spec) M PK SK S) where
  main : PK → OracleComp (spec + (M →ₒ S)) SK

open scoped Classical in
/-- Key-recovery experiment against an unqueried challenge message `mStar`. -/
noncomputable def mldsaKeyRecoveryExperiment {ι : Type} {spec : OracleSpec ι} {M PK SK S : Type}
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (mStar : M) (adv : MldsaKeyRecoveryAdversary sigAlg) : OracleComp spec Bool := do
  let (pk, sk) ← sigAlg.keygen
  let (sk', log) ← sigAlg.runWithSigningOracle pk sk (adv.main pk)
  let σ ← sigAlg.sign pk sk' mStar
  let verified ← sigAlg.verify pk mStar σ
  return !log.wasQueried mStar && verified

/-- Key-recovery advantage under a `ProbCompRuntime`. -/
noncomputable def mldsaKeyRecoveryAdvantage {ι : Type} {spec : OracleSpec ι} {M PK SK S : Type}
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (rt : ProbCompRuntime (OracleComp spec)) (mStar : M)
    (adv : MldsaKeyRecoveryAdversary sigAlg) : ℝ≥0∞ :=
  rt.evalDist (mldsaKeyRecoveryExperiment mStar adv) {true}

/-- Tight zero-loss reduction turning a key-recovery adversary into an EUF-CMA forger. -/
def mldsaKeyRecoveryToForger {ι : Type} {spec : OracleSpec ι} {M PK SK S : Type}
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (mStar : M) (adv : MldsaKeyRecoveryAdversary sigAlg) :
    SignatureAlg.UnforgeableAdversary sigAlg where
  main pk := do
    let sk' ← adv.main pk
    let σ ← liftM (sigAlg.sign pk sk' mStar)
    return (mStar, σ)

/-- Tight zero-loss key-recovery bound: key-recovery advantage is bounded by the EUF-CMA
advantage of `mldsaKeyRecoveryToForger`. -/
theorem mldsaKeyRecoveryAdvantage_le_unforgeable {ι : Type} {spec : OracleSpec ι} {M PK SK S : Type}
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (rt : ProbCompRuntime (OracleComp spec)) (mStar : M)
    (adv : MldsaKeyRecoveryAdversary sigAlg) :
    mldsaKeyRecoveryAdvantage rt mStar adv ≤
      SignatureAlg.unforgeableAdvantage rt (mldsaKeyRecoveryToForger mStar adv) := by
  unfold mldsaKeyRecoveryAdvantage SignatureAlg.unforgeableAdvantage
    mldsaKeyRecoveryExperiment SignatureAlg.unforgeableExperiment mldsaKeyRecoveryToForger
  apply le_of_eq
  refine congrArg (fun oa => rt.evalDist oa {true}) ?_
  congr 1
  funext ⟨pk, sk⟩
  have hrun :
      sigAlg.runWithSigningOracle pk sk
        (do let sk' ← adv.main pk; let σ ← liftM (sigAlg.sign pk sk' mStar); return (mStar, σ)) =
      (do let (sk', log) ← sigAlg.runWithSigningOracle pk sk (adv.main pk)
          let σ ← sigAlg.sign pk sk' mStar
          return ((mStar, σ), log)) := by
    simp only [SignatureAlg.runWithSigningOracle_def, simulateQ_bind, WriterT.run_bind']
    congr 1; funext ⟨sk', log⟩
    rw [QueryImpl.run_simulateQ_passthrough_add_liftM]
    simp only [simulateQ_pure, WriterT.run_pure, map_bind, map_pure, Prod.map, id_eq,
      bind_map_left]
    congr 1; funext σ
    exact congrArg (fun l => pure ((mStar, σ), l)) (by simp [List.append_nil])
  simp only [hrun, bind_assoc, pure_bind]

/-- **ML-DSA-44 key-recovery security bound** (FIPS 204 Category 2). -/
theorem pq_key_recovery_mldsa44 {M : Type} {maxAttempts : ℕ} [DecidableEq M]
    (mStar : M)
    (adv : MldsaKeyRecoveryAdversary
      (matrixSignature mldsa44 (concretePrimitives mldsa44) concreteNTTRingOps M maxAttempts))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commitment mldsa44 (concretePrimitives mldsa44) × Response mldsa44 (concretePrimitives mldsa44)))
      (oa := (mldsaKeyRecoveryToForger mStar adv).main pk) qS qH) :
    mldsaKeyRecoveryAdvantage (FiatShamirWithAbort.runtime M) mStar adv ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE mldsa44 concreteNTTRingOps)
        (NMA.distinguisherBRom mldsa44 (concretePrimitives mldsa44) concreteNTTRingOps
          (romMainOfMatrix mldsa44 (concretePrimitives mldsa44) concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa44 (concretePrimitives mldsa44) concreteNTTRingOps)
              (matrixRelation mldsa44 (concretePrimitives mldsa44) concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa44 (concretePrimitives mldsa44) concreteNTTRingOps)
              (mldsaKeyRecoveryToForger mStar adv)))) +
      SelfTargetMSIS.advantage (NMA.extractorCRom mldsa44 (concretePrimitives mldsa44) concreteNTTRingOps
          (romMainOfMatrix mldsa44 (concretePrimitives mldsa44) concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa44 (concretePrimitives mldsa44) concreteNTTRingOps)
              (matrixRelation mldsa44 (concretePrimitives mldsa44) concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa44 (concretePrimitives mldsa44) concreteNTTRingOps)
              (mldsaKeyRecoveryToForger mStar adv)))) +
      ENNReal.ofReal (FiatShamirWithAbort.cmaToNmaLossBounded qS qH ((2 : ℝ) ^ 117)⁻¹ 1 0
        ((2 : ℝ) ^ 239)⁻¹ maxAttempts) :=
  (mldsaKeyRecoveryAdvantage_le_unforgeable (FiatShamirWithAbort.runtime M) mStar adv).trans
    (pq_euf_cma_mldsa44 (mldsaKeyRecoveryToForger mStar adv) qS qH hQ)

/-- **ML-DSA-65 key-recovery security bound** (FIPS 204 Category 3). -/
theorem pq_key_recovery_mldsa65 {M : Type} {maxAttempts : ℕ} [DecidableEq M]
    (mStar : M)
    (adv : MldsaKeyRecoveryAdversary
      (matrixSignature mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps M maxAttempts))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commitment mldsa65 (concretePrimitives mldsa65) × Response mldsa65 (concretePrimitives mldsa65)))
      (oa := (mldsaKeyRecoveryToForger mStar adv).main pk) qS qH) :
    mldsaKeyRecoveryAdvantage (FiatShamirWithAbort.runtime M) mStar adv ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE mldsa65 concreteNTTRingOps)
        (NMA.distinguisherBRom mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps
          (romMainOfMatrix mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps)
              (matrixRelation mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps)
              (mldsaKeyRecoveryToForger mStar adv)))) +
      SelfTargetMSIS.advantage (NMA.extractorCRom mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps
          (romMainOfMatrix mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps)
              (matrixRelation mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa65 (concretePrimitives mldsa65) concreteNTTRingOps)
              (mldsaKeyRecoveryToForger mStar adv)))) +
      ENNReal.ofReal (FiatShamirWithAbort.cmaToNmaLossBounded qS qH ((2 : ℝ) ^ 256)⁻¹ 1 0
        ((2 : ℝ) ^ 449)⁻¹ maxAttempts) :=
  (mldsaKeyRecoveryAdvantage_le_unforgeable (FiatShamirWithAbort.runtime M) mStar adv).trans
    (pq_euf_cma_mldsa65 (mldsaKeyRecoveryToForger mStar adv) qS qH hQ)

/-- **ML-DSA-87 key-recovery security bound** (FIPS 204 Category 5). -/
theorem pq_key_recovery_mldsa87 {M : Type} {maxAttempts : ℕ} [DecidableEq M]
    (mStar : M)
    (adv : MldsaKeyRecoveryAdversary
      (matrixSignature mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps M maxAttempts))
    (qS qH : ℕ)
    (hQ : ∀ pk, FiatShamir.signHashQueryBound M
      (S' := Option (Commitment mldsa87 (concretePrimitives mldsa87) × Response mldsa87 (concretePrimitives mldsa87)))
      (oa := (mldsaKeyRecoveryToForger mStar adv).main pk) qS qH) :
    mldsaKeyRecoveryAdvantage (FiatShamirWithAbort.runtime M) mStar adv ≤
      LearningWithErrors.advantage (NMA.mldsaMatrixMLWE mldsa87 concreteNTTRingOps)
        (NMA.distinguisherBRom mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps
          (romMainOfMatrix mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps)
              (matrixRelation mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps)
              (mldsaKeyRecoveryToForger mStar adv)))) +
      SelfTargetMSIS.advantage (NMA.extractorCRom mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps
          (romMainOfMatrix mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps
            (FiatShamirWithAbort.simulatedEufNmaAdv
              (identificationSchemeMatrix mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps)
              (matrixRelation mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps) M maxAttempts
              (simMatrix mldsa87 (concretePrimitives mldsa87) concreteNTTRingOps)
              (mldsaKeyRecoveryToForger mStar adv)))) +
      ENNReal.ofReal (FiatShamirWithAbort.cmaToNmaLossBounded qS qH ((2 : ℝ) ^ 256)⁻¹ 1 0
        ((2 : ℝ) ^ 839)⁻¹ maxAttempts) :=
  (mldsaKeyRecoveryAdvantage_le_unforgeable (FiatShamirWithAbort.runtime M) mStar adv).trans
    (pq_euf_cma_mldsa87 (mldsaKeyRecoveryToForger mStar adv) qS qH hQ)

end MldsaQuantum.PQ
