import Reduction.MultiUser
import Reduction.Tables

/-!
# Generic tools for a tight multi-user bound

The guessing bound of `Reduction/MultiUser.lean` loses a factor `n`.  A tight multi-user bound
replaces each single-user hop by one hop over all `n` users at once, against a multi-user version
of the assumption.  For the PRF hops that assumption is VCVio's
`PRFScheme.multiKey F (Fin n)`: in the real world the distinguisher queries `n` independently
keyed instances of `F` at inputs `(i, d)`, in the ideal world one lazy random function on
`Fin n × D`, that is `n` independent random functions on `D`.  (Indexing by `Fin n` matters: an
index outside the key list would be answered by a fixed value in the real world and randomly in
the ideal world, and the assumption would be false.)

This file has the scheme-independent pieces:

* `simulateQ_strongUnforgeableExperiment` — interpreting the ambient oracles of a SUF-CMA
  experiment through a handler `G` is the experiment of the scheme mapped through `G` (VCVio's
  `simulateQ_unforgeableExperiment`, for strong unforgeability);
* `strongUnforgeableAdvantage_withKeygen` — replacing the key generation of a scheme by one with
  the same law does not change any SUF-CMA advantage;
* `instUniformSamplerFinProd`, `uniformTable_fin_succ` — a uniform table on `Fin n × I`, drawn row
  by row, so that the ideal multi-user PRF table splits into one independent table per user;
* `mu_suf_one_le` — the sanity check that one user is no harder than the single-user game.

The SLH-DSA hop that uses them is `Reduction/MultiUserPrfHop.lean` (`stepPRF_mu`).
-/

open OracleComp OracleSpec ENNReal ProbabilityTheory

namespace Reduction

namespace MultiUser

/-! ## One user -/

open scoped Classical in
/-- **Sanity check.**  The one-user game is no easier than the single-user game: one user's
advantage is at most the single-user advantage of the planting reduction. -/
theorem mu_suf_one_le {M PK SK S : Type} (alg : SignatureAlg ProbComp M PK SK S) (fallback : S)
    (adv : SignatureAlg.StrongUnforgeableAdversary (muAlg alg 1)) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp adv ≤
      SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
        (reduce alg 1 0 fallback adv) := by
  simpa using mu_suf_le_sum alg 1 fallback adv

/-! ## Naturality of the SUF-CMA experiment -/

section Naturality

variable {ι ι' : Type} {spec : OracleSpec ι} {spec' : OracleSpec ι'} {M PK SK SK' S : Type}

/-- A strong forger whose ambient queries are answered through `G` and whose signing queries are
passed on unchanged. -/
def mapOraclesS (G : QueryImpl spec (OracleComp spec'))
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    {sigAlg' : SignatureAlg (OracleComp spec') M PK SK' S}
    (adv : SignatureAlg.StrongUnforgeableAdversary sigAlg) :
    SignatureAlg.StrongUnforgeableAdversary sigAlg' where
  main pk := simulateQ (G.addLift (QueryImpl.id' (M →ₒ S))) (adv.main pk)

open scoped Classical in
/-- **Naturality of the SUF-CMA experiment.** -/
theorem simulateQ_strongUnforgeableExperiment (G : QueryImpl spec (OracleComp spec'))
    {sigAlg : SignatureAlg (OracleComp spec) M PK SK S}
    (adv : SignatureAlg.StrongUnforgeableAdversary sigAlg) :
    simulateQ G (SignatureAlg.strongUnforgeableExperiment adv) =
      SignatureAlg.strongUnforgeableExperiment (sigAlg := sigAlg.map (simulateQ' G))
        (mapOraclesS G adv) := by
  simp only [SignatureAlg.strongUnforgeableExperiment, SignatureAlg.runWithSigningOracle,
    simulateQ_bind, simulateQ_pure, SignatureAlg.map_keygen, SignatureAlg.map_verify, mapOraclesS]
  refine bind_congr fun kp => ?_
  rw [simulateQ_WriterT_compose (spec.passthrough + sigAlg.signingOracle kp.1 kp.2) G
    ((spec'.passthrough + (sigAlg.map (simulateQ' G)).signingOracle kp.1 kp.2) ∘ₛ
      G.addLift (QueryImpl.id' (M →ₒ S))), QueryImpl.simulateQ_compose]
  rintro (t | msg)
  · simp [QueryImpl.simulateQ_add_liftM_left, writerT_run_simulateQ_liftTarget]
  · simp [QueryImpl.simulateQ_add_liftM_right, SignatureAlg.signingOracle]

end Naturality

/-! ## Replacing key generation by one with the same law -/

section Keygen

variable {M PK SK S : Type}

/-- A scheme with its key generation replaced. -/
def withKeygen (alg : SignatureAlg ProbComp M PK SK S) (kg : ProbComp (PK × SK)) :
    SignatureAlg ProbComp M PK SK S :=
  { alg with keygen := kg }

/-- Key generation with the same law gives the same SUF-CMA advantage. -/
theorem strongUnforgeableAdvantage_withKeygen (alg : SignatureAlg ProbComp M PK SK S)
    (kg : ProbComp (PK × SK)) (hkg : ∀ [MeasurableSpace (PK × SK)], 𝒟[kg] = 𝒟[alg.keygen])
    (adv : SignatureAlg.StrongUnforgeableAdversary alg) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
        (sigAlg := withKeygen alg kg) ⟨adv.main⟩ =
      SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp adv := by
  unfold SignatureAlg.strongUnforgeableAdvantage SignatureAlg.strongUnforgeableExperiment
  simp only [ProbCompRuntime.probComp_evalDist, withKeygen]
  rw [evalDist_bind_congr_left_of_forall hkg]
  rfl

end Keygen

/-! ## Uniform tables with one row per user -/

section TableSplit

variable {I R : Type} [SampleableType R] [Tables.UniformSampler I R]

/-- The table on `Fin (n + 1) × I` whose row `0` is `g₀` and whose other rows are `g`. -/
def consRows {n : ℕ} (g₀ : I → R) (g : Fin n × I → R) : Fin (n + 1) × I → R :=
  fun x => Fin.cases (motive := fun _ => R) (g₀ x.2) (fun j => g (j, x.2)) x.1

omit [SampleableType R] [Tables.UniformSampler I R] in
theorem consRows_bijective (n : ℕ) :
    Function.Bijective (Function.uncurry (consRows (I := I) (R := R) (n := n))) := by
  refine ⟨fun ⟨a, b⟩ ⟨a', b'⟩ h => ?_, fun g => ⟨(fun x => g (0, x), fun x => g (x.1.succ, x.2)),
    funext fun ⟨j, x⟩ => ?_⟩⟩
  · simp only [Function.uncurry_apply_pair] at h
    have h0 : a = a' := funext fun x => by simpa [consRows] using congrFun h (0, x)
    have h1 : b = b' := funext fun ⟨j, x⟩ => by simpa [consRows] using congrFun h (j.succ, x)
    rw [h0, h1]
  · cases j using Fin.cases <;> rfl

variable (I R) in
/-- A uniform table on `Fin n × I`, drawn row by row. -/
noncomputable def tableRows : (n : ℕ) → ProbComp (Fin n × I → R)
  | 0 => pure fun x => x.1.elim0
  | n + 1 => consRows <$> Tables.uniformTable I R <*> tableRows n

theorem evalDist_tableRows [Fintype I] [Finite R] [Nonempty R] :
    ∀ (n : ℕ) [MeasurableSpace (Fin n × I → R)] [MeasurableSingletonClass (Fin n × I → R)],
      𝒟[tableRows I R n] = uniformOn Set.univ
  | 0, m, _ => by
    have hm := Tables.measurableSpace_eq_top (T := Fin 0 × I → R) m
    subst hm
    let _ : MeasurableSpace (Fin 0 × I → R) := ⊤
    have hu : (Set.univ : Set (Fin 0 × I → R)) = {fun x => x.1.elim0} :=
      Set.eq_singleton_iff_unique_mem.mpr ⟨trivial, fun g _ => funext fun x => x.1.elim0⟩
    rw [hu]
    refine MeasureTheory.Measure.ext fun t ht => ?_
    classical
    rw [uniformOn_singleton]
    simp [tableRows, MeasureTheory.Measure.dirac_apply' _ ht, Set.indicator]
  | n + 1, m, _ => by
    have hm := Tables.measurableSpace_eq_top (T := Fin (n + 1) × I → R) m
    subst hm
    let _ : MeasurableSpace (Fin (n + 1) × I → R) := ⊤
    let _ : MeasurableSpace (I → R) := ⊤
    let _ : MeasurableSpace (Fin n × I → R) := ⊤
    exact evalDist_seq_map_eq_uniformOn _ _ _ Tables.evalDist_uniformTable'
      (evalDist_tableRows n) Measurable.of_discrete (consRows_bijective n)

/-- Uniform tables on `Fin n × I`, drawn row by row (`tableRows`). -/
noncomputable instance instUniformSamplerFinProd [Fintype I] [Finite R] [Nonempty R] (n : ℕ) :
    Tables.UniformSampler (Fin n × I) R where
  sample := tableRows I R n
  evalDist_sample := evalDist_tableRows n

/-- **Row split.**  A uniform table on `Fin (n + 1) × I` is a uniform row on `I` and an
independent uniform table on `Fin n × I`. -/
theorem uniformTable_fin_succ [Fintype I] [Finite R] [Nonempty R] {α : Type} (n : ℕ)
    (f : (Fin (n + 1) × I → R) → ProbComp α) :
    Tables.uniformTable (Fin (n + 1) × I) R >>= f =
      Tables.uniformTable I R >>= fun g₀ => Tables.uniformTable (Fin n × I) R >>= fun g =>
        f (consRows g₀ g) := by
  unfold Tables.uniformTable
  simp [tableRows, Tables.uniformTable, Tables.UniformSampler.sample, seq_eq_bind_map,
    map_eq_bind_pure_comp, bind_assoc]

end TableSplit

end MultiUser

end Reduction

#print axioms Reduction.MultiUser.mu_suf_one_le
#print axioms Reduction.MultiUser.simulateQ_strongUnforgeableExperiment
#print axioms Reduction.MultiUser.strongUnforgeableAdvantage_withKeygen
#print axioms Reduction.MultiUser.evalDist_tableRows
#print axioms Reduction.MultiUser.uniformTable_fin_succ
