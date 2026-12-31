import PQ.Interactive.ApproxExtra
import Integration.SlhDsaAll
import Reduction.MultiUserCorruptFinal

/-!
# Many users, adaptive corruptions, quantum forgers

NOT part of the default target; checked by `scripts/check-integration.sh`.

The multi-user game with adaptive corruptions of `security/Reduction/MultiUserCorrupt.lean`
against quantum forgers: the forger is a quantum machine (`QCorrForger`) whose signing and
corruption queries are classical. Its advantage `qCorrAdvantage` is the Born probability of a
valid signature, absent from the signing log, under the key of a user it never corrupted.

* `mu_corr_suf_le_sum_quantum` — for every quantum forger and every scheme,
  `qCorrAdvantage Q ≤ ∑_{i < n} qStrongUnforgeableAdvantage (qReduceC i Q)`, where the quantum
  forger `qReduceC i Q` is the classical code of `MultiUser.reduceC` around `Q`;
* `slhdsa_suf_mu_corr_quantum`, `slhdsa_suf_mu_corr_linear_quantum` — SLH-DSA (internal
  algorithms): each user's term is the unconditional quantum single-user bound of
  `Integration/SlhDsaAll.lean`.

No hypothesis on the forger. The proof follows `Integration/SlhDsaAll.lean`: the classical bound
holds at every classical approximant of `Q`, the approximants of `qReduceC i Q` are the classical
reductions of the approximants of `Q` (`toClassicalStrongWith_qReduceC`), and both sides converge
along the rational samplers `sampN`.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal PQ.Interactive Topology
open Filter (Tendsto atTop)
open scoped ComplexOrder

namespace Reduction

namespace MultiUser

variable {M PK SK S : Type} {W : Type} [Fintype W]

/-- A quantum forger against `n` users of `alg` with adaptive corruptions: its signing and
corruption queries are classical. -/
structure QCorrForger (W : Type) [Fintype W] (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) where
  main : List PK → QOC W (corrSpec M S SK) ((ℕ × M) × Option S)
  ρ₀ : Matrix W W ℂ
  posSemidef : ρ₀.PosSemidef
  trace_eq_one : ρ₀.trace = 1

variable {alg : SignatureAlg ProbComp M PK SK S} {n : ℕ}

open scoped Classical in
/-- One run of the game against a quantum forger on the key list `keys`, as `corrBody`. -/
noncomputable def qCorrBody (Q : QCorrForger W alg n) (keys : List (PK × SK)) :
    Closed W (ℕ × Bool) :=
  close (corrImpl alg n keys none) (Q.main (keys.map Prod.fst)) ([], []) >>= fun z =>
    liftU ((muAlg alg n).verify (keys.map Prod.fst) z.1.1 z.1.2) >>= fun v =>
      pure (z.1.1.1, decide (z.1.1.1 ∉ z.2.2) &&
        !SignatureAlg.signingLogContains z.2.1 z.1.1 z.1.2 && v)

/-- **Multi-user SUF-CMA advantage of a quantum forger with adaptive corruptions.** -/
noncomputable def qCorrAdvantage (Q : QCorrForger W alg n) : ℝ≥0∞ :=
  qWeight (fun x => x.2 = true) (liftU (genKeys alg n) >>= qCorrBody Q) Q.ρ₀

/-- The classical forger simulating the quantum forger with the sampler `s`. -/
noncomputable def QCorrForger.toClassicalWith (s : Sampler W) (Q : QCorrForger W alg n) :
    CorrAdversary alg n :=
  ⟨fun pks => toProbCompWith s (Q.main pks) Q.ρ₀⟩

theorem forwardsUnif_corrImpl (keys : List (PK × SK)) (hide : Option ℕ) :
    ForwardsUnif (corrImpl (M := M) (S := S) alg n keys hide) := fun t s => by
  rw [corrImpl_inl, map_eq_bind_pure_comp]
  rfl

/-- **The classical advantages of the approximants converge to the quantum advantage.** -/
theorem tendsto_corrAdvantage {samp : ℕ → Sampler W} (hs : BornApprox samp)
    (Q : QCorrForger W alg n) :
    Tendsto (fun k => corrAdvantage alg n (Q.toClassicalWith (samp k))) atTop
      (𝓝 (qCorrAdvantage Q)) := by
  have h1 : ENNReal.ofReal Q.ρ₀.trace.re = 1 := by simp [Q.trace_eq_one]
  have key : ∀ keys : List (PK × SK), Tendsto (fun k => (1 : ℝ≥0∞) *
      prob (corrBody alg n none (Q.toClassicalWith (samp k)) keys) (fun x => x.2 = true)) atTop
      (𝓝 (qWeight (fun x => x.2 = true) (qCorrBody Q keys) Q.ρ₀)) := by
    intro keys
    classical
    let post : ((ℕ × M) × Option S) × CState M S → ProbComp (ℕ × Bool) := fun z =>
      (muAlg alg n).verify (keys.map Prod.fst) z.1.1 z.1.2 >>= fun v =>
        pure (z.1.1.1, decide (z.1.1.1 ∉ z.2.2) &&
          !SignatureAlg.signingLogContains z.2.1 z.1.1 z.1.2 && v)
    let qpost : ((ℕ × M) × Option S) × CState M S → Closed W (ℕ × Bool) := fun z =>
      liftU ((muAlg alg n).verify (keys.map Prod.fst) z.1.1 z.1.2) >>= fun v =>
        pure (z.1.1.1, decide (z.1.1.1 ∉ z.2.2) &&
          !SignatureAlg.signingLogContains z.2.1 z.1.1 z.1.2 && v)
    have hfg : ∀ (z : ((ℕ × M) × Option S) × CState M S) (ρ' : Matrix W W ℂ), ρ'.PosSemidef →
        Tendsto (fun _ : ℕ => ENNReal.ofReal ρ'.trace.re * prob (post z) (fun x => x.2 = true))
          atTop (𝓝 (qWeight (fun x => x.2 = true) (qpost z) ρ')) := by
      intro z ρ' _
      rw [qWeight_liftU_bind (W := W) (fun x => x.2 = true) _ _
        (fun v => pure (z.1.1.1, decide (z.1.1.1 ∉ z.2.2) &&
          !SignatureAlg.signingLogContains z.2.1 z.1.1 z.1.2 && v))
        (ENNReal.ofReal ρ'.trace.re) ρ' (fun v => by simp)]
      exact tendsto_const_nhds
    have := tendsto_close_bind hs (corrImpl alg n keys none) (forwardsUnif_corrImpl keys none)
      (fun x : ℕ × Bool => x.2 = true) qpost (fun _ => post) hfg (Q.main (keys.map Prod.fst))
      ([], []) Q.ρ₀ Q.posSemidef
    rw [h1] at this
    simp only [corrBody, qCorrBody, QCorrForger.toClassicalWith]
    exact this
  have := tendsto_liftU_bind (fun x : ℕ × Bool => x.2 = true) (genKeys alg n) (qCorrBody Q)
    (fun k => corrBody alg n none (Q.toClassicalWith (samp k))) 1 Q.ρ₀ key
  simp only [one_mul] at this
  exact this

/-- **The quantum reduction for user `i`**: the classical code of `reduceC` around the quantum
forger. -/
noncomputable def qReduceC (i : ℕ) (fallback : S) (Q : QCorrForger W alg n) :
    QForger W alg where
  main pk := liftQ (amb (genKeys alg i)) >>= fun before =>
    liftQ (amb (genKeys alg (n - 1 - i))) >>= fun after =>
      (fun out : (ℕ × M) × Option S => (out.1.2, out.2.getD fallback)) <$>
        wrap0 (implC alg before after) (Q.main (before.map Prod.fst ++ pk :: after.map Prod.fst))
  ρ₀ := Q.ρ₀
  posSemidef := Q.posSemidef
  trace_eq_one := Q.trace_eq_one

theorem forwardsUnif0_implC (before after : List (PK × SK)) :
    ForwardsUnif0 (implC (M := M) (S := S) alg before after) := fun _ => rfl

/-- **The approximants of the quantum reduction are the classical reductions of the
approximants**, for every sampler. -/
theorem toClassicalStrongWith_qReduceC (s : Sampler W) (i : ℕ) (fallback : S)
    (Q : QCorrForger W alg n) :
    (qReduceC i fallback Q).toClassicalStrongWith s =
      reduceC alg n i fallback (Q.toClassicalWith s) := by
  change SignatureAlg.StrongUnforgeableAdversary.mk _ = SignatureAlg.StrongUnforgeableAdversary.mk _
  congr 1
  funext pk
  change toProbCompWith s (liftQ _ >>= _) Q.ρ₀ = _
  rw [toProbCompWith_liftQ_bind]
  refine congrArg _ (funext fun before => ?_)
  rw [toProbCompWith_liftQ_bind]
  refine congrArg _ (funext fun after => ?_)
  rw [toProbCompWith_map, toProbCompWith_wrap0 _ _ (forwardsUnif0_implC before after),
    map_eq_bind_pure_comp]
  rfl

/-- **Multi-user SUF-CMA with adaptive corruptions against every quantum forger.** -/
theorem mu_corr_suf_le_sum_quantum (fallback : S) (Q : QCorrForger W alg n) :
    qCorrAdvantage Q ≤ ∑ i ∈ Finset.range n, qStrongUnforgeableAdvantage (qReduceC i fallback Q) := by
  refine le_of_forall_classical_of_tendsto (f := fun A => corrAdvantage alg n A)
    (g := fun A => ∑ i ∈ Finset.range n, SignatureAlg.strongUnforgeableAdvantage
      ProbCompRuntime.probComp (reduceC alg n i fallback A))
    (mu_corr_suf_le_sum alg n fallback) (fun k => Q.toClassicalWith (sampN k))
    (tendsto_corrAdvantage bornApprox_sampN Q) ?_
  simp only [← toClassicalStrongWith_qReduceC]
  exact tendsto_finsetSum _ fun i _ => tendsto_strongUnforgeableAdvantage bornApprox_sampN _

end MultiUser

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
  [Fintype prims.Y]
variable {optRand : PublicKeyCore prims.core → ProbComp prims.Y}
  {pkSeedDist : ProbComp prims.PkSeed}
variable {W : Type} [Fintype W]

/-- **SLH-DSA against quantum forgers with many users and adaptive corruptions.** Each user's
term is the quantum single-user bound `qBetaSufMemo` (`slhdsa_suf_cma_final_quantum_all`) at the
quantum reduction for that user. No hypothesis on the forger. -/
theorem slhdsa_suf_mu_corr_quantum (hS : Structural vp prims) (n : ℕ)
    (fallback : GeneralScheme.SignatureCore vp prims.core)
    (Q : MultiUser.QCorrForger W (internalAlg vp prims optRand pkSeedDist) n) :
    MultiUser.qCorrAdvantage Q ≤
      ∑ i ∈ Finset.range n, qBetaSufMemo (MultiUser.qReduceC i fallback Q) :=
  (MultiUser.mu_corr_suf_le_sum_quantum fallback Q).trans
    (Finset.sum_le_sum fun _ _ => slhdsa_suf_cma_final_quantum_all hS _)

/-- **SLH-DSA against quantum forgers with many users and adaptive corruptions, linear form.**
Each user's terms are the quantum single-user linear bound
(`slhdsa_suf_cma_final_linear_quantum_all`) at the quantum reduction for that user. -/
theorem slhdsa_suf_mu_corr_linear_quantum (hS : Structural vp prims) (n : ℕ)
    (fallback : GeneralScheme.SignatureCore vp prims.core)
    (Q : MultiUser.QCorrForger W (internalAlg vp prims optRand pkSeedDist) n) :
    MultiUser.qCorrAdvantage Q +
        ∑ i ∈ Finset.range n, qLinIdealSuf (MultiUser.qReduceC i fallback Q) ≤
      ∑ i ∈ Finset.range n, qLinRealSuf (MultiUser.qReduceC i fallback Q) :=
  calc MultiUser.qCorrAdvantage Q +
        ∑ i ∈ Finset.range n, qLinIdealSuf (MultiUser.qReduceC i fallback Q)
      ≤ ∑ i ∈ Finset.range n, qStrongUnforgeableAdvantage (MultiUser.qReduceC i fallback Q) +
          ∑ i ∈ Finset.range n, qLinIdealSuf (MultiUser.qReduceC i fallback Q) :=
        add_le_add_left (MultiUser.mu_corr_suf_le_sum_quantum fallback Q) _
    _ = ∑ i ∈ Finset.range n, (qStrongUnforgeableAdvantage (MultiUser.qReduceC i fallback Q) +
          qLinIdealSuf (MultiUser.qReduceC i fallback Q)) := Finset.sum_add_distrib.symm
    _ ≤ _ := Finset.sum_le_sum fun _ _ => slhdsa_suf_cma_final_linear_quantum_all hS _

end Reduction

#print axioms Reduction.MultiUser.mu_corr_suf_le_sum_quantum
#print axioms Reduction.slhdsa_suf_mu_corr_quantum
#print axioms Reduction.slhdsa_suf_mu_corr_linear_quantum
