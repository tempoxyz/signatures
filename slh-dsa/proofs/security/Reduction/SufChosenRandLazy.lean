import Reduction.SufChosenRandResources
import Reduction.Lazy.ItsrLazy
import Reduction.Lazy.SufMsgLazy

/-!
# Caller-chosen `opt_rand`: the lazy `PRF_msg` and ITSR adversaries

`bPrfMsgC B` and `bItsrC B` (`Reduction/SufChosenRand.lean`, `Reduction/SufChosenRandG2.lean`)
sample the eager `2 ^ 256`-cell secret table.  This file gives the lazy versions, built as
`Lazy.bPrfMsgWL` and `Lazy.bItsrL` are for standard forgers: an *open program* (secret reads
and hash evaluations are oracle queries) run against an association-list cache that draws a
fresh uniform value on each miss.

* `bPrfMsgCL B := lazyRun _ (msgOpenC B)`; `prfAdvantage_bPrfMsgCL`: the same `PRF_msg`
  advantage as `bPrfMsgC B` (both worlds have the same output law);
* `bItsrCL B` with `main := lazyRun _ (itsrOpenC B)`; `itsrAdvantage_bItsrCL`: the same ITSR
  advantage as `bItsrC B` (the same law of candidate and targets).

The proofs are those of `Reduction/Lazy/SufMsgLazy.lean` and `Reduction/Lazy/ItsrLazy.lean`:
interpreting the open program by a table gives the eager body (`msgOpenC_tbl`,
`itsrOpenC_tbl`), and `evalDist_lazyRun_eq_table` turns the cache into a uniform table.  The
only new ingredient is the harness: the forger's query `(M, addrnd)` is answered at its own
`addrnd` (`runForgerRet_tbl`, `runForgerLogC_tbl`).

**Resources** (as `bPrfMsgWL_*`, `bItsrL_*`): for a forger with at most `qs` signing queries,
at most `qs` game queries, at most `2^h'·len + qs·signReads vp` fresh draws and at most
`keygenHashes vp + qs·signHashes vp` hash evaluations (`bPrfMsgCL_queryBound`,
`bPrfMsgCL_draws`, `bPrfMsgCL_hashes`, `bItsrCL_queryBound`, `bItsrCL_draws`, `bItsrCL_hashes`).
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal

namespace Reduction

namespace ChosenRand

open Lazy

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
variable {pkSeedDist : ProbComp prims.PkSeed}

/-! ## The harness under a table -/

/-- Interpreting the secret oracle of the open `runForgerRet` harness by a table. -/
theorem runForgerRet_tbl {ι : Type} {gspec : OracleSpec ι} (B : CForger vp prims)
    (g : SecretTable vp prims) (pk : PublicKeyCore prims.core)
    (signO : CQuery prims → OracleComp (OSpec prims gspec)
      (GeneralScheme.SignatureCore vp prims.core))
    (signC : CQuery prims → OracleComp (unifSpec + gspec)
      (GeneralScheme.SignatureCore vp prims.core))
    (hsign : ∀ q, simulateQ (tblImpl (PublicHash.impl prims) g) (signO q) = signC q) :
    simulateQ (tblImpl (PublicHash.impl prims) g) (runForgerRet B pk signO) =
      runForgerRet B pk signC := by
  unfold runForgerRet
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  congr 2
  ext t : 1
  cases t with
  | inl n =>
    refine StateT.ext fun s => ?_
    simp [QueryImpl.mapStateTBase]
    exact simulateQ_tblImpl_liftM (PublicHash.impl prims) g (liftM (unifSpec.query n))
  | inr q =>
    refine StateT.ext fun s => ?_
    simp [QueryImpl.mapStateTBase, retOracle, hsign]

/-- Interpreting the secret oracle of the open `runForgerLogC` harness by a table. -/
theorem runForgerLogC_tbl {ι : Type} {gspec : OracleSpec ι} (B : CForger vp prims)
    (g : SecretTable vp prims) (pk : PublicKeyCore prims.core)
    (randO : G2Log prims → List Byte → prims.Y → OracleComp (OSpec prims gspec) prims.Y)
    (signO : List Byte → prims.Y → OracleComp (OSpec prims gspec)
      (GeneralScheme.SignatureCore vp prims.core))
    (randC : G2Log prims → List Byte → prims.Y → OracleComp (unifSpec + gspec) prims.Y)
    (signC : List Byte → prims.Y → OracleComp (unifSpec + gspec)
      (GeneralScheme.SignatureCore vp prims.core))
    (hrand : ∀ log m a, simulateQ (tblImpl (PublicHash.impl prims) g) (randO log m a) =
      randC log m a)
    (hsign : ∀ m R, simulateQ (tblImpl (PublicHash.impl prims) g) (signO m R) = signC m R) :
    simulateQ (tblImpl (PublicHash.impl prims) g) (runForgerLogC B pk randO signO) =
      runForgerLogC B pk randC signC := by
  unfold runForgerLogC
  rw [QueryImpl.simulateQ_mapStateTBase_run]
  congr 2
  ext t : 1
  cases t with
  | inl n =>
    refine StateT.ext fun s => ?_
    simp [QueryImpl.mapStateTBase]
    exact simulateQ_tblImpl_liftM (PublicHash.impl prims) g (liftM (unifSpec.query n))
  | inr q =>
    refine StateT.ext fun s => ?_
    simp [QueryImpl.mapStateTBase, chosenOf, logSignOracle, hrand, hsign]

/-! ## The lazy `PRF_msg` distinguisher -/

/-- The signing procedure of the open chosen-`addrnd` `PRF_msg` distinguisher: one game query
at `(addrnd, M)` with the forger's own `addrnd`, then open signing. -/
def msgSignOC (pk : PublicKeyCore prims.core) (q : CQuery prims) :
    OracleComp (OSpec prims (msgG prims)) (GeneralScheme.SignatureCore vp prims.core) := do
  let R ← gameQ prims (msgG prims) (q.2, q.1)
  Lazy.openSign prims (msgG prims) q.1 pk.pkSeed pk.pkRoot R

variable (pkSeedDist) in
/-- The open program of the chosen-`addrnd` `PRF_msg` distinguisher. -/
noncomputable def msgOpenC (B : CForger vp prims) : OracleComp (OSpec prims (msgG prims)) Bool := do
  let pkSeed ← (liftM pkSeedDist : OracleComp (OSpec prims (msgG prims)) prims.PkSeed)
  let root ← openKeygen prims (msgG prims) pkSeed
  let z ← runForgerRet B ⟨pkSeed, root⟩ (msgSignOC ⟨pkSeed, root⟩)
  return sufC ⟨pkSeed, root⟩ z.1 z.2

variable (pkSeedDist) in
/-- **The lazy chosen-`addrnd` `PRF_msg` distinguisher**: `msgOpenC B` with the secret oracle
answered from an association-list cache, a fresh uniform value being drawn on each miss. -/
noncomputable def bPrfMsgCL (B : CForger vp prims) : MsgPrfAdv prims :=
  lazyRun (PublicHash.impl prims) (msgOpenC pkSeedDist B)

/-- What `bPrfMsgC B` does after sampling the seed and the table. -/
noncomputable def msgBodyC (B : CForger vp prims) (tbl : SecretTable vp prims)
    (pkSeed : prims.PkSeed) :
    OracleComp (PRFScheme.PRFOracleSpec (prims.Y × List Byte) prims.Y) Bool := do
  let z ← runForgerRet B (idealPk vp prims tbl pkSeed)
    (msgSignC (idealPk vp prims tbl pkSeed) tbl)
  return sufC (idealPk vp prims tbl pkSeed) z.1 z.2

theorem bPrfMsgC_eq (B : CForger vp prims) :
    bPrfMsgC pkSeedDist B = (liftM pkSeedDist :
      OracleComp (PRFScheme.PRFOracleSpec (prims.Y × List Byte) prims.Y) prims.PkSeed) >>=
        fun pkSeed => (liftM (sampleTable vp prims) :
          OracleComp (PRFScheme.PRFOracleSpec (prims.Y × List Byte) prims.Y) _) >>=
        fun tbl => msgBodyC B tbl pkSeed := rfl

theorem msgOpenC_tbl (B : CForger vp prims) (g : SecretTable vp prims) :
    simulateQ (tblImpl (PublicHash.impl prims) g) (msgOpenC pkSeedDist B) =
      (liftM pkSeedDist :
        OracleComp (PRFScheme.PRFOracleSpec (prims.Y × List Byte) prims.Y) prims.PkSeed) >>=
        fun pkSeed => msgBodyC B g pkSeed := by
  unfold msgOpenC
  simp only [simulateQ_bind, simulateQ_pure]
  rw [simulateQ_tblImpl_liftM]
  refine bind_congr fun pkSeed => ?_
  rw [openKeygen_tbl, pure_bind]
  rw [runForgerRet_tbl B g ⟨pkSeed, idealRoot vp prims g pkSeed⟩ _ _ (fun q => ?_)]
  · rfl
  · unfold msgSignOC
    simp only [simulateQ_bind]
    rw [simulateQ_tblImpl_gameQ]
    refine bind_congr fun R => ?_
    exact Lazy.openSign_tbl g q.1 ⟨pkSeed, idealRoot vp prims g pkSeed⟩ R

/-- Real world: the lazy and the eager distinguisher have the same output law. -/
theorem evalDist_prfReal_bPrfMsgCL (B : CForger vp prims) :
    𝒟[(msgPrf vp prims).prfRealExperiment (bPrfMsgCL pkSeedDist B)] =
      𝒟[(msgPrf vp prims).prfRealExperiment (bPrfMsgC pkSeedDist B)] := by
  unfold PRFScheme.prfRealExperiment
  refine evalDist_bind_congr_of_support _ _ _ fun k _ => ?_
  have hlift : ∀ {β : Type} (ob : ProbComp β),
      simulateQ ((msgPrf vp prims).prfRealQueryImpl k)
        (liftM ob :
          OracleComp (PRFScheme.PRFOracleSpec (prims.Y × List Byte) prims.Y) β) = ob :=
    fun ob => PRFScheme.simulateQ_prfRealQueryImpl_liftComp _ k ob
  unfold bPrfMsgCL
  rw [evalDist_lazyRun_eq_table' (PublicHash.impl prims) ((msgPrf vp prims).prfRealQueryImpl k)
    (hlift _) (msgOpenC pkSeedDist B)]
  simp only [msgOpenC_tbl, bPrfMsgC_eq, simulateQ_bind, hlift]
  exact OracleComp.evalDist_bind_bind_swap _ _ _

/-- Ideal world: the lazy and the eager distinguisher have the same output law. -/
theorem evalDist_prfIdeal_bPrfMsgCL (B : CForger vp prims) :
    𝒟[PRFScheme.prfIdealExperiment (bPrfMsgCL pkSeedDist B)] =
      𝒟[PRFScheme.prfIdealExperiment (bPrfMsgC pkSeedDist B)] := by
  unfold PRFScheme.prfIdealExperiment
  have hl : ∀ {β : Type} (ob : ProbComp β)
      (c : ((prims.Y × List Byte) →ₒ prims.Y).QueryCache),
      (simulateQ (PRFScheme.prfIdealQueryImpl (D := prims.Y × List Byte) (R := prims.Y))
        (liftM ob :
          OracleComp (PRFScheme.PRFOracleSpec (prims.Y × List Byte) prims.Y) β)).run c =
        (·, c) <$> ob :=
    fun ob c => OracleSpec.simulateQ_romImpl_liftM_run ob c
  unfold bPrfMsgCL
  rw [evalDist_lazyRun_eq_table_run' (PublicHash.impl prims)
    (PRFScheme.prfIdealQueryImpl (D := prims.Y × List Byte) (R := prims.Y))
    (fun s => hl _ s) (msgOpenC pkSeedDist B)]
  simp only [msgOpenC_tbl, bPrfMsgC_eq, simulateQ_bind, StateT.run'_eq, StateT.run_bind, hl,
    bind_map_left, map_bind]
  exact OracleComp.evalDist_bind_bind_swap _ _ _

/-- **Same `PRF_msg` advantage as the eager `bPrfMsgC B`.** -/
theorem prfAdvantage_bPrfMsgCL (B : CForger vp prims) :
    (msgPrf vp prims).prfAdvantage (bPrfMsgCL pkSeedDist B) =
      (msgPrf vp prims).prfAdvantage (bPrfMsgC pkSeedDist B) := by
  unfold PRFScheme.prfAdvantage
  rw [evalDist_prfReal_bPrfMsgCL, evalDist_prfIdeal_bPrfMsgCL]

/-! ## The lazy ITSR adversary -/

variable (pkSeedDist) in
/-- The open program of the chosen-`addrnd` ITSR adversary. -/
def itsrOpenC (B : CForger vp prims) :
    OracleComp (OSpec prims (itsrG prims)) (prims.Y × ItsrIn prims) := do
  let pkSeed ← (liftM pkSeedDist : OracleComp (OSpec prims (itsrG prims)) prims.PkSeed)
  let root ← openKeygen prims (itsrG prims) pkSeed
  let z ← runForgerLogC B ⟨pkSeed, root⟩ (itsrRandomizerO pkSeed root)
    (fun m R => Lazy.openSign prims (itsrG prims) m pkSeed root R)
  return (z.1.2.randomness, (pkSeed, root, z.1.1))

variable (pkSeedDist) in
/-- **The lazy chosen-`addrnd` ITSR adversary**: `itsrOpenC B` with the secret oracle answered
from an association-list cache, a fresh uniform value being drawn on each miss. -/
noncomputable def bItsrCL (B : CForger vp prims) :
    KeyedHash.ITSRAdversary (itsrProblem vp prims) where
  main := lazyRun (PublicHash.impl prims) (itsrOpenC pkSeedDist B)

/-- What `bItsrC B` does after sampling the seed and the table. -/
noncomputable def itsrBodyC (B : CForger vp prims) (tbl : SecretTable vp prims)
    (pkSeed : prims.PkSeed) : OracleComp (itsrSpec prims) (prims.Y × ItsrIn prims) := do
  let z ← runForgerLogC B (idealPk vp prims tbl pkSeed)
    (itsrRandomizer pkSeed (idealPk vp prims tbl pkSeed).pkRoot)
    (fun m R => pure (idealSign vp prims tbl m (idealPk vp prims tbl pkSeed) R))
  return (z.1.2.randomness, (pkSeed, (idealPk vp prims tbl pkSeed).pkRoot, z.1.1))

theorem bItsrC_main_eq (B : CForger vp prims) :
    (bItsrC pkSeedDist B).main = (liftM pkSeedDist : OracleComp (itsrSpec prims) prims.PkSeed) >>=
      fun pkSeed => (liftM (sampleTable vp prims) : OracleComp (itsrSpec prims) _) >>=
        fun tbl => itsrBodyC B tbl pkSeed := rfl

theorem itsrOpenC_tbl (B : CForger vp prims) (g : SecretTable vp prims) :
    simulateQ (tblImpl (PublicHash.impl prims) g) (itsrOpenC pkSeedDist B) =
      (liftM pkSeedDist : OracleComp (itsrSpec prims) prims.PkSeed) >>=
        fun pkSeed => itsrBodyC B g pkSeed := by
  unfold itsrOpenC
  simp only [simulateQ_bind, simulateQ_pure]
  rw [simulateQ_tblImpl_liftM]
  refine bind_congr fun pkSeed => ?_
  rw [openKeygen_tbl, pure_bind]
  rw [runForgerLogC_tbl B g ⟨pkSeed, idealRoot vp prims g pkSeed⟩ _ _
    (itsrRandomizer pkSeed (idealRoot vp prims g pkSeed))
    (fun m R => pure (idealSign vp prims g m ⟨pkSeed, idealRoot vp prims g pkSeed⟩ R))
    (fun log m a => ?_) (fun m R => ?_)]
  · rfl
  · unfold itsrRandomizerO itsrRandomizer
    rcases hf : log.find? (fun e => decide (e.1 = m ∧ e.2.1 = a)) with _ | e
    · simp only [hf]
      exact simulateQ_tblImpl_gameQ g _
    · simp only [hf, simulateQ_pure]
  · exact Lazy.openSign_tbl g m ⟨pkSeed, idealRoot vp prims g pkSeed⟩ R

/-- The lazy and the eager ITSR adversary induce the same law of (candidate, targets). -/
theorem evalDist_bItsrCL_run (B : CForger vp prims)
    [MeasurableSpace ((prims.Y × ItsrIn prims) ×
      KeyedHash.ITSRTranscript prims.Y (ItsrIn prims))] :
    𝒟[(bItsrCL pkSeedDist B).run] = 𝒟[(bItsrC pkSeedDist B).run] := by
  unfold KeyedHash.ITSRAdversary.run
  change 𝒟[(simulateQ (KeyedHash.ITSROracles (itsrProblem vp prims))
    (lazyRun (PublicHash.impl prims) (itsrOpenC pkSeedDist B))).run []] = _
  rw [evalDist_lazyRun_eq_table (PublicHash.impl prims)
    (KeyedHash.ITSROracles (itsrProblem vp prims))
    (fun s => simulateQ_itsr_liftM_run _ s) (itsrOpenC pkSeedDist B)]
  simp only [itsrOpenC_tbl, bItsrC_main_eq, simulateQ_bind, StateT.run_bind,
    simulateQ_itsr_liftM_run, bind_map_left]
  exact OracleComp.evalDist_bind_bind_swap _ _ _

/-- **Same ITSR advantage as the eager `bItsrC B`.** -/
theorem itsrAdvantage_bItsrCL (B : CForger vp prims) :
    KeyedHash.ITSRAdvantage (bItsrCL pkSeedDist B) =
      KeyedHash.ITSRAdvantage (bItsrC pkSeedDist B) := by
  rw [KeyedHash.ITSRAdvantage_eq_evalDist_experiment,
    KeyedHash.ITSRAdvantage_eq_evalDist_experiment]
  let _ : MeasurableSpace ((prims.Y × ItsrIn prims) ×
      KeyedHash.ITSRTranscript prims.Y (ItsrIn prims)) := ⊤
  have hE : ∀ B' : KeyedHash.ITSRAdversary (itsrProblem vp prims),
      KeyedHash.ITSRExperiment B' =
        (fun z : (prims.Y × ItsrIn prims) × KeyedHash.ITSRTranscript prims.Y (ItsrIn prims) =>
          decide ((itsrProblem vp prims).Wins z.2 z.1)) <$> B'.run := by
    intro B'
    simp [KeyedHash.ITSRExperiment, map_eq_bind_pure_comp]
  rw [hE, hE, evalDist_map _ measurable_from_top, evalDist_map _ measurable_from_top,
    evalDist_bItsrCL_run]

/-! ## Resources -/

/-- Queries of kind `K` of the open `PRF_msg` program, for a forger with at most `qs` signing
queries. -/
theorem msgOpenC_kindBound (B : CForger vp prims) (K : Kind) (hK : K ≠ .unif)
    (qs : ℕ) (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs) :
    IsQueryBoundP (msgOpenC pkSeedDist B) (fun t => kind t = K)
      (keygenB vp (ind K .sec) (ind K .hash) +
        qs * (ind K .game + signB vp (ind K .sec) (ind K .hash))) := by
  have hrun : ∀ pk : PublicKeyCore prims.core,
      IsQueryBoundP (runForgerRet B pk (msgSignOC pk)) (fun t => kind t = K)
        (qs * (ind K .game + signB vp (ind K .sec) (ind K .hash))) := by
    intro pk
    unfold runForgerRet
    refine IsQueryBoundP.simulateQ_run_of_step_le (hB _) (fun t ht s => ?_) (fun t ht s => ?_) []
    · cases t with
      | inl n => simp at ht
      | inr q =>
        have hstep := qb_bind (fun t => kind t = K)
          (gameQ_kindBound (prims := prims) (gspec := msgG prims) K (q.2, q.1)) fun R =>
            qb_bind (fun t => kind t = K) (m := 0)
              (openSign_kindBound (gspec := msgG prims) K q.1 pk.pkSeed pk.pkRoot R)
              fun sig => isQueryBoundP_pure _ (sig, s ++ [(q.1, sig)]) _
        simpa [retOracle, msgSignOC] using hstep
    · cases t with
      | inl n =>
        simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, StateT.run_monadLift]
        have h0 := qb_bind (fun t => kind t = K) (m := 0)
          (liftM_kindBound (gspec := msgG prims) (D := SecIdx) (V := prims.Y)
            (hspec := publicHashSpec prims.core) K hK
            (liftM (unifSpec.query n) : ProbComp _)) fun x => isQueryBoundP_pure _ (x, s) _
        exact h0
      | inr q => simp at ht
  unfold msgOpenC
  exact (qb_bind _ (liftM_kindBound K hK pkSeedDist) fun pkSeed =>
    qb_bind _ (openKeygen_kindBound K pkSeed) fun root =>
      qb_bind _ (m := 0) (hrun _) fun z => isQueryBoundP_pure _ _ _).mono (by omega)

/-- `bPrfMsgCL B` is the interpretation of the resource-explicit program
`lazyRes (msgOpenC B)` (fresh draw ↦ `$ᵗ prims.Y`, hash query ↦ evaluation). -/
theorem bPrfMsgCL_eq (B : CForger vp prims) :
    bPrfMsgCL pkSeedDist B =
      simulateQ (interp (PublicHash.impl prims)) (lazyRes (msgOpenC pkSeedDist B)) := rfl

/-- (i) One `PRF_msg` query per signing query. -/
theorem bPrfMsgCL_queryBound (B : CForger vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs) :
    IsQueryBoundP (bPrfMsgCL pkSeedDist B) (fun i => i.isRight = true) qs :=
  lazyRun_gameBound _ _ qs ((msgOpenC_kindBound B .game (by decide) qs hB).mono
    (by simp [ind, keygenB_game, signB_game]))

/-- (ii) Fresh uniform draws (= cache entries): at most `2^h'·len + qs·signReads`. -/
theorem bPrfMsgCL_draws (B : CForger vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs) :
    IsQueryBoundP (lazyRes (msgOpenC pkSeedDist B)) (fun t => kind t = .sec)
      (2 ^ vp.params.hp * vp.params.len + qs * signReads vp) :=
  lazyRes_bound_draws _ _ ((msgOpenC_kindBound B .sec (by decide) qs hB).mono
    (Nat.add_le_add keygenB_sec (Nat.mul_le_mul_left _ (by
      simpa [ind] using signB_sec (vp := vp)))))

/-- (iii) Hash evaluations: at most `keygenHashes + qs·signHashes`. -/
theorem bPrfMsgCL_hashes (B : CForger vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs) :
    IsQueryBoundP (lazyRes (msgOpenC pkSeedDist B)) (fun t => kind t = .hash)
      (keygenHashes vp + qs * signHashes vp) :=
  lazyRes_bound_hash _ _ ((msgOpenC_kindBound B .hash (by decide) qs hB).mono
    (Nat.add_le_add keygenB_hash (Nat.mul_le_mul_left _ (by
      simpa [ind] using signB_hash (vp := vp)))))

/-- Queries of kind `K` of the open ITSR program, for a forger with at most `qs` signing
queries. -/
theorem itsrOpenC_kindBound (B : CForger vp prims) (K : Kind) (hK : K ≠ .unif)
    (qs : ℕ) (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs) :
    IsQueryBoundP (itsrOpenC pkSeedDist B) (fun t => kind t = K)
      (keygenB vp (ind K .sec) (ind K .hash) +
        qs * (ind K .game + signB vp (ind K .sec) (ind K .hash))) := by
  have hrun : ∀ (pkSeed : prims.PkSeed) (root : prims.Y),
      IsQueryBoundP (runForgerLogC B ⟨pkSeed, root⟩ (itsrRandomizerO pkSeed root)
          (fun m R => Lazy.openSign prims (itsrG prims) m pkSeed root R)) (fun t => kind t = K)
        (qs * (ind K .game + signB vp (ind K .sec) (ind K .hash))) := by
    intro pkSeed root
    unfold runForgerLogC
    refine IsQueryBoundP.simulateQ_run_of_step_le (hB _) (fun t ht s => ?_) (fun t ht s => ?_) []
    · cases t with
      | inl n => simp at ht
      | inr q =>
        have hstep := qb_bind (fun t => kind t = K)
          (liftM_kindBound (gspec := itsrG prims) (D := SecIdx) (V := prims.Y)
            (hspec := publicHashSpec prims.core) K hK (pure q.2 : ProbComp prims.Y)) fun addrnd =>
          qb_bind (fun t => kind t = K)
            (itsrRandomizerO_kindBound K pkSeed root s q.1 addrnd) fun R =>
            qb_bind (fun t => kind t = K) (m := 0)
              (openSign_kindBound (gspec := itsrG prims) K q.1 pkSeed root R)
              fun sig => isQueryBoundP_pure _ (sig, s ++ [(q.1, addrnd, R)]) _
        simpa [chosenOf, logSignOracle] using hstep
    · cases t with
      | inl n =>
        simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, StateT.run_monadLift]
        have h0 := qb_bind (fun t => kind t = K) (m := 0)
          (liftM_kindBound (gspec := itsrG prims) (D := SecIdx) (V := prims.Y)
            (hspec := publicHashSpec prims.core) K hK
            (liftM (unifSpec.query n) : ProbComp _)) fun x => isQueryBoundP_pure _ (x, s) _
        exact h0
      | inr q => simp at ht
  unfold itsrOpenC
  exact (qb_bind _ (liftM_kindBound K hK pkSeedDist) fun pkSeed =>
    qb_bind _ (openKeygen_kindBound K pkSeed) fun root =>
      qb_bind _ (m := 0) (hrun _ _) fun z => isQueryBoundP_pure _ _ _).mono (by omega)

/-- `(bItsrCL B).main` is the interpretation of the resource-explicit program
`lazyRes (itsrOpenC B)`. -/
theorem bItsrCL_main_eq (B : CForger vp prims) :
    (bItsrCL pkSeedDist B).main =
      simulateQ (interp (PublicHash.impl prims)) (lazyRes (itsrOpenC pkSeedDist B)) := rfl

/-- (i) At most one ITSR target per signing query. -/
theorem bItsrCL_queryBound (B : CForger vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs) :
    IsQueryBoundP (bItsrCL pkSeedDist B).main (fun i => i.isRight = true) qs :=
  lazyRun_gameBound _ _ qs ((itsrOpenC_kindBound B .game (by decide) qs hB).mono
    (by simp [ind, keygenB_game, signB_game]))

/-- (ii) Fresh uniform draws (= cache entries): at most `2^h'·len + qs·signReads`. -/
theorem bItsrCL_draws (B : CForger vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs) :
    IsQueryBoundP (lazyRes (itsrOpenC pkSeedDist B)) (fun t => kind t = .sec)
      (2 ^ vp.params.hp * vp.params.len + qs * signReads vp) :=
  lazyRes_bound_draws _ _ ((itsrOpenC_kindBound B .sec (by decide) qs hB).mono
    (Nat.add_le_add keygenB_sec (Nat.mul_le_mul_left _ (by
      simpa [ind] using signB_sec (vp := vp)))))

/-- (iii) Hash evaluations: at most `keygenHashes + qs·signHashes`. -/
theorem bItsrCL_hashes (B : CForger vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs) :
    IsQueryBoundP (lazyRes (itsrOpenC pkSeedDist B)) (fun t => kind t = .hash)
      (keygenHashes vp + qs * signHashes vp) :=
  lazyRes_bound_hash _ _ ((itsrOpenC_kindBound B .hash (by decide) qs hB).mono
    (Nat.add_le_add keygenB_hash (Nat.mul_le_mul_left _ (by
      simpa [ind] using signB_hash (vp := vp)))))

end ChosenRand

end Reduction

