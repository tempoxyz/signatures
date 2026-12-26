import Reduction.Suf

/-!
# Caller-chosen `opt_rand`: game `G2'` and its bound

The SUF-CMA theorems of `Reduction.Suf` let the signer draw `opt_rand` (FIPS 205's `addrnd`)
from a fixed distribution `optRand`.  Here the forger supplies it: a signing query is a pair
`(M, addrnd)` (`CForger`, oracle `CQuery prims →ₒ σ`).  This file sets up game `G2'` (secrets
from a uniform table, `R` a lazily sampled random function of `(M, addrnd)`) for such a forger
and bounds a strong forgery in it by the six post-hop terms of `Reduction.Suf`, with reduction
adversaries built from the chosen-`addrnd` forger (`g2SufC_le`).

**How the existing proofs are reused.**  Every handler in this file answers the query
`(M, addrnd)` with the *existing* handler for the query `M` at the point-mass source
`optRand := fun _ => pure addrnd` (`chosenOf`).  The per-query simulation lemmas of the four
branches (`sim_step`, `g_step_covered`, `op_sim_step`) are stated for every `optRand`, so each
chosen-`addrnd` step lemma is one instance of an existing one; only the inductions over the
forger's program and the glue around them are restated.  The case analysis of a strong forgery
(`sufWin_cases`, `freshWin_cases`, `sameWin_cases`) is a statement about a transcript, so it is
used unchanged.  The transcript of `G2'` has the same type `G2Log` as that of `G2`: one entry
`(M, addrnd, R)` per query, with `R` reused exactly when `(M, addrnd)` repeats.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal

namespace Reduction

namespace ChosenRand

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
variable {pkSeedDist : ProbComp prims.PkSeed}

/-! ## Forgers that choose `opt_rand` -/

/-- A signing query with caller-chosen randomness: `(M, addrnd)`. -/
abbrev CQuery (prims : Primitives vp.params) : Type := List Byte × prims.Y

/-- The signing oracle interface of a chosen-`addrnd` forger. -/
abbrev cSignSpec (vp : ValidatedParams) (prims : Primitives vp.params) :
    OracleSpec (CQuery prims) :=
  CQuery prims →ₒ GeneralScheme.SignatureCore vp prims.core

/-- The full oracle interface of a chosen-`addrnd` forger: uniform sampling and signing. -/
abbrev cSpec (vp : ValidatedParams) (prims : Primitives vp.params) :=
  unifSpec + cSignSpec vp prims

/-- A strong forger that picks `opt_rand` on every signing query: given the public key, it
asks for signatures on pairs `(M, addrnd)` and outputs a candidate `(M*, σ*)`. -/
structure CForger (vp : ValidatedParams) (prims : Primitives vp.params) where
  /-- The forger's program. -/
  main : PublicKeyCore prims.core →
    OracleComp (cSpec vp prims) (List Byte × GeneralScheme.SignatureCore vp prims.core)

/-- Answer the query `(M, addrnd)` by a standard signing handler for `M` whose `opt_rand` source
is the point mass at `addrnd`. -/
def chosenOf {m : Type → Type}
    (O : (PublicKeyCore prims.core → ProbComp prims.Y) →
      QueryImpl (List Byte →ₒ GeneralScheme.SignatureCore vp prims.core) m) :
    QueryImpl (cSignSpec vp prims) m where
  toFun q := O (fun _ => pure q.2) q.1

/-- A fixed signature (every node `y`); output of the placeholder forger below. -/
def dummySig (y : prims.Y) : GeneralScheme.SignatureCore vp prims.core :=
  ⟨y, Vector.replicate _ ⟨y, Vector.replicate _ y⟩,
    Vector.replicate _ ⟨Vector.replicate _ y, Vector.replicate _ y⟩⟩

/-- A standard forger that outputs a fixed pair.  Used only to name the forger-independent
first phases of `bTcr` and `bWots` (`bTcrC`, `bWotsC` replace the second phase). -/
def dummyForger : Forger vp prims (fun _ => pure default) pkSeedDist :=
  ⟨fun _ => pure ([], dummySig default)⟩

/-! ## Game `G2'` -/

/-- The signing handler of `G2'`: the `G2` handler at the query's own `addrnd`. -/
noncomputable abbrev g2ImplC (pk : PublicKeyCore prims.core)
    (signR : List Byte → prims.Y → GeneralScheme.SignatureCore vp prims.core) :
    QueryImpl (cSpec vp prims) (StateT (G2Log prims) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (G2Log prims) ProbComp) +
    chosenOf (fun o => g2SignOracle o pk signR)

/-- Run a chosen-`addrnd` forger against the `G2'` handler at the signer `signR`. -/
noncomputable def g2RunWithC (B : CForger vp prims) (pk : PublicKeyCore prims.core)
    (signR : List Byte → prims.Y → GeneralScheme.SignatureCore vp prims.core) :
    ProbComp (G2Out vp prims) :=
  (simulateQ (g2ImplC pk signR) (B.main pk)).run []

/-- Run a chosen-`addrnd` forger against the `G2'` handler of the table `tbl`. -/
noncomputable def g2RunC (B : CForger vp prims) (tbl : SecretTable vp prims)
    (pk : PublicKeyCore prims.core) : ProbComp (G2Out vp prims) :=
  g2RunWithC B pk fun m R => idealSign vp prims tbl m pk R

variable (pkSeedDist) in
/-- Game `G2'` with final check `win`. -/
noncomputable def g2WithC (B : CForger vp prims)
    (win : prims.PkSeed → SecretTable vp prims → G2Out vp prims → Bool) : ProbComp Bool :=
  pkSeedDist >>= fun pkSeed => sampleTable vp prims >>= fun tbl =>
    g2RunC B tbl (idealPk vp prims tbl pkSeed) >>= fun z => pure (win pkSeed tbl z)

theorem g2WithC_mono (B : CForger vp prims)
    (p q : prims.PkSeed → SecretTable vp prims → G2Out vp prims → Bool)
    (h : ∀ pkSeed tbl z, p pkSeed tbl z = true → q pkSeed tbl z = true) :
    prTrue (g2WithC pkSeedDist B p) ≤ prTrue (g2WithC pkSeedDist B q) :=
  prTrue_bind_mono _ _ _ fun pkSeed _ => prTrue_bind_mono _ _ _ fun tbl _ =>
    prTrue_bind_pure_mono _ _ _ fun z _ => h pkSeed tbl z

theorem g2WithC_le_add (B : CForger vp prims)
    (p q r : prims.PkSeed → SecretTable vp prims → G2Out vp prims → Bool)
    (h : ∀ pkSeed tbl z, p pkSeed tbl z = true → q pkSeed tbl z = true ∨ r pkSeed tbl z = true) :
    prTrue (g2WithC pkSeedDist B p) ≤
      prTrue (g2WithC pkSeedDist B q) + prTrue (g2WithC pkSeedDist B r) :=
  prTrue_bind_le_add _ _ _ _ fun pkSeed _ => prTrue_bind_le_add _ _ _ _ fun tbl _ =>
    prTrue_bind_pure_le_add _ _ _ _ fun z _ => h pkSeed tbl z

variable (pkSeedDist) in
/-- The joint sample space of `G2'`: seed, table, forgery and transcript. -/
noncomputable def g2JointC (B : CForger vp prims) :
    ProbComp (prims.PkSeed × SecretTable vp prims × G2Out vp prims) := do
  let pkSeed ← pkSeedDist
  let tbl ← sampleTable vp prims
  let z ← g2RunC B tbl (idealPk vp prims tbl pkSeed)
  return (pkSeed, tbl, z)

/-! ## Harness: a chosen-`addrnd` forger inside a reduction -/

/-- `runForgerLog` for a chosen-`addrnd` forger: the reduction's randomizer and signer, the
transcript entry `(M, addrnd, R)` recorded with the forger's own `addrnd`. -/
def runForgerLogC {ι : Type} {spec : OracleSpec ι} (B : CForger vp prims)
    (pk : PublicKeyCore prims.core)
    (randomizer : G2Log prims → List Byte → prims.Y → OracleComp (unifSpec + spec) prims.Y)
    (signR : List Byte → prims.Y →
      OracleComp (unifSpec + spec) (GeneralScheme.SignatureCore vp prims.core)) :
    OracleComp (unifSpec + spec) (G2Out vp prims) :=
  (simulateQ
    ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + spec))).liftTarget
        (StateT (G2Log prims) (OracleComp (unifSpec + spec))) +
      chosenOf (fun o => logSignOracle o pk randomizer signR)) (B.main pk)).run []

/-! ## ITSR branch -/

variable (pkSeedDist) in
/-- The ITSR adversary built from a chosen-`addrnd` forger (`bItsr` with `runForgerLogC`). -/
noncomputable def bItsrC (B : CForger vp prims) :
    KeyedHash.ITSRAdversary (itsrProblem vp prims) where
  main := do
    let pkSeed ← (monadLift pkSeedDist : OracleComp (itsrSpec prims) prims.PkSeed)
    let tbl ← (monadLift (sampleTable vp prims) :
      OracleComp (itsrSpec prims) (SecretTable vp prims))
    let pk := idealPk vp prims tbl pkSeed
    let z ← runForgerLogC B pk (itsrRandomizer pkSeed pk.pkRoot)
      (fun m R => pure (idealSign vp prims tbl m pk R))
    return (z.1.2.randomness, (pkSeed, pk.pkRoot, z.1.1))

section SimItsr

variable (pkSeed : prims.PkSeed) (root : prims.Y) (pk : PublicKeyCore prims.core)
  (signR : List Byte → prims.Y → GeneralScheme.SignatureCore vp prims.core)

/-- The handler `bItsrC` runs the forger against. -/
noncomputable abbrev implBC :
    QueryImpl (cSpec vp prims) (StateT (G2Log prims) (OracleComp (itsrSpec prims))) :=
  (QueryImpl.ofLift unifSpec (OracleComp (itsrSpec prims))).liftTarget
      (StateT (G2Log prims) (OracleComp (itsrSpec prims))) +
    chosenOf (fun o => logSignOracle o pk (itsrRandomizer pkSeed root) (fun m R => pure (signR m R)))

theorem simC_step (t : ℕ ⊕ CQuery prims) (log : G2Log prims) :
    (simulateQ (KeyedHash.ITSROracles (itsrProblem vp prims))
        ((implBC pkSeed root pk signR t).run log)).run (targetsOf pkSeed root log) =
      (fun z => (z, targetsOf pkSeed root z.2)) <$> (g2ImplC pk signR t).run log := by
  rcases t with n | q
  · exact sim_step (optRand := fun _ => pure default) pkSeed root pk signR (Sum.inl n) log
  · exact sim_step (optRand := fun _ => pure q.2) pkSeed root pk signR (Sum.inr q.1) log

theorem simC_run {α : Type} (oa : OracleComp (cSpec vp prims) α) (log : G2Log prims) :
    (simulateQ (KeyedHash.ITSROracles (itsrProblem vp prims))
        ((simulateQ (implBC pkSeed root pk signR) oa).run log)).run
        (targetsOf pkSeed root log) =
      (fun z => (z, targetsOf pkSeed root z.2)) <$>
        (simulateQ (g2ImplC pk signR) oa).run log := by
  induction oa using OracleComp.inductionOn generalizing log with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [simC_step]
    simp only [bind_map_left, map_bind]
    exact bind_congr fun z => ih z.1 z.2

theorem gC_step_covered (t : ℕ ⊕ CQuery prims) (log : G2Log prims)
    (h : LogCovered pkSeed root log) :
    ∀ z ∈ support ((g2ImplC pk signR t).run log), LogCovered pkSeed root z.2 := by
  rcases t with n | q
  · exact g_step_covered (optRand := fun _ => pure default) pkSeed root pk signR (Sum.inl n) log h
  · exact g_step_covered (optRand := fun _ => pure q.2) pkSeed root pk signR (Sum.inr q.1) log h

theorem gC_run_covered {α : Type} (oa : OracleComp (cSpec vp prims) α) (log : G2Log prims)
    (h : LogCovered pkSeed root log) :
    ∀ z ∈ support ((simulateQ (g2ImplC pk signR) oa).run log), LogCovered pkSeed root z.2 := by
  induction oa using OracleComp.inductionOn generalizing log with
  | pure x => intro z hz; simp at hz; subst hz; exact h
  | query_bind t k ih =>
    intro z hz
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hz
    obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    exact ih y.1 y.2 (gC_step_covered pkSeed root pk signR t log h y hy) z hz

end SimItsr

theorem g2JointC_covered (B : CForger vp prims) :
    ∀ w ∈ support (g2JointC pkSeedDist B),
      LogCovered w.1 (idealPk vp prims w.2.1 w.1).pkRoot w.2.2.2 := by
  intro w hw
  have hz := support_joint_aux pkSeedDist (sampleTable vp prims)
    (fun a b => g2RunC B b (idealPk vp prims b a)) w hw
  have h0 : LogCovered w.1 (idealPk vp prims w.2.1 w.1).pkRoot ([] : G2Log prims) :=
    fun e he => nomatch he
  exact gC_run_covered w.1 (idealPk vp prims w.2.1 w.1).pkRoot
    (idealPk vp prims w.2.1 w.1)
    (fun m R => idealSign vp prims w.2.1 m (idealPk vp prims w.2.1 w.1) R)
    (B.main (idealPk vp prims w.2.1 w.1)) [] h0 w.2.2 hz

theorem bItsrC_run (B : CForger vp prims) :
    (bItsrC pkSeedDist B).run = (do
      let pkSeed ← pkSeedDist
      let tbl ← sampleTable vp prims
      let z ← g2RunC B tbl (idealPk vp prims tbl pkSeed)
      return ((z.1.2.randomness, (pkSeed, (idealPk vp prims tbl pkSeed).pkRoot, z.1.1)),
        targetsOf pkSeed (idealPk vp prims tbl pkSeed).pkRoot z.2)) := by
  refine (run_aux pkSeedDist (sampleTable vp prims)
    (fun pkSeed tbl => runForgerLogC B (idealPk vp prims tbl pkSeed)
      (itsrRandomizer pkSeed (idealPk vp prims tbl pkSeed).pkRoot)
      (fun m R => pure (idealSign vp prims tbl m (idealPk vp prims tbl pkSeed) R)))
    (fun pkSeed tbl c => (c.1.2.randomness,
      (pkSeed, (idealPk vp prims tbl pkSeed).pkRoot, c.1.1)))).trans ?_
  refine bind_congr fun pkSeed => bind_congr fun tbl => ?_
  have h := simC_run pkSeed (idealPk vp prims tbl pkSeed).pkRoot
    (idealPk vp prims tbl pkSeed)
    (fun m R => idealSign vp prims tbl m (idealPk vp prims tbl pkSeed) R)
    (B.main (idealPk vp prims tbl pkSeed)) []
  rw [targetsOf_nil] at h
  refine (congrArg (· >>= _) h).trans ?_
  simp only [bind_map_left]
  rfl

/-- **ITSR branch** (pair-fresh form) for a chosen-`addrnd` forger. -/
theorem br_itsrC (B : CForger vp prims) :
    prTrue (g2WithC pkSeedDist B evItsr) ≤ KeyedHash.ITSRAdvantage (bItsrC pkSeedDist B) := by
  have hR : KeyedHash.ITSRExperiment (bItsrC pkSeedDist B) = g2JointC pkSeedDist B >>= fun w =>
      pure (decide ((itsrProblem vp prims).Wins
        (targetsOf w.1 (idealPk vp prims w.2.1 w.1).pkRoot w.2.2.2)
        (w.2.2.1.2.randomness, (w.1, (idealPk vp prims w.2.1 w.1).pkRoot, w.2.2.1.1)))) := by
    simp [KeyedHash.ITSRExperiment, bItsrC_run, g2JointC]
  have hL : g2WithC pkSeedDist B evItsr = g2JointC pkSeedDist B >>= fun w =>
      pure (evItsr w.1 w.2.1 w.2.2) := by
    simp [g2WithC, g2JointC]
  rw [KeyedHash.ITSRAdvantage_eq_evalDist_experiment, hR, hL]
  change prTrue _ ≤ prTrue _
  rw [prTrue_bind_pure, prTrue_bind_pure]
  refine prEvent_mono_of_support _ _ _ fun w hw h => ?_
  unfold evItsr pairFresh at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  exact wins_of_itsr_pair (idealPk vp prims w.2.1 w.1) w.2.2.2 w.2.2.1.1 w.2.2.1.2 _
    (g2JointC_covered B w hw) h.1 h.2

/-! ## Open-preimage branch -/

variable (pkSeedDist) in
/-- `bOpenPreWith` for a chosen-`addrnd` forger: same target pick, the forger run through
`runForgerLogC`. -/
noncomputable def bOpenPreWithC (my : ProbComp (SecretTable vp prims)) (B : CForger vp prims) :
    TweakableHash.SM_DT_OpenPRE_SourceFinalValidity.Adversary
      (forsOpenPreProblem vp prims pkSeedDist) where
  State := SecretTable vp prims
  pick := do
    let tbl ← (liftM my :
      OracleComp (unifSpec + TweakableHash.SourceFinalValidity.collectionSpec
        (forsOpenPreProblem vp prims pkSeedDist).thColl) (SecretTable vp prims))
    return (tbl, forsLeafKeys vp prims)
  find := fun tbl pkSeed ys => do
    let z ← runForgerLogC B (idealPk vp prims tbl pkSeed) lazyRandomizerLift
      (openSign (idealPk vp prims tbl pkSeed) tbl ys)
    return openPreAnswer (idealPk vp prims tbl pkSeed) ys z.2 z.1.1 z.1.2

variable (pkSeedDist) in
/-- The SM-DT-OpenPRE adversary built from a chosen-`addrnd` forger. -/
noncomputable def bOpenPreC (B : CForger vp prims) :
    TweakableHash.SM_DT_OpenPRE_SourceFinalValidity.Adversary
      (forsOpenPreProblem vp prims pkSeedDist) :=
  bOpenPreWithC pkSeedDist (sampleTable vp prims) B

section SimOpen

open TweakableHash.SM_DT_OpenPRE_SourceFinalValidity

variable {pk : PublicKeyCore prims.core} {tbl T : SecretTable vp prims} {ys : List prims.Y}
  {targets : List (prims.AdrsKey × prims.Y)}

variable (pk) (tbl) (ys) in
/-- The handler `bOpenPreC` runs the forger against. -/
noncomputable abbrev opImplBC :
    QueryImpl (cSpec vp prims) (StateT (G2Log prims) (OracleComp (openSpecY prims))) :=
  (QueryImpl.ofLift unifSpec (OracleComp (openSpecY prims))).liftTarget
      (StateT (G2Log prims) (OracleComp (openSpecY prims))) +
    chosenOf (fun o => logSignOracle o pk lazyRandomizerLift (openSign pk tbl ys))

theorem op_simC_step (H : SimHyp pk tbl T ys targets) (t : ℕ ⊕ CQuery prims)
    (log : G2Log prims) :
    (simulateQ (findOracles targets)
        ((opImplBC pk tbl ys t).run log)).run (openedOf pk log) =
      (fun z => (z, openedOf pk z.2)) <$>
        (g2ImplC pk (fun m R => idealSign vp prims T m pk R) t).run log := by
  rcases t with n | q
  · exact op_sim_step (fun _ => pure default) pk tbl ys H (Sum.inl n) log
  · exact op_sim_step (fun _ => pure q.2) pk tbl ys H (Sum.inr q.1) log

theorem op_simC_run (H : SimHyp pk tbl T ys targets) {α : Type}
    (oa : OracleComp (cSpec vp prims) α) (log : G2Log prims) :
    (simulateQ (findOracles targets)
        ((simulateQ (opImplBC pk tbl ys) oa).run log)).run (openedOf pk log) =
      (fun z => (z, openedOf pk z.2)) <$>
        (simulateQ (g2ImplC pk (fun m R => idealSign vp prims T m pk R)) oa).run log := by
  induction oa using OracleComp.inductionOn generalizing log with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rw [op_simC_step H]
    simp only [bind_map_left, map_bind]
    exact bind_congr fun z => ih z.1 z.2

end SimOpen

section GameOpen

open TweakableHash TweakableHash.SM_DT_OpenPRE_SourceFinalValidity

theorem op_experimentC (hS : Structural vp prims) (my : ProbComp (SecretTable vp prims))
    (B : CForger vp prims) :
    experiment (bOpenPreWithC pkSeedDist my B) = pkSeedDist >>= fun pkSeed => my >>= fun tbl =>
      Tables.sampleList prims.Y (forsSkIdx vp).length >>= fun xs =>
        (simulateQ (findOracles
            (initSt (openPreTargets vp) (forsLeafKeys vp prims) xs .initial).challenges)
          ((bOpenPreWithC pkSeedDist my B).find tbl pkSeed
            (imgsOf (vp := vp) pkSeed xs))).run [] >>=
        expWin (initSt (openPreTargets vp) (forsLeafKeys vp prims) xs .initial) pkSeed := by
  unfold experiment
  show pkSeedDist >>= _ = _
  refine bind_congr fun pkSeed => ?_
  have hpick : (simulateQ (pickOracles (forsOpenPreProblem vp prims pkSeedDist) pkSeed)
      (bOpenPreWithC pkSeedDist my B).pick).run .initial =
      my >>= fun tbl => pure ((tbl, forsLeafKeys vp prims), .initial) := by
    simp [bOpenPreWithC, pickOracles, QueryImpl.simulateQ_add_liftM_left]
  rw [hpick]
  refine (bind_assoc _ _ _).trans ?_
  refine bind_congr (m := ProbComp) fun tbl => ?_
  refine (pure_bind _ _).trans ?_
  dsimp only
  rw [List.take_of_length_le (by
    rw [(forsLeafKeys_nodup_length hS).2]; exact le_rfl)]
  rw [op_init_run]
  refine (bind_assoc _ _ _).trans ?_
  rw [show (forsLeafKeys vp prims).length = (forsSkIdx vp).length by
    simp [forsLeafKeys, forsSkIdx]]
  refine bind_congr (m := ProbComp) fun xs => ?_
  refine (pure_bind _ _).trans ?_
  refine bind_congr (m := ProbComp) fun r => ?_
  unfold expWin
  dsimp only
  rcases (initSt (openPreTargets vp) (forsLeafKeys vp prims) xs
    SourceFinalValidity.State.initial).challenges[r.1.1]? with _ | ⟨t, x⟩ <;> rfl

theorem op_tailC (hS : Structural vp prims) (my : ProbComp (SecretTable vp prims))
    (B : CForger vp prims) (pkSeed : prims.PkSeed)
    (tbl : SecretTable vp prims) (xs : List prims.Y)
    (hlen : xs.length = (forsSkIdx vp).length) :
    ((simulateQ (findOracles
          (initSt (openPreTargets vp) (forsLeafKeys vp prims) xs .initial).challenges)
        ((bOpenPreWithC pkSeedDist my B).find tbl pkSeed
          (imgsOf (vp := vp) pkSeed xs))).run [] >>=
      expWin (initSt (openPreTargets vp) (forsLeafKeys vp prims) xs .initial) pkSeed) =
    g2RunC B (Tables.updateList tbl (forsSkIdx vp) xs)
        (idealPk vp prims (Tables.updateList tbl (forsSkIdx vp) xs) pkSeed) >>= fun z =>
      pure (opW pkSeed (Tables.updateList tbl (forsSkIdx vp) xs) z) := by
  have hlenK : xs.length = (forsLeafKeys vp prims).length := by
    rw [hlen]; simp [forsLeafKeys, forsSkIdx]
  rw [op_initSt_initial hS xs hlenK]
  have H := op_simHyp hS tbl (idealPk vp prims tbl pkSeed) xs hlen
  have hpk : idealPk vp prims tbl pkSeed =
      idealPk vp prims (Tables.updateList tbl (forsSkIdx vp) xs) pkSeed := by
    unfold idealPk
    rw [op_idealRoot_congr hS.bounds tbl _ pkSeed H.wots]
  have hxs : (forsSkIdx vp).map (Tables.updateList tbl (forsSkIdx vp) xs) = xs :=
    Tables.map_updateList tbl (forsSkIdx_nodup hS) hlen
  have hsim := op_simC_run H (B.main (idealPk vp prims tbl pkSeed)) []
  unfold opW g2RunC g2RunWithC
  rw [hxs, ← hpk]
  show (simulateQ (findOracles ((forsLeafKeys vp prims).zip xs))
    (runForgerLogC B (idealPk vp prims tbl pkSeed) lazyRandomizerLift
      (openSign (idealPk vp prims tbl pkSeed) tbl (imgsOf (vp := vp) pkSeed xs)) >>= fun z =>
      pure (openPreAnswer (idealPk vp prims tbl pkSeed) (imgsOf (vp := vp) pkSeed xs)
        z.2 z.1.1 z.1.2))).run [] >>= _ = _
  simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind, StateT.run_pure, bind_assoc,
    pure_bind]
  unfold runForgerLogC
  erw [hsim]
  simp only [bind_map_left]
  refine bind_congr (m := ProbComp) fun z => ?_
  unfold expWin opWin
  dsimp only
  rcases ((forsLeafKeys vp prims).zip xs)[(openPreAnswer (idealPk vp prims tbl pkSeed)
    (imgsOf (vp := vp) pkSeed xs) z.2 z.1.1 z.1.2).1]? with _ | ⟨t, x⟩
  · rfl
  · simp

end GameOpen

/-- Open-preimage branch over an abstract table sampler, chosen-`addrnd` forger. -/
theorem br_open_mainC (hS : Structural vp prims) (my : ProbComp (SecretTable vp prims))
    (B : CForger vp prims)
    (hmy : ∀ f : SecretTable vp prims → ProbComp Bool,
      prTrue (my >>= fun tbl => Tables.sampleList prims.Y (forsSkIdx vp).length >>= fun xs =>
        f (Tables.updateList tbl (forsSkIdx vp) xs)) = prTrue (my >>= f)) :
    prTrue (pkSeedDist >>= fun pkSeed => my >>= fun tbl =>
      g2RunC B tbl (idealPk vp prims tbl pkSeed) >>= fun z => pure (evOpen pkSeed tbl z)) ≤
      prTrue (TweakableHash.SM_DT_OpenPRE_SourceFinalValidity.experiment
        (bOpenPreWithC pkSeedDist my B)) := by
  rw [op_experimentC hS my B]
  refine le_trans (prTrue_bind_mono _ _ _ fun pkSeed _ => prTrue_bind_mono my _ _ fun tbl _ =>
    prTrue_bind_pure_mono _ _ (opW pkSeed tbl) fun z _ h =>
      op_win hS pkSeed tbl z (of_decide_eq_true h)) ?_
  refine le_of_eq (prTrue_bind_congr _ _ _ fun pkSeed _ => ?_)
  refine (hmy (fun T => g2RunC B T (idealPk vp prims T pkSeed) >>= fun z =>
    pure (opW pkSeed T z))).symm.trans ?_
  refine prTrue_bind_congr my _ _ fun tbl _ => prTrue_bind_congr _ _ _ fun xs hxs => ?_
  rw [op_tailC hS my B pkSeed tbl xs (Tables.length_of_mem_support_sampleList hxs)]

/-- **Open-preimage branch** for a chosen-`addrnd` forger (no validity or freshness). -/
theorem br_openC (hS : Structural vp prims) (B : CForger vp prims) :
    prTrue (g2WithC pkSeedDist B evOpen) ≤
      TweakableHash.SM_DT_OpenPRE_SourceFinalValidity.advantage (bOpenPreC pkSeedDist B) :=
  br_open_mainC hS (sampleTable vp prims) B (fun f =>
    prTrue_congr (evalDist_sampleTable_extract_list (forsSkIdx_nodup hS) (fun _ => f)))

/-! ## Collision branch -/

variable (pkSeedDist) in
/-- The SM-TCR adversary built from a chosen-`addrnd` forger: the target phase of `bTcr`
(forger-independent), then the forger run in `G2'`. -/
noncomputable def bTcrC (B : CForger vp prims) :
    TweakableHash.SM_DT_TCR_Adversary (tcrProblem vp prims pkSeedDist) :=
  { bTcr (dummyForger (pkSeedDist := pkSeedDist)) with
    forge := fun tbl pkSeed => do
      let pk := idealPk vp prims tbl pkSeed
      let ((msg, sig), _) ← g2RunC B tbl pk
      return (findCollision pkSeed (honestCalls tbl pkSeed) (verifyCalls pk msg sig)).getD
        (0, []) }

/-- The SM-TCR experiment at `bTcrC B`, with the target phase evaluated. -/
theorem tcrExperiment_bTcrC (hS : Structural vp prims) (B : CForger vp prims) :
    TweakableHash.SM_DT_TCR_Experiment (bTcrC pkSeedDist B) = (do
      let pkSeed ← pkSeedDist
      let tbl ← sampleTable vp prims
      let r ← g2RunC B tbl (idealPk vp prims tbl pkSeed)
      let jm := (findCollision pkSeed (honestCalls tbl pkSeed)
        (verifyCalls (idealPk vp prims tbl pkSeed) r.1.1 r.1.2)).getD (0, [])
      match (honestCalls tbl pkSeed)[jm.1]? with
      | none => return false
      | some (t, mj) => return decide (jm.2 ≠ mj ∧
          prims.Thash pkSeed t jm.2 = prims.Thash pkSeed t mj)) := by
  unfold TweakableHash.SM_DT_TCR_Experiment
  refine bind_congr fun pkSeed => ?_
  have hc := bTcr_choose_run hS (dummyForger (pkSeedDist := pkSeedDist)) pkSeed
  erw [hc]
  rw [map_eq_bind_pure_comp]
  refine (bind_assoc _ _ _).trans ?_
  refine bind_congr fun tbl => ?_
  refine (pure_bind _ _).trans ?_
  refine (bind_assoc (g2RunC B tbl (idealPk vp prims tbl pkSeed)) _ _).trans ?_
  refine bind_congr fun r => ?_
  obtain ⟨⟨msg, sig⟩, log⟩ := r
  refine (pure_bind _ _).trans ?_
  dsimp only
  generalize (findCollision pkSeed (honestCalls tbl pkSeed)
    (verifyCalls (idealPk vp prims tbl pkSeed) msg sig)).getD (0, []) = jm
  obtain ⟨j, m⟩ := jm
  dsimp only [TweakableHash.SM_DT_TCR_IsCollision]
  cases (honestCalls tbl pkSeed)[j]? with
  | none => rfl
  | some t => rfl

/-- **Collision branch** for a chosen-`addrnd` forger. -/
theorem br_collC (hS : Structural vp prims) (B : CForger vp prims) :
    prTrue (g2WithC pkSeedDist B evColl) ≤
      TweakableHash.SM_DT_TCR_Advantage (bTcrC pkSeedDist B) := by
  unfold TweakableHash.SM_DT_TCR_Advantage prTrue
  rw [tcrExperiment_bTcrC hS B, g2WithC]
  rw [← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun pkSeed => ?_
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun tbl => ?_
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun r => ?_
  obtain ⟨⟨msg, sig⟩, log⟩ := r
  unfold evColl
  dsimp only
  by_cases hv : (findCollision pkSeed (honestCalls tbl pkSeed)
      (verifyCalls (idealPk vp prims tbl pkSeed) msg sig)).isSome = true
  · obtain ⟨⟨j, m⟩, hjm⟩ := Option.isSome_iff_exists.mp hv
    obtain ⟨t, ht, hne, heq⟩ := findCollision_sound _ _ _ j m hjm
    rw [hjm]
    simp only [Option.getD_some, ht]
    simp [hne, heq]
  · rw [Bool.not_eq_true] at hv
    rw [hv]
    simp

/-! ## WOTS+ branch -/

/-- The WOTS-game adversary built from a chosen-`addrnd` forger: phase 1 of `bWots`
(forger-independent), then the forger run against the `G2'` handler at the phase-2 signer. -/
noncomputable def bWotsC (B : CForger vp prims) : WotsGame.Adversary prims :=
  { bWots (dummyForger (pkSeedDist := pkSeedDist)) with
    forge := fun st pkSeed => do
      let pk : PublicKeyCore prims.core := ⟨pkSeed, st.2.2⟩
      let ((msg, sig), _) ← g2RunWithC B pk (signFromHist st.1 st.2.1 pk)
      return wotsAnswer st.1 st.2.1 pk msg sig }

/-- The end of the WOTS game at `bWotsC B`, given the outcome of phase 1. -/
noncomputable def finishC (B : CForger vp prims) (pk : prims.PkSeed)
    (tbl : SecretTable vp prims)
    (r : (prims.Y × List (WotsGame.Entry prims)) × List (WotsGame.Entry prims)) :
    ProbComp Bool :=
  g2RunWithC B ⟨pk, r.1.1⟩ (signFromHist tbl r.1.2 ⟨pk, r.1.1⟩) >>= fun z =>
    pure (WotsGame.win pk r.2 (wotsAnswer tbl r.1.2 ⟨pk, r.1.1⟩ z.1.1 z.1.2).1
      (wotsAnswer tbl r.1.2 ⟨pk, r.1.1⟩ z.1.1 z.1.2).2.1
      (wotsAnswer tbl r.1.2 ⟨pk, r.1.1⟩ z.1.1 z.1.2).2.2)

theorem finishC_congr (hS : Structural vp prims) (B : CForger vp prims)
    (pk : prims.PkSeed) {tbl tbl' : SecretTable vp prims}
    (h : ∀ i, ¬ IsWotsCell vp i → tbl i = tbl' i) :
    finishC B pk tbl = finishC B pk tbl' := by
  have hs : ∀ hist pk', signFromHist tbl hist pk' = signFromHist tbl' hist pk' :=
    fun hist pk' => funext fun m => funext fun R => signFromHist_congr hS h hist pk' m R
  funext r
  simp only [finishC, wotsAnswer, hs]

/-- The game's phase 1 and end, with the start values requested from the block oracle. -/
noncomputable def qGameC (B : CForger vp prims) (pk : prims.PkSeed)
    (tbl : SecretTable vp prims) : OracleComp (QSpec prims) Bool :=
  (simulateQ (qOracles (vp := vp) pk) ((chooseBody tbl).run [])).run [] >>= fun r =>
    (liftM (finishC B pk tbl r) : OracleComp (QSpec prims) Bool)

theorem simulateQ_qGameC (B : CForger vp prims) (pk : prims.PkSeed)
    (tbl : SecretTable vp prims) (I : QueryImpl (QSpec prims) ProbComp)
    (hI : ∀ n, I (Sum.inl n) = (liftM (unifSpec.query n) : ProbComp _))
    (hlift : ∀ ob : ProbComp Bool, simulateQ I (liftM ob : OracleComp (QSpec prims) Bool) = ob) :
    simulateQ I (qGameC B pk tbl) =
      (simulateQ (oraclesIn (m := ProbComp) (QueryImpl.ofLift unifSpec ProbComp)
        (fun a => I (Sum.inr a)) (wotsInsts vp) pk) ((chooseBody tbl).run [])).run [] >>=
        finishC B pk tbl := by
  rw [qGameC, simulateQ_bind, q_push I hI]
  exact bind_congr fun r => hlift _

/-- `WotsGame.hyb 0` at `bWotsC B`, with the start values requested from a fresh-sampling block
oracle. -/
theorem hyb_bWotsC_eq (B : CForger vp prims) :
    WotsGame.hyb pkSeedDist (wotsInsts vp) 0 (bWotsC (pkSeedDist := pkSeedDist) B) =
      pkSeedDist >>= fun pk => sampleTable vp prims >>= fun tbl =>
        simulateQ (Tables.freshImpl Adrs (Vector prims.Y vp.params.len)) (qGameC B pk tbl) := by
  unfold WotsGame.hyb
  refine bind_congr fun pk => ?_
  rw [oracles_eq_oraclesIn]
  have h1 := oraclesIn_run_lift (vp := vp) (prims := prims)
    (fun _ => ($ᵗ (Vector prims.Y vp.params.len) : ProbComp _)) (wotsInsts vp) pk
    (sampleTable vp prims)
    (fun tbl => (chooseBody tbl).run [] >>= fun x =>
      (pure (tbl, x.2, x.1) : OracleComp (WSpec prims)
        (bWotsC (pkSeedDist := pkSeedDist) B).State)) []
  have h2 : (bWotsC (pkSeedDist := pkSeedDist) B).choose =
      (monadLift (sampleTable vp prims) :
      OracleComp (WSpec prims) (SecretTable vp prims)) >>= fun tbl =>
        (chooseBody tbl).run [] >>= fun x =>
          (pure (tbl, x.2, x.1) : OracleComp (WSpec prims)
            (bWotsC (pkSeedDist := pkSeedDist) B).State) := rfl
  rw [h2, h1, bind_assoc]
  refine bind_congr fun tbl => ?_
  rw [simulateQ_qGameC B pk tbl _ (fun _ => rfl)
    (fun ob => Tables.simulateQ_freshImpl_liftM ob)]
  rw [simulateQ_bind, StateT.run_bind, bind_assoc]
  refine bind_congr fun r => ?_
  change ((g2RunWithC B ⟨pk, r.1.1⟩ (signFromHist tbl r.1.2 ⟨pk, r.1.1⟩) >>= fun z =>
      (pure (wotsAnswer tbl r.1.2 ⟨pk, r.1.1⟩ z.1.1 z.1.2) : ProbComp _)) >>= fun x =>
      match r.2[x.1]? with
      | none => pure false
      | some (a, m, _, tops) =>
        pure (decide (x.2.1 ≠ m ∧ wotsPkFromSigTops prims x.2.2 x.2.1 pk a = tops))) = _
  rw [finishC, bind_assoc]
  refine bind_congr fun z => ?_
  rw [pure_bind]
  simp only [WotsGame.win]
  split <;> rename_i heq <;> simp only [heq]

/-- Simulation coupling, probabilistic half (as `fresh_eq_table`). -/
theorem fresh_eq_tableC (hS : Structural vp prims) (B : CForger vp prims)
    (pk : prims.PkSeed) :
    𝒟[sampleTable vp prims >>= fun tbl =>
        simulateQ (Tables.freshImpl Adrs (Vector prims.Y vp.params.len)) (qGameC B pk tbl)] =
      𝒟[sampleTable vp prims >>= fun tbl =>
        simulateQ (Tables.fnImpl fun a => Tables.readBlock tbl (wotsCells vp a))
          (qGameC B pk tbl)] := by
  have hempty : ({a : Adrs | a ∈ ([] : List (WotsGame.Entry prims)).map (·.1)} : Set Adrs) =
      ∅ := by
    ext a; simp
  refine evalDist_sampleTable_bind_freshImpl_block (wotsCells vp) (S := {a | a ∈ wotsInsts vp})
    (fun a ha a' ha' j j' h => wotsCell_inj hS a ha a' ha' j j' h) (qGameC B pk)
    (fun tbl => q_queriesIn pk _ _ _) (fun tbl => hempty ▸ q_noRepeat pk _ _ _) ?_
  intro tbl tbl' h
  have h' : ∀ i, ¬ IsWotsCell vp i → tbl i = tbl' i :=
    fun i hi => h i fun d hd j hji => hi ⟨d, hd, j, hji⟩
  rw [qGameC, qGameC, chooseBody_congr hS h', finishC_congr hS B pk h']

/-- WOTS+ branch, deterministic half (as `wots_table_step`). -/
theorem wots_table_stepC (hS : Structural vp prims) (B : CForger vp prims)
    (pk : prims.PkSeed) (tbl : SecretTable vp prims) :
    prTrue (g2RunC B tbl (idealPk vp prims tbl pk) >>= fun z => pure (evWots pk tbl z)) ≤
      prTrue (simulateQ (Tables.fnImpl fun a => Tables.readBlock tbl (wotsCells vp a))
        (qGameC B pk tbl)) := by
  rw [simulateQ_qGameC B pk tbl _ (fun _ => rfl)
    (fun ob => Tables.simulateQ_fnImpl_liftM _ ob)]
  obtain ⟨hist, hrun, hg⟩ := chooseBody_run hS tbl pk
  change _ ≤ prTrue ((simulateQ (tblOracles tbl pk) ((chooseBody tbl).run [])).run [] >>=
    finishC B pk tbl)
  rw [hrun, pure_bind, finishC]
  have hsign : signFromHist tbl hist (idealPk vp prims tbl pk) =
      fun m R => idealSign vp prims tbl m (idealPk vp prims tbl pk) R :=
    funext fun m => funext fun R => signFromHist_eq_idealSign hS tbl hist _ hg m R
  change _ ≤ prTrue (g2RunWithC B (idealPk vp prims tbl pk)
    (signFromHist tbl hist (idealPk vp prims tbl pk)) >>= fun z => pure (WotsGame.win pk hist
      (wotsAnswer tbl hist (idealPk vp prims tbl pk) z.1.1 z.1.2).1
      (wotsAnswer tbl hist (idealPk vp prims tbl pk) z.1.1 z.1.2).2.1
      (wotsAnswer tbl hist (idealPk vp prims tbl pk) z.1.1 z.1.2).2.2))
  rw [hsign]
  refine prTrue_bind_pure_mono _ _ _ fun z _ hz => ?_
  unfold evWots verifies refSig at hz
  rw [Bool.and_eq_true] at hz
  refine wotsAnswer_wins hS tbl hist (idealPk vp prims tbl pk) [] z.1.1 z.1.2 hg ?_ ?_
  · unfold g2Valid
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true (by simp), hz.1⟩
  · exact classify_nil_wots _ _ _ _ hz.2

/-- **WOTS+ branch** for a chosen-`addrnd` forger (no freshness). -/
theorem br_wotsC (hS : Structural vp prims) (B : CForger vp prims) :
    prTrue (g2WithC pkSeedDist B evWots) ≤
      prTrue (WotsGame.hyb pkSeedDist (wotsInsts vp) 0
        (bWotsC (pkSeedDist := pkSeedDist) B)) := by
  rw [hyb_bWotsC_eq]
  calc prTrue (g2WithC pkSeedDist B evWots)
      ≤ prTrue (pkSeedDist >>= fun pk => sampleTable vp prims >>= fun tbl =>
          simulateQ (Tables.fnImpl fun a => Tables.readBlock tbl (wotsCells vp a))
            (qGameC B pk tbl)) :=
        prTrue_bind_bind_mono pkSeedDist (sampleTable vp prims) _ _ (wots_table_stepC hS B)
    _ = _ := prTrue_bind_congr _ _ _ fun pk _ => prTrue_congr (fresh_eq_tableC hS B pk).symm

/-! ## The `G2'`-level bound -/

variable (pkSeedDist) in
/-- The six post-hop terms of `bound`, at the adversaries built from a chosen-`addrnd` forger. -/
noncomputable def g2BoundC (B : CForger vp prims) : ℝ≥0∞ :=
  KeyedHash.ITSRAdvantage (bItsrC pkSeedDist B) +
    TweakableHash.SM_DT_OpenPRE_SourceFinalValidity.advantage (bOpenPreC pkSeedDist B) +
    TweakableHash.SM_DT_TCR_Advantage (bTcrC pkSeedDist B) +
    ((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
      TweakableHash.SM_DT_UD_Advantage (rUd pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B)) +
    TweakableHash.SM_DT_PRE_Advantage (rPre pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B)) +
    TweakableHash.SM_DT_TCR_Advantage (rTcr pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B))

/-- **Union bound over the four chargeable events, chosen `addrnd`.** -/
theorem g2WithC_le_g2BoundC (hS : Structural vp prims) (B : CForger vp prims)
    (win : prims.PkSeed → SecretTable vp prims → G2Out vp prims → Bool)
    (hwin : ∀ pkSeed tbl z, win pkSeed tbl z = true →
      evItsr pkSeed tbl z = true ∨ evOpen pkSeed tbl z = true ∨
        evColl pkSeed tbl z = true ∨ evWots pkSeed tbl z = true) :
    prTrue (g2WithC pkSeedDist B win) ≤ g2BoundC pkSeedDist B := by
  have h1 := g2WithC_le_add (pkSeedDist := pkSeedDist) B win evItsr
    (fun pkSeed tbl z => evOpen pkSeed tbl z || (evColl pkSeed tbl z || evWots pkSeed tbl z))
    (fun pkSeed tbl z h => by
      rcases hwin pkSeed tbl z h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (by rw [h]; rfl)
      · exact Or.inr (by rw [h]; simp)
      · exact Or.inr (by rw [h]; simp))
  have h2 := g2WithC_le_add (pkSeedDist := pkSeedDist) B
    (fun pkSeed tbl z => evOpen pkSeed tbl z || (evColl pkSeed tbl z || evWots pkSeed tbl z))
    evOpen (fun pkSeed tbl z => evColl pkSeed tbl z || evWots pkSeed tbl z)
    (fun pkSeed tbl z h => by simpa [Bool.or_eq_true] using h)
  have h3 := g2WithC_le_add (pkSeedDist := pkSeedDist) B
    (fun pkSeed tbl z => evColl pkSeed tbl z || evWots pkSeed tbl z) evColl evWots
    (fun pkSeed tbl z h => by simpa [Bool.or_eq_true] using h)
  have hud := stepWotsUD hS pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B)
  have hfin := stepWotsFinal hS pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B)
  unfold StepWotsUD at hud
  unfold StepWotsFinal at hfin
  have hw := (br_wotsC hS B).trans (hud.trans (add_le_add_left hfin _))
  unfold g2BoundC
  calc prTrue (g2WithC pkSeedDist B win)
      ≤ prTrue (g2WithC pkSeedDist B evItsr) + (prTrue (g2WithC pkSeedDist B evOpen) +
          (prTrue (g2WithC pkSeedDist B evColl) + prTrue (g2WithC pkSeedDist B evWots))) :=
        h1.trans (add_le_add_right (h2.trans (add_le_add_right h3 _)) _)
    _ ≤ KeyedHash.ITSRAdvantage (bItsrC pkSeedDist B) +
          (TweakableHash.SM_DT_OpenPRE_SourceFinalValidity.advantage (bOpenPreC pkSeedDist B) +
          (TweakableHash.SM_DT_TCR_Advantage (bTcrC pkSeedDist B) +
          (TweakableHash.SM_DT_PRE_Advantage
              (rPre pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B)) +
              TweakableHash.SM_DT_TCR_Advantage
                (rTcr pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B)) +
            ((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              TweakableHash.SM_DT_UD_Advantage
                (rUd pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B))))) :=
        add_le_add (br_itsrC B) (add_le_add (br_openC hS B) (add_le_add (br_collC hS B) hw))
    _ = _ := by ring

/-- **Strong forgeries in `G2'`.**  For a forger that chooses `opt_rand` on every query, the
probability of a valid pair `(M*, σ*)` that the oracle never returned (`sufWin`: freshness
ignores `addrnd`) is bounded by the six post-hop terms, at the adversaries built from it. -/
theorem g2SufC_le (hS : Structural vp prims) (B : CForger vp prims) :
    prTrue (g2WithC pkSeedDist B sufWin) ≤ g2BoundC pkSeedDist B :=
  g2WithC_le_g2BoundC hS B sufWin fun pkSeed tbl z h =>
    (sufWin_cases pkSeed tbl z h).elim (freshWin_cases hS pkSeed tbl z)
      (sameWin_cases hS pkSeed tbl z)

end ChosenRand

end Reduction
