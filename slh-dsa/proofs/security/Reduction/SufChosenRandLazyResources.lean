import Reduction.SufChosenRandSparse
import Reduction.ResourcesFinal

/-!
# Caller-chosen `opt_rand`: own work of the table-free adversaries

The resource statements of the standard final adversaries (`Reduction/Resources2.lean`,
`Reduction/Resources2Fors.lean`, `Reduction/Resources2Wots.lean`, `Reduction/TcrMemo.lean`,
bundle `FinalResourcesFinal`) for the chosen-`addrnd` adversaries of `boundFinalLC`
(`Reduction/SufChosenRandSparse.lean`), with the same counts `Resources2.directCounts vp qs`:

* `PRF`, `PRF_msg`, ITSR (`bPrfCC`, `bPrfMsgCL`, `bItsrCL`): game queries, fresh draws and hash
  evaluations (`Reduction/SufChosenRandLazy.lean`, `Reduction/SufChosenRandResources.lean`).
* FORS leaves (`toTcr`/`toDspr` of `bOpenPreSC B`): phase 1 in closed form (WOTS+ start cells
  and one uniform input per FORS leaf; forger-independent, `forsTcrC_choose_run`); phase 2 is
  one run of the open program `findOpenFullC B pk ys` (`toTcr_bOpenPreSC_forge_full`), whose
  hash evaluations and opening queries are counted (`findOpenFullC_hashes`,
  `findOpenFullC_openings`).
* Class SM-TCR (`bTcrArMC n B`): phase 1 is that of `bTcrArM n` (closed form, exact target count,
  cap attained); phase 2 is the open program `memoForgeOpenC B L pk` followed by the hash-free
  translation `classOut` (`bTcrArMC_forge_open`), at most
  `keygenHashes + qs·signHashes + (1 + 2·verifyHashes)` hash evaluations
  (`memoForgeOpenC_hashes`), with no recomputation of the key structure.
* WOTS+ chains (`rUd`/`rPre`/`rTcr`/`rTcrT` at `bWotsSC B`): phase 1 is that of `Lazy.bWotsS`
  (closed form `bWotsSC_choose_eq`, challenge / target counts); phase 2 is the open program
  `wotsPhase2OC` (`rUd_bWotsSC_phase2_eq`, …), hash evaluations counted.

Bundle: `FinalResourcesLC`, theorem `final_resources_chosenRand_lazy`, numerals at
SLH-DSA-SHA2-128s `final_resources_chosenRand_lazy_128s`.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal

namespace Reduction

namespace ChosenRand

open Lazy TweakableHash

set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
variable {pkSeedDist : ProbComp prims.PkSeed} [Fintype prims.Y]

attribute [local irreducible] arityTargets tcrTargets
attribute [local instance] Lazy.openQ Lazy.closedQ

/-! ## The chosen-`addrnd` harness: counting and the `G2'` run -/

/-- Queries of kind `K` of `runForgerLogC` with per-query costs `cr` (randomizer) and `cs`
(signer), for a forger with at most `qs` signing queries. -/
theorem runForgerLogC_kindBound {ι : Type} {gspec : OracleSpec ι} (B : CForger vp prims)
    (K : Kind) (hK : K ≠ .unif) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs)
    (pk : PublicKeyCore prims.core)
    (rand : G2Log prims → List Byte → prims.Y → OracleComp (OSpec prims gspec) prims.Y)
    (sign : List Byte → prims.Y →
      OracleComp (OSpec prims gspec) (GeneralScheme.SignatureCore vp prims.core))
    (cr cs : ℕ) (hr : ∀ s m a, IsQueryBoundP (rand s m a) (fun t => kind t = K) cr)
    (hs : ∀ m R, IsQueryBoundP (sign m R) (fun t => kind t = K) cs) :
    IsQueryBoundP (runForgerLogC B pk rand sign) (fun t => kind t = K) (qs * (cr + cs)) := by
  unfold runForgerLogC
  refine IsQueryBoundP.simulateQ_run_of_step_le (hB _) (fun t ht s => ?_) (fun t ht s => ?_) []
  · cases t with
    | inl n => simp at ht
    | inr q =>
      have hstep := qb_bind (fun t => kind t = K)
        (liftM_kindBound (gspec := gspec) (D := SecIdx) (V := prims.Y)
          (hspec := publicHashSpec prims.core) K hK (pure q.2 : ProbComp prims.Y)) fun addrnd =>
        qb_bind (fun t => kind t = K) (hr s q.1 addrnd) fun R =>
          qb_bind (fun t => kind t = K) (m := 0) (hs q.1 R)
            fun sig => isQueryBoundP_pure _ (sig, s ++ [(q.1, addrnd, R)]) _
      simpa [chosenOf, logSignOracle] using hstep
  · cases t with
    | inl n =>
      simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, StateT.run_monadLift]
      have h0 := qb_bind (fun t => kind t = K) (m := 0)
        (liftM_kindBound (gspec := gspec) (D := SecIdx) (V := prims.Y)
          (hspec := publicHashSpec prims.core) K hK
          (liftM (unifSpec.query n) : ProbComp _)) fun x => isQueryBoundP_pure _ (x, s) _
      exact h0
    | inr q => simp at ht

/-- The transcript of a chosen-`addrnd` forger with at most `qs` signing queries has at most
`qs` entries. -/
theorem runForgerLogC_log_length {ι : Type} {spec : OracleSpec ι} (B : CForger vp prims)
    (qs : ℕ) (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs)
    (pk : PublicKeyCore prims.core)
    (rand : G2Log prims → List Byte → prims.Y → OracleComp (unifSpec + spec) prims.Y)
    (sign : List Byte → prims.Y →
      OracleComp (unifSpec + spec) (GeneralScheme.SignatureCore vp prims.core)) :
    ∀ z ∈ support (runForgerLogC B pk rand sign), z.2.length ≤ qs := by
  intro z hz
  have h := (hB pk).cost_le_of_mem_support_run_simulateQ
    (impl := (QueryImpl.ofLift unifSpec (OracleComp (unifSpec + spec))).liftTarget
        (StateT (G2Log prims) (OracleComp (unifSpec + spec))) +
      chosenOf (fun o => logSignOracle o pk rand sign)) List.length
    (fun t ht s w hw => by
      cases t with
      | inl n => simp at ht
      | inr q =>
        simp [chosenOf, logSignOracle] at hw
        obtain ⟨R, _, sg, _, rfl⟩ := hw
        simp)
    (fun t ht s w hw => by
      cases t with
      | inl n =>
        simp at hw
        obtain ⟨x, _, rfl⟩ := hw
        simp
      | inr q => simp at ht) [] z hz
  simpa using h

/-- With the lifted lazy randomizer and a pure signer, the chosen-`addrnd` reduction harness is
the lifted `G2'` handler. -/
theorem runForgerLogC_logImpl_run_eq {ι' : Type} {spec : OracleSpec ι'}
    (pk : PublicKeyCore prims.core)
    (signR : List Byte → prims.Y → GeneralScheme.SignatureCore vp prims.core) {α : Type}
    (oa : OracleComp (cSpec vp prims) α) (log : G2Log prims) :
    StateT.run (simulateQ
      ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + spec))).liftTarget
          (StateT (G2Log prims) (OracleComp (unifSpec + spec))) +
        chosenOf (fun o => logSignOracle (spec := spec) o pk lazyRandomizerLift
          (fun m R => pure (signR m R)))) oa) log =
      (liftM (StateT.run (simulateQ (g2ImplC pk signR) oa) log) :
        OracleComp (unifSpec + spec) _) := by
  induction oa using OracleComp.inductionOn generalizing log with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, liftM_bind]
    cases t with
    | inl n =>
      simp [ih]
      rfl
    | inr q =>
      simp only [ih]
      simp [chosenOf, logSignOracle, g2SignOracle, lazyRandomizerLift]

theorem runForgerLogC_pure_eq_liftM_g2RunWithC {ι' : Type} {spec : OracleSpec ι'}
    (B : CForger vp prims) (pk : PublicKeyCore prims.core)
    (signR : List Byte → prims.Y → GeneralScheme.SignatureCore vp prims.core) :
    runForgerLogC (spec := spec) B pk lazyRandomizerLift (fun m R => pure (signR m R)) =
      (liftM (g2RunWithC B pk signR) : OracleComp (unifSpec + spec) _) :=
  runForgerLogC_logImpl_run_eq pk signR (B.main pk) []

/-! ## FORS leaves: `toTcr` / `toDspr` of `bOpenPreSC B` -/

section Fors

open TweakableHash.SM_DT_OpenPRE_SourceFinalValidity

/-- **The full open program of the `find` phase of `bOpenPreSC B`**: key generation, the
forger's run with open FORS-leaf signing, the answer extraction; every hash evaluation is a
hash query. -/
noncomputable def findOpenFullC (B : CForger vp prims) (pkSeed : prims.PkSeed)
    (ys : List prims.Y) : OracleComp (OSpec prims (Resources2.forsG prims)) (ℕ × prims.Y) := do
  let root ← openKeygen prims (Resources2.forsG prims) pkSeed
  let z ← runForgerLogC B ⟨pkSeed, root⟩ lazyRandomizerLift
    (Resources2.forsSignOpen ⟨pkSeed, root⟩ ys)
  Resources2.findAnswerO ⟨pkSeed, root⟩ ys z.2 z.1.1 z.1.2

/-- **The full open program is the `find` phase** (for every table sampler `my`). -/
theorem findOpenFullC_tbl (my : ProbComp (SecretTable vp prims)) (B : CForger vp prims)
    (tbl : SecretTable vp prims) (pkSeed : prims.PkSeed) (ys : List prims.Y) :
    simulateQ (tblImpl (PublicHash.impl prims) tbl) (findOpenFullC B pkSeed ys) =
      (bOpenPreWithC pkSeedDist my B).find tbl pkSeed ys := by
  unfold findOpenFullC
  rw [simulateQ_bind, openKeygen_tbl, pure_bind, simulateQ_bind]
  have hrun := runForgerLogC_tbl B tbl ⟨pkSeed, idealRoot vp prims tbl pkSeed⟩
    (gspec := Resources2.forsG prims) lazyRandomizerLift
    (Resources2.forsSignOpen ⟨pkSeed, idealRoot vp prims tbl pkSeed⟩ ys)
    lazyRandomizerLift
    (Reduction.openSign ⟨pkSeed, idealRoot vp prims tbl pkSeed⟩ tbl ys)
    (fun log m a => simulateQ_tblImpl_liftM (PublicHash.impl prims) tbl
      (lazyRandomizer log m a))
    (fun m R => Resources2.forsSignOpen_tbl tbl ⟨pkSeed, idealRoot vp prims tbl pkSeed⟩ ys m R)
  rw [hrun]
  simp only [Resources2.findAnswerO_tbl]
  rfl

/-- Queries of kind `K` of `findOpenFullC`. -/
theorem findOpenFullC_kindBound (B : CForger vp prims) (K : Kind) (hK : K ≠ .unif) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs)
    (pkSeed : prims.PkSeed) (ys : List prims.Y) :
    IsQueryBoundP (findOpenFullC B pkSeed ys) (fun t => kind t = K)
      (keygenB vp (ind K .sec) (ind K .hash) +
        qs * Resources2.forsSignB vp (ind K .game) (ind K .sec) (ind K .hash) +
        (ind K .hash + qs * ind K .hash + vp.params.k * ind K .hash)) := by
  have hrun : ∀ root : prims.Y,
      IsQueryBoundP (runForgerLogC B ⟨pkSeed, root⟩ lazyRandomizerLift
          (Resources2.forsSignOpen ⟨pkSeed, root⟩ ys)) (fun t => kind t = K)
        (qs * Resources2.forsSignB vp (ind K .game) (ind K .sec) (ind K .hash)) := fun root =>
    (runForgerLogC_kindBound B K hK qs hB ⟨pkSeed, root⟩ _ _ 0 _
      (fun s m a => liftM_kindBound (gspec := Resources2.forsG prims) (D := SecIdx)
        (V := prims.Y) (hspec := publicHashSpec prims.core) K hK (lazyRandomizer s m a))
      (fun m R => Resources2.forsSignOpen_kindBound K ⟨pkSeed, root⟩ ys m R)).mono (by simp)
  unfold findOpenFullC
  refine (isQueryBoundP_bind (openKeygen_kindBound K pkSeed) fun root _ =>
    isQueryBoundP_bind (m := ind K .hash + qs * ind K .hash + vp.params.k * ind K .hash)
      (hrun root) fun z hz =>
      (Resources2.findAnswerO_kindBound K ⟨pkSeed, root⟩ ys z.2 z.1.1 z.1.2).mono ?_).mono
    (by omega)
  have hlen := runForgerLogC_log_length B qs hB ⟨pkSeed, root⟩ lazyRandomizerLift
    (Resources2.forsSignOpen ⟨pkSeed, root⟩ ys) z hz
  exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_right _ hlen) _) _

/-- **Hash evaluations of the whole `find` phase**: key generation, `qs` simulated signatures,
and the answer extraction (`1 + qs + k`). -/
theorem findOpenFullC_hashes (B : CForger vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs)
    (pkSeed : prims.PkSeed) (ys : List prims.Y) :
    IsQueryBoundP (findOpenFullC B pkSeed ys) (fun t => kind t = .hash)
      (keygenHashes vp + qs * Resources2.forsSignHashes vp + (1 + qs + vp.params.k)) :=
  (findOpenFullC_kindBound B .hash (by decide) qs hB pkSeed ys).mono
    (Nat.add_le_add (Nat.add_le_add keygenB_hash (Nat.mul_le_mul_left _ (by
      simpa [ind] using Resources2.forsSignB_hash (vp := vp)))) (by simp [ind]))

/-- **Opening queries of the whole `find` phase**: `k` per simulated signature. -/
theorem findOpenFullC_openings (B : CForger vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs)
    (pkSeed : prims.PkSeed) (ys : List prims.Y) :
    IsQueryBoundP (findOpenFullC B pkSeed ys) (fun t => kind t = .game) (qs * vp.params.k) :=
  (findOpenFullC_kindBound B .game (by decide) qs hB pkSeed ys).mono
    (by simp [ind, keygenB_game, Resources2.forsSignB_game])

/-- **Forge phase of `toTcr (bOpenPreSC B)`**: one run of `findOpenFullC B pk ys` under the
opening simulation. -/
theorem toTcr_bOpenPreSC_forge_full (B : CForger vp prims) (tbl : SecretTable vp prims)
    (tg : List (prims.AdrsKey × prims.Y)) (ys : List prims.Y) (pk : prims.PkSeed) :
    (toTcr (bOpenPreSC pkSeedDist B)).forge (tbl, tg, ys) pk =
      (simulateQ (findOracles tg)
        (simulateQ (tblImpl (PublicHash.impl prims) tbl)
          (findOpenFullC B pk ys))).run [] >>= fun z => pure z.1 :=
  Resources2.fors_toTcr_forge_of (bOpenPreSC pkSeedDist B) tbl tg ys pk tbl _
    (findOpenFullC_tbl _ B tbl pk ys)

/-- **Guess phase of `toDspr (bOpenPreSC B)`**: one run of `findOpenFullC B pk ys`, then one
comparison and one membership test. -/
theorem toDspr_bOpenPreSC_guess_full (B : CForger vp prims) (tbl : SecretTable vp prims)
    (tg : List (prims.AdrsKey × prims.Y)) (ys : List prims.Y) (pk : prims.PkSeed) :
    (toDspr (bOpenPreSC pkSeedDist B)).guess (tbl, tg, ys) pk =
      (simulateQ (findOracles tg)
        (simulateQ (tblImpl (PublicHash.impl prims) tbl)
          (findOpenFullC B pk ys))).run [] >>= fun z => pure (z.1.1,
            decide ((tg[z.1.1]?.map Prod.snd).getD default ≠ z.1.2 ∨ z.1.1 ∈ z.2)) :=
  Resources2.fors_toDspr_guess_of (bOpenPreSC pkSeedDist B) tbl tg ys pk tbl _
    (findOpenFullC_tbl _ B tbl pk ys)

/-- Phase 1 of `bOpenPreSC B` is that of `Lazy.bOpenPreS` (forger-independent). -/
theorem bOpenPreSC_pick (B : CForger vp prims) :
    (bOpenPreSC pkSeedDist B).pick =
      (Lazy.bOpenPreS (dummyForger (pkSeedDist := pkSeedDist))).pick := rfl

/-- **Phase 1 of `toTcr (bOpenPreSC B)`, closed form.** -/
theorem forsTcrC_choose_run (hS : Structural vp prims) (B : CForger vp prims)
    (pk : prims.PkSeed) :
    (simulateQ (SM_DT_TCR_SourceFinalValidity.oracles (forsTcrProblem vp prims pkSeedDist) pk)
        (toTcr (bOpenPreSC pkSeedDist B)).choose).run .initial =
      Tables.sampleList prims.Y (Lazy.wotsSkIdx vp).length >>= fun ws =>
        ForsTight.sampleT ($ᵗ prims.Y) (forsLeafKeys vp prims) >>= fun tg =>
        pure ((Tables.updateList (fun _ => default) (Lazy.wotsSkIdx vp) ws, tg,
            ForsTight.images (fHash vp prims pkSeedDist) pk tg),
          ForsTight.recAll (openPreTargets vp) .initial tg) :=
  (toTcr_choose_run (bOpenPreSC pkSeedDist B) pk).trans
    ((toTcr_choose_run (Lazy.bOpenPreS (dummyForger (pkSeedDist := pkSeedDist))) pk).symm.trans
      (Resources2.forsTcr_choose_run hS _ pk))

/-- **Phase 1 of `toDspr (bOpenPreSC B)`, closed form.** -/
theorem forsDsprC_choose_run (hS : Structural vp prims) (B : CForger vp prims)
    (pk : prims.PkSeed) :
    (simulateQ (SM_DT_DSPR_SourceFinalValidity.oracles (forsDsprProblem vp prims pkSeedDist) pk)
        (toDspr (bOpenPreSC pkSeedDist B)).choose).run .initial =
      Tables.sampleList prims.Y (Lazy.wotsSkIdx vp).length >>= fun ws =>
        ForsTight.sampleT ($ᵗ prims.Y) (forsLeafKeys vp prims) >>= fun tg =>
        pure ((Tables.updateList (fun _ => default) (Lazy.wotsSkIdx vp) ws, tg,
            ForsTight.images (fHash vp prims pkSeedDist) pk tg),
          ForsTight.recAll (openPreTargets vp) .initial tg) :=
  (toDspr_choose_run (bOpenPreSC pkSeedDist B) pk).trans
    ((toDspr_choose_run (Lazy.bOpenPreS (dummyForger (pkSeedDist := pkSeedDist))) pk).symm.trans
      (Resources2.forsDspr_choose_run hS _ pk))

/-- **Targets of `toTcr (bOpenPreSC B)`**: exactly the FORS leaf tweaks, `openPreTargets vp`
of them, no collection query. -/
theorem forsTcrC_targets (hS : Structural vp prims) (B : CForger vp prims) (pk : prims.PkSeed) :
    ∀ z ∈ support ((simulateQ
        (SM_DT_TCR_SourceFinalValidity.oracles (forsTcrProblem vp prims pkSeedDist) pk)
        (toTcr (bOpenPreSC pkSeedDist B)).choose).run .initial),
      z.2.challenges.map Prod.fst = forsLeafKeys vp prims ∧
        z.2.challenges.length = openPreTargets vp ∧ z.2.collectionTweaks = [] := by
  intro z hz
  rw [forsTcrC_choose_run hS B pk] at hz
  have h2 := Resources2.forsTcr_targets hS (dummyForger (pkSeedDist := pkSeedDist)) pk
  rw [Resources2.forsTcr_choose_run hS _ pk] at h2
  exact h2 z hz

/-- **Targets of `toDspr (bOpenPreSC B)`**: as for `toTcr`. -/
theorem forsDsprC_targets (hS : Structural vp prims) (B : CForger vp prims) (pk : prims.PkSeed) :
    ∀ z ∈ support ((simulateQ
        (SM_DT_DSPR_SourceFinalValidity.oracles (forsDsprProblem vp prims pkSeedDist) pk)
        (toDspr (bOpenPreSC pkSeedDist B)).choose).run .initial),
      z.2.challenges.map Prod.fst = forsLeafKeys vp prims ∧
        z.2.challenges.length = openPreTargets vp ∧ z.2.collectionTweaks = [] := by
  intro z hz
  rw [forsDsprC_choose_run hS B pk] at hz
  have h2 := Resources2.forsDspr_targets hS (dummyForger (pkSeedDist := pkSeedDist)) pk
  rw [Resources2.forsDspr_choose_run hS _ pk] at h2
  exact h2 z hz

end Fors

/-! ## Class SM-TCR: `bTcrArMC n B` -/

section Memo

variable {ι : Type} {gspec : OracleSpec ι}

/-- **Phase 2 of `bTcrArMC n B` as an open program** (before the hash-free translation
`classOut`): key generation, the forger's run with open signing, one `H_msg` evaluation, then
verification of the forgery with the collision search against the stored list `L`. -/
noncomputable def memoForgeOpenC (B : CForger vp prims) (L : List (prims.AdrsKey × List prims.Y))
    (pkSeed : prims.PkSeed) : OracleComp (OSpec prims gspec) (ℕ × List prims.Y) := do
  let root ← openKeygen prims gspec pkSeed
  let z ← runForgerLogC B ⟨pkSeed, root⟩ lazyRandomizerLift
    (fun m R => Lazy.openSign prims gspec m pkSeed root R)
  let dg ← (PublicHash.hmsg prims.core z.1.2.randomness pkSeed root z.1.1 :
    OracleComp (OSpec prims gspec) (Bytes vp.params.m))
  let c ← (simulateQ (Resources2.collO (gspec := gspec) pkSeed L)
    (Resources2.verifyFree pkSeed (splitDigest vp.params dg) z.1.2)).run none
  return c.2.getD (0, [])

/-- **Interpretation** of `memoForgeOpenC` by a table. -/
theorem memoForgeOpenC_tbl (B : CForger vp prims) (tbl : SecretTable vp prims)
    (L : List (prims.AdrsKey × List prims.Y)) (pkSeed : prims.PkSeed) :
    simulateQ (tblImpl (gspec := gspec) (PublicHash.impl prims) tbl)
        (memoForgeOpenC B L pkSeed) =
      (liftM (g2RunC B tbl (idealPk vp prims tbl pkSeed) >>= fun z =>
        pure ((findCollisionM pkSeed L
          (verifyCalls (idealPk vp prims tbl pkSeed) z.1.1 z.1.2)).getD (0, []))) :
        OracleComp (unifSpec + gspec) _) := by
  have hrun : simulateQ (tblImpl (gspec := gspec) (PublicHash.impl prims) tbl)
      (runForgerLogC B ⟨pkSeed, idealRoot vp prims tbl pkSeed⟩ lazyRandomizerLift
        (fun m R => Lazy.openSign prims gspec m pkSeed (idealRoot vp prims tbl pkSeed) R)) =
      (liftM (g2RunC B tbl (idealPk vp prims tbl pkSeed)) : OracleComp (unifSpec + gspec) _) :=
    (runForgerLogC_tbl B tbl ⟨pkSeed, idealRoot vp prims tbl pkSeed⟩ _ _ lazyRandomizerLift
      (fun m R => pure (idealSign vp prims tbl m ⟨pkSeed, idealRoot vp prims tbl pkSeed⟩ R))
      (fun _ _ _ => simulateQ_tblImpl_liftM (PublicHash.impl prims) tbl _)
      (fun m R => Lazy.openSign_tbl tbl m ⟨pkSeed, idealRoot vp prims tbl pkSeed⟩ R)).trans
    (runForgerLogC_pure_eq_liftM_g2RunWithC B ⟨pkSeed, idealRoot vp prims tbl pkSeed⟩ _)
  have hmsg : ∀ (R : prims.Y) (root : prims.Y) (m : List Byte),
      simulateQ (tblImpl (gspec := gspec) (PublicHash.impl prims) tbl)
        (PublicHash.hmsg prims.core R pkSeed root m :
          OracleComp (OSpec prims gspec) (Bytes vp.params.m)) =
      pure (prims.Hmsg R pkSeed root m) := fun R root m =>
    (Lazy.tblHom (gspec := gspec) tbl).map_query' _
  unfold memoForgeOpenC
  simp only [simulateQ_bind, simulateQ_pure]
  rw [openKeygen_tbl, pure_bind, hrun, liftM_bind]
  refine bind_congr fun z => ?_
  rw [hmsg, pure_bind]
  have hc := Resources2.collO_tbl (gspec := gspec) tbl pkSeed L
    (Resources2.verifyFree pkSeed (splitDigest vp.params
      (prims.Hmsg z.1.2.randomness pkSeed (idealRoot vp prims tbl pkSeed) z.1.1)) z.1.2) []
  have hnil : findCollisionM pkSeed L [] = none := rfl
  rw [hnil] at hc
  rw [hc, pure_bind, Resources2.verifyCalls_eq_free]
  rfl

theorem bTcrArMC_forge (n : ℕ) (B : CForger vp prims) :
    (bTcrArMC pkSeedDist n B).forge = memoForgeC n B := by
  unfold bTcrArMC
  dsimp only

/-- **Phase 2 of `bTcrArMC n B`** is the interpretation of `memoForgeOpenC B L pk` followed by
`classOut`, for every state `(tbl, L)`. -/
theorem bTcrArMC_forge_open (n : ℕ) (B : CForger vp prims) (tbl : SecretTable vp prims)
    (L : List (prims.AdrsKey × List prims.Y)) (pk : prims.PkSeed) :
    (liftM ((bTcrArMC pkSeedDist n B).forge (tbl, L) pk) : OracleComp (unifSpec + gspec) _) =
      simulateQ (tblImpl (gspec := gspec) (PublicHash.impl prims) tbl)
        (memoForgeOpenC B L pk) >>= fun jm => pure (classOut prims n L jm) := by
  rw [memoForgeOpenC_tbl, bTcrArMC_forge]
  unfold memoForgeC
  simp only [liftM_bind, bind_assoc, liftM_pure, pure_bind]

/-- Queries of kind `K` of `memoForgeOpenC`. -/
theorem memoForgeOpenC_kindBound (B : CForger vp prims) (K : Kind) (hK : K ≠ .unif) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs)
    (L : List (prims.AdrsKey × List prims.Y)) (pkSeed : prims.PkSeed) :
    IsQueryBoundP (memoForgeOpenC (gspec := gspec) B L pkSeed) (fun t => kind t = K)
      (keygenB vp (ind K .sec) (ind K .hash) +
        qs * signB vp (ind K .sec) (ind K .hash) + (1 + Resources2.verifyHashes vp * 2)) := by
  have hrun : ∀ root : prims.Y,
      IsQueryBoundP (runForgerLogC (spec := gspec + ((SecIdx →ₒ prims.Y) + publicHashSpec prims.core))
        B ⟨pkSeed, root⟩ lazyRandomizerLift
        (fun m R => Lazy.openSign prims gspec m pkSeed root R)) (fun t => kind t = K)
        (qs * signB vp (ind K .sec) (ind K .hash)) := fun root =>
    (runForgerLogC_kindBound B K hK qs hB ⟨pkSeed, root⟩ _ _ 0 _
      (fun s m a => liftM_kindBound (gspec := gspec) (D := SecIdx)
        (V := prims.Y) (hspec := publicHashSpec prims.core) K hK (lazyRandomizer s m a))
      (fun m R => openSign_kindBound (gspec := gspec) K m pkSeed root R)).mono (by simp)
  have hver : ∀ (parts : DigestParts vp.params) (sig : GeneralScheme.SignatureCore vp prims.core),
      IsQueryBoundP ((simulateQ (Resources2.collO (gspec := gspec) pkSeed L)
        (Resources2.verifyFree pkSeed parts sig)).run none) (fun t => kind t = K)
        (Resources2.verifyHashes vp * 2) := fun parts sig =>
    IsQueryBoundP.simulateQ_run_of_step_le (cost := 2) (q := fun t => kind t = K)
      (Resources2.verifyFree_bound pkSeed parts sig)
      (fun t ht s => Resources2.collO_step_bound pkSeed L K t s)
      (fun t ht s => absurd trivial ht) none
  have hmsg : ∀ (R root : prims.Y) (m : List Byte),
      IsQueryBoundP (PublicHash.hmsg prims.core R pkSeed root m :
        OracleComp (OSpec prims gspec) (Bytes vp.params.m)) (fun t => kind t = K) 1 :=
    fun R root m => (isQueryBoundP_query_iff _ _ _).2 fun _ => Nat.one_pos
  unfold memoForgeOpenC
  exact (qb_bind _ (openKeygen_kindBound K pkSeed) fun root =>
    qb_bind _ (hrun root) fun z =>
      qb_bind _ (hmsg _ _ _) fun dg =>
        qb_bind _ (m := 0) (hver _ _) fun c => isQueryBoundP_pure _ _ _).mono (by omega)

/-- **Own hash evaluations of phase 2 of `bTcrArMC n B`**: at most
`keygenHashes + qs·signHashes + (1 + 2·verifyHashes)`; no recomputation of the key structure. -/
theorem memoForgeOpenC_hashes (B : CForger vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs)
    (L : List (prims.AdrsKey × List prims.Y)) (pkSeed : prims.PkSeed) :
    IsQueryBoundP (memoForgeOpenC (gspec := gspec) B L pkSeed) (fun t => kind t = .hash)
      (keygenHashes vp + qs * signHashes vp + (1 + Resources2.verifyHashes vp * 2)) :=
  (memoForgeOpenC_kindBound B .hash (by decide) qs hB L pkSeed).mono
    (Nat.add_le_add_right (Nat.add_le_add keygenB_hash (Nat.mul_le_mul_left _ (by
      simpa [ind] using signB_hash (vp := vp)))) _)

end Memo

/-- **Phase 1 of `bTcrArMC n B`, closed form** (that of `bTcrArM n`): `(structSecIdx vp).length`
uniform samples, then the deterministic structure walk. -/
theorem bTcrArMC_choose_run_samples (hS : Structural vp prims) (n : ℕ) (B : CForger vp prims)
    (pk : prims.PkSeed) :
    (simulateQ (SM_DT_TCR_oracles (thashArityProblemT vp prims pkSeedDist n) pk)
        (bTcrArMC pkSeedDist n B).choose).run ([], []) =
      (fun tbl => ((tbl, honestCalls tbl pk),
        TcrSplit.gState (fun xs => xs.length = n) (honestCalls tbl pk))) <$>
          ((fun xs => Tables.updateList (fun _ => default) (Lazy.structSecIdx vp) xs) <$>
            Tables.sampleList prims.Y (Lazy.structSecIdx vp).length) := by
  rw [bTcrArMC_choose]
  exact bTcrArM_choose_run_samples hS n (dummyForger (pkSeedDist := pkSeedDist)) pk

/-- Exactly `arityTargets vp n` targets; targets + collection queries = `tcrTargets vp`. -/
theorem bTcrArMC_phase1 (hS : Structural vp prims) (n : ℕ) (B : CForger vp prims) :
    Resources2.TcrPhase1Counts (bTcrArMC pkSeedDist n B) (arityTargets vp n) (tcrTargets vp) :=
  Resources2.tcrPhase1Counts_of_run _ _ _ (Lazy.sparseTable vp prims)
    (fun pk tbl => ((tbl, honestCalls tbl pk),
      TcrSplit.gState (fun xs => xs.length = n) (honestCalls tbl pk)))
    (fun pk => bTcrArMC_choose_run hS n B pk)
    (fun pk tbl => ⟨(bTcrArS_targets hS n tbl pk).1, (bTcrArS_targets hS n tbl pk).2.1⟩)

/-- The cap of the tight class game is attained in every run of phase 1. -/
theorem bTcrArMC_targets_eq_cap (hS : Structural vp prims) (n : ℕ) (B : CForger vp prims)
    (pk : prims.PkSeed) :
    ∀ z ∈ support ((simulateQ (SM_DT_TCR_oracles (thashArityProblemT vp prims pkSeedDist n) pk)
        (bTcrArMC pkSeedDist n B).choose).run ([], [])),
      z.2.1.length = (thashArityProblemT vp prims pkSeedDist n).numTargets := by
  intro z hz
  rw [bTcrArMC_choose_run hS n B pk] at hz
  obtain ⟨tbl, rfl⟩ := exists_of_mem_support_map _ _ z hz
  exact (bTcrArS_targets hS n tbl pk).1

/-! ## WOTS+ chains: `rUd` / `rPre` / `rTcr` at `bWotsSC B` -/

/-- Phase 1 of `bWotsSC B` is that of `Lazy.bWotsS` (forger-independent). -/
theorem bWotsSC_choose (B : CForger vp prims) :
    (bWotsSC pkSeedDist B).choose =
      (Lazy.bWotsS (dummyForger (pkSeedDist := pkSeedDist))).choose := rfl

/-- **Phase 1 of `bWotsSC B`, closed form**: `#FORS-cells` uniform samples, then the honest
WOTS+ structure walk. -/
theorem bWotsSC_choose_eq (B : CForger vp prims) :
    (bWotsSC pkSeedDist B).choose =
      (monadLift (Tables.sampleList prims.Y (forsSkIdx vp).length) :
        OracleComp (WSpec prims) (List prims.Y)) >>= fun xs =>
        (chooseBody (Tables.updateList (fun _ => default) (forsSkIdx vp) xs)).run [] >>= fun x =>
          (pure (Tables.updateList (fun _ => default) (forsSkIdx vp) xs, x.2, x.1) :
            OracleComp (WSpec prims) (bWotsSC pkSeedDist B).State) :=
  (bWotsSC_choose B).trans (Lazy.bWotsS_choose_eq _)

theorem bWotsSC_forge_eq (B : CForger vp prims) (tbl : SecretTable vp prims)
    (hist : List (WotsGame.Entry prims)) (root : prims.Y) (pk : prims.PkSeed) :
    (bWotsSC pkSeedDist B).forge (tbl, hist, root) pk =
      g2RunWithC B ⟨pk, root⟩ (signFromHist tbl hist ⟨pk, root⟩) >>= fun r =>
        pure (wotsAnswer tbl hist ⟨pk, root⟩ r.1.1 r.1.2) := rfl

section Wots

variable {ι : Type} {gspec : OracleSpec ι}

/-- Phase 2 of `bWotsSC B` before the extraction, as an open program. -/
noncomputable def wotsForgeOpenC (B : CForger vp prims) (hist : List (WotsGame.Entry prims))
    (root : prims.Y) (pkSeed : prims.PkSeed) :
    OracleComp (OSpec prims gspec)
      ((List Byte × GeneralScheme.SignatureCore vp prims.core) × G2Log prims) :=
  runForgerLogC B ⟨pkSeed, root⟩ lazyRandomizerLift
    (Resources2.wotsSignFromHistO hist ⟨pkSeed, root⟩)

theorem wotsForgeOpenC_tbl (B : CForger vp prims) (tbl : SecretTable vp prims)
    (hist : List (WotsGame.Entry prims)) (root : prims.Y) (pkSeed : prims.PkSeed) :
    simulateQ (tblImpl (gspec := gspec) (PublicHash.impl prims) tbl)
        (wotsForgeOpenC B hist root pkSeed) =
      (liftM (g2RunWithC B ⟨pkSeed, root⟩ (signFromHist tbl hist ⟨pkSeed, root⟩)) :
        OracleComp (unifSpec + gspec) _) :=
  (runForgerLogC_tbl B tbl ⟨pkSeed, root⟩ _ _ lazyRandomizerLift
    (fun m R => pure (signFromHist tbl hist ⟨pkSeed, root⟩ m R))
    (fun _ _ _ => simulateQ_tblImpl_liftM (PublicHash.impl prims) tbl _)
    (fun m R => Resources2.wotsSignFromHistO_tbl tbl hist ⟨pkSeed, root⟩ m R)).trans
  (runForgerLogC_pure_eq_liftM_g2RunWithC B ⟨pkSeed, root⟩ _)

theorem wotsForgeOpenC_kindBound (B : CForger vp prims) (K : Kind) (hK : K ≠ .unif) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs)
    (hist : List (WotsGame.Entry prims)) (root : prims.Y) (pkSeed : prims.PkSeed) :
    IsQueryBoundP (wotsForgeOpenC (gspec := gspec) B hist root pkSeed) (fun t => kind t = K)
      (qs * Resources2.wotsSignHistB vp (ind K .sec) (ind K .hash)) :=
  (runForgerLogC_kindBound B K hK qs hB ⟨pkSeed, root⟩ _ _ 0 _
    (fun s m a => liftM_kindBound (gspec := gspec) (D := SecIdx)
      (V := prims.Y) (hspec := publicHashSpec prims.core) K hK (lazyRandomizer s m a))
    (fun m R => Resources2.wotsSignFromHistO_kindBound (gspec := gspec) K hist
      ⟨pkSeed, root⟩ m R)).mono (by simp)

/-- Phase 2 as an open program: run the forger (`wotsForgeOpenC`), extract the WOTS-game answer,
continue with the open tail `tail`. -/
noncomputable def wotsPhase2OC (B : CForger vp prims) (tbl : SecretTable vp prims)
    (hist : List (WotsGame.Entry prims)) (root : prims.Y) (pk : prims.PkSeed) {β : Type}
    (tail : ℕ × prims.Y × WotsSig vp.params prims.core → OracleComp (OSpec prims gspec) β) :
    OracleComp (OSpec prims gspec) β :=
  wotsForgeOpenC B hist root pk >>= fun r => tail (wotsAnswer tbl hist ⟨pk, root⟩ r.1.1 r.1.2)

theorem wotsPhase2OC_tbl (B : CForger vp prims) (tbl : SecretTable vp prims)
    (hist : List (WotsGame.Entry prims)) (root : prims.Y) (pk : prims.PkSeed) {β : Type}
    (tail : ℕ × prims.Y × WotsSig vp.params prims.core → OracleComp (OSpec prims gspec) β)
    (tailP : ℕ × prims.Y × WotsSig vp.params prims.core → β)
    (h : ∀ x, simulateQ (tblImpl (gspec := gspec) (PublicHash.impl prims) tbl) (tail x) =
      pure (tailP x)) :
    simulateQ (tblImpl (gspec := gspec) (PublicHash.impl prims) tbl)
        (wotsPhase2OC B tbl hist root pk tail) =
      (liftM ((bWotsSC pkSeedDist B).forge (tbl, hist, root) pk >>= fun x => pure (tailP x)) :
        OracleComp (unifSpec + gspec) β) := by
  unfold wotsPhase2OC
  rw [simulateQ_bind, wotsForgeOpenC_tbl, bWotsSC_forge_eq, bind_assoc, liftM_bind]
  refine bind_congr fun r => ?_
  rw [h, pure_bind]
  rfl

theorem wotsPhase2OC_kindBound (B : CForger vp prims) (K : Kind) (hK : K ≠ .unif) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs)
    (tbl : SecretTable vp prims) (hist : List (WotsGame.Entry prims)) (root : prims.Y)
    (pk : prims.PkSeed) {β : Type}
    (tail : ℕ × prims.Y × WotsSig vp.params prims.core → OracleComp (OSpec prims gspec) β)
    (c : ℕ) (htail : ∀ x, IsQueryBoundP (tail x) (fun t => kind t = K) c) :
    IsQueryBoundP (wotsPhase2OC B tbl hist root pk tail) (fun t => kind t = K)
      (qs * Resources2.wotsSignHistB vp (ind K .sec) (ind K .hash) + c) :=
  qb_bind _ (wotsForgeOpenC_kindBound B K hK qs hB hist root pk) fun _ => htail _

/-- Phase 2 of `rUd pkSeedDist (bWotsSC B)` is the interpretation of an open program. -/
theorem rUd_bWotsSC_phase2_eq (B : CForger vp prims) (tbl : SecretTable vp prims)
    (hist hist2 : List (WotsGame.Entry prims)) (root : prims.Y) (pk : prims.PkSeed) :
    (liftM ((rUd pkSeedDist (bWotsSC pkSeedDist B)).distinguish ((tbl, hist, root), hist2) pk) :
        OracleComp (unifSpec + gspec) Bool) =
      simulateQ (tblImpl (gspec := gspec) (PublicHash.impl prims) tbl)
        (wotsPhase2OC B tbl hist root pk fun x => Resources2.wotsWinO pk hist2 x.1 x.2.1 x.2.2) :=
  (wotsPhase2OC_tbl B tbl hist root pk _ (fun x => WotsGame.win pk hist2 x.1 x.2.1 x.2.2)
    (fun x => Resources2.wotsWinO_tbl tbl pk hist2 x.1 x.2.1 x.2.2)).symm

theorem rUd_bWotsSC_phase2_hashes (B : CForger vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs)
    (tbl : SecretTable vp prims) (hist hist2 : List (WotsGame.Entry prims)) (root : prims.Y)
    (pk : prims.PkSeed) :
    IsQueryBoundP (wotsPhase2OC (gspec := gspec) B tbl hist root pk
        fun x => Resources2.wotsWinO pk hist2 x.1 x.2.1 x.2.2) (fun t => kind t = .hash)
      (qs * Resources2.wotsSignHistHashes vp + Resources2.wotsWinHashes vp) :=
  (wotsPhase2OC_kindBound B .hash (by decide) qs hB tbl hist root pk _ _
    (fun x => Resources2.wotsWinO_kindBound .hash pk hist2 x.1 x.2.1 x.2.2)).mono
    (Nat.add_le_add (Nat.mul_le_mul_left _ Resources2.wotsSignHistB_ind_hash)
      (by simp [ind, Resources2.wotsWinHashes]))

theorem rPre_bWotsSC_phase2_eq (B : CForger vp prims) (tbl : SecretTable vp prims)
    (hist hist2 : List (WotsGame.Entry prims)) (root : prims.Y) (pk : prims.PkSeed) :
    (liftM ((rPre pkSeedDist (bWotsSC pkSeedDist B)).invert ((tbl, hist, root), hist2) pk) :
        OracleComp (unifSpec + gspec) (ℕ × prims.Y)) =
      simulateQ (tblImpl (gspec := gspec) (PublicHash.impl prims) tbl)
        (wotsPhase2OC B tbl hist root pk
          fun x => Resources2.wotsPreAnswerO pk hist2 x.1 x.2.1 x.2.2) :=
  (wotsPhase2OC_tbl B tbl hist root pk _ (fun x => preAnswer pk hist2 x.1 x.2.1 x.2.2)
    (fun x => Resources2.wotsPreAnswerO_tbl tbl pk hist2 x.1 x.2.1 x.2.2)).symm

theorem rPre_bWotsSC_phase2_hashes (B : CForger vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs)
    (tbl : SecretTable vp prims) (hist hist2 : List (WotsGame.Entry prims)) (root : prims.Y)
    (pk : prims.PkSeed) :
    IsQueryBoundP (wotsPhase2OC (gspec := gspec) B tbl hist root pk
        fun x => Resources2.wotsPreAnswerO pk hist2 x.1 x.2.1 x.2.2) (fun t => kind t = .hash)
      (qs * Resources2.wotsSignHistHashes vp + Resources2.wotsPreHashes vp) :=
  (wotsPhase2OC_kindBound B .hash (by decide) qs hB tbl hist root pk _ _
    (fun x => Resources2.wotsPreAnswerO_kindBound .hash pk hist2 x.1 x.2.1 x.2.2)).mono
    (Nat.add_le_add (Nat.mul_le_mul_left _ Resources2.wotsSignHistB_ind_hash)
      (by simp [ind, Resources2.wotsPreHashes]))

theorem rTcr_bWotsSC_phase2_eq (B : CForger vp prims) (tbl : SecretTable vp prims)
    (hist hist2 : List (WotsGame.Entry prims)) (root : prims.Y) (pk : prims.PkSeed) :
    (liftM ((rTcr pkSeedDist (bWotsSC pkSeedDist B)).forge ((tbl, hist, root), hist2) pk) :
        OracleComp (unifSpec + gspec) (ℕ × prims.Y)) =
      simulateQ (tblImpl (gspec := gspec) (PublicHash.impl prims) tbl)
        (wotsPhase2OC B tbl hist root pk
          fun x => Resources2.wotsTcrAnswerO pk hist2 x.1 x.2.1 x.2.2) :=
  (wotsPhase2OC_tbl B tbl hist root pk _ (fun x => tcrAnswer pk hist2 x.1 x.2.1 x.2.2)
    (fun x => Resources2.wotsTcrAnswerO_tbl tbl pk hist2 x.1 x.2.1 x.2.2)).symm

theorem rTcr_bWotsSC_phase2_hashes (B : CForger vp prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs)
    (tbl : SecretTable vp prims) (hist hist2 : List (WotsGame.Entry prims)) (root : prims.Y)
    (pk : prims.PkSeed) :
    IsQueryBoundP (wotsPhase2OC (gspec := gspec) B tbl hist root pk
        fun x => Resources2.wotsTcrAnswerO pk hist2 x.1 x.2.1 x.2.2) (fun t => kind t = .hash)
      (qs * Resources2.wotsSignHistHashes vp + Resources2.wotsTcrHashes vp) :=
  (wotsPhase2OC_kindBound B .hash (by decide) qs hB tbl hist root pk _ _
    (fun x => Resources2.wotsTcrAnswerO_kindBound .hash pk hist2 x.1 x.2.1 x.2.2)).mono
    (Nat.add_le_add (Nat.mul_le_mul_left _ Resources2.wotsSignHistB_ind_hash) (by
      have h1 : ind Kind.hash Kind.hash = 1 := rfl
      rw [h1, Resources2.wotsTcrHashes]
      exact le_of_eq (by ring)))

end Wots

/-! ## The bundle -/

open TweakableHash.SM_DT_OpenPRE_SourceFinalValidity in
/-- **Own work of the table-free chosen-`addrnd` adversaries of `boundFinalLC B`**, for a forger
with at most `qs` signing queries, with the counts `c` of the standard final adversaries
(`Resources2.DirectCounts`) and `memoP2` the phase-2 hash budget of the class SM-TCR
adversaries. -/
structure FinalResourcesLC (B : CForger vp prims) (qs : ℕ) (c : Resources2.DirectCounts)
    (memoP2 : ℕ) : Prop where
  prf : IsQueryBoundP (bPrfCC pkSeedDist B) (fun i => i.isRight = true) c.secretReads
  msg : IsQueryBoundP (bPrfMsgCL pkSeedDist B) (fun i => i.isRight = true) qs
  msg_draws : IsQueryBoundP (lazyRes (msgOpenC pkSeedDist B)) (fun t => kind t = .sec)
    c.secretReads
  msg_hashes : IsQueryBoundP (lazyRes (msgOpenC pkSeedDist B)) (fun t => kind t = .hash)
    c.lazyHashes
  itsr : IsQueryBoundP (bItsrCL pkSeedDist B).main (fun i => i.isRight = true) qs
  itsr_draws : IsQueryBoundP (lazyRes (itsrOpenC pkSeedDist B)) (fun t => kind t = .sec)
    c.secretReads
  itsr_hashes : IsQueryBoundP (lazyRes (itsrOpenC pkSeedDist B)) (fun t => kind t = .hash)
    c.lazyHashes
  fors_tcr_run : ∀ pk, (simulateQ
      (SM_DT_TCR_SourceFinalValidity.oracles (forsTcrProblem vp prims pkSeedDist) pk)
      (toTcr (bOpenPreSC pkSeedDist B)).choose).run .initial =
    Tables.sampleList prims.Y (Lazy.wotsSkIdx vp).length >>= fun ws =>
      ForsTight.sampleT ($ᵗ prims.Y) (forsLeafKeys vp prims) >>= fun tg =>
      pure ((Tables.updateList (fun _ => default) (Lazy.wotsSkIdx vp) ws, tg,
          ForsTight.images (fHash vp prims pkSeedDist) pk tg),
        ForsTight.recAll (openPreTargets vp) .initial tg)
  fors_dspr_run : ∀ pk, (simulateQ
      (SM_DT_DSPR_SourceFinalValidity.oracles (forsDsprProblem vp prims pkSeedDist) pk)
      (toDspr (bOpenPreSC pkSeedDist B)).choose).run .initial =
    Tables.sampleList prims.Y (Lazy.wotsSkIdx vp).length >>= fun ws =>
      ForsTight.sampleT ($ᵗ prims.Y) (forsLeafKeys vp prims) >>= fun tg =>
      pure ((Tables.updateList (fun _ => default) (Lazy.wotsSkIdx vp) ws, tg,
          ForsTight.images (fHash vp prims pkSeedDist) pk tg),
        ForsTight.recAll (openPreTargets vp) .initial tg)
  fors_tcr_targets : ∀ pk, ∀ z ∈ support ((simulateQ
      (SM_DT_TCR_SourceFinalValidity.oracles (forsTcrProblem vp prims pkSeedDist) pk)
      (toTcr (bOpenPreSC pkSeedDist B)).choose).run .initial),
    z.2.challenges.map Prod.fst = forsLeafKeys vp prims ∧
      z.2.challenges.length = c.forsLeaves ∧ z.2.collectionTweaks = []
  fors_dspr_targets : ∀ pk, ∀ z ∈ support ((simulateQ
      (SM_DT_DSPR_SourceFinalValidity.oracles (forsDsprProblem vp prims pkSeedDist) pk)
      (toDspr (bOpenPreSC pkSeedDist B)).choose).run .initial),
    z.2.challenges.map Prod.fst = forsLeafKeys vp prims ∧
      z.2.challenges.length = c.forsLeaves ∧ z.2.collectionTweaks = []
  fors_samples : (Lazy.wotsSkIdx vp).length = c.wotsChains ∧
    (forsLeafKeys vp prims).length = c.forsLeaves
  fors_tcr_phase2 : ∀ (tbl : SecretTable vp prims) (tg : List (prims.AdrsKey × prims.Y))
      (ys : List prims.Y) (pk : prims.PkSeed),
    (toTcr (bOpenPreSC pkSeedDist B)).forge (tbl, tg, ys) pk =
      (simulateQ (findOracles tg)
        (simulateQ (tblImpl (PublicHash.impl prims) tbl)
          (findOpenFullC B pk ys))).run [] >>= fun z => pure z.1
  fors_dspr_phase2 : ∀ (tbl : SecretTable vp prims) (tg : List (prims.AdrsKey × prims.Y))
      (ys : List prims.Y) (pk : prims.PkSeed),
    (toDspr (bOpenPreSC pkSeedDist B)).guess (tbl, tg, ys) pk =
      (simulateQ (findOracles tg)
        (simulateQ (tblImpl (PublicHash.impl prims) tbl)
          (findOpenFullC B pk ys))).run [] >>= fun z => pure (z.1.1,
            decide ((tg[z.1.1]?.map Prod.snd).getD default ≠ z.1.2 ∨ z.1.1 ∈ z.2))
  fors_phase2_hashes : ∀ pk ys, IsQueryBoundP (findOpenFullC B pk ys)
    (fun t => kind t = .hash) c.forsP2
  fors_phase2_openings : ∀ pk ys, IsQueryBoundP (findOpenFullC B pk ys)
    (fun t => kind t = .game) c.openings
  memo_run : ∀ n pk,
    (simulateQ (SM_DT_TCR_oracles (thashArityProblemT vp prims pkSeedDist n) pk)
        (bTcrArMC pkSeedDist n B).choose).run ([], []) =
      (fun tbl => ((tbl, honestCalls tbl pk),
        TcrSplit.gState (fun xs => xs.length = n) (honestCalls tbl pk))) <$>
          ((fun xs => Tables.updateList (fun _ => default) (Lazy.structSecIdx vp) xs) <$>
            Tables.sampleList prims.Y (Lazy.structSecIdx vp).length)
  memo_phase1 : ∀ n, Resources2.TcrPhase1Counts (bTcrArMC pkSeedDist n B) (arityTargets vp n)
    c.thashTargets
  memo_cap : ∀ n pk, ∀ z ∈ support ((simulateQ
      (SM_DT_TCR_oracles (thashArityProblemT vp prims pkSeedDist n) pk)
      (bTcrArMC pkSeedDist n B).choose).run ([], [])),
    z.2.1.length = (thashArityProblemT vp prims pkSeedDist n).numTargets
  memo_samples : (Lazy.structSecIdx vp).length = c.structCells
  memo_phase2 : ∀ {ι : Type} (gspec : OracleSpec ι) (n : ℕ) (tbl : SecretTable vp prims)
      (L : List (prims.AdrsKey × List prims.Y)) (pk : prims.PkSeed),
    (liftM ((bTcrArMC pkSeedDist n B).forge (tbl, L) pk) : OracleComp (unifSpec + gspec) _) =
      simulateQ (tblImpl (gspec := gspec) (PublicHash.impl prims) tbl)
        (memoForgeOpenC B L pk) >>= fun jm => pure (classOut prims n L jm)
  memo_phase2_hashes : ∀ {ι : Type} (gspec : OracleSpec ι)
      (L : List (prims.AdrsKey × List prims.Y)) (pk : prims.PkSeed),
    IsQueryBoundP (memoForgeOpenC (gspec := gspec) B L pk) (fun t => kind t = .hash) memoP2
  ud_phase1 : Resources2.UdChallengesLe pkSeedDist (bWotsSC pkSeedDist B) c.wotsChains
  pre_phase1 : Resources2.PreChallengesLe pkSeedDist (bWotsSC pkSeedDist B) c.wotsChains
  wtcr_phase1 : Resources2.WTcrTargetsLe pkSeedDist (bWotsSC pkSeedDist B) c.wotsSteps
  wots_choose : (bWotsSC pkSeedDist B).choose =
    (monadLift (Tables.sampleList prims.Y (forsSkIdx vp).length) :
      OracleComp (WSpec prims) (List prims.Y)) >>= fun xs =>
      (chooseBody (Tables.updateList (fun _ => default) (forsSkIdx vp) xs)).run [] >>= fun x =>
        (pure (Tables.updateList (fun _ => default) (forsSkIdx vp) xs, x.2, x.1) :
          OracleComp (WSpec prims) (bWotsSC pkSeedDist B).State)
  wots_samples : (forsSkIdx vp).length = c.forsLeaves
  ud_phase2 : ∀ {ι : Type} (gspec : OracleSpec ι) (tbl : SecretTable vp prims)
      (hist hist2 : List (WotsGame.Entry prims)) (root : prims.Y) (pk : prims.PkSeed),
    (liftM ((rUd pkSeedDist (bWotsSC pkSeedDist B)).distinguish ((tbl, hist, root), hist2) pk) :
        OracleComp (unifSpec + gspec) Bool) =
      simulateQ (tblImpl (gspec := gspec) (PublicHash.impl prims) tbl)
        (wotsPhase2OC B tbl hist root pk fun x => Resources2.wotsWinO pk hist2 x.1 x.2.1 x.2.2)
  ud_phase2_hashes : ∀ {ι : Type} (gspec : OracleSpec ι) (tbl : SecretTable vp prims)
      (hist hist2 : List (WotsGame.Entry prims)) (root : prims.Y) (pk : prims.PkSeed),
    IsQueryBoundP (wotsPhase2OC (gspec := gspec) B tbl hist root pk
      fun x => Resources2.wotsWinO pk hist2 x.1 x.2.1 x.2.2) (fun t => kind t = .hash) c.udP2
  pre_phase2 : ∀ {ι : Type} (gspec : OracleSpec ι) (tbl : SecretTable vp prims)
      (hist hist2 : List (WotsGame.Entry prims)) (root : prims.Y) (pk : prims.PkSeed),
    (liftM ((rPre pkSeedDist (bWotsSC pkSeedDist B)).invert ((tbl, hist, root), hist2) pk) :
        OracleComp (unifSpec + gspec) (ℕ × prims.Y)) =
      simulateQ (tblImpl (gspec := gspec) (PublicHash.impl prims) tbl)
        (wotsPhase2OC B tbl hist root pk
          fun x => Resources2.wotsPreAnswerO pk hist2 x.1 x.2.1 x.2.2)
  pre_phase2_hashes : ∀ {ι : Type} (gspec : OracleSpec ι) (tbl : SecretTable vp prims)
      (hist hist2 : List (WotsGame.Entry prims)) (root : prims.Y) (pk : prims.PkSeed),
    IsQueryBoundP (wotsPhase2OC (gspec := gspec) B tbl hist root pk
      fun x => Resources2.wotsPreAnswerO pk hist2 x.1 x.2.1 x.2.2) (fun t => kind t = .hash)
      c.preP2
  wtcr_phase2 : ∀ {ι : Type} (gspec : OracleSpec ι) (tbl : SecretTable vp prims)
      (hist hist2 : List (WotsGame.Entry prims)) (root : prims.Y) (pk : prims.PkSeed),
    (liftM ((rTcr pkSeedDist (bWotsSC pkSeedDist B)).forge ((tbl, hist, root), hist2) pk) :
        OracleComp (unifSpec + gspec) (ℕ × prims.Y)) =
      simulateQ (tblImpl (gspec := gspec) (PublicHash.impl prims) tbl)
        (wotsPhase2OC B tbl hist root pk
          fun x => Resources2.wotsTcrAnswerO pk hist2 x.1 x.2.1 x.2.2)
  wtcr_phase2_hashes : ∀ {ι : Type} (gspec : OracleSpec ι) (tbl : SecretTable vp prims)
      (hist hist2 : List (WotsGame.Entry prims)) (root : prims.Y) (pk : prims.PkSeed),
    IsQueryBoundP (wotsPhase2OC (gspec := gspec) B tbl hist root pk
      fun x => Resources2.wotsTcrAnswerO pk hist2 x.1 x.2.1 x.2.2) (fun t => kind t = .hash)
      c.wtcrP2
  wtcrT_choose : (rTcrT (vp := vp) pkSeedDist (bWotsSC pkSeedDist B)).choose =
    (rTcr pkSeedDist (bWotsSC pkSeedDist B)).choose
  wtcrT_forge : (rTcrT (vp := vp) pkSeedDist (bWotsSC pkSeedDist B)).forge =
    (rTcr pkSeedDist (bWotsSC pkSeedDist B)).forge
  wtcrT_cap : ∀ pk, ∀ z ∈ support ((simulateQ
      (SM_DT_TCR_oracles (wotsTcrProblemT vp prims pkSeedDist) pk)
      (rTcrT (vp := vp) pkSeedDist (bWotsSC pkSeedDist B)).choose).run ([], [])),
    z.2.1.length ≤ c.wotsSteps

/-- **The resource theorem for the table-free chosen-`addrnd` adversaries**, with the counts of
the standard final adversaries. -/
theorem final_resources_chosenRand_lazy (hS : Structural vp prims) (B : CForger vp prims)
    (qs : ℕ) (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs) :
    FinalResourcesLC (pkSeedDist := pkSeedDist) B qs (Resources2.directCounts vp qs)
      (keygenHashes vp + qs * signHashes vp + (1 + Resources2.verifyHashes vp * 2)) where
  prf := bPrfCC_queryBound B qs hB
  msg := bPrfMsgCL_queryBound B qs hB
  msg_draws := bPrfMsgCL_draws B qs hB
  msg_hashes := bPrfMsgCL_hashes B qs hB
  itsr := bItsrCL_queryBound B qs hB
  itsr_draws := bItsrCL_draws B qs hB
  itsr_hashes := bItsrCL_hashes B qs hB
  fors_tcr_run := fun pk => forsTcrC_choose_run hS B pk
  fors_dspr_run := fun pk => forsDsprC_choose_run hS B pk
  fors_tcr_targets := fun pk => forsTcrC_targets hS B pk
  fors_dspr_targets := fun pk => forsDsprC_targets hS B pk
  fors_samples := ⟨Lazy.wotsSkIdx_length, (Lazy.bOpenPreS_targets hS).2⟩
  fors_tcr_phase2 := fun tbl tg ys pk => toTcr_bOpenPreSC_forge_full B tbl tg ys pk
  fors_dspr_phase2 := fun tbl tg ys pk => toDspr_bOpenPreSC_guess_full B tbl tg ys pk
  fors_phase2_hashes := fun pk ys => findOpenFullC_hashes B qs hB pk ys
  fors_phase2_openings := fun pk ys => findOpenFullC_openings B qs hB pk ys
  memo_run := fun n pk => bTcrArMC_choose_run_samples hS n B pk
  memo_phase1 := fun n => bTcrArMC_phase1 hS n B
  memo_cap := fun n pk => bTcrArMC_targets_eq_cap hS n B pk
  memo_samples := by
    show (Lazy.structSecIdx vp).length = openPreTargets vp + (wotsInsts vp).length * vp.params.len
    rw [Lazy.structSecIdx_length, ← Resources.openPreTargets_eq_length]
  memo_phase2 := fun _ n tbl L pk => bTcrArMC_forge_open n B tbl L pk
  memo_phase2_hashes := fun _ L pk => memoForgeOpenC_hashes B qs hB L pk
  ud_phase1 := Resources2.udChallengesLe_of hS _
  pre_phase1 := Resources2.preChallengesLe_of hS _
  wtcr_phase1 := Resources2.wTcrTargetsLe_of hS _
  wots_choose := bWotsSC_choose_eq B
  wots_samples := by
    show (forsSkIdx vp).length = openPreTargets vp
    rw [Lazy.bWotsS_sampleCount, ← Resources.openPreTargets_eq_length]
  ud_phase2 := fun _ tbl hist hist2 root pk => rUd_bWotsSC_phase2_eq B tbl hist hist2 root pk
  ud_phase2_hashes := fun _ tbl hist hist2 root pk =>
    rUd_bWotsSC_phase2_hashes B qs hB tbl hist hist2 root pk
  pre_phase2 := fun _ tbl hist hist2 root pk => rPre_bWotsSC_phase2_eq B tbl hist hist2 root pk
  pre_phase2_hashes := fun _ tbl hist hist2 root pk =>
    rPre_bWotsSC_phase2_hashes B qs hB tbl hist hist2 root pk
  wtcr_phase2 := fun _ tbl hist hist2 root pk => rTcr_bWotsSC_phase2_eq B tbl hist hist2 root pk
  wtcr_phase2_hashes := fun _ tbl hist hist2 root pk =>
    rTcr_bWotsSC_phase2_hashes B qs hB tbl hist hist2 root pk
  wtcrT_choose := rTcrT_choose _
  wtcrT_forge := rTcrT_forge _
  wtcrT_cap := fun pk => rTcrT_targets_le hS _ pk

/-- **The resource theorem at SLH-DSA-SHA2-128s**, with numerals (no hypothesis). -/
theorem final_resources_chosenRand_lazy_128s (pkSeedDist : ProbComp Link.prims.PkSeed)
    (B : CForger Link.vp Link.prims) (qs : ℕ)
    (hB : ∀ pk, IsQueryBoundP (B.main pk) (fun i => i.isRight = true) qs) :
    FinalResourcesLC (pkSeedDist := pkSeedDist) B qs (Resources2.directCounts128s qs)
      (269824 + qs * 2007385 + 7857) := by
  have h := final_resources_chosenRand_lazy (pkSeedDist := pkSeedDist) structural_128s B qs hB
  rw [Resources2.directCounts_128s, keygenHashes_128s, signHashes_128s,
    Resources2.verifyHashes_128s] at h
  exact h

end ChosenRand

end Reduction

