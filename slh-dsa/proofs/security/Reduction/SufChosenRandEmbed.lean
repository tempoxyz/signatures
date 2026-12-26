import Reduction.SufChosenRand

/-!
# The standard SUF-CMA game is a special case of the chosen-`opt_rand` game

A strong forger `S` against `internalAlg vp prims optRand pkSeedDist` (the scheme draws
`addrnd ← optRand pk` itself on every signing query) becomes the chosen-`addrnd` forger
`embedC optRand S`: on a signing query `M` it draws `addrnd ← optRand pk` itself (it knows `pk`)
and asks `(M, addrnd)`.  Both games then have the same distribution of (output, returned pairs),
so the advantages are **equal** (`strongAdvantage_eq_embedC`): no loss.  `embedC` makes one
signing query per signing query of `S` (`embedC_queryBound`); its own extra work is the
`optRand pk` sampling the scheme would have done.

Hence `slhdsa_suf_cma_chosenRand` also bounds the standard game
(`slhdsa_suf_cma_via_chosenRand`), with the eight terms at the adversaries of `embedC optRand S`.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal

namespace Reduction

namespace ChosenRand

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
variable {pkSeedDist : ProbComp prims.PkSeed}

variable (optRand : PublicKeyCore prims.core → ProbComp prims.Y)

/-- How `embedC` answers the standard forger: forward sampling; on a signing query `M` draw
`addrnd ← optRand pk` and ask `(M, addrnd)`. -/
def embedImpl (pk : PublicKeyCore prims.core) :
    QueryImpl (unifSpec + (List Byte →ₒ GeneralScheme.SignatureCore vp prims.core))
      (OracleComp (cSpec vp prims)) where
  toFun
  | .inl t => (query (spec := cSpec vp prims) (.inl t) : OracleComp _ (unifSpec.Range t))
  | .inr m => do
    let a ← (liftM (optRand pk) : OracleComp (cSpec vp prims) prims.Y)
    (query (spec := cSpec vp prims) (.inr (m, a)) :
      OracleComp _ (GeneralScheme.SignatureCore vp prims.core))

/-- **The chosen-`addrnd` forger built from a standard strong forger.** -/
def embedC (S : SignatureAlg.StrongUnforgeableAdversary (realAlg vp prims optRand pkSeedDist)) :
    CForger vp prims where
  main pk := simulateQ (embedImpl optRand pk) (S.main pk)

/-- The returned pairs of a standard log. -/
def toRet (log : SigLog vp prims) : RetLog vp prims := log.map fun e => (e.1, e.2)

omit [SampleableType prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey]
  [Inhabited prims.Y] in
theorem run_embedImpl (pk : PublicKeyCore prims.core) (sk : SecretKeyCore prims.core) {α : Type}
    (oa : OracleComp (unifSpec + (List Byte →ₒ GeneralScheme.SignatureCore vp prims.core)) α)
    (s : SigLog vp prims) :
    (fun z => (z.1, toRet z.2)) <$>
      (simulateQ ((HasQuery.toQueryImpl (spec := unifSpec) (m := ProbComp)).liftTarget
          (StateT (SigLog vp prims) ProbComp) +
          appendLog ⟨(realAlg vp prims optRand pkSeedDist).sign pk sk⟩) oa).run s =
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
          (StateT (RetLog vp prims) ProbComp) +
          retOracle (fun q => (pure (GeneralScheme.signInternal vp prims q.1 sk q.2) :
            ProbComp (GeneralScheme.SignatureCore vp prims.core))))
          (simulateQ (embedImpl optRand pk) oa)).run (toRet s) := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind t k ih =>
    cases t with
    | inl n =>
      simp [embedImpl]
      refine bind_congr fun a => ?_
      exact ih a s
    | inr m =>
      have hstep : embedImpl optRand pk (.inr m) =
          (liftM (optRand pk) : OracleComp (cSpec vp prims) prims.Y) >>= fun a =>
            (query (spec := cSpec vp prims) (.inr (m, a)) :
              OracleComp _ (GeneralScheme.SignatureCore vp prims.core)) := rfl
      simp only [simulateQ_bind, simulateQ_spec_query, hstep]
      simp [appendLog, retOracle, internalAlg, QueryImpl.simulateQ_add_liftM_left]
      refine bind_congr fun a => ?_
      have hd : toRet (s ++ [⟨m, GeneralScheme.signInternal vp prims m sk a⟩]) =
          toRet s ++ [(m, GeneralScheme.signInternal vp prims m sk a)] := by
        simp [toRet]
      have ih' := ih (GeneralScheme.signInternal vp prims m sk a)
        (s ++ [⟨m, GeneralScheme.signInternal vp prims m sk a⟩])
      rw [hd] at ih'
      simpa [appendLog, retOracle, internalAlg] using ih'

theorem sufCheck_eq_sufC (pk : PublicKeyCore prims.core)
    (f : List Byte × GeneralScheme.SignatureCore vp prims.core) (log : SigLog vp prims) :
    sufCheck pk f log = sufC pk f (toRet log) := by
  have hmem : (⟨f.1, f.2⟩ : (_ : List Byte) × GeneralScheme.SignatureCore vp prims.core) ∈ log ↔
      f ∈ toRet log := by
    constructor
    · intro h
      exact List.mem_map.mpr ⟨_, h, rfl⟩
    · intro h
      obtain ⟨e, he, hef⟩ := List.mem_map.mp h
      obtain ⟨e1, e2⟩ := e
      cases hef
      exact he
  unfold sufCheck sufC SignatureAlg.signingLogContains
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
  rw [hmem]

/-- **The standard strong advantage equals the chosen-`addrnd` advantage of `embedC`.** -/
theorem strongAdvantage_eq_embedC
    (S : SignatureAlg.StrongUnforgeableAdversary (realAlg vp prims optRand pkSeedDist)) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S =
      sufAdvC pkSeedDist (embedC optRand S) := by
  rw [strongAdvantage_eq_expW]
  unfold expW sufAdvC realExpC runRet embedC
  simp only [runWithSigningOracle_eq_appendLog]
  refine congrArg prTrue ?_
  have hk : (realAlg vp prims optRand pkSeedDist).keygen = (do
      let pkSeed ← pkSeedDist
      let skSeed ← $ᵗ prims.SkSeed
      let skPrf ← $ᵗ prims.SkPrf
      pure (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed)) := rfl
  rw [hk]
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun pkSeed => bind_congr fun skSeed => bind_congr fun skPrf => ?_
  have h := run_embedImpl (pkSeedDist := pkSeedDist) optRand
    (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).1
    (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).2
    (S.main (GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed).1) []
  rw [show toRet ([] : SigLog vp prims) = [] from rfl] at h
  rw [← h]
  simp only [map_eq_bind_pure_comp, bind_assoc, Function.comp, pure_bind,
    SignatureAlg.StrongUnforgeableAdversary.toUnforgeableAdversary]
  refine bind_congr fun z => ?_
  rw [sufCheck_eq_sufC]

/-- **Resources of `embedC`**: one signing query per signing query of `S`. -/
theorem embedC_queryBound
    (S : SignatureAlg.StrongUnforgeableAdversary (realAlg vp prims optRand pkSeedDist)) (qs : ℕ)
    (hS : ∀ pk, IsQueryBoundP (S.main pk) (fun i => i.isRight = true) qs) :
    ∀ pk, IsQueryBoundP ((embedC optRand S).main pk) (fun i => i.isRight = true) qs := by
  intro pk
  simp only [embedC]
  apply (hS pk).simulateQ_of_step
  · rintro (t | e) ht
    · simp at ht
    · simp only [embedImpl]
      refine (isQueryBoundP_bind (n := 0) (m := 1) (isQueryBoundP_liftM_isRight _)
        fun z _ => ?_).mono le_rfl
      simp
  · rintro (t | e) ht
    · simp [embedImpl]
    · simp at ht

/-- **The standard SUF-CMA game through the chosen-`addrnd` theorem**: the eight terms at the
adversaries of `embedC optRand S`. -/
theorem slhdsa_suf_cma_via_chosenRand (hS : Structural vp prims)
    (S : SignatureAlg.StrongUnforgeableAdversary (realAlg vp prims optRand pkSeedDist)) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S ≤
      bound pkSeedDist (bPrfC pkSeedDist (embedC optRand S)) (bPrfMsgC pkSeedDist (embedC optRand S))
        (bItsrC pkSeedDist (embedC optRand S)) (bOpenPreC pkSeedDist (embedC optRand S))
        (bTcrC pkSeedDist (embedC optRand S))
        (rUd pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) (embedC optRand S)))
        (rPre pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) (embedC optRand S)))
        (rTcr pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) (embedC optRand S))) :=
  (strongAdvantage_eq_embedC optRand S).le.trans (slhdsa_suf_cma_chosenRand hS _)

end ChosenRand

end Reduction
