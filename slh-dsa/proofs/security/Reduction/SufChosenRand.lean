import Reduction.SufChosenRandG2

/-!
# SUF-CMA of SLH-DSA when the caller chooses `opt_rand`

The compat API `SigningKey::slh_sign_internal(msg, opt_rand)` takes `opt_rand` (FIPS 205's
`addrnd`) from the caller; signing computes `R = PRF_msg(SK.prf, addrnd, M')`.  The theorems of
`Reduction.Suf` draw `addrnd` from a fixed distribution.  Here the forger picks it adaptively on
every query.

**Game** (`realExpC`).  Key generation as in `internalAlg` (`PK.seed ← pkSeedDist`, `SK.seed`,
`SK.prf` uniform); the forger `B : CForger vp prims` gets `pk` and may ask for signatures on any
pairs `(M, addrnd)`, answered by FIPS 205 Algorithm 19 `signInternal M sk addrnd` (deterministic:
a repeated `(M, addrnd)` gets the same signature).  The log records the returned pairs
`(M, σ)`, *without* `addrnd`.  The forger wins with `(M*, σ*)` if `σ*` verifies for `M*` under
`pk` and `(M*, σ*)` is not a returned pair (`sufC`).  So a signature returned for `(M, a)` does
not count as fresh when replayed for `(M, a')`.  `sufAdvC pkSeedDist B` is the success
probability.

**Result** (`slhdsa_suf_cma_chosenRand`):

`sufAdvC pkSeedDist B ≤ bound pkSeedDist (bPrfC B) (bPrfMsgC B) (bItsrC B) (bOpenPreC B)
    (bTcrC B) (rUd (bWotsC B)) (rPre (bWotsC B)) (rTcr (bWotsC B))`,

the same eight assumption terms as `slhdsa_suf_cma`, each at an adversary built from `B` and
running it once.

**Proof.**  Two PRF hops (`stepPRFC`, `stepPRFmsgC`) lead to game `G2'`
(`Reduction.SufChosenRandG2`), where `R` is a lazily sampled random function of `(M, addrnd)`;
the reduction `bPrfMsgC` queries its `PRF_msg` oracle at `(addrnd, M)` with the forger's own
`addrnd`.  In `G2'` the strong-forgery event is bounded by `g2SufC_le`.  The steering attack
(pick `addrnd` so that every `R` lands on one FORS key) is what `PRF_msg` excludes: after the
hop each new `(M, addrnd)` gets an independent uniform `R` no matter how `addrnd` was chosen,
and the ITSR reduction issues one ITSR target per new pair.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal

namespace Reduction

namespace ChosenRand

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
variable {pkSeedDist : ProbComp prims.PkSeed}

/-! ## The chosen-`addrnd` SUF-CMA game -/

/-- The returned `(message, signature)` pairs, in order (the query's `addrnd` is not recorded). -/
abbrev RetLog (vp : ValidatedParams) (prims : Primitives vp.params) : Type :=
  List (List Byte × GeneralScheme.SignatureCore vp prims.core)

/-- Signing handler of a game or reduction: answer `(M, addrnd)` by `sign`, record `(M, σ)`. -/
def retOracle {m : Type → Type} [Monad m]
    (sign : CQuery prims → m (GeneralScheme.SignatureCore vp prims.core)) :
    QueryImpl (cSignSpec vp prims) (StateT (RetLog vp prims) m) where
  toFun q := do
    let s ← (monadLift (sign q) :
      StateT (RetLog vp prims) m (GeneralScheme.SignatureCore vp prims.core))
    modify (· ++ [(q.1, s)])
    return s

/-- Run a chosen-`addrnd` forger in `ProbComp` against the signing procedure `sign`. -/
noncomputable def runRet (B : CForger vp prims) (pk : PublicKeyCore prims.core)
    (sign : CQuery prims → ProbComp (GeneralScheme.SignatureCore vp prims.core)) :
    ProbComp ((List Byte × GeneralScheme.SignatureCore vp prims.core) × RetLog vp prims) :=
  (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (RetLog vp prims) ProbComp) +
    retOracle sign) (B.main pk)).run []

/-- Run a chosen-`addrnd` forger inside a reduction over `unifSpec + spec`. -/
def runForgerRet {ι : Type} {spec : OracleSpec ι} (B : CForger vp prims)
    (pk : PublicKeyCore prims.core)
    (sign : CQuery prims →
      OracleComp (unifSpec + spec) (GeneralScheme.SignatureCore vp prims.core)) :
    OracleComp (unifSpec + spec)
      ((List Byte × GeneralScheme.SignatureCore vp prims.core) × RetLog vp prims) :=
  (simulateQ
    ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + spec))).liftTarget
        (StateT (RetLog vp prims) (OracleComp (unifSpec + spec))) +
      retOracle sign) (B.main pk)).run []

open scoped Classical in
/-- **The winning check**: `σ*` verifies for `M*`, and `(M*, σ*)` was never returned (whatever
`addrnd` the queries carried). -/
noncomputable def sufC (pk : PublicKeyCore prims.core)
    (f : List Byte × GeneralScheme.SignatureCore vp prims.core) (ret : RetLog vp prims) : Bool :=
  decide (f ∉ ret) && GeneralScheme.verifyInternal vp prims f.1 f.2 pk

variable (pkSeedDist) in
/-- **The SUF-CMA experiment with caller-chosen `opt_rand`** (real scheme): keys as in
`internalAlg`; the query `(M, addrnd)` is answered by `signInternal M sk addrnd`. -/
noncomputable def realExpC (B : CForger vp prims) : ProbComp Bool := do
  let pkSeed ← pkSeedDist
  let skSeed ← $ᵗ prims.SkSeed
  let skPrf ← $ᵗ prims.SkPrf
  let kp := GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed
  let z ← runRet B kp.1 fun q => pure (GeneralScheme.signInternal vp prims q.1 kp.2 q.2)
  return sufC kp.1 z.1 z.2

variable (pkSeedDist) in
/-- Advantage of a chosen-`addrnd` strong forger. -/
noncomputable def sufAdvC (B : CForger vp prims) : ℝ≥0∞ := prTrue (realExpC pkSeedDist B)

omit [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y] in
/-- The game's signing oracle on `(M, addrnd)` is the signing algorithm of `internalAlg` at the
point-mass `opt_rand` source `addrnd`. -/
theorem realSign_eq_internalAlg (pk : PublicKeyCore prims.core) (sk : SecretKeyCore prims.core)
    (q : CQuery prims) :
    (internalAlg vp prims (fun _ => pure q.2) pkSeedDist).sign pk sk q.1 =
      pure (GeneralScheme.signInternal vp prims q.1 sk q.2) := by
  simp [internalAlg]

variable (pkSeedDist) in
/-- Game `G1'`: secrets from a uniform table, `R = PRF_msg(SK.prf, addrnd, M)`. -/
noncomputable def tableExpC (B : CForger vp prims) : ProbComp Bool := do
  let pkSeed ← pkSeedDist
  let tbl ← sampleTable vp prims
  let skPrf ← $ᵗ prims.SkPrf
  let pk := idealPk vp prims tbl pkSeed
  let z ← runRet B pk fun q => pure (idealSign vp prims tbl q.1 pk (prims.PRFmsg skPrf q.2 q.1))
  return sufC pk z.1 z.2

/-! ## Running the forger under a handler -/

/-- Interpreting a reduction's oracles by `impl` turns `runForgerRet` into `runRet`, if `impl`
passes lifted `ProbComp` code through and maps the reduction's signer to `sign'`. -/
theorem runForgerRet_sim {ι : Type} {spec : OracleSpec ι}
    (impl : QueryImpl (unifSpec + spec) ProbComp)
    (hl : ∀ {β : Type} (ob : ProbComp β),
      simulateQ impl (monadLift ob : OracleComp (unifSpec + spec) β) = ob)
    (B : CForger vp prims) (pk : PublicKeyCore prims.core)
    (sign : CQuery prims →
      OracleComp (unifSpec + spec) (GeneralScheme.SignatureCore vp prims.core))
    (sign' : CQuery prims → ProbComp (GeneralScheme.SignatureCore vp prims.core))
    (hsign : ∀ q, simulateQ impl (sign q) = sign' q) :
    simulateQ impl (runForgerRet B pk sign) = runRet B pk sign' := by
  unfold runForgerRet runRet
  generalize B.main pk = oa
  suffices h : ∀ s : RetLog vp prims, simulateQ impl ((simulateQ
      ((QueryImpl.ofLift unifSpec (OracleComp (unifSpec + spec))).liftTarget
          (StateT (RetLog vp prims) (OracleComp (unifSpec + spec))) +
        retOracle sign) oa).run s) =
      (simulateQ ((QueryImpl.ofLift unifSpec ProbComp).liftTarget
        (StateT (RetLog vp prims) ProbComp) + retOracle sign') oa).run s from h []
  induction oa using OracleComp.inductionOn with
  | pure x => intro s; simp
  | query_bind t k ih =>
    intro s
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    rcases t with n | q
    · have h1 := hl (liftM (unifSpec.query n) : ProbComp _)
      simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, StateT.run_monadLift,
        simulateQ_bind, bind_assoc, pure_bind, simulateQ_pure]
      erw [h1]
      simp only [QueryImpl.ofLift_apply]
      refine bind_congr fun u => ?_
      exact ih u s
    · simp only [QueryImpl.add_apply_inr, retOracle, StateT.run_bind, StateT.run_monadLift,
        simulateQ_bind, bind_assoc, pure_bind, monadLift_self, StateT.run_modify,
        StateT.run_pure, simulateQ_pure, hsign]
      refine bind_congr fun σ => ?_
      exact ih σ _

/-! ## The `PRF` hop (`G0' → G1'`) -/

/-- Public-hash queries inside the PRF distinguisher are evaluated by `prims`. -/
@[reducible] def prfQC (prims : Primitives vp.params) : HasQuery (publicHashSpec prims.core)
    (OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y)) :=
  ⟨fun q => pure (PublicHash.impl prims q)⟩

/-- Public-hash queries in `ProbComp` are evaluated by `prims`. -/
@[reducible] def probQC (prims : Primitives vp.params) :
    HasQuery (publicHashSpec prims.core) ProbComp :=
  ⟨fun q => pure (PublicHash.impl prims q)⟩

attribute [local instance] prfQC probQC

/-- The signer of `bPrfC`: secrets from the `PRF` oracle, `R = PRF_msg(SK.prf, addrnd, M)` with
the forger's `addrnd`. -/
noncomputable def prfSignC (pk : PublicKeyCore prims.core) (skPrf : prims.SkPrf)
    (q : CQuery prims) :
    OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y)
      (GeneralScheme.SignatureCore vp prims.core) :=
  GeneralScheme.signInternalWithSecretRandomizerM (vp := vp) prims.core
    (fun a => PRFScheme.functionQuery (pk.pkSeed, a)) q.1 pk.pkSeed pk.pkRoot
    (prims.PRFmsg skPrf q.2 q.1)

/-- Everything `bPrfC B` does after sampling `PK.seed`. -/
noncomputable def bRestC (B : CForger vp prims) (pkSeed : prims.PkSeed) :
    OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y) Bool := do
  let skPrf ← (monadLift ($ᵗ prims.SkPrf : ProbComp prims.SkPrf) :
    OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y) prims.SkPrf)
  let root ← (GeneralScheme.keygenInternalWithSecretM (vp := vp) prims.core
    (fun a => PRFScheme.functionQuery (pkSeed, a)) pkSeed :
    OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y) prims.Y)
  let z ← runForgerRet B ⟨pkSeed, root⟩ (prfSignC ⟨pkSeed, root⟩ skPrf)
  return sufC ⟨pkSeed, root⟩ z.1 z.2

variable (pkSeedDist) in
/-- **The `PRF` distinguisher** built from a chosen-`addrnd` forger: draws `PK.seed` and
`SK.prf`, reads every WOTS+/FORS secret from its oracle, runs the forger once answering
`(M, addrnd)` honestly, and outputs the strong-forgery bit `sufC`. -/
noncomputable def bPrfC (B : CForger vp prims) : SkPrfAdv prims :=
  ((liftM pkSeedDist : OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y)
    prims.PkSeed) >>= bRestC B :
    OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y) Bool)

/-- `fnImpl h` as a public-hash-preserving monad morphism. -/
noncomputable def fnHomC (h : prims.PkSeed × Adrs → prims.Y) :
    HasQuery.QueryHom (publicHashSpec prims.core)
      (OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y)) ProbComp :=
  { toMonadHom := simulateQ' (Tables.fnImpl h)
    map_query' := fun q => by
      change simulateQ (Tables.fnImpl h) (pure (PublicHash.impl prims q)) =
        pure (PublicHash.impl prims q)
      exact simulateQ_pure _ _ }

theorem free_applyC {α : Type} (oa : OracleComp (publicHashSpec prims.core) α) :
    (HasQuery.QueryHom.ofSimulateQ (spec := publicHashSpec prims.core)
      (m := ProbComp)).toMonadHom oa = pure (simulateQ (PublicHash.impl prims) oa) := by
  have hImpl : HasQuery.toQueryImpl (spec := publicHashSpec prims.core) (m := ProbComp) =
      (PublicHash.impl prims).liftTarget ProbComp := by
    ext q : 1
    rfl
  rw [HasQuery.QueryHom.ofSimulateQ_apply, hImpl, simulateQ_liftTarget]
  rfl

theorem keygen_simC (h : prims.PkSeed × Adrs → prims.Y) (pkSeed : prims.PkSeed) :
    simulateQ (Tables.fnImpl h)
      (GeneralScheme.keygenInternalWithSecretM (vp := vp) prims.core
        (fun a => PRFScheme.functionQuery (pkSeed, a)) pkSeed :
        OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y) prims.Y) =
      pure (simulateQ (PublicHash.impl prims)
        (GeneralScheme.keygenInternalWithSecretM (vp := vp) prims.core
          (fun a => pure (h (pkSeed, a))) pkSeed :
          OracleComp (publicHashSpec prims.core) prims.Y)) := by
  have h1 := GeneralScheme.keygenInternalWithSecretM_natural (vp := vp) prims.core (fnHomC h)
    (fun a => PRFScheme.functionQuery (pkSeed, a)) (fun a => pure (h (pkSeed, a)))
    (fun a _ => Tables.simulateQ_fnImpl_functionQuery h (pkSeed, a)) pkSeed
  have h2 := GeneralScheme.keygenInternalWithSecretM_natural (vp := vp) prims.core
    (HasQuery.QueryHom.ofSimulateQ (spec := publicHashSpec prims.core) (m := ProbComp))
    (fun a => pure (h (pkSeed, a))) (fun a => pure (h (pkSeed, a)))
    (fun a _ => by simp) pkSeed
  rw [free_applyC] at h2
  exact h1.trans h2.symm

theorem sign_simC (h : prims.PkSeed × Adrs → prims.Y) (pkSeed : prims.PkSeed)
    (msg : List Byte) (pkRoot R : prims.Y) :
    simulateQ (Tables.fnImpl h)
      (GeneralScheme.signInternalWithSecretRandomizerM (vp := vp) prims.core
        (fun a => PRFScheme.functionQuery (pkSeed, a)) msg pkSeed pkRoot R :
        OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y)
          (GeneralScheme.SignatureCore vp prims.core)) =
      pure (simulateQ (PublicHash.impl prims)
        (GeneralScheme.signInternalWithSecretRandomizerM (vp := vp) prims.core
          (fun a => pure (h (pkSeed, a))) msg pkSeed pkRoot R :
          OracleComp (publicHashSpec prims.core) (GeneralScheme.SignatureCore vp prims.core))) := by
  have h1 := GeneralScheme.signInternalWithSecretRandomizerM_natural (vp := vp) prims.core
    (fnHomC h)
    (fun a => PRFScheme.functionQuery (pkSeed, a)) (fun a => pure (h (pkSeed, a)))
    (fun a _ => Tables.simulateQ_fnImpl_functionQuery h (pkSeed, a)) msg pkSeed pkRoot R
  have h2 := GeneralScheme.signInternalWithSecretRandomizerM_natural (vp := vp) prims.core
    (HasQuery.QueryHom.ofSimulateQ (spec := publicHashSpec prims.core) (m := ProbComp))
    (fun a => pure (h (pkSeed, a))) (fun a => pure (h (pkSeed, a)))
    (fun a _ => by simp) msg pkSeed pkRoot R
  rw [free_applyC] at h2
  exact h1.trans h2.symm

/-- `bRestC` under a provider function `h`. -/
theorem rest_simC (B : CForger vp prims) (h : prims.PkSeed × Adrs → prims.Y)
    (pkSeed : prims.PkSeed) :
    simulateQ (Tables.fnImpl h) (bRestC B pkSeed) = (do
      let skPrf ← $ᵗ prims.SkPrf
      let root := simulateQ (PublicHash.impl prims)
        (GeneralScheme.keygenInternalWithSecretM (vp := vp) prims.core
          (fun a => pure (h (pkSeed, a))) pkSeed : OracleComp (publicHashSpec prims.core) prims.Y)
      let z ← runRet B ⟨pkSeed, root⟩ fun q => pure (simulateQ (PublicHash.impl prims)
        (GeneralScheme.signInternalWithSecretRandomizerM (vp := vp) prims.core
          (fun a => pure (h (pkSeed, a))) q.1 pkSeed root (prims.PRFmsg skPrf q.2 q.1) :
          OracleComp (publicHashSpec prims.core) (GeneralScheme.SignatureCore vp prims.core)))
      pure (sufC ⟨pkSeed, root⟩ z.1 z.2)) := by
  unfold bRestC
  simp only [simulateQ_bind, simulateQ_pure]
  rw [Tables.simulateQ_fnImpl_liftM]
  refine bind_congr fun skPrf => ?_
  rw [keygen_simC, pure_bind]
  have hs : ∀ (root : prims.Y) (q : CQuery prims),
      simulateQ (Tables.fnImpl h) (prfSignC ⟨pkSeed, root⟩ skPrf q) =
        pure (simulateQ (PublicHash.impl prims)
          (GeneralScheme.signInternalWithSecretRandomizerM (vp := vp) prims.core
            (fun a => pure (h (pkSeed, a))) q.1 pkSeed root (prims.PRFmsg skPrf q.2 q.1) :
            OracleComp (publicHashSpec prims.core) (GeneralScheme.SignatureCore vp prims.core))) :=
    fun root q => sign_simC h pkSeed q.1 root _
  rw [runForgerRet_sim (Tables.fnImpl h) (fun ob => Tables.simulateQ_fnImpl_liftM h ob) B _ _ _
    (hs _)]

theorem keygenInternal_eqC (k : prims.SkSeed) (skPrf : prims.SkPrf) (pkSeed : prims.PkSeed) :
    GeneralScheme.keygenInternal vp prims k skPrf pkSeed =
      (⟨pkSeed, simulateQ (PublicHash.impl prims)
        (GeneralScheme.keygenInternalWithSecretM (vp := vp) prims.core
          (fun a => pure (prims.PRF pkSeed k a)) pkSeed :
          OracleComp (publicHashSpec prims.core) prims.Y)⟩,
       ⟨k, skPrf, pkSeed, simulateQ (PublicHash.impl prims)
        (GeneralScheme.keygenInternalWithSecretM (vp := vp) prims.core
          (fun a => pure (prims.PRF pkSeed k a)) pkSeed :
          OracleComp (publicHashSpec prims.core) prims.Y)⟩) := by
  unfold GeneralScheme.keygenInternalWithSecretM
  rw [GeneralHypertree.rootWithSecretM_eq_rootM]
  unfold GeneralScheme.keygenInternal GeneralScheme.keygenInternalM Scheme.Program.keygen
  simp only [simulateQ_bind, simulateQ_pure]
  rfl

/-- Real world of the PRF game at `bPrfC B` is the chosen-`addrnd` SUF-CMA game. -/
theorem prfReal_bPrfC (B : CForger vp prims) :
    𝒟[(skPrf vp prims).prfRealExperiment (bPrfC pkSeedDist B)] {true} =
      prTrue (realExpC pkSeedDist B) := by
  have hL : (skPrf vp prims).prfRealExperiment (bPrfC pkSeedDist B) = (do
      let k ← $ᵗ prims.SkSeed
      let pkSeed ← pkSeedDist
      let skPrf ← $ᵗ prims.SkPrf
      let kp := GeneralScheme.keygenInternal vp prims k skPrf pkSeed
      let z ← runRet B kp.1 fun q => pure (GeneralScheme.signInternal vp prims q.1 kp.2 q.2)
      pure (sufC kp.1 z.1 z.2)) := by
    unfold PRFScheme.prfRealExperiment bPrfC
    refine bind_congr fun k => ?_
    change simulateQ (Tables.fnImpl fun d : prims.PkSeed × Adrs => prims.PRF d.1 k d.2) _ = _
    rw [simulateQ_bind, Tables.simulateQ_fnImpl_liftM]
    refine bind_congr fun pkSeed => ?_
    rw [rest_simC]
    refine bind_congr fun skPrf => ?_
    simp only [keygenInternal_eqC]
    have hsign : (fun q : CQuery prims =>
        (pure (simulateQ (PublicHash.impl prims)
          (GeneralScheme.signInternalWithSecretRandomizerM (vp := vp) prims.core
            (fun a => pure (prims.PRF pkSeed k a)) q.1 pkSeed
            (simulateQ (PublicHash.impl prims)
              (GeneralScheme.keygenInternalWithSecretM (vp := vp) prims.core
                (fun a => pure (prims.PRF pkSeed k a)) pkSeed :
                OracleComp (publicHashSpec prims.core) prims.Y))
            (prims.PRFmsg skPrf q.2 q.1) :
            OracleComp (publicHashSpec prims.core) (GeneralScheme.SignatureCore vp prims.core))) : ProbComp _)) =
        fun q => (pure (GeneralScheme.signInternal vp prims q.1
          ⟨k, skPrf, pkSeed, simulateQ (PublicHash.impl prims)
            (GeneralScheme.keygenInternalWithSecretM (vp := vp) prims.core
              (fun a => pure (prims.PRF pkSeed k a)) pkSeed :
              OracleComp (publicHashSpec prims.core) prims.Y)⟩ q.2) : ProbComp _) := by
      funext q
      rw [GeneralScheme.signInternalWithSecretRandomizerM_eq_signInternalWithRandomizerM]
      rfl
    rw [hsign]
  have hR : realExpC pkSeedDist B = (do
      let pkSeed ← pkSeedDist
      let k ← $ᵗ prims.SkSeed
      let skPrf ← $ᵗ prims.SkPrf
      let kp := GeneralScheme.keygenInternal vp prims k skPrf pkSeed
      let z ← runRet B kp.1 fun q => pure (GeneralScheme.signInternal vp prims q.1 kp.2 q.2)
      pure (sufC kp.1 z.1 z.2)) := rfl
  rw [hL, hR, prTrue]
  congr 1
  exact OracleComp.evalDist_bind_bind_swap _ _ _

theorem canonical_of_secretChildC (hb : CanonicalAddressBounds vp.params) {a b : Adrs}
    (hmem : b ∈ constructionAddresses vp) (h : .inl a ∈ childAdrs vp b) :
    a.isCanonical = true := by
  rcases List.mem_append.1 (mem_secretChildren_of_inl_mem_childAdrs hmem h) with h1 | h2
  · obtain ⟨⟨pos, i⟩, -, rfl⟩ := List.mem_map.1 h1
    exact (addressFacts_wotsSkAdrs hb pos i).canonical
  · obtain ⟨b', hb', rfl⟩ := List.mem_map.1 h2
    have hc := (addressFacts_forsLeafAddresses vp hb b' hb').canonical
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := Adrs.fits_of_isCanonical b' hc
    simp [Adrs.isCanonical, forsSkAdrs, Adrs.setTypeAndClear, Adrs.setKeyPairAddress,
      Adrs.setTreeIndex, Adrs.getKeyPairAddress, f1, f2, f4, f6]
    exact ⟨by decide, by decide⟩

/-- The function queries of `bRestC B pkSeed` are at `PK.seed = pkSeed` and canonical
addresses. -/
theorem queriesIn_bRestC (hb : CanonicalAddressBounds vp.params) (B : CForger vp prims)
    (pkSeed : prims.PkSeed) :
    Tables.QueriesIn {d : prims.PkSeed × Adrs | d.1 = pkSeed ∧ d.2.isCanonical = true}
      (bRestC B pkSeed) := by
  set S : Set (prims.PkSeed × Adrs) := {d | d.1 = pkSeed ∧ d.2.isCanonical = true} with hSdef
  have hsecret : ∀ a b, b ∈ constructionAddresses vp → .inl a ∈ childAdrs vp b →
      Tables.QueriesIn S (PRFScheme.functionQuery (pkSeed, a) :
        OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y) prims.Y) :=
    fun a b hmem hab =>
      Tables.queriesIn_functionQuery ⟨rfl, canonical_of_secretChildC hb hmem hab⟩
  unfold bRestC
  refine Tables.queriesIn_bind (Tables.queriesIn_liftM S _) fun skPrf => ?_
  refine Tables.queriesIn_bind ?_ fun root => ?_
  · exact keygenInternalWithSecretM_pred_of_ledger
      (m := OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y))
      (fun {α} oa => Tables.QueriesIn S oa) (fun x => Tables.queriesIn_pure S x)
      (fun oa ob h1 h2 => Tables.queriesIn_bind h1 h2) prims.core hsecret pkSeed
      (fun a _ xs => Tables.queriesIn_pure S _)
  refine Tables.queriesIn_bind ?_ fun z => Tables.queriesIn_pure S _
  unfold runForgerRet
  refine AllQueriesSatisfy.simulateQ_run (P := fun _ => True)
    (allQueriesSatisfy_of_forall (fun _ => trivial) _) (fun t _ s => ?_) []
  cases t with
  | inl n =>
    simp only [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply, StateT.run_monadLift]
    exact Tables.queriesIn_bind (Tables.queriesIn_liftM S (liftM (unifSpec.query n)))
      fun x => Tables.queriesIn_pure S _
  | inr q =>
    simp [retOracle, prfSignC]
    exact signInternalWithSecretRandomizerM_pred_of_ledger
      (m := OracleComp (PRFScheme.PRFOracleSpec (prims.PkSeed × Adrs) prims.Y))
      (fun {α} oa => Tables.QueriesIn S oa) (fun x => Tables.queriesIn_pure S x)
      (fun oa ob h1 h2 => Tables.queriesIn_bind h1 h2) prims.core hsecret q.1 pkSeed root _
      (fun a _ xs => Tables.queriesIn_pure S _) (Tables.queriesIn_pure S _)

/-- Ideal world of the PRF game at `bPrfC B` is `G1'`. -/
theorem prfIdeal_bPrfC (hS : Structural vp prims) (B : CForger vp prims) :
    𝒟[PRFScheme.prfIdealExperiment (bPrfC pkSeedDist B)] {true} =
      prTrue (tableExpC pkSeedDist B) := by
  have key := evalDist_prfIdeal_eq_sampleTable (vp := vp) (prims := prims)
    secIdx_injOn_canonical pkSeedDist id (bRestC B)
    (fun s _ => queriesIn_bRestC hS.bounds B s)
  have hR : tableExpC pkSeedDist B =
      (pkSeedDist >>= fun s => sampleTable vp prims >>= fun tbl =>
        simulateQ (Tables.fnImpl fun d : prims.PkSeed × Adrs => secretOf vp prims tbl d.2)
          (bRestC B s)) := by
    unfold tableExpC
    refine bind_congr fun s => bind_congr fun tbl => ?_
    rw [rest_simC]
    rfl
  rw [prTrue, hR]
  exact congrArg (· {true}) key

/-- **`PRF` hop** (`G0' → G1'`). -/
theorem stepPRFC (hS : Structural vp prims) (B : CForger vp prims) :
    prTrue (realExpC pkSeedDist B) ≤
      prTrue (tableExpC pkSeedDist B) + (skPrf vp prims).prfAdvantage (bPrfC pkSeedDist B) := by
  rw [← prfReal_bPrfC, ← prfIdeal_bPrfC hS, PRFScheme.prfAdvantage]
  exact MeasureTheory.Measure.apply_true_le_add_boolDist _ _

/-! ## The `PRF_msg` hop (`G1' → G2'`) -/

/-- The signer of `bPrfMsgC`: `R` from the `PRF_msg` oracle at `(addrnd, M)`, with the forger's
own `addrnd`. -/
noncomputable def msgSignC (pk : PublicKeyCore prims.core) (tbl : SecretTable vp prims)
    (q : CQuery prims) :
    OracleComp (PRFScheme.PRFOracleSpec (prims.Y × List Byte) prims.Y)
      (GeneralScheme.SignatureCore vp prims.core) := do
  let R ← (PRFScheme.functionQuery (q.2, q.1) :
    OracleComp (PRFScheme.PRFOracleSpec (prims.Y × List Byte) prims.Y) prims.Y)
  return idealSign vp prims tbl q.1 pk R

variable (pkSeedDist) in
/-- **The `PRF_msg` distinguisher** built from a chosen-`addrnd` forger: draws `PK.seed` and the
table, runs the forger once answering `(M, addrnd)` with the randomizer its oracle returns at
`(addrnd, M)`, and outputs the strong-forgery bit `sufC`. -/
noncomputable def bPrfMsgC (B : CForger vp prims) : MsgPrfAdv prims :=
  ((do
    let pkSeed ← (monadLift pkSeedDist :
      OracleComp (PRFScheme.PRFOracleSpec (prims.Y × List Byte) prims.Y) prims.PkSeed)
    let tbl ← (monadLift (sampleTable vp prims) :
      OracleComp (PRFScheme.PRFOracleSpec (prims.Y × List Byte) prims.Y) (SecretTable vp prims))
    let pk := idealPk vp prims tbl pkSeed
    let z ← runForgerRet B pk (msgSignC pk tbl)
    return sufC pk z.1 z.2) :
    OracleComp (PRFScheme.PRFOracleSpec (prims.Y × List Byte) prims.Y) Bool)

/-- Real world of the `PRF_msg` game at `bPrfMsgC B` is `G1'`. -/
theorem prfReal_bPrfMsgC (B : CForger vp prims) :
    𝒟[(msgPrf vp prims).prfRealExperiment (bPrfMsgC pkSeedDist B)] {true} =
      prTrue (tableExpC pkSeedDist B) := by
  have hlift : ∀ (k : prims.SkPrf) {β : Type} (ob : ProbComp β),
      simulateQ ((msgPrf vp prims).prfRealQueryImpl k)
        (monadLift ob :
          OracleComp (PRFScheme.PRFOracleSpec (prims.Y × List Byte) prims.Y) β) = ob :=
    fun k _ ob => PRFScheme.simulateQ_prfRealQueryImpl_liftComp _ k ob
  have hL : (msgPrf vp prims).prfRealExperiment (bPrfMsgC pkSeedDist B) = (do
      let k ← $ᵗ prims.SkPrf
      let pkSeed ← pkSeedDist
      let tbl ← sampleTable vp prims
      let pk := idealPk vp prims tbl pkSeed
      let z ← runRet B pk fun q => pure (idealSign vp prims tbl q.1 pk (prims.PRFmsg k q.2 q.1))
      pure (sufC pk z.1 z.2)) := by
    unfold PRFScheme.prfRealExperiment bPrfMsgC
    refine bind_congr fun k => ?_
    simp only [simulateQ_bind, simulateQ_pure]
    rw [hlift, hlift]
    refine bind_congr fun pkSeed => bind_congr fun tbl => ?_
    rw [runForgerRet_sim _ (hlift k) B _ _
      (fun q => pure (idealSign vp prims tbl q.1 (idealPk vp prims tbl pkSeed)
        (prims.PRFmsg k q.2 q.1)))
      (fun q => by simp [msgSignC, msgPrfScheme])]
  have hR : tableExpC pkSeedDist B = (do
      let pkSeed ← pkSeedDist
      let tbl ← sampleTable vp prims
      let k ← $ᵗ prims.SkPrf
      let pk := idealPk vp prims tbl pkSeed
      let z ← runRet B pk fun q => pure (idealSign vp prims tbl q.1 pk (prims.PRFmsg k q.2 q.1))
      pure (sufC pk z.1 z.2)) := rfl
  rw [hL, hR, prTrue]
  congr 1
  refine (OracleComp.evalDist_bind_bind_swap _ _ _).trans ?_
  refine evalDist_bind_congr_of_support _ _ _ fun pkSeed _ => ?_
  exact OracleComp.evalDist_bind_bind_swap _ _ _

/-- The random-oracle cache determined by a `G2'` transcript: the point `(addrnd, M)` holds the
randomizer of the first transcript entry with that pair. -/
def cacheOfC (log : G2Log prims) : ((prims.Y × List Byte) →ₒ prims.Y).QueryCache :=
  OracleSpec.QueryCache.ofFn fun d : prims.Y × List Byte =>
    (log.find? (fun e => decide (e.1 = d.2 ∧ e.2.1 = d.1))).map (·.2.2)

theorem cacheOfC_apply (log : G2Log prims) (d : prims.Y × List Byte) :
    cacheOfC log d = (log.find? (fun e => decide (e.1 = d.2 ∧ e.2.1 = d.1))).map (·.2.2) := rfl

/-- One lazy-randomizer step is one random-oracle step on the transcript's cache. -/
theorem lazyRandomizer_stepC (log : G2Log prims) (m : List Byte) (a : prims.Y) :
    (fun R => (R, cacheOfC (log ++ [(m, a, R)]))) <$> lazyRandomizer log m a =
      (((prims.Y × List Byte) →ₒ prims.Y).randomOracle (a, m)).run (cacheOfC log) := by
  rw [randomOracle.run_eq]
  unfold lazyRandomizer
  have hp : (fun e : List Byte × prims.Y × prims.Y => decide (e.1 = m ∧ e.2.1 = a)) =
      fun x => decide (x.1 = m) && decide (x.2.1 = a) := by funext x; simp
  rw [hp]
  cases h : log.find? (fun x => decide (x.1 = m) && decide (x.2.1 = a)) with
  | some e =>
    have hc : cacheOfC log (a, m) = some e.2.2 := by simp [cacheOfC_apply, h]
    simp only [hc, map_pure]
    congr 2
    refine OracleSpec.QueryCache.ext fun d => ?_
    simp only [cacheOfC_apply, List.find?_append]
    by_cases hd : d = (a, m)
    · subst hd; simp [h]
    · have hn : ¬ (m = d.2 ∧ a = d.1) := fun hh => hd (Prod.ext hh.2.symm hh.1.symm)
      simp [hn]
  | none =>
    have hc : cacheOfC log (a, m) = none := by simp [cacheOfC_apply, h]
    simp only [hc]
    rw [map_eq_bind_pure_comp]
    refine bind_congr fun R => ?_
    simp only [Function.comp]
    congr 2
    refine OracleSpec.QueryCache.ext fun d => ?_
    by_cases hd : d = (a, m)
    · subst hd
      simp [cacheOfC_apply, List.find?_append, h]
    · have hn : ¬ (m = d.2 ∧ a = d.1) := fun hh => hd (Prod.ext hh.2.symm hh.1.symm)
      rw [OracleSpec.QueryCache.cacheQuery_of_ne _ _ hd]
      simp [cacheOfC_apply, List.find?_append, hn]

/-- The returned pairs of a `G2'` transcript. -/
def retOf (tbl : SecretTable vp prims) (pk : PublicKeyCore prims.core) (log : G2Log prims) :
    RetLog vp prims :=
  log.map fun e => (e.1, idealSign vp prims tbl e.1 pk e.2.2)

/-- Running the forger inside `bPrfMsgC` under the lazy random oracle is the `G2'` run, with
the returned pairs and the cache read off the transcript. -/
theorem idealRun_eqC (B : CForger vp prims) (pk : PublicKeyCore prims.core)
    (tbl : SecretTable vp prims) :
    (simulateQ (PRFScheme.prfIdealQueryImpl (D := prims.Y × List Byte) (R := prims.Y))
        (runForgerRet B pk (msgSignC pk tbl))).run ∅ =
      (fun z => ((z.1, retOf tbl pk z.2), cacheOfC z.2)) <$> g2RunC B tbl pk := by
  unfold runForgerRet g2RunC g2RunWithC
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT]
  have h := OracleComp.map_run_simulateQ_eq_of_query_map_eq
    (g2ImplC pk (fun m R => idealSign vp prims tbl m pk R))
    ((PRFScheme.prfIdealQueryImpl (D := prims.Y × List Byte) (R := prims.Y)).mapStateTBase
      (QueryImpl.liftTarget (StateT (RetLog vp prims)
          (OracleComp (PRFScheme.PRFOracleSpec (prims.Y × List Byte) prims.Y)))
        (QueryImpl.ofLift unifSpec
          (OracleComp (PRFScheme.PRFOracleSpec (prims.Y × List Byte) prims.Y))) +
        retOracle (msgSignC pk tbl))).flattenStateT
    (fun log : G2Log prims => (retOf tbl pk log, cacheOfC log)) ?_ (B.main pk) []
  · refine (congrArg (Functor.map (fun z : _ × (RetLog vp prims ×
        ((prims.Y × List Byte) →ₒ prims.Y).QueryCache) => ((z.1, z.2.1), z.2.2))) h).symm.trans ?_
    simp [Functor.map_map]
  · intro t s
    have hl : ∀ {β : Type} (ob : ProbComp β),
        (simulateQ (PRFScheme.prfIdealQueryImpl (D := prims.Y × List Byte) (R := prims.Y))
          (monadLift ob :
            OracleComp (PRFScheme.PRFOracleSpec (prims.Y × List Byte) prims.Y) β)).run
            (cacheOfC s) = (·, cacheOfC s) <$> ob :=
      fun ob => OracleSpec.simulateQ_romImpl_liftM_run ob (cacheOfC s)
    cases t with
    | inl n =>
      simp [QueryImpl.flattenStateT, QueryImpl.mapStateTBase]
      refine Eq.trans ?_ (congrArg (Functor.map _) (hl (liftM (unifSpec.query n))).symm)
      simp [Functor.map_map]
    | inr q =>
      simp [QueryImpl.flattenStateT, QueryImpl.mapStateTBase, retOracle, msgSignC, chosenOf,
        g2SignOracle, retOf]
      refine Eq.trans ?_ (congrArg (Functor.map _) (lazyRandomizer_stepC s q.1 q.2))
      simp [Functor.map_map]

/-- The final check `sufC` read off a `G2'` transcript is the strong-forgery event `sufWin`. -/
theorem sufC_retOf (pkSeed : prims.PkSeed) (tbl : SecretTable vp prims) (z : G2Out vp prims) :
    sufC (idealPk vp prims tbl pkSeed) z.1 (retOf tbl (idealPk vp prims tbl pkSeed) z.2) =
      sufWin pkSeed tbl z := rfl

/-- Ideal world of the `PRF_msg` game at `bPrfMsgC B` is `G2'` with the strong-forgery check. -/
theorem prfIdeal_bPrfMsgC (B : CForger vp prims) :
    𝒟[PRFScheme.prfIdealExperiment (bPrfMsgC pkSeedDist B)] {true} =
      prTrue (g2WithC pkSeedDist B sufWin) := by
  have hL : PRFScheme.prfIdealExperiment (bPrfMsgC pkSeedDist B) =
      g2WithC pkSeedDist B sufWin := by
    unfold PRFScheme.prfIdealExperiment bPrfMsgC g2WithC
    have hl : ∀ {β : Type} (ob : ProbComp β)
        (c : ((prims.Y × List Byte) →ₒ prims.Y).QueryCache),
        (simulateQ (PRFScheme.prfIdealQueryImpl (D := prims.Y × List Byte) (R := prims.Y))
          (monadLift ob :
            OracleComp (PRFScheme.PRFOracleSpec (prims.Y × List Byte) prims.Y) β)).run c =
          (·, c) <$> ob :=
      fun ob c => OracleSpec.simulateQ_romImpl_liftM_run ob c
    simp only [simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind, map_bind, hl,
      bind_map_left]
    refine bind_congr fun pkSeed => bind_congr fun tbl => ?_
    rw [idealRun_eqC B (idealPk vp prims tbl pkSeed) tbl]
    simp [sufC_retOf]
  rw [hL, prTrue]

/-- **`PRF_msg` hop** (`G1' → G2'`). -/
theorem stepPRFmsgC (B : CForger vp prims) :
    prTrue (tableExpC pkSeedDist B) ≤
      prTrue (g2WithC pkSeedDist B sufWin) +
        (msgPrf vp prims).prfAdvantage (bPrfMsgC pkSeedDist B) := by
  rw [← prfReal_bPrfMsgC, ← prfIdeal_bPrfMsgC, PRFScheme.prfAdvantage]
  exact MeasureTheory.Measure.apply_true_le_add_boolDist _ _

/-! ## The theorem -/

/-- **SUF-CMA of SLH-DSA with caller-chosen `opt_rand` (FIPS 205 internal algorithms).**

For every strong forger `B` that picks `addrnd` on each signing query `(M, addrnd)` and wins by
outputting a valid `(M*, σ*)` that the oracle never returned (freshness ignores `addrnd`):

`Adv(B) ≤ Adv^{PRF}_{PRF}(bPrfC B) + Adv^{PRF}_{PRF_msg}(bPrfMsgC B) + Adv^{ITSR}_{H_msg}(bItsrC B)
   + Adv^{SM-OpenPRE}_{F}(bOpenPreC B) + Adv^{SM-TCR}_{Thash}(bTcrC B)
   + (w-2)·Adv^{SM-UD}_{F}(rUd (bWotsC B)) + Adv^{SM-PRE}_{F}(rPre (bWotsC B))
   + Adv^{SM-TCR}_{F}(rTcr (bWotsC B))`.

The same eight assumption terms as `slhdsa_suf_cma`, the same games (`skPrf`, `msgPrf`,
`itsrProblem`, `forsOpenPreProblem`, `tcrProblem`, `wotsUdProblem`, `wotsPreProblem`,
`wotsTcrProblem`), and the same reduction programs with the forger's signing queries answered at
the forger's own `addrnd`; each adversary runs `B` exactly once.  The eager-table caveat of
`slhdsa_suf_cma` applies unchanged (`bPrfMsgC`, `bItsrC`, `bOpenPreC`, `bTcrC`, `bWotsC` sample
the `2^256`-cell table; no running-time claim). -/
theorem slhdsa_suf_cma_chosenRand (hS : Structural vp prims) (B : CForger vp prims) :
    sufAdvC pkSeedDist B ≤
      bound pkSeedDist (bPrfC pkSeedDist B) (bPrfMsgC pkSeedDist B) (bItsrC pkSeedDist B)
        (bOpenPreC pkSeedDist B) (bTcrC pkSeedDist B)
        (rUd pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B))
        (rPre pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B))
        (rTcr pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B)) := by
  have h1 := stepPRFC (pkSeedDist := pkSeedDist) hS B
  have h2 := stepPRFmsgC (pkSeedDist := pkSeedDist) B
  have h3 := g2SufC_le (pkSeedDist := pkSeedDist) hS B
  unfold sufAdvC
  calc prTrue (realExpC pkSeedDist B)
      ≤ (g2BoundC pkSeedDist B + (msgPrf vp prims).prfAdvantage (bPrfMsgC pkSeedDist B)) +
          (skPrf vp prims).prfAdvantage (bPrfC pkSeedDist B) :=
        h1.trans (add_le_add (h2.trans (add_le_add h3 le_rfl)) le_rfl)
    _ = _ := by
        unfold bound g2BoundC
        ring

end ChosenRand

end Reduction
