import Reduction.MultiUserPrfHop
import Reduction.SufHopMsg

/-!
# The multi-user `PRF_msg` hop

After `stepPRF_mu` every user's secret values come from its own uniform table (`tableAlg`).  This
file replaces every user's randomizer `R = PRF_msg(SK.prf, opt_rand, M)` by a lazily sampled
random function of `(user, opt_rand, M)`, at the cost of one multi-user PRF advantage.

* `g2MU n A` — the multi-user game `G2`: every user has an independent `PK.seed` and table, user
  `j`'s signature on `M` uses `R` from one lazily sampled random function at
  `(j, opt_rand, M)`, and the forger wins by a fresh valid multi-user forgery;
* `bMsgMU n A` — the distinguisher: it draws every user's `PK.seed` and table, takes user `j`'s
  randomizer from the oracle at `(j, (opt_rand, M))`, and outputs the multi-user SUF-CMA bit;
* `stepPRFmsg_mu` — `Adv_MU(muAlg tableAlg n, A) ≤ Pr[g2MU n A] + Adv^{n-PRF}(bMsgMU n A)`;
* `mu_prf_hops` — both PRF hops together:
  `Adv_MU(muAlg realAlg n, A) ≤ Pr[g2MU n A] + Adv^{n-PRF}(bMU n A) + Adv^{n-PRF}(bMsgMU n A)`.
-/

open OracleComp OracleSpec ENNReal SLHDSA SLHDSA.Security

namespace Reduction

namespace MultiUser

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
variable {optRand : PublicKeyCore prims.core → ProbComp prims.Y}
  {pkSeedDist : ProbComp prims.PkSeed}

variable (prims) in
/-- The oracle interface of the multi-user `PRF_msg` game. -/
abbrev MsgSpec (n : ℕ) := PRFScheme.PRFOracleSpec (Fin n × (prims.Y × List Byte)) prims.Y

variable (prims) in
/-- The cache of the lazily sampled multi-user randomizer. -/
abbrev MsgCache (n : ℕ) : Type := ((Fin n × (prims.Y × List Byte)) →ₒ prims.Y).QueryCache

variable (vp prims) in
/-- The public key of a user with seed `u.1` and table `u.2`. -/
def pkOfT (u : prims.PkSeed × SecretTable vp prims) : PublicKeyCore prims.core :=
  idealPk vp prims u.2 u.1

variable (vp pkSeedDist) in
/-- One user's oracle-free key material in `G1`: `PK.seed` and the table. -/
noncomputable def seedTbl : ProbComp (prims.PkSeed × SecretTable vp prims) := do
  let s ← pkSeedDist
  let tbl ← sampleTable vp prims
  pure (s, tbl)

/-! ## The distinguisher -/

/-- User `j`'s randomizer at `d = (opt_rand, M)`, from the oracle. -/
def qryMsg (n j : ℕ) (d : prims.Y × List Byte) : OracleComp (MsgSpec prims n) prims.Y :=
  if h : j < n then PRFScheme.functionQuery (⟨j, h⟩, d) else pure default

variable (optRand) in
/-- The distinguisher's answer to the signing request `(j, M)`. -/
noncomputable def signMsgO (n : ℕ) (users : List (prims.PkSeed × SecretTable vp prims))
    (im : ℕ × List Byte) :
    OracleComp (MsgSpec prims n) (Option (GeneralScheme.SignatureCore vp prims.core)) :=
  match users[im.1]? with
  | some u => some <$> (do
      let addrnd ← (monadLift (optRand (pkOfT vp prims u)) : OracleComp (MsgSpec prims n) prims.Y)
      let R ← qryMsg n im.1 (addrnd, im.2)
      pure (idealSign vp prims u.2 im.2 (pkOfT vp prims u) R))
  | none => pure none

variable (optRand) in
open scoped Classical in
/-- Everything `bMsgMU n A` does after drawing the users' seeds and tables. -/
noncomputable def restMsg (n : ℕ) (A : MUForger vp prims optRand pkSeedDist n)
    (users : List (prims.PkSeed × SecretTable vp prims)) : OracleComp (MsgSpec prims n) Bool := do
  let z ← (simulateQ ((QueryImpl.ofLift unifSpec (OracleComp (MsgSpec prims n))).liftTarget
      (StateT (MULog vp prims) (OracleComp (MsgSpec prims n))) +
        appendLog ⟨signMsgO optRand n users⟩) (A.main (users.map (pkOfT vp prims)))).run []
  let verified ← (monadLift ((muAlg (tableAlg vp prims optRand pkSeedDist) n).verify
    (users.map (pkOfT vp prims)) z.1.1 z.1.2) : OracleComp (MsgSpec prims n) Bool)
  return !@SignatureAlg.signingLogContains _ _ (fun a b => Classical.propDecidable (a = b))
    (fun a b => Classical.propDecidable (a = b)) z.2 z.1.1 z.1.2 && verified

/-- **The multi-user `PRF_msg` distinguisher.** -/
noncomputable def bMsgMU (n : ℕ) (A : MUForger vp prims optRand pkSeedDist n) :
    OracleComp (MsgSpec prims n) Bool :=
  (liftM (genList (seedTbl vp pkSeedDist) n) : OracleComp (MsgSpec prims n) _) >>=
    restMsg optRand n A

/-! ## Real world -/

section Real

variable {n : ℕ}

/-- The key list of `tableAlg` with `SK.prf`s `ks`. -/
def keysT (ks : List prims.SkPrf) (users : List (prims.PkSeed × SecretTable vp prims)) :
    List (PublicKeyCore prims.core × (SecretTable vp prims × prims.SkPrf)) :=
  List.zipWith (fun k u => (pkOfT vp prims u, (u.2, k))) ks users

theorem map_fst_keysT (ks : List prims.SkPrf) (users : List (prims.PkSeed × SecretTable vp prims))
    (h : ks.length = users.length) :
    (keysT ks users).map Prod.fst = users.map (pkOfT vp prims) := by
  refine List.ext_getElem? fun j => ?_
  simp only [keysT, List.getElem?_map, List.getElem?_zipWith]
  by_cases hj : j < users.length
  · rw [List.getElem?_eq_getElem (h ▸ hj), List.getElem?_eq_getElem hj]
    rfl
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    rfl

theorem simulateQ_signMsgO (ks : List prims.SkPrf) (users : List (prims.PkSeed × SecretTable vp prims))
    (hks : ks.length = n) (hu : users.length = n) (im : ℕ × List Byte) :
    simulateQ (Tables.fnImpl ((listPrf (msgPrf vp prims) n).eval ks))
        (signMsgO optRand n users im) =
      (muAlg (tableAlg vp prims optRand pkSeedDist) n).sign (users.map (pkOfT vp prims))
        (keysT ks users) im := by
  unfold signMsgO
  simp only [muAlg, keysT, List.getElem?_zipWith]
  by_cases hj : im.1 < n
  · rw [List.getElem?_eq_getElem (hu ▸ hj), List.getElem?_eq_getElem (hks ▸ hj)]
    simp [qryMsg, hj, tableAlg, listPrf, msgPrf, SLHDSA.msgPrfScheme, pkOfT,
      List.getElem?_eq_getElem (hks ▸ hj), Tables.simulateQ_fnImpl_liftM]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
    simp

theorem simulateQ_restMsg (ks : List prims.SkPrf)
    (users : List (prims.PkSeed × SecretTable vp prims)) (hks : ks.length = n)
    (hu : users.length = n) (A : MUForger vp prims optRand pkSeedDist n) :
    simulateQ (Tables.fnImpl ((listPrf (msgPrf vp prims) n).eval ks)) (restMsg optRand n A users) =
      bodyOn (tableAlg vp prims optRand pkSeedDist) n (keysT ks users) A.main := by
  unfold restMsg bodyOn
  simp only [simulateQ_bind, simulateQ_pure]
  rw [map_fst_keysT ks users (hks.trans hu.symm),
    simulateQ_fnImpl_run_appendLog _ _ _ (simulateQ_signMsgO ks users hks hu),
    ← runWithSigningOracle_eq_appendLog']
  refine bind_congr fun z => ?_
  rw [Tables.simulateQ_fnImpl_liftM]

/-- **Real world** of the multi-user `PRF_msg` game at `bMsgMU n A`: the multi-user experiment
against `tableAlg`. -/
theorem prfReal_bMsgMU (A : MUForger vp prims optRand pkSeedDist n) :
    𝒟[(listPrf (msgPrf vp prims) n).prfRealExperiment (bMsgMU n A)] =
      𝒟[SignatureAlg.strongUnforgeableExperiment
        (sigAlg := muAlg (tableAlg vp prims optRand pkSeedDist) n) ⟨A.main⟩] := by
  rw [strongUnforgeableExperiment_muAlg]
  unfold PRFScheme.prfRealExperiment
  calc _ = 𝒟[genList ($ᵗ prims.SkPrf) n >>= fun ks =>
        genList (seedTbl vp pkSeedDist) n >>= fun users =>
          bodyOn (tableAlg vp prims optRand pkSeedDist) n (keysT ks users) A.main] := by
        refine evalDist_bind_congr_of_support _ _ _ fun ks hks => ?_
        change 𝒟[simulateQ (Tables.fnImpl ((listPrf (msgPrf vp prims) n).eval ks)) _] = _
        unfold bMsgMU
        rw [simulateQ_bind, Tables.simulateQ_fnImpl_liftM]
        refine evalDist_bind_congr_of_support _ _ _ fun users hu => ?_
        rw [simulateQ_restMsg ks users (mem_support_genList _ n ks hks).1
          (mem_support_genList _ n users hu).1]
    _ = 𝒟[genList (do
          let k ← $ᵗ prims.SkPrf
          let u ← seedTbl vp pkSeedDist
          pure (pkOfT vp prims u, (u.2, k))) n >>= fun keys =>
          bodyOn (tableAlg vp prims optRand pkSeedDist) n keys A.main] :=
        evalDist_genList_zipWith ($ᵗ prims.SkPrf) (seedTbl vp pkSeedDist)
          (fun k u => (pkOfT vp prims u, (u.2, k))) n
          (fun keys => bodyOn (tableAlg vp prims optRand pkSeedDist) n keys A.main)
    _ = _ := by
        rw [genKeys_eq_genList]
        refine evalDist_genList_congr (fun {_} => ?_) n _
        rw [OracleComp.evalDist_bind_bind_swap]
        simp only [seedTbl, tableAlg, bind_assoc, pure_bind]
        rfl

end Real

/-! ## The multi-user game `G2` -/

/-- User `j`'s randomizer at `d = (opt_rand, M)`: a lazily sampled random function of `(j, d)`. -/
noncomputable def randR (n j : ℕ) (d : prims.Y × List Byte) :
    StateT (MsgCache prims n) ProbComp prims.Y :=
  if h : j < n then ((Fin n × (prims.Y × List Byte)) →ₒ prims.Y).randomOracle (⟨j, h⟩, d)
  else pure default

variable (optRand) in
/-- The signature returned to the request `(j, M)` in `G2`. -/
noncomputable def sigR (n : ℕ) (users : List (prims.PkSeed × SecretTable vp prims))
    (im : ℕ × List Byte) :
    StateT (MsgCache prims n) ProbComp (Option (GeneralScheme.SignatureCore vp prims.core)) :=
  match users[im.1]? with
  | some u => some <$> (do
      let addrnd ← (monadLift (optRand (pkOfT vp prims u)) :
        StateT (MsgCache prims n) ProbComp prims.Y)
      let R ← randR n im.1 (addrnd, im.2)
      pure (idealSign vp prims u.2 im.2 (pkOfT vp prims u) R))
  | none => pure none

variable (optRand) in
/-- The oracles of `G2`: uniform sampling, and signing by `sigR` with the returned pair
recorded. -/
noncomputable def g2Impl (n : ℕ) (users : List (prims.PkSeed × SecretTable vp prims)) :
    QueryImpl (unifSpec + ((ℕ × List Byte) →ₒ Option (GeneralScheme.SignatureCore vp prims.core)))
      (StateT (MULog vp prims × MsgCache prims n) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget
      (StateT (MULog vp prims × MsgCache prims n) ProbComp) +
    QueryImpl.mk (spec := (ℕ × List Byte) →ₒ Option (GeneralScheme.SignatureCore vp prims.core))
      (m := StateT (MULog vp prims × MsgCache prims n) ProbComp) fun im =>
        StateT.mk fun st : MULog vp prims × MsgCache prims n => do
          let (σ, c) ← (sigR optRand n users im).run st.2
          pure (σ, (st.1 ++ [(⟨im, σ⟩ : (_ : ℕ × List Byte) ×
            Option (GeneralScheme.SignatureCore vp prims.core))], c))

open scoped Classical in
/-- **Game `G2` for `n` users.** -/
noncomputable def g2MU (n : ℕ) (A : MUForger vp prims optRand pkSeedDist n) : ProbComp Bool := do
  let users ← genList (seedTbl vp pkSeedDist) n
  let z ← (simulateQ (g2Impl optRand n users) (A.main (users.map (pkOfT vp prims)))).run ([], ∅)
  let verified ← (muAlg (tableAlg vp prims optRand pkSeedDist) n).verify
    (users.map (pkOfT vp prims)) z.1.1 z.1.2
  return !@SignatureAlg.signingLogContains _ _ (fun a b => Classical.propDecidable (a = b))
    (fun a b => Classical.propDecidable (a = b)) z.2.1 z.1.1 z.1.2 && verified

/-! ## Ideal world -/

section Ideal

variable {n : ℕ}

theorem romSim_qryMsg (j : ℕ) (d : prims.Y × List Byte) :
    simulateQ (PRFScheme.prfIdealQueryImpl (D := Fin n × (prims.Y × List Byte)) (R := prims.Y))
        (qryMsg n j d) = randR n j d := by
  unfold qryMsg randR
  split
  · simp [PRFScheme.functionQuery, PRFScheme.prfIdealQueryImpl]
  · simp

theorem romSim_signMsgO (users : List (prims.PkSeed × SecretTable vp prims)) (im : ℕ × List Byte) :
    simulateQ (PRFScheme.prfIdealQueryImpl (D := Fin n × (prims.Y × List Byte)) (R := prims.Y))
        (signMsgO optRand n users im) = sigR optRand n users im := by
  unfold signMsgO sigR PRFScheme.prfIdealQueryImpl
  cases users[im.1]? with
  | none => simp
  | some u =>
    simp only [simulateQ_map, simulateQ_bind, simulateQ_pure]
    congr 1
    refine StateT.ext fun c => ?_
    simp only [StateT.run_bind]
    rw [OracleSpec.simulateQ_romImpl_liftM_run]
    simp only [StateT.run_monadLift, monadLift_self, bind_map_left, bind_assoc, pure_bind]
    refine bind_congr fun addrnd => ?_
    rw [← romSim_qryMsg]
    rfl

theorem flatten_eq_g2Impl (users : List (prims.PkSeed × SecretTable vp prims)) :
    ((PRFScheme.prfIdealQueryImpl (D := Fin n × (prims.Y × List Byte)) (R := prims.Y)).mapStateTBase
      ((QueryImpl.ofLift unifSpec (OracleComp (MsgSpec prims n))).liftTarget
          (StateT (MULog vp prims) (OracleComp (MsgSpec prims n))) +
        appendLog ⟨signMsgO optRand n users⟩)).flattenStateT = g2Impl optRand n users := by
  ext t : 1
  cases t with
  | inl k =>
    refine StateT.ext fun st => ?_
    simp only [QueryImpl.flattenStateT, QueryImpl.mapStateTBase, g2Impl, QueryImpl.add_apply_inl,
      QueryImpl.liftTarget_apply, StateT.run_mk]
    simp [PRFScheme.prfIdealQueryImpl, Functor.map_map]
    rfl
  | inr im =>
    refine StateT.ext fun st => ?_
    simp only [QueryImpl.flattenStateT, QueryImpl.mapStateTBase, g2Impl, QueryImpl.add_apply_inr,
      StateT.run_mk]
    simp [run_appendLog_apply, romSim_signMsgO]

/-- **Ideal world** of the multi-user `PRF_msg` game at `bMsgMU n A` is `g2MU n A`. -/
theorem prfIdeal_bMsgMU (A : MUForger vp prims optRand pkSeedDist n) :
    PRFScheme.prfIdealExperiment (bMsgMU n A) = g2MU n A := by
  unfold PRFScheme.prfIdealExperiment bMsgMU g2MU
  rw [simulateQ_bind]
  refine (roSim.run'_liftM_bind _ _ _ ∅).trans (bind_congr fun users => ?_)
  unfold restMsg
  simp only [simulateQ_bind, simulateQ_pure, StateT.run'_eq, StateT.run_bind]
  rw [OracleComp.simulateQ_mapStateTBase_run_eq_map_flattenStateT, flatten_eq_g2Impl]
  simp only [map_bind, bind_map_left]
  refine bind_congr fun z => ?_
  unfold PRFScheme.prfIdealQueryImpl
  rw [OracleSpec.simulateQ_romImpl_liftM_run]
  simp

end Ideal

/-! ## The hops -/

/-- **Multi-user `PRF_msg` hop.** -/
theorem stepPRFmsg_mu (n : ℕ) (A : MUForger vp prims optRand pkSeedDist n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
        (sigAlg := muAlg (tableAlg vp prims optRand pkSeedDist) n) ⟨A.main⟩ ≤
      𝒟[g2MU n A] {true} + (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n A) := by
  simp only [SignatureAlg.strongUnforgeableAdvantage, ProbCompRuntime.probComp_evalDist]
  rw [← prfReal_bMsgMU, ← prfIdeal_bMsgMU, PRFScheme.prfAdvantage]
  exact MeasureTheory.Measure.apply_true_le_add_boolDist _ _

/-- **Both PRF hops for `n` users**, each at the cost of one multi-user PRF advantage. -/
theorem mu_prf_hops (hS : Structural vp prims) (n : ℕ)
    (A : MUForger vp prims optRand pkSeedDist n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp A ≤
      𝒟[g2MU n A] {true} + (listPrf (skPrf vp prims) n).prfAdvantage (bMU n A) +
        (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n A) := by
  calc _ ≤ _ := stepPRF_mu hS n A
    _ ≤ _ := by gcongr; exact stepPRFmsg_mu n A
    _ = _ := add_right_comm _ _ _

end MultiUser

end Reduction

#print axioms Reduction.MultiUser.stepPRFmsg_mu
#print axioms Reduction.MultiUser.mu_prf_hops
