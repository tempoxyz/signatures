import Reduction.MultiUserProblems

/-!
# The multi-user ITSR branch

`bItsrMU n A` is one ITSR adversary for all `n` users. It draws every user's `PK.seed` and table
itself and runs the multi-user forger in the shape of `g2MU`. User `j`'s randomizer on
`(opt_rand, M)` is reused from a cache on a repeat, and is otherwise a fresh ITSR target on
`(PK.seed_j, PK.root_j, M)`. Its output is the forgery's `(R*, (PK.seed_j, PK.root_j, M*))`.

* `fst_combined`: the run of `bItsrMU` inside the ITSR game, with the transcript forgotten, is the
  run of `g2MU`. A fresh ITSR key and a fresh random-oracle answer are both uniform.
* `combined_inv`: along the run, every signature in the log, and every cached randomizer, is an
  ITSR target, and every ITSR target comes from a signature in the log.
* `itsr_mu`: `Pr[g2MUW n A (atUser evItsr)] ≤ Adv^ITSR(bItsrMU n A) + seedColl pkSeedDist n`.

The forgery wins ITSR unless its `(R*, (PK.seed_j, PK.root_j, M*))` is a target. Pair freshness
excludes a target of user `j` itself, so a target of another user `i` with the same key is left,
and then two users have the same `PK.seed`.
-/

open OracleComp OracleSpec ENNReal SLHDSA SLHDSA.Security

namespace Reduction

namespace MultiUser

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
  [Inhabited prims.PkSeed]
variable {optRand : PublicKeyCore prims.core → ProbComp prims.Y}
  {pkSeedDist : ProbComp prims.PkSeed}

/-! ## The adversary -/

/-- User `j`'s randomizer at `d = (opt_rand, M)` in `bItsrMU`: the cached value, or a fresh ITSR
target on `(PK.seed_j, PK.root_j, M)`, cached. -/
def itsrR (n j : ℕ) (u : prims.PkSeed × SecretTable vp prims) (d : prims.Y × List Byte) :
    StateT (MsgCache prims n) (OracleComp (itsrSpec prims)) prims.Y :=
  if h : j < n then StateT.mk fun c =>
    match c (⟨j, h⟩, d) with
    | some r => pure (r, c)
    | none => do
      let r ← ((itsrSpec prims).query (Sum.inr (u.1, (pkOfT vp prims u).pkRoot, d.2)) :
        OracleComp (itsrSpec prims) prims.Y)
      pure (r, c.cacheQuery (⟨j, h⟩, d) r)
  else pure default

variable (optRand) in
/-- The signature `bItsrMU` returns to the request `(j, M)`. -/
noncomputable def sigB (n : ℕ) (users : Users vp prims) (im : ℕ × List Byte) :
    StateT (MsgCache prims n) (OracleComp (itsrSpec prims))
      (Option (GeneralScheme.SignatureCore vp prims.core)) :=
  match users[im.1]? with
  | some u => some <$> (do
      let addrnd ← (monadLift (liftM (optRand (pkOfT vp prims u)) :
        OracleComp (itsrSpec prims) prims.Y) : StateT (MsgCache prims n)
          (OracleComp (itsrSpec prims)) prims.Y)
      let R ← itsrR n im.1 u (addrnd, im.2)
      pure (idealSign vp prims u.2 im.2 (pkOfT vp prims u) R))
  | none => pure none

variable (optRand) in
/-- The oracles `bItsrMU` runs the forger against. -/
noncomputable def implB (n : ℕ) (users : Users vp prims) :
    QueryImpl (unifSpec + ((ℕ × List Byte) →ₒ Option (GeneralScheme.SignatureCore vp prims.core)))
      (StateT (MULog vp prims × MsgCache prims n) (OracleComp (itsrSpec prims))) :=
  (QueryImpl.ofLift unifSpec (OracleComp (itsrSpec prims))).liftTarget
      (StateT (MULog vp prims × MsgCache prims n) (OracleComp (itsrSpec prims))) +
    QueryImpl.mk (spec := (ℕ × List Byte) →ₒ Option (GeneralScheme.SignatureCore vp prims.core))
      (m := StateT (MULog vp prims × MsgCache prims n) (OracleComp (itsrSpec prims))) fun im =>
        StateT.mk fun st : MULog vp prims × MsgCache prims n => do
          let (σ, c) ← (sigB optRand n users im).run st.2
          pure (σ, (st.1 ++ [(⟨im, σ⟩ : (_ : ℕ × List Byte) ×
            Option (GeneralScheme.SignatureCore vp prims.core))], c))

/-- The ITSR candidate of a forgery. -/
def candOf (users : Users vp prims) (z : MUOut vp prims) : prims.Y × ItsrIn prims :=
  match users[z.1.1.1]?, z.1.2 with
  | some u, some s => (s.randomness, (u.1, (pkOfT vp prims u).pkRoot, z.1.1.2))
  | _, _ => (default, (default, default, z.1.1.2))

/-- **The multi-user ITSR adversary.** -/
noncomputable def bItsrMU (n : ℕ) (A : MUForger vp prims optRand pkSeedDist n) :
    KeyedHash.ITSRAdversary (itsrProblem vp prims) where
  main := do
    let users ← (liftM (genList (seedTbl vp pkSeedDist) n) :
      OracleComp (itsrSpec prims) (Users vp prims))
    let z ← (simulateQ (implB optRand n users) (A.main (users.map (pkOfT vp prims)))).run ([], ∅)
    return candOf users (z.1, z.2.1)

/-! ## Forgetting the transcript gives `g2MU` -/

section Marginal

variable (n : ℕ) (users : Users vp prims)

theorem fst_itsrR (j : ℕ) (u : prims.PkSeed × SecretTable vp prims) (d : prims.Y × List Byte)
    (c : MsgCache prims n) (tg : KeyedHash.ITSRTranscript prims.Y (ItsrIn prims)) :
    (fun p => p.1) <$> (simulateQ (KeyedHash.ITSROracles (itsrProblem vp prims))
      ((itsrR n j u d).run c)).run tg = (randR n j d).run c := by
  unfold itsrR randR
  split
  · rename_i h
    rw [randomOracle.run_eq]
    simp only [StateT.run_mk]
    cases c (⟨j, h⟩, d) with
    | some r => simp
    | none =>
      simp only [simulateQ_bind, simulateQ_pure, StateT.run_bind]
      erw [simulateQ_spec_query]
      simp [KeyedHash.ITSROracles, itsrProblem, hmsgFamily]
  · simp

theorem fst_sigB (im : ℕ × List Byte) (c : MsgCache prims n)
    (tg : KeyedHash.ITSRTranscript prims.Y (ItsrIn prims)) :
    (fun p => p.1) <$> (simulateQ (KeyedHash.ITSROracles (itsrProblem vp prims))
      ((sigB optRand n users im).run c)).run tg = (sigR optRand n users im).run c := by
  unfold sigB sigR
  cases users[im.1]? with
  | none => simp
  | some u =>
    simp only [StateT.run_map, StateT.run_bind, simulateQ_map, simulateQ_bind, StateT.run_map]
    simp
    erw [simulateQ_itsr_liftM_run]
    simp only [bind_map_left]
    refine bind_congr fun addrnd => ?_
    rw [← fst_itsrR n im.1 u (addrnd, im.2) c tg, Functor.map_map]

theorem fst_step (t : ℕ ⊕ (ℕ × List Byte)) (st : MULog vp prims × MsgCache prims n)
    (tg : KeyedHash.ITSRTranscript prims.Y (ItsrIn prims)) :
    (fun p => p.1) <$> (simulateQ (KeyedHash.ITSROracles (itsrProblem vp prims))
      ((implB optRand n users t).run st)).run tg = (g2Impl optRand n users t).run st := by
  rcases t with k | im
  · have h := simulateQ_itsr_liftM_run (vp := vp) (prims := prims)
      (liftM (unifSpec.query k) : ProbComp _) tg
    simp only [implB, g2Impl]
    erw [QueryImpl.add_apply_inl, QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply_run,
      QueryImpl.liftTarget_apply_run]
    simp only [QueryImpl.ofLift_apply, simulateQ_map, StateT.run_map]
    erw [h]
    simp
  · show (fun p => p.1) <$> (simulateQ (KeyedHash.ITSROracles (itsrProblem vp prims))
        ((sigB optRand n users im).run st.2 >>= fun x =>
          pure (x.1, (st.1 ++ [(⟨im, x.1⟩ : (_ : ℕ × List Byte) ×
            Option (GeneralScheme.SignatureCore vp prims.core))], x.2)))).run tg =
      ((sigR optRand n users im).run st.2 >>= fun x =>
        pure (x.1, (st.1 ++ [(⟨im, x.1⟩ : (_ : ℕ × List Byte) ×
          Option (GeneralScheme.SignatureCore vp prims.core))], x.2)))
    rw [simulateQ_bind, StateT.run_bind, map_bind, ← fst_sigB n users im st.2 tg, bind_map_left]
    refine bind_congr fun x => ?_
    simp

theorem fst_combined {α : Type}
    (oa : OracleComp (unifSpec + ((ℕ × List Byte) →ₒ
      Option (GeneralScheme.SignatureCore vp prims.core))) α)
    (st : MULog vp prims × MsgCache prims n)
    (tg : KeyedHash.ITSRTranscript prims.Y (ItsrIn prims)) :
    (fun p => p.1) <$> (simulateQ (KeyedHash.ITSROracles (itsrProblem vp prims))
      ((simulateQ (implB optRand n users) oa).run st)).run tg =
      (simulateQ (g2Impl optRand n users) oa).run st := by
  induction oa using OracleComp.inductionOn generalizing st tg with
  | pure x => simp
  | query_bind t k ih =>
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind, map_bind]
    simp only [ih]
    rw [← fst_step n users t st tg, bind_map_left]

end Marginal

/-! ## The transcript invariant -/

section Inv

variable (n : ℕ) (users : Users vp prims)

theorem itsrR_support (j : ℕ) (hj : j < n) (u : prims.PkSeed × SecretTable vp prims)
    (d : prims.Y × List Byte) (c : MsgCache prims n)
    (tg : KeyedHash.ITSRTranscript prims.Y (ItsrIn prims)) :
    ∀ x ∈ support ((simulateQ (KeyedHash.ITSROracles (itsrProblem vp prims))
      ((itsrR n j u d).run c)).run tg),
      (c (⟨j, hj⟩, d) = some x.1.1 ∧ x.1.2 = c ∧ x.2 = tg) ∨
      (x.1.2 = c.cacheQuery (⟨j, hj⟩, d) x.1.1 ∧
        x.2 = tg ++ [(x.1.1, (u.1, (pkOfT vp prims u).pkRoot, d.2))]) := by
  intro x hx
  unfold itsrR at hx
  simp only [hj, ↓reduceDIte, StateT.run_mk] at hx
  cases hc : c (⟨j, hj⟩, d) with
  | some r =>
    simp only [hc] at hx
    simp at hx
    subst hx
    exact Or.inl ⟨rfl, rfl, rfl⟩
  | none =>
    simp only [hc, simulateQ_bind, simulateQ_pure, StateT.run_bind] at hx
    erw [simulateQ_spec_query] at hx
    simp [KeyedHash.ITSROracles, itsrProblem, hmsgFamily] at hx
    obtain ⟨y, rfl⟩ := hx
    exact Or.inr ⟨rfl, rfl⟩

theorem sigB_support (hlen : users.length = n) (im : ℕ × List Byte) (c : MsgCache prims n)
    (tg : KeyedHash.ITSRTranscript prims.Y (ItsrIn prims)) :
    ∀ x ∈ support ((simulateQ (KeyedHash.ITSROracles (itsrProblem vp prims))
      ((sigB optRand n users im).run c)).run tg),
      (users[im.1]? = none ∧ x.1.1 = none ∧ x.1.2 = c ∧ x.2 = tg) ∨
      ∃ u, ∃ hj : im.1 < n, ∃ a R, users[im.1]? = some u ∧
        x.1.1 = some (idealSign vp prims u.2 im.2 (pkOfT vp prims u) R) ∧
        ((c (⟨im.1, hj⟩, (a, im.2)) = some R ∧ x.1.2 = c ∧ x.2 = tg) ∨
          (x.1.2 = c.cacheQuery (⟨im.1, hj⟩, (a, im.2)) R ∧
            x.2 = tg ++ [(R, (u.1, (pkOfT vp prims u).pkRoot, im.2))])) := by
  intro x hx
  unfold sigB at hx
  cases hu : users[im.1]? with
  | none =>
    simp only [hu] at hx
    simp at hx
    subst hx
    exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
  | some u =>
    have hj : im.1 < n := hlen ▸ (List.getElem?_eq_some_iff.1 hu).1
    simp only [hu, StateT.run_map, StateT.run_bind, simulateQ_map, simulateQ_bind] at hx
    simp at hx
    erw [simulateQ_itsr_liftM_run] at hx
    simp at hx
    obtain ⟨a, -, R, c', tg', hy, rfl⟩ := hx
    right
    refine ⟨u, hj, a, R, rfl, rfl, ?_⟩
    exact itsrR_support n im.1 hj u (a, im.2) c tg ((R, c'), tg') hy

/-- The invariant of `bItsrMU` inside the ITSR game: every signature in the log, and every cached
randomizer, is an ITSR target of its user, and every target comes from a logged signature. -/
def CombInv (st : MULog vp prims × MsgCache prims n)
    (tg : KeyedHash.ITSRTranscript prims.Y (ItsrIn prims)) : Prop :=
  (∀ e ∈ st.1, ∀ s, e.2 = some s → ∀ u, users[e.1.1]? = some u →
      (s.randomness, (u.1, (pkOfT vp prims u).pkRoot, e.1.2)) ∈ tg) ∧
  (∀ x ∈ tg, ∃ e ∈ st.1, ∃ s u, e.2 = some s ∧ users[e.1.1]? = some u ∧
      x = (s.randomness, (u.1, (pkOfT vp prims u).pkRoot, e.1.2))) ∧
  (∀ (k : Fin n × (prims.Y × List Byte)) r, st.2 k = some r → ∀ u, users[k.1.val]? = some u →
      (r, (u.1, (pkOfT vp prims u).pkRoot, k.2.2)) ∈ tg)

theorem randomness_idealSign (u : prims.PkSeed × SecretTable vp prims) (m : List Byte)
    (R : prims.Y) : (idealSign vp prims u.2 m (pkOfT vp prims u) R).randomness = R := by
  unfold pkOfT
  exact col_idealSign_randomness _ _ _ _

theorem step_inv (hlen : users.length = n) (t : ℕ ⊕ (ℕ × List Byte))
    (st : MULog vp prims × MsgCache prims n)
    (tg : KeyedHash.ITSRTranscript prims.Y (ItsrIn prims)) (h : CombInv n users st tg) :
    ∀ x ∈ support ((simulateQ (KeyedHash.ITSROracles (itsrProblem vp prims))
      ((implB optRand n users t).run st)).run tg), CombInv n users x.1.2 x.2 := by
  intro x hx
  rcases t with k | im
  · have h' := simulateQ_itsr_liftM_run (vp := vp) (prims := prims)
      (liftM (unifSpec.query k) : ProbComp _) tg
    simp only [implB] at hx
    erw [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply_run] at hx
    simp only [QueryImpl.ofLift_apply, simulateQ_map, StateT.run_map] at hx
    erw [h'] at hx
    simp at hx
    obtain ⟨_, rfl⟩ := hx
    exact h
  · change x ∈ support ((simulateQ (KeyedHash.ITSROracles (itsrProblem vp prims))
        ((sigB optRand n users im).run st.2 >>= fun x =>
          pure (x.1, (st.1 ++ [(⟨im, x.1⟩ : (_ : ℕ × List Byte) ×
            Option (GeneralScheme.SignatureCore vp prims.core))], x.2)))).run tg) at hx
    rw [simulateQ_bind, StateT.run_bind] at hx
    simp at hx
    obtain ⟨σ, c', tg', hp, rfl⟩ := hx
    obtain ⟨h1, h2, h3⟩ := h
    rcases sigB_support n users hlen im st.2 tg ((σ, c'), tg') hp with
      ⟨hu, hσ, hc, htg⟩ | ⟨u, hj, a, R, hu, hσ, ⟨hc, hc', htg⟩ | ⟨hc', htg⟩⟩
    · dsimp only at hσ hc htg ⊢
      subst hσ hc htg
      refine ⟨fun e he s hs u hu' => ?_, fun x hx => ?_, h3⟩
      · rcases List.mem_append.1 he with he | he
        · exact h1 e he s hs u hu'
        · rw [List.mem_singleton] at he; subst he; cases hs
      · obtain ⟨e, he, rest⟩ := h2 x hx
        exact ⟨e, List.mem_append_left _ he, rest⟩
    · dsimp only at hσ hc' htg ⊢
      subst hσ hc' htg
      refine ⟨fun e he s hs u' hu' => ?_, fun x hx => ?_, h3⟩
      · rcases List.mem_append.1 he with he | he
        · exact h1 e he s hs u' hu'
        · rw [List.mem_singleton] at he
          subst he
          simp only [Option.some.injEq] at hs
          subst hs
          rw [hu] at hu'
          cases hu'
          rw [randomness_idealSign]
          exact h3 (⟨im.1, hj⟩, (a, im.2)) R hc u hu
      · obtain ⟨e, he, rest⟩ := h2 x hx
        exact ⟨e, List.mem_append_left _ he, rest⟩
    · dsimp only at hσ hc' htg ⊢
      subst hσ hc' htg
      refine ⟨fun e he s hs u' hu' => ?_, fun x hx => ?_, fun k r hk u' hu' => ?_⟩
      · rcases List.mem_append.1 he with he | he
        · exact List.mem_append_left _ (h1 e he s hs u' hu')
        · rw [List.mem_singleton] at he
          subst he
          simp only [Option.some.injEq] at hs
          subst hs
          rw [hu] at hu'
          cases hu'
          rw [randomness_idealSign]
          exact List.mem_append_right _ (List.mem_singleton_self _)
      · rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨e, he, rest⟩ := h2 x hx
          exact ⟨e, List.mem_append_left _ he, rest⟩
        · rw [List.mem_singleton] at hx
          subst hx
          refine ⟨_, List.mem_append_right _ (List.mem_singleton_self _), _, u, rfl, hu, ?_⟩
          rw [randomness_idealSign]
      · by_cases hk' : k = (⟨im.1, hj⟩, (a, im.2))
        · subst hk'
          rw [QueryCache.cacheQuery_self] at hk
          simp only [Option.some.injEq] at hk
          subst hk
          rw [hu] at hu'
          cases hu'
          exact List.mem_append_right _ (List.mem_singleton_self _)
        · dsimp only at hk
          rw [QueryCache.cacheQuery_of_ne (cache := st.2) R hk'] at hk
          exact List.mem_append_left _ (h3 k r hk u' hu')

theorem run_inv (hlen : users.length = n) {α : Type}
    (oa : OracleComp (unifSpec + ((ℕ × List Byte) →ₒ
      Option (GeneralScheme.SignatureCore vp prims.core))) α)
    (st : MULog vp prims × MsgCache prims n)
    (tg : KeyedHash.ITSRTranscript prims.Y (ItsrIn prims)) (h : CombInv n users st tg) :
    ∀ x ∈ support ((simulateQ (KeyedHash.ITSROracles (itsrProblem vp prims))
      ((simulateQ (implB optRand n users) oa).run st)).run tg), CombInv n users x.1.2 x.2 := by
  induction oa using OracleComp.inductionOn generalizing st tg with
  | pure x => intro z hz; simp at hz; subst hz; exact h
  | query_bind t k ih =>
    intro z hz
    simp only [simulateQ_bind, simulateQ_spec_query, StateT.run_bind] at hz
    obtain ⟨y, hy, hz⟩ := (mem_support_bind_iff _ _ _).1 hz
    exact ih y.1.1 y.1.2 y.2 (step_inv n users hlen t st tg h y hy) z hz

/-! ## A pair-fresh `itsr` forgery wins ITSR, unless two users share a seed -/

theorem eq_of_nodup_map {i k : ℕ} {a b : prims.PkSeed × SecretTable vp prims}
    (hnd : (users.map Prod.fst).Nodup) (hi : users[i]? = some a) (hk : users[k]? = some b)
    (h : a.1 = b.1) : i = k := by
  have hi' : (users.map Prod.fst)[i]? = some a.1 := by simp [hi]
  have hk' : (users.map Prod.fst)[k]? = some b.1 := by simp [hk]
  have hlt : i < (users.map Prod.fst).length := (List.getElem?_eq_some_iff.1 hi').1
  exact (hnd.getElem?_inj hlt).1 (by rw [hi', hk', h])

theorem mem_userLog_of_mem (j : ℕ) (log : MULog vp prims) (m : List Byte)
    (s : GeneralScheme.SignatureCore vp prims.core)
    (he : (⟨(j, m), some s⟩ : (_ : ℕ × List Byte) ×
      Option (GeneralScheme.SignatureCore vp prims.core)) ∈ log) :
    (m, default, s.randomness) ∈ userLog j log :=
  List.mem_filterMap.2 ⟨_, he, by simp⟩

/-- **The deterministic core of the multi-user ITSR branch.** -/
theorem wins_or_coll (z : MUOut vp prims) (c : MsgCache prims n)
    (tg : KeyedHash.ITSRTranscript prims.Y (ItsrIn prims)) (hinv : CombInv n users (z.2, c) tg)
    (h : atUser evItsr users z = true) :
    (itsrProblem vp prims).Wins tg (candOf users z) ∨ ¬ (users.map Prod.fst).Nodup := by
  obtain ⟨h1, h2, -⟩ := hinv
  obtain ⟨⟨⟨j, m⟩, σ⟩, log⟩ := z
  unfold atUser at h
  dsimp only at h h1 h2
  cases hu : users[j]? with
  | none => rw [hu] at h; simp at h
  | some u =>
    cases σ with
    | none => rw [hu] at h; simp at h
    | some s =>
      rw [hu] at h
      dsimp only at h
      unfold evItsr pairFresh at h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨hfresh, hc⟩ := h
      unfold candOf
      simp only [hu]
      by_cases hnd : (users.map Prod.fst).Nodup
      · left
        refine ⟨fun hmem => ?_, fun i hi => ?_⟩
        · obtain ⟨e, he, s', u', hs', hu', heq⟩ := h2 _ hmem
          simp only [Prod.mk.injEq] at heq
          obtain ⟨hR, hseed, -, hm⟩ := heq
          have hj : e.1.1 = j := eq_of_nodup_map users hnd hu' hu hseed.symm
          obtain ⟨⟨j', m'⟩, σ'⟩ := e
          dsimp only at hj hs' hm hR
          subst hj hs' hm
          refine hfresh ?_
          unfold G2Log.signed
          refine List.mem_map.2 ⟨_, mem_userLog_of_mem j' log m s' he, ?_⟩
          rw [hR]
        · have hcl := classify_itsr _ _ m s _ hc i hi
          unfold openedLeaves G2Log.signed at hcl
          rw [List.mem_flatMap] at hcl
          obtain ⟨e', he', hi'⟩ := hcl
          obtain ⟨e, he, rfl⟩ := List.mem_map.1 he'
          obtain ⟨s', hs'mem, hR⟩ := mem_userLog j log e he
          have ht := h1 _ hs'mem s' rfl u hu
          rw [← hR] at ht
          exact List.mem_flatMap.2 ⟨_, ht, hi'⟩
      · exact Or.inr hnd

end Inv

/-! ## The bound -/

section Bound

variable (n : ℕ) (A : MUForger vp prims optRand pkSeedDist n)

/-- The run of `bItsrMU n A` inside the ITSR game, with the users. -/
noncomputable def itsrJoint : ProbComp (Users vp prims ×
    ((((ℕ × List Byte) × Option (GeneralScheme.SignatureCore vp prims.core)) ×
      (MULog vp prims × MsgCache prims n)) × KeyedHash.ITSRTranscript prims.Y (ItsrIn prims))) := do
  let users ← genList (seedTbl vp pkSeedDist) n
  let p ← (simulateQ (KeyedHash.ITSROracles (itsrProblem vp prims))
    ((simulateQ (implB optRand n users) (A.main (users.map (pkOfT vp prims)))).run ([], ∅))).run []
  pure (users, p)

theorem bItsrMU_run : (bItsrMU n A).run = itsrJoint n A >>= fun w =>
    pure (candOf w.1 (w.2.1.1, w.2.1.2.1), w.2.2) := by
  unfold KeyedHash.ITSRAdversary.run bItsrMU itsrJoint
  simp only [simulateQ_bind, StateT.run_bind, simulateQ_pure, StateT.run_pure, bind_assoc,
    pure_bind]
  erw [simulateQ_itsr_liftM_run]
  simp only [bind_map_left]

theorem muJoint_eq_itsrJoint :
    muJoint n A = itsrJoint n A >>= fun w => pure (w.1, (w.2.1.1, w.2.1.2.1)) := by
  unfold muJoint itsrJoint
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun users => ?_
  rw [← fst_combined n users (A.main (users.map (pkOfT vp prims))) ([], ∅) [], bind_map_left]

theorem itsrJoint_inv : ∀ w ∈ support (itsrJoint n A),
    CombInv n w.1 w.2.1.2 w.2.2 := by
  intro w hw
  unfold itsrJoint at hw
  simp only [mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hw
  obtain ⟨users, hus, p, hp, rfl⟩ := hw
  have hlen := (mem_support_genList _ n users hus).1
  refine run_inv n users hlen _ ([], ∅) [] ⟨(fun e he => by cases he), (fun x hx => by cases hx),
    (fun k r hk => ?_)⟩ p hp
  simp at hk

theorem seedTbl_fst : ∀ [MeasurableSpace prims.PkSeed],
    𝒟[Prod.fst <$> seedTbl (prims := prims) vp pkSeedDist] = 𝒟[pkSeedDist] := by
  intro _
  unfold seedTbl
  simp only [map_bind, map_pure]
  conv_rhs => rw [← bind_pure pkSeedDist]
  exact evalDist_bind_congr_of_support _ _ _ fun s _ => evalDist_bind_const _ _

theorem pr_drop_users (b : Users vp prims → Bool) :
    prTrue (itsrJoint n A >>= fun w => pure (b w.1)) ≤
      prTrue (genList (seedTbl vp pkSeedDist) n >>= fun users => pure (b users)) := by
  unfold itsrJoint
  simp only [bind_assoc, pure_bind]
  exact prTrue_bind_mono _ _ _ fun users _ => prTrue_bind_le_const _ _ _ fun _ _ => le_rfl

theorem pr_seedColl_le :
    prTrue (itsrJoint n A >>= fun w => pure (!decide (w.1.map Prod.fst).Nodup)) ≤
      seedColl pkSeedDist n := by
  refine (pr_drop_users n A (fun users => !decide (users.map Prod.fst).Nodup)).trans
    (le_of_eq ?_)
  unfold seedColl
  have h := evalDist_genList_congr (α := Bool) (seedTbl_fst (vp := vp) (pkSeedDist := pkSeedDist))
    n (fun ss => pure (!decide ss.Nodup))
  rw [genList_map] at h
  unfold prTrue
  rw [← h, bind_map_left]

/-- **Multi-user ITSR branch.** The `itsr` event at the forged user is at most one ITSR advantage
plus the probability that two users share a `PK.seed`. -/
theorem itsr_mu :
    prTrue (g2MUW n A (atUser evItsr)) ≤
      KeyedHash.ITSRAdvantage (bItsrMU n A) + seedColl pkSeedDist n := by
  unfold g2MUW
  rw [muJoint_eq_itsrJoint]
  simp only [bind_assoc, pure_bind]
  refine (prTrue_bind_pure_le_add (itsrJoint n A) _
    (fun w => decide ((itsrProblem vp prims).Wins w.2.2 (candOf w.1 (w.2.1.1, w.2.1.2.1))))
    (fun w => !decide (w.1.map Prod.fst).Nodup) fun w hw h => ?_).trans
    (add_le_add (le_of_eq ?_) (pr_seedColl_le n A))
  · rcases wins_or_coll n w.1 (w.2.1.1, w.2.1.2.1) w.2.1.2.2 w.2.2 (itsrJoint_inv n A w hw) h
      with h | h
    · exact Or.inl (decide_eq_true h)
    · exact Or.inr (by simpa using h)
  · rw [KeyedHash.ITSRAdvantage_eq_evalDist_experiment]
    unfold KeyedHash.ITSRExperiment
    rw [bItsrMU_run]
    simp only [bind_assoc, pure_bind]
    rfl

end Bound

end MultiUser

end Reduction

#print axioms Reduction.MultiUser.itsr_mu
