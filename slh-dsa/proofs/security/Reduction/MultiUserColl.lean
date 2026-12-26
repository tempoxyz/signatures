import Reduction.MultiUserItsr

/-!
# The multi-user collision branch

`bTcrMU n A` is one adversary against `n`-instance SM-DT-TCR (`tcrN`, `MultiUserProblems.lean`)
for all `n` users.

* `choose` draws every user's table and submits each user's honest structure as challenge
  targets, tagged with the user's index. This is `bTcr`'s choose phase once per user, before
  any seed is known.
* `forge` receives the `n` seeds, runs the multi-user forger in the shape of `g2MU`, and names
  the target the forgery's verification collides with.

`coll_mu`: `Pr[g2MUW n A (atUser evColl)] ≤ Adv^{n-TCR}(bTcrMU n A)`.
-/

open OracleComp OracleSpec ENNReal SLHDSA SLHDSA.Security TweakableHash

namespace Reduction

namespace MultiUser

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
  [Inhabited prims.PkSeed]
variable {optRand : PublicKeyCore prims.core → ProbComp prims.Y}
  {pkSeedDist : ProbComp prims.PkSeed}

variable (vp prims pkSeedDist) in
/-- `n`-instance SM-DT-TCR on the whole `Thash`, cap `n · tcrTargets`. -/
abbrev tcrMU (n : ℕ) := tcrN (tcrProblem vp prims pkSeedDist) n

variable (vp prims pkSeedDist) in
/-- The oracle interface of the `choose` phase. -/
abbrev SpecN (n : ℕ) := unifSpec + (SM_DT_TCR_challengeSpec (Fin n × prims.AdrsKey)
  (List prims.Y) prims.Y + collectionSpec (tcrMU vp prims pkSeedDist n).thColl)

/-- Tag a call of user `i`. -/
def tagC {n : ℕ} (i : Fin n) (c : prims.AdrsKey × List prims.Y) :
    (Fin n × prims.AdrsKey) × List prims.Y := ((i, c.1), c.2)

/-! ## One user's honest structure against the `n`-instance challenge oracle -/

section Block

variable (n : ℕ)

/-- Route user `i`'s hash calls to the challenge oracle at tweak `(i, ·)`. -/
noncomputable def tagImpl (i : Fin n) :
    QueryImpl (thSpec prims) (OracleComp (SpecN vp prims pkSeedDist n)) where
  toFun t := do
    let r ← ((SpecN vp prims pkSeedDist n).query (Sum.inr (Sum.inl ((i, t.1), t.2))) :
      OracleComp (SpecN vp prims pkSeedDist n) (Option prims.Y))
    pure (r.getD default)

/-- The challenge oracle at tweak `(i, ·)`, as a handler of `thSpec`. -/
noncomputable def chalImplN (i : Fin n) (ss : List prims.PkSeed) :
    QueryImpl (thSpec prims)
      (StateT (SM_DT_TCR_State (Fin n × prims.AdrsKey) (List prims.Y)) ProbComp) where
  toFun t := do
    let r ← SM_DT_TCR_challengeOracle (tcrMU vp prims pkSeedDist n) ss ((i, t.1), t.2)
    pure (r.getD default)

theorem simulateQ_tagImpl (i : Fin n) (ss : List prims.PkSeed) {α : Type}
    (P : OracleComp (thSpec prims) α) :
    simulateQ (SM_DT_TCR_oracles (tcrMU vp prims pkSeedDist n) ss)
        (simulateQ (tagImpl (pkSeedDist := pkSeedDist) n i) P) =
      simulateQ (chalImplN (pkSeedDist := pkSeedDist) n i ss) P := by
  induction P using OracleComp.inductionOn with
  | pure a => simp
  | query_bind t k ih =>
    have hq : simulateQ (SM_DT_TCR_oracles (tcrMU vp prims pkSeedDist n) ss)
        (tagImpl (pkSeedDist := pkSeedDist) n i t) = chalImplN (pkSeedDist := pkSeedDist) n i ss t := by
      unfold tagImpl chalImplN
      rw [simulateQ_bind, simulateQ_spec_query]
      simp only [simulateQ_pure]
      unfold SM_DT_TCR_oracles
      simp only [QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
      rfl
    rw [simulateQ_bind, simulateQ_spec_query, simulateQ_bind, hq]
    conv_rhs => rw [simulateQ_bind, simulateQ_spec_query]
    exact bind_congr fun x => ih x

omit [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey]
  [Inhabited prims.Y] [Inhabited prims.PkSeed] in
/-- A logged run from `L ++ L'` is the run from `L'` with `L` in front. -/
theorem logImpl_run_append (s : prims.PkSeed) {α : Type} (P : OracleComp (thSpec prims) α)
    (L L' : List (prims.AdrsKey × List prims.Y)) :
    (simulateQ (logImpl s) P).run (L ++ L') =
      (((simulateQ (logImpl s) P).run L').1, L ++ ((simulateQ (logImpl s) P).run L').2) := by
  induction P using OracleComp.inductionOn generalizing L' with
  | pure a => rfl
  | query_bind t k ih =>
    rw [simulateQ_bind, simulateQ_spec_query]
    have h := ih (prims.Thash s t.1 t.2) (L' ++ [t])
    rw [← List.append_assoc] at h
    exact h

/-- **Simulation lemma for one user.** If user `i`'s logged run, tagged with `i` and appended to
the history `qs`, has distinct tweaks and at most `n · tcrTargets` entries, then the challenge
oracle at tweak `(i, ·)` refuses no query, returns the logged values and records the tagged
calls. -/
theorem chalImplN_run_eq (i : Fin n) (ss : List prims.PkSeed) (s : prims.PkSeed)
    (hs : ss[i.val]? = some s) {α : Type} (P : OracleComp (thSpec prims) α)
    (qs : List ((Fin n × prims.AdrsKey) × List prims.Y))
    (hnd : ((qs ++ ((simulateQ (logImpl s) P).run []).2.map (tagC i)).map (·.1)).Nodup)
    (hlen : (qs ++ ((simulateQ (logImpl s) P).run []).2.map (tagC i)).length ≤
      n * tcrTargets vp) :
    (simulateQ (chalImplN (pkSeedDist := pkSeedDist) n i ss) P).run (qs, []) =
      pure (((simulateQ (logImpl s) P).run []).1,
        (qs ++ ((simulateQ (logImpl s) P).run []).2.map (tagC i), [])) := by
  induction P using OracleComp.inductionOn generalizing qs with
  | pure a => simp; exact ⟨rfl, rfl⟩
  | query_bind t k ih =>
    have hstep : (simulateQ (logImpl s) (liftM ((thSpec prims).query t) >>= k)).run [] =
        (((simulateQ (logImpl s) (k (prims.Thash s t.1 t.2))).run []).1,
          [t] ++ ((simulateQ (logImpl s) (k (prims.Thash s t.1 t.2))).run []).2) := by
      rw [simulateQ_bind, simulateQ_spec_query]
      exact logImpl_run_append s (k (prims.Thash s t.1 t.2)) [t] []
    rw [hstep] at hnd hlen ⊢
    have hfresh : TweakFresh Prod.fst qs ([] : List (Fin n × prims.AdrsKey)) (i, t.1) := by
      refine ⟨?_, by simp⟩
      rintro ⟨e, he, het⟩
      simp only [List.map_append, List.map_cons, List.map_nil] at hnd
      have := (List.nodup_append.mp hnd).2.2 e.1 (List.mem_map_of_mem he) (i, t.1)
        (by simp [tagC])
      exact this het
    have hlt : qs.length < (tcrMU vp prims pkSeedDist n).numTargets := by
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil] at hlen
      show qs.length < n * tcrTargets vp
      omega
    rw [simulateQ_bind, simulateQ_spec_query, StateT.run_bind]
    have hq : (chalImplN (pkSeedDist := pkSeedDist) n i ss t).run (qs, []) =
        pure (prims.Thash s t.1 t.2, (qs ++ [tagC i t], [])) := by
      unfold chalImplN
      rw [StateT.run_bind, SM_DT_TCR_challengeOracle_run_of_fresh hlt hfresh, pure_bind]
      simp only [StateT.run_pure, Option.getD_some]
      congr 2
      simp [tcrMU, tcrN, thN, tcrProblem, SM_DT_TCR_Problem.standalone, thashList, hs]
    rw [hq, pure_bind]
    have := ih (prims.Thash s t.1 t.2) (qs ++ [tagC i t])
      (by simpa [List.append_assoc] using hnd) (by simpa [List.append_assoc] using hlen)
    rw [this]
    simp [List.append_assoc]

end Block

/-! ## All users' honest structures -/

section All

variable (n : ℕ)

/-- The `choose` phase on the tables `tbls` of users `k, k + 1, …`. -/
noncomputable def chooseL : ℕ → List (SecretTable vp prims) →
    OracleComp (SpecN vp prims pkSeedDist n) Unit
  | _, [] => pure ()
  | k, tbl :: rest =>
    (if h : k < n then simulateQ (tagImpl (pkSeedDist := pkSeedDist) n ⟨k, h⟩) (structureFree tbl)
      else pure ()) >>= fun _ => chooseL (k + 1) rest

/-- The challenge history `chooseL` records: user `k`'s honest calls at seed `ss[k]`, tagged. -/
noncomputable def histS (ss : List prims.PkSeed) : ℕ → List (SecretTable vp prims) →
    List ((Fin n × prims.AdrsKey) × List prims.Y)
  | _, [] => []
  | k, tbl :: rest =>
    (if h : k < n then (honestCalls tbl (ss.getD k default)).map (tagC ⟨k, h⟩) else []) ++
      histS ss (k + 1) rest

theorem ge_of_mem_histS (ss : List prims.PkSeed) :
    ∀ (k : ℕ) (tbls : List (SecretTable vp prims)), ∀ x ∈ histS n ss k tbls, k ≤ x.1.1.val
  | _, [], x, hx => by simp [histS] at hx
  | k, tbl :: rest, x, hx => by
    unfold histS at hx
    rcases List.mem_append.1 hx with hx | hx
    · split at hx
      · obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
        exact le_rfl
      · simp at hx
    · exact Nat.le_of_succ_le (ge_of_mem_histS ss (k + 1) rest x hx)

theorem histS_nodup (hS : Structural vp prims) (ss : List prims.PkSeed) :
    ∀ (k : ℕ) (tbls : List (SecretTable vp prims)), ((histS n ss k tbls).map (·.1)).Nodup
  | _, [] => by simp [histS]
  | k, tbl :: rest => by
    unfold histS
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, histS_nodup hS ss (k + 1) rest, ?_⟩
    · split
      · rw [List.map_map]
        have h := (honestCalls_nodup_length hS tbl (ss.getD k default)).1
        have : ((fun x : (Fin n × prims.AdrsKey) × List prims.Y => x.1) ∘ tagC ⟨k, by omega⟩) =
            (fun key => ((⟨k, by omega⟩ : Fin n), key)) ∘ (·.1) := rfl
        rw [this, ← List.map_map]
        exact h.map (fun a b hab => by simpa using hab)
      · simp
    · intro a ha b hb hab
      split at ha
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
        obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hb
        have := ge_of_mem_histS n ss (k + 1) rest y hy
        rw [← hab] at this
        simp [tagC] at this
      · simp at ha

theorem histS_length (hS : Structural vp prims) (ss : List prims.PkSeed) :
    ∀ (k : ℕ) (tbls : List (SecretTable vp prims)),
      (histS n ss k tbls).length ≤ (n - k) * tcrTargets vp
  | _, [] => by simp [histS]
  | k, tbl :: rest => by
    unfold histS
    rw [List.length_append]
    have h1 := histS_length hS ss (k + 1) rest
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte, List.length_map, (honestCalls_nodup_length hS tbl _).2]
      have : n - k = (n - (k + 1)) + 1 := by omega
      rw [this, Nat.succ_mul]
      omega
    · simp only [hk, ↓reduceDIte, List.length_nil, Nat.zero_add]
      have : n - (k + 1) = 0 := by omega
      rw [this, Nat.zero_mul] at h1
      omega

theorem mem_histS (ss : List prims.PkSeed) :
    ∀ (k : ℕ) (tbls : List (SecretTable vp prims)) (j : ℕ) (hj : j < tbls.length)
      (hkj : k + j < n) (c : prims.AdrsKey × List prims.Y),
      c ∈ honestCalls tbls[j] (ss.getD (k + j) default) →
      tagC ⟨k + j, hkj⟩ c ∈ histS n ss k tbls
  | _, [], j, hj, _, _, _ => by simp at hj
  | k, tbl :: rest, 0, _, hkj, c, hc => by
    unfold histS
    simp only [Nat.add_zero] at hkj hc ⊢
    simp only [hkj, ↓reduceDIte]
    exact List.mem_append_left _ (List.mem_map.2 ⟨c, hc, rfl⟩)
  | k, tbl :: rest, j + 1, hj, hkj, c, hc => by
    unfold histS
    refine List.mem_append_right _ ?_
    have h := mem_histS ss (k + 1) rest j (by simpa using hj) (by omega) c
      (by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hc)
    simpa [Nat.add_assoc, Nat.add_comm 1 j] using h

/-- **Simulation lemma for all users.** -/
theorem chooseL_run (hS : Structural vp prims) (ss : List prims.PkSeed) (hss : ss.length = n) :
    ∀ (k : ℕ) (tbls : List (SecretTable vp prims))
      (qs : List ((Fin n × prims.AdrsKey) × List prims.Y)),
      ((qs ++ histS n ss k tbls).map (·.1)).Nodup →
      qs.length + (n - k) * tcrTargets vp ≤ n * tcrTargets vp →
      (simulateQ (SM_DT_TCR_oracles (tcrMU vp prims pkSeedDist n) ss)
        (chooseL (pkSeedDist := pkSeedDist) n k tbls)).run (qs, []) =
        pure ((), (qs ++ histS n ss k tbls, []))
  | _, [], qs, _, _ => by simp [chooseL, histS]
  | k, tbl :: rest, qs, hnd, hlen => by
    unfold chooseL histS at *
    rw [simulateQ_bind, StateT.run_bind]
    by_cases hk : k < n
    · simp only [hk, ↓reduceDIte] at hnd hlen ⊢
      have hs : ss[k]? = some (ss.getD k default) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        rfl
      rw [simulateQ_tagImpl, chalImplN_run_eq (pkSeedDist := pkSeedDist) n ⟨k, hk⟩ ss _ hs
        (structureFree tbl) qs (by
          rw [← honestCalls_eq_free, ← List.append_assoc] at *
          exact (List.nodup_append.1 (List.map_append ▸ hnd)).1)
        (by
          rw [← honestCalls_eq_free]
          simp only [List.length_append, List.length_map, (honestCalls_nodup_length hS tbl _).2]
          have : n - k = (n - (k + 1)) + 1 := by omega
          rw [this, Nat.succ_mul] at hlen
          omega), pure_bind, ← honestCalls_eq_free]
      rw [← List.append_assoc] at hnd
      rw [chooseL_run hS ss hss (k + 1) rest _ hnd (by
          simp only [List.length_append, List.length_map, (honestCalls_nodup_length hS tbl _).2]
          have : n - k = (n - (k + 1)) + 1 := by omega
          rw [this, Nat.succ_mul] at hlen
          omega), List.append_assoc]
    · simp only [hk, ↓reduceDIte, List.nil_append] at hnd ⊢
      rw [simulateQ_pure, StateT.run_pure, pure_bind]
      exact chooseL_run hS ss hss (k + 1) rest qs hnd (by
        have : n - (k + 1) = 0 := by omega
        rw [this, Nat.zero_mul]
        omega)

end All

/-! ## The adversary -/

section Adv

variable (n : ℕ)

/-- The colliding input of the forgery's verification against the forged user's honest
structure. -/
noncomputable def collMsg (users : Users vp prims) (z : MUOut vp prims) : Option (List prims.Y) :=
  match users[z.1.1.1]?, z.1.2 with
  | some u, some s => (findCollision u.1 (honestCalls u.2 u.1)
      (verifyCalls (pkOfT vp prims u) z.1.1.2 s)).map Prod.snd
  | _, _ => none

/-- `forge`'s answer: the first target the colliding input collides with. -/
noncomputable def tcrOut (ss : List prims.PkSeed) (tbls : List (SecretTable vp prims))
    (z : MUOut vp prims) : ℕ × List prims.Y :=
  match collMsg (List.zipWith Prod.mk ss tbls) z with
  | some mm => ((histS n ss 0 tbls).findIdx fun x =>
      decide (mm ≠ x.2 ∧ (tcrMU vp prims pkSeedDist n).th.eval ss x.1 mm =
        (tcrMU vp prims pkSeedDist n).th.eval ss x.1 x.2), mm)
  | none => (0, [])

/-- **The multi-user TCR adversary.** -/
noncomputable def bTcrMU (A : MUForger vp prims optRand pkSeedDist n) :
    SM_DT_TCR_Adversary (tcrMU vp prims pkSeedDist n) where
  State := List (SecretTable vp prims)
  choose :=
    (monadLift (genList (sampleTable vp prims) n) :
      OracleComp (SpecN vp prims pkSeedDist n) (List (SecretTable vp prims))) >>= fun tbls =>
    chooseL (pkSeedDist := pkSeedDist) n 0 tbls >>= fun _ => pure tbls
  forge := fun tbls ss => do
    let users := List.zipWith Prod.mk ss tbls
    let z ← (simulateQ (g2Impl optRand n users) (A.main (users.map (pkOfT vp prims)))).run ([], ∅)
    pure (tcrOut (pkSeedDist := pkSeedDist) n ss tbls (z.1, z.2.1))

omit [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [Inhabited prims.PkSeed] in
theorem tcrOraclesN_run_lift (ss : List prims.PkSeed) {α : Type} (oa : ProbComp α)
    (st : SM_DT_TCR_State (Fin n × prims.AdrsKey) (List prims.Y)) :
    (simulateQ (SM_DT_TCR_oracles (tcrMU vp prims pkSeedDist n) ss)
      (monadLift oa : OracleComp (SpecN vp prims pkSeedDist n) α)).run st =
      (fun a => (a, st)) <$> oa := by
  unfold SM_DT_TCR_oracles
  erw [QueryImpl.simulateQ_add_liftM_left]
  rw [simulateQ_liftTarget, simulateQ_ofLift_eq_self]
  simp

theorem bTcrMU_choose_run (hS : Structural vp prims) (A : MUForger vp prims optRand pkSeedDist n)
    (ss : List prims.PkSeed) (hss : ss.length = n) :
    (simulateQ (SM_DT_TCR_oracles (tcrMU vp prims pkSeedDist n) ss)
        (bTcrMU (pkSeedDist := pkSeedDist) n A).choose).run ([], []) =
      (fun tbls => (tbls, (histS n ss 0 tbls, []))) <$> genList (sampleTable vp prims) n := by
  unfold bTcrMU
  dsimp only
  rw [simulateQ_bind, StateT.run_bind, tcrOraclesN_run_lift, map_eq_bind_pure_comp, bind_assoc,
    map_eq_bind_pure_comp]
  refine bind_congr fun tbls => ?_
  rw [Function.comp_apply, pure_bind, simulateQ_bind, StateT.run_bind,
    chooseL_run n hS ss hss 0 tbls [] (by simpa using histS_nodup n hS ss 0 tbls) (by simp),
    pure_bind]
  simp

end Adv

/-! ## The bound -/

section Bound

variable (n : ℕ)

/-- The win check of the `n`-instance TCR experiment on history `q` and answer `o`. -/
def chkN (ss : List prims.PkSeed) (q : List ((Fin n × prims.AdrsKey) × List prims.Y))
    (o : ℕ × List prims.Y) : Bool :=
  match q[o.1]? with
  | none => false
  | some (t, mj) => decide (o.2 ≠ mj ∧ (tcrMU vp prims pkSeedDist n).th.eval ss t o.2 =
      (tcrMU vp prims pkSeedDist n).th.eval ss t mj)

/-- **The deterministic core of the multi-user collision branch.** -/
theorem coll_wins (ss : List prims.PkSeed) (tbls : List (SecretTable vp prims))
    (hss : ss.length = n) (htb : tbls.length = n) (z : MUOut vp prims)
    (h : atUser evColl (List.zipWith Prod.mk ss tbls) z = true) :
    chkN (pkSeedDist := pkSeedDist) n ss (histS n ss 0 tbls)
      (tcrOut (pkSeedDist := pkSeedDist) n ss tbls z) = true := by
  obtain ⟨⟨⟨j, m⟩, σ⟩, log⟩ := z
  unfold atUser at h
  dsimp only at h
  cases hu : (List.zipWith Prod.mk ss tbls)[j]? with
  | none => rw [hu] at h; simp at h
  | some u =>
    cases σ with
    | none => rw [hu] at h; simp at h
    | some sig =>
      rw [hu] at h
      dsimp only at h
      unfold evColl at h
      obtain ⟨⟨idx, mm⟩, hf⟩ := Option.isSome_iff_exists.mp h
      obtain ⟨t, ht, hne, heq⟩ := findCollision_sound _ _ _ idx mm hf
      have hc : collMsg (List.zipWith Prod.mk ss tbls) (((j, m), some sig), log) = some mm := by
        unfold collMsg
        dsimp only
        rw [hu]
        dsimp only
        unfold pkOfT
        rw [hf]
        rfl
      rw [List.getElem?_zipWith] at hu
      obtain ⟨a, b, ha, hb, rfl⟩ : ∃ a b, ss[j]? = some a ∧ tbls[j]? = some b ∧ (a, b) = u := by
        revert hu
        cases ss[j]? <;> cases tbls[j]? <;> simp
      have hjs : j < ss.length := (List.getElem?_eq_some_iff.1 ha).1
      have hjt : j < tbls.length := (List.getElem?_eq_some_iff.1 hb).1
      have hjn : j < n := by omega
      have hgd : ss.getD j default = a := by
        rw [List.getD_eq_getElem?_getD, ha]; rfl
      have htb' : tbls[j] = b := by
        rw [List.getElem?_eq_getElem hjt] at hb
        exact Option.some.inj hb
      have hmem : tagC ⟨j, hjn⟩ t ∈ histS n ss 0 tbls := by
        have := mem_histS n ss 0 tbls j hjt (by omega) t (by
          rw [Nat.zero_add, hgd, htb']
          exact List.mem_of_getElem? ht)
        simpa using this
      have hev : ∀ key xs, (tcrMU vp prims pkSeedDist n).th.eval ss (⟨j, hjn⟩, key) xs =
          prims.Thash a key xs := by
        intro key xs
        simp [tcrMU, tcrN, thN, tcrProblem, SM_DT_TCR_Problem.standalone, thashList, ha]
      have hex : ∃ x ∈ histS n ss 0 tbls, (fun x => decide (mm ≠ x.2 ∧
          (tcrMU vp prims pkSeedDist n).th.eval ss x.1 mm =
            (tcrMU vp prims pkSeedDist n).th.eval ss x.1 x.2)) x = true := by
        refine ⟨_, hmem, ?_⟩
        simp only [tagC, hev, decide_eq_true_eq]
        exact ⟨hne, heq⟩
      have hlt := List.findIdx_lt_length_of_exists hex
      have hP := List.findIdx_getElem (w := hlt)
      unfold tcrOut
      rw [hc]
      unfold chkN
      dsimp only
      rw [List.getElem?_eq_getElem hlt]
      dsimp only
      simpa using hP

omit [Inhabited prims.PkSeed] in
theorem prTrue_g2MUW_eq (A : MUForger vp prims optRand pkSeedDist n)
    (win : Users vp prims → MUOut vp prims → Bool) :
    prTrue (g2MUW n A win) = prTrue (genList pkSeedDist n >>= fun ss =>
      genList (sampleTable vp prims) n >>= fun tbls =>
        (simulateQ (g2Impl optRand n (List.zipWith Prod.mk ss tbls))
          (A.main ((List.zipWith Prod.mk ss tbls).map (pkOfT vp prims)))).run ([], ∅) >>=
          fun z => pure (win (List.zipWith Prod.mk ss tbls) (z.1, z.2.1))) := by
  unfold g2MUW muJoint
  simp only [bind_assoc, pure_bind]
  unfold prTrue
  exact (evalDist_genList_zipWith pkSeedDist (sampleTable vp prims) Prod.mk n
    (fun users => (simulateQ (g2Impl optRand n users)
      (A.main (users.map (pkOfT vp prims)))).run ([], ∅) >>=
        fun z => pure (win users (z.1, z.2.1)))).symm ▸ rfl

/-- **Multi-user collision branch.** -/
theorem coll_mu (hS : Structural vp prims) (A : MUForger vp prims optRand pkSeedDist n) :
    prTrue (g2MUW n A (atUser evColl)) ≤
      SM_DT_TCR_Advantage (bTcrMU (pkSeedDist := pkSeedDist) n A) := by
  rw [prTrue_g2MUW_eq]
  unfold SM_DT_TCR_Advantage
  change _ ≤ prTrue (SM_DT_TCR_Experiment _)
  unfold SM_DT_TCR_Experiment
  change _ ≤ prTrue (genList pkSeedDist n >>= _)
  refine prTrue_bind_mono _ _ _ fun ss hss => ?_
  have hlen := (mem_support_genList _ n ss hss).1
  rw [bTcrMU_choose_run n hS A ss hlen]
  refine le_of_le_of_eq ?_ (congrArg prTrue (bind_map_left _ _ _).symm)
  refine prTrue_bind_mono _ _ _ fun tbls htbs => ?_
  have htl := (mem_support_genList _ n tbls htbs).1
  unfold bTcrMU
  dsimp only
  simp only [bind_assoc, pure_bind]
  refine prTrue_bind_mono _ _ _ fun z _ => ?_
  rw [prTrue_pure]
  by_cases h : atUser evColl (List.zipWith Prod.mk ss tbls) (z.1, z.2.1) = true
  · have hw := coll_wins (pkSeedDist := pkSeedDist) n ss tbls hlen htl _ h
    rw [ite_eq_left h]
    unfold chkN at hw
    dsimp only [TweakableHash.SM_DT_TCR_IsCollision]
    revert hw
    generalize tcrOut (pkSeedDist := pkSeedDist) n ss tbls (z.1, z.2.1) = o
    cases (histS n ss 0 tbls)[o.1]? with
    | none => simp
    | some p =>
      obtain ⟨t, mj⟩ := p
      intro hw
      dsimp only at hw ⊢
      rw [prTrue_pure, ite_eq_left hw]
  · rw [ite_eq_right h]
    exact zero_le

end Bound

end MultiUser

end Reduction

#print axioms Reduction.MultiUser.coll_mu
