import Reduction.MultiUserPrfMsgHop
import Reduction.Suf

/-!
# The multi-user game `G2`, split into the four per-user events

`g2MU n A` (`MultiUserPrfMsgHop.lean`) is the multi-user game after both PRF hops. This file
bounds it by the four chargeable events of the single-user SUF proof (`Suf.lean`). Each event is
evaluated at the forged user: that user's `PK.seed`, table, the forgery, and the user's own
sub-transcript (`userLog`).

* `muJoint n A`: the sample space of `g2MU`, made of the users and the forger's output with the
  signing log;
* `g2MUW n A win`: `g2MU` with the final check replaced by `win`; `g2MU_eq` shows that
  `g2MU n A = g2MUW n A muWin`;
* `atUser ev`: the single-user event `ev` at the forged user;
* `muJoint_honest`: every logged signature is the honest signature of its user;
* `muWin_events`: a multi-user strong forgery is one of `atUser evItsr`, `atUser evOpen`,
  `atUser evColl`, `atUser evWots` (from `sufWin_cases`, `freshWin_cases`, `sameWin_cases`);
* `g2MU_le_events`: `Pr[g2MU n A]` is at most the sum of the four event probabilities.

No assumption is used. The branches that bound each event are the later pieces of
`status/MU-TIGHT.md`.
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

variable (vp prims) in
/-- The users of `G2`: each one's `PK.seed` and table. -/
abbrev Users : Type := List (prims.PkSeed × SecretTable vp prims)

variable (vp prims) in
/-- The output of a run of `G2` for `n` users: the forgery and the signing log. -/
abbrev MUOut : Type :=
  ((ℕ × List Byte) × Option (GeneralScheme.SignatureCore vp prims.core)) × MULog vp prims

/-! ## The game with a general final check -/

/-- The sample space of `g2MU n A`: the users, and the forger's output with the signing log. -/
noncomputable def muJoint (n : ℕ) (A : MUForger vp prims optRand pkSeedDist n) :
    ProbComp (Users vp prims × MUOut vp prims) := do
  let users ← genList (seedTbl vp pkSeedDist) n
  let z ← (simulateQ (g2Impl optRand n users) (A.main (users.map (pkOfT vp prims)))).run ([], ∅)
  pure (users, (z.1, z.2.1))

/-- `G2` for `n` users with the final check replaced by `win`. -/
noncomputable def g2MUW (n : ℕ) (A : MUForger vp prims optRand pkSeedDist n)
    (win : Users vp prims → MUOut vp prims → Bool) : ProbComp Bool :=
  muJoint n A >>= fun w => pure (win w.1 w.2)

/-- The forgery verifies under the forged user's key. -/
def muVerifies (users : Users vp prims) (z : MUOut vp prims) : Bool :=
  match users[z.1.1.1]?, z.1.2 with
  | some u, some s => GeneralScheme.verifyInternal vp prims z.1.1.2 s (pkOfT vp prims u)
  | _, _ => false

open scoped Classical in
/-- The multi-user strong-forgery check of `g2MU`. -/
noncomputable def muWin (users : Users vp prims) (z : MUOut vp prims) : Bool :=
  decide (⟨z.1.1, z.1.2⟩ ∉ z.2) && muVerifies users z

theorem g2MU_eq (n : ℕ) (A : MUForger vp prims optRand pkSeedDist n) :
    g2MU n A = g2MUW n A muWin := by
  classical
  unfold g2MU g2MUW muJoint
  simp only [bind_assoc, pure_bind]
  refine bind_congr fun users => bind_congr fun z => ?_
  obtain ⟨⟨⟨j, m⟩, σ⟩, log, c⟩ := z
  unfold muWin muVerifies SignatureAlg.signingLogContains
  simp only [muAlg, List.getElem?_map]
  cases users[j]? <;> cases σ <;> simp [tableAlg, pkOfT]
  congr

/-! ## The forged user's events -/

/-- User `j`'s sub-transcript, in the shape of the single-user `G2Log`: one entry
`(M, _, R)` per signature returned to `j`, with `R` its randomizer. The events read only `M` and
`R`, so the `opt_rand` slot is a placeholder. -/
def userLog (j : ℕ) (log : MULog vp prims) : G2Log prims :=
  log.filterMap fun e =>
    if e.1.1 = j then e.2.map fun s => (e.1.2, default, s.randomness) else none

/-- The single-user event `ev` at the forged user. -/
def atUser (ev : prims.PkSeed → SecretTable vp prims → G2Out vp prims → Bool)
    (users : Users vp prims) (z : MUOut vp prims) : Bool :=
  match users[z.1.1.1]?, z.1.2 with
  | some u, some s => ev u.1 u.2 ((z.1.1.2, s), userLog z.1.1.1 z.2)
  | _, _ => false

/-! ## Every logged signature is honest -/

variable (vp prims) in
/-- Every signature in the log is the honest `G2` signature of its user on its message. -/
def LogHonest (users : Users vp prims) (log : MULog vp prims) : Prop :=
  ∀ e ∈ log, ∀ s, e.2 = some s → ∃ u, users[e.1.1]? = some u ∧
    s = idealSign vp prims u.2 e.1.2 (pkOfT vp prims u) s.randomness

theorem sigR_honest (n : ℕ) (users : Users vp prims) (im : ℕ × List Byte)
    (c : MsgCache prims n) :
    ∀ x ∈ support ((sigR optRand n users im).run c), ∀ s, x.1 = some s → ∃ u,
      users[im.1]? = some u ∧ s = idealSign vp prims u.2 im.2 (pkOfT vp prims u) s.randomness := by
  intro x hx s hs
  unfold sigR at hx
  cases hu : users[im.1]? with
  | none =>
    rw [hu] at hx
    simp at hx
    rw [hx] at hs
    cases hs
  | some u =>
    rw [hu] at hx
    simp at hx
    obtain ⟨i, -, a, b, -, rfl⟩ := hx
    simp only [Option.some.injEq] at hs
    subst hs
    exact ⟨u, rfl, by unfold pkOfT; rw [col_idealSign_randomness]⟩

theorem g2Impl_preservesInv (n : ℕ) (users : Users vp prims) :
    QueryImpl.PreservesInv (g2Impl optRand n users)
      (fun st : MULog vp prims × MsgCache prims n => LogHonest vp prims users st.1) := by
  intro t st hst x hx
  cases t with
  | inl k =>
    simp only [g2Impl] at hx
    erw [QueryImpl.add_apply_inl, QueryImpl.liftTarget_apply_run] at hx
    simp at hx
    obtain ⟨_, rfl⟩ := hx
    exact hst
  | inr im =>
    simp only [g2Impl] at hx
    erw [QueryImpl.add_apply_inr, StateT.run_mk] at hx
    obtain ⟨⟨a, b⟩, hab, hxeq⟩ := (mem_support_bind_iff _ _ _).1 hx
    rw [mem_support_pure_iff] at hxeq
    subst hxeq
    intro e he s hs
    rcases List.mem_append.1 he with he | he
    · exact hst e he s hs
    · rw [List.mem_singleton] at he
      subst he
      exact sigR_honest n users im st.2 (a, b) hab s hs

theorem muJoint_honest (n : ℕ) (A : MUForger vp prims optRand pkSeedDist n) :
    ∀ w ∈ support (muJoint n A), LogHonest vp prims w.1 w.2.2 := by
  intro w hw
  unfold muJoint at hw
  simp only [support_bind, support_pure, Set.mem_iUnion, Set.mem_singleton_iff] at hw
  obtain ⟨users, -, z, hz, rfl⟩ := hw
  exact OracleComp.simulateQ_run_preservesInv _ _ (g2Impl_preservesInv n users) _ ([], ∅)
    (fun e he => by cases he) z hz

/-! ## A multi-user strong forgery is a single-user one at the forged user -/

theorem mem_userLog (j : ℕ) (log : MULog vp prims) (e : List Byte × prims.Y × prims.Y)
    (he : e ∈ userLog j log) : ∃ s, (⟨(j, e.1), some s⟩ : (_ : ℕ × List Byte) ×
      Option (GeneralScheme.SignatureCore vp prims.core)) ∈ log ∧ e.2.2 = s.randomness := by
  unfold userLog at he
  obtain ⟨x, hx, hxe⟩ := List.mem_filterMap.1 he
  obtain ⟨⟨i, m⟩, σ⟩ := x
  by_cases hij : i = j
  · subst hij
    cases σ with
    | none => simp at hxe
    | some s =>
      simp only [↓reduceIte, Option.map_some, Option.some.injEq] at hxe
      subst hxe
      exact ⟨s, hx, rfl⟩
  · simp [hij] at hxe

/-- A multi-user strong forgery in `G2`, against an honest log, is a single-user strong forgery
(`sufWin`) of the forged user against that user's sub-transcript. -/
theorem sufWin_atUser (users : Users vp prims) (z : MUOut vp prims)
    (hinv : LogHonest vp prims users z.2) (h : muWin users z = true) :
    atUser sufWin users z = true := by
  classical
  obtain ⟨⟨⟨j, m⟩, σ⟩, log⟩ := z
  unfold muWin muVerifies at h
  unfold atUser
  rw [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨hnew, hv⟩ := h
  dsimp only at hnew hv ⊢
  cases hu : users[j]? with
  | none => rw [hu] at hv; simp at hv
  | some u =>
    cases σ with
    | none => rw [hu] at hv; simp at hv
    | some s =>
      rw [hu] at hv
      dsimp only at hv ⊢
      unfold sufWin verifies
      rw [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨fun hmem => ?_, hv⟩
      unfold g2Returned at hmem
      obtain ⟨e, he, heq⟩ := List.mem_map.1 hmem
      obtain ⟨s', hs'mem, hR⟩ := mem_userLog j log e he
      obtain ⟨u', hu', hs'⟩ := hinv _ hs'mem s' rfl
      rw [hu] at hu'
      cases hu'
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, hsig⟩ := heq
      have : s = s' := by
        rw [← hsig, hs', hR]
        rfl
      subst this
      exact hnew hs'mem

/-- **Per-user case split.** A multi-user strong forgery against an honest log is one of the
four single-user events at the forged user. -/
theorem muWin_events (hS : Structural vp prims) (users : Users vp prims) (z : MUOut vp prims)
    (hinv : LogHonest vp prims users z.2) (h : muWin users z = true) :
    atUser evItsr users z = true ∨ atUser evOpen users z = true ∨
      atUser evColl users z = true ∨ atUser evWots users z = true := by
  have hs := sufWin_atUser users z hinv h
  unfold atUser at hs ⊢
  split at hs
  · exact (sufWin_cases _ _ _ hs).elim (freshWin_cases hS _ _ _) (sameWin_cases hS _ _ _)
  · exact absurd hs (by simp)

/-! ## The bound -/

/-- **`G2` for `n` users is bounded by the four per-user events.** -/
theorem g2MU_le_events (hS : Structural vp prims) (n : ℕ)
    (A : MUForger vp prims optRand pkSeedDist n) :
    𝒟[g2MU n A] {true} ≤
      prTrue (g2MUW n A (atUser evItsr)) + prTrue (g2MUW n A (atUser evOpen)) +
        prTrue (g2MUW n A (atUser evColl)) + prTrue (g2MUW n A (atUser evWots)) := by
  change prTrue (g2MU n A) ≤ _
  rw [g2MU_eq]
  unfold g2MUW
  have h1 := prTrue_bind_pure_le_add (muJoint n A) (fun w => muWin w.1 w.2)
    (fun w => atUser evItsr w.1 w.2)
    (fun w => atUser evOpen w.1 w.2 || (atUser evColl w.1 w.2 || atUser evWots w.1 w.2))
    (fun w hw h => by
      rcases muWin_events hS w.1 w.2 (muJoint_honest n A w hw) h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
      · exact Or.inr (by simp [h])
      · exact Or.inr (by simp [h]))
  have h2 := prTrue_bind_pure_le_add (muJoint n A)
    (fun w => atUser evOpen w.1 w.2 || (atUser evColl w.1 w.2 || atUser evWots w.1 w.2))
    (fun w => atUser evOpen w.1 w.2) (fun w => atUser evColl w.1 w.2 || atUser evWots w.1 w.2)
    (fun w _ h => by simpa [Bool.or_eq_true] using h)
  have h3 := prTrue_bind_pure_le_add (muJoint n A)
    (fun w => atUser evColl w.1 w.2 || atUser evWots w.1 w.2)
    (fun w => atUser evColl w.1 w.2) (fun w => atUser evWots w.1 w.2)
    (fun w _ h => by simpa [Bool.or_eq_true] using h)
  calc _ ≤ _ := h1
    _ ≤ _ := add_le_add_right (h2.trans (add_le_add_right h3 _)) _
    _ = _ := by ring

end MultiUser

end Reduction

#print axioms Reduction.MultiUser.g2MU_le_events
