import Reduction.MultiUser
import VCVio.ProgramLogic.Relational.SimulateQ.UntilBad

/-!
# Multi-user strong unforgeability with adaptive corruptions

The game of `Reduction/MultiUser.lean` with one more oracle: `Corrupt j` returns user `j`'s secret
key (`none` for a user that does not exist). The attacker may corrupt users at any time, in any
order, depending on everything it has seen; it wins by a fresh valid signature under the key of a
user it never corrupted.

* `MultiUser.corrImpl alg n keys hide` — the oracles of the game on the key list `keys`, with the
  signing log and the list of corrupted users as state; a corruption of user `hide` is answered
  with `none` (the real game has `hide = none`);
* `MultiUser.corrAdvantage alg n adv` — the probability of a fresh valid signature under an
  uncorrupted user's key;
* `MultiUser.reduceC alg n i fallback adv` — the single-user forger that plants its challenge key
  as user `i`, as `reduce` does, and answers a corruption of another user with that user's key,
  which it drew itself; a corruption of user `i` it answers with `none`;
* `MultiUser.mu_corr_suf_le_sum` — for every forger with adaptive corruptions,
  `Adv_MU-corr(adv) ≤ ∑_{i < n} Adv_SUF(alg, reduceC n i adv)`.

The run of the reduction for user `i` departs from the game only once user `i` is corrupted, after
which a forgery under user `i`'s key no longer wins: the two runs are identical until bad
(`prEvent_simulateQ_run_and_not_bad_eq`), with bad = "user `i` corrupted". The loss is the
factor `n` of `mu_suf_le_sum`, and holds for every scheme. A tight bound with adaptive
corruptions does not follow from the tight multi-user bound (`Reduction/MultiUserTight.lean`):
its PRF hops replace every user's `SK.seed` by a table, and a revealed `SK.seed` recomputes the
user's `PK.root`, which the table world cannot match.
-/

open OracleComp OracleSpec ENNReal MeasureTheory OracleComp.ProgramLogic.Relational

namespace Reduction

namespace MultiUser

variable {M PK SK S : Type}

/-- The oracles of the multi-user game with corruptions: sampling, signing by user `i`, and
corrupting user `j`. -/
abbrev corrSpec (M S SK : Type) := unifSpec + ((ℕ × M →ₒ Option S) + (ℕ →ₒ Option SK))

/-- The state of the game: the signing log and the corrupted users, in order. -/
abbrev CState (M S : Type) := QueryLog (ℕ × M →ₒ Option S) × List ℕ

/-- A forger against `n` users with adaptive corruptions. -/
structure CorrAdversary (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) where
  main : List PK → OracleComp (corrSpec M S SK) ((ℕ × M) × Option S)

/-- The oracles of the game on the key list `keys`: signing logs each answer, corruption records
the user and returns its secret key, except for user `hide`, whose corruption returns `none`. -/
noncomputable def corrImpl (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ)
    (keys : List (PK × SK)) (hide : Option ℕ) :
    QueryImpl (corrSpec M S SK) (StateT (CState M S) ProbComp) :=
  (QueryImpl.ofLift unifSpec ProbComp).liftTarget (StateT (CState M S) ProbComp) +
    ((QueryImpl.mk (spec := (ℕ × M) →ₒ Option S) (m := StateT (CState M S) ProbComp) fun im => StateT.mk fun st => do
        let s ← (muAlg alg n).sign [] keys im
        pure (s, (st.1 ++ [(⟨im, s⟩ : (_ : ℕ × M) × Option S)], st.2))) +
      (QueryImpl.mk (spec := ℕ →ₒ Option SK) fun j => StateT.mk fun st => (pure
        (if hide = some j then none else (keys[j]?).map Prod.snd, (st.1, st.2 ++ [j])) :
          ProbComp (Option SK × CState M S))))

theorem corrImpl_inl (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (keys : List (PK × SK))
    (hide : Option ℕ) (t : ℕ) (st : CState M S) :
    (corrImpl alg n keys hide (.inl t)).run st =
      (query (spec := unifSpec) t : ProbComp _) >>= fun u => pure (u, st) := by
  simp [corrImpl]

theorem corrImpl_sign (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (keys : List (PK × SK))
    (hide : Option ℕ) (im : ℕ × M) (st : CState M S) :
    (corrImpl alg n keys hide (.inr (.inl im))).run st =
      (muAlg alg n).sign [] keys im >>= fun s =>
        pure (s, (st.1 ++ [(⟨im, s⟩ : (_ : ℕ × M) × Option S)], st.2)) := by
  simp [corrImpl, map_eq_bind_pure_comp]

theorem corrImpl_corr (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (keys : List (PK × SK))
    (hide : Option ℕ) (j : ℕ) (st : CState M S) :
    (corrImpl alg n keys hide (.inr (.inr j))).run st =
      pure (if hide = some j then none else (keys[j]?).map Prod.snd, (st.1, st.2 ++ [j])) := by
  simp [corrImpl]

open scoped Classical in
/-- One run of the game on the key list `keys`, reporting the forged user and whether the forger
won: a valid signature under an uncorrupted user, absent from the signing log. -/
noncomputable def corrBody (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (hide : Option ℕ)
    (adv : CorrAdversary alg n) (keys : List (PK × SK)) : ProbComp (ℕ × Bool) := do
  let z ← (simulateQ (corrImpl alg n keys hide) (adv.main (keys.map Prod.fst))).run ([], [])
  let v ← (muAlg alg n).verify (keys.map Prod.fst) z.1.1 z.1.2
  return (z.1.1.1, decide (z.1.1.1 ∉ z.2.2) &&
    !SignatureAlg.signingLogContains z.2.1 z.1.1 z.1.2 && v)

/-- **Multi-user SUF-CMA with adaptive corruptions**: the probability that the forger outputs a
valid signature under the key of a user it never corrupted, not returned by that user's signing
oracle. -/
noncomputable def corrAdvantage (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ)
    (adv : CorrAdversary alg n) : ℝ≥0∞ :=
  Pr{let x ← genKeys alg n >>= corrBody alg n none adv}[x.2 = true]

/-- How the reduction for user `i` answers: sampling and signing as `implR`; a corruption of
another user returns the key pair the reduction drew for it, a corruption of user `i` returns
`none`. -/
def implC (alg : SignatureAlg ProbComp M PK SK S) (before after : List (PK × SK)) :
    QueryImpl (corrSpec M S SK) (OracleComp (unifSpec + (M →ₒ S))) where
  toFun
  | .inl t => (query (spec := unifSpec + (M →ₒ S)) (.inl t) : OracleComp _ _)
  | .inr (.inl im) => implR alg before after (.inr im)
  | .inr (.inr j) => pure (match (others before after)[j]? with
    | some (some (_, sk)) => some sk
    | _ => none)

/-- **The reduction for user `i`** of an `n`-user forger with corruptions. -/
noncomputable def reduceC (alg : SignatureAlg ProbComp M PK SK S) (n i : ℕ) (fallback : S)
    (adv : CorrAdversary alg n) : SignatureAlg.StrongUnforgeableAdversary alg where
  main pk := do
    let before ← amb (genKeys alg i)
    let after ← amb (genKeys alg (n - 1 - i))
    let out ← simulateQ (implC alg before after)
      (adv.main (before.map Prod.fst ++ pk :: after.map Prod.fst))
    return (out.1.2, out.2.getD fallback)

theorem projLog_signed_ne (i : ℕ) (im : ℕ × M) (s : Option S) (h : im.1 ≠ i) :
    projLog i [(⟨im, s⟩ : (_ : ℕ × M) × Option S)] = [] := by
  simp [projLog, h]

theorem projLog_signed_self (m : M) (σ : S) (i : ℕ) :
    projLog i [(⟨(i, m), some σ⟩ : (_ : ℕ × M) × Option S)] = [⟨m, σ⟩] := by
  simp [projLog]

theorem projLog_signed_none (im : ℕ × M) (i : ℕ) :
    projLog i [(⟨im, none⟩ : (_ : ℕ × M) × Option S)] = [] := by
  simp [projLog]

/-- **Simulation.** Running the reduction's simulation of user `i` against the real signing oracle
of the challenge key is running the game on the full key list with user `i`'s corruption hidden,
with the log restricted to user `i`. -/
theorem run_implC (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (before after : List (PK × SK))
    (pk : PK) (sk : SK) {α : Type} (oa : OracleComp (corrSpec M S SK) α) (st : CState M S) :
    (fun z => (z.1, projLog before.length st.1 ++ z.2)) <$>
        alg.runWithSigningOracle pk sk (simulateQ (implC alg before after) oa) =
      (fun z => (z.1, projLog before.length z.2.1)) <$>
        (simulateQ (corrImpl alg n (before ++ (pk, sk) :: after) (some before.length)) oa).run
          st := by
  induction oa using OracleComp.inductionOn generalizing st with
  | pure a => simp [SignatureAlg.runWithSigningOracle]
  | query_bind t k ih =>
    rcases t with t | ⟨j, m⟩ | j
    · simp only [SignatureAlg.runWithSigningOracle, SignatureAlg.signingOracle,
        OracleSpec.passthrough, QueryImpl.passthrough_add] at ih ⊢
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
      rw [corrImpl_inl]
      simp [← ih, implC]
    · have ho := others_getElem? before after pk sk j
      by_cases hj : j = before.length
      · subst hj
        rw [ite_eq_left rfl] at ho
        have hk : (before ++ (pk, sk) :: after)[before.length]? = some (pk, sk) := by simp
        simp only [SignatureAlg.runWithSigningOracle, SignatureAlg.signingOracle,
          OracleSpec.passthrough, QueryImpl.passthrough_add] at ih ⊢
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
        rw [corrImpl_sign]
        simp [← ih, implC, implR, ho, muAlg, projLog_append, projLog_signed_self]
      · rw [ite_eq_right hj] at ho
        simp only [SignatureAlg.runWithSigningOracle, SignatureAlg.signingOracle,
          OracleSpec.passthrough, QueryImpl.passthrough_add] at ih ⊢
        cases hkj : (before ++ (pk, sk) :: after)[j]? with
        | none =>
          rw [hkj] at ho
          simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
          rw [corrImpl_sign]
          simp [← ih, implC, implR, ho, muAlg, hkj, projLog_append, projLog_signed_none]
        | some kp =>
          rw [hkj] at ho
          obtain ⟨pk', sk'⟩ := kp
          have ha := run_amb alg pk sk (some <$> alg.sign pk' sk' m)
          simp only [SignatureAlg.runWithSigningOracle, SignatureAlg.signingOracle,
            OracleSpec.passthrough, QueryImpl.passthrough_add] at ha
          simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
          rw [corrImpl_sign]
          simp [← ih, implC, implR, ho, muAlg, hkj, ha, projLog_append,
            projLog_signed_ne before.length (j, m) _ hj]
    · have ho := others_getElem? before after pk sk j
      simp only [SignatureAlg.runWithSigningOracle, SignatureAlg.signingOracle,
        OracleSpec.passthrough, QueryImpl.passthrough_add] at ih ⊢
      by_cases hj : j = before.length
      · subst hj
        rw [ite_eq_left rfl] at ho
        simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
        rw [corrImpl_corr]
        simp [← ih, implC, ho]
      · rw [ite_eq_right hj] at ho
        cases hkj : (before ++ (pk, sk) :: after)[j]? with
        | none =>
          rw [hkj] at ho
          simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
          rw [corrImpl_corr]
          simp [← ih, implC, ho, hkj, Ne.symm hj]
        | some kp =>
          rw [hkj] at ho
          simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query,
        OracleQuery.cont_query, id_map, StateT.run_bind, map_bind]
          rw [corrImpl_corr]
          simp [← ih, implC, ho, hkj, Ne.symm hj]

/-- A corrupted user stays corrupted. -/
theorem corrImpl_mono (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (keys : List (PK × SK))
    (hide : Option ℕ) (i : ℕ) (t : (corrSpec M S SK).Domain) (s : CState M S) (hs : i ∈ s.2)
    (z) (hz : z ∈ support ((corrImpl alg n keys hide t).run s)) : i ∈ z.2.2 := by
  rcases t with t | im | j
  · simp only [corrImpl_inl, mem_support_bind_iff, mem_support_pure_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hs
  · simp only [corrImpl_sign, mem_support_bind_iff, mem_support_pure_iff] at hz
    obtain ⟨u, -, rfl⟩ := hz
    exact hs
  · simp only [corrImpl_corr, mem_support_pure_iff] at hz
    subst hz
    simp [hs]

/-- Hiding user `i`'s corruption changes no step that leaves user `i` uncorrupted. -/
theorem corrImpl_agree (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (keys : List (PK × SK))
    (i : ℕ) (t : (corrSpec M S SK).Domain) (s : CState M S) (hs : i ∉ s.2)
    (q : (corrSpec M S SK).Range t × CState M S → Prop) :
    Pr{let z ← (corrImpl alg n keys none t).run s}[q z ∧ ¬i ∈ z.2.2] =
      Pr{let z ← (corrImpl alg n keys (some i) t).run s}[q z ∧ ¬i ∈ z.2.2] := by
  rcases t with t | im | j
  · rfl
  · rfl
  · rw [corrImpl_corr, corrImpl_corr]
    by_cases hj : j = i
    · subst hj
      simp
    · simp [Ne.symm hj]

/-- **Identical until user `i` is corrupted.** On every run in which user `i` is never corrupted,
the game and the game with user `i`'s corruption hidden agree; a continuation that gives a win
at user `i` probability zero once user `i` is corrupted therefore has the same probability after
either. -/
theorem prEvent_hide (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (keys : List (PK × SK))
    (i : ℕ) {α β : Type} (oa : OracleComp (corrSpec M S SK) α)
    (g : α × CState M S → ProbComp β) (P : β → Prop)
    (hg : ∀ z, i ∈ z.2.2 → Pr{let b ← g z}[P b] = 0) :
    Pr{let b ← (simulateQ (corrImpl alg n keys none) oa).run ([], []) >>= g}[P b] =
      Pr{let b ← (simulateQ (corrImpl alg n keys (some i)) oa).run ([], []) >>= g}[P b] := by
  let : MeasurableSpace (α × CState M S) := ⊤
  let G : Set (α × CState M S) := {z | ¬i ∈ z.2.2}
  have hrestrict : 𝒟[(simulateQ (corrImpl alg n keys none) oa).run ([], [])].restrict G =
      𝒟[(simulateQ (corrImpl alg n keys (some i)) oa).run ([], [])].restrict G := by
    refine Measure.ext fun A hA => ?_
    rw [Measure.restrict_apply hA, Measure.restrict_apply hA]
    change 𝒟[_] {z | z ∈ A ∧ ¬i ∈ z.2.2} = 𝒟[_] {z | z ∈ A ∧ ¬i ∈ z.2.2}
    rw [← prEvent_eq_evalDist_of_discrete, ← prEvent_eq_evalDist_of_discrete]
    exact prEvent_simulateQ_run_and_not_bad_eq _ _ (fun s => i ∈ s.2)
      (fun t s hs q => corrImpl_agree alg n keys i t s hs q)
      (fun t s hs z hz => corrImpl_mono alg n keys none i t s hs z hz)
      (fun t s hs z hz => corrImpl_mono alg n keys (some i) i t s hs z hz) oa ([], [])
      (· ∈ A)
  have hind (z : α × CState M S) :
      Pr{let b ← g z}[P b] = G.indicator (fun z => Pr{let b ← g z}[P b]) z := by
    by_cases hz : i ∈ z.2.2
    · rw [Set.indicator_of_notMem (by simpa [G] using hz), hg z hz]
    · rw [Set.indicator_of_mem (by simpa [G] using hz)]
  rw [prEvent_bind_eq_lintegral_of_discrete, prEvent_bind_eq_lintegral_of_discrete,
    lintegral_congr hind, lintegral_congr hind, lintegral_indicator MeasurableSet.of_discrete, lintegral_indicator MeasurableSet.of_discrete,
    hrestrict]

open scoped Classical in
/-- The single-user experiment of `reduceC n i`, written as a run of the game with user `i`'s
corruption hidden on the key list `before ++ (pk, sk) :: after`. -/
theorem experiment_reduceC (alg : SignatureAlg ProbComp M PK SK S) (n i : ℕ) (fallback : S)
    (adv : CorrAdversary alg n) :
    SignatureAlg.strongUnforgeableExperiment (reduceC alg n i fallback adv) = do
      let (pk, sk) ← alg.keygen
      let before ← genKeys alg i
      let after ← genKeys alg (n - 1 - i)
      let z ← (simulateQ (corrImpl alg n (before ++ (pk, sk) :: after) (some before.length))
        (adv.main (before.map Prod.fst ++ pk :: after.map Prod.fst))).run ([], [])
      let v ← alg.verify pk z.1.1.2 (z.1.2.getD fallback)
      return (!SignatureAlg.signingLogContains (projLog before.length z.2.1) z.1.1.2
        (z.1.2.getD fallback) && v) := by
  simp only [SignatureAlg.strongUnforgeableExperiment, reduceC]
  congr 1
  funext x
  obtain ⟨pk, sk⟩ := x
  simp only [run_amb_bind, bind_assoc]
  congr 1
  funext before
  congr 1
  funext after
  have h := run_implC alg n before after pk sk
    (adv.main (before.map Prod.fst ++ pk :: after.map Prod.fst)) ([], [])
  have h0 : projLog before.length ([] : QueryLog (ℕ × M →ₒ Option S)) = [] := rfl
  rw [h0] at h
  simp only [List.nil_append, Prod.mk.eta, id_map'] at h
  rw [bind_pure_comp, Guarded.runWithSigningOracle_map, h]
  simp

open scoped Classical in
/-- The game's win splits over the forged user. -/
theorem corr_le_sum (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (adv : CorrAdversary alg n) :
    corrAdvantage alg n adv ≤
      ∑ i ∈ Finset.range n, Pr{let x ← genKeys alg n >>= corrBody alg n none adv}[
        x.1 = i ∧ x.2 = true] := by
  refine le_trans ?_ (prEvent_exists_finset_le _ _ _)
  apply prEvent_mono_of_support
  intro x hx hw
  refine ⟨x.1, ?_, rfl, hw⟩
  simp only [mem_support_bind_iff, corrBody, mem_support_pure_iff] at hx
  obtain ⟨keys, hkeys, z, -, v, hv, rfl⟩ := hx
  have hlen : (keys.map Prod.fst).length = n := by
    simp [length_of_mem_support_genKeys alg n keys hkeys]
  cases v with
  | false => simp at hw
  | true => exact Finset.mem_range.mpr (lt_of_mem_support_verify alg n _ hlen _ _ hv)

open scoped Classical in
/-- Forgeries under user `i`, uncorrupted, are forgeries of the reduction for user `i`. -/
theorem pr_user_corr_le (alg : SignatureAlg ProbComp M PK SK S) (n i : ℕ) (hi : i < n)
    (fallback : S) (adv : CorrAdversary alg n) :
    Pr{let x ← genKeys alg n >>= corrBody alg n none adv}[x.1 = i ∧ x.2 = true] ≤
      Pr{let b ← SignatureAlg.strongUnforgeableExperiment (reduceC alg n i fallback adv)}[
        b = true] := by
  have hn : n = i + 1 + (n - 1 - i) := by omega
  have hsplit : genKeys alg n = (genKeys alg i >>= fun before => alg.keygen >>= fun kp =>
      genKeys alg (n - 1 - i) >>= fun after => pure (before ++ kp :: after)) := by
    conv_lhs => rw [hn]
    exact genKeys_split alg (n - 1 - i) i
  calc Pr{let x ← genKeys alg n >>= corrBody alg n none adv}[x.1 = i ∧ x.2 = true]
      = Pr{let x ← genKeys alg i >>= fun before => alg.keygen >>= fun kp =>
          genKeys alg (n - 1 - i) >>= fun after =>
            corrBody alg n none adv (before ++ kp :: after)}[x.1 = i ∧ x.2 = true] := by
        rw [hsplit]
        simp only [bind_assoc, pure_bind]
    _ = Pr{let x ← alg.keygen >>= fun kp => genKeys alg i >>= fun before =>
          genKeys alg (n - 1 - i) >>= fun after =>
            corrBody alg n none adv (before ++ kp :: after)}[x.1 = i ∧ x.2 = true] :=
        pr_swap _ _ _ _
    _ ≤ _ := by
        rw [experiment_reduceC]
        apply prEvent_bind_mono_of_forall_le
        rintro ⟨pk, sk⟩
        apply prEvent_bind_mono_of_forall_le_of_support
        intro before hb
        have hbl := length_of_mem_support_genKeys alg i before hb
        subst hbl
        apply prEvent_bind_mono_of_forall_le
        intro after
        have hmap : (before ++ (pk, sk) :: after).map Prod.fst =
            before.map Prod.fst ++ pk :: after.map Prod.fst := by simp
        simp only [corrBody, hmap]
        rw [prEvent_hide alg n _ before.length]
        swap
        · intro z hz
          apply prEvent_eq_zero_of_forall_mem_support
          rintro x hx ⟨h1, h2⟩
          simp only [mem_support_bind_iff, mem_support_pure_iff] at hx
          obtain ⟨v, -, rfl⟩ := hx
          simp only at h1 h2
          rw [h1] at h2
          simp [hz] at h2
        apply prEvent_bind_mono_of_forall_le
        rintro ⟨⟨⟨j, m⟩, s⟩, log, corr⟩
        by_cases hj : j = before.length
        · subst hj
          have hpk : (before.map Prod.fst ++ pk :: after.map Prod.fst)[before.length]? =
              some pk := by
            rw [List.getElem?_append_right (by simp)]
            simp
          cases s with
          | none => simp [muAlg]
          | some σ =>
            simp only [muAlg, hpk, Option.getD_some]
            apply prEvent_bind_mono_of_forall_le
            intro v
            simp only [SignatureAlg.signingLogContains]
            by_cases h1 : (⟨(before.length, m), some σ⟩ : (_ : ℕ × M) × Option S) ∈ log
            · cases v <;> simp [h1]
            · have h2 : (⟨m, σ⟩ : (_ : M) × S) ∉ projLog before.length log :=
                fun h => h1 (mem_of_mem_projLog _ log m σ h)
              cases v
              · simp [h1, h2]
              · simp [h1, h2]
                split <;> simp
        · simp [hj]

open scoped Classical in
/-- **Multi-user SUF-CMA with adaptive corruptions.** For every forger against `n` users that may
corrupt any of them adaptively, its advantage is at most the sum over users `i < n` of the
single-user SUF-CMA advantage of `reduceC alg n i fallback adv`. -/
theorem mu_corr_suf_le_sum (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (fallback : S)
    (adv : CorrAdversary alg n) :
    corrAdvantage alg n adv ≤
      ∑ i ∈ Finset.range n, SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
        (reduceC alg n i fallback adv) := by
  have key := (corr_le_sum alg n adv).trans
    (Finset.sum_le_sum fun i hi => pr_user_corr_le alg n i (Finset.mem_range.mp hi) fallback adv)
  simpa only [SignatureAlg.strongUnforgeableAdvantage, ProbCompRuntime.probComp_evalDist,
    prEvent_eq_evalDist_of_discrete, Set.ofPred_eq_eq_singleton] using key

/-- Whether a query of the game is a signing query. -/
def isSign {M : Type} : ℕ ⊕ (ℕ × M) ⊕ ℕ → Bool
  | .inr (.inl _) => true
  | _ => false

/-- **Query budget of `reduceC`**: if the forger makes at most `qs` signing queries on every key
list, the reduction for user `i` makes at most `qs` signing queries. -/
theorem reduceC_queryBound (alg : SignatureAlg ProbComp M PK SK S) (n i : ℕ) (fallback : S)
    (adv : CorrAdversary alg n) (qs : ℕ)
    (h : ∀ pks, IsQueryBoundP (adv.main pks) (fun t => isSign t = true) qs) (pk : PK) :
    IsQueryBoundP ((reduceC alg n i fallback adv).main pk) (fun t => t.isRight = true) qs := by
  simp only [reduceC]
  rw [show qs = 0 + (0 + (qs + 0)) by simp]
  refine isQueryBoundP_bind amb_queryBound fun before _ => ?_
  refine isQueryBoundP_bind amb_queryBound fun after _ => ?_
  refine isQueryBoundP_bind ?_ fun _ _ => isQueryBoundP_pure _ _ _
  apply (h _).simulateQ_of_step
  · rintro (t | ⟨j, m⟩ | j) ht
    · simp [isSign] at ht
    · simp only [implC, implR]
      split
      · exact amb_queryBound.mono (by omega)
      · simp
      · simp
    · simp [isSign] at ht
  · rintro (t | im | j) ht
    · simp [implC]
    · simp [isSign] at ht
    · simp [implC]

end MultiUser

end Reduction

#print axioms Reduction.MultiUser.mu_corr_suf_le_sum
#print axioms Reduction.MultiUser.reduceC_queryBound
