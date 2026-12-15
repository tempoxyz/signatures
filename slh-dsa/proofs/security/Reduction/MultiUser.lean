import Reduction.ExternalSuf

/-!
# Multi-user strong unforgeability

A deployed signature scheme has many users, each with an independently generated key pair; an
attacker may ask any user for signatures and wins by a fresh valid signature under **any** user's
key.  This file defines that game for an arbitrary scheme and proves the standard guessing bound.

* `MultiUser.genKeys alg n` — `n` independent key pairs, drawn in order;
* `MultiUser.muAlg alg n` — the `n`-user system as one `SignatureAlg`: its public key is the list of
  the users' public keys, a message is `(i, m)` (user `i` signs `m`), and a signature is
  `Option S` (`none` for a user that does not exist, which never verifies).  Multi-user SUF-CMA is
  then *literally* SUF-CMA of `muAlg alg n` (`SignatureAlg.strongUnforgeableAdvantage`): a forgery
  `((i, m), some σ)` must verify under user `i`'s key and must not have been returned to the
  attacker by user `i` on `m`;
* `MultiUser.reduce n i adv` — the single-user forger that plants its challenge key as user `i`,
  draws every other user's key pair itself, answers their signing requests itself, forwards user
  `i`'s requests to its own signing oracle, and outputs the forgery's message and signature;
* `MultiUser.mu_suf_le_sum` — for every multi-user forger,
  `Adv_MU(adv) ≤ ∑_{i < n} Adv_SUF(alg, reduce n i adv)`.

Each reduction runs the attacker once and forwards only user `i`'s signing requests, so it makes at
most as many signing queries as the attacker (`reduce_queryBound`); its extra work is `n - 1` key
generations and the other users' signatures.

The bound loses a factor `n` against the single-user bound.  This is the generic guessing
argument and holds for every scheme; a tighter multi-user bound for SLH-DSA would use that each
key has its own public seed `PK.seed`, so hash queries for different users are domain-separated.
Its two PRF hops are formalized with one multi-user PRF advantage each
(`Reduction/MultiUserPrfHop.lean`, `Reduction/MultiUserPrfMsgHop.lean`, `mu_prf_hops`); the hops
after the multi-user game `G2` are not.
-/

open OracleComp OracleSpec ENNReal

namespace Reduction

namespace MultiUser

variable {M PK SK S : Type}

/-- `n` independent key pairs of `alg`, drawn in order. -/
def genKeys (alg : SignatureAlg ProbComp M PK SK S) : ℕ → ProbComp (List (PK × SK))
  | 0 => pure []
  | k + 1 => do
    let x ← alg.keygen
    let xs ← genKeys alg k
    pure (x :: xs)

/-- The `n`-user system as one signature scheme. -/
noncomputable def muAlg (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) :
    SignatureAlg ProbComp (ℕ × M) (List PK) (List (PK × SK)) (Option S) where
  keygen := do
    let keys ← genKeys alg n
    pure (keys.map Prod.fst, keys)
  sign _ keys im := match keys[im.1]? with
    | some (pk, sk) => some <$> alg.sign pk sk im.2
    | none => pure none
  verify pks im s := match pks[im.1]?, s with
    | some pk, some σ => alg.verify pk im.2 σ
    | _, _ => pure false

/-- Embedding a `ProbComp` into the attacker's interface: its sampling queries are forwarded. -/
def amb {ι : Type} {X : OracleSpec ι} {α : Type} (p : ProbComp α) : OracleComp (unifSpec + X) α :=
  simulateQ ⟨fun t => (query (spec := unifSpec + X) (.inl t) : OracleComp _ _)⟩ p

/-- A signing oracle with logging forwards an embedded `ProbComp` unchanged, with an empty log. -/
theorem run_amb (alg : SignatureAlg ProbComp M PK SK S) (pk : PK) (sk : SK) {α : Type}
    (p : ProbComp α) :
    alg.runWithSigningOracle pk sk (amb p) = (fun a => (a, [])) <$> p := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [amb, SignatureAlg.runWithSigningOracle]
  | query_bind t k ih =>
    simp only [SignatureAlg.runWithSigningOracle, amb, SignatureAlg.signingOracle,
      OracleSpec.passthrough, QueryImpl.passthrough_add] at ih ⊢
    simp only [simulateQ_bind, simulateQ_query, WriterT.run_bind] at ih ⊢
    simp
    exact congrArg _ (funext fun a => ih a)

/-- The users seen by the reduction for user `i`: user `i` is the challenge (`none`); the others
are the reduction's own key pairs. -/
def others (before after : List (PK × SK)) : List (Option (PK × SK)) :=
  before.map some ++ none :: after.map some

/-- How the reduction answers the attacker: user `i`'s requests are forwarded to the reduction's
signing oracle; another user's are signed with that user's key pair; a missing user gets
`none`. -/
def implR (alg : SignatureAlg ProbComp M PK SK S) (before after : List (PK × SK)) :
    QueryImpl (unifSpec + (ℕ × M →ₒ Option S)) (OracleComp (unifSpec + (M →ₒ S))) where
  toFun
  | .inl t => (query (spec := unifSpec + (M →ₒ S)) (.inl t) : OracleComp _ _)
  | .inr im => match (others before after)[im.1]? with
    | some (some (pk, sk)) => amb (some <$> alg.sign pk sk im.2)
    | some none => some <$> (query (spec := unifSpec + (M →ₒ S)) (.inr im.2) : OracleComp _ S)
    | none => pure none

/-- **The reduction for user `i`** of an `n`-user forger: plant the challenge key as user `i`, draw
the other `n - 1` key pairs, run the forger once under `implR`, output its message and signature
(`fallback` if it output `none`, which never wins). -/
noncomputable def reduce (alg : SignatureAlg ProbComp M PK SK S) (n i : ℕ) (fallback : S)
    (adv : SignatureAlg.StrongUnforgeableAdversary (muAlg alg n)) :
    SignatureAlg.StrongUnforgeableAdversary alg where
  main pk := do
    let before ← amb (genKeys alg i)
    let after ← amb (genKeys alg (n - 1 - i))
    let out ← simulateQ (implR alg before after)
      (adv.main (before.map Prod.fst ++ pk :: after.map Prod.fst))
    return (out.1.2, out.2.getD fallback)

/-- User `i`'s entries of a multi-user signing log, as a single-user log. -/
def projLog (i : ℕ) (log : QueryLog (ℕ × M →ₒ Option S)) : QueryLog (M →ₒ S) :=
  log.filterMap fun e => if e.1.1 = i then (e.2 : Option S).map fun σ => ⟨e.1.2, σ⟩ else none

/-- The reduction's view of the users agrees with the real key list everywhere but at user `i`. -/
theorem others_getElem? (before after : List (PK × SK)) (pk : PK) (sk : SK) (j : ℕ) :
    (others before after)[j]? =
      if j = before.length then some none
      else ((before ++ (pk, sk) :: after)[j]?).map some := by
  unfold others
  rcases Nat.lt_trichotomy j before.length with h | h | h
  · rw [ite_eq_right (by omega), List.getElem?_append_left (by simpa using h),
      List.getElem?_append_left h, List.getElem?_map]
  · subst h
    rw [ite_eq_left rfl, List.getElem?_append_right (by simp)]
    simp
  · rw [ite_eq_right (by omega), List.getElem?_append_right (by simp; omega),
      List.getElem?_append_right (by omega)]
    obtain ⟨d, rfl⟩ : ∃ d, j = before.length + 1 + d := ⟨j - before.length - 1, by omega⟩
    simp [show before.length + 1 + d - before.length = d + 1 by omega, List.getElem?_map]

theorem projLog_append (i : ℕ) (l₁ l₂ : QueryLog (ℕ × M →ₒ Option S)) :
    projLog i (l₁ ++ l₂) = projLog i l₁ ++ projLog i l₂ := List.filterMap_append

/-- Key lists drawn by `genKeys alg k` have length `k`. -/
theorem length_of_mem_support_genKeys (alg : SignatureAlg ProbComp M PK SK S) :
    ∀ (k : ℕ) (keys : List (PK × SK)), keys ∈ support (genKeys alg k) → keys.length = k
  | 0, keys, h => by simpa [genKeys] using h
  | k + 1, keys, h => by
    simp only [genKeys, mem_support_bind_iff, mem_support_pure_iff] at h
    obtain ⟨x, -, xs, hxs, rfl⟩ := h
    simp [length_of_mem_support_genKeys alg k xs hxs]

/-- Drawing `i + 1 + r` key pairs is drawing `i`, one more, then `r`. -/
theorem genKeys_split (alg : SignatureAlg ProbComp M PK SK S) (r : ℕ) :
    ∀ i, genKeys alg (i + 1 + r) = (do
      let before ← genKeys alg i
      let x ← alg.keygen
      let after ← genKeys alg r
      pure (before ++ x :: after))
  | 0 => by rw [show 0 + 1 + r = r + 1 by omega]; simp [genKeys]
  | i + 1 => by
    rw [show i + 1 + 1 + r = (i + 1 + r) + 1 by omega]
    simp only [genKeys, genKeys_split alg r i, bind_assoc, pure_bind, List.cons_append]

/-- A logged run of an embedded `ProbComp` followed by a program is the `ProbComp` followed by
the logged run of the program. -/
theorem run_amb_bind (alg : SignatureAlg ProbComp M PK SK S) (pk : PK) (sk : SK) {α β : Type}
    (p : ProbComp β) (f : β → OracleComp (unifSpec + (M →ₒ S)) α) :
    alg.runWithSigningOracle pk sk (amb p >>= f) =
      p >>= fun b => alg.runWithSigningOracle pk sk (f b) := by
  have ha := run_amb alg pk sk p
  simp only [SignatureAlg.runWithSigningOracle, OracleSpec.passthrough,
    QueryImpl.passthrough_add] at ha ⊢
  rw [simulateQ_bind, WriterT.run_bind, ha]
  simp

/-- **Simulation.**  Running the reduction's simulation of user `i` against the real signing oracle
of the challenge key is running the forger against the `n`-user signing oracle of the full key
list, with the log restricted to user `i`. -/
theorem run_implR (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (before after : List (PK × SK))
    (pk : PK) (sk : SK) (pks : List PK) {α : Type}
    (oa : OracleComp (unifSpec + (ℕ × M →ₒ Option S)) α) :
    alg.runWithSigningOracle pk sk (simulateQ (implR alg before after) oa) =
      (fun z => (z.1, projLog before.length z.2)) <$>
        (muAlg alg n).runWithSigningOracle pks (before ++ (pk, sk) :: after) oa := by
  induction oa using OracleComp.inductionOn with
  | pure a => simp [SignatureAlg.runWithSigningOracle, projLog]
  | query_bind t k ih =>
    cases t with
    | inl t =>
      simp only [SignatureAlg.runWithSigningOracle, SignatureAlg.signingOracle,
        OracleSpec.passthrough, QueryImpl.passthrough_add] at ih ⊢
      simp only [simulateQ_bind, simulateQ_query, WriterT.run_bind, ih]
      simp [implR]
    | inr im =>
      obtain ⟨j, m⟩ := im
      have ho := others_getElem? before after pk sk j
      by_cases hj : j = before.length
      · subst hj
        rw [ite_eq_left rfl] at ho
        have hk : (before ++ (pk, sk) :: after)[before.length]? = some (pk, sk) := by simp
        simp only [SignatureAlg.runWithSigningOracle, SignatureAlg.signingOracle,
          OracleSpec.passthrough, QueryImpl.passthrough_add] at ih ⊢
        simp only [simulateQ_bind, simulateQ_query, WriterT.run_bind, ih]
        simp [implR, ho, muAlg, projLog]
      · rw [ite_eq_right hj] at ho
        simp only [SignatureAlg.runWithSigningOracle, SignatureAlg.signingOracle,
          OracleSpec.passthrough, QueryImpl.passthrough_add] at ih ⊢
        cases hkj : (before ++ (pk, sk) :: after)[j]? with
        | none =>
          rw [hkj] at ho
          simp only [simulateQ_bind, simulateQ_query, WriterT.run_bind, ih]
          simp [implR, ho, muAlg, hkj, projLog]
        | some kp =>
          rw [hkj] at ho
          obtain ⟨pk', sk'⟩ := kp
          have ha := run_amb alg pk sk (some <$> alg.sign pk' sk' m)
          simp only [SignatureAlg.runWithSigningOracle, SignatureAlg.signingOracle,
            OracleSpec.passthrough, QueryImpl.passthrough_add] at ha
          simp only [simulateQ_bind, simulateQ_query, WriterT.run_bind, ih]
          simp [implR, ho, muAlg, hkj, ha, projLog, hj]

/-- A pair in user `i`'s projected log was returned by user `i`. -/
theorem mem_of_mem_projLog (i : ℕ) (log : QueryLog (ℕ × M →ₒ Option S)) (m : M) (σ : S)
    (h : (⟨m, σ⟩ : (_ : M) × S) ∈ projLog i log) :
    (⟨(i, m), some σ⟩ : (_ : ℕ × M) × Option S) ∈ log := by
  obtain ⟨⟨⟨j, m'⟩, s⟩, hw, hd⟩ := List.mem_filterMap.mp h
  by_cases hj : j = i
  · subst hj
    cases s with
    | none => simp at hd
    | some σ' =>
      simp only [ite_true, Option.map_some, Option.some.injEq, Sigma.mk.injEq] at hd
      obtain ⟨rfl, hσ⟩ := hd
      have : σ' = σ := eq_of_heq hσ
      subst this
      exact hw
  · simp [hj] at hd

open scoped Classical in
/-- The single-user experiment of `reduce n i`, written as a run of the `n`-user game on the key
list `before ++ (pk, sk) :: after`. -/
theorem experiment_reduce (alg : SignatureAlg ProbComp M PK SK S) (n i : ℕ) (fallback : S)
    (adv : SignatureAlg.StrongUnforgeableAdversary (muAlg alg n)) :
    SignatureAlg.strongUnforgeableExperiment (reduce alg n i fallback adv) = do
      let (pk, sk) ← alg.keygen
      let before ← genKeys alg i
      let after ← genKeys alg (n - 1 - i)
      let z ← (muAlg alg n).runWithSigningOracle
        (before.map Prod.fst ++ pk :: after.map Prod.fst) (before ++ (pk, sk) :: after)
        (adv.main (before.map Prod.fst ++ pk :: after.map Prod.fst))
      let v ← alg.verify pk z.1.1.2 (z.1.2.getD fallback)
      return (!SignatureAlg.signingLogContains (projLog before.length z.2) z.1.1.2
        (z.1.2.getD fallback) && v) := by
  simp only [SignatureAlg.strongUnforgeableExperiment, reduce]
  congr 1
  funext x
  obtain ⟨pk, sk⟩ := x
  simp only [run_amb_bind, bind_assoc]
  congr 1
  funext before
  congr 1
  funext after
  rw [bind_pure_comp, Guarded.runWithSigningOracle_map,
    run_implR alg n before after pk sk (before.map Prod.fst ++ pk :: after.map Prod.fst)]
  simp

/-- Two independent draws commute under any event of a continuation. -/
theorem pr_swap {α β γ : Type} (mx : ProbComp α) (my : ProbComp β) (f : α → β → ProbComp γ)
    (p : γ → Prop) :
    Pr{let y ← mx >>= fun a => my >>= fun b => f a b}[p y] =
      Pr{let y ← my >>= fun b => mx >>= fun a => f a b}[p y] := by
  simp only [map_bind]
  exact prEvent_bind_bind_swap_of_uniform mx my (fun a b => p <$> f a b)

open scoped Classical in
/-- One run of the `n`-user game on the key list `keys`, reporting the forged user index and
whether the forger won. -/
noncomputable def body (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ)
    (adv : SignatureAlg.StrongUnforgeableAdversary (muAlg alg n)) (keys : List (PK × SK)) :
    ProbComp (ℕ × Bool) := do
  let z ← (muAlg alg n).runWithSigningOracle (keys.map Prod.fst) keys
    (adv.main (keys.map Prod.fst))
  let v ← (muAlg alg n).verify (keys.map Prod.fst) z.1.1 z.1.2
  return (z.1.1.1, !SignatureAlg.signingLogContains z.2 z.1.1 z.1.2 && v)

/-- A forgery of `muAlg alg n` that verifies names one of the `n` users. -/
theorem lt_of_mem_support_verify (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ)
    (pks : List PK) (hlen : pks.length = n) (im : ℕ × M) (s : Option S)
    (h : true ∈ support ((muAlg alg n).verify pks im s)) : im.1 < n := by
  by_contra hn
  have hnone : pks[im.1]? = none := List.getElem?_eq_none (by omega)
  simp [muAlg, hnone] at h

open scoped Classical in
/-- The `n`-user win splits over the forged user. -/
theorem experiment_le_sum (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ)
    (adv : SignatureAlg.StrongUnforgeableAdversary (muAlg alg n)) :
    Pr{let b ← SignatureAlg.strongUnforgeableExperiment adv}[b = true] ≤
      ∑ i ∈ Finset.range n, Pr{let x ← genKeys alg n >>= body alg n adv}[x.1 = i ∧ x.2 = true] := by
  refine le_trans ?_ (prEvent_exists_finset_le _ _ _)
  simp only [SignatureAlg.strongUnforgeableExperiment, muAlg, bind_assoc, pure_bind]
  apply prEvent_bind_mono_of_forall_le_of_support
  intro keys hkeys
  have hlen : (keys.map Prod.fst).length = n := by
    simp [length_of_mem_support_genKeys alg n keys hkeys]
  simp only [body]
  apply prEvent_bind_mono_of_forall_le
  rintro ⟨⟨im, s⟩, log⟩
  apply prEvent_bind_mono_of_forall_le_of_support
  intro v hv
  dsimp only at hv ⊢
  cases v with
  | false => simp
  | true =>
    have hi := lt_of_mem_support_verify alg n _ hlen im s (by simpa [muAlg] using hv)
    simp only [SignatureAlg.signingLogContains]
    by_cases hc : (⟨im, s⟩ : (_ : ℕ × M) × Option S) ∈ log <;> simp [hi, hc]

open scoped Classical in
/-- Forgeries on user `i` are forgeries of the reduction for user `i`. -/
theorem pr_user_le (alg : SignatureAlg ProbComp M PK SK S) (n i : ℕ) (hi : i < n) (fallback : S)
    (adv : SignatureAlg.StrongUnforgeableAdversary (muAlg alg n)) :
    Pr{let x ← genKeys alg n >>= body alg n adv}[x.1 = i ∧ x.2 = true] ≤
      Pr{let b ← SignatureAlg.strongUnforgeableExperiment (reduce alg n i fallback adv)}[
        b = true] := by
  have hn : n = i + 1 + (n - 1 - i) := by omega
  calc Pr{let x ← genKeys alg n >>= body alg n adv}[x.1 = i ∧ x.2 = true]
      = Pr{let x ← genKeys alg i >>= fun before => alg.keygen >>= fun kp =>
          genKeys alg (n - 1 - i) >>= fun after =>
            body alg n adv (before ++ kp :: after)}[x.1 = i ∧ x.2 = true] := by
        have hsplit : genKeys alg n = (genKeys alg i >>= fun before => alg.keygen >>= fun kp =>
            genKeys alg (n - 1 - i) >>= fun after => pure (before ++ kp :: after)) := by
          conv_lhs => rw [hn]
          exact genKeys_split alg (n - 1 - i) i
        rw [hsplit]
        simp only [bind_assoc, pure_bind]
    _ = Pr{let x ← alg.keygen >>= fun kp => genKeys alg i >>= fun before =>
          genKeys alg (n - 1 - i) >>= fun after =>
            body alg n adv (before ++ kp :: after)}[x.1 = i ∧ x.2 = true] := pr_swap _ _ _ _
    _ ≤ _ := by
        rw [experiment_reduce]
        apply prEvent_bind_mono_of_forall_le
        rintro ⟨pk, sk⟩
        apply prEvent_bind_mono_of_forall_le_of_support
        intro before hb
        have hbl := length_of_mem_support_genKeys alg i before hb
        apply prEvent_bind_mono_of_forall_le
        intro after
        simp only [body]
        have hmap : (before ++ (pk, sk) :: after).map Prod.fst =
            before.map Prod.fst ++ pk :: after.map Prod.fst := by simp
        rw [hmap]
        apply prEvent_bind_mono_of_forall_le
        rintro ⟨⟨⟨j, m⟩, s⟩, log⟩
        by_cases hj : j = i
        · subst hj
          have hpk : (before.map Prod.fst ++ pk :: after.map Prod.fst)[j]? = some pk := by
            rw [List.getElem?_append_right (by simp [hbl])]
            simp [hbl]
          cases s with
          | none => simp [muAlg, hpk]
          | some σ =>
            simp only [muAlg, hpk, Option.getD_some, hbl]
            apply prEvent_bind_mono_of_forall_le
            intro v
            simp only [SignatureAlg.signingLogContains]
            by_cases h1 : (⟨(j, m), some σ⟩ : (_ : ℕ × M) × Option S) ∈ log
            · cases v <;> simp [h1]
            · have h2 : (⟨m, σ⟩ : (_ : M) × S) ∉ projLog j log :=
                fun h => h1 (mem_of_mem_projLog j log m σ h)
              cases v <;> simp [h1, h2]
        · simp [hj]

open scoped Classical in
/-- **Multi-user SUF-CMA.**  For every forger against `n` users, its advantage is at most the sum
over users `i < n` of the single-user SUF-CMA advantage of `reduce alg n i fallback adv`. -/
theorem mu_suf_le_sum (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (fallback : S)
    (adv : SignatureAlg.StrongUnforgeableAdversary (muAlg alg n)) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp adv ≤
      ∑ i ∈ Finset.range n, SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp
        (reduce alg n i fallback adv) := by
  have key := (experiment_le_sum alg n adv).trans
    (Finset.sum_le_sum fun i hi => pr_user_le alg n i (Finset.mem_range.mp hi) fallback adv)
  simpa only [SignatureAlg.strongUnforgeableAdvantage, ProbCompRuntime.probComp_evalDist,
    prEvent_eq_evalDist_of_discrete, Set.ofPred_eq_eq_singleton] using key

/-- An embedded `ProbComp` makes no signing query. -/
theorem amb_queryBound {X : Type} {p : ProbComp X} :
    IsQueryBoundP (amb (X := M →ₒ S) p) (fun t => t.isRight = true) 0 := by
  induction p using OracleComp.inductionOn with
  | pure a => simp [amb]
  | query_bind t k ih =>
    simp only [amb, simulateQ_bind, simulateQ_query] at ih ⊢
    simpa using ih

/-- **Query budget of `reduce`**: if the forger makes at most `qs` signing queries on every key
list, the reduction for user `i` makes at most `qs` signing queries. -/
theorem reduce_queryBound (alg : SignatureAlg ProbComp M PK SK S) (n i : ℕ) (fallback : S)
    (adv : SignatureAlg.StrongUnforgeableAdversary (muAlg alg n)) (qs : ℕ)
    (h : ∀ pks, IsQueryBoundP (adv.main pks) (fun t => t.isRight = true) qs) (pk : PK) :
    IsQueryBoundP ((reduce alg n i fallback adv).main pk) (fun t => t.isRight = true) qs := by
  simp only [reduce]
  rw [show qs = 0 + (0 + (qs + 0)) by simp]
  refine isQueryBoundP_bind amb_queryBound fun before _ => ?_
  refine isQueryBoundP_bind amb_queryBound fun after _ => ?_
  refine isQueryBoundP_bind ?_ fun _ _ => isQueryBoundP_pure _ _ _
  apply (h _).simulateQ_of_step
  · rintro (t | ⟨j, m⟩) ht
    · simp at ht
    · simp only [implR]
      split
      · exact amb_queryBound.mono (by omega)
      · simp
      · simp
  · rintro (t | im) ht
    · simp [implR]
    · simp at ht

end MultiUser

end Reduction

#print axioms Reduction.MultiUser.mu_suf_le_sum
#print axioms Reduction.MultiUser.reduce_queryBound
