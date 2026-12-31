import Reduction.WotsFinal

/-!
# The last WOTS hybrid over an arbitrary instance list

`Reduction.WotsFinal` bounds the last hybrid `hyb (w - 2)` of the WOTS game over the fixed instance
list `wotsInsts vp`, at the caps `wotsChainTargets` and `wotsStepTargets`. This file states the same
step over any instance list `insts` and any caps, under two hypotheses:

* `StepKeyInj prims insts`: distinct chain steps of the instances in `insts` have distinct tweaks
  (`stepKeyInj_wotsInsts` gives it for `wotsInsts vp` from `Structural`);
* the caps cover every target the reductions issue: `#insts · len` for SM-PRE and
  `#insts · len · w` for SM-TCR.

The proofs are those of `Reduction.WotsFinal`, with the instance list and the caps as parameters.
The multi-user bound (`status/MU-TIGHT.md`, piece 6) uses it for the instances of all `n` users,
whose tweaks carry the user.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal TweakableHash

namespace Reduction

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]

namespace WotsOn

open WotsFinal (nested_run vector_push_ofFn vector_back_push vector_zero_eq ofFnM_run_sample
  ofFnM_run_det outer simImpl outer_lift sim_step stepKey stepKey_inj reservedKey_stepKey
  preCount_succ preCount_le tcrCount_succ tcrCount_le sigVal hybSig_last)

/-! ## Instance lists, caps and the two reductions -/

section Setup

variable (prims) in
/-- Distinct chain steps of the instances in `insts` have distinct tweaks. -/
def StepKeyInj (insts : List Adrs) : Prop :=
  ∀ {a a' : Adrs}, a ∈ insts → a' ∈ insts → ∀ {i i' t t' : ℕ}, i < vp.params.len →
    i' < vp.params.len → t < vp.params.w - 1 → t' < vp.params.w - 1 →
    stepKey prims a i t = stepKey prims a' i' t' → a = a' ∧ i = i' ∧ t = t'

theorem stepKeyInj_wotsInsts (hS : Structural vp prims) : StepKeyInj prims (wotsInsts vp) :=
  fun ha ha' _ _ _ _ hi hi' ht ht' h => stepKey_inj hS ha ha' hi hi' ht ht' h

variable (pkSeedDist : ProbComp prims.PkSeed)

/-- SM-PRE on `F` for the WOTS+ chains at cap `cap`. -/
abbrev preP (cap : ℕ) :
    SM_DT_PRE_Problem Unit prims.PkSeed prims.AdrsKey prims.Y prims.Y prims.Y :=
  { wotsPreProblem vp prims pkSeedDist with numTargets := cap }

/-- SM-TCR on `F` for the WOTS+ chain steps at cap `cap`. -/
abbrev tcrP (cap : ℕ) : SM_DT_TCR_Problem Unit prims.PkSeed prims.AdrsKey prims.Y prims.Y :=
  { wotsTcrProblem vp prims pkSeedDist with numTargets := cap }

/-- `rPre` over the instance list `insts`, against the SM-PRE problem at cap `cap`. -/
noncomputable def rPreOn (insts : List Adrs) (cap : ℕ) (W : WotsGame.Adversary prims) :
    TweakableHash.SM_DT_PRE_Adversary (preP pkSeedDist cap) where
  State := W.State × List (WotsGame.Entry prims)
  choose :=
    WotsGame.simChoose W insts (preStart pkSeedDist) (preChainHash pkSeedDist)
      (preColl pkSeedDist)
  invert := fun st pk => do
    let (j, m', sig') ← W.forge st.1 pk
    return preAnswer pk st.2 j m' sig'

/-- `rTcr` over the instance list `insts`, against the SM-TCR problem at cap `cap`. -/
noncomputable def rTcrOn (insts : List Adrs) (cap : ℕ) (W : WotsGame.Adversary prims) :
    TweakableHash.SM_DT_TCR_Adversary (tcrP pkSeedDist cap) where
  State := W.State × List (WotsGame.Entry prims)
  choose :=
    WotsGame.simChoose W insts (tcrStart pkSeedDist) (tcrChainHash pkSeedDist)
      (wtcrColl pkSeedDist)
  forge := fun st pk => do
    let (j, m', sig') ← W.forge st.1 pk
    return tcrAnswer pk st.2 j m' sig'

end Setup

section Pre
variable (pkSeedDist : ProbComp prims.PkSeed) (insts : List Adrs) (cap : ℕ)

/-- The two game oracles of SM-PRE (challenge and collection) at seed `pk`. -/
noncomputable abbrev preO₂ (pk : prims.PkSeed) :
    QueryImpl (SM_DT_PRE_challengeSpec prims.AdrsKey prims.Y +
      collectionSpec (preP pkSeedDist cap).thColl)
      (StateT (SM_DT_PRE_State prims.AdrsKey prims.Y) ProbComp) :=
  SM_DT_PRE_challengeOracle (preP pkSeedDist cap) pk +
    collectionOracle (Q := prims.AdrsKey × prims.Y) Prod.fst
      (preP pkSeedDist cap).thColl pk

theorem preColl_run (pk : prims.PkSeed) (key : prims.AdrsKey) (xs : List prims.Y)
    (qs : List (prims.AdrsKey × prims.Y)) (tws : List prims.AdrsKey)
    (h : ¬ TweakReserved Prod.fst qs key) :
    (simulateQ (outer (preO₂ pkSeedDist cap pk)) (preColl pkSeedDist key xs)).run (qs, tws) =
      pure (prims.Thash pk key xs, (qs, tws ++ [key])) := by
  simp [preColl, outer, preO₂, collectionOracle, h]
  rfl

theorem preChal_run (pk : prims.PkSeed) (key : prims.AdrsKey)
    (qs : List (prims.AdrsKey × prims.Y)) (tws : List prims.AdrsKey)
    (hlen : qs.length < cap) (hfresh : TweakFresh Prod.fst qs tws key) :
    (simulateQ (outer (preO₂ pkSeedDist cap pk)) (preChal pkSeedDist key)).run (qs, tws) =
      (fun u => (prims.Thash pk key [u], (qs ++ [(key, u)], tws))) <$>
        ($ᵗ prims.Y : ProbComp prims.Y) := by
  have h1 := SM_DT_PRE_challengeOracle_run_of_fresh
    (prob := preP pkSeedDist cap) (pk := pk) (t := key) (qsChal := qs)
    (twsColl := tws) hlen hfresh
  simp only [preChal, outer, preO₂, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
  rw [h1]
  simp [wotsPreProblem, fHash]

theorem pre_chain_run (pk : prims.PkSeed) (ad : Adrs) (x : prims.Y) (i s : ℕ)
    (qs : List (prims.AdrsKey × prims.Y)) (tws : List prims.AdrsKey)
    (hfresh : ∀ j < s, ¬ TweakReserved Prod.fst qs (prims.adrsToKey (ad.setHashAddress (i + j)))) :
    (simulateQ (outer (preO₂ pkSeedDist cap pk)) (chainWith (preChainHash pkSeedDist) ad x i s)).run
        (qs, tws) =ᵈ
      (pure (chain prims pk ad x i s,
        (qs, tws ++ (List.range s).map fun j => prims.adrsToKey (ad.setHashAddress (i + j)))) :
        ProbComp _) := by
  induction s with
  | zero => simp [chainWith_zero]
  | succ s ih =>
    rw [chainWith_succ, simulateQ_bind, StateT.run_bind]
    refine ((ih fun j hj => hfresh j (Nat.lt_succ_of_lt hj)).bind_left _).trans ?_
    rw [pure_bind]
    simp only [preChainHash]
    rw [preColl_run pkSeedDist cap pk _ _ qs _ (hfresh s (Nat.lt_succ_self s)), chain_succ,
      List.range_succ, List.map_append, ← List.append_assoc]
    exact EvalDistEq.rfl

/-- Invariant relating the mirrored signing history to the SM-PRE game state. -/
structure PreInv (pk : prims.PkSeed) (hist : List (WotsGame.Entry prims))
    (σ : SM_DT_PRE_State prims.AdrsKey prims.Y) : Prop where
  nodup : (hist.map (·.1)).Nodup
  mem : ∀ e ∈ hist, e.1 ∈ insts
  tops : ∀ e ∈ hist, e.2.2.2 = wotsPkFromSigTops prims e.2.2.1 e.2.1 pk e.1
  len : σ.1.length = (hist.map fun e => preCount e.2.1 vp.params.len).sum
  tgt : ∀ j e, hist[j]? = some e → ∀ i : Fin vp.params.len,
    chainStepsCore prims.core e.2.1 i.val ≠ 0 →
    ∃ u, σ.1[preTargetIndex hist j i.val]? =
        some (stepKey prims e.1 i.val (chainStepsCore prims.core e.2.1 i.val - 1), u) ∧
      prims.F pk ((wotsChainAdrs e.1 i.val).setHashAddress
        (chainStepsCore prims.core e.2.1 i.val - 1)) u = e.2.2.1[i.val]
  qs : ∀ q ∈ σ.1, ∃ e ∈ hist, ∃ i, i < vp.params.len ∧ chainStepsCore prims.core e.2.1 i ≠ 0 ∧
    q.1 = stepKey prims e.1 i (chainStepsCore prims.core e.2.1 i - 1)
  tws : ∀ k ∈ σ.2, WotsGame.reservedKey (insts) k = false ∨
    ∃ e ∈ hist, ∃ i t, i < vp.params.len ∧ chainStepsCore prims.core e.2.1 i ≤ t ∧
      t < vp.params.w - 1 ∧ k = stepKey prims e.1 i t

theorem hist_length_lt {hist : List (WotsGame.Entry prims)} (hnodup : (hist.map (·.1)).Nodup)
    (hmem : ∀ e ∈ hist, e.1 ∈ insts) {a : Adrs} (ha : a ∈ insts)
    (hnew : a ∉ hist.map (·.1)) : hist.length + 1 ≤ insts.length := by
  have h1 : (a :: hist.map (·.1)).Nodup := List.nodup_cons.mpr ⟨hnew, hnodup⟩
  have h2 : a :: hist.map (·.1) ⊆ insts := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
      exact hmem e he
  have h3 := (List.subperm_of_subset h1 h2).length_le
  simpa [wotsInsts] using h3

theorem sum_preCount_le (hist : List (WotsGame.Entry prims)) :
    (hist.map fun e => preCount e.2.1 vp.params.len).sum ≤ hist.length * vp.params.len := by
  induction hist with
  | nil => simp
  | cons e hist ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := preCount_le e.2.1 vp.params.len
    omega

theorem pre_hcoll (pk : prims.PkSeed) (hist : List (WotsGame.Entry prims))
    (σ : SM_DT_PRE_State prims.AdrsKey prims.Y) (key : prims.AdrsKey) (xs : List prims.Y)
    (hI : PreInv insts pk hist σ) (hres : WotsGame.reservedKey (insts) key = false) :
    ∃ σ', (simulateQ (outer (preO₂ pkSeedDist cap pk)) (preColl pkSeedDist key xs)).run σ =ᵈ
      (pure (prims.Thash pk key xs, σ') : ProbComp _) ∧ PreInv insts pk hist σ' := by
  obtain ⟨qs, tws⟩ := σ
  have hnot : ¬ TweakReserved Prod.fst qs key := by
    rintro ⟨q, hq, rfl⟩
    obtain ⟨e, he, i, hi, hb, hk⟩ := hI.qs q hq
    have hbw := chainStepsCore_le prims.core e.2.1 i
    rw [hk, reservedKey_stepKey (hI.mem e he) hi (by omega)] at hres
    exact Bool.noConfusion hres
  refine ⟨(qs, tws ++ [key]), ?_, ⟨hI.nodup, hI.mem, hI.tops, hI.len, hI.tgt, hI.qs, ?_⟩⟩
  · rw [preColl_run pkSeedDist cap pk key xs qs tws hnot]
  · intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact hI.tws k hk
    · left
      rw [List.mem_singleton.mp hk]
      exact hres

theorem pre_hsign (hInj : StepKeyInj prims insts)
    (hcapP : insts.length * vp.params.len ≤ cap) (pk : prims.PkSeed)
    (hist : List (WotsGame.Entry prims)) (σ : SM_DT_PRE_State prims.AdrsKey prims.Y)
    (a : Adrs) (m : prims.Y) (hI : PreInv insts pk hist σ) (ha : a ∈ insts)
    (hnew : a ∉ hist.map (·.1)) :
    ∃ fin1 : Vector prims.Y vp.params.len → SM_DT_PRE_State prims.AdrsKey prims.Y,
      (simulateQ (outer (preO₂ pkSeedDist cap pk)) (Vector.ofFnM fun i : Fin vp.params.len =>
          preStart pkSeedDist (wotsChainAdrs a i.val) (chainStepsCore prims.core m i.val))).run σ =ᵈ
        (fun ss => (WotsGame.hybSig (vp.params.w - 2) pk a m ss, fin1 ss)) <$>
          ($ᵗ (Vector prims.Y vp.params.len) : ProbComp _) ∧
      ∀ ss, ∃ fin2,
        (simulateQ (outer (preO₂ pkSeedDist cap pk)) (wotsPkFromSigTopsWith prims.core
            (preChainHash pkSeedDist) (WotsGame.hybSig (vp.params.w - 2) pk a m ss) m a)).run
            (fin1 ss) =ᵈ
          (pure (wotsPkFromSigTops prims (WotsGame.hybSig (vp.params.w - 2) pk a m ss) m pk a,
            fin2) : ProbComp _) ∧
        PreInv insts pk (hist ++ [(a, m, WotsGame.hybSig (vp.params.w - 2) pk a m ss,
          wotsPkFromSigTops prims (WotsGame.hybSig (vp.params.w - 2) pk a m ss) m pk a)]) fin2 := by
  obtain ⟨qs, tws⟩ := σ
  have hbw : ∀ i, chainStepsCore prims.core m i ≤ vp.params.w - 1 :=
    fun i => chainStepsCore_le prims.core m i
  have hcount := hist_length_lt insts hI.nodup hI.mem ha hnew
  have hqslen : qs.length ≤ hist.length * vp.params.len := hI.len ▸ sum_preCount_le hist
  -- distinctness of the new instance's tweaks from the old state
  have hold_qs : ∀ q ∈ qs, ∀ i t, i < vp.params.len → t < vp.params.w - 1 →
      q.1 ≠ stepKey prims a i t := by
    intro q hq i t hi ht hk
    obtain ⟨e, he, i', hi', hb', hk'⟩ := hI.qs q hq
    have hbw' := chainStepsCore_le prims.core e.2.1 i'
    have := (hInj (hI.mem e he) ha hi' hi (by omega) ht (hk'.symm.trans hk)).1
    exact hnew (this ▸ List.mem_map_of_mem (f := (·.1)) he)
  have hold_tws : ∀ i t, i < vp.params.len → t < vp.params.w - 1 →
      stepKey prims a i t ∉ tws := by
    intro i t hi ht hk
    rcases hI.tws _ hk with h | ⟨e, he, i', t', hi', -, ht', hk'⟩
    · rw [reservedKey_stepKey ha hi ht] at h
      exact Bool.noConfusion h
    · have := (hInj ha (hI.mem e he) hi hi' ht ht' hk').1
      exact hnew (this ▸ List.mem_map_of_mem (f := (·.1)) he)
  -- phase 1: the revealed values
  let J : (k : ℕ) → Vector prims.Y k → SM_DT_PRE_State prims.AdrsKey prims.Y → Prop :=
    fun k us σ' => σ'.2 = tws ∧ ∃ L : List (prims.AdrsKey × prims.Y), σ'.1 = qs ++ L ∧
      L.length = preCount m k ∧
      (∀ q ∈ L, ∃ i, i < k ∧ chainStepsCore prims.core m i ≠ 0 ∧
        q.1 = stepKey prims a i (chainStepsCore prims.core m i - 1)) ∧
      (∀ i (hi : i < k), chainStepsCore prims.core m i ≠ 0 →
        L[preCount m i]? = some (stepKey prims a i (chainStepsCore prims.core m i - 1), us[i]))
  obtain ⟨fin1, h1, hJ⟩ := ofFnM_run_sample (outer (preO₂ pkSeedDist cap pk)) J
    (fun i : Fin vp.params.len =>
      preStart pkSeedDist (wotsChainAdrs a i.val) (chainStepsCore prims.core m i.val))
    (fun i u => sigVal pk a m i.val u)
    (fun i u σ' => if chainStepsCore prims.core m i.val = 0 then σ'
      else (σ'.1 ++ [(stepKey prims a i.val (chainStepsCore prims.core m i.val - 1), u)], σ'.2))
    (by
      rintro i us ⟨qs', tws'⟩ ⟨h2, L, hL, hlen, hmemL, hget⟩
      simp only at h2 hL
      subst tws' qs'
      by_cases hb : chainStepsCore prims.core m i.val = 0
      · constructor
        · simp only [preStart, hb, ite_true]
          rw [outer_lift]
          simp only [sigVal, hb, ite_true]
          exact EvalDistEq.rfl
        · intro u
          simp only [hb, ite_true]
          refine ⟨rfl, L, rfl, ?_, ?_, ?_⟩
          · rw [preCount_succ, hlen]; simp [hb]
          · intro q hq
            obtain ⟨i', hi', r⟩ := hmemL q hq
            exact ⟨i', by omega, r⟩
          · intro i' hi' hb'
            have hlt : i' < i.val := by
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with h | h
              · exact h
              · subst h; exact absurd hb hb'
            rw [hget i' hlt hb']
            simp [hlt]
      · have hbi : chainStepsCore prims.core m i.val - 1 < vp.params.w - 1 := by
          have := hbw i.val; omega
        have hfresh : TweakFresh Prod.fst (qs ++ L) tws
            (stepKey prims a i.val (chainStepsCore prims.core m i.val - 1)) := by
          refine ⟨?_, hold_tws _ _ i.isLt hbi⟩
          rintro ⟨q, hq, hk⟩
          rcases List.mem_append.mp hq with hq | hq
          · exact hold_qs q hq _ _ i.isLt hbi hk
          · obtain ⟨i', hi', hb', hk'⟩ := hmemL q hq
            have hbi' : chainStepsCore prims.core m i' - 1 < vp.params.w - 1 := by
              have := hbw i'; omega
            have := (hInj ha ha (by omega) i.isLt hbi' hbi (hk'.symm.trans hk)).2.1
            omega
        have hlen' : (qs ++ L).length < cap := by
          have h3 := preCount_le m i.val
          have h4 := Nat.mul_le_mul_right vp.params.len hcount
          rw [Nat.succ_mul] at h4
          have h6 := i.isLt
          rw [List.length_append, hlen]
          omega
        constructor
        · simp only [preStart, hb, ite_false]
          rw [show prims.adrsToKey ((wotsChainAdrs a i.val).setHashAddress
              (chainStepsCore prims.core m i.val - 1)) =
              stepKey prims a i.val (chainStepsCore prims.core m i.val - 1) from rfl,
            preChal_run pkSeedDist cap pk _ _ _ hlen' hfresh]
          simp only [sigVal, hb, ite_false]
          exact EvalDistEq.rfl
        · intro u
          simp only [hb, ite_false]
          refine ⟨rfl, L ++ [(stepKey prims a i.val (chainStepsCore prims.core m i.val - 1), u)],
            by simp, ?_, ?_, ?_⟩
          · rw [preCount_succ, List.length_append, hlen]; simp [hb]
          · intro q hq
            rcases List.mem_append.mp hq with hq | hq
            · obtain ⟨i', hi', r⟩ := hmemL q hq
              exact ⟨i', by omega, r⟩
            · rw [List.mem_singleton.mp hq]
              exact ⟨i.val, Nat.lt_succ_self _, hb, rfl⟩
          · intro i' hi' hb'
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
            · have h7 := hget i' hlt hb'
              have h8 : preCount m i' < L.length := (List.getElem?_eq_some_iff.mp h7).1
              rw [List.getElem?_append_left h8, h7]
              simp [hlt]
            · subst heq
              rw [← hlen, List.getElem?_append_right (le_refl _)]
              simp)
    (qs, tws) ⟨rfl, [], by simp, by simp [preCount], by simp, fun i hi => absurd hi (by omega)⟩
  refine ⟨fin1, ?_, ?_⟩
  · have e : (fun us : Vector prims.Y vp.params.len =>
          (Vector.ofFn fun i : Fin vp.params.len => sigVal pk a m i.val us[i], fin1 us)) =
        fun ss => (WotsGame.hybSig (vp.params.w - 2) pk a m ss, fin1 ss) :=
      funext fun ss => by rw [hybSig_last]
    rw [← e]
    exact h1
  · intro ss
    obtain ⟨h2, L, hL, hlen, hmemL, hget⟩ := hJ ss
    generalize hfin : fin1 ss = σ1 at h2 hL
    obtain ⟨qs1, tws1⟩ := σ1
    simp only at h2 hL
    subst tws1 qs1
    have hsig : ∀ i : Fin vp.params.len,
        (WotsGame.hybSig (vp.params.w - 2) pk a m ss)[i.val] = sigVal pk a m i.val ss[i] := by
      intro i
      rw [hybSig_last]
      simp
    generalize WotsGame.hybSig (vp.params.w - 2) pk a m ss = sig at hsig ⊢
    let J2 : ℕ → SM_DT_PRE_State prims.AdrsKey prims.Y → Prop :=
      fun k σ'' => σ''.1 = qs ++ L ∧ ∃ T : List prims.AdrsKey, σ''.2 = tws ++ T ∧
        ∀ key ∈ T, ∃ i t, i < k ∧ chainStepsCore prims.core m i ≤ t ∧ t < vp.params.w - 1 ∧
          key = stepKey prims a i t
    obtain ⟨fin2, h3, hJ2⟩ := ofFnM_run_det (outer (preO₂ pkSeedDist cap pk)) J2
      (fun i : Fin vp.params.len => chainWith (preChainHash pkSeedDist) (wotsChainAdrs a i.val)
        sig[i.val] (chainStepsCore prims.core m i.val)
        (vp.params.w - 1 - chainStepsCore prims.core m i.val))
      (fun i => chain prims pk (wotsChainAdrs a i.val) sig[i.val]
        (chainStepsCore prims.core m i.val) (vp.params.w - 1 - chainStepsCore prims.core m i.val))
      (fun i σ'' => (σ''.1, σ''.2 ++
        (List.range (vp.params.w - 1 - chainStepsCore prims.core m i.val)).map fun j =>
          prims.adrsToKey ((wotsChainAdrs a i.val).setHashAddress
            (chainStepsCore prims.core m i.val + j))))
      (by
        rintro i ⟨qs'', tws''⟩ ⟨hq, T, hT, hTm⟩
        simp only at hq hT
        subst qs'' tws''
        refine ⟨pre_chain_run pkSeedDist cap pk _ _ _ _ _ _ ?_, rfl, _, (List.append_assoc _ _ _), ?_⟩
        · rintro j hj ⟨q, hq, hk⟩
          have hjw : chainStepsCore prims.core m i.val + j < vp.params.w - 1 := by omega
          rcases List.mem_append.mp hq with hq | hq
          · exact hold_qs q hq _ _ i.isLt hjw hk
          · obtain ⟨i', hi', hb', hk'⟩ := hmemL q hq
            have hbi' : chainStepsCore prims.core m i' - 1 < vp.params.w - 1 := by
              have := hbw i'; omega
            have h9 := hInj ha ha hi' i.isLt hbi' hjw (hk'.symm.trans hk)
            obtain ⟨-, h10, h11⟩ := h9
            subst h10
            omega
        · intro key hkey
          rcases List.mem_append.mp hkey with hkey | hkey
          · obtain ⟨i', t, hi', r⟩ := hTm key hkey
            exact ⟨i', t, by omega, r⟩
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hkey
            have hj' := List.mem_range.mp hj
            exact ⟨i.val, _, Nat.lt_succ_self _, Nat.le_add_right _ _, by omega, rfl⟩)
      (qs ++ L, tws) ⟨rfl, [], by simp, by simp⟩
    obtain ⟨qs2, tws2⟩ := fin2
    obtain ⟨hq2, T, hT, hTm⟩ := hJ2
    simp only at hq2 hT
    subst qs2 tws2
    refine ⟨(qs ++ L, tws ++ T), ?_, ?_⟩
    · rw [wotsPkFromSigTops_eq_ofFn]
      exact h3
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.map_append, List.nodup_append]
        exact ⟨hI.nodup, by simp, by
          intro x hx y hy
          rw [List.map_singleton, List.mem_singleton] at hy
          subst hy
          exact fun h => hnew (h ▸ hx)⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact hI.mem e he
        · rw [List.mem_singleton.mp he]; exact ha
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact hI.tops e he
        · rw [List.mem_singleton.mp he]
      · simp [hlen, hI.len]
      · intro j e hj i hb
        rcases Nat.lt_or_ge j hist.length with hjl | hjl
        · have hj' : hist[j]? = some e := by rwa [List.getElem?_append_left hjl] at hj
          have hidx : preTargetIndex (hist ++ [(a, m, sig,
              wotsPkFromSigTops prims sig m pk a)]) j i.val = preTargetIndex hist j i.val := by
            simp only [preTargetIndex]
            rw [List.getElem?_append_left hjl, List.take_append_of_le_length hjl.le]
          obtain ⟨u, hu, hF⟩ := hI.tgt j e hj' i hb
          refine ⟨u, ?_, hF⟩
          rw [hidx]
          have h8 := (List.getElem?_eq_some_iff.mp hu).1
          show (qs ++ L)[_]? = _
          rw [List.getElem?_append_left h8]
          exact hu
        · have hjeq : j = hist.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1
            simp at this
            omega
          subst hjeq
          have he : e = (a, m, sig, wotsPkFromSigTops prims sig m pk a) := by
            simpa using hj.symm
          subst he
          have hidx : preTargetIndex (hist ++ [(a, m, sig,
              wotsPkFromSigTops prims sig m pk a)]) hist.length i.val =
              qs.length + preCount m i.val := by
            simp [preTargetIndex, hI.len]
          refine ⟨ss[i], ?_, ?_⟩
          · rw [hidx]
            show (qs ++ L)[_]? = _
            rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
            exact hget i.val i.isLt hb
          · show _ = sig[i.val]
            rw [hsig i]
            simp only [sigVal]
            simp only [hb, ite_false]
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · obtain ⟨e, he, r⟩ := hI.qs q hq
          exact ⟨e, List.mem_append_left _ he, r⟩
        · obtain ⟨i', hi', r⟩ := hmemL q hq
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), i', hi', r⟩
      · intro k hk
        rcases List.mem_append.mp hk with hk | hk
        · rcases hI.tws k hk with h | ⟨e, he, r⟩
          · exact Or.inl h
          · exact Or.inr ⟨e, List.mem_append_left _ he, r⟩
        · obtain ⟨i', t, hi', r⟩ := hTm k hk
          exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), i', t, hi', r⟩

end Pre

/-! ## The SM-TCR reduction: invariant and per-query analysis -/

section Tcr
variable (pkSeedDist : ProbComp prims.PkSeed) (insts : List Adrs) (cap : ℕ)

/-- The two game oracles of SM-TCR (challenge and collection) at seed `pk`. -/
abbrev tcrO₂ (pk : prims.PkSeed) :
    QueryImpl (SM_DT_TCR_challengeSpec prims.AdrsKey prims.Y prims.Y +
      collectionSpec (tcrP pkSeedDist cap).thColl)
      (StateT (SM_DT_TCR_State prims.AdrsKey prims.Y) ProbComp) :=
  SM_DT_TCR_challengeOracle (tcrP pkSeedDist cap) pk +
    collectionOracle (Q := prims.AdrsKey × prims.Y) Prod.fst
      (tcrP pkSeedDist cap).thColl pk

theorem wtcrColl_run (pk : prims.PkSeed) (key : prims.AdrsKey) (xs : List prims.Y)
    (qs : List (prims.AdrsKey × prims.Y)) (tws : List prims.AdrsKey)
    (h : ¬ TweakReserved Prod.fst qs key) :
    (simulateQ (outer (tcrO₂ pkSeedDist cap pk)) (wtcrColl pkSeedDist key xs)).run (qs, tws) =
      pure (prims.Thash pk key xs, (qs, tws ++ [key])) := by
  simp [wtcrColl, outer, tcrO₂, collectionOracle, h]
  rfl

theorem wtcrChal_run (pk : prims.PkSeed) (key : prims.AdrsKey) (x : prims.Y)
    (qs : List (prims.AdrsKey × prims.Y)) (tws : List prims.AdrsKey)
    (hlen : qs.length < cap) (hfresh : TweakFresh Prod.fst qs tws key) :
    (simulateQ (outer (tcrO₂ pkSeedDist cap pk)) (wtcrChal pkSeedDist key x)).run (qs, tws) =
      pure (prims.Thash pk key [x], (qs ++ [(key, x)], tws)) := by
  have h1 := SM_DT_TCR_challengeOracle_run_of_fresh
    (prob := tcrP pkSeedDist cap) (pk := pk) (t := key) (m := x) (qsChal := qs)
    (twsColl := tws) hlen hfresh
  simp only [wtcrChal, outer, tcrO₂, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
    StateT.run_bind, StateT.run_pure, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
  rw [h1]
  simp [wotsTcrProblem, fHash]

theorem tcr_chain_run (pk : prims.PkSeed) (ad : Adrs) (x : prims.Y) (i s : ℕ)
    (qs : List (prims.AdrsKey × prims.Y)) (tws : List prims.AdrsKey)
    (h : ∀ j < s, qs.length + j < cap ∧
      TweakFresh Prod.fst (qs ++ (List.range j).map fun j' =>
        (prims.adrsToKey (ad.setHashAddress (i + j')), chain prims pk ad x i j')) tws
        (prims.adrsToKey (ad.setHashAddress (i + j)))) :
    (simulateQ (outer (tcrO₂ pkSeedDist cap pk)) (chainWith (tcrChainHash pkSeedDist) ad x i s)).run
        (qs, tws) =ᵈ
      (pure (chain prims pk ad x i s,
        (qs ++ (List.range s).map fun j =>
          (prims.adrsToKey (ad.setHashAddress (i + j)), chain prims pk ad x i j), tws)) :
        ProbComp _) := by
  induction s with
  | zero => simp [chainWith_zero]
  | succ s ih =>
    rw [chainWith_succ, simulateQ_bind, StateT.run_bind]
    refine ((ih fun j hj => h j (Nat.lt_succ_of_lt hj)).bind_left _).trans ?_
    rw [pure_bind]
    simp only [tcrChainHash]
    rw [wtcrChal_run pkSeedDist cap pk _ _ _ _ (by simpa using (h s (Nat.lt_succ_self s)).1)
      (h s (Nat.lt_succ_self s)).2, chain_succ, List.range_succ, List.map_append,
      ← List.append_assoc]
    exact EvalDistEq.rfl

/-- Invariant relating the mirrored signing history to the SM-TCR game state. -/
structure TcrInv (pk : prims.PkSeed) (hist : List (WotsGame.Entry prims))
    (σ : SM_DT_TCR_State prims.AdrsKey prims.Y) : Prop where
  nodup : (hist.map (·.1)).Nodup
  mem : ∀ e ∈ hist, e.1 ∈ insts
  tops : ∀ e ∈ hist, e.2.2.2 = wotsPkFromSigTops prims e.2.2.1 e.2.1 pk e.1
  len : σ.1.length = (hist.map fun e => tcrCount (vp := vp) e.2.1 vp.params.len).sum
  tgt : ∀ j e, hist[j]? = some e → ∀ (i : Fin vp.params.len) (t : ℕ),
    chainStepsCore prims.core e.2.1 i.val ≤ t → t < vp.params.w - 1 →
    σ.1[tcrTargetIndex hist j i.val t]? =
      some (stepKey prims e.1 i.val t,
        chain prims pk (wotsChainAdrs e.1 i.val) e.2.2.1[i.val]
          (chainStepsCore prims.core e.2.1 i.val) (t - chainStepsCore prims.core e.2.1 i.val))
  qs : ∀ q ∈ σ.1, ∃ e ∈ hist, ∃ i t, i < vp.params.len ∧ chainStepsCore prims.core e.2.1 i ≤ t ∧
    t < vp.params.w - 1 ∧ q.1 = stepKey prims e.1 i t
  tws : ∀ k ∈ σ.2, WotsGame.reservedKey (insts) k = false ∨
    ∃ e ∈ hist, ∃ i, i < vp.params.len ∧ chainStepsCore prims.core e.2.1 i ≠ 0 ∧
      k = stepKey prims e.1 i (chainStepsCore prims.core e.2.1 i - 1)

theorem sum_tcrCount_le (hist : List (WotsGame.Entry prims)) :
    (hist.map fun e => tcrCount (vp := vp) e.2.1 vp.params.len).sum ≤
      hist.length * (vp.params.len * (vp.params.w - 1)) := by
  induction hist with
  | nil => simp
  | cons e hist ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have := tcrCount_le (vp := vp) e.2.1 vp.params.len
    omega

theorem tcr_hcoll (pk : prims.PkSeed) (hist : List (WotsGame.Entry prims))
    (σ : SM_DT_TCR_State prims.AdrsKey prims.Y) (key : prims.AdrsKey) (xs : List prims.Y)
    (hI : TcrInv insts pk hist σ) (hres : WotsGame.reservedKey (insts) key = false) :
    ∃ σ', (simulateQ (outer (tcrO₂ pkSeedDist cap pk)) (wtcrColl pkSeedDist key xs)).run σ =ᵈ
      (pure (prims.Thash pk key xs, σ') : ProbComp _) ∧ TcrInv insts pk hist σ' := by
  obtain ⟨qs, tws⟩ := σ
  have hnot : ¬ TweakReserved Prod.fst qs key := by
    rintro ⟨q, hq, rfl⟩
    obtain ⟨e, he, i, t, hi, hb, ht, hk⟩ := hI.qs q hq
    rw [hk, reservedKey_stepKey (hI.mem e he) hi ht] at hres
    exact Bool.noConfusion hres
  refine ⟨(qs, tws ++ [key]), ?_, ⟨hI.nodup, hI.mem, hI.tops, hI.len, hI.tgt, hI.qs, ?_⟩⟩
  · rw [wtcrColl_run pkSeedDist cap pk key xs qs tws hnot]
  · intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact hI.tws k hk
    · left
      rw [List.mem_singleton.mp hk]
      exact hres

theorem tcr_hsign (hInj : StepKeyInj prims insts)
    (hcapT : insts.length * vp.params.len * vp.params.w ≤ cap) (pk : prims.PkSeed)
    (hist : List (WotsGame.Entry prims)) (σ : SM_DT_TCR_State prims.AdrsKey prims.Y)
    (a : Adrs) (m : prims.Y) (hI : TcrInv insts pk hist σ) (ha : a ∈ insts)
    (hnew : a ∉ hist.map (·.1)) :
    ∃ fin1 : Vector prims.Y vp.params.len → SM_DT_TCR_State prims.AdrsKey prims.Y,
      (simulateQ (outer (tcrO₂ pkSeedDist cap pk)) (Vector.ofFnM fun i : Fin vp.params.len =>
          tcrStart pkSeedDist (wotsChainAdrs a i.val) (chainStepsCore prims.core m i.val))).run σ =ᵈ
        (fun ss => (WotsGame.hybSig (vp.params.w - 2) pk a m ss, fin1 ss)) <$>
          ($ᵗ (Vector prims.Y vp.params.len) : ProbComp _) ∧
      ∀ ss, ∃ fin2,
        (simulateQ (outer (tcrO₂ pkSeedDist cap pk)) (wotsPkFromSigTopsWith prims.core
            (tcrChainHash pkSeedDist) (WotsGame.hybSig (vp.params.w - 2) pk a m ss) m a)).run
            (fin1 ss) =ᵈ
          (pure (wotsPkFromSigTops prims (WotsGame.hybSig (vp.params.w - 2) pk a m ss) m pk a,
            fin2) : ProbComp _) ∧
        TcrInv insts pk (hist ++ [(a, m, WotsGame.hybSig (vp.params.w - 2) pk a m ss,
          wotsPkFromSigTops prims (WotsGame.hybSig (vp.params.w - 2) pk a m ss) m pk a)]) fin2 := by
  obtain ⟨qs, tws⟩ := σ
  have hbw : ∀ i, chainStepsCore prims.core m i ≤ vp.params.w - 1 :=
    fun i => chainStepsCore_le prims.core m i
  have hcount := hist_length_lt insts hI.nodup hI.mem ha hnew
  have hqslen : qs.length ≤ hist.length * (vp.params.len * (vp.params.w - 1)) :=
    hI.len ▸ sum_tcrCount_le hist
  have hcap : (hist.length + 1) * (vp.params.len * (vp.params.w - 1)) ≤ cap := by
    refine le_trans ?_ hcapT
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul hcount (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  rw [Nat.succ_mul] at hcap
  have hold_qs : ∀ q ∈ qs, ∀ i t, i < vp.params.len → t < vp.params.w - 1 →
      q.1 ≠ stepKey prims a i t := by
    intro q hq i t hi ht hk
    obtain ⟨e, he, i', t', hi', -, ht', hk'⟩ := hI.qs q hq
    have := (hInj (hI.mem e he) ha hi' hi ht' ht (hk'.symm.trans hk)).1
    exact hnew (this ▸ List.mem_map_of_mem (f := (·.1)) he)
  have hold_tws : ∀ i t, i < vp.params.len → t < vp.params.w - 1 →
      stepKey prims a i t ∉ tws := by
    intro i t hi ht hk
    rcases hI.tws _ hk with h | ⟨e, he, i', hi', hb', hk'⟩
    · rw [reservedKey_stepKey ha hi ht] at h
      exact Bool.noConfusion h
    · have hbw' := chainStepsCore_le prims.core e.2.1 i'
      have := (hInj ha (hI.mem e he) hi hi' ht (by omega) hk').1
      exact hnew (this ▸ List.mem_map_of_mem (f := (·.1)) he)
  -- phase 1: the revealed values
  let J : (k : ℕ) → Vector prims.Y k → SM_DT_TCR_State prims.AdrsKey prims.Y → Prop :=
    fun k _ σ' => σ'.1 = qs ∧ ∃ T : List prims.AdrsKey, σ'.2 = tws ++ T ∧
      ∀ key ∈ T, ∃ i, i < k ∧ chainStepsCore prims.core m i ≠ 0 ∧
        key = stepKey prims a i (chainStepsCore prims.core m i - 1)
  obtain ⟨fin1, h1, hJ⟩ := ofFnM_run_sample (outer (tcrO₂ pkSeedDist cap pk)) J
    (fun i : Fin vp.params.len =>
      tcrStart pkSeedDist (wotsChainAdrs a i.val) (chainStepsCore prims.core m i.val))
    (fun i u => sigVal pk a m i.val u)
    (fun i _ σ' => if chainStepsCore prims.core m i.val = 0 then σ'
      else (σ'.1, σ'.2 ++ [stepKey prims a i.val (chainStepsCore prims.core m i.val - 1)]))
    (by
      rintro i us ⟨qs', tws'⟩ ⟨h2, T, hT, hTm⟩
      simp only at h2 hT
      subst qs' tws'
      by_cases hb : chainStepsCore prims.core m i.val = 0
      · constructor
        · simp only [tcrStart, hb, ite_true, simulateQ_bind, StateT.run_bind, simulateQ_pure,
            StateT.run_pure]
          rw [outer_lift, bind_map_left]
          simp only [sigVal, hb, ite_true, bind_pure_comp]
          exact EvalDistEq.rfl
        · intro u
          simp only [hb, ite_true]
          refine ⟨rfl, T, rfl, ?_⟩
          intro key hkey
          obtain ⟨i', hi', r⟩ := hTm key hkey
          exact ⟨i', by omega, r⟩
      · have hbi : chainStepsCore prims.core m i.val - 1 < vp.params.w - 1 := by
          have := hbw i.val; omega
        have hnot : ¬ TweakReserved Prod.fst qs (prims.adrsToKey
            ((wotsChainAdrs a i.val).setHashAddress (chainStepsCore prims.core m i.val - 1))) :=
          fun ⟨q, hq, hk⟩ => hold_qs q hq _ _ i.isLt hbi hk
        constructor
        · simp only [tcrStart, hb, ite_false, simulateQ_bind, StateT.run_bind]
          rw [outer_lift, bind_map_left]
          simp only [wtcrColl_run pkSeedDist cap pk _ _ _ _ hnot, sigVal, hb, ite_false,
            bind_pure_comp]
          exact EvalDistEq.rfl
        · intro u
          simp only [hb, ite_false]
          refine ⟨rfl, T ++ [stepKey prims a i.val (chainStepsCore prims.core m i.val - 1)],
            by simp, ?_⟩
          intro key hkey
          rcases List.mem_append.mp hkey with hkey | hkey
          · obtain ⟨i', hi', r⟩ := hTm key hkey
            exact ⟨i', by omega, r⟩
          · rw [List.mem_singleton.mp hkey]
            exact ⟨i.val, Nat.lt_succ_self _, hb, rfl⟩)
    (qs, tws) ⟨rfl, [], by simp, by simp⟩
  refine ⟨fin1, ?_, ?_⟩
  · have e : (fun us : Vector prims.Y vp.params.len =>
          (Vector.ofFn fun i : Fin vp.params.len => sigVal pk a m i.val us[i], fin1 us)) =
        fun ss => (WotsGame.hybSig (vp.params.w - 2) pk a m ss, fin1 ss) :=
      funext fun ss => by rw [hybSig_last]
    rw [← e]
    exact h1
  · intro ss
    obtain ⟨h2, T, hT, hTm⟩ := hJ ss
    generalize hfin : fin1 ss = σ1 at h2 hT
    obtain ⟨qs1, tws1⟩ := σ1
    simp only at h2 hT
    subst qs1 tws1
    generalize WotsGame.hybSig (vp.params.w - 2) pk a m ss = sig
    let J2 : ℕ → SM_DT_TCR_State prims.AdrsKey prims.Y → Prop :=
      fun k σ'' => σ''.2 = tws ++ T ∧ ∃ M : List (prims.AdrsKey × prims.Y), σ''.1 = qs ++ M ∧
        M.length = tcrCount (vp := vp) m k ∧
        (∀ q ∈ M, ∃ i t, i < k ∧ chainStepsCore prims.core m i ≤ t ∧ t < vp.params.w - 1 ∧
          q.1 = stepKey prims a i t) ∧
        (∀ i (_ : i < k) (hil : i < vp.params.len) (t : ℕ), chainStepsCore prims.core m i ≤ t →
          t < vp.params.w - 1 →
          M[tcrCount (vp := vp) m i + (t - chainStepsCore prims.core m i)]? =
            some (stepKey prims a i t, chain prims pk (wotsChainAdrs a i) sig[i]
              (chainStepsCore prims.core m i) (t - chainStepsCore prims.core m i)))
    obtain ⟨fin2, h3, hJ2⟩ := ofFnM_run_det (outer (tcrO₂ pkSeedDist cap pk)) J2
      (fun i : Fin vp.params.len => chainWith (tcrChainHash pkSeedDist) (wotsChainAdrs a i.val)
        sig[i.val] (chainStepsCore prims.core m i.val)
        (vp.params.w - 1 - chainStepsCore prims.core m i.val))
      (fun i => chain prims pk (wotsChainAdrs a i.val) sig[i.val]
        (chainStepsCore prims.core m i.val) (vp.params.w - 1 - chainStepsCore prims.core m i.val))
      (fun i σ'' => (σ''.1 ++
        (List.range (vp.params.w - 1 - chainStepsCore prims.core m i.val)).map fun j =>
          (prims.adrsToKey ((wotsChainAdrs a i.val).setHashAddress
            (chainStepsCore prims.core m i.val + j)),
           chain prims pk (wotsChainAdrs a i.val) sig[i.val]
            (chainStepsCore prims.core m i.val) j), σ''.2))
      (by
        rintro i ⟨qs'', tws''⟩ ⟨ht2, M, hM, hMlen, hMm, hMget⟩
        simp only at ht2 hM
        subst qs'' tws''
        refine ⟨tcr_chain_run pkSeedDist cap pk _ _ _ _ _ _ ?_, rfl, _, (List.append_assoc _ _ _),
          ?_, ?_, ?_⟩
        · intro j hj
          have hjw : chainStepsCore prims.core m i.val + j < vp.params.w - 1 := by omega
          refine ⟨?_, ?_, ?_⟩
          · have h3 := tcrCount_le (vp := vp) m i.val
            have h4 := Nat.mul_le_mul_right (vp.params.w - 1) (Nat.succ_le_of_lt i.isLt)
            rw [Nat.succ_mul] at h4
            rw [List.length_append, hMlen]
            omega
          · rintro ⟨q, hq, hk⟩
            rcases List.mem_append.mp hq with hq | hq
            · rcases List.mem_append.mp hq with hq | hq
              · exact hold_qs q hq _ _ i.isLt hjw hk
              · obtain ⟨i', t, hi', -, ht, hk'⟩ := hMm q hq
                have := (hInj ha ha (by omega) i.isLt ht hjw (hk'.symm.trans hk)).2.1
                omega
            · obtain ⟨j', hj', rfl⟩ := List.mem_map.mp hq
              have hj'' := List.mem_range.mp hj'
              have := (hInj ha ha i.isLt i.isLt (by omega) hjw hk).2.2
              omega
          · intro hk
            rcases List.mem_append.mp hk with hk | hk
            · exact hold_tws _ _ i.isLt hjw hk
            · obtain ⟨i', hi', hb', hk'⟩ := hTm _ hk
              have hbi' : chainStepsCore prims.core m i' - 1 < vp.params.w - 1 := by
                have := hbw i'; omega
              obtain ⟨-, h10, h11⟩ := hInj ha ha i.isLt hi' hjw hbi' hk'
              subst h10
              omega
        · rw [List.length_append, hMlen, tcrCount_succ]; simp
        · intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · obtain ⟨i', t, hi', r⟩ := hMm q hq
            exact ⟨i', t, by omega, r⟩
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq
            have hj' := List.mem_range.mp hj
            exact ⟨i.val, _, Nat.lt_succ_self _, Nat.le_add_right _ _, by omega, rfl⟩
        · intro i' hi' hil t hbt ht
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi' with hlt | heq
          · have h7 := hMget i' hlt hil t hbt ht
            have h8 := (List.getElem?_eq_some_iff.mp h7).1
            rw [List.getElem?_append_left h8, h7]
          · subst heq
            rw [← hMlen, List.getElem?_append_right (Nat.le_add_right _ _),
              Nat.add_sub_cancel_left, List.getElem?_map,
              List.getElem?_range (by omega)]
            simp only [Option.map_some]
            rw [Nat.add_sub_cancel' hbt]
            rfl)
      (qs, tws ++ T) ⟨rfl, [], by simp, by simp [tcrCount], by simp,
        fun i hi => absurd hi (by omega)⟩
    obtain ⟨qs2, tws2⟩ := fin2
    obtain ⟨ht2, M, hM, hMlen, hMm, hMget⟩ := hJ2
    simp only at ht2 hM
    subst qs2 tws2
    refine ⟨(qs ++ M, tws ++ T), ?_, ?_⟩
    · rw [wotsPkFromSigTops_eq_ofFn]
      exact h3
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.map_append, List.nodup_append]
        exact ⟨hI.nodup, by simp, by
          intro x hx y hy
          rw [List.map_singleton, List.mem_singleton] at hy
          subst hy
          exact fun h => hnew (h ▸ hx)⟩
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact hI.mem e he
        · rw [List.mem_singleton.mp he]; exact ha
      · intro e he
        rcases List.mem_append.mp he with he | he
        · exact hI.tops e he
        · rw [List.mem_singleton.mp he]
      · simp [hMlen, hI.len]
      · intro j e hj i t hbt ht
        rcases Nat.lt_or_ge j hist.length with hjl | hjl
        · have hj' : hist[j]? = some e := by rwa [List.getElem?_append_left hjl] at hj
          have hidx : tcrTargetIndex (hist ++ [(a, m, sig,
              wotsPkFromSigTops prims sig m pk a)]) j i.val t = tcrTargetIndex hist j i.val t := by
            simp only [tcrTargetIndex]
            rw [List.getElem?_append_left hjl, List.take_append_of_le_length hjl.le]
          have hu := hI.tgt j e hj' i t hbt ht
          rw [hidx]
          have h8 := (List.getElem?_eq_some_iff.mp hu).1
          show (qs ++ M)[_]? = _
          rw [List.getElem?_append_left h8]
          exact hu
        · have hjeq : j = hist.length := by
            have := (List.getElem?_eq_some_iff.mp hj).1
            simp at this
            omega
          subst hjeq
          have he : e = (a, m, sig, wotsPkFromSigTops prims sig m pk a) := by
            simpa using hj.symm
          subst he
          have hidx : tcrTargetIndex (hist ++ [(a, m, sig,
              wotsPkFromSigTops prims sig m pk a)]) hist.length i.val t =
              qs.length + (tcrCount (vp := vp) m i.val + (t - chainStepsCore prims.core m i.val)) := by
            simp [tcrTargetIndex, hI.len]
          rw [hidx]
          show (qs ++ M)[_]? = _
          rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
          exact hMget i.val i.isLt i.isLt t hbt ht
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · obtain ⟨e, he, r⟩ := hI.qs q hq
          exact ⟨e, List.mem_append_left _ he, r⟩
        · obtain ⟨i', t, hi', r⟩ := hMm q hq
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), i', t, hi', r⟩
      · intro k hk
        rcases List.mem_append.mp hk with hk | hk
        · rcases hI.tws k hk with h | ⟨e, he, r⟩
          · exact Or.inl h
          · exact Or.inr ⟨e, List.mem_append_left _ he, r⟩
        · obtain ⟨i', hi', r⟩ := hTm k hk
          exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), i', hi', r⟩

end Tcr

/-! ## Assembly -/

section Final
variable (pkSeedDist : ProbComp prims.PkSeed) (insts : List Adrs) (cap : ℕ)

/-- The last hybrid, returning the seed, the signing history and the forgery. -/
noncomputable def gameTriple (W : WotsGame.Adversary prims) :
    ProbComp (prims.PkSeed × List (WotsGame.Entry prims) ×
      (ℕ × prims.Y × WotsSig vp.params prims.core)) := do
  let pk ← pkSeedDist
  let y ← (simulateQ (WotsGame.oracles (vp.params.w - 2) (insts) pk) W.choose).run []
  let f ← W.forge y.1 pk
  pure (pk, y.2, f)

theorem hyb_eq (W : WotsGame.Adversary prims) :
    WotsGame.hyb pkSeedDist (insts) (vp.params.w - 2) W =
      (fun y => WotsGame.win y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2) <$>
        gameTriple pkSeedDist insts W := by
  simp only [WotsGame.hyb, gameTriple, map_bind, map_pure]
  refine bind_congr fun pk => bind_congr fun y => bind_congr fun f => ?_
  simp only [WotsGame.win]
  cases y.2[f.1]? <;> rfl

/-- The forgery yields a correct SM-PRE answer (first disjunct of `win_cases`). -/
def PreGood (pk : prims.PkSeed) (hist : List (WotsGame.Entry prims)) (j : ℕ) (m' : prims.Y)
    (sig' : WotsSig vp.params prims.core) : Prop :=
  ∃ e, hist[j]? = some e ∧ ∃ i : Fin vp.params.len,
    chainStepsCore prims.core m' i.val < chainStepsCore prims.core e.2.1 i.val ∧
    prims.F pk ((wotsChainAdrs e.1 i.val).setHashAddress
        (chainStepsCore prims.core e.2.1 i.val - 1))
      (preAnswer pk hist j m' sig').2 = e.2.2.1[i.val] ∧
    (preAnswer pk hist j m' sig').1 = preTargetIndex hist j i.val

/-- The forgery yields a correct SM-TCR answer (second disjunct of `win_cases`). -/
def TcrGood (pk : prims.PkSeed) (hist : List (WotsGame.Entry prims)) (j : ℕ) (m' : prims.Y)
    (sig' : WotsSig vp.params prims.core) : Prop :=
  ∃ e, hist[j]? = some e ∧ ∃ (i : Fin vp.params.len) (t : ℕ),
    chainStepsCore prims.core e.2.1 i.val ≤ t ∧ t < vp.params.w - 1 ∧
    (tcrAnswer pk hist j m' sig').1 = tcrTargetIndex hist j i.val t ∧
    (tcrAnswer pk hist j m' sig').2 ≠
      chain prims pk (wotsChainAdrs e.1 i.val) e.2.2.1[i.val]
        (chainStepsCore prims.core e.2.1 i.val) (t - chainStepsCore prims.core e.2.1 i.val) ∧
    prims.F pk ((wotsChainAdrs e.1 i.val).setHashAddress t) (tcrAnswer pk hist j m' sig').2 =
      prims.F pk ((wotsChainAdrs e.1 i.val).setHashAddress t)
        (chain prims pk (wotsChainAdrs e.1 i.val) e.2.2.1[i.val]
          (chainStepsCore prims.core e.2.1 i.val)
          (t - chainStepsCore prims.core e.2.1 i.val))

theorem win_good (hS : Structural vp prims) (pk : prims.PkSeed)
    (hist : List (WotsGame.Entry prims)) (j : ℕ) (m' : prims.Y)
    (sig' : WotsSig vp.params prims.core)
    (htops : ∀ e ∈ hist, e.2.2.2 = wotsPkFromSigTops prims e.2.2.1 e.2.1 pk e.1)
    (hwin : WotsGame.win pk hist j m' sig' = true) :
    PreGood pk hist j m' sig' ∨ TcrGood pk hist j m' sig' := by
  cases he : hist[j]? with
  | none => simp [WotsGame.win, he] at hwin
  | some e =>
    rcases win_cases hS pk hist j m' sig' e he hwin (htops e (List.mem_of_getElem? he)) with
      h | h
    · exact Or.inl ⟨e, he, h⟩
    · exact Or.inr ⟨e, he, h⟩

theorem prTrue_eq (g : ProbComp Bool) : prTrue g = Pr{let b ← g}[b = true] := by
  rw [prEvent_eq_evalDist_of_discrete]
  unfold prTrue
  congr 1

theorem pre_bound (hInj : StepKeyInj prims insts)
    (hcapP : insts.length * vp.params.len ≤ cap) (W : WotsGame.Adversary prims) :
    Pr{let y ← gameTriple pkSeedDist insts W}[PreGood y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2] ≤
        SM_DT_PRE_Advantage (rPreOn pkSeedDist insts cap W) ∧
      ∀ y ∈ support (gameTriple pkSeedDist insts W), ∀ e ∈ y.2.1,
        e.2.2.2 = wotsPkFromSigTops prims e.2.2.1 e.2.1 y.1 e.1 := by
  have hrun := fun pk : prims.PkSeed =>
    nested_run _ (outer (preO₂ pkSeedDist cap pk))
      (WotsGame.oracles (vp.params.w - 2) (insts) pk) (PreInv insts pk)
      (sim_step (preO₂ pkSeedDist cap pk) (vp.params.w - 2) (insts) pk
        (preStart pkSeedDist) (preChainHash pkSeedDist) (preColl pkSeedDist) (PreInv insts pk)
        (pre_hcoll pkSeedDist insts cap pk) (pre_hsign pkSeedDist insts cap hInj hcapP pk)) W.choose [] ([], [])
      ⟨by simp, by simp, by simp, by simp, by intro j e h; simp at h, by simp, by simp⟩
  let Xp : ProbComp (prims.PkSeed ×
      ((W.State × List (WotsGame.Entry prims)) × SM_DT_PRE_State prims.AdrsKey prims.Y) ×
      (ℕ × prims.Y × WotsSig vp.params prims.core)) := do
    let pk ← pkSeedDist
    let z ← (simulateQ (outer (preO₂ pkSeedDist cap pk))
      (WotsGame.simChoose W (insts) (preStart pkSeedDist) (preChainHash pkSeedDist)
        (preColl pkSeedDist))).run ([], [])
    let f ← W.forge z.1.1 pk
    pure (pk, z, f)
  have hproj : ((fun x => (x.1, x.2.1.1.2, x.2.2)) <$> Xp) =ᵈ gameTriple pkSeedDist insts W := by
    simp only [Xp, gameTriple, map_bind, map_pure]
    refine EvalDistEq.bind_right _ fun pk => ?_
    refine EvalDistEq.trans ?_ ((hrun pk).1.bind_left _)
    rw [bind_map_left]
    exact EvalDistEq.rfl
  have hsupp : ∀ x ∈ support Xp, PreInv insts x.1 x.2.1.1.2 x.2.1.2 := by
    intro x hx
    simp only [Xp, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨pk, -, z, hz, f, -, rfl⟩ := hx
    exact (hrun pk).2 z hz
  let K : (prims.PkSeed ×
      ((W.State × List (WotsGame.Entry prims)) × SM_DT_PRE_State prims.AdrsKey prims.Y) ×
      (ℕ × prims.Y × WotsSig vp.params prims.core)) → ProbComp Bool := fun x =>
    match x.2.1.2.1[(preAnswer x.1 x.2.1.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2).1]? with
    | none => return false
    | some (t, u) =>
      return decide (prims.Thash x.1 t [(preAnswer x.1 x.2.1.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2).2] =
        prims.Thash x.1 t [u])
  have hexp : SM_DT_PRE_Experiment (rPreOn pkSeedDist insts cap W) = Xp >>= K := by
    simp only [SM_DT_PRE_Experiment, rPreOn, Xp, K, bind_assoc, pure_bind]
    refine bind_congr fun pk => bind_congr fun z => bind_congr fun f => ?_
    generalize z.2.1[(preAnswer pk z.1.2 f.1 f.2.1 f.2.2).1]? = o
    rcases o with _ | ⟨t, u⟩ <;> rfl
  constructor
  · rw [SM_DT_PRE_Advantage, ← prTrue, prTrue_eq, hexp, ← hproj.prEvent_eq, prEvent_map]
    refine prEvent_le_prEvent_bind_of_support Xp K _ _ fun x hx hgood => ?_
    obtain ⟨e, he, i, hlt, hF, hidx⟩ := hgood
    obtain ⟨u, hu, hFu⟩ := (hsupp x hx).tgt _ e he i (by omega)
    simp only [K]
    rw [hidx, hu]
    simp only []
    rw [prEvent_pure]
    refine ite_eq_left_of_eq_true _ _ (eq_true ?_)
    rw [decide_eq_true_iff]
    exact hF.trans hFu.symm
  · intro y hy e he
    rw [← support_eq_of_evalDistEq hproj, support_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact (hsupp x hx).tops e he

theorem tcr_bound (hInj : StepKeyInj prims insts)
    (hcapT : insts.length * vp.params.len * vp.params.w ≤ cap) (W : WotsGame.Adversary prims) :
    Pr{let y ← gameTriple pkSeedDist insts W}[TcrGood y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2] ≤
      SM_DT_TCR_Advantage (rTcrOn pkSeedDist insts cap W) := by
  have hrun := fun pk : prims.PkSeed =>
    nested_run _ (outer (tcrO₂ pkSeedDist cap pk))
      (WotsGame.oracles (vp.params.w - 2) (insts) pk) (TcrInv insts pk)
      (sim_step (tcrO₂ pkSeedDist cap pk) (vp.params.w - 2) (insts) pk
        (tcrStart pkSeedDist) (tcrChainHash pkSeedDist) (wtcrColl pkSeedDist) (TcrInv insts pk)
        (tcr_hcoll pkSeedDist insts cap pk) (tcr_hsign pkSeedDist insts cap hInj hcapT pk)) W.choose [] ([], [])
      ⟨by simp, by simp, by simp, by simp, by intro j e h; simp at h, by simp, by simp⟩
  let Xt : ProbComp (prims.PkSeed ×
      ((W.State × List (WotsGame.Entry prims)) × SM_DT_TCR_State prims.AdrsKey prims.Y) ×
      (ℕ × prims.Y × WotsSig vp.params prims.core)) := do
    let pk ← pkSeedDist
    let z ← (simulateQ (outer (tcrO₂ pkSeedDist cap pk))
      (WotsGame.simChoose W (insts) (tcrStart pkSeedDist) (tcrChainHash pkSeedDist)
        (wtcrColl pkSeedDist))).run ([], [])
    let f ← W.forge z.1.1 pk
    pure (pk, z, f)
  have hproj : ((fun x => (x.1, x.2.1.1.2, x.2.2)) <$> Xt) =ᵈ gameTriple pkSeedDist insts W := by
    simp only [Xt, gameTriple, map_bind, map_pure]
    refine EvalDistEq.bind_right _ fun pk => ?_
    refine EvalDistEq.trans ?_ ((hrun pk).1.bind_left _)
    rw [bind_map_left]
    exact EvalDistEq.rfl
  have hsupp : ∀ x ∈ support Xt, TcrInv insts x.1 x.2.1.1.2 x.2.1.2 := by
    intro x hx
    simp only [Xt, mem_support_bind_iff, support_pure, Set.mem_singleton_iff] at hx
    obtain ⟨pk, -, z, hz, f, -, rfl⟩ := hx
    exact (hrun pk).2 z hz
  let K : (prims.PkSeed ×
      ((W.State × List (WotsGame.Entry prims)) × SM_DT_TCR_State prims.AdrsKey prims.Y) ×
      (ℕ × prims.Y × WotsSig vp.params prims.core)) → ProbComp Bool := fun x =>
    match x.2.1.2.1[(tcrAnswer x.1 x.2.1.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2).1]? with
    | none => return false
    | some (t, u) =>
      return decide ((tcrAnswer x.1 x.2.1.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2).2 ≠ u ∧
        prims.Thash x.1 t [(tcrAnswer x.1 x.2.1.1.2 x.2.2.1 x.2.2.2.1 x.2.2.2.2).2] =
          prims.Thash x.1 t [u])
  have hexp : SM_DT_TCR_Experiment (rTcrOn pkSeedDist insts cap W) = Xt >>= K := by
    simp only [SM_DT_TCR_Experiment, SM_DT_TCR_IsCollision, rTcrOn, Xt, K, bind_assoc, pure_bind]
    refine bind_congr fun pk => bind_congr fun z => bind_congr fun f => ?_
    generalize z.2.1[(tcrAnswer pk z.1.2 f.1 f.2.1 f.2.2).1]? = o
    rcases o with _ | ⟨t, u⟩ <;> rfl
  rw [SM_DT_TCR_Advantage, ← prTrue, prTrue_eq, hexp, ← hproj.prEvent_eq, prEvent_map]
  refine prEvent_le_prEvent_bind_of_support Xt K _ _ fun x hx hgood => ?_
  obtain ⟨e, he, i, t, hbt, ht, hidx, hne, hF⟩ := hgood
  have hu := (hsupp x hx).tgt _ e he i t hbt ht
  simp only [K]
  rw [hidx, hu]
  simp only []
  rw [prEvent_pure]
  refine ite_eq_left_of_eq_true _ _ (eq_true ?_)
  rw [decide_eq_true_iff]
  exact ⟨hne, hF⟩

end Final

end WotsOn

open WotsOn in
/-- **Step 9 over an instance list**: the last hybrid over `insts` is bounded by one SM-PRE and
one SM-TCR advantage, at any caps that cover the reductions' targets. -/
theorem stepWotsFinalOn (hS : Structural vp prims) (pkSeedDist : ProbComp prims.PkSeed)
    (insts : List Adrs) (hInj : StepKeyInj prims insts) (capP capT : ℕ)
    (hcapP : insts.length * vp.params.len ≤ capP)
    (hcapT : insts.length * vp.params.len * vp.params.w ≤ capT) (W : WotsGame.Adversary prims) :
    prTrue (WotsGame.hyb pkSeedDist insts (vp.params.w - 2) W) ≤
      SM_DT_PRE_Advantage (rPreOn pkSeedDist insts capP W) +
        SM_DT_TCR_Advantage (rTcrOn pkSeedDist insts capT W) := by
  obtain ⟨hpre, htops⟩ := pre_bound pkSeedDist insts capP hInj hcapP W
  have htcr := tcr_bound pkSeedDist insts capT hInj hcapT W
  rw [prTrue_eq, hyb_eq, prEvent_map]
  calc Pr{let y ← gameTriple pkSeedDist insts W}[
          WotsGame.win y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2 = true]
      ≤ Pr{let y ← gameTriple pkSeedDist insts W}[PreGood y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2 ∨
          TcrGood y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2] :=
        prEvent_mono_of_support _ _ _ fun y hy h => win_good hS _ _ _ _ _ (htops y hy) h
    _ ≤ Pr{let y ← gameTriple pkSeedDist insts W}[PreGood y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2] +
          Pr{let y ← gameTriple pkSeedDist insts W}[TcrGood y.1 y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2] :=
        prEvent_or_le _ _ _
    _ ≤ _ := add_le_add hpre htcr

end Reduction

#print axioms Reduction.stepWotsFinalOn
