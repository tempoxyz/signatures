import Reduction.WotsUD
import Reduction.WotsFinalOn

/-!
# The WOTS undetectability hybrid over an arbitrary instance list

`Reduction.WotsUD` bounds `Hyb₀ → Hyb_{w-2}` of the WOTS game over the fixed instance list
`wotsInsts vp`, at the cap `wotsChainTargets`. This file states the same step over any instance
list `insts` whose chain-step tweaks are distinct (`WotsOn.StepKeyInj`) and any cap covering
`#insts · len` targets. The proofs are those of `Reduction.WotsUD`, with the instance list and the
cap as parameters; the multi-user bound (`status/MU-TIGHT.md`, piece 6) uses it for the instances
of all `n` users.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal TweakableHash

namespace Reduction

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]

namespace WotsOn

open WotsFinal (nested_run ofFnM_run_sample ofFnM_run_det outer simImpl outer_lift sim_step
  stepKey reservedKey_stepKey prTrue_eq)
open WotsUD (hidx udResp udPos udPos_pos udPos_neg udNewQ udNewT udVal chain_front udVal_eq
  hybSig_ud)

/-! ## The SM-UD problem at a cap and the reduction over an instance list -/

section Setup

variable (pkSeedDist : ProbComp prims.PkSeed)

/-- SM-UD on `F` for the WOTS+ chains at cap `cap`. -/
abbrev udP (cap : ℕ) :
    SM_DT_UD_Problem Unit prims.PkSeed prims.AdrsKey prims.Y prims.Y prims.Y :=
  { wotsUdProblem vp prims pkSeedDist with numTargets := cap }

/-- `rUd` over the instance list `insts`, against the SM-UD problem at cap `cap`. -/
noncomputable def rUdOn (insts : List Adrs) (cap : ℕ) (W : WotsGame.Adversary prims) :
    TweakableHash.SM_DT_UD_Adversary (udP pkSeedDist cap) where
  State := W.State × List (WotsGame.Entry prims)
  pick := do
    let k ← (monadLift ($ᵗ (Fin (vp.params.w - 3 + 1)) : ProbComp (Fin (vp.params.w - 3 + 1))) :
      OracleComp (UdSpec (vp := vp) (prims := prims) pkSeedDist) (Fin (vp.params.w - 3 + 1)))
    WotsGame.simChoose W insts (udStart pkSeedDist k.val) (udChainHash pkSeedDist)
      (udColl pkSeedDist)
  distinguish := fun st pk => do
    let (j, m', sig') ← W.forge st.1 pk
    return WotsGame.win pk st.2 j m' sig'

end Setup

section Run
variable (pkSeedDist : ProbComp prims.PkSeed) (insts : List Adrs) (cap : ℕ)

/-- The two game oracles of SM-UD (challenge and collection) at seed `pk`. -/
noncomputable abbrev udO₂ (world : SM_DT_UD_World) (pk : prims.PkSeed) :
    QueryImpl (SM_DT_UD_challengeSpec prims.AdrsKey prims.Y +
      collectionSpec (udP pkSeedDist cap).thColl)
      (StateT (SM_DT_UD_State prims.AdrsKey) ProbComp) :=
  SM_DT_UD_challengeOracle world (udP pkSeedDist cap) pk +
    collectionOracle (Q := prims.AdrsKey) id (udP pkSeedDist cap).thColl pk

theorem udColl_run (world : SM_DT_UD_World) (pk : prims.PkSeed) (key : prims.AdrsKey)
    (xs : List prims.Y) (qs tws : List prims.AdrsKey) (h : ¬ TweakReserved id qs key) :
    (simulateQ (outer (udO₂ pkSeedDist cap world pk)) (udColl pkSeedDist key xs)).run (qs, tws) =
      pure (prims.Thash pk key xs, (qs, tws ++ [key])) := by
  simp [udColl, outer, udO₂, collectionOracle, h]
  rfl

theorem udChal_run (world : SM_DT_UD_World) (pk : prims.PkSeed) (key : prims.AdrsKey)
    (qs tws : List prims.AdrsKey) (hlen : qs.length < cap)
    (hfresh : TweakFresh id qs tws key) :
    (simulateQ (outer (udO₂ pkSeedDist cap world pk)) (udChal pkSeedDist key)).run (qs, tws) =
      (fun u => (udResp world pk key u, (qs ++ [key], tws))) <$>
        ($ᵗ prims.Y : ProbComp prims.Y) := by
  cases world with
  | real =>
    have h1 := SM_DT_UD_challengeOracle_run_of_fresh_real
      (prob := udP pkSeedDist cap) (pk := pk) (t := key) (qsChal := qs)
      (twsColl := tws) hlen hfresh
    simp only [udChal, outer, udO₂, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
    rw [h1]
    simp [wotsUdProblem, fHash, udResp]
  | ideal =>
    have h1 := SM_DT_UD_challengeOracle_run_of_fresh_ideal
      (prob := udP pkSeedDist cap) (pk := pk) (t := key) (qsChal := qs)
      (twsColl := tws) hlen hfresh
    simp only [udChal, outer, udO₂, simulateQ_bind, simulateQ_spec_query, simulateQ_pure,
      StateT.run_bind, StateT.run_pure, QueryImpl.add_apply_inr, QueryImpl.add_apply_inl]
    rw [h1]
    simp [wotsUdProblem, fHash, udResp]

theorem ud_chain_run (world : SM_DT_UD_World) (pk : prims.PkSeed) (ad : Adrs) (x : prims.Y)
    (i s : ℕ) (qs tws : List prims.AdrsKey)
    (hfresh : ∀ j < s, ¬ TweakReserved id qs (prims.adrsToKey (ad.setHashAddress (i + j)))) :
    (simulateQ (outer (udO₂ pkSeedDist cap world pk))
        (chainWith (udChainHash pkSeedDist) ad x i s)).run (qs, tws) =ᵈ
      (pure (chain prims pk ad x i s,
        (qs, tws ++ (List.range s).map fun j => prims.adrsToKey (ad.setHashAddress (i + j)))) :
        ProbComp _) := by
  induction s with
  | zero => simp [chainWith_zero]
  | succ s ih =>
    rw [chainWith_succ, simulateQ_bind, StateT.run_bind]
    refine ((ih fun j hj => hfresh j (Nat.lt_succ_of_lt hj)).bind_left _).trans ?_
    rw [pure_bind]
    simp only [udChainHash]
    rw [udColl_run pkSeedDist cap world pk _ _ qs _ (hfresh s (Nat.lt_succ_self s)), chain_succ,
      List.range_succ, List.map_append, ← List.append_assoc]
    exact EvalDistEq.rfl

theorem udStart_run (world : SM_DT_UD_World) (pk : prims.PkSeed) (k : ℕ) (a : Adrs) (i b : ℕ)
    (qs tws : List prims.AdrsKey)
    (hchal : k + 1 < b → qs.length < cap ∧
      TweakFresh id qs tws (stepKey prims a i k))
    (hcoll : ∀ j < b - udPos k b,
      ¬ TweakReserved id (qs ++ udNewQ prims k a i b) (stepKey prims a i (udPos k b + j))) :
    (simulateQ (outer (udO₂ pkSeedDist cap world pk))
        (udStart pkSeedDist k (wotsChainAdrs a i) b)).run (qs, tws) =ᵈ
      (fun u => (udVal world k pk a i b u, (qs ++ udNewQ prims k a i b, tws ++ udNewT prims k a i b)))
        <$> ($ᵗ prims.Y : ProbComp prims.Y) := by
  by_cases h : k + 1 < b
  · have hp := udPos_pos h
    have hn : udNewQ prims k a i b = [stepKey prims a i k] := by simp [udNewQ, h]
    rw [hn, hp] at hcoll
    simp only [udStart, h, ite_true, simulateQ_bind, StateT.run_bind]
    have hc := udChal_run pkSeedDist cap world pk
      (prims.adrsToKey ((wotsChainAdrs a i).setHashAddress k)) qs tws (hchal h).1 (hchal h).2
    rw [hc, bind_map_left]
    refine (EvalDistEq.bind_right _ (fun u => ud_chain_run pkSeedDist cap world pk
      (wotsChainAdrs a i) _ (k + 1) (b - (k + 1)) _ tws hcoll)).trans ?_
    simp only [udVal, udNewT, h, ite_true, hp, hn, bind_pure_comp]
    exact EvalDistEq.rfl
  · have hp := udPos_neg h
    have hn : udNewQ prims k a i b = [] := by simp [udNewQ, h]
    rw [hn, hp, List.append_nil] at hcoll
    simp only [udStart, h, ite_false, simulateQ_bind, StateT.run_bind]
    rw [outer_lift, bind_map_left]
    refine (EvalDistEq.bind_right _ (fun u => ud_chain_run pkSeedDist cap world pk
      (wotsChainAdrs a i) u (min k (b - 1)) (b - min k (b - 1)) qs tws hcoll)).trans ?_
    simp only [udVal, udNewT, h, ite_false, hp, hn, List.append_nil, bind_pure_comp]
    exact EvalDistEq.rfl

/-! ## Invariant and per-query analysis -/

/-- Invariant relating the mirrored signing history to the SM-UD game state at hybrid index `k`:
challenge tweaks are step `k` of chains with digit `> k + 1`; reserved collection tweaks are
chain steps of signed instances other than a challenged step. -/
structure UdInv (k : ℕ) (hist : List (WotsGame.Entry prims))
    (σ : SM_DT_UD_State prims.AdrsKey) : Prop where
  nodup : (hist.map (·.1)).Nodup
  mem : ∀ e ∈ hist, e.1 ∈ insts
  len : σ.1.length ≤ hist.length * vp.params.len
  qs : ∀ q ∈ σ.1, ∃ e ∈ hist, ∃ i, i < vp.params.len ∧
    k + 1 < chainStepsCore prims.core e.2.1 i ∧ q = stepKey prims e.1 i k
  tws : ∀ key ∈ σ.2, WotsGame.reservedKey (insts) key = false ∨
    ∃ e ∈ hist, ∃ i t, i < vp.params.len ∧ t < vp.params.w - 1 ∧ key = stepKey prims e.1 i t ∧
      (k + 1 < chainStepsCore prims.core e.2.1 i → t ≠ k)

theorem ud_hcoll (world : SM_DT_UD_World) (k : ℕ) (pk : prims.PkSeed)
    (hist : List (WotsGame.Entry prims)) (σ : SM_DT_UD_State prims.AdrsKey)
    (key : prims.AdrsKey) (xs : List prims.Y)
    (hI : UdInv insts k hist σ) (hres : WotsGame.reservedKey (insts) key = false) :
    ∃ σ', (simulateQ (outer (udO₂ pkSeedDist cap world pk)) (udColl pkSeedDist key xs)).run σ =ᵈ
      (pure (prims.Thash pk key xs, σ') : ProbComp _) ∧ UdInv insts k hist σ' := by
  obtain ⟨qs, tws⟩ := σ
  have hnot : ¬ TweakReserved id qs key := by
    rintro ⟨q, hq, rfl⟩
    obtain ⟨e, he, i, hi, hb, hk⟩ := hI.qs q hq
    have hbw := chainStepsCore_le prims.core e.2.1 i
    have hk' : id q = stepKey prims e.1 i k := hk
    rw [hk', reservedKey_stepKey (hI.mem e he) hi (by omega)] at hres
    exact Bool.noConfusion hres
  refine ⟨(qs, tws ++ [key]), ?_, ⟨hI.nodup, hI.mem, hI.len, hI.qs, ?_⟩⟩
  · rw [udColl_run pkSeedDist cap world pk key xs qs tws hnot]
  · intro k' hk
    rcases List.mem_append.mp hk with hk | hk
    · exact hI.tws k' hk
    · left
      rw [List.mem_singleton.mp hk]
      exact hres

theorem ud_hsign (hInj : StepKeyInj prims insts)
    (hcapU : insts.length * vp.params.len ≤ cap) (world : SM_DT_UD_World) (k : ℕ) (pk : prims.PkSeed)
    (hist : List (WotsGame.Entry prims)) (σ : SM_DT_UD_State prims.AdrsKey)
    (a : Adrs) (m : prims.Y) (hI : UdInv insts k hist σ) (ha : a ∈ insts)
    (hnew : a ∉ hist.map (·.1)) :
    ∃ fin1 : Vector prims.Y vp.params.len → SM_DT_UD_State prims.AdrsKey,
      (simulateQ (outer (udO₂ pkSeedDist cap world pk)) (Vector.ofFnM fun i : Fin vp.params.len =>
          udStart pkSeedDist k (wotsChainAdrs a i.val)
            (chainStepsCore prims.core m i.val))).run σ =ᵈ
        (fun ss => (WotsGame.hybSig (hidx world k) pk a m ss, fin1 ss)) <$>
          ($ᵗ (Vector prims.Y vp.params.len) : ProbComp _) ∧
      ∀ ss, ∃ fin2,
        (simulateQ (outer (udO₂ pkSeedDist cap world pk)) (wotsPkFromSigTopsWith prims.core
            (udChainHash pkSeedDist) (WotsGame.hybSig (hidx world k) pk a m ss) m a)).run
            (fin1 ss) =ᵈ
          (pure (wotsPkFromSigTops prims (WotsGame.hybSig (hidx world k) pk a m ss) m pk a,
            fin2) : ProbComp _) ∧
        UdInv insts k (hist ++ [(a, m, WotsGame.hybSig (hidx world k) pk a m ss,
          wotsPkFromSigTops prims (WotsGame.hybSig (hidx world k) pk a m ss) m pk a)]) fin2 := by
  obtain ⟨qs, tws⟩ := σ
  have hbw : ∀ i, chainStepsCore prims.core m i ≤ vp.params.w - 1 :=
    fun i => chainStepsCore_le prims.core m i
  have hcount := hist_length_lt insts hI.nodup hI.mem ha hnew
  have hqslen : qs.length ≤ hist.length * vp.params.len := hI.len
  have hcap : hist.length * vp.params.len + vp.params.len ≤ cap := by
    have h4 := Nat.mul_le_mul_right vp.params.len hcount
    rw [Nat.succ_mul] at h4
    exact le_trans h4 hcapU
  -- the new instance's tweaks do not occur in the old state
  have hold_qs : ∀ q ∈ qs, ∀ i t, i < vp.params.len → t < vp.params.w - 1 →
      q ≠ stepKey prims a i t := by
    intro q hq i t hi ht hk
    obtain ⟨e, he, i', hi', hb', hk'⟩ := hI.qs q hq
    have hbw' := chainStepsCore_le prims.core e.2.1 i'
    have := (hInj (hI.mem e he) ha hi' hi (by omega) ht (hk'.symm.trans hk)).1
    exact hnew (this ▸ List.mem_map_of_mem (f := (·.1)) he)
  have hold_tws : ∀ i t, i < vp.params.len → t < vp.params.w - 1 →
      stepKey prims a i t ∉ tws := by
    intro i t hi ht hk
    rcases hI.tws _ hk with h | ⟨e, he, i', t', hi', ht', hk', -⟩
    · rw [reservedKey_stepKey ha hi ht] at h
      exact Bool.noConfusion h
    · have := (hInj ha (hI.mem e he) hi hi' ht ht' hk').1
      exact hnew (this ▸ List.mem_map_of_mem (f := (·.1)) he)
  -- phase 1: the revealed values
  let J : (n : ℕ) → Vector prims.Y n → SM_DT_UD_State prims.AdrsKey → Prop :=
    fun n _ σ' => ∃ L T : List prims.AdrsKey, σ'.1 = qs ++ L ∧ σ'.2 = tws ++ T ∧
      L.length ≤ n ∧
      (∀ q ∈ L, ∃ i, i < n ∧ i < vp.params.len ∧ k + 1 < chainStepsCore prims.core m i ∧
        q = stepKey prims a i k) ∧
      (∀ key ∈ T, ∃ i t, i < vp.params.len ∧ t < vp.params.w - 1 ∧
        key = stepKey prims a i t ∧ (k + 1 < chainStepsCore prims.core m i → t ≠ k))
  obtain ⟨fin1, h1, hJ⟩ := ofFnM_run_sample (outer (udO₂ pkSeedDist cap world pk)) J
    (fun i : Fin vp.params.len =>
      udStart pkSeedDist k (wotsChainAdrs a i.val) (chainStepsCore prims.core m i.val))
    (fun i u => udVal world k pk a i.val (chainStepsCore prims.core m i.val) u)
    (fun i _ σ' => (σ'.1 ++ udNewQ prims k a i.val (chainStepsCore prims.core m i.val),
      σ'.2 ++ udNewT prims k a i.val (chainStepsCore prims.core m i.val)))
    (by
      rintro i us ⟨qs', tws'⟩ ⟨L, T, hL, hT, hlen, hLm, hTm⟩
      simp only at hL hT
      subst qs' tws'
      have hbi := hbw i.val
      have hil := i.isLt
      generalize hb : chainStepsCore prims.core m i.val = b at hbi
      have hLne : ∀ q ∈ qs ++ L, ∀ t, t < vp.params.w - 1 → (k + 1 < b → t ≠ k) →
          q ≠ stepKey prims a i.val t := by
        intro q hq t ht himp hk
        rcases List.mem_append.mp hq with hq | hq
        · exact hold_qs q hq i.val t hil ht hk
        · obtain ⟨i', hi', hi'l, hb', hk'⟩ := hLm q hq
          have hbw' := hbw i'
          have := (hInj ha ha hi'l hil (by omega) ht (hk'.symm.trans hk)).2.1
          omega
      have hchal : k + 1 < b → (qs ++ L).length < cap ∧
          TweakFresh id (qs ++ L) (tws ++ T) (stepKey prims a i.val k) := by
        intro h
        refine ⟨?_, ?_, ?_⟩
        · rw [List.length_append]
          omega
        · rintro ⟨q, hq, hk⟩
          rcases List.mem_append.mp hq with hq | hq
          · exact hold_qs q hq i.val k hil (by omega) hk
          · obtain ⟨i', hi', hi'l, hb', hk'⟩ := hLm q hq
            have := (hInj ha ha hi'l hil (by omega) (by omega) (hk'.symm.trans hk)).2.1
            omega
        · intro hmem
          rcases List.mem_append.mp hmem with hmem | hmem
          · exact hold_tws i.val k hil (by omega) hmem
          · obtain ⟨i', t, hi', ht, hk', himp⟩ := hTm _ hmem
            obtain ⟨-, h1, h2⟩ := hInj ha ha hil hi' (by omega) ht hk'
            subst h1
            rw [hb] at himp
            exact himp h h2.symm
      have hcoll : ∀ j < b - udPos k b,
          ¬ TweakReserved id ((qs ++ L) ++ udNewQ prims k a i.val b)
            (stepKey prims a i.val (udPos k b + j)) := by
        rintro j hj ⟨q, hq, hk⟩
        have ht : udPos k b + j < vp.params.w - 1 := by omega
        rcases List.mem_append.mp hq with hq | hq
        · refine hLne q hq _ ht (fun h => ?_) hk
          rw [udPos_pos h]
          omega
        · by_cases h : k + 1 < b
          · rw [udNewQ, ite_eq_left_of_eq_true _ _ (eq_true h), List.mem_singleton] at hq
            rw [hq] at hk
            have := (hInj ha ha hil hil (by omega) ht hk).2.2
            rw [udPos_pos h] at this
            omega
          · rw [udNewQ, ite_eq_right_of_eq_false _ _ (eq_false h)] at hq
            exact absurd hq (List.not_mem_nil)
      constructor
      · exact udStart_run pkSeedDist cap world pk k a i.val b (qs ++ L) (tws ++ T) hchal hcoll
      · intro u
        refine ⟨L ++ udNewQ prims k a i.val b, T ++ udNewT prims k a i.val b,
          (List.append_assoc _ _ _), (List.append_assoc _ _ _), ?_, ?_, ?_⟩
        · rw [List.length_append]
          have : (udNewQ prims k a i.val b).length ≤ 1 := by
            unfold udNewQ; split_ifs <;> simp
          omega
        · intro q hq
          rcases List.mem_append.mp hq with hq | hq
          · obtain ⟨i', hi', r⟩ := hLm q hq
            exact ⟨i', by omega, r⟩
          · by_cases h : k + 1 < b
            · rw [udNewQ, ite_eq_left_of_eq_true _ _ (eq_true h), List.mem_singleton] at hq
              exact ⟨i.val, Nat.lt_succ_self _, hil, by rw [hb]; exact h, hq⟩
            · rw [udNewQ, ite_eq_right_of_eq_false _ _ (eq_false h)] at hq
              exact absurd hq (List.not_mem_nil)
        · intro key hkey
          rcases List.mem_append.mp hkey with hkey | hkey
          · exact hTm key hkey
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hkey
            have hj' := List.mem_range.mp hj
            refine ⟨i.val, _, hil, by omega, rfl, fun h => ?_⟩
            rw [hb] at h
            rw [udPos_pos h]
            omega)
    (qs, tws) ⟨[], [], by simp, by simp, by simp, by simp, by simp⟩
  refine ⟨fin1, ?_, ?_⟩
  · have e : (fun us : Vector prims.Y vp.params.len =>
          (Vector.ofFn fun i : Fin vp.params.len =>
            udVal world k pk a i.val (chainStepsCore prims.core m i.val) us[i], fin1 us)) =
        fun ss => (WotsGame.hybSig (hidx world k) pk a m ss, fin1 ss) :=
      funext fun ss => by rw [hybSig_ud]
    rw [← e]
    exact h1
  · intro ss
    obtain ⟨L, T, hL, hT, hlen, hLm, hTm⟩ := hJ ss
    generalize hfin : fin1 ss = σ1 at hL hT
    obtain ⟨qs1, tws1⟩ := σ1
    simp only at hL hT
    subst qs1 tws1
    generalize WotsGame.hybSig (hidx world k) pk a m ss = sig
    let J2 : ℕ → SM_DT_UD_State prims.AdrsKey → Prop :=
      fun _ σ'' => σ''.1 = qs ++ L ∧ ∃ T' : List prims.AdrsKey, σ''.2 = tws ++ T' ∧
        ∀ key ∈ T', ∃ i t, i < vp.params.len ∧ t < vp.params.w - 1 ∧
          key = stepKey prims a i t ∧ (k + 1 < chainStepsCore prims.core m i → t ≠ k)
    obtain ⟨fin2, h3, hJ2⟩ := ofFnM_run_det (outer (udO₂ pkSeedDist cap world pk)) J2
      (fun i : Fin vp.params.len => chainWith (udChainHash pkSeedDist) (wotsChainAdrs a i.val)
        sig[i.val] (chainStepsCore prims.core m i.val)
        (vp.params.w - 1 - chainStepsCore prims.core m i.val))
      (fun i => chain prims pk (wotsChainAdrs a i.val) sig[i.val]
        (chainStepsCore prims.core m i.val) (vp.params.w - 1 - chainStepsCore prims.core m i.val))
      (fun i σ'' => (σ''.1, σ''.2 ++
        (List.range (vp.params.w - 1 - chainStepsCore prims.core m i.val)).map fun j =>
          prims.adrsToKey ((wotsChainAdrs a i.val).setHashAddress
            (chainStepsCore prims.core m i.val + j))))
      (by
        rintro i ⟨qs'', tws''⟩ ⟨hq, T', hT', hTm'⟩
        simp only at hq hT'
        subst qs'' tws''
        refine ⟨ud_chain_run pkSeedDist cap world pk _ _ _ _ _ _ ?_, rfl, _,
          (List.append_assoc _ _ _), ?_⟩
        · rintro j hj ⟨q, hq, hk⟩
          have hjw : chainStepsCore prims.core m i.val + j < vp.params.w - 1 := by omega
          rcases List.mem_append.mp hq with hq | hq
          · exact hold_qs q hq _ _ i.isLt hjw hk
          · obtain ⟨i', hi', hi'l, hb', hk'⟩ := hLm q hq
            have hbw' := hbw i'
            obtain ⟨-, h10, h11⟩ := hInj ha ha hi'l i.isLt (by omega) hjw
              (hk'.symm.trans hk)
            subst h10
            omega
        · intro key hkey
          rcases List.mem_append.mp hkey with hkey | hkey
          · exact hTm' key hkey
          · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hkey
            have hj' := List.mem_range.mp hj
            exact ⟨i.val, _, i.isLt, by omega, rfl, fun h => by omega⟩)
      (qs ++ L, tws ++ T) ⟨rfl, T, rfl, hTm⟩
    obtain ⟨qs2, tws2⟩ := fin2
    obtain ⟨hq2, T', hT', hTm'⟩ := hJ2
    simp only at hq2 hT'
    subst qs2 tws2
    refine ⟨(qs ++ L, tws ++ T'), ?_, ?_⟩
    · rw [wotsPkFromSigTops_eq_ofFn]
      exact h3
    · refine ⟨?_, ?_, ?_, ?_, ?_⟩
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
      · show (qs ++ L).length ≤ _
        rw [List.length_append, List.length_append, List.length_singleton, Nat.succ_mul]
        omega
      · intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · obtain ⟨e, he, r⟩ := hI.qs q hq
          exact ⟨e, List.mem_append_left _ he, r⟩
        · obtain ⟨i', -, hi', r⟩ := hLm q hq
          exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), i', hi', r⟩
      · intro key hkey
        rcases List.mem_append.mp hkey with hkey | hkey
        · rcases hI.tws key hkey with h | ⟨e, he, r⟩
          · exact Or.inl h
          · exact Or.inr ⟨e, List.mem_append_left _ he, r⟩
        · obtain ⟨i', t, r⟩ := hTm' key hkey
          exact Or.inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), i', t, r⟩

end Run

/-! ## Assembly -/

section Final
variable (pkSeedDist : ProbComp prims.PkSeed) (insts : List Adrs) (cap : ℕ)

/-- The SM-UD experiment of `rUd` with the hybrid index fixed to `k`. -/
noncomputable def udFixed (world : SM_DT_UD_World) (k : ℕ) (W : WotsGame.Adversary prims) :
    ProbComp Bool := do
  let pk ← pkSeedDist
  let z ← (simulateQ (outer (udO₂ pkSeedDist cap world pk))
    (WotsGame.simChoose W (insts) (udStart pkSeedDist k) (udChainHash pkSeedDist)
      (udColl pkSeedDist))).run ([], [])
  let f ← W.forge z.1.1 pk
  pure (WotsGame.win pk z.1.2 f.1 f.2.1 f.2.2)

/-- At a fixed index `k`, `rUd` plays hybrid `k` (real world) resp. `k + 1` (ideal world). -/
theorem udFixed_eq (hInj : StepKeyInj prims insts)
    (hcapU : insts.length * vp.params.len ≤ cap) (world : SM_DT_UD_World) (k : ℕ)
    (W : WotsGame.Adversary prims) :
    udFixed pkSeedDist insts cap world k W =ᵈ WotsGame.hyb pkSeedDist (insts) (hidx world k) W := by
  have hrun := fun pk : prims.PkSeed =>
    nested_run _ (outer (udO₂ pkSeedDist cap world pk))
      (WotsGame.oracles (hidx world k) (insts) pk) (UdInv insts k)
      (sim_step (udO₂ pkSeedDist cap world pk) (hidx world k) (insts) pk
        (udStart pkSeedDist k) (udChainHash pkSeedDist) (udColl pkSeedDist) (UdInv insts k)
        (ud_hcoll pkSeedDist insts cap world k pk) (ud_hsign pkSeedDist insts cap hInj hcapU world k pk)) W.choose [] ([], [])
      ⟨by simp, by simp, by simp, by simp, by simp⟩
  have hh : WotsGame.hyb pkSeedDist (insts) (hidx world k) W = (do
      let pk ← pkSeedDist
      let y ← (simulateQ (WotsGame.oracles (hidx world k) (insts) pk) W.choose).run []
      let f ← W.forge y.1 pk
      pure (WotsGame.win pk y.2 f.1 f.2.1 f.2.2)) := by
    simp only [WotsGame.hyb]
    refine bind_congr fun pk => bind_congr fun y => bind_congr fun f => ?_
    simp only [WotsGame.win]
    cases y.2[f.1]? <;> rfl
  rw [hh]
  unfold udFixed
  refine EvalDistEq.bind_right _ fun pk => ?_
  refine EvalDistEq.trans ?_ ((hrun pk).1.bind_left _)
  rw [bind_map_left]
  exact EvalDistEq.rfl

/-- The SM-UD experiment of `rUd` is the uniform mixture of the fixed-index experiments. -/
theorem experiment_eq (world : SM_DT_UD_World) (W : WotsGame.Adversary prims) :
    SM_DT_UD_Experiment world (rUdOn pkSeedDist insts cap W) =ᵈ
      (($ᵗ (Fin (vp.params.w - 3 + 1)) : ProbComp _) >>= fun kf =>
        udFixed pkSeedDist insts cap world kf.val W) := by
  have h1 : ∀ pk : prims.PkSeed,
      (simulateQ (SM_DT_UD_oracles world (udP pkSeedDist cap) pk)
        (rUdOn pkSeedDist insts cap W).pick).run ([], []) =
      (($ᵗ (Fin (vp.params.w - 3 + 1)) : ProbComp _) >>= fun kf =>
        (simulateQ (outer (udO₂ pkSeedDist cap world pk))
          (WotsGame.simChoose W (insts) (udStart pkSeedDist kf.val)
            (udChainHash pkSeedDist) (udColl pkSeedDist))).run ([], [])) := by
    intro pk
    show (simulateQ (outer (udO₂ pkSeedDist cap world pk))
      ((monadLift ($ᵗ (Fin (vp.params.w - 3 + 1)) : ProbComp (Fin (vp.params.w - 3 + 1))) :
        OracleComp (UdSpec (vp := vp) (prims := prims) pkSeedDist) _) >>= fun kf =>
          WotsGame.simChoose W (insts) (udStart pkSeedDist kf.val)
            (udChainHash pkSeedDist) (udColl pkSeedDist))).run ([], []) = _
    rw [simulateQ_bind, StateT.run_bind, outer_lift, bind_map_left]
  have h2 : SM_DT_UD_Experiment world (rUdOn pkSeedDist insts cap W) =
      (pkSeedDist >>= fun pk => ($ᵗ (Fin (vp.params.w - 3 + 1)) : ProbComp _) >>= fun kf =>
        (simulateQ (outer (udO₂ pkSeedDist cap world pk))
          (WotsGame.simChoose W (insts) (udStart pkSeedDist kf.val)
            (udChainHash pkSeedDist) (udColl pkSeedDist))).run ([], []) >>= fun z =>
        W.forge z.1.1 pk >>= fun f => pure (WotsGame.win pk z.1.2 f.1 f.2.1 f.2.2)) := by
    unfold SM_DT_UD_Experiment
    show (pkSeedDist >>= fun pk => _) = _
    refine bind_congr fun pk => ?_
    rw [h1 pk]
    exact bind_assoc _ _ _
  rw [h2]
  exact EvalDistEq.bind_bind_swap _ _ _

/-- Both worlds at once: `(w - 2) · Pr[SM-UD experiment] = Σ_k Pr[hyb (hidx world k)]`. -/
theorem ud_sum (hInj : StepKeyInj prims insts)
    (hcapU : insts.length * vp.params.len ≤ cap) (world : SM_DT_UD_World)
    (W : WotsGame.Adversary prims) (hw : 3 ≤ vp.params.w) :
    ((vp.params.w - 2 : ℕ) : ℝ≥0∞) * 𝒟[SM_DT_UD_Experiment world (rUdOn pkSeedDist insts cap W)] {true} =
      ∑ k ∈ Finset.range (vp.params.w - 2),
        prTrue (WotsGame.hyb pkSeedDist (insts) (hidx world k) W) := by
  have e1 : 𝒟[SM_DT_UD_Experiment world (rUdOn pkSeedDist insts cap W)] {true} =
      prTrue (SM_DT_UD_Experiment world (rUdOn pkSeedDist insts cap W)) := rfl
  rw [e1, prTrue_eq, (experiment_eq pkSeedDist insts cap world W).prEvent_eq, prEvent_bind_eq_sum_fintype]
  simp only [SampleableType.prEvent_uniformSample_eq_singleton, Fintype.card_fin]
  rw [← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range
      (fun k => Pr{let b ← udFixed pkSeedDist insts cap world k W}[b = true]) (vp.params.w - 3 + 1),
    show vp.params.w - 3 + 1 = vp.params.w - 2 by omega, ← mul_assoc,
    ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _), one_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [prTrue_eq]
  exact (udFixed_eq pkSeedDist insts cap hInj hcapU world k W).prEvent_eq _

end Final

end WotsOn

open WotsOn in
/-- **Step 8 over an instance list**: `Hyb₀ ≤ Hyb_{w-2} + (w - 2) · Adv^{SM-UD}(rUdOn)`, over any
instance list with distinct chain-step tweaks and any cap covering `#insts · len` targets. -/
theorem stepWotsUDOn (pkSeedDist : ProbComp prims.PkSeed) (insts : List Adrs)
    (hInj : StepKeyInj prims insts) (cap : ℕ) (hcapU : insts.length * vp.params.len ≤ cap)
    (W : WotsGame.Adversary prims) :
    prTrue (WotsGame.hyb pkSeedDist insts 0 W) ≤
      prTrue (WotsGame.hyb pkSeedDist insts (vp.params.w - 2) W) +
        ((vp.params.w - 2 : ℕ) : ℝ≥0∞) * SM_DT_UD_Advantage (rUdOn pkSeedDist insts cap W) := by
  by_cases hw : 3 ≤ vp.params.w
  · have hR := ud_sum pkSeedDist insts cap hInj hcapU .real W hw
    have hI := ud_sum pkSeedDist insts cap hInj hcapU .ideal W hw
    simp only [WotsUD.hidx] at hR hI
    have hadv : 𝒟[SM_DT_UD_Experiment .real (rUdOn pkSeedDist insts cap W)] {true} ≤
        𝒟[SM_DT_UD_Experiment .ideal (rUdOn pkSeedDist insts cap W)] {true} +
          SM_DT_UD_Advantage (rUdOn pkSeedDist insts cap W) :=
      MeasureTheory.Measure.apply_true_le_add_boolDist _ _
    generalize 𝒟[SM_DT_UD_Experiment .real (rUdOn pkSeedDist insts cap W)] {true} = R at hR hadv
    have hfin : ((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
        𝒟[SM_DT_UD_Experiment .ideal (rUdOn pkSeedDist insts cap W)] {true} ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (MeasureTheory.measure_ne_top _ _)
    generalize 𝒟[SM_DT_UD_Experiment .ideal (rUdOn pkSeedDist insts cap W)] {true} = I
      at hI hadv hfin
    generalize SM_DT_UD_Advantage (rUdOn pkSeedDist insts cap W) = adv at hadv
    generalize hp : (fun k => prTrue (WotsGame.hyb pkSeedDist insts k W)) = p
    have hp' : ∀ k, prTrue (WotsGame.hyb pkSeedDist insts k W) = p k :=
      fun k => congrFun hp k
    simp only [hp'] at hR hI ⊢
    generalize vp.params.w - 2 = n at hR hI hfin ⊢
    have tel : p 0 + ∑ k ∈ Finset.range n, p (k + 1) = ∑ k ∈ Finset.range n, p k + p n := by
      rw [← Finset.sum_range_succ, Finset.sum_range_succ', add_comm]
    rw [← hI, ← hR] at tel
    have h1 : (n : ℝ≥0∞) * I + p 0 ≤ (n : ℝ≥0∞) * I + (p n + (n : ℝ≥0∞) * adv) := by
      calc (n : ℝ≥0∞) * I + p 0 = (n : ℝ≥0∞) * R + p n := by rw [add_comm, tel]
        _ ≤ (n : ℝ≥0∞) * (I + adv) + p n := by gcongr
        _ = (n : ℝ≥0∞) * I + (p n + (n : ℝ≥0∞) * adv) := by rw [mul_add, add_assoc, add_comm (p n)]
    exact (ENNReal.add_le_add_iff_left hfin).mp h1
  · have h0 : vp.params.w - 2 = 0 := by omega
    rw [h0]
    exact le_self_add

end Reduction

#print axioms Reduction.stepWotsUDOn
