import Reduction.SufChosenRandLazy
import Reduction.SufSparse
import Reduction.TcrMemo

/-!
# Caller-chosen `opt_rand`: the final bound at table-free adversaries

`Reduction/SufChosenRandFinal.lean` proves the final bound `boundFinalC` for a forger that
chooses `opt_rand` on every query, at the eager adversaries `bPrfMsgC`, `bItsrC`, `bOpenPreC`,
`bTcrArCT`, `bWotsC`, which sample the `2 ^ 256`-cell secret table.  This file proves the same
bound at the table-free adversaries, the chosen-`addrnd` counterparts of those of the standard
final theorems (`Reduction/HeadlineFinal.lean`):

| eager (`SufChosenRandFinal`) | here | standard counterpart |
|---|---|---|
| `bPrfCC` (no table) | `bPrfCC` | `bPrfWC sufCheck` |
| `bPrfMsgC` | `bPrfMsgCL` (lazy cache, `Reduction/SufChosenRandLazy.lean`) | `Lazy.bPrfMsgWL` |
| `bItsrC` | `bItsrCL` (lazy cache) | `Lazy.bItsrL` |
| `bOpenPreC` | `bOpenPreSC` (WOTS+ cells only) | `Lazy.bOpenPreS` |
| `bTcrArCT n` | `bTcrArMC n` (structure cells only, no recomputation) | `bTcrArM n` |
| `bWotsC` | `bWotsSC` (FORS cells only) | `Lazy.bWotsS` |

**Relation to the eager adversaries.**  As for standard forgers: `bPrfMsgCL` and `bItsrCL` have
exactly the advantages of `bPrfMsgC` and `bItsrC` (`prfAdvantage_bPrfMsgCL`,
`itsrAdvantage_bItsrCL`).  For the other three families the branch bounds of `G2'` are proved
directly at the sparse adversaries, as `Reduction/SufSparse.lean` does for standard forgers:
`G2'` with the sparse table of the key structure has the same strong-forgery probability as
`G2'` (`prTrue_g2WithC_eq_sparse`), and each branch is bounded at the sparse adversary
(`brCS_open`, `brCS_coll_split`, `brCS_wots`).  `bTcrArMC n B` has exactly the advantage of
`bTcrArSC n B` (the sparse adversary restricted to arity `n`, `bTcrArMC_advantage_eq_loose`):
phase 1 is that of `bTcrArM n`, phase 2 looks the verification calls up in the stored list.

**Result.**  `slhdsa_suf_cma_chosenRand_final_lazy : sufAdvC B ≤ boundFinalLC B`, where
`boundFinalLC B` is `boundFinalTight` (the right-hand side of the standard final theorems) at
the adversaries above; the external pure, byte-level and SHA2-128s forms follow.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal

namespace Reduction

namespace ChosenRand

open TweakableHash

set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
variable {codec : CoreWireCodec vp.params prims.core}
variable {pkSeedDist : ProbComp prims.PkSeed}

-- as in `Reduction/TightCaps.lean`: never evaluate the caps during unification
attribute [local irreducible] arityTargets tcrTargets

/-! ## `G2'` with the sparse table -/

variable (pkSeedDist) in
/-- Game `G2'` with the sparse table of the key structure and final check `win`. -/
noncomputable def g2WithCS (B : CForger vp prims)
    (win : prims.PkSeed → SecretTable vp prims → G2Out vp prims → Bool) : ProbComp Bool :=
  pkSeedDist >>= fun pkSeed => Lazy.sparseTable vp prims >>= fun tbl =>
    g2RunC B tbl (idealPk vp prims tbl pkSeed) >>= fun z => pure (win pkSeed tbl z)

theorem g2WithCS_le_add (B : CForger vp prims)
    (p q r : prims.PkSeed → SecretTable vp prims → G2Out vp prims → Bool)
    (h : ∀ pkSeed tbl z, p pkSeed tbl z = true → q pkSeed tbl z = true ∨ r pkSeed tbl z = true) :
    prTrue (g2WithCS pkSeedDist B p) ≤
      prTrue (g2WithCS pkSeedDist B q) + prTrue (g2WithCS pkSeedDist B r) :=
  prTrue_bind_le_add _ _ _ _ fun pkSeed _ => prTrue_bind_le_add _ _ _ _ fun tbl _ =>
    prTrue_bind_pure_le_add _ _ _ _ fun z _ => h pkSeed tbl z

/-- **Eager = sparse** in `G2'`, for every final check that reads only structure cells. -/
theorem prTrue_g2WithC_eq_sparse (hS : Structural vp prims) (B : CForger vp prims)
    (win : prims.PkSeed → SecretTable vp prims → G2Out vp prims → Bool)
    (hwin : ∀ pkSeed tbl z,
      win pkSeed (Lazy.restrictTo (Lazy.structSecIdx vp) tbl) z = win pkSeed tbl z) :
    prTrue (g2WithC pkSeedDist B win) = prTrue (g2WithCS pkSeedDist B win) := by
  unfold g2WithC g2WithCS
  refine prTrue_congr (evalDist_bind_congr_of_support _ _ _ fun pkSeed _ => ?_)
  refine Eq.trans ?_ (Lazy.evalDist_sparseOn_bind (Lazy.structSecIdx_nodup hS)
    (fun tbl => g2RunC B tbl (idealPk vp prims tbl pkSeed) >>= fun z =>
      pure (win pkSeed tbl z))).symm
  have e : (fun tbl : SecretTable vp prims =>
      g2RunC B (Lazy.restrictTo (Lazy.structSecIdx vp) tbl)
          (idealPk vp prims (Lazy.restrictTo (Lazy.structSecIdx vp) tbl) pkSeed) >>= fun z =>
        (pure (win pkSeed (Lazy.restrictTo (Lazy.structSecIdx vp) tbl) z) : ProbComp Bool)) =
      fun tbl => g2RunC B tbl (idealPk vp prims tbl pkSeed) >>= fun z =>
        pure (win pkSeed tbl z) :=
    funext fun tbl => by
      rw [idealPk_restrict_struct hS]
      unfold g2RunC
      rw [idealSign_restrict_struct hS]
      simp only [hwin]
  rw [e]

theorem sufWin_restrict (hS : Structural vp prims) (pkSeed : prims.PkSeed)
    (tbl : SecretTable vp prims) (z : G2Out vp prims) :
    sufWin pkSeed (Lazy.restrictTo (Lazy.structSecIdx vp) tbl) z = sufWin pkSeed tbl z := by
  unfold sufWin g2Returned verifies
  rw [idealPk_restrict_struct hS, idealSign_restrict_struct hS]

/-! ## ITSR branch -/

/-- **ITSR branch at the lazy adversary.** -/
theorem brCS_itsr (hS : Structural vp prims) (B : CForger vp prims) :
    prTrue (g2WithCS pkSeedDist B evItsr) ≤ KeyedHash.ITSRAdvantage (bItsrCL pkSeedDist B) := by
  rw [← prTrue_g2WithC_eq_sparse hS B evItsr (evItsr_restrict hS), itsrAdvantage_bItsrCL]
  exact br_itsrC B

/-! ## Open-preimage branch -/

variable (pkSeedDist) in
/-- **The sparse chosen-`addrnd` SM-DT-OpenPRE adversary**: `bOpenPreC B` with the eager table
replaced by the sparse table on the WOTS+ cells (the FORS secrets are the hidden inputs of the
game and are never sampled). -/
noncomputable def bOpenPreSC (B : CForger vp prims) :
    SM_DT_OpenPRE_SourceFinalValidity.Adversary (forsOpenPreProblem vp prims pkSeedDist) :=
  bOpenPreWithC pkSeedDist (Lazy.sparseOn vp prims (Lazy.wotsSkIdx vp)) B

/-- **Open-preimage branch at the sparse adversary.** -/
theorem brCS_open (hS : Structural vp prims) (B : CForger vp prims) :
    prTrue (g2WithCS pkSeedDist B evOpen) ≤
      SM_DT_OpenPRE_SourceFinalValidity.advantage (bOpenPreSC pkSeedDist B) := by
  show _ ≤ prTrue (SM_DT_OpenPRE_SourceFinalValidity.experiment
    (bOpenPreWithC pkSeedDist (Lazy.sparseOn vp prims (Lazy.wotsSkIdx vp)) B))
  rw [op_experimentC hS (Lazy.sparseOn vp prims (Lazy.wotsSkIdx vp)) B]
  refine le_trans (prTrue_bind_mono _ _ _ fun pkSeed _ =>
    prTrue_bind_mono (Lazy.sparseTable vp prims) _ _ fun tbl _ =>
      prTrue_bind_pure_mono _ _ (opW pkSeed tbl) fun z _ h =>
        op_win hS pkSeed tbl z (of_decide_eq_true h)) ?_
  refine le_of_eq (prTrue_bind_congr _ _ _ fun pkSeed _ => ?_)
  have hx := Lazy.evalDist_sparseOn_extract (vp := vp) (prims := prims)
    (is := forsSkIdx vp) (js := Lazy.wotsSkIdx vp) (Lazy.structSecIdx_nodup hS)
    (fun T => g2RunC B T (idealPk vp prims T pkSeed) >>= fun z => pure (opW pkSeed T z))
  refine (prTrue_congr hx).symm.trans ?_
  refine prTrue_bind_congr _ _ _ fun tbl _ => prTrue_bind_congr _ _ _ fun xs hxs => ?_
  rw [op_tailC hS (Lazy.sparseOn vp prims (Lazy.wotsSkIdx vp)) B pkSeed tbl xs
    (Tables.length_of_mem_support_sampleList hxs)]

/-! ## Collision branch: sparse, split by arity, memoising -/

variable [Fintype prims.Y]

variable (pkSeedDist) in
/-- The sparse SM-TCR adversary built from a chosen-`addrnd` forger: the target phase of
`Lazy.bTcrS` (forger-independent, sparse table of the key structure), then the forger run in
`G2'`. -/
noncomputable def bTcrSC (B : CForger vp prims) :
    SM_DT_TCR_Adversary (tcrProblem vp prims pkSeedDist) :=
  { Lazy.bTcrS (dummyForger (pkSeedDist := pkSeedDist)) with
    forge := fun tbl pkSeed => do
      let pk := idealPk vp prims tbl pkSeed
      let ((msg, sig), _) ← g2RunC B tbl pk
      return (findCollision pkSeed (honestCalls tbl pkSeed) (verifyCalls pk msg sig)).getD
        (0, []) }

variable (pkSeedDist) in
/-- The arity-`n` sparse SM-TCR adversary: `bTcrSC B` restricted to inputs of length `n`. -/
noncomputable def bTcrArSC (n : ℕ) (B : CForger vp prims) :
    SM_DT_TCR_Adversary (thashArityProblem vp prims pkSeedDist n) :=
  TcrSplit.restrict (fun xs => xs.length = n) (arityDefault prims n) (bTcrSC pkSeedDist B)

variable (pkSeedDist) in
/-- The four per-arity SM-TCR terms at the sparse chosen-`addrnd` adversaries. -/
noncomputable def tcrSplitSumSC (B : CForger vp prims) : ℝ≥0∞ :=
  SM_DT_TCR_Advantage (bTcrArSC pkSeedDist 1 B) + SM_DT_TCR_Advantage (bTcrArSC pkSeedDist 2 B) +
    SM_DT_TCR_Advantage (bTcrArSC pkSeedDist vp.params.len B) +
    SM_DT_TCR_Advantage (bTcrArSC pkSeedDist vp.params.k B)

theorem sum_aritiesSC_eq (B : CForger vp prims) :
    ∑ i, SM_DT_TCR_Advantage (bTcrArSC pkSeedDist (arities vp i) B) =
      tcrSplitSumSC pkSeedDist B := by
  rw [Fin.sum_univ_four]
  rfl

/-- The `choose` phase of `bTcrSC B` (that of `Lazy.bTcrS`). -/
theorem bTcrSC_choose_run (hS : Structural vp prims) (B : CForger vp prims) (pk : prims.PkSeed) :
    (simulateQ (SM_DT_TCR_oracles (tcrProblem vp prims pkSeedDist) pk)
        (bTcrSC pkSeedDist B).choose).run ([], []) =
      (fun tbl => (tbl, (honestCalls tbl pk, []))) <$> Lazy.sparseTable vp prims :=
  Lazy.bTcrS_choose_run hS (dummyForger (pkSeedDist := pkSeedDist)) pk

theorem raw_bTcrSC (hS : Structural vp prims) (B : CForger vp prims) :
    TcrSplit.raw (bTcrSC pkSeedDist B) = (do
      let pkSeed ← pkSeedDist
      let tbl ← Lazy.sparseTable vp prims
      let r ← g2RunC B tbl (idealPk vp prims tbl pkSeed)
      pure (pkSeed, honestCalls tbl pkSeed,
        (findCollision pkSeed (honestCalls tbl pkSeed)
          (verifyCalls (idealPk vp prims tbl pkSeed) r.1.1 r.1.2)).getD (0, []))) := by
  unfold TcrSplit.raw
  refine bind_congr fun pkSeed => ?_
  have h := bTcrSC_choose_run (pkSeedDist := pkSeedDist) hS B pkSeed
  refine (congrArg (· >>= _) h).trans ?_
  rw [map_eq_bind_pure_comp]
  refine (bind_assoc _ _ _).trans ?_
  refine bind_congr fun tbl => ?_
  refine (pure_bind _ _).trans ?_
  refine (bind_assoc (g2RunC B tbl (idealPk vp prims tbl pkSeed)) _ _).trans ?_
  refine bind_congr fun r => ?_
  exact pure_bind _ _

/-- **Collision branch, split, sparse.** -/
theorem brCS_coll_split (hS : Structural vp prims) (B : CForger vp prims) :
    prTrue (g2WithCS pkSeedDist B evColl) ≤ tcrSplitSumSC pkSeedDist B := by
  rw [← sum_aritiesSC_eq]
  let E : TcrSplit.Raw prims.PkSeed prims.AdrsKey prims.Y → Bool := fun r =>
    decide (∃ i : Fin 4, TcrSplit.winIn (thashList vp prims pkSeedDist)
      (fun xs => xs.length = arities vp i) r = true)
  have hsum := TcrSplit.prEvent_le_sum_restrict
    (fun (i : Fin 4) (xs : List prims.Y) => xs.length = arities vp i)
    (fun i => arityDefault prims (arities vp i)) (bTcrSC pkSeedDist B) E
    (fun r hr => by simpa [E] using hr)
  refine le_trans ?_ hsum
  rw [raw_bTcrSC hS B]
  unfold prTrue g2WithCS
  simp only [map_bind, map_pure]
  rw [← prEvent_eq_evalDist_singleton, ← prEvent_eq_evalDist_singleton]
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun pkSeed => ?_
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun tbl => ?_
  refine prEvent_bind_mono_of_forall_le _ _ _ _ _ fun r => ?_
  obtain ⟨⟨msg, sig⟩, log⟩ := r
  unfold evColl
  dsimp only
  by_cases hv : (findCollision pkSeed (honestCalls tbl pkSeed)
      (verifyCalls (idealPk vp prims tbl pkSeed) msg sig)).isSome = true
  · obtain ⟨⟨j, m⟩, hjm⟩ := Option.isSome_iff_exists.mp hv
    obtain ⟨c, hc, t, ht, rfl, hkey, hne, heq⟩ := findCollision_spec _ _ _ j m hjm
    obtain ⟨hlen, i, hi⟩ :=
      verifyAritySound hS tbl pkSeed msg sig c hc t (List.mem_of_getElem? ht) hkey
    have hE : E (pkSeed, honestCalls tbl pkSeed,
        (findCollision pkSeed (honestCalls tbl pkSeed)
          (verifyCalls (idealPk vp prims tbl pkSeed) msg sig)).getD (0, [])) = true := by
      rw [hjm]
      simp only [E, decide_eq_true_eq]
      refine ⟨i, ?_⟩
      simp only [TcrSplit.winIn, Option.getD_some, ht, decide_eq_true_eq]
      exact ⟨hi, hlen.trans hi, hne, heq⟩
    rw [hE]
    simp [hv]
  · rw [Bool.not_eq_true] at hv
    rw [hv]
    simp

/-- The `choose` phase of `bTcrArSC n B` in its class game. -/
theorem bTcrArSC_choose_run (hS : Structural vp prims) (n : ℕ) (B : CForger vp prims)
    (pk : prims.PkSeed) :
    (simulateQ (SM_DT_TCR_oracles (thashArityProblem vp prims pkSeedDist n) pk)
        (bTcrArSC pkSeedDist n B).choose).run ([], []) =
      (fun tbl => ((tbl, honestCalls tbl pk),
        TcrSplit.gState (fun xs => xs.length = n) (honestCalls tbl pk))) <$>
          Lazy.sparseTable vp prims := by
  have h := restrict_choose_run (fun xs : List prims.Y => xs.length = n) (arityDefault prims n)
    (bTcrSC pkSeedDist B) pk
  have h' := bTcrSC_choose_run (pkSeedDist := pkSeedDist) hS B pk
  unfold bTcrArSC thashArityProblem
  refine h.trans ?_
  refine (congrArg (· >>= _) h').trans ?_
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine (bind_assoc _ _ _).trans ?_
  refine bind_congr fun tbl => ?_
  exact pure_bind _ _

theorem bTcrArSC_targets_eq (hS : Structural vp prims) (n : ℕ) (B : CForger vp prims)
    (pk : prims.PkSeed) :
    ∀ z ∈ support ((simulateQ (SM_DT_TCR_oracles (thashArityProblem vp prims pkSeedDist n) pk)
        (bTcrArSC pkSeedDist n B).choose).run ([], [])), z.2.1.length = arityTargets vp n := by
  intro z hz
  rw [bTcrArSC_choose_run hS n B pk] at hz
  obtain ⟨tbl, rfl⟩ := exists_of_mem_support_map _ _ z hz
  exact (bTcrArS_targets hS n tbl pk).1

variable (pkSeedDist) in
/-- `bTcrArSC n B` re-typed for the tight-cap class game. -/
noncomputable def bTcrArSCT (n : ℕ) (B : CForger vp prims) :
    SM_DT_TCR_Adversary (thashArityProblemT vp prims pkSeedDist n) :=
  TightCaps.retype (prob := thashArityProblem vp prims pkSeedDist n) (arityTargets vp n)
    (bTcrArSC pkSeedDist n B)

attribute [local irreducible] bTcrArSC bTcrSC in
theorem bTcrArSCT_advantage_eq (hS : Structural vp prims) (n : ℕ) (B : CForger vp prims) :
    SM_DT_TCR_Advantage (bTcrArSCT pkSeedDist n B) =
      SM_DT_TCR_Advantage (bTcrArSC pkSeedDist n B) := by
  unfold bTcrArSCT
  refine TightCaps.advantage_retype_eq (arityTargets vp n) (arityTargets_le_tcrTargets vp n)
    (bTcrArSC pkSeedDist n B) ?_
  intro pk z hz
  exact Nat.le_of_eq (bTcrArSC_targets_eq hS n B pk z hz)

/-- Phase 2 of `bTcrArMC n B`: recompute `PK.root` (one top tree), run the forger in `G2'`
against the table, verify the forgery and look every verification call up in the stored list. -/
noncomputable def memoForgeC (n : ℕ) (B : CForger vp prims)
    (s : SecretTable vp prims × List (prims.AdrsKey × List prims.Y)) (pkSeed : prims.PkSeed) :
    ProbComp (ℕ × {xs : List prims.Y // xs.length = n}) := do
  let pk := idealPk vp prims s.1 pkSeed
  let z ← g2RunC B s.1 pk
  return classOut prims n s.2
    ((findCollisionM pkSeed s.2 (verifyCalls pk z.1.1 z.1.2)).getD (0, []))

variable (pkSeedDist) in
/-- Phase 1 of `bTcrArMC n B`: that of `bTcrArM n` (forger-independent). -/
noncomputable def memoChooseC (n : ℕ) :
    OracleComp (unifSpec + (SM_DT_TCR_challengeSpec prims.AdrsKey
      {xs : List prims.Y // xs.length = n} prims.Y +
      collectionSpec (thashArityProblemT vp prims pkSeedDist n).thColl))
      (SecretTable vp prims × List (prims.AdrsKey × List prims.Y)) :=
  (bTcrArM n (dummyForger (pkSeedDist := pkSeedDist))).choose

variable (pkSeedDist) in
/-- **The arity-`n` memoising chosen-`addrnd` SM-TCR adversary**, against the tight-cap class
game.  Phase 1 is that of `bTcrArM n` (forger-independent: the sparse table of the key structure,
the arity-`n` honest calls as targets, the others as collection queries; the state is the table
and the stored `(tweak, input)` list); phase 2 is `memoForgeC`. -/
noncomputable def bTcrArMC (n : ℕ) (B : CForger vp prims) :
    SM_DT_TCR_Adversary (thashArityProblemT vp prims pkSeedDist n) where
  State := SecretTable vp prims × List (prims.AdrsKey × List prims.Y)
  choose := memoChooseC pkSeedDist n
  forge := memoForgeC n B

theorem bTcrArMC_choose (n : ℕ) (B : CForger vp prims) :
    (bTcrArMC pkSeedDist n B).choose = memoChooseC pkSeedDist n := by
  unfold bTcrArMC
  dsimp only

theorem bTcrArMC_choose_run (hS : Structural vp prims) (n : ℕ) (B : CForger vp prims)
    (pk : prims.PkSeed) :
    (simulateQ (SM_DT_TCR_oracles (thashArityProblemT vp prims pkSeedDist n) pk)
        (bTcrArMC pkSeedDist n B).choose).run ([], []) =
      (fun tbl => ((tbl, honestCalls tbl pk),
        TcrSplit.gState (fun xs => xs.length = n) (honestCalls tbl pk))) <$>
          Lazy.sparseTable vp prims := by
  rw [bTcrArMC_choose]
  exact bTcrArM_choose_run hS n (dummyForger (pkSeedDist := pkSeedDist)) pk

attribute [local irreducible] bTcrArSC bTcrSC in
theorem bTcrArSC_within (hS : Structural vp prims) (n : ℕ) (B : CForger vp prims)
    (pk : prims.PkSeed) :
    ∀ z ∈ support ((simulateQ (SM_DT_TCR_oracles (thashArityProblem vp prims pkSeedDist n) pk)
        (bTcrArSC pkSeedDist n B).choose).run ([], [])), z.2.1.length ≤ arityTargets vp n := by
  intro z hz
  exact Nat.le_of_eq (bTcrArSC_targets_eq hS n B pk z hz)

attribute [local irreducible] bTcrArSC bTcrSC in
theorem bTcrArSCT_run_eq (hS : Structural vp prims) (n : ℕ) (B : CForger vp prims)
    (pk : prims.PkSeed) :
    (simulateQ (SM_DT_TCR_oracles (thashArityProblemT vp prims pkSeedDist n) pk)
        (bTcrArSCT pkSeedDist n B).choose).run ([], []) =
      (simulateQ (SM_DT_TCR_oracles (thashArityProblem vp prims pkSeedDist n) pk)
        (bTcrArSC pkSeedDist n B).choose).run ([], []) :=
  TightCaps.run_recap_eq (thashArityProblem vp prims pkSeedDist n) (arityTargets vp n)
    (arityTargets_le_tcrTargets vp n) pk (bTcrArSC pkSeedDist n B).choose ([], [])
    (bTcrArSC_within hS n B pk)

theorem bTcrArSCT_choose_run (hS : Structural vp prims) (n : ℕ) (B : CForger vp prims)
    (pk : prims.PkSeed) :
    (simulateQ (SM_DT_TCR_oracles (thashArityProblemT vp prims pkSeedDist n) pk)
        (bTcrArSCT pkSeedDist n B).choose).run ([], []) =
      (fun tbl => ((tbl, honestCalls tbl pk),
        TcrSplit.gState (fun xs => xs.length = n) (honestCalls tbl pk))) <$>
          Lazy.sparseTable vp prims := by
  rw [bTcrArSCT_run_eq hS n B pk, bTcrArSC_choose_run hS n B pk]

/-- Phase 2 of `bTcrArMC n B` agrees with that of `bTcrArSCT n B` on every state the game can
produce (`L = honestCalls tbl pk`). -/
theorem bTcrArMC_forge_eq (hS : Structural vp prims) (n : ℕ) (B : CForger vp prims)
    (tbl : SecretTable vp prims) (pkSeed : prims.PkSeed) :
    (bTcrArMC pkSeedDist n B).forge (tbl, honestCalls tbl pkSeed) pkSeed =
      (bTcrArSCT pkSeedDist n B).forge (tbl, honestCalls tbl pkSeed) pkSeed := by
  have h2 : (bTcrArSC pkSeedDist n B).forge (tbl, honestCalls tbl pkSeed) pkSeed = _ :=
    Resources2.tcr_restrict_forge_eq (fun xs : List prims.Y => xs.length = n)
      (arityDefault prims n) (bTcrSC pkSeedDist B) (tbl, honestCalls tbl pkSeed) pkSeed
  show memoForgeC n B (tbl, honestCalls tbl pkSeed) pkSeed =
    (bTcrArSC pkSeedDist n B).forge (tbl, honestCalls tbl pkSeed) pkSeed
  rw [h2]
  show _ = (g2RunC B tbl (idealPk vp prims tbl pkSeed) >>= fun z =>
      pure ((findCollision pkSeed (honestCalls tbl pkSeed)
        (verifyCalls (idealPk vp prims tbl pkSeed) z.1.1 z.1.2)).getD (0, []))) >>= _
  unfold memoForgeC
  rw [bind_assoc]
  refine bind_congr fun z => ?_
  rw [pure_bind]
  dsimp only
  rw [findCollisionM_eq pkSeed _ _ (honestCalls_nodup_length hS tbl pkSeed).1]
  unfold classOut
  generalize (findCollision pkSeed (honestCalls tbl pkSeed)
    (verifyCalls (idealPk vp prims tbl pkSeed) z.1.1 z.1.2)).getD (0, []) = jm
  rcases (honestCalls tbl pkSeed)[jm.1]? with _ | q
  · rfl
  · rfl

/-- **The experiments are equal.** -/
theorem bTcrArMC_experiment_eq (hS : Structural vp prims) (n : ℕ) (B : CForger vp prims) :
    SM_DT_TCR_Experiment (bTcrArMC pkSeedDist n B) =
      SM_DT_TCR_Experiment (bTcrArSCT pkSeedDist n B) := by
  unfold SM_DT_TCR_Experiment
  refine bind_congr fun pk => ?_
  refine (congrArg (· >>= _) (bTcrArMC_choose_run hS n B pk)).trans ?_
  refine Eq.trans ?_ (congrArg (· >>= _) (bTcrArSCT_choose_run hS n B pk)).symm
  refine (bind_map_left _ _ _).trans (Eq.trans ?_ (bind_map_left _ _ _).symm)
  refine bind_congr fun tbl => ?_
  exact congrArg (· >>= _) (bTcrArMC_forge_eq hS n B tbl pk)

/-- **`Adv(bTcrArMC n B) = Adv(bTcrArSC n B)`** (the latter in the loose-cap class game). -/
theorem bTcrArMC_advantage_eq_loose (hS : Structural vp prims) (n : ℕ) (B : CForger vp prims) :
    SM_DT_TCR_Advantage (bTcrArMC pkSeedDist n B) =
      SM_DT_TCR_Advantage (bTcrArSC pkSeedDist n B) := by
  refine Eq.trans ?_ (bTcrArSCT_advantage_eq hS n B)
  unfold SM_DT_TCR_Advantage
  rw [bTcrArMC_experiment_eq hS n B]

/-! ## WOTS+ branch -/

variable (pkSeedDist) in
/-- **The sparse chosen-`addrnd` WOTS-game adversary**: phase 1 of `Lazy.bWotsS`
(forger-independent; only the FORS secret cells are sampled), then the forger run against the
`G2'` handler at the phase-2 signer. -/
noncomputable def bWotsSC (B : CForger vp prims) : WotsGame.Adversary prims :=
  { Lazy.bWotsS (dummyForger (pkSeedDist := pkSeedDist)) with
    forge := fun st pkSeed => do
      let pk : PublicKeyCore prims.core := ⟨pkSeed, st.2.2⟩
      let ((msg, sig), _) ← g2RunWithC B pk (signFromHist st.1 st.2.1 pk)
      return wotsAnswer st.1 st.2.1 pk msg sig }

/-- `WotsGame.hyb 0` at `bWotsSC B`, with the start values requested from a fresh-sampling block
oracle. -/
theorem hyb_bWotsSC_eq (B : CForger vp prims) :
    WotsGame.hyb pkSeedDist (wotsInsts vp) 0 (bWotsSC pkSeedDist B) =
      pkSeedDist >>= fun pk => Lazy.sparseOn vp prims (forsSkIdx vp) >>= fun tbl =>
        simulateQ (Tables.freshImpl Adrs (Vector prims.Y vp.params.len)) (qGameC B pk tbl) := by
  unfold WotsGame.hyb
  refine bind_congr fun pk => ?_
  rw [oracles_eq_oraclesIn]
  have h1 := oraclesIn_run_lift (vp := vp) (prims := prims)
    (fun _ => ($ᵗ (Vector prims.Y vp.params.len) : ProbComp _)) (wotsInsts vp) pk
    (Lazy.sparseOn vp prims (forsSkIdx vp))
    (fun tbl => (chooseBody tbl).run [] >>= fun x =>
      (pure (tbl, x.2, x.1) : OracleComp (WSpec prims) (bWotsSC pkSeedDist B).State)) []
  have h2 : (bWotsSC pkSeedDist B).choose =
      (monadLift (Lazy.sparseOn vp prims (forsSkIdx vp)) :
      OracleComp (WSpec prims) (SecretTable vp prims)) >>= fun tbl =>
        (chooseBody tbl).run [] >>= fun x =>
          (pure (tbl, x.2, x.1) : OracleComp (WSpec prims) (bWotsSC pkSeedDist B).State) := rfl
  rw [h2, h1, bind_assoc]
  refine bind_congr fun tbl => ?_
  rw [simulateQ_qGameC B pk tbl _ (fun _ => rfl)
    (fun ob => Tables.simulateQ_freshImpl_liftM ob)]
  rw [simulateQ_bind, StateT.run_bind, bind_assoc]
  refine bind_congr fun r => ?_
  change ((g2RunWithC B ⟨pk, r.1.1⟩ (signFromHist tbl r.1.2 ⟨pk, r.1.1⟩) >>= fun z =>
      (pure (wotsAnswer tbl r.1.2 ⟨pk, r.1.1⟩ z.1.1 z.1.2) : ProbComp _)) >>= fun x =>
      match r.2[x.1]? with
      | none => pure false
      | some (a, m, _, tops) =>
        pure (decide (x.2.1 ≠ m ∧ wotsPkFromSigTops prims x.2.2 x.2.1 pk a = tops))) = _
  rw [finishC, bind_assoc]
  refine bind_congr fun z => ?_
  rw [pure_bind]
  simp only [WotsGame.win]
  split <;> rename_i heq <;> simp only [heq]

theorem qGameC_restrictTo (hS : Structural vp prims) (B : CForger vp prims)
    (pk : prims.PkSeed) (tbl : SecretTable vp prims) :
    qGameC B pk (Lazy.restrictTo (forsSkIdx vp) tbl) =
      qGameC B pk (Lazy.restrictTo (Lazy.structSecIdx vp) tbl) := by
  rw [qGameC, qGameC, chooseBody_congr hS (Lazy.restrictTo_fors_agree tbl),
    finishC_congr hS B pk (Lazy.restrictTo_fors_agree tbl)]

theorem fresh_eq_midC (hS : Structural vp prims) (B : CForger vp prims) (pk : prims.PkSeed) :
    𝒟[sampleTable vp prims >>= fun tbl =>
        simulateQ (Tables.freshImpl Adrs (Vector prims.Y vp.params.len))
          (qGameC B pk (Lazy.restrictTo (forsSkIdx vp) tbl))] =
      𝒟[sampleTable vp prims >>= fun tbl =>
        simulateQ (Tables.fnImpl fun a => Tables.readBlock tbl (wotsCells vp a))
          (qGameC B pk (Lazy.restrictTo (forsSkIdx vp) tbl))] := by
  have hempty : ({a : Adrs | a ∈ ([] : List (WotsGame.Entry prims)).map (·.1)} : Set Adrs) =
      ∅ := by
    ext a; simp
  refine evalDist_sampleTable_bind_freshImpl_block (wotsCells vp) (S := {a | a ∈ wotsInsts vp})
    (fun a ha a' ha' j j' h => wotsCell_inj hS a ha a' ha' j j' h)
    (fun tbl => qGameC B pk (Lazy.restrictTo (forsSkIdx vp) tbl))
    (fun tbl => q_queriesIn pk _ _ _) (fun tbl => hempty ▸ q_noRepeat pk _ _ _) ?_
  intro tbl tbl' h
  have h' : ∀ i, ¬ IsWotsCell vp i → tbl i = tbl' i :=
    fun i hi => h i fun d hd j hji => hi ⟨d, hd, j, hji⟩
  exact congrArg (qGameC B pk) (Lazy.restrictTo_fors_congr hS h')

theorem fnImpl_qGameC_restrictTo (hS : Structural vp prims) (B : CForger vp prims)
    (pk : prims.PkSeed) (tbl : SecretTable vp prims) :
    simulateQ (Tables.fnImpl fun a => Tables.readBlock tbl (wotsCells vp a))
        (qGameC B pk (Lazy.restrictTo (forsSkIdx vp) tbl)) =
      simulateQ (Tables.fnImpl fun a =>
          Tables.readBlock (Lazy.restrictTo (Lazy.structSecIdx vp) tbl) (wotsCells vp a))
        (qGameC B pk (Lazy.restrictTo (Lazy.structSecIdx vp) tbl)) := by
  rw [qGameC_restrictTo hS B pk tbl]
  exact Tables.simulateQ_fnImpl_congr (S := {a | a ∈ wotsInsts vp}) (q_queriesIn pk _ _ _)
    fun a ha => (Lazy.readBlock_restrictTo_struct tbl ha).symm

/-- Fresh start values next to the sparse FORS table = one sparse structure table. -/
theorem fresh_eq_sparseC (hS : Structural vp prims) (B : CForger vp prims) (pk : prims.PkSeed) :
    𝒟[Lazy.sparseOn vp prims (forsSkIdx vp) >>= fun tbl =>
        simulateQ (Tables.freshImpl Adrs (Vector prims.Y vp.params.len)) (qGameC B pk tbl)] =
      𝒟[Lazy.sparseTable vp prims >>= fun tbl =>
        simulateQ (Tables.fnImpl fun a => Tables.readBlock tbl (wotsCells vp a))
          (qGameC B pk tbl)] := by
  refine (Lazy.evalDist_sparseOn_bind (forsSkIdx_nodup hS) _).trans ?_
  refine (fresh_eq_midC hS B pk).trans ?_
  refine Eq.trans ?_ (Lazy.evalDist_sparseOn_bind (Lazy.structSecIdx_nodup hS)
    (fun tbl => simulateQ (Tables.fnImpl fun a => Tables.readBlock tbl (wotsCells vp a))
          (qGameC B pk tbl))).symm
  exact congrArg (fun f => 𝒟[sampleTable vp prims >>= f])
    (funext fun tbl => fnImpl_qGameC_restrictTo hS B pk tbl)

/-- **WOTS+ branch at the sparse adversary.** -/
theorem brCS_wots (hS : Structural vp prims) (B : CForger vp prims) :
    prTrue (g2WithCS pkSeedDist B evWots) ≤
      prTrue (WotsGame.hyb pkSeedDist (wotsInsts vp) 0 (bWotsSC pkSeedDist B)) := by
  rw [hyb_bWotsSC_eq]
  calc prTrue (g2WithCS pkSeedDist B evWots)
      ≤ prTrue (pkSeedDist >>= fun pk => Lazy.sparseTable vp prims >>= fun tbl =>
          simulateQ (Tables.fnImpl fun a => Tables.readBlock tbl (wotsCells vp a))
            (qGameC B pk tbl)) :=
        prTrue_bind_bind_mono pkSeedDist (Lazy.sparseTable vp prims) _ _ (wots_table_stepC hS B)
    _ = _ := prTrue_bind_congr _ _ _ fun pk _ => prTrue_congr (fresh_eq_sparseC hS B pk).symm

/-! ## The `G2'`-level bound at the table-free adversaries -/

/-- **Strong forgeries in `G2'`, final terms, table-free adversaries.** -/
theorem g2SufC_le_final_lazy (hS : Structural vp prims) (B : CForger vp prims) :
    prTrue (g2WithC pkSeedDist B sufWin) ≤
      KeyedHash.ITSRAdvantage (bItsrCL pkSeedDist B) +
        (SM_DT_DSPR_SourceFinalValidity.advantage (toDspr (bOpenPreSC pkSeedDist B)) +
          3 * SM_DT_TCR_SourceFinalValidity.advantage (toTcr (bOpenPreSC pkSeedDist B))) +
        tcrSplitSumSC pkSeedDist B +
        ((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
          SM_DT_UD_Advantage (rUd pkSeedDist (bWotsSC pkSeedDist B)) +
        SM_DT_PRE_Advantage (rPre pkSeedDist (bWotsSC pkSeedDist B)) +
        SM_DT_TCR_Advantage (rTcr pkSeedDist (bWotsSC pkSeedDist B)) := by
  rw [prTrue_g2WithC_eq_sparse hS B sufWin (sufWin_restrict hS)]
  have hwin : ∀ pkSeed tbl z, sufWin pkSeed tbl z = true →
      evItsr pkSeed tbl z = true ∨ evOpen pkSeed tbl z = true ∨
        evColl pkSeed tbl z = true ∨ evWots pkSeed tbl z = true := fun pkSeed tbl z h =>
    (sufWin_cases pkSeed tbl z h).elim (freshWin_cases hS pkSeed tbl z)
      (sameWin_cases hS pkSeed tbl z)
  have h1 := g2WithCS_le_add (pkSeedDist := pkSeedDist) B sufWin evItsr
    (fun pkSeed tbl z => evOpen pkSeed tbl z || (evColl pkSeed tbl z || evWots pkSeed tbl z))
    (fun pkSeed tbl z h => by
      rcases hwin pkSeed tbl z h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (by rw [h]; rfl)
      · exact Or.inr (by rw [h]; simp)
      · exact Or.inr (by rw [h]; simp))
  have h2 := g2WithCS_le_add (pkSeedDist := pkSeedDist) B
    (fun pkSeed tbl z => evOpen pkSeed tbl z || (evColl pkSeed tbl z || evWots pkSeed tbl z))
    evOpen (fun pkSeed tbl z => evColl pkSeed tbl z || evWots pkSeed tbl z)
    (fun pkSeed tbl z h => by simpa [Bool.or_eq_true] using h)
  have h3 := g2WithCS_le_add (pkSeedDist := pkSeedDist) B
    (fun pkSeed tbl z => evColl pkSeed tbl z || evWots pkSeed tbl z) evColl evWots
    (fun pkSeed tbl z h => by simpa [Bool.or_eq_true] using h)
  have hud := stepWotsUD hS pkSeedDist (bWotsSC pkSeedDist B)
  have hfin := stepWotsFinal hS pkSeedDist (bWotsSC pkSeedDist B)
  unfold StepWotsUD at hud
  unfold StepWotsFinal at hfin
  have hw := (brCS_wots hS B).trans (hud.trans (add_le_add_left hfin _))
  have ho := (brCS_open hS B).trans (forsOpenPre_le (bOpenPreSC pkSeedDist B))
  calc prTrue (g2WithCS pkSeedDist B sufWin)
      ≤ prTrue (g2WithCS pkSeedDist B evItsr) + (prTrue (g2WithCS pkSeedDist B evOpen) +
          (prTrue (g2WithCS pkSeedDist B evColl) + prTrue (g2WithCS pkSeedDist B evWots))) :=
        h1.trans (add_le_add_right (h2.trans (add_le_add_right h3 _)) _)
    _ ≤ KeyedHash.ITSRAdvantage (bItsrCL pkSeedDist B) +
          ((SM_DT_DSPR_SourceFinalValidity.advantage (toDspr (bOpenPreSC pkSeedDist B)) +
            3 * SM_DT_TCR_SourceFinalValidity.advantage (toTcr (bOpenPreSC pkSeedDist B))) +
          (tcrSplitSumSC pkSeedDist B +
          (SM_DT_PRE_Advantage (rPre pkSeedDist (bWotsSC pkSeedDist B)) +
              SM_DT_TCR_Advantage (rTcr pkSeedDist (bWotsSC pkSeedDist B)) +
            ((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUd pkSeedDist (bWotsSC pkSeedDist B))))) :=
        add_le_add (brCS_itsr hS B) (add_le_add ho (add_le_add (brCS_coll_split hS B) hw))
    _ = _ := by ring

/-! ## The final bound -/

variable (pkSeedDist) in
/-- **The final bound at a chosen-`addrnd` forger, table-free adversaries**: `boundFinalTight`
(the right-hand side of the standard final theorems) at `bPrfCC`, `bPrfMsgCL`, `bItsrCL`,
`bOpenPreSC`, `bTcrArMC`, `bWotsSC`. -/
noncomputable abbrev boundFinalLC (B : CForger vp prims) : ℝ≥0∞ :=
  boundFinalTight pkSeedDist (bPrfCC pkSeedDist B) (bPrfMsgCL pkSeedDist B)
    (bItsrCL pkSeedDist B)
    (toDspr (bOpenPreSC pkSeedDist B)) (toTcr (bOpenPreSC pkSeedDist B))
    (bTcrArMC pkSeedDist 1 B) (bTcrArMC pkSeedDist 2 B) (bTcrArMC pkSeedDist vp.params.len B)
    (bTcrArMC pkSeedDist vp.params.k B)
    (rUd pkSeedDist (bWotsSC pkSeedDist B)) (rPre pkSeedDist (bWotsSC pkSeedDist B))
    (rTcrT pkSeedDist (bWotsSC pkSeedDist B))

/-- **SUF-CMA with caller-chosen `opt_rand`, final form, table-free adversaries.**  For every
forger `B` that picks `addrnd` on each signing query (freshness ignores `addrnd`):

`Adv^{SUF-CMA,chosen}(B) ≤ Adv^{PRF}_{PRF on SkAdrs}(bPrfCC B) + Adv^{PRF}_{PRF_msg}(bPrfMsgCL B)
   + Adv^{ITSR}_{H_msg}(bItsrCL B)
   + Adv^{SM-DSPR}_{F}(toDspr (bOpenPreSC B)) + 3·Adv^{SM-TCR}_{F}(toTcr (bOpenPreSC B))
   + Σ_{n ∈ {1, 2, len, k}} Adv^{SM-TCR}_{Thash|n, cap arityTargets n}(bTcrArMC n B)
   + (w-2)·Adv^{SM-UD}_{F}(rUd (bWotsSC B)) + Adv^{SM-PRE}_{F}(rPre (bWotsSC B))
   + Adv^{SM-TCR}_{F, cap #inst·len·(w−1)}(rTcrT (bWotsSC B))`.

The twelve games are those of the standard final theorems; the adversaries are the
chosen-`addrnd` counterparts of `Lazy.bPrfMsgWL`, `Lazy.bItsrL`, `Lazy.bOpenPreS`, `bTcrArM`,
`Lazy.bWotsS`. -/
theorem slhdsa_suf_cma_chosenRand_final_lazy (hS : Structural vp prims) (B : CForger vp prims) :
    sufAdvC pkSeedDist B ≤ boundFinalLC pkSeedDist B := by
  have h1 := stepPRFC (pkSeedDist := pkSeedDist) hS B
  have h2 := stepPRFmsgC (pkSeedDist := pkSeedDist) B
  have h3 := g2SufC_le_final_lazy (pkSeedDist := pkSeedDist) hS B
  rw [← prfAdvantageC_bPrfCC hS.bounds B] at h1
  rw [← prfAdvantage_bPrfMsgCL] at h2
  unfold sufAdvC
  refine h1.trans ?_
  refine (add_le_add (h2.trans (add_le_add h3 le_rfl)) le_rfl).trans (le_of_eq ?_)
  unfold boundFinalLC boundFinalTight tcrSplitSumSC
  rw [bTcrArMC_advantage_eq_loose hS 1 B, bTcrArMC_advantage_eq_loose hS 2 B,
    bTcrArMC_advantage_eq_loose hS vp.params.len B, bTcrArMC_advantage_eq_loose hS vp.params.k B,
    rTcrT_advantage_eq hS (bWotsSC pkSeedDist B)]
  ring

/-- **External pure interface** (queries `((M, ctx), addrnd)`), table-free adversaries. -/
theorem slhdsa_pure_suf_cma_chosenRand_final_lazy (hS : Structural vp prims)
    (B : EForgerC vp prims) :
    extSufAdvC pkSeedDist B ≤ boundFinalLC pkSeedDist (toInternalC B) :=
  (ext_chosen_advantage_le B).trans (slhdsa_suf_cma_chosenRand_final_lazy hS _)

/-- **Byte strings, internal (`byteSign` / `byteVerify`)**, table-free adversaries. -/
theorem slhdsa_bytes_suf_cma_chosenRand_final_lazy (hS : Structural vp prims)
    (B : BytesForgerC vp prims) :
    bytesSufAdvC codec pkSeedDist B ≤ boundFinalLC pkSeedDist (bytesToTypedC codec B) :=
  (bytes_chosen_advantage_le B).trans (slhdsa_suf_cma_chosenRand_final_lazy hS _)

/-- **Byte strings, external pure (`byteSignPure` / `byteVerifyPure`)**, table-free
adversaries. -/
theorem slhdsa_pure_bytes_suf_cma_chosenRand_final_lazy (hS : Structural vp prims)
    (B : PureBytesForgerC vp prims) :
    pureBytesSufAdvC codec pkSeedDist B ≤
      boundFinalLC pkSeedDist (toInternalC (pureBytesToTypedC codec B)) :=
  ((pure_bytes_chosen_advantage_le B).trans (ext_chosen_advantage_le _)).trans
    (slhdsa_suf_cma_chosenRand_final_lazy hS _)

/-- **SLH-DSA-SHA2-128s on byte strings (internal)**, table-free adversaries.  No hypothesis. -/
theorem slhdsa_sha2_128s_bytes_suf_cma_chosenRand_final_lazy
    (pkSeedDist : ProbComp Link.prims.PkSeed) (B : BytesForgerC Link.vp Link.prims) :
    bytesSufAdvC codec128s pkSeedDist B ≤
      boundFinalLC pkSeedDist (bytesToTypedC codec128s B) :=
  slhdsa_bytes_suf_cma_chosenRand_final_lazy structural_128s B

/-- **SLH-DSA-SHA2-128s on byte strings (external pure)**, table-free adversaries.  No
hypothesis. -/
theorem slhdsa_sha2_128s_pure_bytes_suf_cma_chosenRand_final_lazy
    (pkSeedDist : ProbComp Link.prims.PkSeed) (B : PureBytesForgerC Link.vp Link.prims) :
    pureBytesSufAdvC codec128s pkSeedDist B ≤
      boundFinalLC pkSeedDist (toInternalC (pureBytesToTypedC codec128s B)) :=
  slhdsa_pure_bytes_suf_cma_chosenRand_final_lazy structural_128s B

end ChosenRand

end Reduction

