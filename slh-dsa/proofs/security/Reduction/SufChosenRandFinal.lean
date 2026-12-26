import Reduction.SufChosenRandBytes
import Reduction.SufChosenRandEmbed
import Reduction.TightCapsHeadline

/-!
# Caller-chosen `opt_rand`: the final twelve-term bounds

`Reduction.SufChosenRand` proves SUF-CMA when the forger picks `opt_rand` (`addrnd`) on every
signing query, with the eight terms of the phase-1 bound `bound`.  This file gives the same
result with the right-hand sides of the final headline theorems:

* `boundFinalSplit` (`Reduction/HeadlineSplit.lean`): the OpenPRE term replaced by
  `DSPR + 3·TCR` and the cross-arity SM-TCR(`Thash`) term by four SM-TCR terms on `F`, `H`,
  `T_len`, `T_k` (`slhdsa_suf_cma_chosenRand_final_split`);
* `boundFinalTight` (`Reduction/TightCapsHeadline.lean`, the right-hand side of the final
  theorems of `Reduction/HeadlineFinal.lean`): the four class games and the chain SM-TCR game at
  their tight target caps (`slhdsa_suf_cma_chosenRand_final`).

The twelve advantages are in the same twelve games as the final standard-model theorems.  Only
the adversaries differ: they are built from the chosen-`addrnd` forger (`…C`) instead of from a
standard forger.

**How.**  Nothing about `G2'` is re-proved.  The union bound of `g2SufC_le` is redone with two
terms refined:
* OpenPRE: `forsOpenPre_le` holds for every OpenPRE adversary, so it applies to `bOpenPreC B`;
* collision: `bTcrArC n B` restricts the eager `bTcrC B` to the inputs of length `n`
  (`TcrSplit.restrict`), and `brC_coll_split` covers the collision event of `G2'` by the four
  class games (the argument of `brS_coll_split`, with `verifyAritySound`).
The tight caps then follow as in `Reduction/TightCaps.lean`: `bTcrArC n B` registers exactly
the `arityTargets vp n` arity-`n` hash calls of the key structure (`bTcrArC_choose_run`), so its
re-typing `bTcrArCT n B` has the same advantage in the tight-cap game; `rTcrT_advantage_eq`
holds for every WOTS adversary.

**Results.**  Typed (`slhdsa_suf_cma_chosenRand_final(_split)`), external pure typed
(`slhdsa_pure_suf_cma_chosenRand_final`), byte level (`slhdsa_bytes_suf_cma_chosenRand_final`,
`slhdsa_pure_bytes_suf_cma_chosenRand_final`), SHA2-128s instances, and the standard SUF-CMA
game through `embedC` (`slhdsa_suf_cma_final_via_chosenRand`).

**What is not the same as the final standard theorems.**  The adversaries are the eager phase-1
programs (`bItsrC`, `bOpenPreC`, `bTcrC`, `bWotsC` sample the whole secret table), not the lazy,
sparse and memoising adversaries (`Lazy.bItsrL`, `Lazy.bOpenPreS`, `bTcrArM`, `Lazy.bWotsS`) of
`Reduction/HeadlineFinal.lean`.  The advantages are in the same games, but the own-work
statements of `ResourcesFinal`/`Resources2` (hash evaluations, draws) are not available for
them.  Query bounds: `Reduction/SufChosenRandResources.lean`.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal

namespace Reduction

namespace ChosenRand

open TweakableHash

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
variable {codec : CoreWireCodec vp.params prims.core}
variable {pkSeedDist : ProbComp prims.PkSeed}

/-! ## The collision term split by arity -/

variable (pkSeedDist) in
/-- The arity-`n` SM-TCR adversary built from a chosen-`addrnd` forger: `bTcrC B` restricted to
inputs of length `n` (targets of other arities go to the collection oracle). -/
noncomputable def bTcrArC (n : ℕ) (B : CForger vp prims) :
    SM_DT_TCR_Adversary (thashArityProblem vp prims pkSeedDist n) :=
  TcrSplit.restrict (fun xs => xs.length = n) (arityDefault prims n) (bTcrC pkSeedDist B)

variable (pkSeedDist) in
/-- The four per-arity SM-TCR terms at the chosen-`addrnd` adversaries. -/
noncomputable def tcrSplitSumC (B : CForger vp prims) : ℝ≥0∞ :=
  SM_DT_TCR_Advantage (bTcrArC pkSeedDist 1 B) + SM_DT_TCR_Advantage (bTcrArC pkSeedDist 2 B) +
    SM_DT_TCR_Advantage (bTcrArC pkSeedDist vp.params.len B) +
    SM_DT_TCR_Advantage (bTcrArC pkSeedDist vp.params.k B)

theorem sum_aritiesC_eq (B : CForger vp prims) :
    ∑ i, SM_DT_TCR_Advantage (bTcrArC pkSeedDist (arities vp i) B) =
      tcrSplitSumC pkSeedDist B := by
  rw [Fin.sum_univ_four]
  rfl

/-- The `choose` phase of `bTcrC B` (that of `bTcr`): one eager table, the honest hash calls
registered as targets, no collection query. -/
theorem bTcrC_choose_run (hS : Structural vp prims) (B : CForger vp prims) (pk : prims.PkSeed) :
    (simulateQ (SM_DT_TCR_oracles (tcrProblem vp prims pkSeedDist) pk)
        (bTcrC pkSeedDist B).choose).run ([], []) =
      (fun tbl => (tbl, (honestCalls tbl pk, []))) <$> sampleTable vp prims :=
  bTcr_choose_run hS (dummyForger (pkSeedDist := pkSeedDist)) pk

/-- The common experiment of the split at `bTcrC B`, with the `choose` phase evaluated. -/
theorem raw_bTcrC (hS : Structural vp prims) (B : CForger vp prims) :
    TcrSplit.raw (bTcrC pkSeedDist B) = (do
      let pkSeed ← pkSeedDist
      let tbl ← sampleTable vp prims
      let r ← g2RunC B tbl (idealPk vp prims tbl pkSeed)
      pure (pkSeed, honestCalls tbl pkSeed,
        (findCollision pkSeed (honestCalls tbl pkSeed)
          (verifyCalls (idealPk vp prims tbl pkSeed) r.1.1 r.1.2)).getD (0, []))) := by
  unfold TcrSplit.raw
  refine bind_congr fun pkSeed => ?_
  have h := bTcrC_choose_run (pkSeedDist := pkSeedDist) hS B pkSeed
  refine (congrArg (· >>= _) h).trans ?_
  rw [map_eq_bind_pure_comp]
  refine (bind_assoc _ _ _).trans ?_
  refine bind_congr fun tbl => ?_
  refine (pure_bind _ _).trans ?_
  refine (bind_assoc (g2RunC B tbl (idealPk vp prims tbl pkSeed)) _ _).trans ?_
  refine bind_congr fun r => ?_
  exact pure_bind _ _

/-- **Collision branch, split, chosen `addrnd`.**  The collision event of `G2'` is covered by
the four class games at the restricted adversaries `bTcrArC n B`. -/
theorem brC_coll_split (hS : Structural vp prims) (B : CForger vp prims) :
    prTrue (g2WithC pkSeedDist B evColl) ≤ tcrSplitSumC pkSeedDist B := by
  rw [← sum_aritiesC_eq]
  let E : TcrSplit.Raw prims.PkSeed prims.AdrsKey prims.Y → Bool := fun r =>
    decide (∃ i : Fin 4, TcrSplit.winIn (thashList vp prims pkSeedDist)
      (fun xs => xs.length = arities vp i) r = true)
  have hsum := TcrSplit.prEvent_le_sum_restrict
    (fun (i : Fin 4) (xs : List prims.Y) => xs.length = arities vp i)
    (fun i => arityDefault prims (arities vp i)) (bTcrC pkSeedDist B) E
    (fun r hr => by simpa [E] using hr)
  refine le_trans ?_ hsum
  rw [raw_bTcrC hS B]
  unfold prTrue g2WithC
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

/-! ## The `G2'`-level bound with the final terms -/

variable [Fintype prims.Y]

/-- **Strong forgeries in `G2'`, final terms.**  As `g2SufC_le`, with the OpenPRE term bounded
by `DSPR + 3·TCR` (`forsOpenPre_le`) and the collision term split by arity
(`brC_coll_split`). -/
theorem g2SufC_le_final (hS : Structural vp prims) (B : CForger vp prims) :
    prTrue (g2WithC pkSeedDist B sufWin) ≤
      KeyedHash.ITSRAdvantage (bItsrC pkSeedDist B) +
        (SM_DT_DSPR_SourceFinalValidity.advantage (toDspr (bOpenPreC pkSeedDist B)) +
          3 * SM_DT_TCR_SourceFinalValidity.advantage (toTcr (bOpenPreC pkSeedDist B))) +
        tcrSplitSumC pkSeedDist B +
        ((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
          SM_DT_UD_Advantage (rUd pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B)) +
        SM_DT_PRE_Advantage (rPre pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B)) +
        SM_DT_TCR_Advantage (rTcr pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B)) := by
  have hwin : ∀ pkSeed tbl z, sufWin pkSeed tbl z = true →
      evItsr pkSeed tbl z = true ∨ evOpen pkSeed tbl z = true ∨
        evColl pkSeed tbl z = true ∨ evWots pkSeed tbl z = true := fun pkSeed tbl z h =>
    (sufWin_cases pkSeed tbl z h).elim (freshWin_cases hS pkSeed tbl z)
      (sameWin_cases hS pkSeed tbl z)
  have h1 := g2WithC_le_add (pkSeedDist := pkSeedDist) B sufWin evItsr
    (fun pkSeed tbl z => evOpen pkSeed tbl z || (evColl pkSeed tbl z || evWots pkSeed tbl z))
    (fun pkSeed tbl z h => by
      rcases hwin pkSeed tbl z h with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (by rw [h]; rfl)
      · exact Or.inr (by rw [h]; simp)
      · exact Or.inr (by rw [h]; simp))
  have h2 := g2WithC_le_add (pkSeedDist := pkSeedDist) B
    (fun pkSeed tbl z => evOpen pkSeed tbl z || (evColl pkSeed tbl z || evWots pkSeed tbl z))
    evOpen (fun pkSeed tbl z => evColl pkSeed tbl z || evWots pkSeed tbl z)
    (fun pkSeed tbl z h => by simpa [Bool.or_eq_true] using h)
  have h3 := g2WithC_le_add (pkSeedDist := pkSeedDist) B
    (fun pkSeed tbl z => evColl pkSeed tbl z || evWots pkSeed tbl z) evColl evWots
    (fun pkSeed tbl z h => by simpa [Bool.or_eq_true] using h)
  have hud := stepWotsUD hS pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B)
  have hfin := stepWotsFinal hS pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B)
  unfold StepWotsUD at hud
  unfold StepWotsFinal at hfin
  have hw := (br_wotsC hS B).trans (hud.trans (add_le_add_left hfin _))
  have ho := (br_openC hS B).trans (forsOpenPre_le (bOpenPreC pkSeedDist B))
  calc prTrue (g2WithC pkSeedDist B sufWin)
      ≤ prTrue (g2WithC pkSeedDist B evItsr) + (prTrue (g2WithC pkSeedDist B evOpen) +
          (prTrue (g2WithC pkSeedDist B evColl) + prTrue (g2WithC pkSeedDist B evWots))) :=
        h1.trans (add_le_add_right (h2.trans (add_le_add_right h3 _)) _)
    _ ≤ KeyedHash.ITSRAdvantage (bItsrC pkSeedDist B) +
          ((SM_DT_DSPR_SourceFinalValidity.advantage (toDspr (bOpenPreC pkSeedDist B)) +
            3 * SM_DT_TCR_SourceFinalValidity.advantage (toTcr (bOpenPreC pkSeedDist B))) +
          (tcrSplitSumC pkSeedDist B +
          (SM_DT_PRE_Advantage (rPre pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B)) +
              SM_DT_TCR_Advantage (rTcr pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B)) +
            ((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUd pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B))))) :=
        add_le_add (br_itsrC B) (add_le_add ho (add_le_add (brC_coll_split hS B) hw))
    _ = _ := by ring

/-! ## The split bound -/

variable (pkSeedDist) in
/-- `boundFinalSplit` at the adversaries built from a chosen-`addrnd` forger. -/
noncomputable abbrev boundFinalSplitC (B : CForger vp prims) : ℝ≥0∞ :=
  boundFinalSplit pkSeedDist (bPrfCC pkSeedDist B) (bPrfMsgC pkSeedDist B) (bItsrC pkSeedDist B)
    (toDspr (bOpenPreC pkSeedDist B)) (toTcr (bOpenPreC pkSeedDist B))
    (bTcrArC pkSeedDist 1 B) (bTcrArC pkSeedDist 2 B) (bTcrArC pkSeedDist vp.params.len B)
    (bTcrArC pkSeedDist vp.params.k B)
    (rUd pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B))
    (rPre pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B))
    (rTcr pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B))

/-- **SUF-CMA with caller-chosen `opt_rand`, per-function TCR terms.**  For every forger `B`
that picks `addrnd` on each signing query:

`Adv^{SUF-CMA,chosen}(B) ≤ Adv^{PRF}_{PRF on SkAdrs}(bPrfCC B) + Adv^{PRF}_{PRF_msg}(bPrfMsgC B)
   + Adv^{ITSR}_{H_msg}(bItsrC B)
   + Adv^{SM-DSPR}_{F}(toDspr (bOpenPreC B)) + 3·Adv^{SM-TCR}_{F}(toTcr (bOpenPreC B))
   + Adv^{SM-TCR}_{F}(bTcrArC 1 B) + Adv^{SM-TCR}_{H}(bTcrArC 2 B)
   + Adv^{SM-TCR}_{T_len}(bTcrArC len B) + Adv^{SM-TCR}_{T_k}(bTcrArC k B)
   + (w-2)·Adv^{SM-UD}_{F}(rUd (bWotsC B)) + Adv^{SM-PRE}_{F}(rPre (bWotsC B))
   + Adv^{SM-TCR}_{F}(rTcr (bWotsC B))`

(`boundFinalSplit`, the right-hand side of `slhdsa_suf_cma_final_split`). -/
theorem slhdsa_suf_cma_chosenRand_final_split (hS : Structural vp prims) (B : CForger vp prims) :
    sufAdvC pkSeedDist B ≤ boundFinalSplitC pkSeedDist B := by
  have h1 := stepPRFC (pkSeedDist := pkSeedDist) hS B
  have h2 := stepPRFmsgC (pkSeedDist := pkSeedDist) B
  have h3 := g2SufC_le_final (pkSeedDist := pkSeedDist) hS B
  rw [← prfAdvantageC_bPrfCC hS.bounds B] at h1
  unfold sufAdvC
  refine h1.trans ?_
  refine (add_le_add (h2.trans (add_le_add h3 le_rfl)) le_rfl).trans (le_of_eq ?_)
  unfold boundFinalSplitC boundFinalSplit tcrSplitSumC
  ring

/-! ## Tight caps -/

attribute [local irreducible] arityTargets tcrTargets

/-- The `choose` phase of `bTcrArC n B` in its class game: one run of the `choose` phase of
`bTcrC B` (one eager table); the final state is `gState` of the honest calls. -/
theorem bTcrArC_choose_run (hS : Structural vp prims) (n : ℕ) (B : CForger vp prims)
    (pk : prims.PkSeed) :
    (simulateQ (SM_DT_TCR_oracles (thashArityProblem vp prims pkSeedDist n) pk)
        (bTcrArC pkSeedDist n B).choose).run ([], []) =
      (fun tbl => ((tbl, honestCalls tbl pk),
        TcrSplit.gState (fun xs => xs.length = n) (honestCalls tbl pk))) <$>
          sampleTable vp prims := by
  have h := restrict_choose_run (fun xs : List prims.Y => xs.length = n) (arityDefault prims n)
    (bTcrC pkSeedDist B) pk
  have h' := bTcrC_choose_run (pkSeedDist := pkSeedDist) hS B pk
  unfold bTcrArC thashArityProblem
  refine h.trans ?_
  refine (congrArg (· >>= _) h').trans ?_
  rw [map_eq_bind_pure_comp, map_eq_bind_pure_comp]
  refine (bind_assoc _ _ _).trans ?_
  refine bind_congr fun tbl => ?_
  exact pure_bind _ _

set_option linter.constructorNameAsVariable false in
/-- `bTcrArC n B` registers exactly `arityTargets vp n` targets in every run. -/
theorem bTcrArC_targets_eq (hS : Structural vp prims) (n : ℕ) (B : CForger vp prims)
    (pk : prims.PkSeed) :
    ∀ z ∈ support ((simulateQ (SM_DT_TCR_oracles (thashArityProblem vp prims pkSeedDist n) pk)
        (bTcrArC pkSeedDist n B).choose).run ([], [])), z.2.1.length = arityTargets vp n := by
  intro z hz
  rw [bTcrArC_choose_run hS n B pk] at hz
  obtain ⟨tbl, rfl⟩ := exists_of_mem_support_map _ _ z hz
  exact (bTcrArS_targets hS n tbl pk).1

variable (pkSeedDist) in
/-- **The arity-`n` chosen-`addrnd` adversary against the tight-cap game**: `bTcrArC n B`
re-typed (same `choose`, same `forge`). -/
noncomputable def bTcrArCT (n : ℕ) (B : CForger vp prims) :
    SM_DT_TCR_Adversary (thashArityProblemT vp prims pkSeedDist n) :=
  TightCaps.retype (prob := thashArityProblem vp prims pkSeedDist n) (arityTargets vp n)
    (bTcrArC pkSeedDist n B)

/-- **Equal advantages in the tight-cap and loose-cap class games.** -/
theorem bTcrArCT_advantage_eq (hS : Structural vp prims) (n : ℕ) (B : CForger vp prims) :
    SM_DT_TCR_Advantage (bTcrArCT pkSeedDist n B) =
      SM_DT_TCR_Advantage (bTcrArC pkSeedDist n B) :=
  TightCaps.advantage_retype_eq (arityTargets vp n) (arityTargets_le_tcrTargets vp n)
    (bTcrArC pkSeedDist n B) fun pk z hz => (bTcrArC_targets_eq hS n B pk z hz).le

variable (pkSeedDist) in
/-- **The final bound at a chosen-`addrnd` forger**: `boundFinalTight` (the right-hand side of
the final theorems of `Reduction/HeadlineFinal.lean`) at the adversaries built from `B`. -/
noncomputable abbrev boundFinalC (B : CForger vp prims) : ℝ≥0∞ :=
  boundFinalTight pkSeedDist (bPrfCC pkSeedDist B) (bPrfMsgC pkSeedDist B) (bItsrC pkSeedDist B)
    (toDspr (bOpenPreC pkSeedDist B)) (toTcr (bOpenPreC pkSeedDist B))
    (bTcrArCT pkSeedDist 1 B) (bTcrArCT pkSeedDist 2 B) (bTcrArCT pkSeedDist vp.params.len B)
    (bTcrArCT pkSeedDist vp.params.k B)
    (rUd pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B))
    (rPre pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B))
    (rTcrT pkSeedDist (bWotsC (pkSeedDist := pkSeedDist) B))

/-- The tight bound equals the split bound at the chosen-`addrnd` adversaries. -/
theorem boundFinalC_eq (hS : Structural vp prims) (B : CForger vp prims) :
    boundFinalC pkSeedDist B = boundFinalSplitC pkSeedDist B := by
  unfold boundFinalC boundFinalSplitC boundFinalTight boundFinalSplit
  rw [bTcrArCT_advantage_eq hS 1 B, bTcrArCT_advantage_eq hS 2 B,
    bTcrArCT_advantage_eq hS vp.params.len B, bTcrArCT_advantage_eq hS vp.params.k B,
    rTcrT_advantage_eq hS (bWotsC (pkSeedDist := pkSeedDist) B)]

/-- **SUF-CMA with caller-chosen `opt_rand`, final form.**  For every forger `B` that picks
`addrnd` on each signing query, its advantage is at most `boundFinalTight` — the twelve
advantages of the final theorems, every SM game at its tight cap (class games `arityTargets vp
n`, chain game `#inst·len·(w−1)`) — at the adversaries built from `B`:

`Adv^{SUF-CMA,chosen}(B) ≤ Adv^{PRF}_{PRF on SkAdrs}(bPrfCC B) + Adv^{PRF}_{PRF_msg}(bPrfMsgC B)
   + Adv^{ITSR}_{H_msg}(bItsrC B)
   + Adv^{SM-DSPR}_{F}(toDspr (bOpenPreC B)) + 3·Adv^{SM-TCR}_{F}(toTcr (bOpenPreC B))
   + Σ_{n ∈ {1, 2, len, k}} Adv^{SM-TCR}_{Thash|n, cap arityTargets n}(bTcrArCT n B)
   + (w-2)·Adv^{SM-UD}_{F}(rUd (bWotsC B)) + Adv^{SM-PRE}_{F}(rPre (bWotsC B))
   + Adv^{SM-TCR}_{F, cap #inst·len·(w−1)}(rTcrT (bWotsC B))`. -/
theorem slhdsa_suf_cma_chosenRand_final (hS : Structural vp prims) (B : CForger vp prims) :
    sufAdvC pkSeedDist B ≤ boundFinalC pkSeedDist B :=
  (slhdsa_suf_cma_chosenRand_final_split hS B).trans (boundFinalC_eq hS B).ge

/-! ## External pure interface and byte strings -/

/-- **SUF-CMA of the external pure interface with caller-chosen `opt_rand`, final form** (typed
keys and signatures; queries `((M, ctx), addrnd)`). -/
theorem slhdsa_pure_suf_cma_chosenRand_final (hS : Structural vp prims) (B : EForgerC vp prims) :
    extSufAdvC pkSeedDist B ≤ boundFinalC pkSeedDist (toInternalC B) :=
  (ext_chosen_advantage_le B).trans (slhdsa_suf_cma_chosenRand_final hS _)

variable (codec pkSeedDist) in
/-- The final bound of the byte-level internal game, as one name for the Rust attachments. -/
noncomputable abbrev bytesBoundFinalC (B : BytesForgerC vp prims) : ℝ≥0∞ :=
  boundFinalC pkSeedDist (bytesToTypedC codec B)

variable (codec pkSeedDist) in
/-- The final bound of the byte-level external pure game, as one name for the Rust
attachments. -/
noncomputable abbrev pureBytesBoundFinalC (B : PureBytesForgerC vp prims) : ℝ≥0∞ :=
  boundFinalC pkSeedDist (toInternalC (pureBytesToTypedC codec B))

/-- **SUF-CMA on byte strings with caller-chosen `opt_rand`, final form (internal: `byteSign`
/ `byteVerify`).** -/
theorem slhdsa_bytes_suf_cma_chosenRand_final (hS : Structural vp prims)
    (B : BytesForgerC vp prims) :
    bytesSufAdvC codec pkSeedDist B ≤ bytesBoundFinalC codec pkSeedDist B :=
  (bytes_chosen_advantage_le B).trans (slhdsa_suf_cma_chosenRand_final hS _)

/-- **SUF-CMA on byte strings with caller-chosen `opt_rand`, final form (external pure:
`byteSignPure` / `byteVerifyPure`).** -/
theorem slhdsa_pure_bytes_suf_cma_chosenRand_final (hS : Structural vp prims)
    (B : PureBytesForgerC vp prims) :
    pureBytesSufAdvC codec pkSeedDist B ≤ pureBytesBoundFinalC codec pkSeedDist B :=
  ((pure_bytes_chosen_advantage_le B).trans (ext_chosen_advantage_le _)).trans
    (slhdsa_suf_cma_chosenRand_final hS _)

/-! ## The standard game as a special case -/

/-- **The standard SUF-CMA game through the chosen-`addrnd` final theorem**: for a strong forger
`S` against `realAlg vp prims optRand pkSeedDist`, the twelve final terms at the adversaries
built from `embedC optRand S` (equal advantages, `strongAdvantage_eq_embedC`). -/
theorem slhdsa_suf_cma_final_via_chosenRand (hS : Structural vp prims)
    (optRand : PublicKeyCore prims.core → ProbComp prims.Y)
    (S : SignatureAlg.StrongUnforgeableAdversary (realAlg vp prims optRand pkSeedDist)) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp S ≤
      boundFinalC pkSeedDist (embedC optRand S) :=
  (strongAdvantage_eq_embedC optRand S).le.trans (slhdsa_suf_cma_chosenRand_final hS _)

/-! ## SLH-DSA-SHA2-128s -/

/-- **SUF-CMA of SLH-DSA-SHA2-128s on byte strings with caller-chosen `opt_rand`, final form
(internal).**  No hypothesis. -/
theorem slhdsa_sha2_128s_bytes_suf_cma_chosenRand_final (pkSeedDist : ProbComp Link.prims.PkSeed)
    (B : BytesForgerC Link.vp Link.prims) :
    bytesSufAdvC codec128s pkSeedDist B ≤ bytesBoundFinalC codec128s pkSeedDist B :=
  slhdsa_bytes_suf_cma_chosenRand_final structural_128s B

/-- **SUF-CMA of the external pure interface of SLH-DSA-SHA2-128s on byte strings with
caller-chosen `opt_rand`, final form.**  No hypothesis. -/
theorem slhdsa_sha2_128s_pure_bytes_suf_cma_chosenRand_final
    (pkSeedDist : ProbComp Link.prims.PkSeed) (B : PureBytesForgerC Link.vp Link.prims) :
    pureBytesSufAdvC codec128s pkSeedDist B ≤ pureBytesBoundFinalC codec128s pkSeedDist B :=
  slhdsa_pure_bytes_suf_cma_chosenRand_final structural_128s B

end ChosenRand

end Reduction
