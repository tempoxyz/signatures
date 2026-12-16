import Reduction.SufChosenRandSparse
import Reduction.Linear

/-!
# Caller-chosen `opt_rand`: linear form and EUF-CMA

Two companions of `slhdsa_suf_cma_chosenRand_final_lazy` (`Reduction/SufChosenRandSparse.lean`),
for a forger that chooses `opt_rand` on every signing query.

**Linear form** (as `Reduction/Linear.lean` for the standard theorems): every distinguishing
advantage of `boundFinalLC B` is replaced by the signed pair of probabilities it is the
difference of, additively in `ℝ≥0∞`:

`Adv^{SUF,chosen}(B) + linearIdealSide (bPrfCC B) (bPrfMsgCL B) (toDspr (bOpenPreSC B))
     (rUd (bWotsSC B))
   ≤ linearRealSide (bPrfCC B) (bPrfMsgCL B) (bItsrCL B) (toDspr …) (toTcr …) (bTcrArMC n B)…
     (rUd (bWotsSC B)) (rPre (bWotsSC B)) (rTcrT (bWotsSC B))`
(`slhdsa_suf_cma_chosenRand_final_linear`).  The two PRF hops are equalities of probabilities
(`prfRealPr_bPrfCC`, `prfIdealPr_bPrfCC`, `msgRealPr_bPrfMsgCL`, `msgIdealPr_bPrfMsgCL`), the UD
hybrid is the exact telescoping identity `wotsUD_telescope`, and the FORS DSPR step is
`forsOpenPre_add_spprob_le`.  `boundFinalTight_of_linear` turns it back into the absolute form
(`slhdsa_suf_cma_chosenRand_final_of_linear`).

**EUF-CMA.**  `eufAdvC B`: the same experiment as `sufAdvC B`, except that the forger wins only
with a message `M*` it never submitted (with any `addrnd`).  Such a forgery is also a strong
forgery, so `eufAdvC B ≤ sufAdvC B` (`eufAdvC_le_sufAdvC`), and the final bound and its linear
form hold for `eufAdvC` at the same adversaries (`slhdsa_euf_cma_chosenRand_final_lazy`,
`slhdsa_euf_cma_chosenRand_final_linear`).  Unlike the standard EUF theorem, the two PRF
distinguishers are those of the SUF theorem (they output the strong-forgery bit); no separate
EUF-bit distinguishers are defined.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal

namespace Reduction

namespace ChosenRand

open TweakableHash

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
variable {pkSeedDist : ProbComp prims.PkSeed} [Fintype prims.Y]

attribute [local irreducible] arityTargets tcrTargets

/-! ## The two PRF hops as equalities -/

/-- `PRF` hop, real world: `Pr[prfReal(bPrfCC B)] = Adv^{SUF,chosen}(B)`. -/
theorem prfRealPr_bPrfCC (hS : Structural vp prims) (B : CForger vp prims) :
    prfRealPr (bPrfCC pkSeedDist B) = sufAdvC pkSeedDist B :=
  (congrArg (fun g => 𝒟[g] {true})
    (prfRealExperimentC_eq_of pkSeedDist (bRestC B) (queriesIn_bRestC_skDom hS.bounds B))).trans
    (prfReal_bPrfC B)

/-- `PRF` hop, ideal world: `Pr[prfIdeal(bPrfCC B)] = Pr[G1']`. -/
theorem prfIdealPr_bPrfCC (hS : Structural vp prims) (B : CForger vp prims) :
    prfIdealPr (bPrfCC pkSeedDist B) = prTrue (tableExpC pkSeedDist B) :=
  (congrArg (· {true}) (evalDist_prfIdealExperimentC_eq_of pkSeedDist (bRestC B)
    (queriesIn_bRestC_skDom hS.bounds B))).trans (prfIdeal_bPrfC hS B)

/-- `PRF_msg` hop, real world: `Pr[prfReal_msg(bPrfMsgCL B)] = Pr[G1']`. -/
theorem msgRealPr_bPrfMsgCL (B : CForger vp prims) :
    msgRealPr (bPrfMsgCL pkSeedDist B) = prTrue (tableExpC pkSeedDist B) :=
  (congrArg (· {true}) (evalDist_prfReal_bPrfMsgCL B)).trans (prfReal_bPrfMsgC B)

/-- `PRF_msg` hop, ideal world: `Pr[prfIdeal_msg(bPrfMsgCL B)] = Pr[G2']`. -/
theorem msgIdealPr_bPrfMsgCL (B : CForger vp prims) :
    msgIdealPr (bPrfMsgCL pkSeedDist B) = prTrue (g2WithC pkSeedDist B sufWin) :=
  (congrArg (· {true}) (evalDist_prfIdeal_bPrfMsgCL B)).trans (prfIdeal_bPrfMsgC B)

/-! ## `G2'`, union bound over the branches -/

/-- `Pr[G2']` is at most the four branch terms (ITSR, FORS OpenPRE, the four class collisions,
`Hyb₀` of the WOTS game), at the table-free adversaries. -/
theorem g2C_le_branches (hS : Structural vp prims) (B : CForger vp prims) :
    prTrue (g2WithC pkSeedDist B sufWin) ≤
      KeyedHash.ITSRAdvantage (bItsrCL pkSeedDist B) +
        SM_DT_OpenPRE_SourceFinalValidity.advantage (bOpenPreSC pkSeedDist B) +
        tcrSplitSumSC pkSeedDist B +
        prTrue (WotsGame.hyb pkSeedDist (wotsInsts vp) 0 (bWotsSC pkSeedDist B)) := by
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
  calc prTrue (g2WithCS pkSeedDist B sufWin)
      ≤ prTrue (g2WithCS pkSeedDist B evItsr) + (prTrue (g2WithCS pkSeedDist B evOpen) +
          (prTrue (g2WithCS pkSeedDist B evColl) + prTrue (g2WithCS pkSeedDist B evWots))) :=
        h1.trans (add_le_add_right (h2.trans (add_le_add_right h3 _)) _)
    _ ≤ KeyedHash.ITSRAdvantage (bItsrCL pkSeedDist B) +
          (SM_DT_OpenPRE_SourceFinalValidity.advantage (bOpenPreSC pkSeedDist B) +
          (tcrSplitSumSC pkSeedDist B +
            prTrue (WotsGame.hyb pkSeedDist (wotsInsts vp) 0 (bWotsSC pkSeedDist B)))) :=
        add_le_add (brCS_itsr hS B) (add_le_add (brCS_open hS B)
          (add_le_add (brCS_coll_split hS B) (brCS_wots hS B)))
    _ = _ := by ring

/-! ## Linear form -/

private theorem linear_tailC {G i o x h0 hn p t8 n I R S D T : ℝ≥0∞}
    (hG : G ≤ i + o + x + h0) (htel : h0 + n * I = n * R + hn) (hfin : hn ≤ p + t8)
    (hO : o + S ≤ D + 3 * T) :
    G + S + n * I ≤ i + (D + 3 * T) + x + n * R + p + t8 :=
  calc G + S + n * I ≤ (i + o + x + h0) + S + n * I := by gcongr
    _ = i + (o + S) + x + (h0 + n * I) := by ring
    _ ≤ i + (D + 3 * T) + x + (n * R + (p + t8)) := by rw [htel]; gcongr
    _ = _ := by ring

private theorem linear_headC {adv r1 i1 r2 i2 G S nI rest : ℝ≥0∞}
    (h0 : adv = r1) (h1 : i1 = r2) (h2 : i2 = G) (ht : G + S + nI ≤ rest) :
    adv + (i1 + i2 + S + nI) ≤ r1 + r2 + rest := by
  subst h0 h1 h2
  calc adv + (i1 + i2 + S + nI) = adv + i1 + (i2 + S + nI) := by ring
    _ ≤ adv + i1 + rest := by gcongr

/-- **Everything after the two PRF hops, linear**, at the table-free chosen-`addrnd`
adversaries. -/
theorem g2C_tail_linear (hS : Structural vp prims) (B : CForger vp prims) :
    prTrue (g2WithC pkSeedDist B sufWin) +
        SM_DT_DSPR_SourceFinalValidity.SPProbability (toDspr (bOpenPreSC pkSeedDist B)) +
        ((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
          SM_DT_UD_IdealSuccess (rUd pkSeedDist (bWotsSC pkSeedDist B)) ≤
      KeyedHash.ITSRAdvantage (bItsrCL pkSeedDist B) +
        (SM_DT_DSPR_SourceFinalValidity.Success (toDspr (bOpenPreSC pkSeedDist B)) +
          3 * SM_DT_TCR_SourceFinalValidity.advantage (toTcr (bOpenPreSC pkSeedDist B))) +
        (SM_DT_TCR_Advantage (bTcrArMC pkSeedDist 1 B) +
          SM_DT_TCR_Advantage (bTcrArMC pkSeedDist 2 B) +
          SM_DT_TCR_Advantage (bTcrArMC pkSeedDist vp.params.len B) +
          SM_DT_TCR_Advantage (bTcrArMC pkSeedDist vp.params.k B)) +
        ((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
          SM_DT_UD_RealSuccess (rUd pkSeedDist (bWotsSC pkSeedDist B)) +
        SM_DT_PRE_Advantage (rPre pkSeedDist (bWotsSC pkSeedDist B)) +
        SM_DT_TCR_Advantage (rTcrT pkSeedDist (bWotsSC pkSeedDist B)) := by
  have hG := g2C_le_branches (pkSeedDist := pkSeedDist) hS B
  have hfin := stepWotsFinal hS pkSeedDist (bWotsSC pkSeedDist B)
  unfold StepWotsFinal at hfin
  rw [bTcrArMC_advantage_eq_loose hS 1 B, bTcrArMC_advantage_eq_loose hS 2 B,
    bTcrArMC_advantage_eq_loose hS vp.params.len B, bTcrArMC_advantage_eq_loose hS vp.params.k B,
    rTcrT_advantage_eq hS (bWotsSC pkSeedDist B)]
  unfold tcrSplitSumSC at hG
  exact linear_tailC hG (wotsUD_telescope hS pkSeedDist (bWotsSC pkSeedDist B)) hfin
    (forsOpenPre_add_spprob_le (bOpenPreSC pkSeedDist B))

variable (pkSeedDist) in
/-- Left ("ideal") side of the linear chosen-`addrnd` bound. -/
noncomputable abbrev linIdealC (B : CForger vp prims) : ℝ≥0∞ :=
  linearIdealSide (bPrfCC pkSeedDist B) (bPrfMsgCL pkSeedDist B)
    (toDspr (bOpenPreSC pkSeedDist B)) (rUd pkSeedDist (bWotsSC pkSeedDist B))

variable (pkSeedDist) in
/-- Right ("real") side of the linear chosen-`addrnd` bound. -/
noncomputable abbrev linRealC (B : CForger vp prims) : ℝ≥0∞ :=
  linearRealSide pkSeedDist (bPrfCC pkSeedDist B) (bPrfMsgCL pkSeedDist B)
    (bItsrCL pkSeedDist B)
    (toDspr (bOpenPreSC pkSeedDist B)) (toTcr (bOpenPreSC pkSeedDist B))
    (bTcrArMC pkSeedDist 1 B) (bTcrArMC pkSeedDist 2 B) (bTcrArMC pkSeedDist vp.params.len B)
    (bTcrArMC pkSeedDist vp.params.k B)
    (rUd pkSeedDist (bWotsSC pkSeedDist B)) (rPre pkSeedDist (bWotsSC pkSeedDist B))
    (rTcrT pkSeedDist (bWotsSC pkSeedDist B))

/-- **SUF-CMA with caller-chosen `opt_rand`, linear form**, at the table-free adversaries:

`Adv^{SUF,chosen}(B) + Pr[prfIdeal(bPrfCC B)] + Pr[prfIdeal_msg(bPrfMsgCL B)]
     + Pr[SPprob(toDspr (bOpenPreSC B))] + (w−2)·Pr[UD ideal(rUd (bWotsSC B))]
   ≤ Pr[prfReal(bPrfCC B)] + Pr[prfReal_msg(bPrfMsgCL B)] + Adv^{ITSR}(bItsrCL B)
     + (Pr[DSPR(toDspr (bOpenPreSC B))] + 3·Adv^{TCR}_F(toTcr (bOpenPreSC B)))
     + Σ_{n ∈ {1,2,len,k}} Adv^{TCR}_{Thash|n}(bTcrArMC n B)
     + (w−2)·Pr[UD real(rUd (bWotsSC B))] + Adv^{PRE}_F(rPre (bWotsSC B))
     + Adv^{TCR}_F(rTcrT (bWotsSC B))`. -/
theorem slhdsa_suf_cma_chosenRand_final_linear (hS : Structural vp prims) (B : CForger vp prims) :
    sufAdvC pkSeedDist B + linIdealC pkSeedDist B ≤ linRealC pkSeedDist B := by
  have ht := g2C_tail_linear (pkSeedDist := pkSeedDist) hS B
  have h0 := (prfRealPr_bPrfCC (pkSeedDist := pkSeedDist) hS B).symm
  have h1 : prfIdealPr (bPrfCC pkSeedDist B) = msgRealPr (bPrfMsgCL pkSeedDist B) :=
    (prfIdealPr_bPrfCC hS B).trans (msgRealPr_bPrfMsgCL B).symm
  have h2 := msgIdealPr_bPrfMsgCL (pkSeedDist := pkSeedDist) B
  unfold linIdealC linRealC linearIdealSide linearRealSide
  have := linear_headC h0 h1 h2 ht
  calc _ ≤ _ := this
    _ = _ := by ring

/-- The absolute-value final bound recovered from the linear form. -/
theorem slhdsa_suf_cma_chosenRand_final_of_linear (hS : Structural vp prims)
    (B : CForger vp prims) :
    sufAdvC pkSeedDist B ≤ boundFinalLC pkSeedDist B :=
  boundFinalTight_of_linear _ _ _ _ _ _ _ _ _ _ _ _
    (slhdsa_suf_cma_chosenRand_final_linear hS B)

/-! ## EUF-CMA with caller-chosen `opt_rand` -/

open scoped Classical in
/-- **The EUF winning check**: `σ*` verifies for `M*`, and `M*` was never submitted (with any
`addrnd`). -/
noncomputable def eufC (pk : PublicKeyCore prims.core)
    (f : List Byte × GeneralScheme.SignatureCore vp prims.core) (ret : RetLog vp prims) : Bool :=
  decide (f.1 ∉ ret.map Prod.fst) && GeneralScheme.verifyInternal vp prims f.1 f.2 pk

variable (pkSeedDist) in
/-- **The EUF-CMA experiment with caller-chosen `opt_rand`**: `realExpC` with the check `eufC`. -/
noncomputable def realExpEufC (B : CForger vp prims) : ProbComp Bool := do
  let pkSeed ← pkSeedDist
  let skSeed ← $ᵗ prims.SkSeed
  let skPrf ← $ᵗ prims.SkPrf
  let kp := GeneralScheme.keygenInternal vp prims skSeed skPrf pkSeed
  let z ← runRet B kp.1 fun q => pure (GeneralScheme.signInternal vp prims q.1 kp.2 q.2)
  return eufC kp.1 z.1 z.2

variable (pkSeedDist) in
/-- EUF-CMA advantage of a chosen-`addrnd` forger. -/
noncomputable def eufAdvC (B : CForger vp prims) : ℝ≥0∞ := prTrue (realExpEufC pkSeedDist B)

/-- An EUF forgery is a strong forgery. -/
theorem sufC_of_eufC (pk : PublicKeyCore prims.core)
    (f : List Byte × GeneralScheme.SignatureCore vp prims.core) (ret : RetLog vp prims)
    (h : eufC pk f ret = true) : sufC pk f ret = true := by
  classical
  unfold eufC at h
  unfold sufC
  rw [Bool.and_eq_true, decide_eq_true_iff] at h ⊢
  refine ⟨fun hm => h.1 (List.mem_map.2 ⟨f, hm, rfl⟩), h.2⟩

/-- `Adv^{EUF,chosen}(B) ≤ Adv^{SUF,chosen}(B)`. -/
theorem eufAdvC_le_sufAdvC (B : CForger vp prims) :
    eufAdvC pkSeedDist B ≤ sufAdvC pkSeedDist B := by
  unfold eufAdvC sufAdvC realExpEufC realExpC
  refine prTrue_bind_mono _ _ _ fun pkSeed _ => prTrue_bind_mono _ _ _ fun skSeed _ =>
    prTrue_bind_mono _ _ _ fun skPrf _ => ?_
  exact prTrue_bind_pure_mono _ _ _ fun z _ => sufC_of_eufC _ _ _

/-- **EUF-CMA with caller-chosen `opt_rand`, final form, table-free adversaries**: the bound of
`slhdsa_suf_cma_chosenRand_final_lazy` holds for every chosen-`addrnd` forger that must forge on
a message it never submitted. -/
theorem slhdsa_euf_cma_chosenRand_final_lazy (hS : Structural vp prims) (B : CForger vp prims) :
    eufAdvC pkSeedDist B ≤ boundFinalLC pkSeedDist B :=
  (eufAdvC_le_sufAdvC B).trans (slhdsa_suf_cma_chosenRand_final_lazy hS B)

/-- **EUF-CMA with caller-chosen `opt_rand`, linear form.** -/
theorem slhdsa_euf_cma_chosenRand_final_linear (hS : Structural vp prims) (B : CForger vp prims) :
    eufAdvC pkSeedDist B + linIdealC pkSeedDist B ≤ linRealC pkSeedDist B :=
  (add_le_add (eufAdvC_le_sufAdvC B) le_rfl).trans
    (slhdsa_suf_cma_chosenRand_final_linear hS B)

end ChosenRand

end Reduction

