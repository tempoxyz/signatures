import Reduction.MultiUserOpen
import Reduction.MultiUserWotsEmbed

/-!
# The tight multi-user SUF-CMA bound

For `n` users, the multi-user strong-unforgeability advantage of SLH-DSA is bounded by the
single-user bound's terms, each as one `n`-instance advantage (`status/MU-TIGHT.md`):

```
Adv_MU(A) ≤ Adv^{n-PRF}(bMU) + Adv^{n-PRF_msg}(bMsgMU)
          + Adv^ITSR(bItsrMU) + seedColl n
          + Adv^{n-OpenPRE}(bOpenPreMU) + Adv^{n-TCR}(bTcrMU)
          + (w − 2) · Adv^{n-UD}(rUdMU) + Adv^{n-PRE}(rPreMU) + Adv^{n-TCR_F}(rTcrMU)
```

No term carries a factor `n`. `MultiUser.lean` gives instead `n ×` the single-user bound, by
guessing the forged user.

The proof composes the pieces:

* `mu_prf_hops`: the two PRF hops, from the real game to `g2MU`;
* `g2MU_le_events`: `g2MU` is covered by the four single-user events at the forged user;
* one branch per event: `itsr_mu`, `open_mu`, `coll_mu`, `wotsBranch_mu`.

`n` is nonzero (`NeZero n`): the WOTS terms are advantages against `n`-instance problems, which
need at least one instance. With no users, the forger has no key to forge under.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal TweakableHash
open TweakableHash.SM_DT_OpenPRE_SourceFinalValidity

namespace Reduction

namespace MultiUser

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
  [Inhabited prims.PkSeed]
variable {optRand : PublicKeyCore prims.core → ProbComp prims.Y}
  {pkSeedDist : ProbComp prims.PkSeed}

/-- `G2` for `n` users is bounded by the four branches' assumption terms. -/
theorem g2MU_le_tight (hS : Structural vp prims) (n : ℕ) [NeZero n]
    (A : MUForger vp prims optRand pkSeedDist n) :
    𝒟[g2MU n A] {true} ≤
      (KeyedHash.ITSRAdvantage (bItsrMU n A) + seedColl pkSeedDist n) +
        advantage (bOpenPreMU n A) + SM_DT_TCR_Advantage (bTcrMU (pkSeedDist := pkSeedDist) n A) +
        (((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
            SM_DT_UD_Advantage (rUdMU prims n pkSeedDist (bWotsMU A)) +
          (SM_DT_PRE_Advantage (rPreMU prims n pkSeedDist (bWotsMU A)) +
            SM_DT_TCR_Advantage (rTcrMU prims n pkSeedDist (bWotsMU A)))) :=
  (g2MU_le_events hS n A).trans <|
    add_le_add (add_le_add (add_le_add (itsr_mu n A) (open_mu n hS A)) (coll_mu n hS A))
      (wotsBranch_mu hS A)

/-- **The tight multi-user SUF-CMA bound.** -/
theorem suf_mu_tight (hS : Structural vp prims) (n : ℕ) [NeZero n]
    (A : MUForger vp prims optRand pkSeedDist n) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp A ≤
      (listPrf (skPrf vp prims) n).prfAdvantage (bMU n A) +
        (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n A) +
        ((KeyedHash.ITSRAdvantage (bItsrMU n A) + seedColl pkSeedDist n) +
          advantage (bOpenPreMU n A) +
          SM_DT_TCR_Advantage (bTcrMU (pkSeedDist := pkSeedDist) n A) +
          (((vp.params.w - 2 : ℕ) : ℝ≥0∞) *
              SM_DT_UD_Advantage (rUdMU prims n pkSeedDist (bWotsMU A)) +
            (SM_DT_PRE_Advantage (rPreMU prims n pkSeedDist (bWotsMU A)) +
              SM_DT_TCR_Advantage (rTcrMU prims n pkSeedDist (bWotsMU A))))) := by
  refine (mu_prf_hops hS n A).trans ?_
  calc 𝒟[g2MU n A] {true} + (listPrf (skPrf vp prims) n).prfAdvantage (bMU n A) +
        (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n A)
      = (listPrf (skPrf vp prims) n).prfAdvantage (bMU n A) +
          (listPrf (msgPrf vp prims) n).prfAdvantage (bMsgMU n A) + 𝒟[g2MU n A] {true} := by
        ring
    _ ≤ _ := add_le_add le_rfl (g2MU_le_tight hS n A)

/-! ## Resources

Each `n`-instance problem allows `n` times the targets of its single-user problem
(`Resources.lean` gives the single-user counts in closed form). -/

section Resources

set_option linter.unusedSectionVars false

variable (vp prims pkSeedDist)

theorem tcrMU_numTargets (n : ℕ) : (tcrMU vp prims pkSeedDist n).numTargets = n * tcrTargets vp :=
  rfl

theorem openPreMU_numTargets (n : ℕ) :
    (openPreMU vp prims pkSeedDist n).numTargets = n * openPreTargets vp := rfl

theorem udMU_numTargets (n : ℕ) :
    (udN (wotsUdProblem vp prims pkSeedDist) n).numTargets = n * wotsChainTargets vp := rfl

theorem preMU_numTargets (n : ℕ) :
    (preN (wotsPreProblem vp prims pkSeedDist) n).numTargets = n * wotsChainTargets vp := rfl

theorem tcrFMU_numTargets (n : ℕ) :
    (tcrN (wotsTcrProblem vp prims pkSeedDist) n).numTargets = n * wotsStepTargets vp := rfl

end Resources

end MultiUser

end Reduction

