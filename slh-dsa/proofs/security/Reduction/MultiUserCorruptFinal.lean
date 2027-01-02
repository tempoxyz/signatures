import Reduction.MultiUserCorrupt
import Reduction.TightCapsHeadline

/-!
# SLH-DSA against many users with adaptive corruptions

`slhdsa_suf_mu_corr`: for every forger against `n` users of SLH-DSA (FIPS 205 internal
algorithms) that may corrupt users adaptively, its advantage is at most the sum over `i < n` of
the tight single-user bound (`slhdsa_suf_cma_final_tight`) at the reduction `reduceC … i adv`,
which runs the forger once. No cryptographic hypothesis; `Structural` as in the single-user
theorem.
-/

open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal

namespace Reduction

set_option linter.unusedSectionVars false

variable {vp : ValidatedParams} {prims : Primitives vp.params}
variable [SampleableType prims.SkSeed] [SampleableType prims.SkPrf] [SampleableType prims.Y]
  [DecidableEq prims.Y] [DecidableEq prims.PkSeed] [DecidableEq prims.AdrsKey] [Inhabited prims.Y]
variable {optRand : PublicKeyCore prims.core → ProbComp prims.Y}
  {pkSeedDist : ProbComp prims.PkSeed}
variable [Fintype prims.Y]

/-- **Multi-user SUF-CMA of SLH-DSA with adaptive corruptions.** -/
theorem slhdsa_suf_mu_corr (hS : Structural vp prims) (n : ℕ)
    (fallback : GeneralScheme.SignatureCore vp prims.core)
    (adv : MultiUser.CorrAdversary (internalAlg vp prims optRand pkSeedDist) n) :
    MultiUser.corrAdvantage (internalAlg vp prims optRand pkSeedDist) n adv ≤
      ∑ i ∈ Finset.range n,
        betaSufFinalTight (MultiUser.reduceC _ n i fallback adv).toUnforgeableAdversary :=
  (MultiUser.mu_corr_suf_le_sum _ n fallback adv).trans
    (Finset.sum_le_sum fun i _ => slhdsa_suf_cma_final_tight' hS _)

end Reduction

#print axioms Reduction.slhdsa_suf_mu_corr
