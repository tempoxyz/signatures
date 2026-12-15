/-
Multi-user SUF-CMA security (basic `n`-user and adaptive-corruption `n`-user)
for ML-DSA signature schemes, built on VCVio's generic `MultiUser` layer.
-/

module

public import Reduction.Upstream.MultiUser.Basic
public import Reduction.Upstream.MultiUser.Corrupt

public section

namespace MldsaSecurity.Reduction

open OracleComp OracleSpec ENNReal SignatureAlg

/-- **`n`-user SUF-CMA reduction** for any `ProbComp`-modeled ML-DSA signature scheme:
multi-user SUF-CMA advantage is bounded by the sum of single-user advantages across all `n`
users. -/
theorem mldsa_multiuser_suf_le_sum {M PK SK S : Type}
    [DecidableEq M] [DecidableEq S]
    [SelectableType PK] [SelectableType SK] [SelectableType S]
    (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (fallback : S)
    (adv : StrongUnforgeableAdversary (MultiUser.muAlg alg n)) :
    strongUnforgeableAdvantage ProbCompRuntime.default adv ≤
      ∑ i : Fin n, strongUnforgeableAdvantage ProbCompRuntime.default
        (MultiUser.reduce alg n i.val fallback adv) :=
  MultiUser.mu_suf_le_sum alg n fallback adv

/-- **`n`-user adaptive-corruption SUF-CMA reduction** for any `ProbComp`-modeled ML-DSA
signature scheme: multi-user advantage with adaptive secret-key corruptions is bounded by
the sum of single-user advantages across all `n` users. -/
theorem mldsa_multiuser_corrupt_suf_le_sum {M PK SK S : Type}
    [DecidableEq M] [DecidableEq S]
    [SelectableType PK] [SelectableType SK] [SelectableType S]
    (alg : SignatureAlg ProbComp M PK SK S) (n : ℕ) (fallback : S)
    (adv : MultiUser.CorrAdversary alg n) :
    MultiUser.corrAdvantage alg n adv ≤
      ∑ i : Fin n, strongUnforgeableAdvantage ProbCompRuntime.default
        (MultiUser.reduceC alg n i.val fallback adv) :=
  MultiUser.mu_corr_suf_le_sum alg n fallback adv

end MldsaSecurity.Reduction
