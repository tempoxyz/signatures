import MLink.Security
import MReduction.Headline
import MReduction.Resources
import MReduction.Shake

/-!
# Headline statements, written out

Each `example` below restates a headline theorem in full, in the namespace and with the `open`s of
its source file, and is proved by `solve_by_elim only [theorem, *]`. If a headline's statement
weakens (a new hypothesis, a larger bound, a different scheme), its fixture stops building; the
change then has to appear here too.
-/

/-! `MLink.security_sha2` -/

section
namespace MLink
open SLHDSA SLHDSA.Concrete SLHDSA.Security OracleComp OracleSpec SignatureAlg
open scoped ENNReal
variable (S : Sha2Set)
example (e : S.prims.SkSeed ≃ S.prims.Y)
    (optRand : PublicKeyCore S.prims.core → ProbComp S.prims.Y)
    (pkSeedDist : ProbComp S.prims.PkSeed)
    (adv : StrongUnforgeableAdversary (romScheme (vp := S.vp) S.prims.core e optRand pkSeedDist))
    {qh qs : ℕ} (hadv : adv.RomQueryBound qh qs) :
    strongUnforgeableAdvantage (ProbCompRuntime.rom (hashSpec S.prims.core)) adv ≤
      securityBound S.vp.params (256 ^ S.vp.params.n) 2 1 qh qs := by
  solve_by_elim only [MLink.security_sha2, *]
end MLink
end

/-! `MReduction.slhdsa_sha2_bytes_suf_cma_final` -/

section
open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal
namespace MReduction
open MLink Reduction TweakableHash
example (S : Sha2Set)
    (optRand : PublicKeyCore S.prims.core → ProbComp S.prims.Y)
    (pkSeedDist : ProbComp S.prims.PkSeed)
    (F : BytesStrongForger S.vp S.prims (codec S) optRand pkSeedDist) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp F ≤
      betaSufFinalMemo (bytesToTypedS F).toUnforgeableAdversary := by
  solve_by_elim only [MReduction.slhdsa_sha2_bytes_suf_cma_final, *]
end MReduction
end

/-! `MReduction.final_resources_final_sha2` -/

section
open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal
namespace MReduction
open MLink Reduction TweakableHash
example (S : Sha2Set)
    (optRand : PublicKeyCore S.prims.core → ProbComp S.prims.Y)
    (pkSeedDist : ProbComp S.prims.PkSeed)
    (A : Forger S.vp S.prims optRand pkSeedDist) (qs : ℕ)
    (hA : ∀ pk, IsQueryBoundP (A.main pk) (fun i => i.isRight = true) qs) :
    FinalResourcesFinal A qs (Resources2.directCounts S.vp qs)
      (Lazy.keygenHashes S.vp + qs * Lazy.signHashes S.vp +
        (1 + Resources2.verifyHashes S.vp * 2)) := by
  solve_by_elim only [MReduction.final_resources_final_sha2, *]
end MReduction
end

/-! `ShakeSecurity.slhdsa_shake_bytes_suf_cma_final` -/

section
namespace ShakeSecurity
open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal MLink Reduction TweakableHash
example (S : Sha2Set)
    (optRand : PublicKeyCore (prims S).core → ProbComp (prims S).Y)
    (pkSeedDist : ProbComp (prims S).PkSeed)
    (F : BytesStrongForger S.vp (prims S) (wireCodec S.vp.params) optRand pkSeedDist) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp F ≤
      betaSufFinalMemo (bytesToTypedS F).toUnforgeableAdversary := by
  solve_by_elim only [ShakeSecurity.slhdsa_shake_bytes_suf_cma_final, *]
end ShakeSecurity
end

/-! `ShakeSecurity.slhdsa_shake_pure_bytes_suf_cma_final` -/

section
namespace ShakeSecurity
open OracleComp OracleSpec SLHDSA SLHDSA.Security ENNReal MLink Reduction TweakableHash
example (S : Sha2Set)
    (optRand : PublicKeyCore (prims S).core → ProbComp (prims S).Y)
    (pkSeedDist : ProbComp (prims S).PkSeed)
    (F : PureBytesStrongForger S.vp (prims S) (wireCodec S.vp.params) optRand pkSeedDist) :
    SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp F ≤
      betaSufFinalMemo (toInternal (pureBytesToTyped F.toUnforgeableAdversary)) := by
  solve_by_elim only [ShakeSecurity.slhdsa_shake_pure_bytes_suf_cma_final, *]
end ShakeSecurity
end
