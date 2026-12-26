import ME2E.Rom.Sha2_128s
import ME2E.Sha2_128s
import MIdeal.Sha2_128s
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

/-! `MIdeal.sha2_128s.rust_ideal_security_closed_tight8` -/

section
namespace MIdeal.sha2_128s
open Aeneas Aeneas.Std Result
open SLHDSA SLHDSA.Concrete SLHDSA.Security OracleComp OracleSpec SignatureAlg ENNReal
open slhdsa (bytes Room)
open MLink (Sha2Set)
open MReduction (codec)
open Reduction (byteKeygen byteSign byteVerify bytesAlg byteSignPure byteVerifyPure pureBytesAlg)
open ME2E (wire node)
open Ideal Ideal.Realize
example (oR : Bytes 16 → Bytes 16 → ProbComp (Bytes 16)) :
    ((∀ sk_seed sk_prf pk_seed : Array U8 16#usize,
        ∃ sk pk, slhdsa.sets.sha2_128s.slh_keygen_internal sk_seed sk_prf pk_seed = ok (sk, pk) ∧
          (wire pk.val, wire sk.val) =
            byteKeygen Sha2Set.s128s.vp Sha2Set.s128s.prims (codec Sha2Set.s128s) (node Sha2Set.s128s sk_seed) (node Sha2Set.s128s sk_prf) (node Sha2Set.s128s pk_seed)) ∧
      (∀ (m : Slice U8) (sk : Array U8 64#usize) (addrnd : Array U8 16#usize),
        Room m.length 152 →
        ∃ sig, slhdsa.sets.sha2_128s.slh_sign_internal m sk addrnd = ok sig ∧
          wire sig.val = byteSign Sha2Set.s128s.vp Sha2Set.s128s.prims (codec Sha2Set.s128s) (wire m.val) (wire sk.val) (node Sha2Set.s128s addrnd)) ∧
      (∀ (m sig : Slice U8) (pk : Array U8 32#usize), Room m.length 152 →
        slhdsa.sets.sha2_128s.slh_verify_internal m sig pk =
          ok (byteVerify Sha2Set.s128s.vp Sha2Set.s128s.prims (codec Sha2Set.s128s) (wire m.val) (wire sig.val) (wire pk.val)))) ∧
    (Reduction.bytesAlg Link.vp (primsG (liftC realCF)) (codecG realCF) (optRandU oR realCF)
        ($ᵗ (Bytes 16)) =
      Reduction.bytesAlg Sha2Set.s128s.vp Sha2Set.s128s.prims (codec Sha2Set.s128s)
        (fun pk => oR pk.pkSeed pk.pkRoot) ($ᵗ (Bytes 16))) ∧
    (∀ (S : ForgerI) (qf qs ℓ : ℕ),
      (∀ pk, IsQueryBoundP (S.main pk) (fun i => isPortQ (S := List SLHDSA.Byte) i = true) qf) →
      (∀ pk, IsQueryBoundP (S.main pk) (fun i => isSignQ (S := List SLHDSA.Byte) i = true) qs) →
      (∀ pk, IsQueryBoundP (S.main pk) (fun i => isLongQ (S := List SLHDSA.Byte) ℓ i = true) 0) →
      (∀ pk, ∀ z ∈ support (S.main pk), z.1.length ≤ ℓ) →
      (QcAll qf qs ℓ ≤ 2 ^ 126 →
        sufI S (optRandU oR) ($ᵗ (Bytes 16)) ≤
          epsItsrF qf (2 * qs) qf (Itsr.itsrQc qs) (Itsr.itsrLc ℓ) qs ℓ +
            ((QlinT8 qf qs ℓ : ℕ) : ℝ≥0∞) / 2 ^ 128 +
            (polyP8 (QcAll qf qs ℓ) (NAll qs) qs (ellB ℓ) : ℝ≥0∞) / 2 ^ 256 ∧
        eufI S (optRandU oR) ($ᵗ (Bytes 16)) ≤
          epsItsrF qf (2 * qs) qf (Itsr.itsrQc qs) (Itsr.itsrLc ℓ) qs ℓ +
            ((QlinT8 qf qs ℓ : ℕ) : ℝ≥0∞) / 2 ^ 128 +
            (polyP8 (QcAll qf qs ℓ) (NAll qs) qs (ellB ℓ) : ℝ≥0∞) / 2 ^ 256) ∧
      (qf ≤ 2 ^ 60 → qs ≤ 2 ^ 20 → ℓ ≤ 2 ^ 26 →
        sufI S (optRandU oR) ($ᵗ (Bytes 16)) ≤
            ((2 : ℝ≥0∞) ^ 77)⁻¹ + ((2 : ℝ≥0∞) ^ 132)⁻¹ + ((2 : ℝ≥0∞) ^ 63)⁻¹ ∧
          eufI S (optRandU oR) ($ᵗ (Bytes 16)) ≤
            ((2 : ℝ≥0∞) ^ 77)⁻¹ + ((2 : ℝ≥0∞) ^ 132)⁻¹ + ((2 : ℝ≥0∞) ^ 63)⁻¹) ∧
      (qf ≤ 2 ^ 64 → qs ≤ 2 ^ 40 → ℓ ≤ 2 ^ 26 →
        sufI S (optRandU oR) ($ᵗ (Bytes 16)) ≤
            ((2 : ℝ≥0∞) ^ 63)⁻¹ + ((2 : ℝ≥0∞) ^ 94)⁻¹ + ((2 : ℝ≥0∞) ^ 59)⁻¹ ∧
          eufI S (optRandU oR) ($ᵗ (Bytes 16)) ≤
            ((2 : ℝ≥0∞) ^ 63)⁻¹ + ((2 : ℝ≥0∞) ^ 94)⁻¹ + ((2 : ℝ≥0∞) ^ 59)⁻¹) ∧
      (qf ≤ 2 ^ 64 → qs ≤ 2 ^ 64 → ℓ ≤ 2 ^ 26 →
        sufI S (optRandU oR) ($ᵗ (Bytes 16)) ≤
            ((2 : ℝ≥0∞) ^ 45)⁻¹ + ((2 : ℝ≥0∞) ^ 46)⁻¹ + ((2 : ℝ≥0∞) ^ 39)⁻¹ ∧
          eufI S (optRandU oR) ($ᵗ (Bytes 16)) ≤
            ((2 : ℝ≥0∞) ^ 45)⁻¹ + ((2 : ℝ≥0∞) ^ 46)⁻¹ + ((2 : ℝ≥0∞) ^ 39)⁻¹)) := by
  solve_by_elim only [MIdeal.sha2_128s.rust_ideal_security_closed_tight8, *]
end MIdeal.sha2_128s
end

/-! `ME2E.sha2_128s.rust_security` -/

section
namespace ME2E.sha2_128s
open Aeneas Aeneas.Std Result
open SLHDSA SLHDSA.Concrete SLHDSA.Security OracleComp OracleSpec SignatureAlg ENNReal
open slhdsa (bytes Room)
open MLink (Sha2Set)
open MReduction (codec)
open Reduction (bPrfC bPrfWC sufCheck rUd rPre rTcrT toDspr toTcr toInternal bTcrArM
  byteKeygen byteSign byteVerify byteSignPure byteVerifyPure bytesAlg pureBytesAlg bytesToTyped
  bytesToTypedS pureBytesToTyped prfRealPr prfIdealPr msgRealPr msgIdealPr)
open Reduction.Lazy (bPrfMsgL bPrfMsgWL bItsrL bOpenPreS bWotsS)
open TweakableHash
example (optRand : PublicKeyCore Sha2Set.s128s.prims.core → ProbComp Sha2Set.s128s.prims.Y)
    (pkSeedDist : ProbComp Sha2Set.s128s.prims.PkSeed) :
    ((∀ sk_seed sk_prf pk_seed : Array U8 16#usize,
        ∃ sk pk, slhdsa.sets.sha2_128s.slh_keygen_internal sk_seed sk_prf pk_seed = ok (sk, pk) ∧
          (wire pk.val, wire sk.val) =
            byteKeygen Sha2Set.s128s.vp Sha2Set.s128s.prims (codec Sha2Set.s128s) (node Sha2Set.s128s sk_seed) (node Sha2Set.s128s sk_prf) (node Sha2Set.s128s pk_seed)) ∧
      (∀ (m : Slice U8) (sk : Array U8 64#usize) (addrnd : Array U8 16#usize),
        Room m.length 152 →
        ∃ sig, slhdsa.sets.sha2_128s.slh_sign_internal m sk addrnd = ok sig ∧
          wire sig.val = byteSign Sha2Set.s128s.vp Sha2Set.s128s.prims (codec Sha2Set.s128s) (wire m.val) (wire sk.val) (node Sha2Set.s128s addrnd)) ∧
      (∀ (m sig : Slice U8) (pk : Array U8 32#usize), Room m.length 152 →
        slhdsa.sets.sha2_128s.slh_verify_internal m sig pk =
          ok (byteVerify Sha2Set.s128s.vp Sha2Set.s128s.prims (codec Sha2Set.s128s) (wire m.val) (wire sig.val) (wire pk.val)))) ∧
    (∀ F : SignatureAlg.StrongUnforgeableAdversary
        (bytesAlg Sha2Set.s128s.vp Sha2Set.s128s.prims (codec Sha2Set.s128s) optRand pkSeedDist),
      SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp F ≤
        (Reduction.skPrfC Sha2Set.s128s.vp Sha2Set.s128s.prims).prfAdvantage (bPrfWC sufCheck (bytesToTypedS F).toUnforgeableAdversary) +
        (Reduction.msgPrf Sha2Set.s128s.vp Sha2Set.s128s.prims).prfAdvantage (bPrfMsgWL sufCheck (bytesToTypedS F).toUnforgeableAdversary) +
        KeyedHash.ITSRAdvantage (bItsrL (bytesToTypedS F).toUnforgeableAdversary) +
        (SM_DT_DSPR_SourceFinalValidity.advantage (toDspr (bOpenPreS (bytesToTypedS F).toUnforgeableAdversary)) +
          3 * SM_DT_TCR_SourceFinalValidity.advantage (toTcr (bOpenPreS (bytesToTypedS F).toUnforgeableAdversary))) +
        (SM_DT_TCR_Advantage (bTcrArM 1 (bytesToTypedS F).toUnforgeableAdversary) +
          SM_DT_TCR_Advantage (bTcrArM 2 (bytesToTypedS F).toUnforgeableAdversary) +
          SM_DT_TCR_Advantage (bTcrArM 35 (bytesToTypedS F).toUnforgeableAdversary) +
          SM_DT_TCR_Advantage (bTcrArM 14 (bytesToTypedS F).toUnforgeableAdversary)) +
        ((Sha2Set.s128s.vp.params.w - 2 : ℕ) : ℝ≥0∞) *
          SM_DT_UD_Advantage (rUd pkSeedDist (bWotsS (bytesToTypedS F).toUnforgeableAdversary)) +
        SM_DT_PRE_Advantage (rPre pkSeedDist (bWotsS (bytesToTypedS F).toUnforgeableAdversary)) +
        SM_DT_TCR_Advantage (rTcrT (vp := Sha2Set.s128s.vp) pkSeedDist (bWotsS (bytesToTypedS F).toUnforgeableAdversary))) ∧
    ∀ A : SignatureAlg.UnforgeableAdversary (bytesAlg Sha2Set.s128s.vp Sha2Set.s128s.prims (codec Sha2Set.s128s) optRand pkSeedDist),
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp A ≤
        (Reduction.skPrfC Sha2Set.s128s.vp Sha2Set.s128s.prims).prfAdvantage (bPrfC (bytesToTyped A)) +
        (Reduction.msgPrf Sha2Set.s128s.vp Sha2Set.s128s.prims).prfAdvantage (bPrfMsgL (bytesToTyped A)) +
        KeyedHash.ITSRAdvantage (bItsrL (bytesToTyped A)) +
        (SM_DT_DSPR_SourceFinalValidity.advantage (toDspr (bOpenPreS (bytesToTyped A))) +
          3 * SM_DT_TCR_SourceFinalValidity.advantage (toTcr (bOpenPreS (bytesToTyped A)))) +
        (SM_DT_TCR_Advantage (bTcrArM 1 (bytesToTyped A)) +
          SM_DT_TCR_Advantage (bTcrArM 2 (bytesToTyped A)) +
          SM_DT_TCR_Advantage (bTcrArM 35 (bytesToTyped A)) +
          SM_DT_TCR_Advantage (bTcrArM 14 (bytesToTyped A))) +
        ((Sha2Set.s128s.vp.params.w - 2 : ℕ) : ℝ≥0∞) *
          SM_DT_UD_Advantage (rUd pkSeedDist (bWotsS (bytesToTyped A))) +
        SM_DT_PRE_Advantage (rPre pkSeedDist (bWotsS (bytesToTyped A))) +
        SM_DT_TCR_Advantage (rTcrT (vp := Sha2Set.s128s.vp) pkSeedDist (bWotsS (bytesToTyped A))) := by
  solve_by_elim only [ME2E.sha2_128s.rust_security, *]
end ME2E.sha2_128s
end

/-! `ME2E.sha2_128s.rust_pure_security` -/

section
namespace ME2E.sha2_128s
open Aeneas Aeneas.Std Result
open SLHDSA SLHDSA.Concrete SLHDSA.Security OracleComp OracleSpec SignatureAlg ENNReal
open slhdsa (bytes Room)
open MLink (Sha2Set)
open MReduction (codec)
open Reduction (bPrfC bPrfWC sufCheck rUd rPre rTcrT toDspr toTcr toInternal bTcrArM
  byteKeygen byteSign byteVerify byteSignPure byteVerifyPure bytesAlg pureBytesAlg bytesToTyped
  bytesToTypedS pureBytesToTyped prfRealPr prfIdealPr msgRealPr msgIdealPr)
open Reduction.Lazy (bPrfMsgL bPrfMsgWL bItsrL bOpenPreS bWotsS)
open TweakableHash
example (optRand : PublicKeyCore Sha2Set.s128s.prims.core → ProbComp Sha2Set.s128s.prims.Y)
    (pkSeedDist : ProbComp Sha2Set.s128s.prims.PkSeed) :
    ((∀ sk_seed sk_prf pk_seed : Array U8 16#usize,
        ∃ sk pk, slhdsa.sets.sha2_128s.slh_keygen_internal sk_seed sk_prf pk_seed = ok (sk, pk) ∧
          (wire pk.val, wire sk.val) =
            byteKeygen Sha2Set.s128s.vp Sha2Set.s128s.prims (codec Sha2Set.s128s) (node Sha2Set.s128s sk_seed) (node Sha2Set.s128s sk_prf) (node Sha2Set.s128s pk_seed)) ∧
      (∀ (m ctx : Slice U8) (sk : Array U8 64#usize) (addrnd : Array U8 16#usize),
        Room m.length 409 →
        ∃ r, slhdsa.sets.sha2_128s.slh_sign m ctx sk addrnd = ok r ∧
          r.map (fun v => wire v.val) =
            byteSignPure Sha2Set.s128s.vp Sha2Set.s128s.prims (codec Sha2Set.s128s) (wire m.val) (wire ctx.val) (wire sk.val)
              (node Sha2Set.s128s addrnd)) ∧
      (∀ (m sig ctx : Slice U8) (pk : Array U8 32#usize), Room m.length 409 →
        slhdsa.sets.sha2_128s.slh_verify m sig ctx pk =
          ok (byteVerifyPure Sha2Set.s128s.vp Sha2Set.s128s.prims (codec Sha2Set.s128s) (wire m.val) (wire sig.val) (wire ctx.val)
            (wire pk.val)))) ∧
    (∀ F : SignatureAlg.StrongUnforgeableAdversary
        (pureBytesAlg Sha2Set.s128s.vp Sha2Set.s128s.prims (codec Sha2Set.s128s) optRand pkSeedDist),
      SignatureAlg.strongUnforgeableAdvantage ProbCompRuntime.probComp F ≤
        (Reduction.skPrfC Sha2Set.s128s.vp Sha2Set.s128s.prims).prfAdvantage (bPrfWC sufCheck (toInternal (pureBytesToTyped F.toUnforgeableAdversary))) +
        (Reduction.msgPrf Sha2Set.s128s.vp Sha2Set.s128s.prims).prfAdvantage (bPrfMsgWL sufCheck (toInternal (pureBytesToTyped F.toUnforgeableAdversary))) +
        KeyedHash.ITSRAdvantage (bItsrL (toInternal (pureBytesToTyped F.toUnforgeableAdversary))) +
        (SM_DT_DSPR_SourceFinalValidity.advantage (toDspr (bOpenPreS (toInternal (pureBytesToTyped F.toUnforgeableAdversary)))) +
          3 * SM_DT_TCR_SourceFinalValidity.advantage (toTcr (bOpenPreS (toInternal (pureBytesToTyped F.toUnforgeableAdversary))))) +
        (SM_DT_TCR_Advantage (bTcrArM 1 (toInternal (pureBytesToTyped F.toUnforgeableAdversary))) +
          SM_DT_TCR_Advantage (bTcrArM 2 (toInternal (pureBytesToTyped F.toUnforgeableAdversary))) +
          SM_DT_TCR_Advantage (bTcrArM 35 (toInternal (pureBytesToTyped F.toUnforgeableAdversary))) +
          SM_DT_TCR_Advantage (bTcrArM 14 (toInternal (pureBytesToTyped F.toUnforgeableAdversary)))) +
        ((Sha2Set.s128s.vp.params.w - 2 : ℕ) : ℝ≥0∞) *
          SM_DT_UD_Advantage (rUd pkSeedDist (bWotsS (toInternal (pureBytesToTyped F.toUnforgeableAdversary)))) +
        SM_DT_PRE_Advantage (rPre pkSeedDist (bWotsS (toInternal (pureBytesToTyped F.toUnforgeableAdversary)))) +
        SM_DT_TCR_Advantage (rTcrT (vp := Sha2Set.s128s.vp) pkSeedDist (bWotsS (toInternal (pureBytesToTyped F.toUnforgeableAdversary))))) ∧
    ∀ A : SignatureAlg.UnforgeableAdversary
        (pureBytesAlg Sha2Set.s128s.vp Sha2Set.s128s.prims (codec Sha2Set.s128s) optRand pkSeedDist),
      SignatureAlg.unforgeableAdvantage ProbCompRuntime.probComp A ≤
        (Reduction.skPrfC Sha2Set.s128s.vp Sha2Set.s128s.prims).prfAdvantage (bPrfC (toInternal (pureBytesToTyped A))) +
        (Reduction.msgPrf Sha2Set.s128s.vp Sha2Set.s128s.prims).prfAdvantage (bPrfMsgL (toInternal (pureBytesToTyped A))) +
        KeyedHash.ITSRAdvantage (bItsrL (toInternal (pureBytesToTyped A))) +
        (SM_DT_DSPR_SourceFinalValidity.advantage (toDspr (bOpenPreS (toInternal (pureBytesToTyped A)))) +
          3 * SM_DT_TCR_SourceFinalValidity.advantage (toTcr (bOpenPreS (toInternal (pureBytesToTyped A))))) +
        (SM_DT_TCR_Advantage (bTcrArM 1 (toInternal (pureBytesToTyped A))) +
          SM_DT_TCR_Advantage (bTcrArM 2 (toInternal (pureBytesToTyped A))) +
          SM_DT_TCR_Advantage (bTcrArM 35 (toInternal (pureBytesToTyped A))) +
          SM_DT_TCR_Advantage (bTcrArM 14 (toInternal (pureBytesToTyped A)))) +
        ((Sha2Set.s128s.vp.params.w - 2 : ℕ) : ℝ≥0∞) *
          SM_DT_UD_Advantage (rUd pkSeedDist (bWotsS (toInternal (pureBytesToTyped A)))) +
        SM_DT_PRE_Advantage (rPre pkSeedDist (bWotsS (toInternal (pureBytesToTyped A)))) +
        SM_DT_TCR_Advantage (rTcrT (vp := Sha2Set.s128s.vp) pkSeedDist (bWotsS (toInternal (pureBytesToTyped A)))) := by
  solve_by_elim only [ME2E.sha2_128s.rust_pure_security, *]
end ME2E.sha2_128s
end

/-! `ME2E.sha2_128s.api_pure_rom_security_bytes` -/

section
namespace ME2E.sha2_128s
open Aeneas Aeneas.Std Result
open SLHDSA SLHDSA.Concrete SLHDSA.Security OracleComp OracleSpec SignatureAlg ENNReal
open slhdsa (bytes Room)
open MLink (Sha2Set cv)
open MReduction (codec)
open Reduction (bPrfC bPrfWC sufCheck rUd rPre rTcrT toDspr toTcr toInternal bTcrArM externalAlg
  byteKeygen byteSign byteVerify byteSignPure byteVerifyPure bytesAlg pureBytesAlg bytesToTyped
  bytesToTypedS pureBytesToTyped prfRealPr prfIdealPr msgRealPr msgIdealPr)
open Reduction.Lazy (bPrfMsgL bPrfMsgWL bItsrL bOpenPreS bWotsS)
open TweakableHash
example (optRand : PublicKeyCore Sha2Set.s128s.prims.core → ProbComp Sha2Set.s128s.prims.Y)
    (pkSeedDist : ProbComp Sha2Set.s128s.prims.PkSeed) :
    ApiPureBytesEndToEnd optRand pkSeedDist ∧
    (pureBytesRomScheme Sha2Set.s128s optRand pkSeedDist).map
        (simulateQ' (unifFwdAnswerImpl (romAnswer Sha2Set.s128s.prims))) =
      pureBytesAlg Sha2Set.s128s.vp Sha2Set.s128s.prims (codec Sha2Set.s128s) optRand pkSeedDist ∧
    (∀ (F : StrongUnforgeableAdversary (pureBytesRomScheme Sha2Set.s128s optRand pkSeedDist)) (qh qs : ℕ),
      F.RomQueryBound qh qs →
      strongUnforgeableAdvantage (ProbCompRuntime.rom (hashSpec Sha2Set.s128s.prims.core)) F ≤
        securityBound Sha2Set.s128s.vp.params (256 ^ 16) 2 1 qh qs) ∧
    ∀ (A : UnforgeableAdversary (pureBytesRomScheme Sha2Set.s128s optRand pkSeedDist)) (qh qs : ℕ),
      A.RomQueryBound qh qs →
      unforgeableAdvantage (ProbCompRuntime.rom (hashSpec Sha2Set.s128s.prims.core)) A ≤
        securityBound Sha2Set.s128s.vp.params (256 ^ 16) 2 1 qh qs := by
  solve_by_elim only [ME2E.sha2_128s.api_pure_rom_security_bytes, *]
end ME2E.sha2_128s
end
