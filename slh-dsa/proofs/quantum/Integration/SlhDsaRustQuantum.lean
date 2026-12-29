import Integration.SlhDsaAllGeneral
import MReduction.Instances
import MReduction.Shake
import MLink.ShakeVCVio
import HashSig.SLHDSA.External.Wire
import SlhDsaExtracted.VerifySpec

/-!
# Quantum chosen-message security with concrete wire & extracted Rust verifier correspondence

Connects the concrete FIPS 205 wire verifiers (`SLHDSA.External.verifyPureWire` /
`SLHDSA.External.verifyInternalWire`) and the Aeneas-extracted `slh-dsa` SHAKE-128s
Rust wire verifier (`SlhDsaExtracted.VerifySpec`) directly to the quantum strong
and existential unforgeability reductions (`slhdsa_pure_bytes_{suf,euf}_cma_final_quantum_all_general`
and `slhdsa_bytes_{suf,euf}_cma_final_quantum_all_general`):

* `MReduction.sha2_pure_quantum_security`: for all six FIPS 205 SHA-2 parameter sets,
  pairs exact wire-verifier correspondence (`pureBytesAlg.verify = verifyPureWire` and
  `bytesAlg.verify = verifyInternalWire`) with the quantum SUF-CMA and EUF-CMA bounds.
* `MReduction.shake128s_rust_pure_quantum_security`: for SLH-DSA-SHAKE-128s, pairs the
  Aeneas-extracted Rust pure and internal wire verifiers (`shake128s_vk_try_from`,
  `shake128s_sig_try_from`, `try_verify_with_context`, `raw_slh_verify_internal`)
  with the quantum SUF-CMA and EUF-CMA reductions on the exact same `pureBytesAlg` and
  `bytesAlg` schemes at `approvedPrimitives .SLHDSA_SHAKE_128s`.
-/

namespace MReduction

open MLink Reduction SLHDSA SLHDSA.Concrete SLHDSA.Security PQ.Interactive
open OracleComp OracleSpec Quantum
open Aeneas Aeneas.Std slh_dsa_extract_harness
open SlhDsaExtracted.DecodeSpec SlhDsaExtracted.ShakeSpec SlhDsaExtracted.HashSuiteSpec SlhDsaExtracted.VerifySpec

/-- `Reduction.byteVerifyPure` is pointwise identical to VCVio's `SLHDSA.External.verifyPureWire`. -/
theorem byteVerifyPure_eq_verifyPureWire
    {vp : ValidatedParams} {prims : Primitives vp.params} [DecidableEq prims.Y]
    (wcodec : CoreWireCodec vp.params prims.core)
    (pk msg ctx sig : List SLHDSA.Byte) :
    byteVerifyPure vp prims wcodec msg sig ctx pk =
      SLHDSA.External.verifyPureWire vp prims wcodec pk msg ctx sig := by
  unfold byteVerifyPure SLHDSA.External.verifyPureWire
  cases decodePublicKey wcodec pk <;> cases decodeSignature vp wcodec sig <;> rfl

/-- `Reduction.byteVerify` is pointwise identical to VCVio's `SLHDSA.External.verifyInternalWire`. -/
theorem byteVerify_eq_verifyInternalWire
    {vp : ValidatedParams} {prims : Primitives vp.params} [DecidableEq prims.Y]
    (wcodec : CoreWireCodec vp.params prims.core)
    (pk msg sig : List SLHDSA.Byte) :
    byteVerify vp prims wcodec msg sig pk =
      SLHDSA.External.verifyInternalWire vp prims wcodec pk msg sig := by
  unfold byteVerify SLHDSA.External.verifyInternalWire
  cases decodePublicKey wcodec pk <;> cases decodeSignature vp wcodec sig <;> rfl

/-- **All six FIPS 205 SHA-2 pure byte schemes:** concrete wire-verifier correspondence
    (`SLHDSA.External.verifyPureWire` / `verifyInternalWire`) paired with quantum SUF-CMA
    and EUF-CMA reductions to the general quantum component hash games. -/
theorem sha2_pure_quantum_security (S : Sha2Set)
    (optRand : PublicKeyCore S.prims.core → ProbComp S.prims.Y)
    (pkSeedDist : ProbComp S.prims.PkSeed) (W : Type) [Fintype W] :
    ((∀ pk msg ctx sig : List SLHDSA.Byte,
        (pureBytesAlg S.vp S.prims (codec S) optRand pkSeedDist).verify pk (msg, ctx) (some sig) =
          pure (SLHDSA.External.verifyPureWire S.vp S.prims (codec S) pk msg ctx sig)) ∧
      (∀ pk msg sig : List SLHDSA.Byte,
        (bytesAlg S.vp S.prims (codec S) optRand pkSeedDist).verify pk msg sig =
          pure (SLHDSA.External.verifyInternalWire S.vp S.prims (codec S) pk msg sig))) ∧
    (∀ Q : QForger W (pureBytesAlg S.vp S.prims (codec S) optRand pkSeedDist),
      qStrongUnforgeableAdvantage Q ≤ qBetaSufMemoG (qPureBytesToInternal Q) ∧
      qUnforgeableAdvantage Q ≤ qBetaEufMemoG (qPureBytesToInternal Q)) := by
  refine ⟨⟨fun pk msg ctx sig => ?_, fun pk msg sig => ?_⟩, fun Q =>
    ⟨slhdsa_pure_bytes_suf_cma_final_quantum_all_general (structural S) Q,
     slhdsa_pure_bytes_euf_cma_final_quantum_all_general (structural S) Q⟩⟩
  · change pure (byteVerifyPure S.vp S.prims (codec S) msg sig ctx pk) = _
    rw [byteVerifyPure_eq_verifyPureWire]
  · change pure (byteVerify S.vp S.prims (codec S) msg sig pk) = _
    rw [byteVerify_eq_verifyInternalWire]

/-! ### Extracted Rust SHAKE-128s wire verifier + quantum EUF-CMA / SUF-CMA -/

private abbrev shake128sVp : ValidatedParams :=
  FipsParameterSet.SLHDSA_SHAKE_128s.validatedParams

private abbrev shake128sPrims : Primitives shake128sVp.params :=
  approvedPrimitives .SLHDSA_SHAKE_128s

private abbrev shake128sCodec : CoreWireCodec shake128sVp.params shake128sPrims.core :=
  approvedWireCodec .SLHDSA_SHAKE_128s

private theorem shake128s_structural : Structural shake128sVp shake128sPrims :=
  ⟨⟨fun _ _ h => h⟩, Concrete.keyInjective_shakePrimitives _,
    (fipsApprovedAddressBounds .SLHDSA_SHAKE_128s).toCanonicalAddressBounds⟩

/-- VCVio's `approvedPrimitives .SLHDSA_SHAKE_128s` agrees with `ShakeSecurity.prims .s128s`. -/
theorem shake128s_approved_eq_shakeSecurity :
    approvedPrimitives .SLHDSA_SHAKE_128s = ShakeSecurity.prims .s128s :=
  (ShakeSecurity.primitives_eq shake128sVp.params).symm

local instance : SampleableType shake128sPrims.SkSeed :=
  inferInstanceAs (SampleableType (Bytes 16))
local instance : SampleableType shake128sPrims.SkPrf :=
  inferInstanceAs (SampleableType (Bytes 16))
local instance : SampleableType shake128sPrims.Y :=
  inferInstanceAs (SampleableType (Bytes 16))
local instance : DecidableEq shake128sPrims.Y :=
  inferInstanceAs (DecidableEq (Bytes 16))
local instance : DecidableEq shake128sPrims.PkSeed :=
  inferInstanceAs (DecidableEq (Bytes 16))
local instance : DecidableEq shake128sPrims.AdrsKey :=
  inferInstanceAs (DecidableEq (Bytes 32))
local instance : Inhabited shake128sPrims.Y := ⟨Vector.replicate 16 0⟩
local instance : Fintype shake128sPrims.Y :=
  inferInstanceAs (Fintype (Vector UInt8 16))

/-- **SLH-DSA-SHAKE-128s end-to-end Rust wire-verifier & quantum security theorem:**
    1. The Aeneas-extracted Rust pure wire verifier (`shake128s_vk_try_from`,
       `shake128s_sig_try_from`, `try_verify_with_context`) is panic-free and equals
       the verifier of `pureBytesAlg` on all wire byte inputs.
    2. The Aeneas-extracted Rust internal wire verifier (`raw_slh_verify_internal`) is
       panic-free and equals the verifier of `bytesAlg` on all wire byte inputs.
    3. Every quantum chosen-message forger against those exact `pureBytesAlg` and
       `bytesAlg` schemes reduces in SUF-CMA and EUF-CMA to the general quantum
       component hash games on fixed SHAKE256. -/
theorem shake128s_rust_pure_quantum_security
    (optRand : PublicKeyCore shake128sPrims.core → ProbComp shake128sPrims.Y)
    (pkSeedDist : ProbComp shake128sPrims.PkSeed) (W : Type) [Fintype W] :
    ((∀ (pk_bytes msg ctx sig_bytes : Slice Std.U8),
        ∃ b : Bool,
          (do
            let rvk ← shake128s_vk_try_from pk_bytes
            let rsig ← shake128s_sig_try_from sig_bytes
            match rvk, rsig with
            | core.result.Result.Ok vk, core.result.Result.Ok sig =>
              let r ← slh_dsa.verifying_key.VerifyingKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.try_verify_with_context
                vk msg ctx sig
              core.result.Result.is_ok r
            | _, _ => Result.ok false) = Result.ok b ∧
          (pureBytesAlg shake128sVp shake128sPrims shake128sCodec optRand pkSeedDist).verify
            (sliceToBytes pk_bytes) (sliceToBytes msg, sliceToBytes ctx)
            (some (sliceToBytes sig_bytes)) = pure b) ∧
      (∀ (pk_bytes : Slice Std.U8) (msg : Slice (Slice (Slice Std.U8))) (sig_bytes : Slice Std.U8),
        ∃ b : Bool,
          (do
            let rvk ← shake128s_vk_try_from pk_bytes
            let rsig ← shake128s_sig_try_from sig_bytes
            match rvk, rsig with
            | core.result.Result.Ok vk, core.result.Result.Ok sig =>
              let r ← slh_dsa.verifying_key.VerifyingKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.raw_slh_verify_internal
                vk msg sig
              core.result.Result.is_ok r
            | _, _ => Result.ok false) = Result.ok b ∧
          (bytesAlg shake128sVp shake128sPrims shake128sCodec optRand pkSeedDist).verify
            (sliceToBytes pk_bytes) (flattenParts msg).data.toList
            (sliceToBytes sig_bytes) = pure b)) ∧
    ((∀ Q : QForger W (pureBytesAlg shake128sVp shake128sPrims shake128sCodec optRand pkSeedDist),
        qStrongUnforgeableAdvantage Q ≤ qBetaSufMemoG (qPureBytesToInternal Q) ∧
        qUnforgeableAdvantage Q ≤ qBetaEufMemoG (qPureBytesToInternal Q)) ∧
      (∀ Q : QForger W (bytesAlg shake128sVp shake128sPrims shake128sCodec optRand pkSeedDist),
        qStrongUnforgeableAdvantage Q ≤ qBetaSufMemoG (qBytesToTyped Q) ∧
        qUnforgeableAdvantage Q ≤ qBetaEufMemoG (qBytesToTyped Q))) := by
  refine ⟨⟨fun pk_bytes msg ctx sig_bytes => ?_, fun pk_bytes msg sig_bytes => ?_⟩,
    ⟨fun Q =>
      ⟨slhdsa_pure_bytes_suf_cma_final_quantum_all_general shake128s_structural Q,
       slhdsa_pure_bytes_euf_cma_final_quantum_all_general shake128s_structural Q⟩,
     fun Q =>
      ⟨slhdsa_bytes_suf_cma_final_quantum_all_general shake128s_structural Q,
       slhdsa_bytes_euf_cma_final_quantum_all_general shake128s_structural Q⟩⟩⟩
  · rcases shake128s_verify_pure_wire_refines_vcvio pk_bytes msg ctx sig_bytes with ⟨b, hrust, hvcv⟩
    refine ⟨b, hrust, ?_⟩
    change pure (byteVerifyPure shake128sVp shake128sPrims shake128sCodec
      (sliceToBytes msg) (sliceToBytes sig_bytes) (sliceToBytes ctx) (sliceToBytes pk_bytes)) = pure b
    rw [byteVerifyPure_eq_verifyPureWire]
    exact congrArg pure hvcv.symm
  · rcases shake128s_verify_internal_wire_refines_vcvio pk_bytes msg sig_bytes with ⟨b, hrust, hvcv⟩
    refine ⟨b, hrust, ?_⟩
    change pure (byteVerify shake128sVp shake128sPrims shake128sCodec
      (flattenParts msg).data.toList (sliceToBytes sig_bytes) (sliceToBytes pk_bytes)) = pure b
    rw [byteVerify_eq_verifyInternalWire]
    exact congrArg pure hvcv.symm

end MReduction

#print axioms MReduction.byteVerifyPure_eq_verifyPureWire
#print axioms MReduction.byteVerify_eq_verifyInternalWire
#print axioms MReduction.sha2_pure_quantum_security
#print axioms MReduction.shake128s_approved_eq_shakeSecurity
#print axioms MReduction.shake128s_rust_pure_quantum_security
