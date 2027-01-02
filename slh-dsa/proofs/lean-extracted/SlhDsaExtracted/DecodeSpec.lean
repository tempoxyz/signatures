-- Decoding agreement between Aeneas-extracted SLH-DSA-SHAKE-128s decoders and VCVio's
-- strict FIPS 205 wire codecs (HashSig.SLHDSA.Concrete.Codec).
import Aeneas
import SlhDsaExtracted.Types
import SlhDsaExtracted.Funs
import SlhDsaExtracted.Proofs
import HashSig.SLHDSA.Concrete.Codec

namespace SlhDsaExtracted.DecodeSpec

open Aeneas Aeneas.Std Result
open slh_dsa_extract_harness
open SLHDSA SLHDSA.Concrete

/-- Convert an Aeneas U8 to a Lean UInt8 (SLHDSA.Byte). -/
def u8ToByte (b : Std.U8) : SLHDSA.Byte :=
  UInt8.ofBitVec b.bv

/-- Convert a Slice Std.U8 to List SLHDSA.Byte. -/
def sliceToBytes (s : Slice Std.U8) : List SLHDSA.Byte :=
  s.val.map u8ToByte

/-- Convert an Array Std.U8 n to a VCVio SLHDSA.Bytes n. -/
def arrayToBytes {N : Usize} (a : Array Std.U8 N) : SLHDSA.Bytes N.val :=
  ⟨(a.val.map u8ToByte).toArray, by simp [a.property]⟩

/-- Map an extracted VerifyingKey (SLH-DSA-SHAKE-128s) to VCVio's PublicKeyCore. -/
def toVcvioPk (vk : slh_dsa.verifying_key.VerifyingKey) :
    PublicKeyCore (approvedPrimitives .SLHDSA_SHAKE_128s).core :=
  { pkSeed := arrayToBytes vk.pk_seed
    pkRoot := arrayToBytes vk.pk_root }

private theorem u8ToByte_injective : Function.Injective u8ToByte := by
  intro a b h
  unfold u8ToByte at h
  have hbv : a.bv = b.bv := by
    have := congrArg UInt8.toBitVec h
    simpa using this
  cases a; cases b; simp_all

private theorem list_map_u8ToByte_injective :
    Function.Injective (List.map u8ToByte) :=
  List.map_injective_iff.mpr u8ToByte_injective

private theorem cloneListLen_u8 (l : List Std.U8) :
    Aeneas.Std.Mono.cloneListLen Aeneas.Std.Mono.MonoClone.clone l = ok ⟨l, rfl⟩ := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    unfold Aeneas.Std.Mono.cloneListLen
    rw [ih]
    simp [Aeneas.Std.Mono.MonoClone.clone, bind_ok]

private theorem usize_mul_16_2 : (16#usize * 2#usize : Result Usize) = ok 32#usize := by
  change UScalar.tryMk .Usize ((16#usize).val * (2#usize).val) = ok 32#usize
  have h := UScalar.tryMkOpt_eq .Usize ((16#usize).val * (2#usize).val)
  unfold UScalar.tryMk
  cases hopt : UScalar.tryMkOpt .Usize ((16#usize).val * (2#usize).val) with
  | none =>
    rw [hopt] at h
    exfalso; apply h
    unfold UScalar.inBounds
    scalar_tac
  | some v =>
    rw [hopt] at h
    simp only [ofOption]
    congr 1
    apply UScalar.eq_of_val_eq
    simpa using h.1

private theorem encodeApprovedPublicKey_shake128s (vk : slh_dsa.verifying_key.VerifyingKey) :
    encodeApprovedPublicKey .SLHDSA_SHAKE_128s (toVcvioPk vk) =
      (vk.pk_seed.val ++ vk.pk_root.val).map u8ToByte := by
  rw [encodeApprovedPublicKey, encodePublicKey_eq]
  simp [approvedWireCodec, shakeWireCodec, WireCodec.encode, WireCodec.bytes,
        toVcvioPk, arrayToBytes]
  rfl

private theorem shake128s_vk_try_from_len32 (s : Slice Std.U8) (hlen : s.val.length = 32) :
    ∃ vk : slh_dsa.verifying_key.VerifyingKey,
      shake128s_vk_try_from s = ok (.Ok vk) ∧
      vk.pk_seed.val = s.val.take 16 ∧
      vk.pk_root.val = s.val.drop 16 := by
  have h16 : (s.val.take 16).length = 16 := by simp [hlen]
  have h16' : (s.val.drop 16).length = 16 := by simp [hlen]
  let pk_seed : Array Std.U8 16#usize := Array.from (s.val.take 16) h16
  let pk_root : Array Std.U8 16#usize := Array.from (s.val.drop 16) h16'
  refine ⟨{ pk_seed := pk_seed, pk_root := pk_root }, ?_, ?_, ?_⟩
  · unfold shake128s_vk_try_from
      slh_dsa.verifying_key.VerifyingKey.Insts.CoreConvertTryFromSharedSliceU8.try_from
      typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE
    have hlenU : Slice.len s = 32#usize := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, hlen]
    have hidx1 : Aeneas.Std.Mono.slice_index_range_to s { «end» := 16#usize } =
        ok (Slice.from (s.val.take 16) (by simp [hlen]; scalar_tac)) := by
      unfold Aeneas.Std.Mono.slice_index_range_to
        core.slice.index.SliceIndexRangeToUsizeSlice.index
      simp [hlen, List.slice]
    have hidx2 : Aeneas.Std.Mono.slice_index_range_from s { start := 16#usize } =
        ok (Slice.from (s.val.drop 16) (by simp [hlen]; scalar_tac)) := by
      unfold Aeneas.Std.Mono.slice_index_range_from
        core.slice.index.SliceIndexRangeFromUsizeSlice.index
      simp [hlen, Slice.drop]
    have hclone1 : Aeneas.Std.Mono.ha_clone_from_slice
        (Slice.from (s.val.take 16) (by simp [hlen]; scalar_tac)) = ok pk_seed := by
      unfold Aeneas.Std.Mono.ha_clone_from_slice
      rw [cloneListLen_u8]
      simp [pk_seed, h16]
    have hclone2 : Aeneas.Std.Mono.ha_clone_from_slice
        (Slice.from (s.val.drop 16) (by simp [hlen]; scalar_tac)) = ok pk_root := by
      unfold Aeneas.Std.Mono.ha_clone_from_slice
      rw [cloneListLen_u8]
      simp [pk_root, h16']
    simp [usize_mul_16_2, hlenU, hidx1, hidx2, hclone1, hclone2]
  · simp [pk_seed]
  · simp [pk_root]

/-- 24. Extracted shake128s_vk_try_from is panic-free on every byte slice. -/
theorem shake128s_vk_try_from_panic_free (s : Slice Std.U8) :
    ∃ r, shake128s_vk_try_from s = ok r := by
  by_cases h : s.val.length = 32
  · obtain ⟨vk, hok, _, _⟩ := shake128s_vk_try_from_len32 s h
    exact ⟨.Ok vk, hok⟩
  · exact ⟨.Err (), SlhDsaExtracted.Proofs.shake128s_vk_try_from_bad_len s h⟩

/-- 25. Extracted shake128s_vk_try_from accepts s with vk iff VCVio's
decodeApprovedPublicKey .SLHDSA_SHAKE_128s accepts sliceToBytes s with toVcvioPk vk. -/
theorem shake128s_vk_try_from_refines_vcvio
    (s : Slice Std.U8) (vk : slh_dsa.verifying_key.VerifyingKey) :
    shake128s_vk_try_from s = ok (.Ok vk) ↔
      decodeApprovedPublicKey .SLHDSA_SHAKE_128s (sliceToBytes s) = .ok (toVcvioPk vk) := by
  rw [decodeApprovedPublicKey, decodePublicKey_eq_ok_iff]
  change shake128s_vk_try_from s = ok (.Ok vk) ↔
    sliceToBytes s = encodeApprovedPublicKey .SLHDSA_SHAKE_128s (toVcvioPk vk)
  rw [encodeApprovedPublicKey_shake128s]
  constructor
  · intro hok
    by_cases hlen : s.val.length = 32
    · obtain ⟨vk', hok', hseed, hroot⟩ := shake128s_vk_try_from_len32 s hlen
      rw [hok'] at hok
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hok
      subst hok
      simp only [sliceToBytes, hseed, hroot, List.take_append_drop]
    · rw [SlhDsaExtracted.Proofs.shake128s_vk_try_from_bad_len s hlen] at hok
      simp only [Result.ok.injEq] at hok
      cases hok
  · intro hbytes
    have hval : s.val = vk.pk_seed.val ++ vk.pk_root.val :=
      list_map_u8ToByte_injective hbytes
    have hlen : s.val.length = 32 := by
      rw [hval, List.length_append, vk.pk_seed.property, vk.pk_root.property]; rfl
    obtain ⟨vk', hok', hseed, hroot⟩ := shake128s_vk_try_from_len32 s hlen
    have heq : vk' = vk := by
      cases vk' with | mk ps' pr' =>
      cases vk with | mk ps pr =>
      simp only [slh_dsa.verifying_key.VerifyingKey.mk.injEq]
      have hps : ps'.val = ps.val := by
        rw [hseed, hval, List.take_left' (by rw [ps.property]; rfl)]
      have hpr : pr'.val = pr.val := by
        rw [hroot, hval, List.drop_left' (by rw [ps.property]; rfl)]
      exact ⟨(Array.eq_iff ps' ps).mpr hps, (Array.eq_iff pr' pr).mpr hpr⟩
    rwa [heq] at hok'

/-- 26. Extracted shake128s_vk_try_from rejects s iff VCVio's decodeApprovedPublicKey rejects. -/
theorem shake128s_vk_try_from_rejects_iff_vcvio (s : Slice Std.U8) :
    shake128s_vk_try_from s = ok (.Err ()) ↔
      (decodeApprovedPublicKey .SLHDSA_SHAKE_128s (sliceToBytes s)).isOk = false := by
  by_cases hlen : s.val.length = 32
  · obtain ⟨vk, hok, _, _⟩ := shake128s_vk_try_from_len32 s hlen
    have hvcv := (shake128s_vk_try_from_refines_vcvio s vk).mp hok
    rw [hok, hvcv]
    simp [Except.isOk, Except.toBool]
  · rw [SlhDsaExtracted.Proofs.shake128s_vk_try_from_bad_len s hlen]
    simp only [true_iff]
    cases hdec : decodeApprovedPublicKey .SLHDSA_SHAKE_128s (sliceToBytes s) with
    | error _ => rfl
    | ok pk =>
      exfalso
      have hlen_eq : (sliceToBytes s).length = 32 := by
        have h := (decodePublicKey_eq_ok_iff (approvedWireCodec .SLHDSA_SHAKE_128s) _ _).mp hdec
        rw [h]
        exact encodeApprovedPublicKey_length .SLHDSA_SHAKE_128s pk
      simp [sliceToBytes] at hlen_eq
      exact hlen hlen_eq


/-! ## SLH-DSA-SHAKE-128s Signature Decoding Agreement (FIPS 205 Figure 17) -/

/-- Map an extracted `ForsMTSig` to VCVio's `ForsTreeSigCore`. -/
def toVcvioForsTree (t : slh_dsa.fors.ForsMTSig) :
    ForsTreeSigCore FipsParameterSet.SLHDSA_SHAKE_128s.params
      (approvedPrimitives .SLHDSA_SHAKE_128s).core :=
  { sk := arrayToBytes t.sk
    auth := Vector.ofFn fun i : Fin 12 => arrayToBytes (t.auth.val[i.val]'(by rw [t.auth.property]; exact i.isLt)) }

/-- Map an extracted `ForsSignature` to VCVio's `ForsSigCore`. -/
def toVcvioFors (f : slh_dsa.fors.ForsSignature) :
    ForsSigCore FipsParameterSet.SLHDSA_SHAKE_128s.params
      (approvedPrimitives .SLHDSA_SHAKE_128s).core :=
  Vector.ofFn fun i : Fin 14 => toVcvioForsTree (f.val[i.val]'(by rw [f.property]; exact i.isLt))

/-- Map an extracted `XmssSig` to VCVio's `XmssSigCore`. -/
def toVcvioXmss (x : slh_dsa.xmss.XmssSig) :
    XmssSigCore FipsParameterSet.SLHDSA_SHAKE_128s.params
      (approvedPrimitives .SLHDSA_SHAKE_128s).core :=
  { wots := Vector.ofFn fun i : Fin 35 => arrayToBytes (x.sig.val[i.val]'(by rw [x.sig.property]; exact i.isLt))
    auth := Vector.ofFn fun i : Fin 9 => arrayToBytes (x.auth.val[i.val]'(by rw [x.auth.property]; exact i.isLt)) }

/-- Map an extracted `HypertreeSig` to VCVio's `HtSigCore`. -/
def toVcvioHt (ht : slh_dsa.hypertree.HypertreeSig) :
    HtSigCore FipsParameterSet.SLHDSA_SHAKE_128s.params
      (approvedPrimitives .SLHDSA_SHAKE_128s).core :=
  Vector.ofFn fun i : Fin 7 => toVcvioXmss (ht.val[i.val]'(by rw [ht.property]; exact i.isLt))

/-- Map an extracted `Signature` (SLH-DSA-SHAKE-128s) to VCVio's `SignatureCore`. -/
def toVcvioSig (sig : slh_dsa.signature_encoding.Signature) :
    GeneralScheme.SignatureCore FipsParameterSet.SLHDSA_SHAKE_128s.validatedParams
      (approvedPrimitives .SLHDSA_SHAKE_128s).core :=
  { randomness := arrayToBytes sig.randomizer
    fors := toVcvioFors sig.fors_sig
    hypertree := toVcvioHt sig.ht_sig }

/-- Canonical byte serialization of an extracted `ForsMTSig`. -/
def forsTreeBytesList (t : slh_dsa.fors.ForsMTSig) : List Std.U8 :=
  t.sk.val ++ (t.auth.val.map (·.val)).flatten

/-- Canonical byte serialization of an extracted `ForsSignature`. -/
def forsBytesList (f : slh_dsa.fors.ForsSignature) : List Std.U8 :=
  (f.val.map forsTreeBytesList).flatten

/-- Canonical byte serialization of an extracted `XmssSig`. -/
def xmssBytesList (x : slh_dsa.xmss.XmssSig) : List Std.U8 :=
  (x.sig.val.map (·.val)).flatten ++ (x.auth.val.map (·.val)).flatten

/-- Canonical byte serialization of an extracted `HypertreeSig`. -/
def htBytesList (ht : slh_dsa.hypertree.HypertreeSig) : List Std.U8 :=
  (ht.val.map xmssBytesList).flatten

/-- Canonical byte serialization of an extracted `Signature`. -/
def sigBytesList (sig : slh_dsa.signature_encoding.Signature) : List Std.U8 :=
  sig.randomizer.val ++ (forsBytesList sig.fors_sig ++ htBytesList sig.ht_sig)

private theorem flatten_map_u8ToByte (ls : List (List Std.U8)) :
    (ls.map (List.map u8ToByte)).flatten = ls.flatten.map u8ToByte := by
  induction ls with
  | nil => rfl
  | cons x xs ih => simp only [List.map_cons, List.flatten_cons, List.map_append, ih]

private theorem shake128s_y_encode (a : Array Std.U8 16#usize) :
    (approvedWireCodec .SLHDSA_SHAKE_128s).y.encode (arrayToBytes a) = a.val.map u8ToByte := rfl

private theorem encodeApprovedSignature_shake128s (sig : slh_dsa.signature_encoding.Signature) :
    encodeApprovedSignature .SLHDSA_SHAKE_128s (toVcvioSig sig) =
      (sigBytesList sig).map u8ToByte := by
  rw [encodeApprovedSignature,
      encodeSignature_eq FipsParameterSet.SLHDSA_SHAKE_128s.validatedParams
        (approvedWireCodec .SLHDSA_SHAKE_128s) (toVcvioSig sig)]
  simp only [sigBytesList, forsBytesList, htBytesList, List.map_append]
  refine congrArg₂ (· ++ ·) (shake128s_y_encode sig.randomizer) (congrArg₂ (· ++ ·) ?_ ?_)
  · rw [← flatten_map_u8ToByte, List.map_map]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_map, sig.fors_sig.property]; rfl
    · intro i hi1 hi2
      have hi14 : i < 14 := by simpa [List.length_map, sig.fors_sig.property] using hi2
      simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply,
                 forsTreeBytesList, List.map_append]
      have htree : ∀ (h : i < FipsParameterSet.SLHDSA_SHAKE_128s.validatedParams.params.k),
          (toVcvioSig sig).fors[i]'h =
          toVcvioForsTree (sig.fors_sig.val[i]'(by rw [sig.fors_sig.property]; exact hi14)) :=
        fun _ => Vector.getElem_ofFn _
      simp only [htree]
      refine congrArg₂ (· ++ ·) (shake128s_y_encode _) ?_
      rw [← flatten_map_u8ToByte, List.map_map]
      congr 1
      apply List.ext_getElem
      · simp only [List.length_ofFn, List.length_map,
                   (sig.fors_sig.val[i]'(by rw [sig.fors_sig.property]; exact hi14)).auth.property]; rfl
      · intro j hj1 hj2
        have hj12 : j < 12 := by
          simpa [List.length_map,
                 (sig.fors_sig.val[i]'(by rw [sig.fors_sig.property]; exact hi14)).auth.property] using hj2
        simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply]
        have hnode : ∀ (h : j < FipsParameterSet.SLHDSA_SHAKE_128s.validatedParams.params.a),
            (toVcvioForsTree (sig.fors_sig.val[i]'(by rw [sig.fors_sig.property]; exact hi14))).auth[j]'h =
            arrayToBytes ((sig.fors_sig.val[i]'(by rw [sig.fors_sig.property]; exact hi14)).auth.val[j]'(by
              rw [(sig.fors_sig.val[i]'(by rw [sig.fors_sig.property]; exact hi14)).auth.property]; exact hj12)) :=
          fun _ => Vector.getElem_ofFn _
        exact (congrArg (approvedWireCodec .SLHDSA_SHAKE_128s).y.encode (hnode _)).trans (shake128s_y_encode _)
  · rw [← flatten_map_u8ToByte, List.map_map]
    congr 1
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_map, sig.ht_sig.property]; rfl
    · intro i hi1 hi2
      have hi7 : i < 7 := by simpa [List.length_map, sig.ht_sig.property] using hi2
      simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply,
                 xmssBytesList, List.map_append]
      have hxmss : ∀ (h : i < FipsParameterSet.SLHDSA_SHAKE_128s.validatedParams.params.d),
          (toVcvioSig sig).hypertree[i]'h =
          toVcvioXmss (sig.ht_sig.val[i]'(by rw [sig.ht_sig.property]; exact hi7)) :=
        fun _ => Vector.getElem_ofFn _
      simp only [hxmss]
      refine congrArg₂ (· ++ ·) ?_ ?_
      · rw [← flatten_map_u8ToByte, List.map_map]
        congr 1
        apply List.ext_getElem
        · simp only [List.length_ofFn, List.length_map,
                     (sig.ht_sig.val[i]'(by rw [sig.ht_sig.property]; exact hi7)).sig.property]; rfl
        · intro j hj1 hj2
          have hj35 : j < 35 := by
            simpa [List.length_map,
                   (sig.ht_sig.val[i]'(by rw [sig.ht_sig.property]; exact hi7)).sig.property] using hj2
          simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply]
          have hw : ∀ (h : j < FipsParameterSet.SLHDSA_SHAKE_128s.validatedParams.params.len),
              (toVcvioXmss (sig.ht_sig.val[i]'(by rw [sig.ht_sig.property]; exact hi7))).wots[j]'h =
              arrayToBytes ((sig.ht_sig.val[i]'(by rw [sig.ht_sig.property]; exact hi7)).sig.val[j]'(by
                rw [(sig.ht_sig.val[i]'(by rw [sig.ht_sig.property]; exact hi7)).sig.property]; exact hj35)) :=
            fun _ => Vector.getElem_ofFn _
          exact (congrArg (approvedWireCodec .SLHDSA_SHAKE_128s).y.encode (hw _)).trans (shake128s_y_encode _)
      · rw [← flatten_map_u8ToByte, List.map_map]
        congr 1
        apply List.ext_getElem
        · simp only [List.length_ofFn, List.length_map,
                     (sig.ht_sig.val[i]'(by rw [sig.ht_sig.property]; exact hi7)).auth.property]; rfl
        · intro j hj1 hj2
          have hj9 : j < 9 := by
            simpa [List.length_map,
                   (sig.ht_sig.val[i]'(by rw [sig.ht_sig.property]; exact hi7)).auth.property] using hj2
          simp only [List.getElem_ofFn, List.getElem_map, Function.comp_apply]
          have ha : ∀ (h : j < FipsParameterSet.SLHDSA_SHAKE_128s.validatedParams.params.hp),
              (toVcvioXmss (sig.ht_sig.val[i]'(by rw [sig.ht_sig.property]; exact hi7))).auth[j]'h =
              arrayToBytes ((sig.ht_sig.val[i]'(by rw [sig.ht_sig.property]; exact hi7)).auth.val[j]'(by
                rw [(sig.ht_sig.val[i]'(by rw [sig.ht_sig.property]; exact hi7)).auth.property]; exact hj9)) :=
            fun _ => Vector.getElem_ofFn _
          exact (congrArg (approvedWireCodec .SLHDSA_SHAKE_128s).y.encode (ha _)).trans (shake128s_y_encode _)


/-! ### Generic arithmetic, slice, and loop helpers for SLH-DSA-SHAKE-128s signature decoding -/

private theorem usize_add_ok (a b : Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ c : Usize, (a + b : Result Usize) = ok c ∧ c.val = a.val + b.val := by
  change ∃ c, UScalar.tryMk .Usize (a.val + b.val) = ok c ∧ c.val = a.val + b.val
  have ht := UScalar.tryMkOpt_eq .Usize (a.val + b.val)
  unfold UScalar.tryMk
  cases hopt : UScalar.tryMkOpt .Usize (a.val + b.val) with
  | none => rw [hopt] at ht; exfalso; apply ht; unfold UScalar.inBounds; scalar_tac
  | some v => rw [hopt] at ht; exact ⟨v, rfl, ht.1⟩

private theorem usize_mul_ok (a b : Usize) (h : a.val * b.val ≤ Usize.max) :
    ∃ c : Usize, (a * b : Result Usize) = ok c ∧ c.val = a.val * b.val := by
  change ∃ c, UScalar.tryMk .Usize (a.val * b.val) = ok c ∧ c.val = a.val * b.val
  have ht := UScalar.tryMkOpt_eq .Usize (a.val * b.val)
  unfold UScalar.tryMk
  cases hopt : UScalar.tryMkOpt .Usize (a.val * b.val) with
  | none => rw [hopt] at ht; exfalso; apply ht; unfold UScalar.inBounds; scalar_tac
  | some v => rw [hopt] at ht; exact ⟨v, rfl, ht.1⟩

private theorem range_next_lt (lo hi : Usize) (h : lo.val < hi.val) :
    ∃ lo' : Usize,
      Aeneas.Std.Mono.range_next_usize { start := lo, «end» := hi } =
        ok (some lo, { start := lo', «end» := hi }) ∧
      lo'.val = lo.val + 1 := by
  unfold Aeneas.Std.Mono.range_next_usize
  have hlt : lo < hi := h
  obtain ⟨lo', hadd, hval⟩ := usize_add_ok lo 1#usize (by scalar_tac)
  refine ⟨lo', ?_, hval⟩
  simp only [hlt, ↓reduceIte, hadd, bind_ok]

private theorem range_next_ge (lo hi : Usize) (h : ¬ lo.val < hi.val) :
    Aeneas.Std.Mono.range_next_usize { start := lo, «end» := hi } =
      ok (none, { start := lo, «end» := hi }) := by
  unfold Aeneas.Std.Mono.range_next_usize
  have hge : ¬ lo < hi := h
  simp only [hge, ↓reduceIte]

private theorem slice_index_range_ok (sl : Slice Std.U8) (lo hi : Usize)
    (hle : lo.val ≤ hi.val) (hhi : hi.val ≤ sl.val.length) :
    ∃ sub : Slice Std.U8,
      Aeneas.Std.Mono.slice_index_range sl { start := lo, «end» := hi } = ok sub ∧
      sub.val = (sl.val.drop lo.val).take (hi.val - lo.val) := by
  unfold Aeneas.Std.Mono.slice_index_range core.slice.index.SliceIndexRangeUsizeSlice.index
  have hle' : lo ≤ hi := hle
  simp only [hle', hhi, and_self, ↓reduceIte, List.slice]
  exact ⟨_, rfl, Slice.from_val _ _⟩

private theorem flatten_chunks_eq (l : List Std.U8) (base w n : Nat)
    (h : base + n * w ≤ l.length) :
    ((List.range n).map fun i => (l.drop (base + i * w)).take w).flatten =
      (l.drop base).take (n * w) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.map_singleton,
        List.flatten_singleton]
    have hm : base + m * w ≤ l.length := by nlinarith
    rw [ih hm]
    have hmul : (m + 1) * w = m * w + w := by ring
    rw [hmul, ← List.take_append_drop (m * w) ((l.drop base).take (m * w + w))]
    congr 1
    · rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _)]
    · rw [List.drop_take, List.drop_drop]; simp

/-- Generic 16-byte chunk loop (used by ForsMTSig.auth, WotsSig, XmssSig.auth). -/
private theorem chunk16_loop_spec {N : Usize} (sl : Slice Std.U8) (base : Usize)
    (_hN : N.val ≤ 64) (hbound : base.val + N.val * 16 ≤ sl.val.length)
    (lo : Usize) (hlo : lo.val ≤ N.val) (acc : Array (Array Std.U8 16#usize) N)
    (hpre : ∀ j, (hj : j < lo.val) → (acc.val[j]'(by rw [acc.property]; omega)).val =
      (sl.val.drop (base.val + j * 16)).take 16) :
    ∃ res : Array (Array Std.U8 16#usize) N,
      loop (fun (iter0, auth0) => do
        let (o, iter1) ← Aeneas.Std.Mono.range_next_usize iter0
        match o with
        | none => ok (ControlFlow.done auth0)
        | some i => do
          let (a, back1) ← Aeneas.Std.Mono.ha_index_mut_usize auth0 i
          let (s, back2) ← Aeneas.Std.Mono.ha_as_mut_slice a
          let i1 ← i * 16#usize
          let i2 ← base + i1
          let i3 ← i + 1#usize
          let i4 ← i3 * 16#usize
          let i5 ← base + i4
          let s1 ← Aeneas.Std.Mono.slice_index_range sl { start := i2, «end» := i5 }
          let s2 ← Aeneas.Std.Mono.slice_copy_from_slice s s1
          ok (ControlFlow.cont (iter1, back1 (back2 s2))))
        ({ start := lo, «end» := N }, acc) = ok res ∧
      (res.val.map (·.val)).flatten = (sl.val.drop base.val).take (N.val * 16) := by
  suffices ∀ (rem : Nat) (lo : Usize) (hrem : rem = N.val - lo.val) (hlo : lo.val ≤ N.val)
      (acc : Array (Array Std.U8 16#usize) N),
      (∀ j, (hj : j < lo.val) → (acc.val[j]'(by rw [acc.property]; omega)).val =
        (sl.val.drop (base.val + j * 16)).take 16) →
      ∃ res : Array (Array Std.U8 16#usize) N,
        loop (fun (iter0, auth0) => do
          let (o, iter1) ← Aeneas.Std.Mono.range_next_usize iter0
          match o with
          | none => ok (ControlFlow.done auth0)
          | some i => do
            let (a, back1) ← Aeneas.Std.Mono.ha_index_mut_usize auth0 i
            let (s, back2) ← Aeneas.Std.Mono.ha_as_mut_slice a
            let i1 ← i * 16#usize
            let i2 ← base + i1
            let i3 ← i + 1#usize
            let i4 ← i3 * 16#usize
            let i5 ← base + i4
            let s1 ← Aeneas.Std.Mono.slice_index_range sl { start := i2, «end» := i5 }
            let s2 ← Aeneas.Std.Mono.slice_copy_from_slice s s1
            ok (ControlFlow.cont (iter1, back1 (back2 s2))))
          ({ start := lo, «end» := N }, acc) = ok res ∧
        (∀ j, (hj : j < N.val) → (res.val[j]'(by rw [res.property]; exact hj)).val =
          (sl.val.drop (base.val + j * 16)).take 16) by
    obtain ⟨res, hloop, hget⟩ := this (N.val - lo.val) lo rfl hlo acc hpre
    refine ⟨res, hloop, ?_⟩
    have hmap : res.val.map (·.val) =
        (List.range N.val).map (fun j => (sl.val.drop (base.val + j * 16)).take 16) := by
      apply List.ext_getElem
      · simp [res.property]
      · intro j hj1 hj2
        have hjN : j < N.val := by simpa [res.property] using hj1
        simp only [List.getElem_map, List.getElem_range]
        exact hget j hjN
    rw [hmap, flatten_chunks_eq sl.val base.val 16 N.val hbound]
  intro rem
  induction rem with
  | zero =>
    intro lo hrem hlo acc hpre
    have hge : ¬ lo.val < N.val := by omega
    have hpre' : ∀ j, (hj : j < N.val) → (acc.val[j]'(by rw [acc.property]; exact hj)).val =
        (sl.val.drop (base.val + j * 16)).take 16 := by
      intro j hj; exact hpre j (by omega)
    refine ⟨acc, ?_, hpre'⟩
    rw [loop]
    simp [range_next_ge lo N hge, bind_ok]
  | succ r ih =>
    intro lo hrem hlo acc hpre
    have hlt : lo.val < N.val := by omega
    have h16 : (16#usize).val = 16 := rfl
    have h1 : (1#usize).val = 1 := rfl
    obtain ⟨lo', hnext, hlo'⟩ := range_next_lt lo N hlt
    obtain ⟨i1, hm1, hi1⟩ := usize_mul_ok lo 16#usize (by scalar_tac)
    rw [h16] at hi1
    obtain ⟨i2, ha1, hi2⟩ := usize_add_ok base i1 (by scalar_tac)
    obtain ⟨i3, ha2, hi3⟩ := usize_add_ok lo 1#usize (by scalar_tac)
    rw [h1] at hi3
    obtain ⟨i4, hm2, hi4⟩ := usize_mul_ok i3 16#usize (by scalar_tac)
    rw [h16] at hi4
    obtain ⟨i5, ha3, hi5⟩ := usize_add_ok base i4 (by scalar_tac)
    obtain ⟨sub, hsub, hsub_val⟩ := slice_index_range_ok sl i2 i5 (by omega) (by omega)
    have hsub_len : sub.val.length = (16#usize).val := by
      rw [hsub_val, List.length_take, List.length_drop, h16]; omega
    have hidx : lo.val < acc.val.length := by rw [acc.property]; exact hlt
    let acc1 : Array (Array Std.U8 16#usize) N := acc.set lo (Array.from sub.val hsub_len)
    have hpre1 : ∀ j, (hj : j < lo'.val) → (acc1.val[j]'(by rw [acc1.property]; omega)).val =
        (sl.val.drop (base.val + j * 16)).take 16 := by
      intro j hj
      by_cases hjlo : j = lo.val
      · subst hjlo
        have : acc1.val[lo.val]'(by rw [acc1.property]; omega) = Array.from sub.val hsub_len := by
          simp [acc1, List.getElem_set_self]
        rw [this, Array.from_val, hsub_val]
        have heq1 : i2.val = base.val + lo.val * 16 := by omega
        have heq2 : i5.val - i2.val = 16 := by omega
        rw [heq2, heq1]
      · have hjlt : j < lo.val := by omega
        have : acc1.val[j]'(by rw [acc1.property]; omega) = acc.val[j]'(by rw [acc.property]; omega) := by
          simp [acc1, List.getElem_set_ne (Ne.symm hjlo)]
        rw [this]
        exact hpre j hjlt
    obtain ⟨res, hloop, hget⟩ := ih lo' (by omega) (by omega) acc1 hpre1
    refine ⟨res, ?_, hget⟩
    rw [loop]
    dsimp only
    simp [hnext, bind_ok]
    have hmut : Aeneas.Std.Mono.ha_index_mut_usize acc lo =
        ok (acc.val[lo.val]'hidx, fun v => acc.set lo v) := by
      unfold Aeneas.Std.Mono.ha_index_mut_usize Array.index_mut_usize Array.index_usize
      simp [List.getElem?_eq_getElem hidx]
    have hstep : (do
        let (s, back2) ← Aeneas.Std.Mono.ha_as_mut_slice (acc.val[lo.val]'hidx)
        let s2 ← Aeneas.Std.Mono.slice_copy_from_slice s sub
        ok (@ControlFlow.cont _ (Array (Array Std.U8 16#usize) N)
          (({ start := lo', «end» := N } : core.ops.range.Range Std.Usize),
           acc.set lo (back2 s2)))) =
        ok (@ControlFlow.cont _ (Array (Array Std.U8 16#usize) N)
          (({ start := lo', «end» := N } : core.ops.range.Range Std.Usize), acc1)) := by
      unfold Aeneas.Std.Mono.ha_as_mut_slice Aeneas.Std.Mono.slice_copy_from_slice
        core.slice.Slice.copy_from_slice Array.to_slice_mut
      have hlen_eq : (acc.val[lo.val]'hidx).to_slice.len = sub.len := by
        apply UScalar.eq_of_val_eq
        simp [Slice.len, Array.to_slice, Slice.from_val, hsub_len, (acc.val[lo.val]'hidx).property]
      simp [bind_ok, hlen_eq, acc1]
      congr 1
      apply (Array.eq_iff _ _).mpr
      unfold Array.from_slice
      split_ifs
      simp [Array.from_val]
    simp [hmut, bind_ok, hm1, ha1, ha2, hm2, ha3, hsub, hstep]
    exact hloop

/-- Variant of chunk16_loop_spec with base = 0 and no base+ addition (for WotsSig). -/
private theorem chunk16_loop_zero_spec {N : Usize} (sl : Slice Std.U8)
    (_hN : N.val ≤ 64) (hbound : N.val * 16 ≤ sl.val.length)
    (lo : Usize) (hlo : lo.val ≤ N.val) (acc : Array (Array Std.U8 16#usize) N)
    (hpre : ∀ j, (hj : j < lo.val) → (acc.val[j]'(by rw [acc.property]; omega)).val =
      (sl.val.drop (j * 16)).take 16) :
    ∃ res : Array (Array Std.U8 16#usize) N,
      loop (fun (iter0, sig0) => do
        let (o, iter1) ← Aeneas.Std.Mono.range_next_usize iter0
        match o with
        | none => ok (ControlFlow.done sig0)
        | some i => do
          let (a, back1) ← Aeneas.Std.Mono.ha_index_mut_usize sig0 i
          let (s, back2) ← Aeneas.Std.Mono.ha_as_mut_slice a
          let i1 ← i * 16#usize
          let i2 ← i + 1#usize
          let i3 ← i2 * 16#usize
          let s1 ← Aeneas.Std.Mono.slice_index_range sl { start := i1, «end» := i3 }
          let s2 ← Aeneas.Std.Mono.slice_copy_from_slice s s1
          ok (ControlFlow.cont (iter1, back1 (back2 s2))))
        ({ start := lo, «end» := N }, acc) = ok res ∧
      (res.val.map (·.val)).flatten = sl.val.take (N.val * 16) := by
  suffices ∀ (rem : Nat) (lo : Usize) (hrem : rem = N.val - lo.val) (hlo : lo.val ≤ N.val)
      (acc : Array (Array Std.U8 16#usize) N),
      (∀ j, (hj : j < lo.val) → (acc.val[j]'(by rw [acc.property]; omega)).val =
        (sl.val.drop (j * 16)).take 16) →
      ∃ res : Array (Array Std.U8 16#usize) N,
        loop (fun (iter0, sig0) => do
          let (o, iter1) ← Aeneas.Std.Mono.range_next_usize iter0
          match o with
          | none => ok (ControlFlow.done sig0)
          | some i => do
            let (a, back1) ← Aeneas.Std.Mono.ha_index_mut_usize sig0 i
            let (s, back2) ← Aeneas.Std.Mono.ha_as_mut_slice a
            let i1 ← i * 16#usize
            let i2 ← i + 1#usize
            let i3 ← i2 * 16#usize
            let s1 ← Aeneas.Std.Mono.slice_index_range sl { start := i1, «end» := i3 }
            let s2 ← Aeneas.Std.Mono.slice_copy_from_slice s s1
            ok (ControlFlow.cont (iter1, back1 (back2 s2))))
          ({ start := lo, «end» := N }, acc) = ok res ∧
        (∀ j, (hj : j < N.val) → (res.val[j]'(by rw [res.property]; exact hj)).val =
          (sl.val.drop (j * 16)).take 16) by
    obtain ⟨res, hloop, hget⟩ := this (N.val - lo.val) lo rfl hlo acc hpre
    refine ⟨res, hloop, ?_⟩
    have hmap : res.val.map (·.val) =
        (List.range N.val).map (fun j => (sl.val.drop (0 + j * 16)).take 16) := by
      apply List.ext_getElem
      · simp [res.property]
      · intro j hj1 hj2
        have hjN : j < N.val := by simpa [res.property] using hj1
        simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
        exact hget j hjN
    rw [hmap, flatten_chunks_eq sl.val 0 16 N.val (by omega)]
    simp
  intro rem
  induction rem with
  | zero =>
    intro lo hrem hlo acc hpre
    have hge : ¬ lo.val < N.val := by omega
    refine ⟨acc, ?_, fun j hj => hpre j (by omega)⟩
    rw [loop]
    simp [range_next_ge lo N hge, bind_ok]
  | succ r ih =>
    intro lo hrem hlo acc hpre
    have hlt : lo.val < N.val := by omega
    have h16 : (16#usize).val = 16 := rfl
    have h1 : (1#usize).val = 1 := rfl
    obtain ⟨lo', hnext, hlo'⟩ := range_next_lt lo N hlt
    obtain ⟨i1, hm1, hi1⟩ := usize_mul_ok lo 16#usize (by scalar_tac)
    rw [h16] at hi1
    obtain ⟨i2, ha2, hi2⟩ := usize_add_ok lo 1#usize (by scalar_tac)
    rw [h1] at hi2
    obtain ⟨i3, hm2, hi3⟩ := usize_mul_ok i2 16#usize (by scalar_tac)
    rw [h16] at hi3
    obtain ⟨sub, hsub, hsub_val⟩ := slice_index_range_ok sl i1 i3 (by omega) (by omega)
    have hsub_len : sub.val.length = (16#usize).val := by
      rw [hsub_val, List.length_take, List.length_drop, h16]; omega
    have hidx : lo.val < acc.val.length := by rw [acc.property]; exact hlt
    let acc1 : Array (Array Std.U8 16#usize) N := acc.set lo (Array.from sub.val hsub_len)
    have hpre1 : ∀ j, (hj : j < lo'.val) → (acc1.val[j]'(by rw [acc1.property]; omega)).val =
        (sl.val.drop (j * 16)).take 16 := by
      intro j hj
      by_cases hjlo : j = lo.val
      · subst hjlo
        have : acc1.val[lo.val]'(by rw [acc1.property]; omega) = Array.from sub.val hsub_len := by
          simp [acc1, List.getElem_set_self]
        rw [this, Array.from_val, hsub_val]
        have heq1 : i1.val = lo.val * 16 := by omega
        have heq2 : i3.val - i1.val = 16 := by omega
        rw [heq2, heq1]
      · have hjlt : j < lo.val := by omega
        have : acc1.val[j]'(by rw [acc1.property]; omega) = acc.val[j]'(by rw [acc.property]; omega) := by
          simp [acc1, List.getElem_set_ne (Ne.symm hjlo)]
        rw [this]
        exact hpre j hjlt
    obtain ⟨res, hloop, hget⟩ := ih lo' (by omega) (by omega) acc1 hpre1
    refine ⟨res, ?_, hget⟩
    rw [loop]
    dsimp only
    simp [hnext, bind_ok]
    have hmut : Aeneas.Std.Mono.ha_index_mut_usize acc lo =
        ok (acc.val[lo.val]'hidx, fun v => acc.set lo v) := by
      unfold Aeneas.Std.Mono.ha_index_mut_usize Array.index_mut_usize Array.index_usize
      simp [List.getElem?_eq_getElem hidx]
    have hstep : (do
        let (s, back2) ← Aeneas.Std.Mono.ha_as_mut_slice (acc.val[lo.val]'hidx)
        let s2 ← Aeneas.Std.Mono.slice_copy_from_slice s sub
        ok (@ControlFlow.cont _ (Array (Array Std.U8 16#usize) N)
          (({ start := lo', «end» := N } : core.ops.range.Range Std.Usize),
           acc.set lo (back2 s2)))) =
        ok (@ControlFlow.cont _ (Array (Array Std.U8 16#usize) N)
          (({ start := lo', «end» := N } : core.ops.range.Range Std.Usize), acc1)) := by
      unfold Aeneas.Std.Mono.ha_as_mut_slice Aeneas.Std.Mono.slice_copy_from_slice
        core.slice.Slice.copy_from_slice Array.to_slice_mut
      have hlen_eq : (acc.val[lo.val]'hidx).to_slice.len = sub.len := by
        apply UScalar.eq_of_val_eq
        simp [Slice.len, Array.to_slice, Slice.from_val, hsub_len, (acc.val[lo.val]'hidx).property]
      simp [bind_ok, hlen_eq, acc1]
      congr 1
      apply (Array.eq_iff _ _).mpr
      unfold Array.from_slice
      split_ifs
      simp [Array.from_val]
    simp [hmut, bind_ok, hm1, ha2, hm2, hsub, hstep]
    exact hloop

/-- Generic outer try_from loop (used by ForsSignature and HypertreeSig). -/
private theorem outer_try_from_loop_spec {T : Type} {N : Usize}
    (W : Usize) (toBytes : T → List Std.U8) (sl : Slice Std.U8)
    (body : core.ops.range.Range Std.Usize × Array T N →
      Result (ControlFlow (core.ops.range.Range Std.Usize × Array T N)
        (core.result.Result (Array T N) Unit)))
    (hdone : ∀ (lo : Usize) (acc : Array T N), ¬ lo.val < N.val →
      body ({ start := lo, «end» := N }, acc) = ok (ControlFlow.done (core.result.Result.Ok acc)))
    (hstep : ∀ (lo : Usize) (acc : Array T N), lo.val < N.val →
      ∃ (lo' : Usize) (v : T),
        lo'.val = lo.val + 1 ∧
        toBytes v = (sl.val.drop (lo.val * W.val)).take W.val ∧
        body ({ start := lo, «end» := N }, acc) =
          ok (ControlFlow.cont ({ start := lo', «end» := N }, acc.set lo v)))
    (hbound : N.val * W.val = sl.val.length)
    (lo : Usize) (hlo : lo.val ≤ N.val) (acc : Array T N)
    (hpre : ∀ j, (hj : j < lo.val) →
      toBytes (acc.val[j]'(by rw [acc.property]; omega)) = (sl.val.drop (j * W.val)).take W.val) :
    ∃ res : Array T N,
      loop body ({ start := lo, «end» := N }, acc) = ok (.Ok res) ∧
      (res.val.map toBytes).flatten = sl.val := by
  suffices ∀ (rem : Nat) (lo : Usize) (hrem : rem = N.val - lo.val) (hlo : lo.val ≤ N.val)
      (acc : Array T N),
      (∀ j, (hj : j < lo.val) →
        toBytes (acc.val[j]'(by rw [acc.property]; omega)) = (sl.val.drop (j * W.val)).take W.val) →
      ∃ res : Array T N,
        loop body ({ start := lo, «end» := N }, acc) = ok (.Ok res) ∧
        (∀ j, (hj : j < N.val) →
          toBytes (res.val[j]'(by rw [res.property]; exact hj)) = (sl.val.drop (j * W.val)).take W.val) by
    obtain ⟨res, hloop, hget⟩ := this (N.val - lo.val) lo rfl hlo acc hpre
    refine ⟨res, hloop, ?_⟩
    have hmap : res.val.map toBytes =
        (List.range N.val).map (fun j => (sl.val.drop (0 + j * W.val)).take W.val) := by
      apply List.ext_getElem
      · simp [res.property]
      · intro j hj1 hj2
        have hjN : j < N.val := by simpa [res.property] using hj1
        simp only [List.getElem_map, List.getElem_range, Nat.zero_add]
        exact hget j hjN
    rw [hmap, flatten_chunks_eq sl.val 0 W.val N.val (by omega)]
    simp [hbound]
  intro rem
  induction rem with
  | zero =>
    intro lo hrem hlo acc hpre
    have hge : ¬ lo.val < N.val := by omega
    refine ⟨acc, ?_, fun j hj => hpre j (by omega)⟩
    rw [loop, hdone lo acc hge, bind_ok]
  | succ r ih =>
    intro lo hrem hlo acc hpre
    have hlt : lo.val < N.val := by omega
    obtain ⟨lo', v, hlo', hv_bytes, hbody⟩ := hstep lo acc hlt
    let acc1 : Array T N := acc.set lo v
    have hpre1 : ∀ j, (hj : j < lo'.val) →
        toBytes (acc1.val[j]'(by rw [acc1.property]; omega)) = (sl.val.drop (j * W.val)).take W.val := by
      intro j hj
      by_cases hjlo : j = lo.val
      · subst hjlo
        have : acc1.val[lo.val]'(by rw [acc1.property]; omega) = v := by
          simp [acc1, List.getElem_set_self]
        rw [this, hv_bytes]
      · have hjlt : j < lo.val := by omega
        have : acc1.val[j]'(by rw [acc1.property]; omega) = acc.val[j]'(by rw [acc.property]; omega) := by
          simp [acc1, List.getElem_set_ne (Ne.symm hjlo)]
        rw [this]
        exact hpre j hjlt
    obtain ⟨res, hloop, hget⟩ := ih lo' (by omega) (by omega) acc1 hpre1
    refine ⟨res, ?_, hget⟩
    rw [loop, hbody, bind_ok]
    exact hloop

/-! ### Component SIZE evaluations and component try_from proofs -/

private theorem usize_16_eq : typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE = 16#usize := by
  unfold typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
private theorem usize_7_eq : typenum.uint.UInt_7.Insts.TypenumMarker_traitsUnsigned.USIZE = 7#usize := by
  unfold typenum.uint.UInt_7.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
private theorem usize_14_eq : typenum.uint.UInt_18.Insts.TypenumMarker_traitsUnsigned.USIZE = 14#usize := by
  unfold typenum.uint.UInt_18.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
private theorem usize_12_eq : typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.USIZE = 12#usize := by
  unfold typenum.uint.UInt_19.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
private theorem usize_9_eq : typenum.uint.UInt_21.Insts.TypenumMarker_traitsUnsigned.USIZE = 9#usize := by
  unfold typenum.uint.UInt_21.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
private theorem usize_7856_eq : typenum.uint.UInt_22.Insts.TypenumMarker_traitsUnsigned.USIZE = 7856#usize := by
  unfold typenum.uint.UInt_22.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
private theorem usize_35_eq : typenum.uint.UInt_23.Insts.TypenumMarker_traitsUnsigned.USIZE = 35#usize := by
  unfold typenum.uint.UInt_23.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl

private theorem fors_mt_size_eq :
    slh_dsa.fors.ForsMTSigShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.SIZE =
      ok 208#usize := by
  unfold slh_dsa.fors.ForsMTSigShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.SIZE
  rw [usize_12_eq, usize_16_eq]
  obtain ⟨c1, hc1, hv1⟩ := usize_mul_ok 12#usize 16#usize (by scalar_tac)
  obtain ⟨c2, hc2, hv2⟩ := usize_add_ok 16#usize c1 (by scalar_tac)
  simp only [hc1, bind_ok, hc2]
  congr 1; apply UScalar.eq_of_val_eq; scalar_tac

private theorem fors_sig_size_eq :
    slh_dsa.fors.ForsSignatureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.SIZE =
      ok 2912#usize := by
  unfold slh_dsa.fors.ForsSignatureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.SIZE
  rw [usize_12_eq, usize_14_eq, usize_16_eq]
  obtain ⟨c1, hc1, hv1⟩ := usize_add_ok 12#usize 1#usize (by scalar_tac)
  obtain ⟨c2, hc2, hv2⟩ := usize_mul_ok 14#usize c1 (by scalar_tac)
  obtain ⟨c3, hc3, hv3⟩ := usize_mul_ok c2 16#usize (by scalar_tac)
  simp only [hc1, bind_ok, hc2, hc3]
  congr 1; apply UScalar.eq_of_val_eq; scalar_tac

private theorem wots_sig_size_eq :
    slh_dsa.wots.WotsSigShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.SIZE =
      ok 560#usize := by
  unfold slh_dsa.wots.WotsSigShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.SIZE
  rw [usize_16_eq, usize_35_eq]
  obtain ⟨c1, hc1, hv1⟩ := usize_mul_ok 16#usize 35#usize (by scalar_tac)
  rw [hc1]; congr 1; apply UScalar.eq_of_val_eq; scalar_tac

private theorem xmss_sig_size_eq :
    slh_dsa.xmss.XmssSigShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.SIZE =
      ok 704#usize := by
  unfold slh_dsa.xmss.XmssSigShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.SIZE
  rw [wots_sig_size_eq, usize_9_eq, usize_16_eq]
  obtain ⟨c1, hc1, hv1⟩ := usize_mul_ok 9#usize 16#usize (by scalar_tac)
  obtain ⟨c2, hc2, hv2⟩ := usize_add_ok 560#usize c1 (by scalar_tac)
  simp only [hc1, bind_ok, hc2]
  congr 1; apply UScalar.eq_of_val_eq; scalar_tac

private theorem ht_sig_size_eq :
    slh_dsa.hypertree.HypertreeSigShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.SIZE =
      ok 4928#usize := by
  unfold slh_dsa.hypertree.HypertreeSigShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.SIZE
  rw [xmss_sig_size_eq, usize_7_eq]
  obtain ⟨c1, hc1, hv1⟩ := usize_mul_ok 704#usize 7#usize (by scalar_tac)
  simp only [bind_ok, hc1]
  congr 1; apply UScalar.eq_of_val_eq; scalar_tac

private theorem slice_index_range_to_ok (sl : Slice Std.U8) (hi : Usize) (hhi : hi.val ≤ sl.val.length) :
    ∃ sub : Slice Std.U8,
      Aeneas.Std.Mono.slice_index_range_to sl { «end» := hi } = ok sub ∧
      sub.val = sl.val.take hi.val := by
  unfold Aeneas.Std.Mono.slice_index_range_to core.slice.index.SliceIndexRangeToUsizeSlice.index
  simp only [hhi, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  rw [Slice.from_val]
  simp [List.slice]

private theorem ha_clone_from_slice_ok {N : Usize} (sl : Slice Std.U8) (hlen : sl.val.length = N.val) :
    ∃ a : Array Std.U8 N,
      Aeneas.Std.Mono.ha_clone_from_slice sl = ok a ∧
      a.val = sl.val := by
  unfold Aeneas.Std.Mono.ha_clone_from_slice
  rw [cloneListLen_u8]
  simp only [bind_ok, hlen, ↓reduceDIte]
  exact ⟨_, rfl, Array.from_val _ _⟩

private theorem slice_len_bne_false (sl : Slice Std.U8) (n : Usize) (h : sl.val.length = n.val) :
    (Slice.len sl != n) = false := by
  have heq : Slice.len sl = n := UScalar.eq_of_val_eq (by simpa [Slice.len] using h)
  simp [heq]

private theorem ha_default_array_ok {T : Type} {N : Usize} [Aeneas.Std.Mono.MonoDefault T]
    (h : ∃ d : T, Aeneas.Std.Mono.MonoDefault.default = ok d) :
    ∃ a : Array T N, Aeneas.Std.Mono.ha_default = ok a := by
  obtain ⟨d, hd⟩ := h
  refine ⟨Array.repeat N d, ?_⟩
  change (do let x ← Aeneas.Std.Mono.MonoDefault.default (T := T); ok (Array.repeat N x)) = _
  simp [hd]

private theorem default_u8_ok : ∃ d : Std.U8, Aeneas.Std.Mono.MonoDefault.default = ok d :=
  ⟨0#u8, rfl⟩

private theorem default_arr16_ok :
    ∃ d : Array Std.U8 16#usize, Aeneas.Std.Mono.MonoDefault.default = ok d :=
  ha_default_array_ok default_u8_ok

private theorem default_fors_mt_ok :
    ∃ d : slh_dsa.fors.ForsMTSig, Aeneas.Std.Mono.MonoDefault.default = ok d := by
  obtain ⟨sk, hsk⟩ := default_arr16_ok
  obtain ⟨auth, hauth⟩ := ha_default_array_ok (N := 12#usize) default_arr16_ok
  unfold Aeneas.Std.Mono.ha_default at hauth
  refine ⟨{ sk, auth }, ?_⟩
  change (do let f0 ← Aeneas.Std.Mono.MonoDefault.default
             let f1 ← Aeneas.Std.Mono.MonoDefault.default
             ok ({ sk := f0, auth := f1 } : slh_dsa.fors.ForsMTSig)) = _
  simp [hsk, hauth]

private theorem default_xmss_ok :
    ∃ d : slh_dsa.xmss.XmssSig, Aeneas.Std.Mono.MonoDefault.default = ok d := by
  obtain ⟨w, hw⟩ := ha_default_array_ok (N := 35#usize) default_arr16_ok
  obtain ⟨a, ha⟩ := ha_default_array_ok (N := 9#usize) default_arr16_ok
  unfold Aeneas.Std.Mono.ha_default at hw ha
  refine ⟨{ sig := w, auth := a }, ?_⟩
  change (do let f0 ← Aeneas.Std.Mono.MonoDefault.default
             let f1 ← Aeneas.Std.Mono.MonoDefault.default
             ok ({ sig := f0, auth := f1 } : slh_dsa.xmss.XmssSig)) = _
  simp [hw, ha]

private theorem fors_mt_try_from_len208 (sl : Slice Std.U8) (hlen : sl.val.length = 208) :
    ∃ t : slh_dsa.fors.ForsMTSig,
      slh_dsa.fors.ForsMTSig.Insts.CoreConvertTryFromSharedSliceU8.try_from sl = ok (.Ok t) ∧
      forsTreeBytesList t = sl.val := by
  unfold slh_dsa.fors.ForsMTSig.Insts.CoreConvertTryFromSharedSliceU8.try_from
  rw [fors_mt_size_eq, usize_16_eq, usize_12_eq]
  have hneq : (Slice.len sl != 208#usize) = false := slice_len_bne_false sl 208#usize hlen
  obtain ⟨sks, hsks, hsks_val⟩ := slice_index_range_to_ok sl 16#usize (by change 16 ≤ _; omega)
  have hsks_len : sks.val.length = (16#usize).val := by
    rw [hsks_val, List.length_take]; change min 16 sl.val.length = 16; omega
  obtain ⟨sk, hsk, hsk_val⟩ := ha_clone_from_slice_ok sks hsks_len
  obtain ⟨auth0, hauth0⟩ := ha_default_array_ok (N := 12#usize) default_arr16_ok
  obtain ⟨auth1, hloop, hauth1_val⟩ :=
    chunk16_loop_spec (N := 12#usize) sl 16#usize (by decide) (by change 16 + 12 * 16 ≤ _; omega)
      0#usize (by decide) auth0 (fun j hj => by simp at hj)
  refine ⟨{ sk, auth := auth1 }, ?_, ?_⟩
  · have hiter : Aeneas.Std.Mono.range_into_iter ({ start := 0#usize, «end» := 12#usize } : core.ops.range.Range Std.Usize) =
        ok { start := 0#usize, «end» := 12#usize } := rfl
    simp only [bind_ok, hneq, Bool.false_eq_true, ↓reduceIte, hsks, hsk, hauth0, hiter]
    have hloop' : slh_dsa.fors.ForsMTSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop
        { start := 0#usize, «end» := 12#usize } sl auth0 = ok auth1 := by
      unfold slh_dsa.fors.ForsMTSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop
        slh_dsa.fors.ForsMTSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop.body
      convert hloop using 2
      funext ⟨iter0, acc0⟩; simp only [usize_16_eq]; rfl
    rw [hloop', bind_ok]
  · simp only [forsTreeBytesList, hsk_val, hsks_val, hauth1_val]
    have h16 : (16#usize).val = 16 := rfl
    have h12 : (12#usize).val = 12 := rfl
    rw [h16, h12]
    have htake : (sl.val.drop 16).take (12 * 16) = sl.val.drop 16 :=
      List.take_of_length_le (by rw [List.length_drop]; omega)
    rw [htake, List.take_append_drop]

private theorem fors_sig_try_from_len2912 (sl : Slice Std.U8) (hlen : sl.val.length = 2912) :
    ∃ f : slh_dsa.fors.ForsSignature,
      slh_dsa.fors.ForsSignature.Insts.CoreConvertTryFromSharedSliceU8.try_from sl = ok (.Ok f) ∧
      forsBytesList f = sl.val := by
  unfold slh_dsa.fors.ForsSignature.Insts.CoreConvertTryFromSharedSliceU8.try_from
  rw [fors_sig_size_eq, usize_14_eq]
  have hneq : (Slice.len sl != 2912#usize) = false := slice_len_bne_false sl 2912#usize hlen
  obtain ⟨sig0, hsig0⟩ := ha_default_array_ok (N := 14#usize) default_fors_mt_ok
  obtain ⟨f, hloop, hf_val⟩ :=
    outer_try_from_loop_spec (N := 14#usize) 208#usize forsTreeBytesList sl
      (fun (iter1, sig1) =>
        slh_dsa.fors.ForsSignature.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop.body sl iter1 sig1)
      (fun lo acc hge => by
        unfold slh_dsa.fors.ForsSignature.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop.body
        simp [range_next_ge lo 14#usize hge, bind_ok])
      (fun lo acc hlt => by
        have h208 : (208#usize).val = 208 := rfl
        have h1 : (1#usize).val = 1 := rfl
        have h14 : (14#usize).val = 14 := rfl
        obtain ⟨lo', hnext, hlo'⟩ := range_next_lt lo 14#usize hlt
        obtain ⟨i2, hm1, hi2⟩ := usize_mul_ok lo 208#usize (by scalar_tac)
        obtain ⟨i3, ha2, hi3⟩ := usize_add_ok lo 1#usize (by scalar_tac)
        obtain ⟨i4, hm2, hi4⟩ := usize_mul_ok i3 208#usize (by scalar_tac)
        rw [h208] at hi2 hi4; rw [h1] at hi3
        obtain ⟨sub, hsub, hsub_val⟩ := slice_index_range_ok sl i2 i4 (by omega) (by omega)
        have hsub_len : sub.val.length = 208 := by rw [hsub_val, List.length_take, List.length_drop]; omega
        obtain ⟨v, hv_ok, hv_bytes⟩ := fors_mt_try_from_len208 sub hsub_len
        have hidx : lo.val < acc.val.length := by rw [acc.property]; exact hlt
        have hmut : Aeneas.Std.Mono.ha_index_mut_usize acc lo = ok (acc.val[lo.val]'hidx, fun val => acc.set lo val) := by
          unfold Aeneas.Std.Mono.ha_index_mut_usize Array.index_mut_usize Array.index_usize
          simp [List.getElem?_eq_getElem hidx]
        refine ⟨lo', v, hlo', ?_, ?_⟩
        · rw [hv_bytes, hsub_val, h208]
          have hd : i4.val - i2.val = 208 := by omega
          rw [hd, hi2]
        · obtain ⟨i2_1, ha_i2_add, hi2_1⟩ := usize_add_ok i2 208#usize (by scalar_tac)
          rw [h208] at hi2_1
          have hi2_1_eq : i2_1 = i4 :=
            UScalar.eq_of_val_eq (by rw [hi2_1, hi4, hi3, hi2]; ring)
          subst hi2_1_eq
          unfold slh_dsa.fors.ForsSignature.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop.body
          simp [hnext, bind_ok, fors_mt_size_eq, hm1, ha_i2_add, hsub, hv_ok, hmut])
      (by change 14 * 208 = _; omega) 0#usize (by decide) sig0 (fun j hj => by simp at hj)
  refine ⟨f, ?_, hf_val⟩
  have hiter : Aeneas.Std.Mono.range_into_iter ({ start := 0#usize, «end» := 14#usize } : core.ops.range.Range Std.Usize) =
      ok { start := 0#usize, «end» := 14#usize } := rfl
  simp only [bind_ok, hneq, Bool.false_eq_true, ↓reduceIte, hsig0, hiter]
  unfold slh_dsa.fors.ForsSignature.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop
  exact hloop

private theorem wots_sig_try_from_len560 (sl : Slice Std.U8) (hlen : sl.val.length = 560) :
    ∃ w : slh_dsa.wots.WotsSig,
      slh_dsa.wots.WotsSig.Insts.CoreConvertTryFromSharedSliceU8.try_from sl = ok (.Ok w) ∧
      (w.val.map (·.val)).flatten = sl.val := by
  unfold slh_dsa.wots.WotsSig.Insts.CoreConvertTryFromSharedSliceU8.try_from
  rw [wots_sig_size_eq, usize_35_eq]
  have hneq : (Slice.len sl != 560#usize) = false := slice_len_bne_false sl 560#usize hlen
  obtain ⟨sig0, hsig0⟩ := ha_default_array_ok (N := 35#usize) default_arr16_ok
  obtain ⟨w, hloop, hw_val⟩ :=
    chunk16_loop_zero_spec (N := 35#usize) sl (by decide) (by change 35 * 16 ≤ _; omega)
      0#usize (by decide) sig0 (fun j hj => by simp at hj)
  refine ⟨w, ?_, ?_⟩
  · have hiter : Aeneas.Std.Mono.range_into_iter ({ start := 0#usize, «end» := 35#usize } : core.ops.range.Range Std.Usize) =
        ok { start := 0#usize, «end» := 35#usize } := rfl
    simp only [bind_ok, hneq, Bool.false_eq_true, ↓reduceIte, hsig0, hiter]
    have hloop' : slh_dsa.wots.WotsSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop
        { start := 0#usize, «end» := 35#usize } sl sig0 = ok w := by
      unfold slh_dsa.wots.WotsSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop
        slh_dsa.wots.WotsSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop.body
      convert hloop using 2
      funext ⟨iter0, acc0⟩; simp only [usize_16_eq]; rfl
    rw [hloop', bind_ok]
  · rw [hw_val]
    have h35 : (35#usize).val = 35 := rfl
    rw [h35]
    exact List.take_of_length_le (by omega)

private theorem xmss_sig_try_from_len704 (sl : Slice Std.U8) (hlen : sl.val.length = 704) :
    ∃ x : slh_dsa.xmss.XmssSig,
      slh_dsa.xmss.XmssSig.Insts.CoreConvertTryFromSharedSliceU8.try_from sl = ok (.Ok x) ∧
      xmssBytesList x = sl.val := by
  unfold slh_dsa.xmss.XmssSig.Insts.CoreConvertTryFromSharedSliceU8.try_from
  rw [xmss_sig_size_eq, wots_sig_size_eq, usize_9_eq]
  have hneq : (Slice.len sl != 704#usize) = false := slice_len_bne_false sl 704#usize hlen
  obtain ⟨ws, hws, hws_val⟩ := slice_index_range_to_ok sl 560#usize (by change 560 ≤ _; omega)
  have hws_len : ws.val.length = 560 := by
    rw [hws_val, List.length_take]; change min 560 sl.val.length = 560; omega
  obtain ⟨w, hw, hw_val⟩ := wots_sig_try_from_len560 ws hws_len
  obtain ⟨auth0, hauth0⟩ := ha_default_array_ok (N := 9#usize) default_arr16_ok
  obtain ⟨auth1, hloop, hauth1_val⟩ :=
    chunk16_loop_spec (N := 9#usize) sl 560#usize (by decide) (by change 560 + 9 * 16 ≤ _; omega)
      0#usize (by decide) auth0 (fun j hj => by simp at hj)
  refine ⟨{ sig := w, auth := auth1 }, ?_, ?_⟩
  · have hbranch : core.result.Result.Insts.CoreOpsTry.branch (core.result.Result.Ok w : core.result.Result slh_dsa.wots.WotsSig Unit) =
        ok (core.ops.control_flow.ControlFlow.Continue w) := rfl
    have hiter : Aeneas.Std.Mono.range_into_iter ({ start := 0#usize, «end» := 9#usize } : core.ops.range.Range Std.Usize) =
        ok { start := 0#usize, «end» := 9#usize } := rfl
    simp only [bind_ok, hneq, Bool.false_eq_true, ↓reduceIte, hws, hw, hbranch, hauth0, hiter]
    have hloop' : slh_dsa.xmss.XmssSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop
        560#usize { start := 0#usize, «end» := 9#usize } sl auth0 = ok auth1 := by
      unfold slh_dsa.xmss.XmssSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop
        slh_dsa.xmss.XmssSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop.body
      convert hloop using 2
      funext ⟨iter0, acc0⟩; simp only [usize_16_eq]; rfl
    rw [hloop', bind_ok]
  · simp only [xmssBytesList, hw_val, hws_val, hauth1_val]
    have h560 : (560#usize).val = 560 := rfl
    have h9 : (9#usize).val = 9 := rfl
    rw [h560, h9]
    have htake : (sl.val.drop 560).take (9 * 16) = sl.val.drop 560 :=
      List.take_of_length_le (by rw [List.length_drop]; omega)
    rw [htake, List.take_append_drop]

private theorem ht_sig_try_from_len4928 (sl : Slice Std.U8) (hlen : sl.val.length = 4928) :
    ∃ ht : slh_dsa.hypertree.HypertreeSig,
      slh_dsa.hypertree.HypertreeSig.Insts.CoreConvertTryFromSharedSliceU8.try_from sl = ok (.Ok ht) ∧
      htBytesList ht = sl.val := by
  unfold slh_dsa.hypertree.HypertreeSig.Insts.CoreConvertTryFromSharedSliceU8.try_from
  rw [ht_sig_size_eq, usize_7_eq]
  have hneq : (Slice.len sl != 4928#usize) = false := slice_len_bne_false sl 4928#usize hlen
  obtain ⟨sig0, hsig0⟩ := ha_default_array_ok (N := 7#usize) default_xmss_ok
  obtain ⟨ht, hloop, hht_val⟩ :=
    outer_try_from_loop_spec (N := 7#usize) 704#usize xmssBytesList sl
      (fun (iter1, sig1) =>
        slh_dsa.hypertree.HypertreeSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop.body sl iter1 sig1)
      (fun lo acc hge => by
        unfold slh_dsa.hypertree.HypertreeSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop.body
        simp [range_next_ge lo 7#usize hge, bind_ok])
      (fun lo acc hlt => by
        have h704 : (704#usize).val = 704 := rfl
        have h1 : (1#usize).val = 1 := rfl
        have h7 : (7#usize).val = 7 := rfl
        obtain ⟨lo', hnext, hlo'⟩ := range_next_lt lo 7#usize hlt
        obtain ⟨i2, hm1, hi2⟩ := usize_mul_ok lo 704#usize (by scalar_tac)
        obtain ⟨i3, ha2, hi3⟩ := usize_add_ok lo 1#usize (by scalar_tac)
        obtain ⟨i4, hm2, hi4⟩ := usize_mul_ok i3 704#usize (by scalar_tac)
        rw [h704] at hi2 hi4; rw [h1] at hi3
        obtain ⟨sub, hsub, hsub_val⟩ := slice_index_range_ok sl i2 i4 (by omega) (by omega)
        have hsub_len : sub.val.length = 704 := by rw [hsub_val, List.length_take, List.length_drop]; omega
        obtain ⟨v, hv_ok, hv_bytes⟩ := xmss_sig_try_from_len704 sub hsub_len
        have hidx : lo.val < acc.val.length := by rw [acc.property]; exact hlt
        have hmut : Aeneas.Std.Mono.ha_index_mut_usize acc lo = ok (acc.val[lo.val]'hidx, fun val => acc.set lo val) := by
          unfold Aeneas.Std.Mono.ha_index_mut_usize Array.index_mut_usize Array.index_usize
          simp [List.getElem?_eq_getElem hidx]
        refine ⟨lo', v, hlo', ?_, ?_⟩
        · rw [hv_bytes, hsub_val, h704]
          have hd : i4.val - i2.val = 704 := by omega
          rw [hd, hi2]
        · obtain ⟨i2_1, ha_i2_add, hi2_1⟩ := usize_add_ok i2 704#usize (by scalar_tac)
          rw [h704] at hi2_1
          have hi2_1_eq : i2_1 = i4 :=
            UScalar.eq_of_val_eq (by rw [hi2_1, hi4, hi3, hi2]; ring)
          subst hi2_1_eq
          unfold slh_dsa.hypertree.HypertreeSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop.body
          simp [hnext, bind_ok, xmss_sig_size_eq, hm1, ha_i2_add, hsub, hv_ok, hmut])
      (by change 7 * 704 = _; omega) 0#usize (by decide) sig0 (fun j hj => by simp at hj)
  refine ⟨ht, ?_, hht_val⟩
  have hiter : Aeneas.Std.Mono.range_into_iter ({ start := 0#usize, «end» := 7#usize } : core.ops.range.Range Std.Usize) =
      ok { start := 0#usize, «end» := 7#usize } := rfl
  simp only [bind_ok, hneq, Bool.false_eq_true, ↓reduceIte, hsig0, hiter]
  unfold slh_dsa.hypertree.HypertreeSig.Insts.CoreConvertTryFromSharedSliceU8.try_from_loop
  exact hloop

private theorem slice_split_at_ok (sl : Slice Std.U8) (mid : Usize) (hle : mid.val ≤ sl.val.length) :
    ∃ a b : Slice Std.U8,
      core.slice.Slice.split_at sl mid = ok (a, b) ∧
      a.val = sl.val.take mid.val ∧
      b.val = sl.val.drop mid.val := by
  unfold core.slice.Slice.split_at
  simp only [hle, ↓reduceDIte, List.splitAt_eq]
  exact ⟨_, _, rfl, Slice.from_val _ _, Slice.from_val _ _⟩

private theorem shake128s_sig_try_from_len7856 (sl : Slice Std.U8) (hlen : sl.val.length = 7856) :
    ∃ sig : slh_dsa.signature_encoding.Signature,
      shake128s_sig_try_from sl = ok (.Ok sig) ∧
      sigBytesList sig = sl.val := by
  unfold shake128s_sig_try_from
    slh_dsa.signature_encoding.Signature.Insts.CoreConvertTryFromSharedSliceU8.try_from
  rw [usize_7856_eq, usize_16_eq]
  have hneq : (Slice.len sl != 7856#usize) = false := slice_len_bne_false sl 7856#usize hlen
  obtain ⟨rand_s, rest_s, hsplit1, hrand_s, hrest_s⟩ :=
    slice_split_at_ok sl 16#usize (by change 16 ≤ _; omega)
  have hrand_len : rand_s.val.length = (16#usize).val := by
    rw [hrand_s, List.length_take]; change min 16 sl.val.length = 16; omega
  obtain ⟨rand, hrand, hrand_val⟩ := ha_clone_from_slice_ok rand_s hrand_len
  have hrest_len : rest_s.val.length = 7840 := by
    rw [hrest_s, List.length_drop]; change sl.val.length - 16 = 7840; omega
  obtain ⟨fors_s, ht_s, hsplit2, hfors_s, hht_s⟩ :=
    slice_split_at_ok rest_s 2912#usize (by change 2912 ≤ _; omega)
  have hfors_len : fors_s.val.length = 2912 := by
    rw [hfors_s, List.length_take]; change min 2912 rest_s.val.length = 2912; omega
  have hht_len : ht_s.val.length = 4928 := by
    rw [hht_s, List.length_drop]; change rest_s.val.length - 2912 = 4928; omega
  obtain ⟨fors_sig, hfors, hfors_val⟩ := fors_sig_try_from_len2912 fors_s hfors_len
  obtain ⟨ht_sig, hht, hht_val⟩ := ht_sig_try_from_len4928 ht_s hht_len
  refine ⟨{ randomizer := rand, fors_sig, ht_sig }, ?_, ?_⟩
  · simp [hneq, hsplit1, bind_ok, hrand, fors_sig_size_eq, hsplit2, hfors, hht]
  · simp only [sigBytesList, hrand_val, hrand_s, hfors_val, hfors_s, hht_val, hht_s, hrest_s]
    have h16 : (16#usize).val = 16 := rfl
    have h2912 : (2912#usize).val = 2912 := rfl
    rw [h16, h2912, List.take_append_drop, List.take_append_drop]

private theorem arrayToBytes_injective {N : Usize} {a b : Array Std.U8 N}
    (h : arrayToBytes a = arrayToBytes b) : a = b := by
  apply (Array.eq_iff a b).mpr
  apply list_map_u8ToByte_injective
  have hv : (arrayToBytes a).toList = (arrayToBytes b).toList := congrArg Vector.toList h
  simpa [arrayToBytes] using hv

private theorem toVcvioSig_injective {s1 s2 : slh_dsa.signature_encoding.Signature}
    (h : toVcvioSig s1 = toVcvioSig s2) : s1 = s2 := by
  cases s1 with | mk r1 f1 h1 =>
  cases s2 with | mk r2 f2 h2 =>
  simp only [slh_dsa.signature_encoding.Signature.mk.injEq]
  have hr : r1 = r2 := arrayToBytes_injective (congrArg (·.randomness) h)
  have hf_v : toVcvioFors f1 = toVcvioFors f2 := congrArg (·.fors) h
  have hh_v : toVcvioHt h1 = toVcvioHt h2 := congrArg (·.hypertree) h
  refine ⟨hr, ?_, ?_⟩
  · apply (Array.eq_iff f1 f2).mpr
    apply List.ext_getElem (by rw [f1.property, f2.property])
    intro i hi1 hi2
    have hi14 : i < 14 := by rwa [f1.property] at hi1
    have ht : toVcvioForsTree (f1.val[i]'hi1) = toVcvioForsTree (f2.val[i]'hi2) := by
      have h' := congrArg (fun v => v[i]'hi14) hf_v
      exact (Vector.getElem_ofFn _).symm.trans (h'.trans (Vector.getElem_ofFn _))
    cases hfi1 : f1.val[i]'hi1 with | mk sk1 a1 =>
    cases hfi2 : f2.val[i]'hi2 with | mk sk2 a2 =>
    rw [hfi1, hfi2] at ht
    simp only [slh_dsa.fors.ForsMTSig.mk.injEq]
    refine ⟨arrayToBytes_injective (congrArg (·.sk) ht), ?_⟩
    apply (Array.eq_iff a1 a2).mpr
    apply List.ext_getElem (by rw [a1.property, a2.property])
    intro j hj1 hj2
    have hj12 : j < 12 := by rwa [a1.property] at hj1
    have ha := congrArg (fun t => t.auth[j]'hj12) ht
    exact arrayToBytes_injective ((Vector.getElem_ofFn _).symm.trans (ha.trans (Vector.getElem_ofFn _)))
  · apply (Array.eq_iff h1 h2).mpr
    apply List.ext_getElem (by rw [h1.property, h2.property])
    intro i hi1 hi2
    have hi7 : i < 7 := by rwa [h1.property] at hi1
    have hx : toVcvioXmss (h1.val[i]'hi1) = toVcvioXmss (h2.val[i]'hi2) := by
      have h' := congrArg (fun v => v[i]'hi7) hh_v
      exact (Vector.getElem_ofFn _).symm.trans (h'.trans (Vector.getElem_ofFn _))
    cases hhi1 : h1.val[i]'hi1 with | mk w1 a1 =>
    cases hhi2 : h2.val[i]'hi2 with | mk w2 a2 =>
    rw [hhi1, hhi2] at hx
    simp only [slh_dsa.xmss.XmssSig.mk.injEq]
    refine ⟨?_, ?_⟩
    · apply (Array.eq_iff w1 w2).mpr
      apply List.ext_getElem (by rw [w1.property, w2.property])
      intro j hj1 hj2
      have hj35 : j < 35 := by rwa [w1.property] at hj1
      have hw := congrArg (fun x => x.wots[j]'hj35) hx
      exact arrayToBytes_injective ((Vector.getElem_ofFn _).symm.trans (hw.trans (Vector.getElem_ofFn _)))
    · apply (Array.eq_iff a1 a2).mpr
      apply List.ext_getElem (by rw [a1.property, a2.property])
      intro j hj1 hj2
      have hj9 : j < 9 := by rwa [a1.property] at hj1
      have ha := congrArg (fun x => x.auth[j]'hj9) hx
      exact arrayToBytes_injective ((Vector.getElem_ofFn _).symm.trans (ha.trans (Vector.getElem_ofFn _)))

/-- 27. Extracted shake128s_sig_try_from never panics (never returns fail) on any input slice. -/
theorem shake128s_sig_try_from_panic_free (s : Slice Std.U8) :
    ∃ r, shake128s_sig_try_from s = ok r := by
  by_cases hlen : s.val.length = 7856
  · obtain ⟨sig, hok, _⟩ := shake128s_sig_try_from_len7856 s hlen
    exact ⟨.Ok sig, hok⟩
  · exact ⟨.Err (), SlhDsaExtracted.Proofs.shake128s_sig_try_from_bad_len s hlen⟩

/-- 28. Extracted shake128s_sig_try_from agrees exactly with VCVio's decodeApprovedSignature
    for SLH-DSA-SHAKE-128s. -/
theorem shake128s_sig_try_from_refines_vcvio
    (s : Slice Std.U8) (sig : slh_dsa.signature_encoding.Signature) :
    shake128s_sig_try_from s = ok (.Ok sig) ↔
      decodeApprovedSignature .SLHDSA_SHAKE_128s (sliceToBytes s) = .ok (toVcvioSig sig) := by
  rw [decodeApprovedSignature,
      decodeSignature_eq_ok_iff FipsParameterSet.SLHDSA_SHAKE_128s.validatedParams
        (approvedWireCodec .SLHDSA_SHAKE_128s) (sliceToBytes s) (toVcvioSig sig)]
  change shake128s_sig_try_from s = ok (.Ok sig) ↔
    sliceToBytes s = encodeApprovedSignature .SLHDSA_SHAKE_128s (toVcvioSig sig)
  rw [encodeApprovedSignature_shake128s]
  constructor
  · intro hok
    by_cases hlen : s.val.length = 7856
    · obtain ⟨sig', hok', hbytes'⟩ := shake128s_sig_try_from_len7856 s hlen
      rw [hok'] at hok
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at hok
      subst hok
      simp only [sliceToBytes, hbytes']
    · rw [SlhDsaExtracted.Proofs.shake128s_sig_try_from_bad_len s hlen] at hok
      simp only [Result.ok.injEq] at hok
      cases hok
  · intro hbytes
    have hval : s.val = sigBytesList sig := list_map_u8ToByte_injective hbytes
    have hlen : s.val.length = 7856 := by
      have hlen_enc := encodeApprovedSignature_length .SLHDSA_SHAKE_128s (toVcvioSig sig)
      rw [encodeApprovedSignature_shake128s, List.length_map] at hlen_enc
      rw [hval]
      exact hlen_enc
    obtain ⟨sig', hok', hbytes'⟩ := shake128s_sig_try_from_len7856 s hlen
    have henc : encodeApprovedSignature .SLHDSA_SHAKE_128s (toVcvioSig sig') =
        encodeApprovedSignature .SLHDSA_SHAKE_128s (toVcvioSig sig) := by
      rw [encodeApprovedSignature_shake128s, encodeApprovedSignature_shake128s, hbytes', hval]
    have hvcv : toVcvioSig sig' = toVcvioSig sig := by
      have h1 := (decodeSignature_eq_ok_iff FipsParameterSet.SLHDSA_SHAKE_128s.validatedParams
        (approvedWireCodec .SLHDSA_SHAKE_128s)
        (encodeApprovedSignature .SLHDSA_SHAKE_128s (toVcvioSig sig')) (toVcvioSig sig')).mpr rfl
      have h2 := (decodeSignature_eq_ok_iff FipsParameterSet.SLHDSA_SHAKE_128s.validatedParams
        (approvedWireCodec .SLHDSA_SHAKE_128s)
        (encodeApprovedSignature .SLHDSA_SHAKE_128s (toVcvioSig sig)) (toVcvioSig sig)).mpr rfl
      rw [henc] at h1
      rw [h1] at h2
      exact Except.ok.inj h2
    have heq : sig' = sig := toVcvioSig_injective hvcv
    rwa [heq] at hok'

/-- 29. Extracted shake128s_sig_try_from rejects s iff VCVio's decodeApprovedSignature rejects. -/
theorem shake128s_sig_try_from_rejects_iff_vcvio (s : Slice Std.U8) :
    shake128s_sig_try_from s = ok (.Err ()) ↔
      (decodeApprovedSignature .SLHDSA_SHAKE_128s (sliceToBytes s)).isOk = false := by
  by_cases hlen : s.val.length = 7856
  · obtain ⟨sig, hok, _⟩ := shake128s_sig_try_from_len7856 s hlen
    have hvcv := (shake128s_sig_try_from_refines_vcvio s sig).mp hok
    rw [hok, hvcv]
    simp [Except.isOk, Except.toBool]
  · rw [SlhDsaExtracted.Proofs.shake128s_sig_try_from_bad_len s hlen]
    simp only [true_iff]
    cases hdec : decodeApprovedSignature .SLHDSA_SHAKE_128s (sliceToBytes s) with
    | error _ => rfl
    | ok sig =>
      exfalso
      have hlen_eq : (sliceToBytes s).length = 7856 := by
        have h := (decodeSignature_eq_ok_iff FipsParameterSet.SLHDSA_SHAKE_128s.validatedParams
          (approvedWireCodec .SLHDSA_SHAKE_128s) (sliceToBytes s) sig).mp hdec
        rw [h]
        exact encodeApprovedSignature_length .SLHDSA_SHAKE_128s sig
      simp [sliceToBytes] at hlen_eq
      exact hlen hlen_eq

end SlhDsaExtracted.DecodeSpec

