module
public import LatticeCrypto.MLDSA.Concrete.Encoding
public import Mathlib.Data.Nat.Digits.Defs
import all LatticeCrypto.MLDSA.Concrete.Encoding

/-!
# VCVio Encoding Unpacking Lemmas

Bridges VCVio's private `unpackNatArray` / `bytesToBits` helpers inside
`LatticeCrypto.MLDSA.Concrete.Encoding` to public coefficient-wise formulas for
`simpleBitUnpackPoly` and `bitUnpackPoly`, without modifying VCVio.
-/

public section

namespace MlDsaExtracted.VcvioEncodingBridge

open MLDSA MLDSA.Concrete

/-- Bit `j` of byte `b` as a `Nat` in `{0, 1}`. -/
def byteBit (b : UInt8) (j : Nat) : Nat :=
  ((b >>> j.toUInt8) &&& 1).toNat

/-- Coefficient-wise formula for `simpleBitUnpackPoly`. -/
theorem simpleBitUnpackPoly_get (bytes : ByteArray) (b : Nat) (i : Fin ringDegree)
    (hlen : (i.val + 1) * simpleWidth b ≤ bytes.size * 8) :
    (simpleBitUnpackPoly bytes b).get i =
      ((Nat.ofDigits 2 (List.ofFn fun j : Fin (simpleWidth b) =>
        byteBit (getByteD bytes ((i.val * simpleWidth b + j.val) / 8))
          ((i.val * simpleWidth b + j.val) % 8)) : Nat) : Coeff) := by
  unfold simpleBitUnpackPoly
  dsimp only
  rw [Vector.get_ofFn]
  apply congrArg (fun n : Nat => (n : Coeff))
  have hi_sz : i.val < (unpackNatArray ringDegree (simpleWidth b) bytes).size := by
    rw [unpackNatArray_size]; exact i.isLt
  rw [array_getD_eq_getElem _ _ hi_sz, unpackNatArray_getElem]
  congr 1; congr 1; funext j
  have hbit : i.val * simpleWidth b + j.val < (bytesToBits bytes).size := by
    rw [bytesToBits_size]
    have hmul : (i.val + 1) * simpleWidth b = i.val * simpleWidth b + simpleWidth b := by ring
    have hj := j.isLt
    omega
  rw [array_getD_eq_getElem _ _ hbit, bytesToBits_getElem]
  rfl

/-- Coefficient-wise formula for `bitUnpackPoly`. -/
theorem bitUnpackPoly_get_exact (bytes : ByteArray) (a b : ℤ) (i : Fin ringDegree)
    (hlen : (i.val + 1) * rangeWidth a b ≤ bytes.size * 8) :
    (bitUnpackPoly bytes a b).get i =
      (((b - ((Nat.ofDigits 2 (List.ofFn fun j : Fin (rangeWidth a b) =>
        byteBit (getByteD bytes ((i.val * rangeWidth a b + j.val) / 8))
          ((i.val * rangeWidth a b + j.val) % 8)) : Nat) : ℤ)) : ℤ) : Coeff) := by
  unfold bitUnpackPoly
  dsimp only
  rw [Vector.get_ofFn]
  apply congrArg (fun z : ℤ => (z : Coeff))
  apply congrArg (fun n : Nat => b - (n : ℤ))
  have hi_sz : i.val < (unpackNatArray ringDegree (rangeWidth a b) bytes).size := by
    rw [unpackNatArray_size]; exact i.isLt
  rw [array_getD_eq_getElem _ _ hi_sz, unpackNatArray_getElem]
  congr 1; congr 1; funext j
  have hbit : i.val * rangeWidth a b + j.val < (bytesToBits bytes).size := by
    rw [bytesToBits_size]
    have hmul : (i.val + 1) * rangeWidth a b = i.val * rangeWidth a b + rangeWidth a b := by ring
    have hj := j.isLt
    omega
  rw [array_getD_eq_getElem _ _ hbit, bytesToBits_getElem]
  rfl

/-- Explicit formula for `pkDecode` without exposing private `unpackPolyVector`. -/
theorem pkDecode_eq (p : Params) (bytes : ByteArray) :
    pkDecode p bytes =
      (byteArrayToVector bytes 0 32,
       Vector.ofFn fun i : Fin p.k =>
         polyT1Unpack (sliceByteArray (sliceByteArray bytes 32 (p.k * polyT1PackedBytes))
           (i.val * polyT1PackedBytes) polyT1PackedBytes)) := by
  rfl

/-- Explicit formula for `sigDecode` without exposing private `unpackPolyVector`. -/
theorem sigDecode_eq (p : Params) (bytes : ByteArray) :
    sigDecode p bytes =
      let cLen := p.lambda / 4
      let zLen := p.l * polyZPackedBytes p
      let hLen := p.omega + p.k
      if bytes.size ≠ cLen + zLen + hLen then
        none
      else
        let cTilde := byteArrayToVector bytes 0 cLen
        let zBytes := sliceByteArray bytes cLen zLen
        let z := Vector.ofFn fun i : Fin p.l =>
          polyZUnpack p (sliceByteArray zBytes (i.val * polyZPackedBytes p) (polyZPackedBytes p))
        match hintBitUnpack p (sliceByteArray bytes (cLen + zLen) hLen) with
        | some h => some (cTilde, z, h)
        | none => none := by
  rfl

/-- Size of `simpleBitPackPoly f 15` (ML-DSA-65 `w1` polynomial, 4-bit packing): 128 bytes. -/
theorem simpleBitPackPoly_15_size (f : Rq) :
    (simpleBitPackPoly f 15).size = 128 := by
  unfold simpleBitPackPoly
  rw [packNatArray_eq]
  simp only [bitsToBytes, ByteArray.size, Array.size_ofFn]
  have hlen : (Array.mk (packBitsList (Array.ofFn fun i : Fin ringDegree => (f.get i).val) (simpleWidth 15))).size = 1024 := by
    rw [show ∀ l : List Nat, (Array.mk l).size = l.length from fun _ => rfl, packBitsList_length, Array.size_ofFn]
    decide
  rw [hlen]

/-- Byte-wise formula for `simpleBitPackPoly f 15` (4-bit little-endian packing of 2 coeffs per byte). -/
theorem simpleBitPackPoly_15_getElem (f : Rq) (idx : Nat) (hidx : idx < 128) :
    (simpleBitPackPoly f 15)[idx]'(by rw [simpleBitPackPoly_15_size]; exact hidx) =
      (((f.get ⟨2 * idx, by simp [ringDegree]; omega⟩).val % 16) +
        16 * ((f.get ⟨2 * idx + 1, by simp [ringDegree]; omega⟩).val % 16)).toUInt8 := by
  unfold simpleBitPackPoly
  simp only [packNatArray_eq, bitsToBytes]
  change (Array.ofFn fun i : Fin (((Array.mk (packBitsList (Array.ofFn fun i : Fin ringDegree => (f.get i).val) (simpleWidth 15))).size + 7) / 8) =>
    packByte fun j => (Array.mk (packBitsList (Array.ofFn fun i : Fin ringDegree => (f.get i).val) (simpleWidth 15))).getD (8 * i.val + j.val) 0)[idx]'_ = _
  rw [Array.getElem_ofFn]
  unfold packByte
  have hw : simpleWidth 15 = 4 := by decide
  have hget : ∀ (j : Fin 8),
      (Array.mk (packBitsList (Array.ofFn fun i : Fin ringDegree => (f.get i).val) (simpleWidth 15))).getD
        (8 * idx + j.val) 0 =
      if j.val < 4 then
        ((f.get ⟨2 * idx, by simp [ringDegree]; omega⟩).val / 2 ^ j.val) % 2
      else
        ((f.get ⟨2 * idx + 1, by simp [ringDegree]; omega⟩).val / 2 ^ (j.val - 4)) % 2 := by
    intro j
    rw [hw]
    have hsz : (Array.ofFn fun i : Fin ringDegree => (f.get i).val).size = 256 := by
      simp [ringDegree]
    have hgetD_mk : ∀ (l : List Nat) (k : Nat), (Array.mk l).getD k 0 = l.getD k 0 := by
      intro l k
      by_cases hk : k < l.length
      · simp [Array.getD, hk]
      · simp [Array.getD, hk]
    rw [hgetD_mk]
    by_cases hj : j.val < 4
    · rw [ite_eq_left hj]
      have hidx_eq : 8 * idx + j.val = (2 * idx) * 4 + j.val := by omega
      rw [hidx_eq, packBitsList_getD _ 4 (2 * idx) j.val (by rw [hsz]; omega) hj]
      have hval : (Array.ofFn fun i : Fin ringDegree => (f.get i).val).getD (2 * idx) 0 =
          (f.get ⟨2 * idx, by simp [ringDegree]; omega⟩).val := by
        simp [Array.getD, hsz, show 2 * idx < 256 by omega]
      rw [hval]
    · rw [ite_eq_right hj]
      have hidx_eq : 8 * idx + j.val = (2 * idx + 1) * 4 + (j.val - 4) := by omega
      rw [hidx_eq, packBitsList_getD _ 4 (2 * idx + 1) (j.val - 4) (by rw [hsz]; omega) (by omega)]
      have hval : (Array.ofFn fun i : Fin ringDegree => (f.get i).val).getD (2 * idx + 1) 0 =
          (f.get ⟨2 * idx + 1, by simp [ringDegree]; omega⟩).val := by
        simp [Array.getD, hsz, show 2 * idx + 1 < 256 by omega]
      rw [hval]
  have hdigits :
      Nat.ofDigits 2 (List.ofFn fun j : Fin 8 =>
        (Array.mk (packBitsList (Array.ofFn fun i : Fin ringDegree => (f.get i).val) (simpleWidth 15))).getD
          (8 * idx + j.val) 0) =
      ((f.get ⟨2 * idx, by simp [ringDegree]; omega⟩).val % 16) +
        16 * ((f.get ⟨2 * idx + 1, by simp [ringDegree]; omega⟩).val % 16) := by
    simp only [hget, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, Nat.ofDigits,
      Nat.reduceAdd, Nat.reduceLT, Nat.reduceSub, Nat.reducePow, Nat.div_one, Nat.cast_id, ↓reduceIte]
    generalize (f.get ⟨2 * idx, by simp [ringDegree]; omega⟩).val = a
    generalize (f.get ⟨2 * idx + 1, by simp [ringDegree]; omega⟩).val = b
    omega
  rw [hdigits]

/-- Size of `w1EncodeBytes MLDSA.mldsa65 w1`: 768 bytes. -/
theorem w1EncodeBytes_mldsa65_size (w1 : Vector High MLDSA.mldsa65.k) :
    (w1EncodeBytes MLDSA.mldsa65 w1).size = 768 := by
  have hlist : (w1EncodeBytes MLDSA.mldsa65 w1).data.toList.length = 768 := by
    unfold w1EncodeBytes
    rw [packPolyVector_data_toList]
    rw [List.length_flatten]
    have hw1_len : w1.toList.length = 6 := by
      rw [Vector.length_toList]; rfl
    have hmap : (w1.toList.map fun f => (polyW1Pack MLDSA.mldsa65 f).data.toList).map List.length =
        List.replicate 6 128 := by
      apply List.ext_getElem
      · simp [hw1_len]
      · intro i hi1 hi2
        simp only [List.getElem_map, List.getElem_replicate, Array.length_toList]
        have hpoly : polyW1Pack MLDSA.mldsa65 (w1.toList[i]'(by simpa [hw1_len] using hi1)) =
            simpleBitPackPoly (w1.toList[i]'(by simpa [hw1_len] using hi1)) 15 := rfl
        rw [hpoly]
        exact simpleBitPackPoly_15_size _
    rw [hmap]; decide
  change (w1EncodeBytes MLDSA.mldsa65 w1).data.size = 768
  rw [← Array.length_toList]
  exact hlist

/-- Byte-wise formula for `w1EncodeBytes MLDSA.mldsa65 w1`. -/
theorem w1EncodeBytes_mldsa65_getElem (w1 : Vector High MLDSA.mldsa65.k)
    (i idx : Nat) (hi : i < 6) (hidx : idx < 128) :
    (w1EncodeBytes MLDSA.mldsa65 w1)[i * 128 + idx]'(by rw [w1EncodeBytes_mldsa65_size]; omega) =
      (((w1.get ⟨i, hi⟩).get ⟨2 * idx, by simp [ringDegree]; omega⟩).val % 16 +
        16 * (((w1.get ⟨i, hi⟩).get ⟨2 * idx + 1, by simp [ringDegree]; omega⟩).val % 16)).toUInt8 := by
  have hgetD : (w1EncodeBytes MLDSA.mldsa65 w1)[i * 128 + idx]'(by rw [w1EncodeBytes_mldsa65_size]; omega) =
      ((w1EncodeBytes MLDSA.mldsa65 w1)[i * 128 + idx]?).getD 0 := by
    rw [getElem?_pos]; rfl
  rw [hgetD, ba_getElem?_getD]
  unfold w1EncodeBytes
  rw [packPolyVector_data_toList]
  have hchunk : ∀ c ∈ w1.toList.map (fun f => (polyW1Pack MLDSA.mldsa65 f).data.toList),
      c.length = 128 := by
    intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨f, _, rfl⟩ := hc
    rw [Array.length_toList]
    exact simpleBitPackPoly_15_size f
  have hw1_len : w1.toList.length = 6 := by
    rw [Vector.length_toList]; rfl
  rw [getElem_flatten_const _ 128 hchunk i idx (by simp [hw1_len, hi]) hidx]
  simp only [List.getElem_map]
  have hvget : w1.toList[i]'(by omega) = w1.get ⟨i, hi⟩ := by
    simp [Vector.get]
  rw [hvget]
  have hpoly : polyW1Pack MLDSA.mldsa65 (w1.get ⟨i, hi⟩) =
      simpleBitPackPoly (w1.get ⟨i, hi⟩) 15 := rfl
  rw [hpoly]
  rw [List.getElem?_eq_getElem (by
    rw [Array.length_toList]
    change idx < (simpleBitPackPoly (w1.get ⟨i, hi⟩) 15).size
    rw [simpleBitPackPoly_15_size]; exact hidx)]
  rw [Option.getD_some, Array.getElem_toList]
  exact simpleBitPackPoly_15_getElem (w1.get ⟨i, hi⟩) idx hidx

end MlDsaExtracted.VcvioEncodingBridge
