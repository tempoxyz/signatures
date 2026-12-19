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

end MlDsaExtracted.VcvioEncodingBridge
