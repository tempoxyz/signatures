/-
ML-DSA (FIPS 204) parameter-set instantiation and context-domain encoding.
-/

module

public import Extern.MLDSA.Instance

public section

namespace MldsaSecurity.Link

open MLDSA MLDSA.Concrete

/-- The three FIPS 204 approved parameter sets. -/
@[expose] def approvedParams : List Params := [mldsa44, mldsa65, mldsa87]

/-- Concrete FIPS 204 primitives for ML-DSA-44. -/
abbrev prims44 : Primitives mldsa44 := concretePrimitives mldsa44

/-- Concrete FIPS 204 primitives for ML-DSA-65. -/
abbrev prims65 : Primitives mldsa65 := concretePrimitives mldsa65

/-- Concrete FIPS 204 primitives for ML-DSA-87. -/
abbrev prims87 : Primitives mldsa87 := concretePrimitives mldsa87

/-- Concrete FIPS 204 byte encoding for ML-DSA-44. -/
abbrev enc44 : Encoding mldsa44 prims44 := mldsa44Encoding

/-- Concrete FIPS 204 byte encoding for ML-DSA-65. -/
abbrev enc65 : Encoding mldsa65 prims65 := mldsa65Encoding

/-- Concrete FIPS 204 byte encoding for ML-DSA-87. -/
abbrev enc87 : Encoding mldsa87 prims87 := mldsa87Encoding

/-- FIPS 204 pure ML-DSA message-with-context encoding:
`M' = 0x00 || len(ctx) || ctx || msg`, rejecting contexts longer than 255 bytes
(FIPS 204 Algorithms 2 & 3). -/
@[expose] def fips204EncodeMessage (input : List UInt8 × List UInt8) :
    Except String (List UInt8) :=
  let (ctx, msg) := input
  if ctx.length ≤ 255 then
    .ok (0 :: UInt8.ofNat ctx.length :: (ctx ++ msg))
  else
    .error "context exceeds 255 bytes"

/-- FIPS 204 context-string domain separation is injective on accepted `(ctx, msg)` pairs. -/
theorem fips204EncodeMessage_injective :
    ∀ {x y : List UInt8 × List UInt8} {m : List UInt8},
      fips204EncodeMessage x = .ok m →
      fips204EncodeMessage y = .ok m →
      x = y := by
  rintro ⟨c1, m1⟩ ⟨c2, m2⟩ m h1 h2
  simp only [fips204EncodeMessage] at h1 h2
  split_ifs at h1 with hc1
  split_ifs at h2 with hc2
  · cases h1
    injection h2 with hlist
    injection hlist with _ htail
    injection htail with hlen_symm happ_symm
    have hlen : UInt8.ofNat c1.length = UInt8.ofNat c2.length := hlen_symm.symm
    have happ : c1 ++ m1 = c2 ++ m2 := happ_symm.symm
    have hc_eq : c1.length = c2.length := by
      have h := congrArg UInt8.toNat hlen
      simp only [UInt8.toNat_ofNat'] at h
      omega
    have hsplit := List.append_inj happ hc_eq
    exact Prod.ext hsplit.1 hsplit.2

end MldsaSecurity.Link
