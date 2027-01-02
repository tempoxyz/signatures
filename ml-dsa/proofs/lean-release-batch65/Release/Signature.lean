import Release.Hints
import Release.Verify
import Release.Norm

namespace MlRelease.DecodeStrict
open MlRelease.Wire
open Aeneas Aeneas.Std Result ml_dsa_gate_a

/-- The z fold of FIPS 204 sigDecode. -/
def zFold (p : Spec.Fips204.Params) (bytes : List UInt8) (k : Nat) :=
  (List.range k).foldl (fun acc j =>
    match acc with
    | none => none
    | some zs =>
      match Spec.Fips204.bitUnpackZPoly p bytes.toArray (p.lambdaBytes + j * p.zPolyBytes) with
      | none => none
      | some poly => some (zs.push poly)) (some (#[] : _root_.Array (_root_.Array Int)))

/-- Rust enforces the verification norm bound during decoding. -/
def checked (p : Spec.Fips204.Params) (bytes : List UInt8) :=
  (Spec.Fips204.decodeSig p bytes).filter (fun s => Spec.Fips204.checkZBound p s.z)

theorem decode_fields (p : Spec.Fips204.Params) (bytes : List UInt8) (hlen : bytes.length = p.sigBytes)
    (z : _root_.Array (_root_.Array Int)) (hz : zFold p bytes p.l = some z) :
    checked p bytes =
      ((Spec.Fips204.hintBitUnpack p (bytes.drop (p.lambdaBytes + p.l * p.zPolyBytes))).map
        (fun h => (⟨bytes.take p.lambdaBytes, z, h⟩ : Spec.Fips204.Signature))).filter
          (fun s => Spec.Fips204.checkZBound p s.z) := by
  unfold checked Spec.Fips204.decodeSig
  rw [ite_eq_right (not_not.mpr hlen)]
  change Option.filter _ (match zFold p bytes p.l with
      | none => none
      | some zv =>
        match Spec.Fips204.hintBitUnpack p (bytes.drop (p.lambdaBytes + p.l * p.zPolyBytes)) with
        | none => none
        | some h => some (⟨bytes.take p.lambdaBytes,zv,h⟩ : Spec.Fips204.Signature)) = _
  rw [hz]
  cases Spec.Fips204.hintBitUnpack p (bytes.drop (p.lambdaBytes + p.l * p.zPolyBytes)) <;> rfl

abbrev Vec (n : Usize) := Array module_lattice.algebra.Polynomial n
abbrev Range := core.ops.range.Range Std.Usize

theorem vec_default {n : Usize} : ∃ v : Vec n, Mono.ha_default = ok v := by
  simp [Mono.ha_default, Mono.MonoDefault.default, module_lattice.algebra.Polynomial, module_lattice.algebra.Elem]

def ZAgreement {n w : Usize} (p : Spec.Fips204.Params)
    (decode : Array Std.U8 w → Result (Vec n)) : Prop :=
  ∀ (enc : Array Std.U8 w) (bytes : List UInt8), bytes.length = p.sigBytes →
    wire enc = (bytes.drop p.lambdaBytes).take (p.l * p.zPolyBytes) →
    ∃ v, decode enc = ok v ∧ (∀ x ∈ v.val, canonicalPoly x) ∧
      zFold p bytes p.l = some (zView v.val)

def sigView65 (sig : ml_dsa.Signature) : Spec.Fips204.Signature :=
  ⟨wire sig.c_tilde, zView sig.z.inner.val, rowsView sig.h.inner.val⟩

theorem sig65_canonical (hz : ZAgreement (n := 5#usize) Spec.Fips204.mlDsa65
    ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.decode_z) (a : Array Std.U8 3309#usize) :
    ∃ o, ml_dsa.SignatureMlDsa65.decode a = ok o ∧ o.map sigView65 = checked Spec.Fips204.mlDsa65 (wire a) ∧
      ∀ sig ∈ o, ∀ x ∈ sig.z.inner.val, canonicalPoly x := by
  obtain ⟨cz, hints, h1, hcz, hh⟩ := split_eq (m := 3248#usize) (k := 61#usize) a (by decide)
  obtain ⟨ct, z, h2, hct, hze⟩ := split_eq (m := 48#usize) (k := 3200#usize) cz (by decide)
  have hlen : (wire a).length = Spec.Fips204.mlDsa65.sigBytes := by
    simp only [wire, List.length_map, a.property]; rfl
  have hct' : wire ct = (wire a).take Spec.Fips204.mlDsa65.lambdaBytes := by
    rw [wire, hct, hcz, List.take_take, List.map_take]
    rfl
  have hh' : wire hints = (wire a).drop (Spec.Fips204.mlDsa65.lambdaBytes +
      Spec.Fips204.mlDsa65.l * Spec.Fips204.mlDsa65.zPolyBytes) := by
    rw [wire, hh, List.map_drop]; rfl
  have hz' : wire z = ((wire a).drop Spec.Fips204.mlDsa65.lambdaBytes).take
      (Spec.Fips204.mlDsa65.l * Spec.Fips204.mlDsa65.zPolyBytes) := by
    rw [wire, hze, hcz, List.drop_take, List.map_take, List.map_drop]; rfl
  obtain ⟨v, hdec, hcan, hfold⟩ := hz z (wire a) hlen hz'
  obtain ⟨o, he, hv⟩ := hint65_refines hints
  have hnorm := norm65 v 524092#u32 hcan (by decide) (by decide)
  have hb := bound_eq Spec.Fips204.mlDsa65 524092#u32 rfl v.val (by rw [v.property]; rfl)
  rw [decode_fields _ _ hlen _ hfold, ← hh', ← hv, ← hct']
  unfold ml_dsa.SignatureMlDsa65.decode ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.split_sig
    hybrid_array.Array_1U8UInt_11UInt_12UInt_13UInt_14UInt_15UInt_16UInt_17UInt_18UInt_19UInt_20UInt_9UInt_10UTermB1B1B0B0B1B1B1B0B1B1B0B1.split_ref
    hybrid_array.Array_18U8UInt_64UInt_65UInt_66UInt_67UInt_68UInt_69UInt_44UInt_18UInt_19UInt_20UInt_9UInt_10UTermB1B1B0B0B1B0B1B1B0B0B0B0.split_ref
    module_lattice.maybe_box.MaybeBox_3Vector_1BaseFieldUInt_29UInt_25UInt_10UTermB1B0B1UInt_26UInt_27UInt_28UInt_21UInt_22UInt_23UInt_24UInt_25UInt_10UTermB1B0B0B0B0B0B0B0B0.new
    module_lattice.maybe_box.MaybeBox_3.Insts.CoreOpsDerefDeref.deref
  cases o <;> cases hn : v.val.all (goodPoly 524092#u32) <;>
    simp [h1, h2, ha_clone_u8_ok, hdec, he, Mono.option_branch, Mono.option_residual,
      bound65, hnorm, hb, hn, sigView65, Option.filter]; exact hcan

theorem sig65_from_z (hz : ZAgreement (n := 5#usize) Spec.Fips204.mlDsa65
    ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.decode_z) (a : Array Std.U8 3309#usize) :
    ∃ o, ml_dsa.SignatureMlDsa65.decode a = ok o ∧ o.map sigView65 = checked Spec.Fips204.mlDsa65 (wire a) := by
  obtain ⟨o,ho,eo,_⟩ := sig65_canonical hz a
  exact ⟨o,ho,eo⟩

end MlRelease.DecodeStrict
