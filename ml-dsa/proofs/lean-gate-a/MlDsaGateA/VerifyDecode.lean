import MlDsaGateA.DecodeStrict

/-!
The early norm check in the extracted scalar signature decoder does not
discard any signature accepted by FIPS 204 Algorithm 3. This is a property
of the decoder; it does not assume or establish agreement of the remaining
verification steps.
-/

namespace MlDsaGateA.DecodeStrict
open Aeneas Aeneas.Std Result ml_dsa_gate_a
set_option linter.concreteInstances false

private theorem verify_checked (p : Spec.Fips204.Params) (pk msg ctx sig : List UInt8)
    (h : Spec.Fips204.verify p pk msg ctx sig = true) :
    ∃ s, checked p sig = some s := by
  unfold Spec.Fips204.verify at h
  split at h
  · contradiction
  unfold Spec.Fips204.verifyInternal at h
  split at h
  · rename_i key s _ hs
    refine ⟨s, Option.filter_eq_some_iff.mpr ⟨hs, ?_⟩⟩
    split at h
    · contradiction
    · simpa using ‹(!Spec.Fips204.checkZBound p s.z) ≠ true›
  · contradiction

private theorem decode_of_verify {α : Type} {p : Spec.Fips204.Params}
    {pk msg ctx sig : List UInt8} {decoded : Result (Option α)}
    (view : α → Spec.Fips204.Signature)
    (refines : ∃ o, decoded = ok o ∧ o.map view = checked p sig)
    (h : Spec.Fips204.verify p pk msg ctx sig = true) :
    ∃ t, decoded = ok (some t) ∧ Spec.Fips204.decodeSig p sig = some (view t) ∧
      Spec.Fips204.checkZBound p (view t).z = true := by
  obtain ⟨s, hs⟩ := verify_checked p pk msg ctx sig h
  obtain ⟨o, ho, hv⟩ := refines
  rw [← hv] at hs
  obtain ⟨t, rfl, rfl⟩ := Option.map_eq_some_iff.mp hs
  exact ⟨t, ho, Option.filter_eq_some_iff.mp hv.symm⟩

variable [calls : Calls]

theorem verify44_decode (a : Array Std.U8 2420#usize) (pk msg ctx : List UInt8)
    (h : Spec.Fips204.verify Spec.Fips204.mlDsa44 pk msg ctx (wire a) = true) :
    ∃ t, ml_dsa.SignatureMlDsa44.decode a = ok (some t) ∧
      Spec.Fips204.decodeSig Spec.Fips204.mlDsa44 (wire a) = some (sigView44 t) ∧
      Spec.Fips204.checkZBound Spec.Fips204.mlDsa44 (sigView44 t).z = true :=
  decode_of_verify sigView44 (sig44_refines a) h

theorem verify65_decode (a : Array Std.U8 3309#usize) (pk msg ctx : List UInt8)
    (h : Spec.Fips204.verify Spec.Fips204.mlDsa65 pk msg ctx (wire a) = true) :
    ∃ t, ml_dsa.Signature_1MlDsa65.decode a = ok (some t) ∧
      Spec.Fips204.decodeSig Spec.Fips204.mlDsa65 (wire a) = some (sigView65 t) ∧
      Spec.Fips204.checkZBound Spec.Fips204.mlDsa65 (sigView65 t).z = true :=
  decode_of_verify sigView65 (sig65_refines a) h

theorem verify87_decode (a : Array Std.U8 4627#usize) (pk msg ctx : List UInt8)
    (h : Spec.Fips204.verify Spec.Fips204.mlDsa87 pk msg ctx (wire a) = true) :
    ∃ t, ml_dsa.Signature_2MlDsa87.decode a = ok (some t) ∧
      Spec.Fips204.decodeSig Spec.Fips204.mlDsa87 (wire a) = some (sigView87 t) ∧
      Spec.Fips204.checkZBound Spec.Fips204.mlDsa87 (sigView87 t).z = true :=
  decode_of_verify sigView87 (sig87_refines a) h

end MlDsaGateA.DecodeStrict
