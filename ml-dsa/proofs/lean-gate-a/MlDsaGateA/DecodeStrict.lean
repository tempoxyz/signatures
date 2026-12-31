import MlDsaGateA.ZVector

/-!
# ML-DSA: strict decoding of the production scalar wire format

`Hints` and `Keys` give the corresponding hint and public-key results.
The Rust signature decoder performs the verification norm check early.
-/

namespace MlDsaGateA.DecodeStrict
open Aeneas Aeneas.Std Result ml_dsa_gate_a
set_option linter.concreteInstances false

variable [calls : Calls]

theorem sig44_refines (a : Array Std.U8 2420#usize) :
    ∃ o, ml_dsa.SignatureMlDsa44.decode a = ok o ∧
      o.map sigView44 = (Spec.Fips204.decodeSig Spec.Fips204.mlDsa44 (wire a)).filter
        (fun s => Spec.Fips204.checkZBound Spec.Fips204.mlDsa44 s.z) :=
  sig44_from_z z44_agrees a

theorem sig44_strict (a b : Array Std.U8 2420#usize) (s : ml_dsa.Signature)
    (ha : ml_dsa.SignatureMlDsa44.decode a = ok (some s))
    (hb : ml_dsa.SignatureMlDsa44.decode b = ok (some s)) : a = b := by
  obtain ⟨x,hx,hv⟩ := sig44_refines a
  obtain ⟨y,hy,hw⟩ := sig44_refines b
  rw [ha, Result.ok.injEq] at hx
  rw [hb, Result.ok.injEq] at hy
  subst x; subst y
  exact wire_injective (checked_strict Spec.Fips204.mlDsa44 (by decide) _ _ (sigView44 s) hv.symm hw.symm)

theorem sig65_refines (a : Array Std.U8 3309#usize) :
    ∃ o, ml_dsa.Signature_1MlDsa65.decode a = ok o ∧
      o.map sigView65 = (Spec.Fips204.decodeSig Spec.Fips204.mlDsa65 (wire a)).filter
        (fun s => Spec.Fips204.checkZBound Spec.Fips204.mlDsa65 s.z) :=
  sig65_from_z z65_agrees a

theorem sig65_strict (a b : Array Std.U8 3309#usize) (s : ml_dsa.Signature_1)
    (ha : ml_dsa.Signature_1MlDsa65.decode a = ok (some s))
    (hb : ml_dsa.Signature_1MlDsa65.decode b = ok (some s)) : a = b := by
  obtain ⟨x,hx,hv⟩ := sig65_refines a
  obtain ⟨y,hy,hw⟩ := sig65_refines b
  rw [ha, Result.ok.injEq] at hx
  rw [hb, Result.ok.injEq] at hy
  subst x; subst y
  exact wire_injective (checked_strict Spec.Fips204.mlDsa65 (by decide) _ _ (sigView65 s) hv.symm hw.symm)

theorem sig87_refines (a : Array Std.U8 4627#usize) :
    ∃ o, ml_dsa.Signature_2MlDsa87.decode a = ok o ∧
      o.map sigView87 = (Spec.Fips204.decodeSig Spec.Fips204.mlDsa87 (wire a)).filter
        (fun s => Spec.Fips204.checkZBound Spec.Fips204.mlDsa87 s.z) :=
  sig87_from_z z87_agrees a

theorem sig87_strict (a b : Array Std.U8 4627#usize) (s : ml_dsa.Signature_2)
    (ha : ml_dsa.Signature_2MlDsa87.decode a = ok (some s))
    (hb : ml_dsa.Signature_2MlDsa87.decode b = ok (some s)) : a = b := by
  obtain ⟨x,hx,hv⟩ := sig87_refines a
  obtain ⟨y,hy,hw⟩ := sig87_refines b
  rw [ha, Result.ok.injEq] at hx
  rw [hb, Result.ok.injEq] at hy
  subst x; subst y
  exact wire_injective (checked_strict Spec.Fips204.mlDsa87 (by decide) _ _ (sigView87 s) hv.symm hw.symm)

end MlDsaGateA.DecodeStrict
