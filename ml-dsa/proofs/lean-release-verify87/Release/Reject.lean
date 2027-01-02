import Release.ZVector

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204

namespace MlRelease87
open MlRelease

/-- Equality at the public verifier for all contexts, messages and public
keys whenever signature decoding or the verification norm check rejects. -/
theorem verify_rejected_signature (key : Array U8 2592#usize) (msg ctx : Slice U8)
    (sig : Array U8 4627#usize)
    (h : (decodeSig mlDsa87 (wire sig)).filter (fun s => checkZBound mlDsa87 s.z) = none) :
    verify87 key msg ctx sig = ok (verify mlDsa87 (wire key) (Wire.bytes msg)
      (Wire.bytes ctx) (wire sig)) ∧ verify87 key msg ctx sig = ok false := by
  obtain ⟨o, hd, hv⟩ := DecodeStrict.sig87_refines sig
  have hn : o = none := by
    have he : o.map DecodeStrict.sigView87 = none := hv.trans h
    cases o with
    | none => rfl
    | some s => cases he
  subst o
  rw [verify_decode_none _ _ _ _ hd]
  refine ⟨?_, rfl⟩
  unfold verify
  split
  · rfl
  · unfold verifyInternal
    cases decodePk mlDsa87 (wire key) with
    | none => rfl
    | some pk =>
      cases he : decodeSig mlDsa87 (wire sig) with
      | none => rfl
      | some s =>
        rw [he] at h
        have hb : checkZBound mlDsa87 s.z = false := by
          cases hb : checkZBound mlDsa87 s.z with
          | false => rfl
          | true => simp only [Option.filter, hb, ↓reduceIte, reduceCtorEq] at h
        simp only [hb, Bool.not_false, ↓reduceIte]

/-- A 256-byte context is outside the domain of Algorithm 3. -/
theorem reject_example :
    let key := Array.repeat 2592#usize 0#u8
    let msg := (Array.repeat 0#usize 0#u8).to_slice
    let ctx := (Array.repeat 256#usize 0#u8).to_slice
    let sig := Array.repeat 4627#usize 0#u8
    verify87 key msg ctx sig = ok false ∧
      verify mlDsa87 (wire key) (Wire.bytes msg) (Wire.bytes ctx) (wire sig) = false := by
  let ctx := (Array.repeat 256#usize 0#u8).to_slice
  have len : ctx.val.length = 256 := by rw [Array.val_to_slice,Array.property]; rfl
  have hc : 255 < ctx.val.length := by omega
  have hw : 255 < (Wire.bytes ctx).length := by rw [Wire.bytes,List.length_map]; exact hc
  dsimp only
  rw [verify_overlong _ _ ctx _ hc,verify,ite_eq_left hw]
  exact ⟨rfl,rfl⟩

end MlRelease87
