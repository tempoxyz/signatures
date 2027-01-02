import Release.Chains

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
namespace SlhSignRelease.Wots
open Direct Sponge
open slh_dsa.wots.WotsParams.wots_sign.closure.Insts.CoreOpsFunctionFnMutTupleSharedU16

theorem checksum_term (v : U16) : call_mut () v = ok (U16.wrapping_sub 15#u16 v, ()) := by
  unfold call_mut slh_dsa.wots.LOG_W
  simp only [lift,bind_ok]
  have ec : UScalar.cast .U32 4#usize = 4#u32 := by
    apply UScalar.eq_of_val_eq
    change ((4#usize).bv.setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth, UScalar.bv_toNat]; simp
  rw [ec]
  rfl

theorem sum_refines (ds : Array U16 32#usize) :
    Mono.sum_map_u16_wrapping call_mut ⟨⟨ds.to_slice,0⟩,()⟩ = ok (sum ds.val) := by
  let f (p : U16 × Unit) (v : U16) : Result (U16 × Unit) := do
    let (x,c) ← call_mut p.2 v
    let y ← ok (U16.wrapping_add p.1 x)
    ok (y,c)
  have go (xs : List U16) (a : U16) :
      xs.foldlM f (a,()) = ok (xs.foldl (fun z d => z.wrapping_add (U16.wrapping_sub 15#u16 d)) a,()) := by
    induction xs generalizing a with
    | nil => rfl
    | cons x xs ih =>
      have step : f (a,()) x = ok (a.wrapping_add (U16.wrapping_sub 15#u16 x),()) := by
        simp only [f,checksum_term,bind_ok]
        rfl
      rw [List.foldlM_cons,step,bind_tc_ok,List.foldl_cons,ih]
  unfold Mono.sum_map_u16_wrapping Mono.sum_map_u16_with
  simp only [List.drop_zero,Array.val_to_slice]
  change Std.bind (ds.val.foldlM f (0#u16,())) _ = _
  rw [go,bind_ok];rfl

def zeroes : Digits := Array.repeat 35#usize 0#u32

theorem valid_sign (ds : Digits) (m : Node)
    (hd : ds.val.map UScalar.val = wotsDigits shake_128s (Split.bytes m)) :
    Valid zeroes.to_slice ds.to_slice 35 := by
  refine ⟨by simp,by simp,?_⟩
  intro i hi hj
  simp only [Array.val_to_slice] at hj
  have h := List.mem_map_of_mem (f := UScalar.val) (List.getElem_mem hj)
  rw [hd,wotsDigits,List.mem_append] at h
  have b : ds.val[i].val < 16 := by
    rcases h with h|h <;> exact digit_bound _ _ _ _ h
  simp only [Array.val_to_slice,zeroes,Array.repeat_val,List.getElem_replicate]
  simp;omega

end SlhSignRelease.Wots
