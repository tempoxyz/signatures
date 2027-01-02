import Release.RecoveryChains
import Release.WotsSum
import Release.WotsT

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite
namespace SlhSignRelease
open Direct Batch Sponge
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

namespace Wots

theorem copy_sig (sig : Array Node 35#usize) : Mono.ha_clone sig = ok sig := by
  have e : (Mono.MonoClone.clone : Node → Result Node) = fun x => ok x := funext ha_clone_u8
  change (do let r ← Mono.cloneListLen Mono.MonoClone.clone sig.val
             ok (Array.from r.val (r.property.trans sig.property))) = ok sig
  rw [e,cloneListLen_id]; simp

theorem pk_address (a : Address) :
    ∃ wp, slh_dsa.address.WotsHash.pk_adrs a = ok wp ∧
      SlhSignRelease.Address.wots wp = wotsPkAdrs (view a) := by
  unfold slh_dsa.address.WotsHash.pk_adrs slh_dsa.address.WotsPk.Insts.Slh_dsaAddressAddress.TYPE_CONST
  rw [U32.Insts.CoreConvertIntoU32BigEndian.into,bind_ok,U64.Insts.CoreConvertIntoU64BigEndian.into,bind_ok]
  refine ⟨_,rfl,?_⟩
  simp [SlhSignRelease.Address.wots,wotsPkAdrs,view,Adrs.setTypeAndClear,WOTS_PK]

theorem complement (start steps : Digits)
    (h : hybrid_array.from_fn.Array_13U32UInt_16UInt_17UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn_4 start =
      ok steps) (valid : Valid start.to_slice steps.to_slice 35) :
    ∀ i (hs : i < start.val.length) (ht : i < steps.val.length),
      steps.val[i].val = 15 - start.val[i].val := by
  let expected : Digits := Array.from (start.val.map (U32.wrapping_sub 15#u32)) (by simp)
  have eq : hybrid_array.from_fn.Array_13U32UInt_16UInt_17UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn_4 start =
      ok expected := by
    unfold hybrid_array.from_fn.Array_13U32UInt_16UInt_17UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn_4
    apply tabulate
    intro i hi
    erw [read_element _ i hi,bind_ok]
    simp only [expected,Array.from_val,List.getElem_map]; rfl
  rw [h] at eq
  obtain rfl := Result.ok_injective eq
  intro i hs ht
  have hv := valid.2.2 i (by simpa using hs) (by simpa using ht)
  simp only [Array.val_to_slice] at hv
  simp [expected,Array.from_val,UScalar.size_def] at hv ⊢
  omega

theorem concatenate (seed : Bytes) (a : Address) (sig : Array Node 35#usize) (x : Node)
    (start : Digits) (ed : start.val.map UScalar.val = wotsDigits shake_128s (Split.bytes x))
    (steps : Digits) (ec : ∀ i (hs : i < start.val.length) (ht : i < steps.val.length),
      steps.val[i].val = 15 - start.val[i].val)
    (out : Slice Node) (eo : Results seed a sig.to_slice start.to_slice steps.to_slice out) :
    let digits := wotsDigits shake_128s (Split.bytes x)
    ((Array.from_slice sig out).val.flatMap Array.val).map Wire.byte =
      (List.range 35).flatMap (fun i => chain shake_128s
        (block shake_128s (sig.val.flatMap Split.bytes) i) digits[i]! (15 - digits[i]!)
        seed {view a with word2 := i}) := by
  dsimp only
  let digits := wotsDigits shake_128s (Split.bytes x)
  let f (i : Nat) := chain shake_128s (block shake_128s (sig.val.flatMap Split.bytes) i)
    digits[i]! (15 - digits[i]!) seed {view a with word2 := i}
  refine flatten_nodes (Array.from_slice sig out) f ?_
  intro i hi
  have h : i < 35 := by simpa using hi
  have hi' : i < sig.val.length := by simp [h]
  have hd : i < start.val.length := by simp [h]
  have ho : i < out.val.length := by rw [eo.1];exact h
  have e := eo.2 i (by simpa using h) (by simpa using h) (by simpa using h) ho
  have dig : (wotsDigits shake_128s (Split.bytes x))[i]! = start.val[i].val := by
    rw [← ed, ← List.Inhabited_getElem_eq_getElem! _ _ (by simp [h]),List.getElem_map]
  have bl : block shake_128s (sig.val.flatMap Split.bytes) i = Split.bytes sig.val[i] :=
    fixed_chunk sig.val Split.bytes 16 node_length i hi'
  have ev : (Array.from_slice sig out).val = out.val := by
    simp [Array.from_slice,eo.1]
  unfold f digits
  rw [dig,bl,List.getElem_of_eq ev hi]
  simp only [Array.val_to_slice] at e
  rw [ec] at e
  exact e

end Wots

theorem wots_pk_from_sig_refines (s : Suite) (seed : Bytes) (hs : Prepared s seed)
    (sig : Array Node 35#usize) (x : Node) (a : Wots.Address) :
    ∃ y, slh_dsa.wots.WotsParams.wots_pk_from_sig.default s sig x a = ok y ∧
      Split.bytes y = wotsPkFromSig shake_128s (sig.val.flatMap Split.bytes)
        (Split.bytes x) seed (Wots.view a) := by
  obtain ⟨ds,cs,start,steps,tail,hd,hc,ha,hb,valid,ed⟩ := Wots.wots_starts x
  obtain ⟨out,ho,eo⟩ := recovery_chains s seed hs a sig.to_slice start.to_slice steps.to_slice (by simp) valid
  obtain ⟨wp,hp,ep⟩ := Wots.pk_address a
  obtain ⟨y,hy,ey⟩ := wots_t_refines s wp (Array.from_slice sig out) seed hs.1 hs.2.1
  refine ⟨y,?_,?_⟩
  · have hsum : Mono.sum_map_u16_wrapping
        slh_dsa.wots.WotsParams.wots_pk_from_sig.closure.Insts.CoreOpsFunctionFnMutTupleSharedU16.call_mut
        ⟨⟨ds.to_slice,0⟩,()⟩ = ok (Wots.sum ds.val) := Wots.sum_refines ds
    unfold slh_dsa.wots.WotsParams.wots_pk_from_sig.default
    simp only [Mono.ha_as_slice,bind_ok,hd,Mono.ha_iter,core.slice.Slice.iter,Mono.iter_map,
      hsum,
      lift]
    erw [hc,bind_ok,bind_ok]
    erw [hybrid_array.from_fn.Array_13U32UInt_16UInt_17UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn_3,
      ha,bind_pair,hb,bind_ok,Wots.copy_sig,bind_ok,Mono.ha_as_mut_slice,Array.to_slice_mut,bind_pair,
      ho,bind_ok,hp,bind_ok,hy]
  · rw [ep,Wots.concatenate seed a sig x start ed steps (Wots.complement start steps hb valid) out eo] at ey
    exact ey

end SlhSignRelease
