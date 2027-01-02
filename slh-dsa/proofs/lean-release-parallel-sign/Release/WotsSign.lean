import Release.WotsSum
import Release.WotsPrf
import Release.ForsSign

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite
namespace SlhSignRelease
open Direct Sponge Wots PrfBatch
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

theorem prf_address (a : Wots.Address) :
    ∃ wp, slh_dsa.address.WotsHash.prf_adrs a = ok wp ∧
      Address.prfView wp = wotsPrfAdrs (Wots.view a) := by
  unfold slh_dsa.address.WotsHash.prf_adrs slh_dsa.address.WotsPrf.Insts.Slh_dsaAddressAddress.TYPE_CONST
  rw [U32.Insts.CoreConvertIntoU32BigEndian.into,bind_ok,U32.Insts.CoreConvertIntoU32BigEndian.into,bind_ok]
  refine ⟨_,rfl,?_⟩
  simp [Address.prfView,wotsPrfAdrs,Wots.view,Adrs.setTypeAndClear,WOTS_PRF]

/-- Algorithm 7: all 35 secret values and their message-dependent chains. -/
theorem wots_sign_refines_fips205 (s : Suite) (seed : Bytes) (hs : Prepared s seed)
    (m sk : Node) (a : Wots.Address) :
    ∃ sig, slh_dsa.wots.WotsParams.wots_sign.default s m sk a = ok sig ∧
      sig.val.flatMap Split.bytes = wotsSign shake_128s (Split.bytes m) (Split.bytes sk) seed (Wots.view a) := by
  obtain ⟨ds,cs,steps,_,tail,hd,hc,ha,_,_,ed⟩ := wots_starts m
  obtain ⟨wp,hw,ew⟩ := prf_address a
  let blank := Array.repeat 35#usize (Array.repeat 16#usize 0#u8)
  have init : (slh_dsa_gate_b.Aeneas.Std.Mono.ha_default : Result (Array Node 35#usize)) =
      ok blank := by
    simp [slh_dsa_gate_b.Aeneas.Std.Mono.ha_default,Mono.ha_default,Mono.MonoDefault.default,blank]
  have init' : (slh_dsa_gate_b.Aeneas.Std.Mono.ha_default : Result Digits) = ok zeroes := by
    simp [slh_dsa_gate_b.Aeneas.Std.Mono.ha_default,Mono.ha_default,Mono.MonoDefault.default,zeroes]
  obtain ⟨xs,hx,lx,ex⟩ := prf_sk_many_refines s seed hs wp sk blank.to_slice (by simp)
  have hlen : xs.val.length = 35 := by simpa using lx
  let src := Array.from_slice blank xs
  have es : src.to_slice = xs := by
    apply Slice.ext
    unfold src; rw [Array.val_to_slice,Array.from_slice_val _ _ hlen]
  obtain ⟨ys,hy,ly,ey⟩ := chains_refines s seed hs a xs zeroes.to_slice steps.to_slice hlen
    (valid_sign steps m ed)
  refine ⟨Array.from_slice src ys,?_,?_⟩
  · unfold slh_dsa.wots.WotsParams.wots_sign.default
    simp only [Mono.ha_as_slice,hd,bind_ok,Mono.ha_iter,core.slice.Slice.iter,Mono.iter_map,
      sum_refines,lift,hc,Mono.iter_chain,init,hw,Mono.ha_as_mut_slice,Array.to_slice_mut,Aeneas.Std.uncurry]
    erw [hx,bind_ok,init',bind_ok,
      hybrid_array.from_fn.Array_13U32UInt_16UInt_17UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn_2,
      ha,bind_pair,es,hy,bind_ok]
  · unfold wotsSign
    apply Fors.flat
    intro i hi
    have ih : i < 35 := hi
    have he := ey i (by omega) (by simp;omega) (by simp;omega) (by omega)
    have e := ex i (by simp;omega) (by omega)
    unfold prfValue stamp at e
    rw [ew] at e
    change Split.bytes (xs.val[i]'(by omega)) = _ at e
    simp only [Fors.get,Array.from_slice_val _ _ (show ys.val.length = (35#usize).val from ly)]
    rw [he,e,← ed,← List.Inhabited_getElem_eq_getElem! _ _ (by simp;omega),List.getElem_map]
    simp only [Array.val_to_slice,zeroes,Array.repeat_val,List.getElem_replicate]
    rfl

end SlhSignRelease
