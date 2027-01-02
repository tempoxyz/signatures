import Release.FillTable
import Release.Low

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.wots.WotsParams.wots_chain_table
open slh_dsa_gate_b.slh_dsa.parallel_sign
open SlhSignRelease SlhSignRelease.Direct SlhSignRelease.Sponge
namespace SlhParallel.Chains
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def ones := Array.repeat 35#usize 1#u32
def rowRange : core.ops.range.Range Usize := ⟨0#usize,35#usize⟩

theorem iterate (s : Suite) (sk : Node) (seed : Bytes) (hs : Prepared s seed) (a : Wots.Address)
    (n : Nat) (j : U32) (hj : j.val+n = 15) (v : Column) (g : Grid)
    (hv : current sk seed a j.val v) (hg : filled sk seed a j.val g) :
    ∃ w out, default_loop1 rowRange ⟨j,15#u32⟩ s a v g ones = ok (w,out) ∧
      current sk seed a 15 w ∧ filled sk seed a 15 out := by
  induction n generalizing j v g with
  | zero =>
    refine ⟨v,g,?_,by rw [← hj,Nat.add_zero];exact hv,by rw [← hj,Nat.add_zero];exact hg⟩
    rw [default_loop1,loop.eq_1];dsimp only
    rw [default_loop1.body,Mono.range_next_u32,ite_eq_right (show ¬ j < 15#u32 by
      change ¬ j.val < 15;omega),bind_pair,bind_ok]
  | succ n ih =>
    have lt : j.val < 15 := by omega
    obtain ⟨k,hk,ek,ak⟩ := Fors.range32 j 15#u32 lt
    obtain ⟨d,hd,ed⟩ := single s sk seed hs a j lt v hv
    let u := Array.from_slice v d
    let step := UScalar.cast .Usize k
    have es : step.val = k.val := Fors.index_cast _
    obtain ⟨t,ht,et⟩ := write_column u g step (by omega)
    have h' : filled sk seed a k.val t := by
      intro i l hi hl le
      rw [et]
      split
      · rw [show l = j.val+1 by omega];exact ed i hi
      · exact hg i l hi hl (by omega)
    rw [← ek] at ed
    obtain ⟨w,out,ho,ew,eo⟩ := ih k (by omega) u t ed h'
    refine ⟨w,out,?_,ew,eo⟩
    unfold default_loop1 at ho ⊢
    rw [loop.eq_1];dsimp only
    rw [default_loop1.body,hk,bind_pair];dsimp only
    simp only [hybrid_array.from_fn.Array_13U32UInt_16UInt_17UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn_1,
      Mono.ha_as_mut_slice,Array.to_slice_mut,Mono.ha_as_slice,bind_ok,Aeneas.Std.uncurry]
    erw [hd,bind_ok,lift,ak,bind_ok,lift,bind_ok,ht,bind_ok,bind_ok]
    exact ho

theorem generate (s : Suite) (sk : Node) (seed : Bytes) (hs : Prepared s seed) (a : Wots.Address) :
    ∃ g pk, slh_dsa.wots.WotsParams.wots_chain_table.default s sk a = ok (g,pk) ∧
      filled sk seed a 15 g ∧
      Split.bytes pk = wotsPkGen shake_128s (Split.bytes sk) seed (Wots.view a) := by
  obtain ⟨wp,hw,ew⟩ := prf_address a
  let blank := Array.repeat 35#usize (Array.repeat 16#usize 0#u8)
  let grid : Grid := Array.repeat 35#usize (Array.repeat 16#usize (Array.repeat 16#usize 0#u8))
  have init : (slh_dsa_gate_b.Aeneas.Std.Mono.ha_default : Result Column) = ok blank := by
    simp [slh_dsa_gate_b.Aeneas.Std.Mono.ha_default,Mono.ha_default,Mono.MonoDefault.default,blank]
  obtain ⟨xs,hx,lx,ex⟩ := prf_sk_many_refines s seed hs wp sk blank.to_slice (by simp)
  have hlen : xs.val.length = 35 := by simpa using lx
  let src := Array.from_slice blank xs
  have cur : current sk seed a 0 src := by
    intro i hi
    have h := ex i (by simp;omega) (by omega)
    unfold PrfBatch.prfValue PrfBatch.stamp at h
    rw [ew] at h
    simp only [src,Fors.get,Array.from_slice_val _ _ (show xs.val.length = (35#usize).val from hlen)]
    exact h
  obtain ⟨t,ht,et⟩ := write_column src grid 0#usize (by decide)
  have first : default_loop0 rowRange src grid = ok t := ht
  have h' : filled sk seed a 0 t := by
    intro i k hi hk h
    obtain rfl : k = 0 := by omega
    rw [et,ite_eq_left (show 0 = (0#usize).val by rfl)]
    exact cur i hi
  obtain ⟨w,g,hg,eg,fg⟩ := iterate s sk seed hs a 15 0#u32 rfl src t cur h'
  obtain ⟨addr,hp,ep⟩ := Wots.pk_address a
  obtain ⟨pk,hpk,epk⟩ := wots_t_refines s addr w seed hs.1 hs.2.1
  refine ⟨g,pk,?_,fg,?_⟩
  · unfold slh_dsa.wots.WotsParams.wots_chain_table.default
    simp only [init,hw,Mono.ha_as_mut_slice,Array.to_slice_mut,bind_ok,Aeneas.Std.uncurry,prf_sk_many_eq]
    erw [hx,bind_ok,
      hybrid_array.from_fn.Array_7ArrayArrayU81616UInt_16UInt_17UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn,
      bind_ok,Mono.range_into_iter,bind_ok,typenum.uint.UInt_16.Insts.TypenumMarker_traitsUnsigned.USIZE,
      first,bind_ok,hybrid_array.from_fn.Array_13U32UInt_16UInt_17UInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B1B1.from_fn,
      bind_ok,lift,bind_ok,Mono.range_into_iter,bind_ok,slh_dsa.wots.W,hg,bind_pair,hp,bind_ok,hpk,bind_ok]
  · rw [ep,List.map_flatMap] at epk
    rw [Split.bytes,epk,wotsPkGen]
    apply congrArg (T shake_128s seed (wotsPkAdrs (Wots.view a)))
    exact Fors.flat w Split.bytes (fun i => expected sk seed a i 15) eg

theorem table_job (s : Suite) (sk : Node) (seed : Bytes) (hs : Prepared s seed)
    (fa : Fors.Tree) (j : Usize) (hj : j.val < 7) (t : U64) (i : U32) :
    let a := Ht.locKey (UScalar.cast .U32 j) t i
    ∃ g pk, run_job s sk fa (.WotsTable j t i) = ok (.WotsTable g pk) ∧
      filled sk seed a 15 g ∧
      Split.bytes pk = wotsPkGen shake_128s (Split.bytes sk) seed (Wots.view a) := by
  intro a
  obtain ⟨g,pk,hg,fg,ep⟩ := generate s sk seed hs a
  refine ⟨g,pk,?_,fg,ep⟩
  rw [run_job,init_addr,bind_ok,(convert_layer j hj).1,bind_ok,Mono.result_expect,bind_ok,
    zerocopy.byteorder.U32BigEndian.set,bind_ok,zerocopy.byteorder.U64BigEndian.set,bind_ok,
    zerocopy.byteorder.U32BigEndian.set,bind_ok]
  erw [hg,bind_pair]

end SlhParallel.Chains
