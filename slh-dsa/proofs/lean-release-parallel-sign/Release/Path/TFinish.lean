import Release.Path.Site
import Release.Path.TMessage

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake slh_dsa_gate_b.slh_dsa.hashes.shake.t_many
namespace SlhSignRelease.Path.Compress
open Direct SlhSignRelease.Batch Sponge Lanes
set_option maxHeartbeats 200000
set_option maxRecDepth 6000

theorem extract_word (s : State) (w : Array U64 4#usize) (k j : Usize)
    (hk : k.val < 2) (hn : Mono.range_next_usize ⟨k,2#usize⟩ = ok (some k,⟨j,2#usize⟩)) :
    run6_loop0_loop5_loop0.body (grid s) 0#usize ⟨k,2#usize⟩ w =
      ok (.cont (⟨j,2#usize⟩,w.set k ⟨s.get k.val⟩)) := by
  have hr (x : U64) : Mono.ha_index_usize (singleton x) 0#usize = ok x := rfl
  rw [run6_loop0_loop5_loop0.body,hn,bind_pair];dsimp only
  erw [read_element _ _ (by simp;omega),bind_ok,cell _ _ (by omega),hr,bind_ok,
    Array.index_mut_usize,read_element _ _ (by simp;omega),bind_tc_ok,bind_pair]

theorem digest (s : State) :
    ∃ w, run6_loop0_loop5_loop0 two (grid s) 0#usize blankWords = ok w ∧
      Mono.array_index_range_to w ⟨2#usize⟩ = ok (firstTwo s) := by
  let w := blankWords.set 0#usize ⟨s.l0⟩
  refine ⟨w.set 1#usize ⟨s.l1⟩,?_,?_⟩
  · unfold run6_loop0_loop5_loop0
    rw [loop.eq_1];dsimp only
    erw [extract_word s blankWords 0#usize 1#usize (by decide) two_start,bind_ok];dsimp only
    rw [loop.eq_1];dsimp only
    erw [extract_word s w 1#usize 2#usize (by decide) two_end,bind_ok];dsimp only
    rw [loop.eq_1];dsimp only
    rw [run6_loop0_loop5_loop0.body,Wire.range_next_ge _ _ (by simp),bind_pair]
    dsimp only;erw [bind_ok];rfl
  · rw [Mono.array_index_range_to,Mono.slice_index_range_to,
      core.slice.index.SliceIndexRangeToUsizeSlice.index,ite_eq_left (by simp)]
    apply congrArg Result.ok
    apply Slice.ext
    simp [w,blankWords,Array.set_val_eq,Array.repeat_val,List.slice,firstTwo]

theorem write (pk : Bytes) (a : Adrs) (msg : Bytes) (dst : Slice Node) (base : Usize)
    (h : base.val < dst.val.length) :
    ∃ x, run6_loop0_loop5 two one dst base
      (grid (finalize 136 31 (absorb 136 (pk ++ a.bytes ++ msg)))) =
      ok (dst.set base x) ∧ Split.bytes x = T shake_128s pk a msg := by
  let fin := finalize 136 31 (absorb 136 (pk ++ a.bytes ++ msg))
  obtain ⟨w,hw,ew⟩ := digest fin
  obtain ⟨v,hv,_⟩ := success (Slice.index_usize_spec dst base h)
  obtain ⟨out,ho,eo⟩ := store_node pk a msg v
  let x := Array.from_slice v out
  have body : run6_loop0_loop5.body two base (grid fin) one dst =
      ok (.cont (⟨1#usize,1#usize⟩,dst.set base x)) := by
    rw [run6_loop0_loop5.body,one,one_next,bind_pair];dsimp only
    erw [hw,bind_ok,ew,bind_ok,add_zero,lift,bind_ok,Slice.index_mut_usize,hv,bind_tc_ok,
      bind_pair,Mono.ha_as_mut_slice,Array.to_slice_mut,bind_pair,ho,bind_ok]
  refine ⟨x,?_,eo⟩
  unfold run6_loop0_loop5
  rw [loop.eq_1];dsimp only;rw [body,bind_ok];dsimp only
  rw [loop.eq_1];dsimp only
  rw [run6_loop0_loop5.body,Wire.range_next_ge _ _ (by simp),bind_pair]
  dsimp only;rw [bind_ok]

end SlhSignRelease.Path.Compress
