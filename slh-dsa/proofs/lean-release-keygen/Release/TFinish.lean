import Release.TMessage

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake slh_dsa_gate_b.slh_dsa.hashes.shake.t_many
namespace SlhKeygenRelease.Compress
open Direct Batch Sponge Lanes Wots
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
      ok (dst.set base x) ∧ bytes x = T shake_128s pk a msg := by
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

theorem clone_pk : slh_dsa.address.WotsPk.Insts.CoreCloneClone.clone pkAddr = ok pkAddr := by
  simp only [slh_dsa.address.WotsPk.Insts.CoreCloneClone.clone,
    zerocopy.byteorder.U32.Insts.CoreCloneClone.clone,zerocopy.byteorder.U64.Insts.CoreCloneClone.clone,bind_ok]

theorem compress_one (pk : Bytes) (hp : pk.length = 16) (first : U32) (hf : first.val ≤ 504)
    (m : Matrix) (dst : Slice Node) (hd : dst.val.length = 8)
    (i : Usize) (hi : i.val < 8) :
    ∃ (x : Node) (j : Usize),
      run6_loop0.body (seedWords pk) pkAddr first m.to_slice 1#usize 8#usize dst i =
        ok (.cont (dst.set i x,j)) ∧ j.val = i.val+1 ∧
      bytes x = T shake_128s pk (addr first i) ((m.val[i.val]'(by simp [hi])).val.flatMap bytes) := by
  obtain ⟨w,s,hw,hs,es⟩ := address_start pk hp first hf i hi
  obtain ⟨r,hr,er⟩ := success (Slice.index_usize_spec m.to_slice i (by simp [hi]))
  obtain ⟨t,q,ht,hq,et⟩ := read_message _ _ r hr s
  have absorbed : absorb 136 (pk ++ (addr first i).bytes ++ r.val.flatMap bytes) = (t,8*q.val) := by
    unfold absorb at es ⊢
    rw [List.foldl_append,es,et]
  have final : permute_lanes_2 (grid (padded (t,8*q.val))) =
      ok (grid (finalize 136 31 (absorb 136 (pk ++ (addr first i).bytes ++ r.val.flatMap bytes)))) := by
    rw [absorbed,perm];rfl
  obtain ⟨x,hx,ex⟩ := write pk (addr first i) (r.val.flatMap bytes) dst i (by omega)
  obtain ⟨j,hj,ej⟩ := Wire.wrapping_add_ok i 1#usize (by scalar_tac)
  have count := lane_count dst i (by omega)
  have len : dst.len = 8#usize := UScalar.eq_of_val_eq (by simp [Slice.len,hd])
  rw [len] at count
  unfold typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.USIZE at count
  refine ⟨x,j,?_,ej,?_⟩
  · rw [run6_loop0.body,ite_eq_left (show i < 8#usize from hi)]
    simp only [lift,bind_ok,count,zero_grid,Mono.range_into_iter,
      clone_pk,typenum.uint.UInt_10.Insts.TypenumMarker_traitsUnsigned.USIZE]
    erw [seed_start pk hp,bind_ok,hw,bind_ok,hs,bind_pair,ht,bind_pair,pad _ _ hq,bind_ok,final,bind_ok,hx,bind_ok,hj]
  · simpa only [er,Array.val_to_slice] using ex

end SlhKeygenRelease.Compress
