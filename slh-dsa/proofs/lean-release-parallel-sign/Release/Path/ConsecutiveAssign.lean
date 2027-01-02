import Release.Path.ConsecutiveSeek

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake
open slh_dsa_gate_b.slh_dsa.hashes.shake.Chains_4UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closure_2ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhSignRelease.Path.Consecutive.Wots
open SlhSignRelease.Batch (Rows Frame one_next)
open SlhSignRelease.Wots (Address lane read_lane change_lane build view clone_address)
open Direct Sponge SlhSignRelease.Path.Consecutive.Batch Lanes
set_option maxHeartbeats 125000
set_option maxRecDepth 6000

theorem no_work (idx : Job) (a : Address) (s : Slice Node) (start steps : Slice U32) (b : Rows)
    (old : Usize) (want : U32) (next j : Usize)
    (search : run_15_loop0_loop0_loop0 s steps want next = ok (0#u32,j)) :
    run_15_loop0_loop0 ⟨0#usize,1#usize⟩ a idx.first 35#usize s start steps b (lane old 0#u32)
      want next core.num.U32.MAX = ok (b,lane old 0#u32,0#u32,j,core.num.U32.MAX) := by
  unfold run_15_loop0_loop0
  rw [loop.eq_1]; dsimp only
  rw [run_15_loop0_loop0.body,one_next,bind_pair];dsimp only
  rw [read_lane,bind_ok,ite_eq_left rfl,search,bind_pair,ite_eq_right (by decide),
    bind_ok,ite_eq_right (by simp),bind_ok];dsimp only
  rw [loop.eq_1];dsimp only
  rw [run_15_loop0_loop0.body,Wire.range_next_ge _ _ (by simp),bind_pair];dsimp only;rw [bind_ok]

theorem assign (idx : Job) (seed : Bytes) (hs : seed.length = 16) (t : Buffer)
    (ht : template (seedWords seed) 2#usize 2#usize = ok t) (b : Rows)
    (h : Frame (state t) 6 b) (a : Address) (s : Slice Node) (start steps : Slice U32)
    (old : Usize) (want : U32) (next : Usize) (w : U32) (j : Usize) (hj : j.val < 280)
    (hl : j.val < s.val.length) (ha : j.val < start.val.length)
    (search : run_15_loop0_loop0_loop0 s steps want next = ok (w,j))
    (pos : 0 < w.val) (hw : w.val ≤ 15) :
    ∃ (fin : State) (k : Usize),
      run_15_loop0_loop0 ⟨0#usize,1#usize⟩ a idx.first 35#usize s start steps b (lane old 0#u32)
        want next core.num.U32.MAX = ok (rateColumns fin,lane j w,w,k,w) ∧
      k.val = j.val + 1 ∧ Frame (state t) 6 (rateColumns fin) ∧ clearCapacity fin = fin ∧
      fin = Advance.input (state t) {stamp (view a) idx.first.val j.val with word3 := start.val[j.val].val}
        (Split.bytes s.val[j.val]) := by
  obtain ⟨u,hu,eu⟩ := select_chain idx a j hj
  unfold Job.atFn at hu
  obtain ⟨i,hi,ei⟩ := success (Slice.index_usize_spec start j ha)
  obtain ⟨x,hx,ex⟩ := success (Slice.index_usize_spec s j hl)
  obtain ⟨ab,da,fa,wa,dm,fm,wm,fin,hab,hd,hwa,hm,hwm,hc,ec,cap,ef⟩ :=
    build seed hs t ht b h {u with hash_adrs := ⟨i⟩} x
  obtain ⟨k,hk,ek⟩ := Wire.wrapping_add_ok j 1#usize (by scalar_tac)
  have add : Usize.wrapping_add ADRS 2#usize = 6#usize := by
    apply UScalar.eq_of_val_eq; simp [ADRS, UScalar.size_def]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  have low : core.cmp.impls.OrdU32.min core.num.U32.MAX w = w := by
    unfold core.cmp.impls.OrdU32.min
    rw [ite_eq_left (by change w.val < 4294967295; omega)]
  have ne : w ≠ 0#u32 := by scalar_tac
  have body : run_15_loop0_loop0.body a idx.first 35#usize s start steps ⟨0#usize,1#usize⟩ b (lane old 0#u32)
      want next core.num.U32.MAX = ok (.cont (⟨1#usize,1#usize⟩,rateColumns fin,lane j w,w,k,w)) := by
    rw [run_15_loop0_loop0.body,one_next,bind_pair];dsimp only
    rw [read_lane,bind_ok,ite_eq_left rfl,search,bind_pair,ite_eq_left (show w > 0#u32 from pos),
      clone_address,bind_ok,hu,bind_ok,hi,bind_ok,zerocopy.byteorder.U32BigEndian.set,bind_ok]
    have same : run_15_loop0_loop0_loop1 ⟨0#usize,6#usize⟩ b 0#usize (fm wm) =
        ok (rateColumns fin) := hc
    erw [hab,bind_ok,add,ADRS,hd,bind_pair,hwa,bind_ok,hx,bind_ok,Mono.ha_as_slice,bind_ok,
      lift,bind_ok,hm,bind_pair,hwm,bind_ok,lift,bind_ok,Mono.range_into_iter,bind_ok,same,bind_ok,
      change_lane,bind_pair,hk,bind_ok,read_lane j w,bind_ok,ite_eq_left (bne_iff_ne.mpr ne),
      low,bind_ok]
    rfl
  refine ⟨fin,k,?_,ek,ec,cap,?_⟩
  · unfold run_15_loop0_loop0
    rw [loop.eq_1];dsimp only;rw [body,bind_ok];dsimp only
    rw [loop.eq_1];dsimp only
    rw [run_15_loop0_loop0.body,Wire.range_next_ge _ _ (by simp),bind_pair];dsimp only;rw [bind_ok]
  · rw [ef,ei,ex,show view {u with hash_adrs := ⟨start.val[j.val]⟩} =
        {view u with word3 := start.val[j.val].val} by rfl,eu]

end SlhSignRelease.Path.Consecutive.Wots
