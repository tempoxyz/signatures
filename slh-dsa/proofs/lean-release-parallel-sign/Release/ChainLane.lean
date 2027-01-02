import Release.Chain
import Release.Seek

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake
open slh_dsa_gate_b.slh_dsa.hashes.shake.Chains_2UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0closure_3ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhSignRelease.Wots
open Direct Sponge Batch Lanes
set_option maxHeartbeats 55000
set_option maxRecDepth 6000

def lane (j : Usize) (w : U32) := singleton (⟨j,w⟩ : slh_dsa.hashes.shake.Lane)

theorem read_lane (j : Usize) (w : U32) :
    Mono.ha_index_usize (lane j w) 0#usize = ok (⟨j,w⟩ : slh_dsa.hashes.shake.Lane) := rfl

theorem change_lane (j : Usize) (w : U32) :
    Mono.ha_index_mut_usize (lane j w) 0#usize =
      ok (⟨j,w⟩,fun x => singleton x) := by
  unfold Mono.ha_index_mut_usize Array.index_mut_usize
  rw [show Array.index_usize (lane j w) 0#usize = ok ⟨j,w⟩ by rfl,bind_tc_ok]
  rfl

theorem saved_words (s : State) :
    Mono.array_from_fn_mut 2#usize run.closure_6.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut
      (rateColumns s, 0#usize) = ok (Array.make 2#usize [⟨s.l6⟩,⟨s.l7⟩]) := by
  apply tabulate
  intro i hi
  unfold run.closure_6.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut
  change Std.bind (lift (Usize.wrapping_add 6#usize i)) _ = _
  have hr (x : U64) : Mono.ha_index_usize (singleton x) 0#usize = ok x := rfl
  rcases show i.val = 0 ∨ i.val = 1 by simp at hi; omega with h|h
  · obtain rfl : i = 0#usize := UScalar.eq_of_val_eq h
    rw [add_zero,lift,bind_ok,read_element _ _ (by decide),bind_ok]
    change Std.bind (Mono.ha_index_usize (singleton (⟨s.l6⟩ : U64)) 0#usize) _ = _
    rw [hr,bind_ok];rfl
  · obtain rfl : i = 1#usize := UScalar.eq_of_val_eq h
    have e : Usize.wrapping_add 6#usize 1#usize = 7#usize := by
      apply UScalar.eq_of_val_eq; simp [UScalar.size_def]
      rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
    rw [e,lift,bind_ok,read_element _ _ (by decide),bind_ok]
    change Std.bind (Mono.ha_index_usize (singleton (⟨s.l7⟩ : U64)) 0#usize) _ = _
    rw [hr,bind_ok];rfl

theorem finish_lane (seed msg : Bytes) (st : State) (saved : Advance.Saved seed msg st)
    (s : Slice Node) (j : Usize) (hj : j.val < s.val.length) (w : U32) (hw : 0 < w.val) :
    ∃ x : Node, run_6_loop0_loop1 ⟨0#usize,1#usize⟩ s (rateColumns st) (lane j w) w =
        ok (s.set j x,lane j 0#u32) ∧ Split.bytes x = msg := by
  obtain ⟨addr,z,h6,h7,hmsg⟩ := saved
  let fin := finalize 136 31 (absorb 136 (seed ++ addr.bytes ++ z))
  let node := s.val[j.val]
  obtain ⟨out,ho,eo⟩ := store_node seed addr z node
  let x := Array.from_slice node out
  have rd : s.index_usize j = ok node := by
    obtain ⟨_,he,rfl⟩ := success (Slice.index_usize_spec s j hj)
    exact he
  have val : (Array.make 2#usize [(⟨st.l6⟩ : U64),⟨st.l7⟩]).to_slice = firstTwo fin := by
    rw [h6,h7]; apply Slice.ext; simp only [Array.make, firstTwo, Slice.from_val,Array.val_to_slice]; rfl
  have dif : w ≠ 0#u32 := by scalar_tac
  have sub : w.wrapping_sub w = 0#u32 := by
    have hb := w.bv.isLt; simp at hb; apply UScalar.eq_of_val_eq; simp [UScalar.size_def];omega
  have body : run_6_loop0_loop1.body (rateColumns st) w ⟨0#usize,1#usize⟩ s (lane j w) =
      ok (.cont (⟨1#usize,1#usize⟩,s.set j x,lane j 0#u32)) := by
    rw [run_6_loop0_loop1.body,one_next,bind_pair]
    dsimp only
    rw [read_lane,bind_ok,ite_eq_left (bne_iff_ne.mpr dif),change_lane,bind_pair,lift,sub,bind_ok]
    erw [read_lane j 0#u32,bind_ok,ite_eq_left rfl,saved_words,bind_ok,lift,val,bind_ok,
      Slice.index_mut_usize,rd,bind_tc_ok,bind_pair,Mono.ha_as_mut_slice,Array.to_slice_mut,bind_pair,
      ho,bind_ok];rfl
  have done : run_6_loop0_loop1.body (rateColumns st) w ⟨1#usize,1#usize⟩ (s.set j x) (lane j 0#u32)
      = ok (.done (s.set j x,lane j 0#u32)) := by
    rw [run_6_loop0_loop1.body,Wire.range_next_ge _ _ (by simp),bind_ok];rfl
  refine ⟨x,?_,eo.trans hmsg.symm⟩
  unfold run_6_loop0_loop1
  rw [loop.eq_1]; dsimp only; rw [body,bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [done,bind_ok]

end SlhSignRelease.Wots
