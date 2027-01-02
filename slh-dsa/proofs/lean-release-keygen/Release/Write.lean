import Release.Fill

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake SlhKeygenRelease.Sponge
open slh_dsa_gate_b.slh_dsa.hashes.shake.Many_2UIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0WotsPrfclosureUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0WotsPrfclosureShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhKeygenRelease.Batch
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

open Direct Lanes

theorem initial_digest :
    Mono.array_from_fn_mut 2#usize run.closure_6.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut_1 () =
      ok (firstColumns State.zero) := by
  apply tabulate
  intro i hi
  have hd : (Mono.ha_default : Result (Array U64 1#usize)) = ok (singleton 0#u64) := by
    simp [Mono.ha_default, Mono.MonoDefault.default]; rfl
  rw [run.closure_6.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut_1, hd, bind_ok]
  rcases show i.val = 0 ∨ i.val = 1 by simp at hi; omega with h|h
  · obtain rfl : i = 0#usize := UScalar.eq_of_val_eq h; rfl
  · obtain rfl : i = 1#usize := UScalar.eq_of_val_eq h; rfl

theorem digest_words (s : State) :
    Mono.array_from_fn_mut 2#usize run.closure_7.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut
      (firstColumns s, 0#usize) = ok (Array.make 2#usize [⟨s.l0⟩,⟨s.l1⟩]) := by
  apply tabulate
  intro i hi
  unfold run.closure_7.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut
  change Std.bind (Array.index_usize (firstColumns s) i) _ = _
  rw [read_element _ i hi, bind_ok]
  have hr (x : U64) : Mono.ha_index_usize (singleton x) 0#usize = ok x := rfl
  rcases show i.val = 0 ∨ i.val = 1 by simp at hi; omega with h|h
  · obtain rfl : i = 0#usize := UScalar.eq_of_val_eq h
    change Std.bind (Mono.ha_index_usize (singleton (⟨s.l0⟩ : U64)) 0#usize) _ = _
    rw [hr, bind_ok]; rfl
  · obtain rfl : i = 1#usize := UScalar.eq_of_val_eq h
    change Std.bind (Mono.ha_index_usize (singleton (⟨s.l1⟩ : U64)) 0#usize) _ = _
    rw [hr, bind_ok]; rfl

theorem one_next : Mono.range_next_usize ⟨0#usize,1#usize⟩ = ok (some 0#usize,⟨1#usize,1#usize⟩) := by
  obtain ⟨k,hk,ek⟩ := Wire.range_next_lt 0#usize 1#usize (by decide)
  rw [hk, show k = 1#usize from UScalar.eq_of_val_eq ek]

theorem add_zero (i : Usize) : i.wrapping_add 0#usize = i := by
  obtain ⟨j,hj,ej⟩ := Wire.wrapping_add_ok i 0#usize (by scalar_tac)
  exact hj.trans (UScalar.eq_of_val_eq (by simp [ej]))

theorem write_node (seed : Bytes) (addr : Adrs) (msg : Bytes) (s : Slice Node)
    (i : Usize) (hi : i.val < s.val.length) :
    ∃ x : Node, run_6_loop0_loop1 ⟨0#usize,1#usize⟩ s
      (firstColumns (finalize 136 31 (absorb 136 (seed ++ addr.bytes ++ msg)))) i =
        ok (s.set i x) ∧ x.val.map Wire.byte = T shake_128s seed addr msg := by
  let fin := finalize 136 31 (absorb 136 (seed ++ addr.bytes ++ msg))
  let d := firstColumns fin
  let node := s.val[i.val]
  obtain ⟨out,ho,eo⟩ := store_node seed addr msg node
  let x := Array.from_slice node out
  have rd : s.index_usize i = ok node := by
    obtain ⟨_,he,rfl⟩ := success (Slice.index_usize_spec s i hi)
    exact he
  have val : (Array.make 2#usize [(⟨fin.l0⟩ : U64),⟨fin.l1⟩]).to_slice = firstTwo fin := by
    apply Slice.ext; simp [Array.make, firstTwo, Slice.from_val]
  have body : run_6_loop0_loop1.body d i ⟨0#usize,1#usize⟩ s =
      ok (.cont (⟨1#usize,1#usize⟩,s.set i x)) := by
    rw [run_6_loop0_loop1.body, one_next, bind_pair]
    dsimp only
    erw [digest_words fin, bind_ok, lift, val, bind_ok, add_zero, lift, bind_ok,
      Slice.index_mut_usize, rd, bind_tc_ok, bind_pair, Mono.ha_as_mut_slice, Array.to_slice_mut,
      bind_pair, ho, bind_ok]
  have done : run_6_loop0_loop1.body d i ⟨1#usize,1#usize⟩ (s.set i x) = ok (.done (s.set i x)) := by
    rw [run_6_loop0_loop1.body, Wire.range_next_ge _ _ (by simp), bind_ok]; rfl
  refine ⟨x,?_,eo⟩
  unfold run_6_loop0_loop1
  rw [loop.eq_1]; dsimp only; rw [body, bind_ok]; dsimp only
  rw [loop.eq_1]; dsimp only; rw [done, bind_ok]

end SlhKeygenRelease.Batch
