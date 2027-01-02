import Release.ForsAddress
import Release.T

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake SlhSignRelease.Sponge
open slh_dsa_gate_b.slh_dsa.hashes.shake.ManyUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0ForsTreeclosureUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0ForsTreeclosure_2ShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
namespace SlhSignRelease.Batch
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

open Direct Lanes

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

end SlhSignRelease.Batch
