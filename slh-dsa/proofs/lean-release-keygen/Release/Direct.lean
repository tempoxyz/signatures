import Release.ByteView
import Release.Store
import Release.Pad

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205 SlhKeygenRelease.Sponge
open slh_dsa_gate_b.keccak.backends.soft slh_dsa_gate_b.slh_dsa.hashes.shake
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000

namespace SlhKeygenRelease.Sponge
theorem bind_pair {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← (ok (a, b) : Result (α × β)); f x y) = f a b := by
  rw [bind_ok]; rfl

end SlhKeygenRelease.Sponge
namespace SlhKeygenRelease.Direct
abbrev Node := Array U8 16#usize
abbrev Suite := slh_dsa_gate_b.slh_dsa.hashes.shake.Shake
def emptyState : Buffer := Array.repeat 25#usize 0#u64

theorem default_state : (Mono.ha_default : Result Buffer) = ok emptyState := by
  simp [Mono.ha_default, Mono.MonoDefault.default, emptyState]

theorem seed_copy (seed : Bytes) (hs : seed.length = 16) :
    ∃ (dst : Slice U64) (back : Slice U64 → Buffer) (src : Slice U64),
      Mono.array_index_mut_range_to emptyState ⟨2#usize⟩ = ok (dst, back) ∧
      Mono.array_index_range_to (seedWords seed) ⟨2#usize⟩ = ok src ∧
      Mono.slice_copy_from_slice dst src = ok src ∧
      (state (back src), 8 * (2#usize).val) = absorb 136 seed := by
  obtain ⟨x,y,he⟩ := seedShape seed hs.le
  rw [hs] at he
  unfold Mono.array_index_mut_range_to Mono.array_index_range_to Mono.slice_index_mut_range_to
    Mono.slice_index_range_to core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
    core.slice.index.SliceIndexRangeToUsizeSlice.index
  simp only [Array.to_slice_mut, Array.length_to_slice]
  change ∃ dst back src, Std.bind
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut ⟨2#usize⟩ emptyState.to_slice) _ =
    ok (dst, back) ∧ _ ∧ _ ∧ _
  rw [core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, ite_eq_left (by simp),
    bind_pair, ite_eq_left (by decide)]
  refine ⟨_, _, _, rfl, rfl, ?_, ?_⟩
  · rw [Mono.slice_copy_from_slice, core.slice.Slice.copy_from_slice, ite_eq_left]
    apply UScalar.eq_of_val_eq
    simp [Slice.len, List.slice]
  · rw [he]
    refine Prod.ext ?_ rfl
    dsimp only
    rw [← state_words (⟨x,y,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0⟩ : State)]
    apply congrArg state
    apply Std.Array.ext
    simp [emptyState, seedWords, he, Array.from_slice, Array.repeat, Array.make, Array.to_slice, Array.from_val,
      List.setSlice!, List.slice, Slice.from_val, words, State.toList]
    rfl

theorem pad_words (a : Buffer) (p : Usize) (hp : p.val < 17) :
    ∃ (v : U64) (b : U64 → Buffer) (w : U64) (c : U64 → Buffer),
      Array.index_usize a p = ok v ∧ Array.index_mut_usize a p = ok (v,b) ∧
      Array.index_usize (b (v ^^^ 31#u64)) 16#usize = ok w ∧
      Array.index_mut_usize (b (v ^^^ 31#u64)) 16#usize = ok (w,c) ∧
      keccak_p (c (w ^^^ U64.wrapping_shl 128#u64 (IScalar.hcast .U32 56#i32))) =
        ok (words (finalize 136 31 (state a, 8*p.val))) := by
  obtain ⟨v,b,hv,hb,eb⟩ := read_write_xor a p hp 31#u64
  obtain ⟨w,c,hw,hc,ec⟩ := read_write_xor (b (v ^^^ 31#u64)) 16#usize
    (by decide) (U64.wrapping_shl 128#u64 (IScalar.hcast .U32 56#i32))
  refine ⟨v,b,w,c,hv,hb,hw,hc,?_⟩
  rw [keccak_soft_refines, ec, eb]
  simp only [finalize, xorByte, show (8*p.val)/8 = p.val by omega, show (8*p.val)%8 = 0 by omega]
  rfl

theorem first_words (s : State) :
    Mono.array_index_range_to (words s) ⟨2#usize⟩ = ok (Lanes.firstTwo s) := by
  unfold Mono.array_index_range_to Mono.slice_index_range_to
    core.slice.index.SliceIndexRangeToUsizeSlice.index
  rw [ite_eq_left (by simp)]
  apply congrArg Result.ok
  apply Slice.ext
  simp [Lanes.firstTwo, words, Array.make, State.toList, List.slice]

theorem store_node (seed : Bytes) (addr : Adrs) (msg : Bytes) (dst : Node) :
    ∃ out, store (Lanes.firstTwo (finalize 136 31 (absorb 136 (seed ++ addr.bytes ++ msg))))
      dst.to_slice = ok out ∧ (Array.from_slice dst out).val.map Wire.byte =
        T shake_128s seed addr msg := by
  obtain ⟨out, ho, eo⟩ := Lanes.store_t_refines_fips205 seed addr msg dst.to_slice (by simp)
  have hl : out.val.length = (16#usize).val := by
    change Wire.bytes out = shake256 (seed ++ addr.bytes ++ msg) 16 at eo
    change out.val.length = 16
    simpa only [Wire.bytes, List.length_map, shake256_length] using congrArg List.length eo
  refine ⟨out,ho,?_⟩
  rw [Array.from_slice_val _ _ hl]; exact eo

theorem node_words :
    (typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE / 8#usize : Result Usize) = ok 2#usize := by
  unfold typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE
  obtain ⟨x,hx,ex⟩ := success (r := 16#usize / 8#usize) (p := fun x : Usize => x.val = 2)
    (by step; omega)
  rw [hx, show x = 2#usize from UScalar.eq_of_val_eq ex]

theorem default_node : (Mono.ha_default : Result Node) = ok (Array.repeat 16#usize 0#u8) := by
  simp [Mono.ha_default, Mono.MonoDefault.default]

end SlhKeygenRelease.Direct
