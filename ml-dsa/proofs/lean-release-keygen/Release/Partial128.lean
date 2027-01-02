import Release.Full128

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Keccak
open ml_dsa_gate_a.sponge_cursor.u64_le_utils
open MlRelease.Sponge (Buffer atByte_ext mix mix_get bind_pair)
namespace MlRelease.Rate168
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem partial_refines (a : Buffer) (p : Usize) (data : Slice U8)
    (h : p.val + data.val.length ≤ 168) :
    ∃ out, absorb_partial_1 a p data = ok out ∧ state out = mix (state a) p.val data.val := by
  obtain ⟨b, back, he, hb, hc⟩ := view_mut a
  let s := b.to_slice.drop p
  have hs : s.val = b.val.drop p.val := by simp [s, Slice.drop]
  have bl : b.val.length = 168 := by simp
  have sl : s.val.length = 168 - p.val := by simp [hs]
  have hp : p.val ≤ b.to_slice.length := by simp; omega
  have hd : data.len.val ≤ s.length := by simp [Slice.len, Slice.length, sl]; omega
  let dst := Slice.from (s.val.slice 0 data.len.val) (by
    simp [List.slice, Slice.len])
  have ed : dst.val = s.val.take data.val.length := by simp [dst, List.slice, Slice.len]
  have hl : dst.val.length = data.val.length := by simp [ed, sl]; omega
  obtain ⟨out, ho, ol, oh⟩ := Sponge.partial_loop data dst hl
  change absorb_partial_1_loop ⟨0#usize, dst.len⟩ data dst = ok out at ho
  let upd := Slice.from (b.val.setSlice! p.val (s.val.setSlice! 0 out.val)) (by simp; scalar_tac)
  have ul : upd.val.length = (168#usize).val := by simp [upd]
  refine ⟨back (Array.from_slice b upd), ?_, ?_⟩
  · unfold absorb_partial_1
    have hm : Mono.array_index_mut_range_from b ⟨p⟩ =
        ok (s, fun x => Array.from_slice b (Slice.from (b.val.setSlice! p.val x.val) (by simp; scalar_tac))) := by
      unfold Mono.array_index_mut_range_from
      change Std.bind (Mono.slice_index_mut_range_from b.to_slice ⟨p⟩) _ = _
      unfold Mono.slice_index_mut_range_from core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
      rw [ite_eq_left hp, bind_pair]; simp only [Array.val_to_slice]; rfl
    have ht : Mono.slice_index_mut_range_to s ⟨data.len⟩ =
        ok (dst, fun x => Slice.from (s.val.setSlice! 0 x.val) (by simp)) := by
      unfold Mono.slice_index_mut_range_to core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
      rw [ite_eq_left hd]
    rw [he, bind_pair, hm, bind_pair]; dsimp only; rw [ht, bind_pair]
    simp only [Mono.range_into_iter, bind_ok, ho, Slice.from_val, upd]
  · apply atByte_ext
    intro j hj
    rw [hc _ _ hj, mix_get _ _ _ (by omega) _ hj]
    by_cases hj' : j < 168
    · rw [dite_eq_left hj']
      simp only [Array.from_slice_val _ _ ul, upd, Slice.from_val]
      by_cases hjp : j < p.val
      · rw [List.getElem_setSlice!_prefix _ _ _ _ (by omega), hb j hj', dite_eq_right (by omega)]
      rw [List.getElem_setSlice!_middle _ _ _ _ (by simp [sl]; omega)]
      by_cases he' : j - p.val < data.val.length
      · rw [List.getElem_setSlice!_middle _ _ _ _ (by omega)]
        simp only [Nat.sub_zero]
        rw [oh _ (by omega) (by omega), dite_eq_left (by omega)]
        simp only [ed, List.getElem_take, hs, List.getElem_drop, Nat.add_sub_of_le (by omega : p.val ≤ j)]
        rw [hb j hj']
      · rw [List.getElem_setSlice!_suffix _ _ _ _ (by omega), dite_eq_right (by omega)]
        simp only [hs, List.getElem_drop, Nat.add_sub_of_le (by omega : p.val ≤ j)]
        rw [hb j hj']
    · rw [dite_eq_right hj', dite_eq_right (by omega)]

end MlRelease.Rate168
