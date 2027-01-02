import Release.Direct

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
namespace SlhSignRelease.Path
open Direct Sponge
set_option maxRecDepth 6000
set_option maxHeartbeats 2500000

theorem front {α : Type} {N : Usize} (a : Array α N) (count : Usize) (hc : count.val ≤ N.val) :
    ∃ (dst : Slice α) (back : Slice α → Array α N),
      Mono.array_index_mut_range_to a ⟨count⟩ = ok (dst,back) ∧ dst.val.length = count.val ∧
      ∀ s : Slice α, s.val.length = count.val →
        (back s).val.take count.val = s.val ∧
        Mono.array_index_range_to (back s) ⟨count⟩ = ok s := by
  change ∃ dst back, Std.bind (Mono.slice_index_mut_range_to a.to_slice ⟨count⟩) _ =
      ok (dst,back) ∧ _ ∧ _
  rw [Mono.slice_index_mut_range_to, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut,
    ite_eq_left (by simp [hc]), bind_pair]
  refine ⟨_,_,rfl,by simp [List.slice,hc],?_⟩
  intro s hs
  have h : (Array.from_slice a
      (Slice.from (a.to_slice.val.setSlice! 0 s.val) (by simp; scalar_tac))).val.take count.val =
      s.val := by
    simp [Array.from_slice, Slice.from_val, List.setSlice!, hs, Nat.min_eq_left hc,
      show count.val + (N.val - count.val) = N.val by omega]
  refine ⟨h,?_⟩
  rw [Mono.array_index_range_to,Mono.slice_index_range_to,
    core.slice.index.SliceIndexRangeToUsizeSlice.index,ite_eq_left (by simp [hc])]
  apply congrArg Result.ok
  apply Slice.ext
  simpa only [Slice.from_val, List.slice, Array.val_to_slice, Nat.sub_zero, List.drop_zero] using h

theorem transfer {N M : Usize} (a : Array Node N) (b : Array Node M)
    (n : Usize) (ha : n.val ≤ N.val) (hb : n.val ≤ M.val) :
    ∃ (dst : Slice Node) (f : Slice Node → Array Node M),
      Mono.array_index_mut_range_to b ⟨n⟩ = ok (dst,f) ∧ dst.val.length = n.val ∧
      ∀ s : Slice Node, s.val.length = n.val →
      ∃ (t : Slice Node) (g : Slice Node → Array Node N),
        Mono.array_index_mut_range_to a ⟨n⟩ = ok (t,g) ∧
        Mono.array_index_range_to (f s) ⟨n⟩ = ok s ∧
        Mono.slice_copy_from_slice t s = ok s ∧ (g s).val.take n.val = s.val := by
  obtain ⟨dst,f,hd,hl,hf⟩ := front b n hb
  obtain ⟨t,g,ht,hlt,hg⟩ := front a n ha
  refine ⟨dst,f,hd,hl,fun s hs => ⟨t,g,ht,(hf s hs).2,?_,(hg s hs).1⟩⟩
  rw [Mono.slice_copy_from_slice,core.slice.Slice.copy_from_slice,ite_eq_left]
  apply UScalar.eq_of_val_eq
  simp [Slice.len,hlt,hs]

end SlhSignRelease.Path
