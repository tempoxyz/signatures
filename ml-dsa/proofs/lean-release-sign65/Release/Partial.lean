import Release.ByteView

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Keccak
open ml_dsa_gate_a.sponge_cursor.u64_le_utils
namespace MlRelease65.Sponge
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem bind_pair {α β γ : Type} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← (ok (a, b) : Result (α × β)); f x y) = f a b := by
  rw [bind_ok]; rfl

theorem partial_loop (data dst : Slice U8) (h : dst.val.length = data.val.length) :
    ∃ out : Slice U8, absorb_partial_loop ⟨0#usize, dst.len⟩ data dst = ok out ∧
      out.val.length = dst.val.length ∧
      ∀ j (hj : j < dst.val.length) (ho : j < out.val.length), (out.val[j]'ho).bv =
        dst.val[j].bv ^^^ (data.val[j]'(by omega)).bv := by
  let n := dst.len
  have hn : n.val = dst.val.length := by simp [n, Slice.len]
  let inv (i : Usize) (buf : Slice U8) := buf.val.length = dst.val.length ∧
    ∀ j (hj : j < dst.val.length) (ho : j < buf.val.length), (buf.val[j]'ho).bv =
      if j < i.val then dst.val[j].bv ^^^ (data.val[j]'(by omega)).bv else dst.val[j].bv
  have go (rem : Nat) (i : Usize) (buf : Slice U8) (hr : i.val + rem = n.val)
      (hbuf : inv i buf) : ∃ out, absorb_partial_loop ⟨i, n⟩ data buf = ok out ∧ inv n out := by
    induction rem generalizing i buf with
    | zero =>
      obtain rfl : i = n := UScalar.eq_of_val_eq (by omega)
      refine ⟨buf, ?_, hbuf⟩
      unfold absorb_partial_loop
      rw [loop.eq_1]
      have done : absorb_partial_loop.body data ⟨n,n⟩ buf = ok (.done buf) := by
        rw [absorb_partial_loop.body, Wire.range_next_ge n n (by simp), bind_ok]; rfl
      dsimp only; rw [done, bind_ok]
    | succ rem ih =>
      obtain ⟨k, hk, ek⟩ := Wire.range_next_lt i n (by omega)
      obtain ⟨hl, hv⟩ := hbuf
      have hd : i.val < data.val.length := by omega
      have hb : i.val < buf.val.length := by omega
      let next := buf.set i (buf.val[i.val] ^^^ data.val[i.val])
      have body : absorb_partial_loop.body data ⟨i, n⟩ buf = ok (.cont (⟨k, n⟩, next)) := by
        have read (s : Slice U8) (hs : i.val < s.val.length) :
            Slice.index_usize s i = ok s.val[i.val] := by
          obtain ⟨_, heq, rfl⟩ := success (Slice.index_usize_spec s i hs)
          exact heq
        rw [absorb_partial_loop.body, hk, bind_pair]
        simp only [bind_ok, read data hd, read buf hb, lift, Slice.index_mut_usize, bind_tc_ok]
        rfl
      have hi : inv k next := by
        refine ⟨by simp [next, hl], ?_⟩
        intro j hj hbound
        simp only [next, Slice.set_val_eq]
        by_cases e : j = i.val
        · subst j
          rw [List.getElem_set_self, ite_eq_left (by omega)]
          change buf.val[i.val].bv ^^^ data.val[i.val].bv = _
          rw [hv i.val hj hb, ite_eq_right (by omega)]
        · rw [List.getElem_set_ne (by omega), hv j hj (by omega)]
          split_ifs <;> first | rfl | omega
      obtain ⟨out, ho, hs⟩ := ih k next (by omega) hi
      refine ⟨out, ?_, hs⟩
      unfold absorb_partial_loop at ho ⊢
      rw [loop.eq_1]; dsimp only; rw [body, bind_ok]; exact ho
  obtain ⟨out, ho, hl, hv⟩ := go n.val 0#usize dst (by simp) (by simp [inv])
  refine ⟨out, ho, hl, ?_⟩
  intro j hj hbound
  rw [hv j hj (by omega), ite_eq_left (by omega)]

theorem partial_refines (a : Buffer) (p : Usize) (data : Slice U8)
    (h : p.val + data.val.length ≤ 136) :
    ∃ out, absorb_partial a p data = ok out ∧ state out = mix (state a) p.val data.val := by
  obtain ⟨b, back, he, hb, hc⟩ := view_mut a
  let s := b.to_slice.drop p
  have hs : s.val = b.val.drop p.val := by simp [s, Slice.drop]
  have bl : b.val.length = 136 := by simp
  have sl : s.val.length = 136 - p.val := by simp [hs]
  have hp : p.val ≤ b.to_slice.length := by simp; omega
  have hd : data.len.val ≤ s.length := by simp [Slice.len, Slice.length, sl]; omega
  let dst := Slice.from (s.val.slice 0 data.len.val) (by
    simp [List.slice, Slice.len])
  have ed : dst.val = s.val.take data.val.length := by simp [dst, List.slice, Slice.len]
  have hl : dst.val.length = data.val.length := by simp [ed, sl]; omega
  obtain ⟨out, ho, ol, oh⟩ := partial_loop data dst hl
  let upd := Slice.from (b.val.setSlice! p.val (s.val.setSlice! 0 out.val)) (by simp; scalar_tac)
  have ul : upd.val.length = (136#usize).val := by simp [upd]
  refine ⟨back (Array.from_slice b upd), ?_, ?_⟩
  · unfold absorb_partial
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
    by_cases hj' : j < 136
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

end MlRelease65.Sponge
