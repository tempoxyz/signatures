import Release.Absorb128

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Keccak
open ml_dsa_gate_a.sponge_cursor.u64_le_utils
open MlRelease.Sponge (Buffer success lane atByte extract toByte bind_pair)
namespace MlRelease.Rate168
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem squeeze_bytes (s : State) (p : Nat) (xs : List U8) (h : p + xs.length ≤ 168)
    (hx : ∀ j (hj : j < xs.length), xs[j].bv = atByte s (p+j)) :
    xs.map Wire.byte = squeeze 168 s p xs.length := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at h
    have e : x.bv = atByte s p := hx 0 (by simp)
    rw [List.map_cons, List.length_cons, squeeze, ite_eq_right (by omega : p ≠ 168)]
    refine congrArg₂ List.cons ?_ (ih (p+1) (by omega) ?_)
    · rw [Wire.byte, e, extract]
    · intro j hj
      rw [show p+1+j = p+(j+1) by omega]
      exact hx (j+1) (by simp [hj])

theorem read_partial (a : Buffer) (p : Usize) (dst : Slice U8)
    (h : p.val + dst.val.length ≤ 168) :
    ∃ out : Slice U8, squeeze_read_partial_1 a p dst = ok out ∧
      out.val.length = dst.val.length ∧ Wire.bytes out = squeeze 168 (state a) p.val dst.val.length := by
  obtain ⟨b, he, hb⟩ := view a
  let s := b.to_slice.drop p
  have hs : s.val = b.val.drop p.val := by simp [s, Slice.drop]
  have sl : s.val.length = 168 - p.val := by simp [hs]
  have hp : p.val ≤ b.to_slice.length := by simp; omega
  have hd : dst.len.val ≤ s.length := by simp [Slice.len, Slice.length, sl]; omega
  let src := Slice.from (s.val.slice 0 dst.len.val) (by simp [List.slice, Slice.len])
  have ed : src.val = s.val.take dst.val.length := by simp [src, List.slice, Slice.len]
  have hl : src.val.length = dst.val.length := by simp [ed, sl]; omega
  refine ⟨src, ?_, hl, ?_⟩
  · have ht : Mono.slice_index_range_to s ⟨dst.len⟩ = ok src := by
      unfold Mono.slice_index_range_to core.slice.index.SliceIndexRangeToUsizeSlice.index
      rw [ite_eq_left hd]
    have e : dst.len = src.len := by apply UScalar.eq_of_val_eq; simp [Slice.len, hl]
    simp only [squeeze_read_partial_1, he, bind_ok, Mono.array_index_range_from,
      Mono.slice_index_range_from, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
      hp, ↓reduceIte, Mono.slice_copy_from_slice, core.slice.Slice.copy_from_slice]
    rw [ht, bind_ok, ite_eq_left e]
  · rw [← hl]
    apply squeeze_bytes _ _ _ (by omega)
    intro j hj
    simp only [ed, List.getElem_take, hs, List.getElem_drop]
    exact hb _ (by omega)

theorem read_step (a : Buffer) (b : Block) (i : Usize) (hi : i.val < 21) :
    ∃ (next : Block) (k : Usize),
      squeeze_read_full_1_loop.body a b i = ok (.cont (next, k)) ∧ k.val = i.val + 1 ∧
      ∀ j (_hj : j < 8*k.val) (hj' : j < 168), (next.val[j]'(by simp; omega)).bv =
        if j < 8*i.val then (b.val[j]'(by simp; omega)).bv else atByte (state a) j := by
  obtain ⟨r, hr, hs, he⟩ := chunk_range i hi
  have hrg : r.start ≤ r.«end» ∧ r.«end».val ≤ b.to_slice.length := by
    change r.start.val ≤ r.«end».val ∧ _
    simp; omega
  obtain ⟨chunk, back, hc, cl, hb⟩ :
      ∃ (c : Slice U8) (back : Slice U8 → Block), Mono.byte_chunk8_mut b i = ok (c, back) ∧
        c.val.length = 8 ∧ ∀ v, (back v).val = b.val.setSlice! (8*i.val) v.val := by
    unfold Mono.byte_chunk8_mut
    rw [hr, bind_ok]
    change ∃ c back, Std.bind (Mono.slice_index_mut_range b.to_slice r) _ = ok (c, back) ∧ _
    unfold Mono.slice_index_mut_range core.slice.index.SliceIndexRangeUsizeSlice.index_mut
    rw [ite_eq_left hrg, bind_pair]
    refine ⟨_, _, rfl, ?_, ?_⟩
    · simp [List.slice, he, hs]; omega
    · intro v
      rw [Array.from_slice_val _ _ (by simp)]
      simp [hs]
  obtain ⟨k, hk, ek⟩ := Wire.usize_add_ok i 1#usize (by scalar_tac)
  obtain ⟨w, hw, ew⟩ := success (Array.index_usize_spec a i (by simp; omega))
  let src := (core.num.U64.to_le_bytes w).to_slice
  have el : chunk.len = src.len := by apply UScalar.eq_of_val_eq; simp [Slice.len, src, cl]
  have cp : Mono.slice_copy_from_slice chunk src = ok src := by
    rw [Mono.slice_copy_from_slice, core.slice.Slice.copy_from_slice, ite_eq_left el]
  refine ⟨back src, k, ?_, ek, ?_⟩
  · rw [squeeze_read_full_1_loop.body, ite_eq_left (show i < 21#usize from hi), hw, bind_ok,
      hc, bind_pair]
    simp only [lift, bind_ok, hk]
    rw [cp, bind_ok]
  intro j hj hj'
  simp only [hb]
  split
  · rw [List.getElem_setSlice!_prefix _ _ _ _ (by simp; omega)]
  · rw [List.getElem_setSlice!_middle _ _ _ _ (by simp [src]; simp at ek; omega)]
    simp only [src, Array.val_to_slice, toByte _ (j-8*i.val) (by simp at ek; omega), atByte,
      show j / 8 = i.val by simp at ek; omega, show j % 8 = j-8*i.val by simp at ek; omega,
      lane a i.val (by omega), ew]

theorem read_full (a : Buffer) (dst : Block) :
    ∃ b : Block, squeeze_read_full_1 a dst = ok b ∧
      b.val.map Wire.byte = squeeze 168 (state a) 0 168 := by
  let inv (i : Nat) (b : Block) := ∀ j, j < 8*i → ∀ hj : j < 168,
    (b.val[j]'(by simp; omega)).bv = atByte (state a) j
  have go (rem : Nat) (i : Usize) (buf : Block) (hr : i.val + rem = 21)
      (hbuf : inv i.val buf) :
      ∃ out, squeeze_read_full_1_loop a buf i = ok out ∧ inv 21 out := by
    induction rem generalizing i buf with
    | zero =>
      have ei : i.val = 21 := by omega
      refine ⟨buf, ?_, ei ▸ hbuf⟩
      unfold squeeze_read_full_1_loop
      rw [loop.eq_1]; dsimp only
      rw [squeeze_read_full_1_loop.body, ite_eq_right (show ¬ i < 21#usize by change ¬ i.val < 21; omega), bind_ok]
    | succ rem ih =>
      obtain ⟨next, k, he, ek, hn⟩ := read_step a buf i (by omega)
      have hnext : inv k.val next := by
        intro j hj hj'
        rw [hn j hj hj']
        split
        · exact hbuf j (by omega) hj'
        · rfl
      obtain ⟨out, ho, hv⟩ := ih k next (by omega) hnext
      refine ⟨out, ?_, hv⟩
      unfold squeeze_read_full_1_loop at ho ⊢
      rw [loop.eq_1]; dsimp only; rw [he, bind_ok]; exact ho
  obtain ⟨out, ho, hv⟩ := go 21 0#usize dst (by simp) (by simp [inv])
  refine ⟨out, ?_, ?_⟩
  · have em : (168#usize % 8#usize : Result Usize) = ok 0#usize := by
      obtain ⟨u, hu, eu⟩ := success (r := 168#usize % 8#usize) (p := fun u : Usize => u.val = 0)
        (by step; omega)
      rw [hu, show u = 0#usize from UScalar.eq_of_val_eq eu]
    rw [squeeze_read_full_1, ho, bind_ok, em, bind_ok]
    simp only [decide_true, massert, ↓reduceIte, bind_ok]
  · have len : out.val.length = 168 := by simp
    refine Eq.trans ?_ (congrArg (squeeze 168 (state a) 0) len)
    apply squeeze_bytes _ _ _ (by omega)
    intro j hj
    rw [Nat.zero_add]; exact hv j (by omega) (by omega)

end MlRelease.Rate168
