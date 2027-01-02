import Release.Partial

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Keccak
open ml_dsa_gate_a.sponge_cursor.u64_le_utils
open MlRelease.Sponge (Buffer success lane octet atByte atByte_ext toByte fromByte mix mix_get)
namespace MlRelease.Rate168
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

abbrev Block := Array U8 168#usize

theorem view (a : Buffer) :
    ∃ b : Block, Mono.le_word_bytes 168#usize a = ok b ∧
      ∀ j (hj : j < 168), (b.val[j]'(by simp; omega)).bv = atByte (state a) j := by
  unfold Mono.le_word_bytes
  rw [dite_eq_left (by decide)]
  refine ⟨_, rfl, ?_⟩
  intro j hj
  simp only [Array.from_val, List.getElem_ofFn]
  rw [toByte _ _ (by omega), atByte, lane _ _ (by omega)]

theorem view_mut (a : Buffer) :
    ∃ (b : Block) (back : Block → Buffer), Mono.le_word_bytes_mut 168#usize a = ok (b, back) ∧
      (∀ j (hj : j < 168), (b.val[j]'(by simp; omega)).bv = atByte (state a) j) ∧
      ∀ (c : Block) j, j < 200 → atByte (state (back c)) j =
        if h : j < 168 then (c.val[j]'(by simp; omega)).bv else atByte (state a) j := by
  obtain ⟨b, he, hb⟩ := view a
  unfold Mono.le_word_bytes_mut
  rw [he, bind_ok]
  refine ⟨b, _, rfl, hb, ?_⟩
  intro c j hj
  unfold atByte
  rw [lane _ _ (by omega), lane _ _ (by omega)]
  simp only [Array.from_val, List.getElem_ofFn]
  by_cases h : j < 168
  · rw [dite_eq_left h, dite_eq_left (by simp; omega), fromByte _ _ (by omega)]
    simp only [Array.from_val, List.getElem_ofFn, show 8 * (j / 8) + j % 8 = j by omega]
  · rw [dite_eq_right h, dite_eq_right (by simp; omega)]

theorem fold_mix (s : State) (p : Nat) (xs : List U8) (hp : p < 168)
    (h : p + xs.length ≤ 168) :
    (xs.map Wire.byte).foldl (absorbByte 168) (s, p) =
      if p + xs.length = 168 then (keccakF1600 (mix s p xs), 0)
      else (mix s p xs, p + xs.length) := by
  induction xs generalizing s p with
  | nil => simp [mix, Nat.ne_of_lt hp]
  | cons x xs ih =>
    simp only [List.length_cons] at h
    simp only [List.map_cons, List.foldl_cons, absorbByte, mix, List.length_cons]
    by_cases eq : p + 1 = 168
    · have e : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      simp [e, eq, mix]
    · rw [ite_eq_right eq, ih _ _ (by omega) (by omega), show p+1+xs.length = p+(xs.length+1) by omega]

theorem chunk_range (i : Usize) (hi : i.val < 21) :
    ∃ r : core.ops.range.Range Usize, Mono.byte_chunk8_range i = ok r ∧
      r.start.val = 8 * i.val ∧ r.«end».val = 8 * i.val + 8 := by
  obtain ⟨a, ha, ea⟩ := Wire.usize_mul_ok i 8#usize (by scalar_tac)
  obtain ⟨b, hb, eb⟩ := Wire.usize_add_ok a 8#usize (by scalar_tac)
  refine ⟨⟨a,b⟩, ?_, ?_, ?_⟩
  · unfold Mono.byte_chunk8_range; rw [ha, bind_ok, hb, bind_ok]
  · simp [ea, Nat.mul_comm]
  · simp [eb, ea, Nat.mul_comm]

theorem full_step (a : Buffer) (b : Block) (i : Usize) (hi : i.val < 21) :
    ∃ (next : Buffer) (k : Usize),
      absorb_full_1_loop.body b a i = ok (.cont (next, k)) ∧ k.val = i.val + 1 ∧
      ∀ j, j < 200 → atByte (state next) j =
        if h : j / 8 = i.val then atByte (state a) j ^^^ (b.val[j]'(by simp; omega)).bv
        else atByte (state a) j := by
  obtain ⟨r, hr, hs, he⟩ := chunk_range i hi
  have hrg : r.start ≤ r.«end» ∧ r.«end».val ≤ b.to_slice.length := by
    change r.start.val ≤ r.«end».val ∧ _
    simp; omega
  obtain ⟨chunk, hc, ec⟩ : ∃ c : Slice U8, Mono.byte_chunk8 b i = ok c ∧
      c.val = (b.val.drop (8*i.val)).take 8 := by
    unfold Mono.byte_chunk8 Mono.array_index_range Mono.slice_index_range
      core.slice.index.SliceIndexRangeUsizeSlice.index
    rw [hr, bind_ok, ite_eq_left hrg]
    refine ⟨_, rfl, ?_⟩
    simp [List.slice, hs, he]
  have cl : chunk.val.length = (8#usize).val := by simp [ec]; omega
  let bytes : Array U8 8#usize := Array.from chunk.val cl
  have ht : Mono.try_into_word_bytes chunk = ok (.Ok bytes) := by
    change (if h : chunk.val.length = (8#usize).val then
      ok (core.result.Result.Ok (Array.from chunk.val h)) else ok (.Err ())) = _
    rw [dite_eq_left cl]
  obtain ⟨k, hk, ek⟩ := Wire.usize_add_ok i 1#usize (by scalar_tac)
  have il : i.val < a.val.length := by simp; omega
  have rd : Array.index_usize a i = ok a.val[i.val] := by
    obtain ⟨_, heq, rfl⟩ := success (Array.index_usize_spec a i il)
    exact heq
  let w := core.num.U64.from_le_bytes bytes
  let next := a.set i (a.val[i.val] ^^^ w)
  refine ⟨next, k, ?_, ek, ?_⟩
  · rw [absorb_full_1_loop.body, ite_eq_left (show i < 21#usize from hi)]
    simp only [Array.index_mut_usize, rd, bind_tc_ok, bind_ok, hc, ht, Mono.result_expect,
      lift, hk, next, w]
    rfl
  intro j hj
  unfold atByte
  rw [lane _ _ (by omega), lane _ _ (by omega)]
  simp only [next, Array.set_val_eq]
  by_cases eq : j / 8 = i.val
  · rw [dite_eq_left eq]
    simp only [eq, List.getElem_set_self]
    have ew := fromByte bytes (j%8) (by omega)
    have eb : bytes.val = (b.val.drop (8*i.val)).take 8 := by simp only [bytes, Array.from_val, ec]
    simp only [eb, List.getElem_take, List.getElem_drop,
      show 8*i.val + j%8 = j by omega] at ew
    change octet (a.val[i.val].bv ^^^ w.bv) _ = _
    rw [← ew]
    simp [octet, w, BitVec.ushiftRight_xor_distrib, BitVec.setWidth_xor]
  · rw [dite_eq_right eq, List.getElem_set_ne (by omega)]

theorem full_refines (a : Buffer) (b : Block) :
    ∃ out, absorb_full_1 a b = ok out ∧ state out = mix (state a) 0 b.val := by
  let inv (i : Nat) (buf : Buffer) := ∀ j, j < 200 →
    atByte (state buf) j = if h : j < 8 * i ∧ j < 168 then
      atByte (state a) j ^^^ (b.val[j]'(by simp; omega)).bv else atByte (state a) j
  have go (rem : Nat) (i : Usize) (buf : Buffer) (hr : i.val + rem = 21)
      (hbuf : inv i.val buf) :
      ∃ out, absorb_full_1_loop buf b i = ok out ∧ inv 21 out := by
    induction rem generalizing i buf with
    | zero =>
      have ei : i.val = 21 := by omega
      refine ⟨buf, ?_, ei ▸ hbuf⟩
      unfold absorb_full_1_loop
      rw [loop.eq_1]; dsimp only
      rw [absorb_full_1_loop.body, ite_eq_right (show ¬ i < 21#usize by change ¬ i.val < 21; omega), bind_ok]
    | succ rem ih =>
      obtain ⟨next, k, he, ek, hn⟩ := full_step buf b i (by omega)
      have hnext : inv k.val next := by
        intro j hj
        rw [hn j hj, hbuf j hj]
        split_ifs <;> first | rfl | omega
      obtain ⟨out, ho, hv⟩ := ih k next (by omega) hnext
      refine ⟨out, ?_, hv⟩
      unfold absorb_full_1_loop at ho ⊢
      rw [loop.eq_1]; dsimp only; rw [he, bind_ok]; exact ho
  obtain ⟨out, ho, hv⟩ := go 21 0#usize a (by simp) (by simp [inv])
  refine ⟨out, ?_, ?_⟩
  · have em : (168#usize % 8#usize : Result Usize) = ok 0#usize := by
      obtain ⟨u, hu, eu⟩ := success (r := 168#usize % 8#usize) (p := fun u : Usize => u.val = 0)
        (by step; omega)
      rw [hu, show u = 0#usize from UScalar.eq_of_val_eq eu]
    rw [absorb_full_1, em, bind_ok]
    simp only [decide_true, massert, ↓reduceIte, bind_ok]
    exact ho
  · apply atByte_ext
    intro j hj
    rw [hv j hj, mix_get _ _ _ (by simp) _ hj]
    simp

end MlRelease.Rate168
