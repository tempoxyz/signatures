import Release.Read128
import Release.Pad

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Keccak
open ml_dsa_gate_a.sponge_cursor ml_dsa_gate_a.sponge_cursor.SpongeCursor_1168
open ml_dsa_gate_a.sponge_cursor.u64_le_utils ml_dsa_gate_a.keccak.backends.soft
open MlRelease.Sponge (Buffer success bind_pair)
namespace MlRelease.Rate168
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem squeeze_split (a : State) (n : Nat) (h : 168 ≤ n) :
    squeeze 168 a 0 n = squeeze 168 a 0 168 ++ squeeze 168 (keccakF1600 a) 0 (n-168) := by
  have go (k p : Nat) (hp : p+k = 168) : squeeze 168 a p (k+(n-168)) =
      squeeze 168 a p k ++ squeeze 168 (keccakF1600 a) 0 (n-168) := by
    induction k generalizing p with
    | zero =>
      have ep : p = 168 := by omega
      rw [ep, Nat.zero_add, squeeze, List.nil_append]
      cases n-168 <;> simp [squeeze]
    | succ k ih =>
      rw [show k+1+(n-168) = k+(n-168)+1 by omega]
      simp only [squeeze,
        ite_eq_right (show p ≠ 168 by omega)]
      exact congrArg (List.cons _) (ih (p+1) (by omega))
  simpa only [Nat.add_sub_of_le h] using go 168 0 rfl

abbrev Back := Slice U8 → Slice U8

theorem read_block_step (a : Buffer) (buf : Slice U8) (back : Back)
    (h : 168 ≤ buf.val.length) :
    ∃ (tail : Slice U8) (join : Back),
      squeeze_inner_u64_le_loop1.body keccak_p squeeze_read_full_1 back a buf =
        ok (.cont (back ∘ join, words (keccakF1600 (state a)), tail)) ∧
      tail.val.length = buf.val.length - 168 ∧
      ∀ t : Slice U8, t.val.length = tail.val.length →
        Wire.bytes (join t) = squeeze 168 (keccakF1600 (state a)) 0 168 ++ Wire.bytes t := by
  obtain ⟨⟨⟨head, tail⟩, put⟩, hs, hl, tl, _, _, hp⟩ :=
    success (core.slice.Slice.split_at_mut.spec buf 168#usize h)
  have el : head.len = 168#usize := UScalar.eq_of_val_eq (by simp [Slice.len]; exact hl)
  obtain ⟨b, restore, hb, er⟩ :
      ∃ (b : Block) (restore : core.result.Result Block core.array.TryFromSliceError → Slice U8),
        Mono.try_into_mut_bytes head = ok (.Ok b, restore) ∧
        ∀ x : Block, (restore (.Ok x)).val = x.val := by
    rw [Mono.try_into_mut_bytes, core.array.TryFromMutArraySlice.try_from, dite_eq_left el]
    refine ⟨_, _, rfl, ?_⟩
    intro x
    simp [show head.val.length = 168 from hl, Slice.length]
  obtain ⟨block, ho, eo⟩ := read_full (words (keccakF1600 (state a))) b
  rw [state_words] at eo
  refine ⟨tail, fun t => put (restore (.Ok block), t), ?_, tl, ?_⟩
  · have hn : ¬ buf.len < 168#usize := by change ¬ buf.len.val < 168; simp [Slice.len, h]
    unfold squeeze_inner_u64_le_loop1.body
    dsimp only
    rw [ite_eq_right hn, hs, bind_ok]
    change Std.bind (keccak_p a) _ = _
    rw [keccak_soft_refines, bind_ok, hb, bind_pair, Mono.result_expect_mut_bytes, bind_pair,
      ho, bind_ok]
    rfl
  · intro t ht
    have ep := hp (restore (.Ok block)) t (by simp [Slice.length, er]) (ht.trans tl)
    simp only [Wire.bytes, ep.1, er, List.map_append, eo]

/-- Finish a fresh output request, preserving the accumulated mutable-slice callback. -/
def readFrom (c : SpongeCursor_1) (a : Buffer) (buf : Slice U8) (back : Back) :
    Result (SpongeCursor_1 × Buffer × Slice U8) := do
  let (mid, tail, put) ← squeeze_inner_u64_le_loop1 back a keccak_p squeeze_read_full_1 buf
  let empty ← core.slice.Slice.is_empty tail
  let (last, rest) ← if empty then ok (mid, tail) else do
    let next ← keccak_p mid
    let out ← squeeze_read_partial_1 next 0#usize tail
    ok (next, out)
  let d ← set_pos c rest.len
  ok (d, last, put rest)

theorem read_from (c : SpongeCursor_1) (a : Buffer) (buf : Slice U8) (back : Back) :
    ∃ (d : SpongeCursor_1) (last : Buffer) (out : Slice U8),
      readFrom c a buf back = ok (d, last, back out) ∧
      Wire.bytes out = squeeze 168 (keccakF1600 (state a)) 0 buf.val.length := by
  induction buf using (measure (fun x : Slice U8 => x.val.length)).wf.induction generalizing a back with
  | h buf ih =>
    by_cases h : buf.val.length < 168
    · have hb : buf.len < 168#usize := by change buf.len.val < 168; simpa [Slice.len] using h
      have done : squeeze_inner_u64_le_loop1 back a keccak_p squeeze_read_full_1 buf =
          ok (a, buf, back) := by
        unfold squeeze_inner_u64_le_loop1
        rw [loop.eq_1]; dsimp only
        rw [squeeze_inner_u64_le_loop1.body]; dsimp only; rw [ite_eq_left hb, bind_ok]
      unfold readFrom
      rw [done, bind_ok]
      change ∃ d last out, Std.bind (core.slice.Slice.is_empty buf) _ = ok (d,last,back out) ∧ _
      simp only [core.slice.Slice.is_empty, Slice.length, bind_ok, decide_eq_true_eq]
      by_cases e : buf.val.length = 0
      · obtain ⟨d, hd, _⟩ := set_cursor c buf.len hb
        refine ⟨d, a, buf, ?_, by simp [Wire.bytes, List.eq_nil_of_length_eq_zero e, squeeze]⟩
        rw [ite_eq_left e, bind_pair, hd, bind_ok]
      · obtain ⟨out, ho, ol, eo⟩ := read_partial (words (keccakF1600 (state a))) 0#usize buf
          (by simp; omega)
        obtain ⟨d, hd, _⟩ := set_cursor c out.len (by simp [Slice.len, ol, h])
        refine ⟨d, words (keccakF1600 (state a)), out, ?_, eo⟩
        rw [ite_eq_right e, keccak_soft_refines, bind_ok, ho, bind_ok, bind_pair, hd, bind_ok]
    · obtain ⟨tail, join, hs, tl, hj⟩ := read_block_step a buf back (by omega)
      obtain ⟨d, last, out, he, eo⟩ := ih tail (by change tail.val.length < buf.val.length; omega)
        (words (keccakF1600 (state a))) (back ∘ join)
      have ol : out.val.length = tail.val.length := by
        simpa [Wire.bytes, squeeze_length] using congrArg List.length eo
      refine ⟨d, last, join out, ?_, ?_⟩
      · unfold readFrom squeeze_inner_u64_le_loop1 at he ⊢
        rw [loop.eq_1]; dsimp only; rw [hs, bind_ok]; exact he
      · rw [hj out ol, eo, state_words, tl, squeeze_split _ buf.val.length (by omega)]

theorem squeeze_refines (a : Buffer) (buf : Slice U8) :
    ∃ (d : SpongeCursor_1) (last : Buffer) (out : Slice U8),
      squeeze_read_u64_le ⟨0#u8⟩ a keccak_p buf = ok (d, last, out) ∧
      Wire.bytes out = squeeze 168 (keccakF1600 (state a)) 0 buf.val.length := by
  simp only [squeeze_read_u64_le, squeeze_inner_u64_le, bne_self_eq_false,
    Bool.false_eq_true, ↓reduceIte]
  exact read_from ⟨0#u8⟩ a buf id

end MlRelease.Rate168
