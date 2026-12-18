import Spec.Shake256

namespace Spec.Keccak

/-- Below the rate boundary, absorption XORs each input byte into the state and
advances the cursor without invoking the permutation. -/
theorem feed_below_rate (s : State × Nat) (input : Bytes)
    (within : s.2 + input.length < 136) :
    input.foldl feed s =
      input.foldl (fun current byte => (xorByte current.1 current.2 byte, current.2 + 1)) s := by
  induction input generalizing s with
  | nil => rfl
  | cons byte rest ih =>
    have next : s.2 + 1 ≠ 136 := by simp only [List.length_cons] at within; omega
    simp only [List.foldl_cons, feed, ite_eq_right next]
    exact ih _ (by simp only [List.length_cons] at within; omega)

/-- A chunk that exactly fills the rate XORs every byte into its lane, then
permutes once and resets the cursor. -/
theorem feed_fills_rate (s : State × Nat) (input : Bytes)
    (cursor : s.2 < 136) (atRate : s.2 + input.length = 136) :
    input.foldl feed s =
      (permute (input.foldl (fun current byte =>
        (xorByte current.1 current.2 byte, current.2 + 1)) s).1, 0) := by
  induction input generalizing s with
  | nil =>
    simp only [List.length_nil, Nat.add_zero] at atRate
    omega
  | cons byte rest ih =>
    cases rest with
    | nil =>
      simp only [List.length_cons, List.length_nil] at atRate
      simp [feed, atRate]
    | cons next rest =>
      simp only [List.length_cons] at atRate
      have below : s.2 + 1 < 136 := by omega
      simp only [List.foldl_cons, feed, ite_eq_right (Nat.ne_of_lt below)]
      exact ih (xorByte s.1 s.2 byte, s.2 + 1) below (by
        simp only [List.length_cons]
        omega)

/-- At a rate crossing, the remaining input starts from the permuted lanes
and a zero cursor. The suffix may contain any number of further blocks. -/
theorem feed_split_rate (s : State × Nat) (input : Bytes)
    (cursor : s.2 < 136) (enough : 136 - s.2 ≤ input.length) :
    input.foldl feed s =
      (input.drop (136 - s.2)).foldl feed
        (permute ((input.take (136 - s.2)).foldl (fun current byte =>
          (xorByte current.1 current.2 byte, current.2 + 1)) s).1, 0) := by
  have atRate : s.2 + (input.take (136 - s.2)).length = 136 := by
    rw [List.length_take, Nat.min_eq_left enough]
    omega
  calc
    input.foldl feed s = ((input.take (136-s.2)) ++ (input.drop (136-s.2))).foldl feed s :=
      congrArg (List.foldl feed s) (List.take_append_drop _ _).symm
    _ = _ := by rw [List.foldl_append, feed_fills_rate s _ cursor atRate]

/-- One aligned word has one possible permutation boundary. -/
theorem feed_aligned_word (s : State × Nat) (input : Bytes)
    (within : s.2 < 136) (aligned : s.2 % 8 = 0) (word : input.length = 8) :
    input.foldl feed s =
      let written := input.foldl (fun current byte =>
        (xorByte current.1 current.2 byte, current.2 + 1)) s
      if s.2 = 128 then (permute written.1, 0) else written := by
  by_cases last : s.2 = 128
  · rw [if_pos last]
    exact feed_fills_rate s input within (by omega)
  · rw [if_neg last]
    exact feed_below_rate s input (by omega)

/-- Absorbing a full word before the suffix decreases the word-loop measure. -/
theorem feed_word_suffix (s : State × Nat) (word suffix : Bytes) (size : word.length = 8) :
    (word ++ suffix).foldl feed s = suffix.foldl feed (word.foldl feed s) ∧
      ((word ++ suffix).length / 8) = suffix.length / 8 + 1 := by
  simp only [List.foldl_append, List.length_append, size, true_and]
  omega

/-- The native padding projection applies both SHAKE markers before Keccak. -/
theorem finalize_padding (a : State) (pos : Nat) :
    finalize (a, pos) = permute (xorByte (xorByte a pos 0x1f) 135 0x80) := rfl

/-- Below the squeeze boundary the next output comes from the current block. -/
theorem squeeze_step_below_rate (a : State) (pos n : Nat) (within : pos < 136) :
    squeeze a pos (n+1) = extractByte a pos :: squeeze a (pos+1) n := by
  simp [squeeze, Nat.ne_of_lt within]

/-- The next output at the squeeze boundary comes from a freshly permuted block. -/
theorem squeeze_step_at_rate (a : State) (n : Nat) :
    squeeze a 136 (n+1) = extractByte (permute a) 0 :: squeeze (permute a) 1 n := rfl

end Spec.Keccak
