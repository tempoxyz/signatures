import Release.Keccak

open Aeneas Aeneas.Std Result slh_dsa_gate_b
open Spec.Keccak
namespace SlhKeygenRelease

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

private theorem read_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Array.index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  unfold Array.index_usize
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) = ok _
  rw [List.getElem?_eq_getElem hlt]

theorem read_write_xor (a : Array U64 25#usize) (i : Usize) (hi : i.val < 17)
    (v : U64) :
    ∃ d back, Array.index_usize a i = ok d ∧ Array.index_mut_usize a i = ok (d, back) ∧
      state (back (d ^^^ v)) =
        (state a).set i.val ((state a).get i.val ^^^ v.bv) := by
  obtain ⟨s, rfl⟩ : ∃ s : State, a = words s := ⟨_, (words_state a).symm⟩
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨
      i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 := by omega
  let d := ((words s).val[i.val]'(by rw [Std.Array.property]; simp; omega))
  have hread : Array.index_usize (words s) i = ok d := by
    exact read_ok _ _ (by simp; omega)
  refine ⟨d, Std.Array.set (words s) i, hread, ?_, ?_⟩
  · unfold Array.index_mut_usize
    rw [hread, bind_tc_ok]
  · rw [state_words, ← state_words (s.set i.val (s.get i.val ^^^ v.bv))]
    apply congrArg state
    apply Std.Array.ext
    rw [Std.Array.set_val_eq]
    unfold d
    simp only [words, Array.make]
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
    · obtain rfl : i = 0#usize := UScalar.eq_of_val_eq h; rfl
    · obtain rfl : i = 1#usize := UScalar.eq_of_val_eq h; rfl
    · obtain rfl : i = 2#usize := UScalar.eq_of_val_eq h; rfl
    · obtain rfl : i = 3#usize := UScalar.eq_of_val_eq h; rfl
    · obtain rfl : i = 4#usize := UScalar.eq_of_val_eq h; rfl
    · obtain rfl : i = 5#usize := UScalar.eq_of_val_eq h; rfl
    · obtain rfl : i = 6#usize := UScalar.eq_of_val_eq h; rfl
    · obtain rfl : i = 7#usize := UScalar.eq_of_val_eq h; rfl
    · obtain rfl : i = 8#usize := UScalar.eq_of_val_eq h; rfl
    · obtain rfl : i = 9#usize := UScalar.eq_of_val_eq h; rfl
    · obtain rfl : i = 10#usize := UScalar.eq_of_val_eq h; rfl
    · obtain rfl : i = 11#usize := UScalar.eq_of_val_eq h; rfl
    · obtain rfl : i = 12#usize := UScalar.eq_of_val_eq h; rfl
    · obtain rfl : i = 13#usize := UScalar.eq_of_val_eq h; rfl
    · obtain rfl : i = 14#usize := UScalar.eq_of_val_eq h; rfl
    · obtain rfl : i = 15#usize := UScalar.eq_of_val_eq h; rfl
    · obtain rfl : i = 16#usize := UScalar.eq_of_val_eq h; rfl

end SlhKeygenRelease

#print axioms SlhKeygenRelease.read_ok
