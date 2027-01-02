import Release.Keccak

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open Spec.Keccak
namespace MlRelease

set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

private theorem read_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Array.index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  unfold Array.index_usize
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) = ok _
  rw [List.getElem?_eq_getElem hlt]

theorem read_write_xor (a : Array U64 25#usize) (i : Usize) (hi : i.val < 21)
    (v : U64) :
    ∃ d back, Array.index_usize a i = ok d ∧ Array.index_mut_usize a i = ok (d, back) ∧
      state (back (d ^^^ v)) =
        (state a).set i.val ((state a).get i.val ^^^ v.bv) := by
  obtain ⟨s, rfl⟩ : ∃ s : State, a = words s := ⟨_, (words_state a).symm⟩
  have h : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨
      i.val = 6 ∨ i.val = 7 ∨ i.val = 8 ∨ i.val = 9 ∨ i.val = 10 ∨ i.val = 11 ∨
      i.val = 12 ∨ i.val = 13 ∨ i.val = 14 ∨ i.val = 15 ∨ i.val = 16 ∨
      i.val = 17 ∨ i.val = 18 ∨ i.val = 19 ∨ i.val = 20 := by omega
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
    rcases h with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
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
    · obtain rfl : i = 17#usize := UScalar.eq_of_val_eq h; rfl
    · obtain rfl : i = 18#usize := UScalar.eq_of_val_eq h; rfl
    · obtain rfl : i = 19#usize := UScalar.eq_of_val_eq h; rfl
    · obtain rfl : i = 20#usize := UScalar.eq_of_val_eq h; rfl

private theorem div8 (p : Usize) :
    ∃ w, (p / 8#usize : Result Usize) = ok w ∧ w.val = p.val / 8 := by
  change ∃ w, UScalar.div p 8#usize = ok w ∧ w.val = p.val / 8
  unfold UScalar.div
  rw [ite_eq_left (by simp; rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide)]
  exact ⟨_, rfl, BitVec.toNat_udiv⟩

private theorem rem8 (p : Usize) :
    ∃ w, (p % 8#usize : Result Usize) = ok w ∧ w.val = p.val % 8 := by
  change ∃ w, UScalar.rem p 8#usize = ok w ∧ w.val = p.val % 8
  unfold UScalar.rem
  rw [ite_eq_left (by simp)]
  exact ⟨_, rfl, BitVec.toNat_umod⟩

/-- The extracted SHAKE padding step followed by the portable permutation. -/
theorem pad_permute (s : shake.Shake) (h : s.cursor.pos.val < 136) :
    ∃ padded, shake.Shake136.pad s = ok padded ∧
      keccak.backends.soft.keccak_p padded.state =
        ok (words (finalize 136 31 (state s.state, s.cursor.pos.val))) := by
  let p := core.convert.num.FromUsizeU8.from s.cursor.pos
  have ep : p.val = s.cursor.pos.val := core.convert.num.FromUsizeU8.from_val_eq _
  have hp : sponge_cursor.SpongeCursor136.pos s.cursor = ok p := by
    unfold sponge_cursor.SpongeCursor136.pos lift
    rw [bind_ok, ite_eq_left (show p < 136#usize by change p.val < 136; omega)]
  obtain ⟨w, hw, ew⟩ := div8 p
  obtain ⟨b, hb, eb⟩ := rem8 p
  obtain ⟨k, hk, ek⟩ := div8 136#usize
  have hsub : Usize.wrapping_sub k 1#usize = 16#usize := by
    apply UScalar.eq_of_val_eq
    simp [UScalar.size_def, ek]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  let sep := U64.wrapping_shl (core.convert.num.FromU64U8.from shake.pad.SHAKE_PAD)
    (UScalar.cast .U32 (Usize.wrapping_mul 8#usize b))
  let last := U64.wrapping_shl 1#u64 (IScalar.hcast .U32 63#i32)
  have esep : sep.bv = (31#64 <<< (8 * (s.cursor.pos.val % 8))) := by
    have eb' : b.val < 8 := by omega
    have em : (Usize.wrapping_mul 8#usize b).val = 8 * b.val := by
      rw [Usize.wrapping_mul_val_eq, Nat.mod_eq_of_lt (by rw [UScalar.size_def]; scalar_tac)]
      rfl
    have ec : (UScalar.cast .U32 (Usize.wrapping_mul 8#usize b)).val = 8 * b.val := by
      change ((Usize.wrapping_mul 8#usize b).bv.setWidth 32).toNat = _
      rw [BitVec.toNat_setWidth, UScalar.bv_toNat, em, Nat.mod_eq_of_lt (by omega)]
    unfold sep shake.pad.SHAKE_PAD
    change BitVec.shiftLeft (31#64) ((UScalar.cast .U32 (Usize.wrapping_mul 8#usize b)).val % 64) = _
    rw [ec, Nat.mod_eq_of_lt (by omega), eb, ep]
    rfl
  obtain ⟨d, back, hd, hback, he⟩ := read_write_xor s.state w (by omega) sep
  obtain ⟨e, back', he', hback', hfinal⟩ :=
    read_write_xor (back (d ^^^ sep)) 16#usize (by decide) last
  unfold shake.Shake136.pad
  rw [hp, bind_ok, hw, bind_ok, hb, bind_ok]
  simp only [lift, bind_ok, hd, hback, hk, hsub]
  refine ⟨{ s with state := back' (e ^^^ last) }, ?_, ?_⟩
  · change Aeneas.Std.bind (Array.index_usize (back (d ^^^ sep)) 16#usize)
      (fun i7 => Aeneas.Std.bind (Array.index_mut_usize (back (d ^^^ sep)) 16#usize)
        (fun t => ok { s with state := t.2 (i7 ^^^ last) })) = _
    rw [he', bind_ok, hback', bind_ok]
  · rw [keccak_soft_refines]
    dsimp only
    rw [hfinal, he, ew, ep, esep]
    rfl

/-- The extracted SHAKE padding step followed by the portable permutation. -/
theorem pad_permute128 (s : shake.Shake_1) (h : s.cursor.pos.val < 168) :
    ∃ padded, shake.Shake_1168.pad s = ok padded ∧
      keccak.backends.soft.keccak_p padded.state =
        ok (words (finalize 168 31 (state s.state, s.cursor.pos.val))) := by
  let p := core.convert.num.FromUsizeU8.from s.cursor.pos
  have ep : p.val = s.cursor.pos.val := core.convert.num.FromUsizeU8.from_val_eq _
  have hp : sponge_cursor.SpongeCursor_1168.pos s.cursor = ok p := by
    unfold sponge_cursor.SpongeCursor_1168.pos lift
    rw [bind_ok, ite_eq_left (show p < 168#usize by change p.val < 168; omega)]
  obtain ⟨w, hw, ew⟩ := div8 p
  obtain ⟨b, hb, eb⟩ := rem8 p
  obtain ⟨k, hk, ek⟩ := div8 168#usize
  have hsub : Usize.wrapping_sub k 1#usize = 20#usize := by
    apply UScalar.eq_of_val_eq
    simp [UScalar.size_def, ek]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  let sep := U64.wrapping_shl (core.convert.num.FromU64U8.from shake.pad.SHAKE_PAD)
    (UScalar.cast .U32 (Usize.wrapping_mul 8#usize b))
  let last := U64.wrapping_shl 1#u64 (IScalar.hcast .U32 63#i32)
  have esep : sep.bv = (31#64 <<< (8 * (s.cursor.pos.val % 8))) := by
    have eb' : b.val < 8 := by omega
    have em : (Usize.wrapping_mul 8#usize b).val = 8 * b.val := by
      rw [Usize.wrapping_mul_val_eq, Nat.mod_eq_of_lt (by rw [UScalar.size_def]; scalar_tac)]
      rfl
    have ec : (UScalar.cast .U32 (Usize.wrapping_mul 8#usize b)).val = 8 * b.val := by
      change ((Usize.wrapping_mul 8#usize b).bv.setWidth 32).toNat = _
      rw [BitVec.toNat_setWidth, UScalar.bv_toNat, em, Nat.mod_eq_of_lt (by omega)]
    unfold sep shake.pad.SHAKE_PAD
    change BitVec.shiftLeft (31#64) ((UScalar.cast .U32 (Usize.wrapping_mul 8#usize b)).val % 64) = _
    rw [ec, Nat.mod_eq_of_lt (by omega), eb, ep]
    rfl
  obtain ⟨d, back, hd, hback, he⟩ := read_write_xor s.state w (by omega) sep
  obtain ⟨e, back', he', hback', hfinal⟩ :=
    read_write_xor (back (d ^^^ sep)) 20#usize (by decide) last
  unfold shake.Shake_1168.pad
  rw [hp, bind_ok, hw, bind_ok, hb, bind_ok]
  simp only [lift, bind_ok, hd, hback, hk, hsub]
  refine ⟨{ s with state := back' (e ^^^ last) }, ?_, ?_⟩
  · change Aeneas.Std.bind (Array.index_usize (back (d ^^^ sep)) 20#usize)
      (fun i7 => Aeneas.Std.bind (Array.index_mut_usize (back (d ^^^ sep)) 20#usize)
        (fun t => ok { s with state := t.2 (i7 ^^^ last) })) = _
    rw [he', bind_ok, hback', bind_ok]
  · rw [keccak_soft_refines]
    dsimp only
    rw [hfinal, he, ew, ep, esep]
    rfl

end MlRelease
