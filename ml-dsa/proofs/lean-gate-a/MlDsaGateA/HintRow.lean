import MlDsaGateA.Funs
import MlDsaGateA.HintFacts

namespace MlDsaGateA.DecodeStrict
open Aeneas Aeneas.Std Result ControlFlow ml_dsa_gate_a ml_dsa.hint MlDsaGateA.HintFacts

abbrev Row := Array Bool 256#usize
abbrev Rows := Slice Row
def byte (x : Std.U8) := UInt8.ofBitVec x.bv
def wire {n : Usize} (a : Array Std.U8 n) := a.val.map byte

theorem wire_injective {n : Usize} : Function.Injective (@wire n) := by
  intro a b h
  apply (Array.eq_iff a b).mpr
  refine (show Function.Injective (List.map byte) from List.map_injective_iff.mpr ?_) h
  intro x y he
  have hb : x.bv = y.bv := by simpa [byte] using congrArg UInt8.toBitVec he
  cases x; cases y; simp_all

theorem cast_byte (b : Std.U8) : (core.convert.num.FromUsizeU8.from b).val = b.val := by
  unfold core.convert.num.FromUsizeU8.from
  simp only [UScalar.val, BitVec.toNat_setWidth]
  have hb : b.val < 256 := by scalar_tac
  have hpow : 256 ≤ 2 ^ System.Platform.numBits := by scalar_tac
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le hb hpow)

theorem iter_nil {T : Type} (s : Slice T) (i : Nat) (h : s.val.drop i = []) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (none, ⟨s, i⟩) := by
  have hi : ¬ i < s.len.val := by
    have h0 := congrArg List.length h
    rw [List.length_drop, List.length_nil] at h0
    simp [Slice.len]; omega
  unfold core.slice.iter.IteratorSliceIter.next
  exact dite_eq_right hi

theorem iter_cons {T : Type} (s : Slice T) (i : Nat) (x : T) (xs : List T)
    (h : s.val.drop i = x :: xs) :
    core.slice.iter.IteratorSliceIter.next ⟨s, i⟩ = ok (some x, ⟨s, i + 1⟩) ∧
    s.val.drop (i+1) = xs := by
  have hi : i < s.val.length := by
    have := congrArg List.length h
    rw [List.length_drop, List.length_cons] at this
    omega
  rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at h
  refine ⟨?_, h.2⟩
  simp [core.slice.iter.IteratorSliceIter.next, hi]
  exact h.1

theorem row_loop (xs : List Std.U8) (s : Slice Std.U8) (i : Nat) (hs : s.val.drop i = xs)
    (row : Row) (prev : Option Std.U8) :
    ∃ b r, unpack_row_loop ⟨s,i⟩ row prev = ok (b,r) ∧
      ((xs.map (·.val)).foldl specHintInnerStep
        (some (row.val.toArray, prev.map (·.val)))).map Prod.fst =
        if b then some r.val.toArray else none := by
  induction xs generalizing i row prev with
  | nil =>
    refine ⟨true, row, ?_, rfl⟩
    unfold unpack_row_loop
    rw [loop]
    simp [unpack_row_loop.body, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next_1,
      iter_nil s i hs]
  | cons x xs ih =>
    obtain ⟨hn, hx⟩ := iter_cons s i x xs hs
    let j := core.convert.num.FromUsizeU8.from x
    have hj : j.val = x.val := cast_byte _
    have hjr : j.val < row.val.length := by rw [row.property, hj]; scalar_tac
    have hm : Mono.ha_index_mut_usize row j = ok (row.val[j.val]'hjr, fun v => row.set j v) := by
      unfold Mono.ha_index_mut_usize Array.index_mut_usize Array.index_usize
      simp [List.getElem?_eq_getElem hjr]
    obtain ⟨b, r, he, hv⟩ := ih (i+1) hx (row.set j true) (some x)
    have upd : (row.set j true).val.toArray = row.val.toArray.set! x.val true := by
      simp [hj]
    rw [upd] at hv
    unfold unpack_row_loop at he ⊢
    cases prev with
    | none =>
      refine ⟨b, r, ?_, hv⟩
      have step : unpack_row_loop.body ⟨s,i⟩ row none = ok (cont (⟨s,i+1⟩, row.set j true, some x)) := by
        simp [unpack_row_loop.body, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next_1,
          hn, lift, ← show j = core.convert.num.FromUsizeU8.from x from rfl, hm]
      rw [loop]; dsimp only; rw [step, bind_ok]; exact he
    | some p =>
      by_cases bad : x.val ≤ p.val
      · refine ⟨false, row, ?_, ?_⟩
        · rw [loop]
          simp [unpack_row_loop.body, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next_1, hn, bad]
        · have hbad : x.val ≤ p.val := bad
          simp only [List.map_cons, List.foldl_cons, Option.map_some, specHintInnerStep,
            hbad, ↓reduceIte, specHintInner_foldl_none]
          rfl
      · refine ⟨b, r, ?_, ?_⟩
        · have step : unpack_row_loop.body ⟨s,i⟩ row (some p) = ok (cont (⟨s,i+1⟩, row.set j true, some x)) := by
            simp [unpack_row_loop.body, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next_1,
              hn, bad, lift, ← show j = core.convert.num.FromUsizeU8.from x from rfl, hm]
          rw [loop]; dsimp only; rw [step, bind_ok]; exact he
        · have hgood : ¬ x.val ≤ p.val := bad
          simp only [List.map_cons, List.foldl_cons, Option.map_some, specHintInnerStep, hgood, ↓reduceIte]
          exact hv

theorem row_eq (s : Slice Std.U8) (row : Row) :
    ∃ b r, unpack_row s row = ok (b,r) ∧
      ((s.val.map (·.val)).foldl specHintInnerStep (some (row.val.toArray, none))).map Prod.fst =
        if b then some r.val.toArray else none := by
  obtain ⟨b,r,he,hv⟩ := row_loop s.val s 0 (List.drop_zero) row none
  refine ⟨b,r,?_,hv⟩
  simp [unpack_row, SharedSliceU8.Insts.CoreIterTraitsCollectIntoIterator.into_iter,
    core.slice.Slice.iter, he]

theorem padding_loop (xs : List Std.U8) (s : Slice Std.U8) (i : Nat) (hs : s.val.drop i = xs) :
    zero_padding_loop ⟨s,i⟩ = ok (xs.all (fun x => byte x == 0)) := by
  induction xs generalizing i with
  | nil =>
    unfold zero_padding_loop
    rw [loop]
    simp [zero_padding_loop.body, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next_1,
      iter_nil s i hs]
  | cons x xs ih =>
    obtain ⟨hn, hx⟩ := iter_cons s i x xs hs
    have he : (byte x == 0) = (x == 0#u8) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
      constructor
      · intro hh; apply UScalar.eq_of_val_eq
        exact congrArg UInt8.toNat hh
      · rintro rfl; rfl
    specialize ih (i+1) hx
    unfold zero_padding_loop at ih ⊢
    rw [loop, List.all_cons, he]
    by_cases hz : x.val = 0
    · have hx0 : x = 0#u8 := UScalar.eq_of_val_eq hz
      subst x
      have step : zero_padding_loop.body ⟨s,i⟩ = ok (cont ⟨s,i+1⟩) := by
        simp [zero_padding_loop.body, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next_1, hn]
      simp only [step, bind_ok, beq_self_eq_true, Bool.true_and]
      exact ih
    · have heq : (x == 0#u8) = false := beq_eq_false_iff_ne.mpr (fun h => hz (congrArg UScalar.val h))
      rw [heq]
      simp [zero_padding_loop.body, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIterator.next_1, hn, hz]

theorem padding_eq (s : Slice Std.U8) :
    zero_padding s = ok (s.val.all (fun x => byte x == 0)) := by
  simp [zero_padding, SharedSliceU8.Insts.CoreIterTraitsCollectIntoIterator.into_iter,
    core.slice.Slice.iter, padding_loop _ s 0 List.drop_zero]

end MlDsaGateA.DecodeStrict
