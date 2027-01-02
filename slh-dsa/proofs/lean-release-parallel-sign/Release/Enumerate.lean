import Release.Suite

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake
open slh_dsa_gate_b.slh_dsa.hashes.shake.HashSuiteShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0.h.closure_1.Insts.CoreOpsFunctionFnOnceTupleArrowMut0ArrayU6425
namespace SlhSignRelease.Direct
open Sponge Lanes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem iter_next {α : Type} (s : Slice α) (i : Nat) (hi : i < s.val.length) :
    core.slice.iter.IteratorSliceIter.next ⟨s,i⟩ = ok (some s.val[i], ⟨s,i+1⟩) := by
  simp [core.slice.iter.IteratorSliceIter.next, Slice.len, hi]
  exact Slice.getElem_Nat_eq s i hi

theorem iter_end {α : Type} (s : Slice α) :
    core.slice.iter.IteratorSliceIter.next ⟨s,s.val.length⟩ = ok (none, ⟨s,s.val.length⟩) := by
  simp [core.slice.iter.IteratorSliceIter.next, Slice.len]

abbrev Counted := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter U64)
def counted (ws : Slice U64) (i : Usize) : Counted := ⟨⟨ws,i.val⟩,i⟩

theorem enum_next (ws : Slice U64) (i : Usize) (hi : i.val < ws.val.length) :
    ∃ j : Usize, Mono.enumerate_next
      (counted ws i) = ok (some (i, ws.val[i.val]), counted ws j) ∧ j.val = i.val + 1 := by
  obtain ⟨j,hj,ej⟩ := Wire.usize_add_ok i 1#usize (by scalar_tac)
  refine ⟨j, ?_, ej⟩
  unfold Mono.enumerate_next
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next, counted]
  rw [iter_next _ _ hi, bind_pair]
  simp only [hj, bind_ok, ej, show (1#usize).val = 1 by rfl]

theorem enum_end (ws : Slice U64) (i : Usize) (hi : i.val = ws.val.length) :
    Mono.enumerate_next
      (counted ws i) = ok (none, counted ws i) := by
  unfold Mono.enumerate_next
  simp only [core.iter.adapters.enumerate.IteratorEnumerate.next, counted, hi]
  rw [iter_end, bind_ok]; rfl

theorem left_loop (a : Buffer) (it : Counted) :
    call_once_loop1 2#usize a it = call_once_loop0 6#usize a it := by
  have add : Usize.wrapping_add 2#usize ADRS = 6#usize := by
    apply UScalar.eq_of_val_eq; simp [ADRS, UScalar.size_def]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  unfold call_once_loop1 call_once_loop0
  simp only [call_once_loop1.body, call_once_loop0.body, lift, bind_ok, add]

theorem right_loop (a : Buffer) (it : Counted) :
    call_once_loop2 2#usize a it = call_once_loop0 8#usize a it := by
  have add : (Usize.wrapping_mul 2#usize 2#usize).wrapping_add ADRS = 8#usize := by
    apply UScalar.eq_of_val_eq; simp [ADRS, UScalar.size_def]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  unfold call_once_loop2 call_once_loop0
  simp only [call_once_loop2.body, call_once_loop0.body, lift, bind_ok, add]

theorem enum_fold (a : Buffer) (base : Usize) (ws : Slice U64)
    (h : base.val + ws.val.length < 17) :
    ∃ out, call_once_loop0 base a (counted ws 0#usize) = ok out ∧
      rateWords (state a,base.val) ws ws.val.length = (state out, base.val + ws.val.length) := by
  have go (n : Nat) (i : Usize) (b : Buffer) (hi : i.val + n = ws.val.length)
      (hb : rateWords (state a,base.val) ws i.val = (state b, base.val + i.val)) :
      ∃ out, call_once_loop0 base b (counted ws i) = ok out ∧
        rateWords (state a,base.val) ws ws.val.length = (state out, base.val + ws.val.length) := by
    induction n generalizing i b with
    | zero =>
      have eq : i.val = ws.val.length := by omega
      rw [eq] at hb
      have done : call_once_loop0.body base b (counted ws i) = ok (.done b) := by
        rw [call_once_loop0.body, enum_end ws i eq, bind_ok]; rfl
      refine ⟨b, ?_, hb⟩
      unfold call_once_loop0; rw [loop.eq_1]; dsimp only; rw [done, bind_ok]
    | succ n ih =>
      have lt : i.val < ws.val.length := by omega
      obtain ⟨j,hj,ej⟩ := enum_next ws i lt
      obtain ⟨p,hp,ep⟩ := Wire.wrapping_add_ok base i (by scalar_tac)
      obtain ⟨v,f,hv,hf,ef⟩ := read_write_xor b p (by omega) ws.val[i.val]
      let next := f (v ^^^ ws.val[i.val])
      have body : call_once_loop0.body base b (counted ws i) = ok (.cont (next, counted ws j)) := by
        rw [call_once_loop0.body, hj, bind_pair]
        change Std.bind (lift (base.wrapping_add i)) _ = _
        rw [hp, lift, bind_ok, hv, bind_ok, lift, bind_ok, hf, bind_ok]; rfl
      have en : rateWords (state a,base.val) ws j.val = (state next, base.val + j.val) := by
        rw [ej, rateWords, hb]
        simp only [List.getElem?_eq_getElem lt, Option.getD_some, next, ef, ep,
          show base.val + (i.val + 1) ≠ 17 by omega, ↓reduceIte, Nat.add_assoc]
      obtain ⟨out,ho,eo⟩ := ih j next (by omega) en
      refine ⟨out,?_,eo⟩
      unfold call_once_loop0 at ho ⊢
      rw [loop.eq_1]; dsimp only; rw [body,bind_ok]; exact ho
  exact go ws.val.length 0#usize a (by simp) rfl

theorem enum_absorb (a : Buffer) (base : Usize) (bs : Slice U8) (buf : Slice U64)
    (hl : bs.val.length = 16 ∨ bs.val.length = 32)
    (hb : buf.val.length = bs.val.length / 8) (h : base.val + buf.val.length < 17) :
    ∃ (ws : Slice U64) (out : Buffer), load bs buf = ok ws ∧ ws.val.length = buf.val.length ∧
      call_once_loop0 base a (counted ws 0#usize) = ok out ∧
      (Wire.bytes bs).foldl (absorbByte 136) (state a, 8*base.val) =
        (state out, 8*(base.val + buf.val.length)) := by
  obtain ⟨ws,hw,ew,_⟩ := load_absorb_refines_fips205 bs buf (state a) base.val hl (by omega) (.inl hb)
  obtain ⟨ws',hw',hl',_⟩ := load_refines_fips205 bs buf hl (.inl hb)
  rw [hw] at hw'
  obtain rfl := Result.ok_injective hw'
  obtain ⟨out,ho,eo⟩ := enum_fold a base ws (by omega)
  refine ⟨ws,out,hw,hl',ho,?_⟩
  rw [ew, ← hb, ← hl', eo]; rfl

end SlhSignRelease.Direct
