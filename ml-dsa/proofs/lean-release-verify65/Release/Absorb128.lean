import Release.Partial128
import Release.Full128
import Release.Portable

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Keccak
open ml_dsa_gate_a.sponge_cursor ml_dsa_gate_a.sponge_cursor.SpongeCursor_1168
open ml_dsa_gate_a.keccak.backends.soft
open MlRelease.Sponge (Buffer mix bind_pair)
namespace MlRelease.Rate168
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem set_cursor (c : SpongeCursor_1) (p : Usize) (h : p.val < 168) :
    ∃ d : SpongeCursor_1, set_pos c p = ok d ∧ d.pos.val = p.val := by
  have hmax : UScalar.max .U8 = 255 := by scalar_tac
  refine ⟨⟨UScalar.cast .U8 p⟩, ?_, ?_⟩
  · simp only [set_pos, show p < 168#usize from h, decide_true, massert, ↓reduceIte,
      bind_ok, Mono.try_u8, core.num.tryFromUScalar, hmax,
      show p.val ≤ 255 by omega, Mono.result_expect]
  · change (p.bv.setWidth 8).toNat = _
    rw [BitVec.toNat_setWidth, UScalar.bv_toNat, Nat.mod_eq_of_lt (by omega)]

theorem partition (data : Slice U8) :
    ∃ it : core.slice.iter.ChunksExact U8, core.slice.Slice.chunks_exact data 168#usize = ok it ∧
      (∀ c ∈ it.chunks, c.val.length = 168) ∧ it.remainder.val.length < 168 ∧
      it.chunks.flatMap Slice.val ++ it.remainder.val = data.val := by
  have go (xs : List U8) :
      let cs := Std.List.toChunksExact 168 (by decide) xs
      (∀ c ∈ cs.1, c.length = 168) ∧ cs.2.length < 168 ∧ cs.1.flatten ++ cs.2 = xs := by
    induction xs using (measure List.length).wf.induction with
    | h xs ih =>
      dsimp only
      rw [Std.List.toChunksExact]
      split
      · simp; assumption
      · have e := ih (xs.drop 168) (by
          change (xs.drop 168).length < xs.length
          rw [List.length_drop]; omega)
        simp only [List.mem_cons, List.flatten_cons, List.append_assoc, e.2.2,
          List.take_append_drop, and_true]
        refine ⟨?_, e.2.1⟩
        rintro c (rfl|hc)
        · simp; omega
        · exact e.1 _ hc
  unfold core.slice.Slice.chunks_exact
  rw [dite_eq_left (by decide)]
  refine ⟨_, rfl, ?_, by rw [Slice.from_val]; exact (go data.val).2.1, ?_⟩
  · intro c hc
    simp only [List.mem_map] at hc
    obtain ⟨x, _, rfl⟩ := hc
    rw [Slice.from_val]; exact (go data.val).1 x.val x.property
  · simp only [Slice.from_val, List.flatMap_def, List.map_map, Function.comp_def,
      List.attach_map_subtype_val]
    exact (go data.val).2.2

theorem blocks (cs : List (Slice U8)) (tail : Slice U8) (a : Buffer)
    (h : ∀ c ∈ cs, c.val.length = 168) :
    ∃ out, absorb_u64_le_loop1 ⟨cs, tail⟩ a keccak_p = ok out ∧
      ((cs.flatMap Slice.val).map Wire.byte).foldl (absorbByte 168) (state a, 0) =
        (state out, 0) := by
  induction cs generalizing a with
  | nil =>
    refine ⟨a, ?_, rfl⟩
    have done : absorb_u64_le_loop1.body keccak_p ⟨[], tail⟩ a = ok (.done a) := by
      rw [absorb_u64_le_loop1.body,
        core.slice.iter.IteratorChunksExact.next, bind_ok]; rfl
    unfold absorb_u64_le_loop1
    rw [loop.eq_1]; dsimp only; rw [done, bind_ok]
  | cons c cs ih =>
    have hc := h c (by simp)
    let b : Block := Array.from c.val hc
    have eb : b.val = c.val := by simp [b]
    have ct : Mono.try_shared_array 168#usize c =
        ok (.Ok b) := by
      unfold Mono.try_shared_array
        core.array.TryFromSharedArraySlice.try_from
      rw [dite_eq_left (show c.len = 168#usize by apply UScalar.eq_of_val_eq; simp [Slice.len, hc])]
    obtain ⟨mid, hm, em⟩ := full_refines a b
    rw [eb] at em
    let next := words (keccakF1600 (state mid))
    have body : absorb_u64_le_loop1.body keccak_p ⟨c :: cs, tail⟩ a =
        ok (.cont (⟨cs, tail⟩, next)) := by
      rw [absorb_u64_le_loop1.body,
        core.slice.iter.IteratorChunksExact.next, bind_pair]
      simp only [ct, bind_ok, Mono.result_expect, hm, keccak_soft_refines, next]
    obtain ⟨out, ho, he⟩ := ih next (fun x hx => h x (by simp [hx]))
    refine ⟨out, ?_, ?_⟩
    · unfold absorb_u64_le_loop1 at ho ⊢
      rw [loop.eq_1]; dsimp only; rw [body, bind_ok]; exact ho
    · rw [List.flatMap_cons, List.map_append, List.foldl_append, fold_mix (state a) 0 c.val (by decide)
        (by omega), ite_eq_left (by omega), ← em]
      exact he

def aligned (c : SpongeCursor_1) (a : Buffer) (data : Slice U8) : Result (SpongeCursor_1 × Buffer) := do
  let it ← core.slice.Slice.chunks_exact data 168#usize
  let mid ← absorb_u64_le_loop1 it a keccak_p
  let out ← if it.remainder.val.length = 0 then ok mid
    else u64_le_utils.absorb_partial_1 mid 0#usize it.remainder
  let d ← set_pos c it.remainder.len
  ok (d, out)

theorem aligned_refines (c : SpongeCursor_1) (a : Buffer) (data : Slice U8) :
    ∃ (d : SpongeCursor_1) (out : Buffer), aligned c a data = ok (d, out) ∧ d.pos.val < 168 ∧
      (Wire.bytes data).foldl (absorbByte 168) (state a, 0) = (state out, d.pos.val) := by
  obtain ⟨⟨cs, tail⟩, hp, hc, ht, he⟩ := partition data
  dsimp only at hc ht he
  obtain ⟨mid, hm, em⟩ := blocks cs tail a hc
  have tl : tail.len.val = tail.val.length := by simp [Slice.len]
  obtain ⟨d, hd, ed⟩ := set_cursor c tail.len (by omega)
  unfold aligned Wire.bytes
  rw [hp, bind_ok, hm, bind_ok, ← he, List.map_append, List.foldl_append, em,
    fold_mix _ _ _ (by decide) (by omega), ite_eq_right (show ¬ 0 + tail.val.length = 168 by omega)]
  dsimp only
  by_cases eq : tail.val.length = 0
  · refine ⟨d, mid, ?_, by omega, ?_⟩
    · rw [ite_eq_left eq, bind_ok, hd, bind_ok]
    · simp [List.eq_nil_of_length_eq_zero eq, mix, ed, tl]
  · obtain ⟨out, ho, eo⟩ := partial_refines mid 0#usize tail (by simp; omega)
    refine ⟨d, out, ?_, by omega, ?_⟩
    · rw [ite_eq_right eq, ho, bind_ok, hd, bind_ok]
    · simp [eo, ed, tl]

theorem absorb_refines (c : SpongeCursor_1) (a : Buffer) (data : Slice U8)
    (h : c.pos.val < 168) :
    ∃ (d : SpongeCursor_1) (out : Buffer), absorb_u64_le c a keccak_p data = ok (d, out) ∧
      d.pos.val < 168 ∧ (Wire.bytes data).foldl (absorbByte 168) (state a, c.pos.val) =
        (state out, d.pos.val) := by
  have same (it : core.slice.iter.ChunksExact U8) (s : Buffer) :
      absorb_u64_le_loop0 it s keccak_p = absorb_u64_le_loop1 it s keccak_p := by rfl
  unfold absorb_u64_le
  by_cases hz : c.pos = 0#u8
  · simp only [hz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      core.slice.iter.ChunksExact.getRemainder,
      Mono.identity, bind_ok,
      core.slice.Slice.is_empty, Slice.length, decide_eq_true_eq]
    exact aligned_refines c a data
  let p := core.convert.num.FromUsizeU8.from c.pos
  have ep : p.val = c.pos.val := core.convert.num.FromUsizeU8.from_val_eq _
  have hp : pos c = ok p := by
    unfold pos lift
    rw [bind_ok, ite_eq_left (show p < 168#usize by change p.val < 168; omega)]
  obtain ⟨r, hr, er⟩ : ∃ r : Usize, Usize.checked_sub 168#usize p = some r ∧
      r.val = 168 - p.val := by
    have e := Usize.checked_sub_bv_spec 168#usize p
    cases hx : Usize.checked_sub 168#usize p with
    | none => rw [hx] at e; simp at e; omega
    | some r => rw [hx] at e; exact ⟨r, rfl, e.2.1⟩
  have dl : data.len.val = data.val.length := by simp [Slice.len]
  simp only [bne_iff_ne, ite_eq_left hz, hp, bind_ok, lift, hr,
    core.option.Option.expect, Result.ofOption]
  by_cases hd : data.len < r
  · have hd' : data.len.val < r.val := hd
    obtain ⟨out, ho, eo⟩ := partial_refines a p data (by omega)
    obtain ⟨q, hq, eq⟩ := Wire.wrapping_add_ok p data.len (by scalar_tac)
    obtain ⟨d, he, ed⟩ := set_cursor c q (by omega)
    refine ⟨d, out, ?_, by omega, ?_⟩
    · rw [ite_eq_left hd, ho, bind_ok, hq, he, bind_ok]
    · rw [Wire.bytes, fold_mix _ _ _ h (by omega), ite_eq_right (by omega), eo, ep, ed, eq, ep, dl]
  · have hd' : ¬data.len.val < r.val := hd
    obtain ⟨head, tail, hs, hl, ht⟩ :
        ∃ head tail : Slice U8, core.slice.Slice.split_at data r = ok (head,tail) ∧
          head.val.length = r.val ∧ head.val ++ tail.val = data.val := by
      rw [core.slice.Slice.split_at, dite_eq_left (by change r.val ≤ data.val.length; omega)]
      refine ⟨_, _, rfl, ?_, ?_⟩ <;> simp [List.splitAt_eq]; omega
    obtain ⟨mid, hm, em⟩ := partial_refines a p head (by omega)
    obtain ⟨d, out, he, ed, eo⟩ := aligned_refines c (words (keccakF1600 (state mid))) tail
    refine ⟨d, out, ?_, ed, ?_⟩
    · rw [ite_eq_right hd, hs, bind_pair, hm, bind_ok, keccak_soft_refines, bind_ok]
      simp only [core.slice.iter.ChunksExact.getRemainder,
        Mono.identity, bind_ok,
        core.slice.Slice.is_empty, Slice.length, decide_eq_true_eq, same]
      exact he
    · rw [Wire.bytes, ← ht, List.map_append, List.foldl_append,
        fold_mix (state a) _ head.val h (by omega), ite_eq_left (by omega), ← ep, ← em]
      exact eo

def cursorState (s : shake.Shake_1) : State × Nat := (state s.state, s.cursor.pos.val)

theorem update_refines (s : shake.Shake_1) (data : Slice U8) (h : s.cursor.pos.val < 168) :
    ∃ t : shake.Shake_1, shake.Shake_1.Insts.DigestUpdate.update s data = ok t ∧
      t.cursor.pos.val < 168 ∧ cursorState t =
        (Wire.bytes data).foldl (absorbByte 168) (cursorState s) := by
  obtain ⟨d, out, he, hd, ho⟩ := absorb_refines s.cursor s.state data h
  refine ⟨{ s with state := out, cursor := d }, ?_, hd, ho.symm⟩
  let f := (s.state, s.cursor, data)
  let ans := ((out, s.cursor, data), (s.state, d, data))
  have call : shake.UpdateShake_1168.update.closure.Insts.CoreOpsFunctionFnOnceTupleArrowMut0ArrayU6425.call_once
      f keccak_p = ok ans := by
    unfold shake.UpdateShake_1168.update.closure.Insts.CoreOpsFunctionFnOnceTupleArrowMut0ArrayU6425.call_once
    change Std.bind (absorb_u64_le s.cursor s.state keccak_p data) _ = _
    rw [he, bind_ok]; rfl
  have soft : keccak.Keccak.with_p1600.Closure_2.Insts.KeccakBackendsBackendClosure.call_once_2 f =
      ok ans := by
    unfold keccak.Keccak.with_p1600.Closure_2.Insts.KeccakBackendsBackendClosure.call_once_2
    change Std.bind Backend.Insts.KeccakBackendsBackend.get_p1600 _ = _
    erw [Backend.Insts.KeccakBackendsBackend.get_p1600, bind_ok, call, bind_ok]; rfl
  have backend : keccak.Keccak.with_backend_3 s.keccak f = ok ans := by
    erw [absorb128_portable, soft]
    change Std.bind (ok ans) _ = _
    erw [bind_ok]; rfl
  have perm : keccak.Keccak.with_p1600_2 s.keccak f = ok ans := by
    unfold keccak.Keccak.with_p1600_2
    erw [backend]
    change Std.bind (ok ans) _ = _
    erw [bind_ok]; rfl
  have use : keccak.Keccak.with_f1600_2 s.keccak f = ok ans := by
    unfold keccak.Keccak.with_f1600_2
    erw [perm]
    change Std.bind (ok ans) _ = _
    erw [bind_ok]; rfl
  erw [shake.Shake_1.Insts.DigestUpdate.update, use, bind_ok]; rfl

end MlRelease.Rate168
