import Release.Message
import Release.Verify

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Keccak Spec.Fips204

namespace MlRelease
open Sponge Wire
set_option maxHeartbeats 1500000

private theorem eq_bytes (xs ys : List U8) :
    Mono.eqList Mono.MonoPartialEq.eq xs ys = ok (xs.map byte == ys.map byte) := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x xs ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      rw [Mono.eqList]
      change Std.bind (ok (x == y)) _ = _
      rw [bind_ok]
      by_cases h : x = y
      · subst y
        simp [ih]
      · have hn : byte x ≠ byte y := by
          intro e
          exact h (UScalar.eq_of_val_eq (congrArg UInt8.toNat e))
        simp [h, hn]

theorem challenge_eq (a b : Array U8 64#usize) :
    Mono.ha_eq a b = ok (wire a == wire b) :=
  eq_bytes a.val b.val

/-- Final steps of the portable verifier after the last encoded row. -/
noncomputable def finish (s : shake.Shake) (c : Array U8 64#usize) : Result Bool := do
  let buf : Array U8 64#usize ← Mono.ha_default
  let reader ← shake.Shake.Insts.DigestExtendableOutput.finalize_xof s
  let (dst, back) ← Mono.ha_as_mut_slice buf
  let (_, out) ← shake.ShakeReader.Insts.DigestXofReader.read reader dst
  Mono.ha_eq c (back out)

/-- Finalization and comparison use all 64 bytes of the challenge hash. -/
theorem finish_refines (s : shake.Shake) (c : Array U8 64#usize) (transcript : Bytes)
    (h : cursorState s = absorb 136 transcript) (hl : s.cursor.pos.val < 136) :
    finish s c = ok (wire c == shake256 transcript mlDsa87.lambdaBytes) := by
  let buf := Array.repeat 64#usize 0#u8
  have init : (Mono.ha_default : Result (Array U8 64#usize)) = ok buf := by
    change Std.bind (ok 0#u8) (fun x => ok (Array.repeat 64#usize x)) = _
    rw [bind_ok]
  obtain ⟨reader,last,out,hf,hr,er⟩ := finalize_refines s buf.to_slice hl
  have ol : out.val.length = (64#usize).val := by
    simpa [bytes, squeeze_length] using congrArg List.length er
  have he : wire (Array.from_slice buf out) = shake256 transcript mlDsa87.lambdaBytes := by
    rw [wire, Array.from_slice_val _ _ ol]
    change bytes out = _
    rw [er,h,Array.val_to_slice,Array.property]; rfl
  simp only [finish, init, hf, bind_ok, Mono.ha_as_mut_slice, Array.to_slice_mut]
  change Std.bind (shake.ShakeReader.Insts.DigestXofReader.read reader buf.to_slice) _ = _
  rw [hr, bind_ok]
  exact (challenge_eq c (Array.from_slice buf out)).trans (by rw [he])

/-- Absorb successive row slices using the extracted update routine. -/
noncomputable def absorbRows (s : shake.Shake) : List (Slice U8) → Result shake.Shake
  | [] => ok s
  | r :: rs => do
    let t ← shake.Shake.Insts.DigestUpdate.update s r
    absorbRows t rs

theorem absorbRows_refines (s : shake.Shake) (prefixBytes : Bytes) (rows : List (Slice U8))
    (h : cursorState s = absorb 136 prefixBytes) (hl : s.cursor.pos.val < 136) :
    ∃ t, absorbRows s rows = ok t ∧ t.cursor.pos.val < 136 ∧
      cursorState t = absorb 136 (prefixBytes ++ rows.flatMap bytes) := by
  induction rows generalizing s prefixBytes with
  | nil => exact ⟨s,rfl,hl,by simpa using h⟩
  | cons r rs ih =>
    obtain ⟨t,ht,lt,et⟩ := update_refines s r hl
    have e : cursorState t = absorb 136 (prefixBytes ++ bytes r) := by
      simp only [et,h,absorb,List.foldl_append]
    obtain ⟨u,hu,lu,eu⟩ := ih t _ e lt
    refine ⟨u,?_,lu,?_⟩
    · rw [absorbRows,ht,bind_ok,hu]
    · rw [eu,List.flatMap_cons,List.append_assoc]

/-- The challenge check in Algorithm 8, including the initial digest state,
the message representative and row-by-row updates. -/
theorem challenge_hash_refines (mu : Array U8 64#usize) (rows : List (Slice U8))
    (w1 : _root_.Array (_root_.Array Nat)) (c : Array U8 64#usize)
    (hw : rows.flatMap bytes = w1Encode mlDsa87 w1) :
    (do
      let s ← shake.Shake.Insts.CoreDefaultDefault.default
      let data ← Mono.ha_as_slice mu
      let t ← shake.Shake.Insts.DigestUpdate.update s data
      let u ← absorbRows t rows
      finish u c) = ok (wire c == shake256 (wire mu ++ w1Encode mlDsa87 w1) mlDsa87.lambdaBytes) := by
  obtain ⟨s,hs,es⟩ := initial
  have h : s.cursor.pos.val = 0 := congrArg Prod.snd es
  obtain ⟨t,ht,lt,et⟩ := update_refines s mu.to_slice (by omega)
  have e : cursorState t = absorb 136 (wire mu) := by simp only [et, es, bytes, Array.val_to_slice, absorb, wire]
  obtain ⟨u,hu,lu,eu⟩ := absorbRows_refines t _ rows e lt
  rw [hw] at eu
  rw [hs,bind_ok,Mono.ha_as_slice,bind_ok,ht,bind_ok,hu,bind_ok]
  exact finish_refines u c _ eu lu

end MlRelease
