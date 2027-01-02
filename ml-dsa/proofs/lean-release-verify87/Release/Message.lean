import Release.Shake
import Release.HintRow

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Keccak
open MlRelease.Sponge MlRelease.Wire ml_dsa.MuBuilder
namespace MlRelease
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

private theorem context_length (ctx : Slice U8) :
    ∃ c, U8.Insts.Module_latticeTruncateTruncateUsize.truncate ctx.len = ok c ∧
      byte c = UInt8.ofNat (bytes ctx).length := by
  unfold U8.Insts.Module_latticeTruncateTruncateUsize.truncate
  simp only [lift, bind_ok]
  refine ⟨_, rfl, ?_⟩
  apply UInt8.toNat_inj.mp
  change ((ctx.len.bv &&& (core.convert.num.FromUsizeU8.from core.num.U8.MAX).bv).setWidth 8).toNat =
    (bytes ctx).length % 256
  rw [BitVec.toNat_setWidth, BitVec.toNat_and, UScalar.bv_toNat, UScalar.bv_toNat,
    core.convert.num.FromUsizeU8.from_val_eq, show core.num.U8.MAX.val = 2^8 - 1 by
      unfold core.num.U8.MAX; rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]
  simp [bytes, Slice.len]

theorem mu_start (tr ctx : Slice U8) :
    ∃ t : shake.Shake, ml_dsa.MuBuilder.new tr ctx = ok t ∧ t.cursor.pos.val < 136 ∧
      cursorState t = absorb 136 (bytes tr ++ [0, UInt8.ofNat (bytes ctx).length] ++ bytes ctx) := by
  obtain ⟨s, hs, es⟩ := initial
  have h : s.cursor.pos.val = 0 := congrArg Prod.snd es
  obtain ⟨u, hu, lu, eu⟩ := update_refines s tr (by omega)
  obtain ⟨len, he, ee⟩ := context_length ctx
  let prefixBytes := Array.to_slice (Array.make 2#usize [0#u8, len])
  obtain ⟨v, hv, lv, ev⟩ := update_refines u prefixBytes lu
  have ep : bytes prefixBytes = [0, UInt8.ofNat (bytes ctx).length] := by rw [← ee]; rfl
  simp only [ml_dsa.MuBuilder.new, hs, hu, bind_ok, he, lift, core.slice.Slice.is_empty, Slice.length,
    decide_eq_true_eq]
  rw [hv, bind_ok]
  by_cases e : ctx.val.length = 0
  · refine ⟨v, ite_eq_left e, lv, ?_⟩
    have hempty : bytes ctx = [] := by simp [bytes, List.eq_nil_of_length_eq_zero e]
    rw [ev, ep, eu, es, hempty, List.append_nil, absorb, List.foldl_append]
  · obtain ⟨w, hw, lw, ew⟩ := update_refines v ctx lv
    refine ⟨w, ?_, lw, ?_⟩
    · rw [ite_eq_right e, hw, bind_ok]
    · rw [ew, ev, ep, eu, es, absorb, List.foldl_append, List.foldl_append]

private theorem mu_parts (xs : List (Slice U8)) (parts : Slice (Slice U8)) (i : Nat)
    (hi : parts.val.drop i = xs) (s : shake.Shake) (hs : s.cursor.pos.val < 136) :
    ∃ t : shake.Shake, message_loop ⟨parts, i⟩ s = ok t ∧ t.cursor.pos.val < 136 ∧
      cursorState t = (xs.flatMap bytes).foldl (absorbByte 136) (cursorState s) := by
  induction xs generalizing i s with
  | nil =>
    refine ⟨s, ?_, hs, rfl⟩
    have done : message_loop.body ⟨parts, i⟩ s = ok (.done s) := by
      rw [message_loop.body, DecodeStrict.iter_nil _ _ hi, bind_ok]; rfl
    unfold message_loop
    rw [loop.eq_1]; dsimp only; rw [done, bind_ok]
  | cons x xs ih =>
    obtain ⟨hn,ht⟩ := DecodeStrict.iter_cons _ _ _ _ hi
    obtain ⟨u,hu,lu,eu⟩ := update_refines s x hs
    have step : message_loop.body ⟨parts, i⟩ s = ok (.cont (⟨parts,i+1⟩,u)) := by
      rw [message_loop.body, hn, bind_pair]
      simp only [hu, bind_ok]
    obtain ⟨t,he,lt,et⟩ := ih (i+1) ht u lu
    refine ⟨t, ?_, lt, ?_⟩
    · unfold message_loop at he ⊢
      rw [loop.eq_1]; dsimp only; rw [step, bind_ok]; exact he
    · rw [et, eu, List.flatMap_cons, List.foldl_append]

/-- The two extracted builder calls frame the context and absorb the message
parts in order, returning the 64-byte representative from Algorithm 8. -/
theorem mu_refines (tr ctx : Slice U8) (parts : Slice (Slice U8)) :
    ∃ t out, ml_dsa.MuBuilder.new tr ctx = ok t ∧ message t parts = ok out ∧
      out.val.map byte = shake256 (bytes tr ++ ([0, UInt8.ofNat (bytes ctx).length] ++
        bytes ctx ++ parts.val.flatMap bytes)) 64 := by
  obtain ⟨t, ht, lt, et⟩ := mu_start tr ctx
  obtain ⟨u, hu, lu, eu⟩ := mu_parts parts.val parts 0 rfl t lt
  let buf := Array.repeat 64#usize 0#u8
  have init : (Mono.ha_default : Result (Array U8 64#usize)) = ok buf := by
    change Std.bind (ok 0#u8) (fun x => ok (Array.repeat 64#usize x)) = _
    rw [bind_ok]
  obtain ⟨reader,last,out,hf,hr,er⟩ := finalize_refines u buf.to_slice lu
  have ol : out.val.length = (64#usize).val := by
    simpa [bytes, squeeze_length] using congrArg List.length er
  refine ⟨t,Array.from_slice buf out,ht,?_,?_⟩
  · simp only [message, core.slice.Slice.iter, bind_ok, hu, init, hf, Mono.ha_as_mut_slice,
      Array.to_slice_mut]
    change Std.bind (shake.ShakeReader.Insts.DigestXofReader.read reader buf.to_slice) _ = _
    rw [hr, bind_ok]; rfl
  · rw [Array.from_slice_val _ _ ol]
    change bytes out = _
    rw [er, eu, et]
    simp only [shake256, sponge, absorb, shake256Rate, shakeDomainSep, List.foldl_append,
      Array.val_to_slice, Array.property]
    rfl

end MlRelease
