import Release.Shake
import Release.Context

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Keccak Spec.Fips205
open slh_dsa_gate_b.slh_dsa.hashes.shake
namespace SlhSignRelease.Sponge

set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

abbrev Hasher := slh_dsa_gate_b.shake.Shake
abbrev Iter := core.ops.range.Range Usize

/-- Each nested range consumes exactly the corresponding concatenation. -/
theorem update_range {α : Type} (xs : Slice α) (encode : α → Bytes)
    (body : Iter → Hasher → Result (ControlFlow (Iter × Hasher) Hasher))
    (done : ∀ s, body ⟨xs.len, xs.len⟩ s = ok (.done s))
    (next : ∀ (i k : Usize) (hi : i.val < xs.val.length)
      (_ : Mono.range_next_usize ⟨i, xs.len⟩ = ok (some i, ⟨k, xs.len⟩))
      (s : Hasher), s.cursor.pos.val < 136 →
      ∃ t : Hasher, body ⟨i,xs.len⟩ s = ok (.cont (⟨k,xs.len⟩, t)) ∧
        t.cursor.pos.val < 136 ∧ cursorState t =
          (encode xs.val[i.val]).foldl (absorbByte 136) (cursorState s))
    (s : Hasher) (h : s.cursor.pos.val < 136) :
    ∃ t : Hasher, loop (fun (i, u) => body i u) (⟨0#usize,xs.len⟩, s) = ok t ∧
      t.cursor.pos.val < 136 ∧ cursorState t =
        (xs.val.flatMap encode).foldl (absorbByte 136) (cursorState s) := by
  have hl : xs.len.val = xs.val.length := by simp [Slice.len]
  have go (rem : Nat) (i : Usize) (u : Hasher) (hu : u.cursor.pos.val < 136)
      (hr : i.val + rem = xs.val.length) :
      ∃ t : Hasher, loop (fun (j, v) => body j v) (⟨i,xs.len⟩, u) = ok t ∧
        t.cursor.pos.val < 136 ∧ cursorState t =
          ((xs.val.drop i.val).flatMap encode).foldl (absorbByte 136) (cursorState u) := by
    induction rem generalizing i u with
    | zero =>
      have ei : i = xs.len := UScalar.eq_of_val_eq (by omega)
      subst i
      refine ⟨u, ?_, hu, by simp [hl]⟩
      rw [loop.eq_1]; dsimp only; rw [done, bind_ok]
    | succ rem ih =>
      have hi : i.val < xs.val.length := by omega
      obtain ⟨k, hk, ek⟩ := Wire.range_next_lt i xs.len (by omega)
      obtain ⟨v, hv, hv', ev⟩ := next i k hi hk u hu
      obtain ⟨t, ht, ht', et⟩ := ih k v hv' (by omega)
      refine ⟨t, ?_, ht', ?_⟩
      · rw [loop.eq_1]; dsimp only; rw [hv, bind_ok]; exact ht
      · rw [et, ek, ev, List.drop_eq_getElem_cons hi, List.flatMap_cons, List.foldl_append]
  simpa only [show (0#usize).val = 0 from rfl, List.drop_zero] using
    go xs.val.length 0#usize s h (by simp)

theorem parts_refines (s : Hasher) (parts : Slice (Slice U8)) (h : s.cursor.pos.val < 136) :
    ∃ t : Hasher, absorb_parts s parts = ok t ∧ t.cursor.pos.val < 136 ∧
      cursorState t = (parts.val.flatMap Wire.bytes).foldl (absorbByte 136) (cursorState s) := by
  simp only [absorb_parts, Mono.range_into_iter, bind_ok, absorb_parts_loop]
  apply update_range parts Wire.bytes (absorb_parts_loop.body parts) _ _ s h
  · intro u
    rw [absorb_parts_loop.body, Wire.range_next_ge _ _ (by simp), bind_ok]; rfl
  · intro i k hi hk u hu
    obtain ⟨part, hp, ep⟩ := success (Slice.index_usize_spec parts i hi)
    obtain ⟨v, hv, hv', ev⟩ := update_refines u part hu
    refine ⟨v, ?_, hv', by rw [ev, ep]⟩
    rw [absorb_parts_loop.body, hk, bind_pair]
    simp only [hp, bind_ok, Mono.identity, hv]

def message (groups : Slice (Slice (Slice U8))) : Bytes :=
  groups.val.flatMap fun g => g.val.flatMap Wire.bytes

theorem message_refines (s : Hasher) (groups : Slice (Slice (Slice U8))) (h : s.cursor.pos.val < 136) :
    ∃ t : Hasher, absorb_msg s groups = ok t ∧ t.cursor.pos.val < 136 ∧
      cursorState t = (message groups).foldl (absorbByte 136) (cursorState s) := by
  simp only [absorb_msg, Mono.range_into_iter, bind_ok, absorb_msg_loop]
  apply update_range groups (fun g => g.val.flatMap Wire.bytes) (absorb_msg_loop.body groups) _ _ s h
  · intro u
    rw [absorb_msg_loop.body, Wire.range_next_ge _ _ (by simp), bind_ok]; rfl
  · intro i k hi hk u hu
    obtain ⟨group, hp, ep⟩ := success (Slice.index_usize_spec groups i hi)
    obtain ⟨v, hv, hv', ev⟩ := parts_refines u group hu
    refine ⟨v, ?_, hv', by rw [ev, ep]⟩
    rw [absorb_msg_loop.body, hk, bind_pair]
    simp only [hp, bind_ok, hv]

end SlhSignRelease.Sponge

namespace SlhSignRelease
open Sponge
open slh_dsa_gate_b.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

/-- The release hash suite's message digest, including nested multipart input
and the 30-byte output array, agrees with FIPS 205 SHAKE-128s. -/
theorem h_msg_refines (r seed root : Array U8 16#usize) (groups : Slice (Slice (Slice U8))) :
    ∃ out : Array U8 30#usize, h_msg r seed root groups = ok out ∧
      out.val.map Wire.byte = Hmsg shake_128s (r.val.map Wire.byte)
        (seed.val.map Wire.byte) (root.val.map Wire.byte) (message groups) := by
  obtain ⟨s, hs, es⟩ := initial
  have h : s.cursor.pos.val = 0 := congrArg Prod.snd es
  obtain ⟨t, ht, hl, et⟩ := update_refines s r.to_slice (by omega)
  obtain ⟨u, hu, ul, eu⟩ := update_refines t seed.to_slice hl
  obtain ⟨v, hv, vl, ev⟩ := update_refines u root.to_slice ul
  obtain ⟨w, hw, wl, ew⟩ := message_refines v groups vl
  let buf := Array.repeat 30#usize 0#u8
  have init : (slh_dsa_gate_b.Aeneas.Std.Mono.ha_default : Result (Array U8 30#usize)) = ok buf := by
    change Std.bind (ok 0#u8) (fun x => ok (Array.repeat 30#usize x)) = _
    rw [bind_ok]
  obtain ⟨out, ho, eo⟩ := finalize_refines w buf.to_slice wl
  have ol : out.val.length = (30#usize).val := by
    simpa [Wire.bytes, squeeze_length] using congrArg List.length eo
  refine ⟨Array.from_slice buf out, ?_, ?_⟩
  · unfold h_msg
    simp only [hs, bind_ok, Mono.ha_as_slice, digest.Update.chain.default,
      Mono.identity, ht,
      slh_dsa.verifying_key.PkSeed.Insts.CoreConvertAsRefSliceU8.as_ref,
      hu, hv, hw, init, Mono.ha_as_mut_slice,
      Array.to_slice_mut]
    change Std.bind (digest.ExtendableOutput.finalize_xof_into.default w buf.to_slice) _ = _
    rw [ho, bind_ok]
  · simp only [Array.from_slice_val _ _ ol]
    change Wire.bytes out = shake256 (r.val.map Wire.byte ++ seed.val.map Wire.byte ++
      root.val.map Wire.byte ++ message groups) 30
    rw [eo, ew, ev, eu, et, es]
    simp only [shake256, sponge, absorb, shake256Rate, shakeDomainSep, List.foldl_append,
      Wire.bytes, Array.val_to_slice, Array.property]
    rfl

theorem framed_h_msg_refines (r seed root : Array U8 16#usize) (msg ctx : Slice U8) :
    ∃ out : Array U8 30#usize, h_msg r seed root (framed msg ctx) = ok out ∧
      out.val.map Wire.byte = Hmsg shake_128s (r.val.map Wire.byte)
        (seed.val.map Wire.byte) (root.val.map Wire.byte)
        ([0, UInt8.ofNat (bytes ctx).length] ++ bytes ctx ++ bytes msg) := by
  rw [← framed_bytes]
  exact h_msg_refines r seed root (framed msg ctx)

/-- Algorithm 19's randomizer, including arbitrary multipart messages. -/
theorem prf_msg_refines (prf rand : Array U8 16#usize) (groups : Slice (Slice (Slice U8))) :
    ∃ out : Array U8 16#usize, prf_msg prf rand groups = ok out ∧
      out.val.map Wire.byte = PRFmsg shake_128s (prf.val.map Wire.byte)
        (rand.val.map Wire.byte) (message groups) := by
  obtain ⟨s, hs, es⟩ := initial
  have h : s.cursor.pos.val = 0 := congrArg Prod.snd es
  obtain ⟨t, ht, hl, et⟩ := update_refines s prf.to_slice (by omega)
  obtain ⟨u, hu, ul, eu⟩ := update_refines t rand.to_slice hl
  obtain ⟨w, hw, wl, ew⟩ := message_refines u groups ul
  let buf := Array.repeat 16#usize 0#u8
  have init : (slh_dsa_gate_b.Aeneas.Std.Mono.ha_default : Result (Array U8 16#usize)) = ok buf := by
    change Std.bind (ok 0#u8) (fun x => ok (Array.repeat 16#usize x)) = _
    rw [bind_ok]
  obtain ⟨out, ho, eo⟩ := finalize_refines w buf.to_slice wl
  have ol : out.val.length = (16#usize).val := by
    simpa [Wire.bytes, squeeze_length] using congrArg List.length eo
  refine ⟨Array.from_slice buf out, ?_, ?_⟩
  · unfold prf_msg
    simp only [hs, bind_ok, Mono.ha_as_slice, digest.Update.chain.default, Mono.identity,
      slh_dsa.signing_key.SkPrf.Insts.CoreConvertAsRefSliceU8.as_ref, ht,
      hu, hw, init, Mono.ha_as_mut_slice, Array.to_slice_mut]
    change Std.bind (digest.ExtendableOutput.finalize_xof_into.default w buf.to_slice) _ = _
    rw [ho, bind_ok]
  · simp only [Array.from_slice_val _ _ ol]
    change Wire.bytes out = shake256 (prf.val.map Wire.byte ++ rand.val.map Wire.byte ++
      message groups) 16
    rw [eo, ew, eu, et, es]
    simp only [shake256, sponge, absorb, shake256Rate, shakeDomainSep, List.foldl_append,
      Wire.bytes, Array.val_to_slice, Array.property]
    rfl

end SlhSignRelease
