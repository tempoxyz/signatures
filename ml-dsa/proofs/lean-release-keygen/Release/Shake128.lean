import Release.Squeeze128

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Keccak
open ml_dsa_gate_a.sponge_cursor ml_dsa_gate_a.sponge_cursor.SpongeCursor_1168
open ml_dsa_gate_a.keccak.backends.soft
open MlRelease.Sponge (Buffer)
namespace MlRelease.Rate168
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

theorem reader_step (a : Buffer) (k : keccak.Keccak) (buf : Slice U8)
    (c d : SpongeCursor_1) (last : Buffer) (out : Slice U8)
    (he : squeeze_read_u64_le c a keccak_p buf = ok (d, last, out)) :
    shake.ShakeReader_1.Insts.DigestXofReader.read ⟨a, c, k⟩ buf = ok (⟨last, d, k⟩, out) := by
  let f := (a, c, buf)
  let ans := ((last, c, buf), (a, d, buf), (a, c, out))
  have call : shake.XofReaderShakeReader_1168.read.closure.Insts.CoreOpsFunctionFnOnceTupleArrowMut0ArrayU6425.call_once
      f keccak_p = ok ans := by
    unfold shake.XofReaderShakeReader_1168.read.closure.Insts.CoreOpsFunctionFnOnceTupleArrowMut0ArrayU6425.call_once
    change Std.bind (squeeze_read_u64_le c a keccak_p buf) _ = _
    rw [he, bind_ok]; rfl
  have soft : keccak.Keccak.with_p1600.Closure_1.Insts.KeccakBackendsBackendClosure.call_once_2 f =
      ok ans := by
    unfold keccak.Keccak.with_p1600.Closure_1.Insts.KeccakBackendsBackendClosure.call_once_2
    change Std.bind Backend.Insts.KeccakBackendsBackend.get_p1600 _ = _
    erw [Backend.Insts.KeccakBackendsBackend.get_p1600, bind_ok, call, bind_ok]; rfl
  have backend : keccak.Keccak.with_backend_6 k f = ok ans := by
    erw [squeeze128_portable, soft]
    change Std.bind (ok ans) _ = _
    erw [bind_ok]; rfl
  have perm : keccak.Keccak.with_p1600_3 k f = ok ans := by
    unfold keccak.Keccak.with_p1600_3
    erw [backend]
    change Std.bind (ok ans) _ = _
    erw [bind_ok]; rfl
  have use : keccak.Keccak.with_f1600_3 k f = ok ans := by
    unfold keccak.Keccak.with_f1600_3
    erw [perm]
    change Std.bind (ok ans) _ = _
    erw [bind_ok]; rfl
  erw [shake.ShakeReader_1.Insts.DigestXofReader.read, use, bind_ok]; rfl

theorem reader_refines (a : Buffer) (k : keccak.Keccak) (buf : Slice U8) :
    ∃ (last : shake.ShakeReader_1) (out : Slice U8),
      shake.ShakeReader_1.Insts.DigestXofReader.read ⟨a, ⟨0#u8⟩, k⟩ buf = ok (last, out) ∧
      Wire.bytes out = squeeze 168 (keccakF1600 (state a)) 0 buf.val.length := by
  obtain ⟨d, last, out, he, ho⟩ := squeeze_refines a buf
  exact ⟨⟨last, d, k⟩, out, reader_step a k buf _ d last out he, ho⟩

theorem finalize_refines (s : shake.Shake_1) (buf : Slice U8) (h : s.cursor.pos.val < 168) :
    ∃ reader last out, shake.Shake_1.Insts.DigestExtendableOutput.finalize_xof s = ok reader ∧
      shake.ShakeReader_1.Insts.DigestXofReader.read reader buf = ok (last, out) ∧
      Wire.bytes out = squeeze 168 (finalize 168 31 (cursorState s)) 0 buf.val.length := by
  obtain ⟨mid, hp, he⟩ := pad_permute128 s h
  rw [keccak_soft_refines] at he
  have hs := congrArg state (Result.ok_injective he)
  rw [state_words, state_words] at hs
  obtain ⟨last, out, hr, ho⟩ := reader_refines mid.state mid.keccak buf
  refine ⟨⟨mid.state, ⟨0#u8⟩, mid.keccak⟩, last, out, ?_, hr, ?_⟩
  · rw [shake.Shake_1.Insts.DigestExtendableOutput.finalize_xof, hp, bind_ok,
      SpongeCursor_1.Insts.CoreDefaultDefault.default, bind_ok]
  · rw [ho, hs]; rfl

theorem initial :
    ∃ s : shake.Shake_1, shake.Shake_1.Insts.CoreDefaultDefault.default = ok s ∧
      cursorState s = (State.zero, 0) := by
  have ha : (Mono.ha_default : Result Buffer) = ok (Array.repeat 25#usize 0#u64) := by
    change Std.bind (ok 0#u64) (fun x => ok (Array.repeat 25#usize x)) = _
    rw [bind_ok]
  rw [shake.Shake_1.Insts.CoreDefaultDefault.default, ha, bind_ok,
    SpongeCursor_1.Insts.CoreDefaultDefault.default, bind_ok, new_portable, bind_ok]
  refine ⟨_, rfl, ?_⟩
  have hz : Array.repeat 25#usize 0#u64 = words State.zero := by
    apply Std.Array.ext
    simp only [Array.repeat_val, words, Array.make]; rfl
  rw [hz]; rfl

end MlRelease.Rate168

namespace MlRelease
open Rate168

/-- One arbitrary input slice followed by an arbitrary-length SHAKE128 read. -/
theorem shake128_refines (data buf : Slice U8) :
    ∃ s t reader last out, shake.Shake_1.Insts.CoreDefaultDefault.default = ok s ∧
      shake.Shake_1.Insts.DigestUpdate.update s data = ok t ∧
      shake.Shake_1.Insts.DigestExtendableOutput.finalize_xof t = ok reader ∧
      shake.ShakeReader_1.Insts.DigestXofReader.read reader buf = ok (last, out) ∧
      Wire.bytes out = Spec.Keccak.shake128 (Wire.bytes data) buf.val.length := by
  obtain ⟨s, hs, es⟩ := initial
  have h : s.cursor.pos.val = 0 := congrArg Prod.snd es
  obtain ⟨t, ht, hl, et⟩ := update_refines s data (by omega)
  obtain ⟨reader, last, out, hf, ho, eo⟩ := finalize_refines t buf hl
  refine ⟨s, t, reader, last, out, hs, ht, hf, ho, ?_⟩
  rw [eo, et, es]; rfl

end MlRelease
