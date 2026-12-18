import Shakeabs.Word
open Aeneas Aeneas.Std Result
namespace slhdsa.PlatformShake
open Keccak (words words_get)

private theorem put_prefix (out : Slice U8) (i : Usize) (x : U8) (hi : i.val < out.length) :
    bytes ((out.set i x).val.take (i.val+1)) =
    bytes (out.val.take i.val) ++ [x.bv] := by
  rw [Slice.set_val_eq, List.take_succ_eq_append_getElem (by simpa),
    List.take_set_of_le (le_refl i.val), List.getElem_set_self]
  simp

private def emits (a : Array U64 25#usize) (out : Slice U8) (pos i : Nat) : Spec.Bytes :=
  bytes (out.val.take i) ++ Spec.Keccak.squeeze (words a) pos (out.length - i)

private theorem emit_step (block a : Array U64 25#usize) (buf : Slice U8) (pos atPos idx : Usize)
    (byte : U8) (valid : idx.val < buf.length)
    (next : (words block, atPos.val) = (if pos.val = 136 then (Spec.Keccak.permute (words a), 0) else (words a, pos.val)))
    (byteEq : byte.bv = Spec.Keccak.extractByte (words block) atPos.val) :
    emits block (buf.set idx byte) (atPos.val+1) (idx.val+1) = emits a buf pos.val idx.val := by
  unfold emits
  rw [put_prefix _ _ _ valid]
  have count : buf.length - idx.val = (buf.length - (idx.val+1)) + 1 := by omega
  rw [count, Spec.Keccak.squeeze, ← next]
  simp [byteEq, Slice.length]

private theorem squeeze_loop_spec (initial : Array U64 25#usize) (out : Slice U8) :
    ShakeAbsRust.shake256.Sponge.finish_loop initial out 0#usize 0#usize ⦃ r =>
      bytes r.val = Spec.Keccak.squeeze (words initial) 0 out.length ⦄ := by
  let target := Spec.Keccak.squeeze (words initial) 0 out.length
  unfold ShakeAbsRust.shake256.Sponge.finish_loop
  apply loop.spec_decr_nat
    (measure := fun (p : Array U64 25#usize × Slice U8 × Usize × Usize) => out.length - p.2.2.2.val)
    (inv := fun p => p.2.1.length = out.length ∧ p.2.2.2.val ≤ out.length ∧
      p.2.2.1.val ≤ 136 ∧ emits p.1 p.2.1 p.2.2.1.val p.2.2.2.val = target)
  · rintro ⟨a,buf,pos,idx⟩ ⟨len, bound, rate, acc⟩
    simp only at len bound rate acc
    simp only [ShakeAbsRust.shake256.Sponge.finish_loop.body, step_simps]
    spec_split
    · have valid : idx.val < buf.length := by scalar_tac
      have run : (if pos = ShakeAbsRust.shake256.RATE then do
          let a' ← ShakeAbsRust.shake256.permute a
          ok (a', 0#usize) else ok (a,pos)) ⦃ pair =>
          pair.2.val < 136 ∧ (words pair.1, pair.2.val) =
            (if pos.val = 136 then (Spec.Keccak.permute (words a), 0) else (words a, pos.val)) ⦄ := by
        by_cases atEnd : pos = ShakeAbsRust.shake256.RATE
        · subst pos
          simp only [↓reduceIte]
          step with scalar_permute as ⟨out,perm⟩
          simp [ShakeAbsRust.shake256.RATE, perm]
        · have endNe : pos.val ≠ 136 := by
            intro he; apply atEnd; apply UScalar.eq_of_val_eq; simp [he, ShakeAbsRust.shake256.RATE]
          simp [atEnd, endNe]; omega
      let* ⟨block, atPos, fits, next⟩ ← run
      step*
      refine ⟨by scalar_tac, by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [s_post, pos2_post, i8_post, ← acc]
      apply emit_step _ _ _ _ _ _ _ valid next
      simp only [Spec.Keccak.extractByte, words_get block (atPos.val/8) (by scalar_tac),
        *, UScalar.cast_bv_eq]
      rfl
    · simp only [step_simps]
      have doneAt : idx.val = buf.length := by scalar_tac
      simpa [emits, doneAt, Spec.Keccak.squeeze, Slice.length, target] using acc
  · simp [emits, target]

/-- Padding and squeezing for an arbitrary output length, including the
shared suffix/end-bit byte at rate position 135. -/
theorem finish_view_spec (s : ShakeAbsRust.shake256.Sponge) (out : Slice U8) (hs : s.pos.val < 136) :
    ShakeAbsRust.shake256.Sponge.finish s out ⦃ r =>
      bytes r.val = Spec.Keccak.squeeze (Spec.Keccak.finalize (words s.lanes, s.pos.val)) 0 out.length ⦄ := by
  unfold ShakeAbsRust.shake256.Sponge.finish
  simp only [ShakeAbsRust.shake256.RATE]
  step*
  step with scalar_permute as ⟨a2,a2_post⟩
  apply WP.spec_mono (squeeze_loop_spec _ out)
  intro r hr
  rw [hr, a2_post, Spec.Keccak.finalize]
  congr 2
  have ha : words a = Spec.Keccak.xorByte (words s.lanes) s.pos.val 31 := by
    rw [a_post, words_set, Spec.Keccak.xorByte]
    simp only [*, words_get s.lanes (s.pos.val/8) (by scalar_tac)]
    rfl
  have addr : i8.val = 16 := by scalar_tac
  rw [a1_post, words_set]
  simp only
  rw [← ha, Spec.Keccak.xorByte]
  simp only [addr, words_get a 16 (by decide), i10_post1, i9_post, i6_post1]
  rfl
end slhdsa.PlatformShake
