import X86key.Leaf
import Slhdsa.Proofs.Slh
open Aeneas Aeneas.Std Result
namespace slhdsa.X86.Key

@[step] private theorem x86_copy_at_spec (dst : Slice U8) (lo : Usize) (src : Slice U8)
    (h : lo.val + src.length ≤ dst.length) :
    X86KeyRust.util.copy_at dst lo src ⦃ r => r.val = dst.val.setSlice! lo.val src.val ∧ r.length = dst.length ⦄ := by
  unfold X86KeyRust.util.copy_at
  have hs : dst.length ≤ Usize.max := by scalar_tac
  step as ⟨ hi, hv ⟩
  have hhi : hi.val = lo.val + src.length := by simpa [Slice.length] using hv
  rw [slice_get_mut_range_some dst lo hi (by rw [UScalar.le_equiv]; omega) (by omega)]
  simp only [core.option.Option.expect_mut, bind_ok]
  have hl : (Slice.from (dst.val.slice lo.val hi.val) (by scalar_tac)).length = src.length := by
    simp [Slice.length, List.slice, hv]; simp only [Slice.length] at h; omega
  let* ⟨ d1, d1_post ⟩ ← core.slice.Slice.copy_from_slice.step_spec
  have hd1 : d1.length = hi.val - lo.val := by
    rw [d1_post]; simp [Slice.length, hv]
  simp only [hd1, if_true, Slice.from_val]
  refine ⟨by rw [d1_post], ?_⟩
  simp [Slice.length]

/-- `array_at N s lo` is `s[lo..lo + N]` when that range is in bounds. -/

theorem seed_spec {N : Usize} (hN : NOk N) (pk : Array U8 N) :
    X86KeyRust.hash.seed_ctx pk ⦃ r => r.pk_seed = pk ∧ SeedOk (seedOf r) ⦄ := by
  unfold X86KeyRust.hash.seed_ctx
  simp only [X86KeyRust.sha256.compress,X86KeyRust.sha512.compress,
    ← show TreeHashRust.sha256.compress = X86RemainderRust.sha256.compress from rfl,
    ← show TreeHashRust.sha512.compress = X86RemainderRust.sha512.compress from rfl,
    show X86KeyRust.sha256.H0=sha256.H0 by with_unfolding_all rfl,
    show X86KeyRust.sha512.H0=sha512.H0 by with_unfolding_all rfl]
  have hN32 := hN.le32
  have hpl : pk.val.length = N.val := by simp
  step*
  rw [s3_post, TreeHash.block256]
  step*
  · rw [s7_post, TreeHash.block512]
    step*
    refine ⟨?_, fun _ => ?_⟩
    · change wv state.val = _
      rw [state_post, Array.val_to_slice, to_slice_mut_back_post,
        Array.from_slice_val _ _ (by simp [s2_post, s_post]), s2_post, s_post, s1_post,
        Array.val_to_slice, H0_eq, Array.repeat_val, setSlice_rep _ _ _ (by simp; omega), hpl, List.drop_zero,
        List.take_of_length_le (by simp; omega)]
      simp [bytes_replicate,seedOf,Wots.Wide.coreSeed,X86KeyRust.wideSeed]
    · change S512.wv state5121.val = _
      rw [state5121_post, Array.val_to_slice, to_slice_mut_back1_post,
        Array.from_slice_val _ _ (by simp [s6_post, s4_post]), s6_post, s4_post, s5_post,
        Array.val_to_slice, S512.H0_eq, Array.repeat_val, setSlice_rep _ _ _ (by simp; omega), hpl,
        List.drop_zero, List.take_of_length_le (by simp; omega)]
      simp [bytes_replicate,seedOf,Wots.Wide.coreSeed,X86KeyRust.wideSeed]
  · refine ⟨?_, fun h => ?_⟩
    · change wv state.val = _
      rw [state_post, Array.val_to_slice, to_slice_mut_back_post,
        Array.from_slice_val _ _ (by simp [s2_post, s_post]), s2_post, s_post, s1_post,
        Array.val_to_slice, H0_eq, Array.repeat_val, setSlice_rep _ _ _ (by simp; omega), hpl, List.drop_zero,
        List.take_of_length_le (by simp; omega)]
      simp [bytes_replicate,seedOf,Wots.Wide.coreSeed,X86KeyRust.wideSeed]
    · exfalso; apply h; scalar_tac

end slhdsa.X86.Key
