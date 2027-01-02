import Release.BatchLoop

open Aeneas Aeneas.Std Result slh_dsa_gate_a
open slh_dsa_gate_a.slh_dsa.batch_verify
open slh_dsa_gate_a.slh_dsa.batch_verify.ShakeBatchVerifyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
open slh_dsa_gate_a.slh_dsa.batch_verify.ShakeBatchVerify.Insts.KeccakBackendsBackendClosure
open slh_dsa_gate_a.slh_dsa.verifying_key.VerifyingKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
open slh_dsa_gate_a.slh_dsa.hashes.shake.Shake.Insts.Slh_dsaHashesHashSuite

namespace SlhRelease.Batch
set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

theorem group_end (n i : Usize) (hi : i.val < n.val) :
    ∃ j, i.wrapping_add (core.cmp.impls.OrdUsize.min (n.wrapping_sub i) GROUP) = j ∧
      i.val < j.val ∧ j.val ≤ n.val := by
  let count := core.cmp.impls.OrdUsize.min (n.wrapping_sub i) GROUP
  have h : count.val = min (n.val-i.val) 16 := by
    have he := sub_length n i hi.le
    unfold count core.cmp.impls.OrdUsize.min GROUP
    split <;> rename_i h
    · change (16 : Nat) < _ at h
      change (16 : Nat) = _
      omega
    · change ¬(16 : Nat) < _ at h
      omega
  have hmax : n.val ≤ Usize.max := by scalar_tac
  obtain ⟨j,hj,ej⟩ := Wire.wrapping_add_ok i count (by omega)
  exact ⟨j,hj,by omega,by omega⟩

variable (f : Item → Bool)
    (hf : ∀ x : Item, slh_dsa_gate_a.verify x.1 x.2.1 x.2.2.1 x.2.2.2 =
      ok (if f x then .Ok () else .Err ()))

include hf in
theorem groups (xs : Slice Item) (init : Slice Bool) (hlen : init.val.length = xs.val.length) :
    ∃ result, call_once_loop_2 xs init 0#usize = ok result ∧ result.val = xs.val.map f := by
  unfold call_once_loop_2
  refine run_prefix xs.val f (fun (out,i) => call_once_loop.body_2 xs out i) (fun i out => (out,i)) ?_ ?_ init hlen
  · intro i out hi
    dsimp only
    rw [call_once_loop.body_2,ite_eq_right (show ¬ i < xs.len from Nat.not_lt_of_ge (by simpa using hi.ge))]
  · intro i out hi hl hp
    obtain ⟨j,hj,lt,le⟩ := group_end xs.len i hi
    have last : j.val ≤ xs.val.length := le
    obtain ⟨part,hr,er⟩ := take_group xs i j lt.le last
    obtain ⟨dst,back,hw,lw,ew⟩ := take_output out i j lt.le (by omega)
    have len : dst.val.length = part.val.length := by
      rw [lw,er,List.slice,List.length_take,List.length_drop]; omega
    obtain ⟨ys,hy,ey⟩ := group f hf part dst len
    refine ⟨j,back ys,?_,lt,last,?_,?_⟩
    · dsimp only
      rw [call_once_loop.body_2,ite_eq_left (show i < xs.len from hi)]
      simp only [lift,bind_ok,hj,hr,hw,
        show typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE.val = 16 by
          unfold typenum.uint.UInt.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl]
      change Std.bind (run_group_6 part dst) _ = _
      rw [hy,bind_ok]
    · rw [ew,List.length_setSlice!,hl]
    · rw [ew,ey,er]
      exact write_group xs.val f out.val i.val j.val lt.le last hl hp

include hf in
theorem portable_batch (xs : Slice Item) (init : Slice Bool)
    (hlen : init.val.length = xs.val.length) :
    ∃ result, batch_with_context xs init = ok result ∧ result.val = xs.val.map f := by
  have he : xs.len = init.len := UScalar.eq_of_val_eq hlen.symm
  unfold batch_with_context verify_batch_each_with_context
  simp only [← he,↓reduceIte,bind_ok,core.slice.Slice.is_empty]
  split
  next empty =>
    have hz : xs.val.length = 0 := of_decide_eq_true empty
    exact ⟨init,rfl,by simp [List.eq_nil_of_length_eq_zero hz,
      List.eq_nil_of_length_eq_zero (hlen.trans hz)]⟩
  next =>
    simp only [supports_shake_batch_verify,bind_ok,↓reduceIte]
    split
    · simp only [Mono.range_into_iter,bind_ok]
      exact scalar_loop f hf xs init hlen
    · obtain ⟨ys,hy,ey⟩ := groups f hf xs init hlen
      refine ⟨ys,?_,ey⟩
      simp only [verify_shake_batch_each,new_portable,bind_ok,keccak.Keccak.with_backend,
        avx512_get,avx2_get,Bool.false_eq_true,↓reduceIte,call_once_2,hy]

end SlhRelease.Batch
