import Release.Partial
import Release.BatchPrefix
import Release.Portable

open Aeneas Aeneas.Std Result slh_dsa_gate_a
open slh_dsa_gate_a.slh_dsa.batch_verify
open slh_dsa_gate_a.slh_dsa.batch_verify.ShakeBatchVerifyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0
open slh_dsa_gate_a.slh_dsa.verifying_key.VerifyingKeyShakeUIntUInt_1UInt_2UInt_3UInt_4UTermB1B0B0B0B0UInt_5UInt_6UInt_7UInt_8UInt_4UTermB1B1B1B1B0

namespace SlhRelease.Batch
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

abbrev Item := slh_dsa.verifying_key.VerifyingKey × Slice U8 × Slice U8 ×
  slh_dsa.signature_encoding.Signature

/-- Keep failures in the outer monad distinct from invalid signatures. -/
noncomputable def single (x : Item) : Result Bool := do
  let r ← slh_dsa_gate_a.verify x.1 x.2.1 x.2.2.1 x.2.2.2
  core.result.Result.is_ok r

variable (f : Item → Bool)
    (hf : ∀ x : Item, slh_dsa_gate_a.verify x.1 x.2.1 x.2.2.1 x.2.2.2 =
      ok (if f x then .Ok () else .Err ()))

include hf in
theorem scalar_loop (xs : Slice Item) (init : Slice Bool)
    (hlen : init.val.length = xs.val.length) :
    ∃ result, run_group_6_loop0 ⟨0#usize,xs.len⟩ xs init = ok result ∧
      result.val = xs.val.map f := by
  unfold run_group_6_loop0
  refine run_prefix xs.val f (fun (r,b) => run_group_6_loop0.body xs r b)
    (fun i out => (⟨i,xs.len⟩,out)) ?_ ?_ init hlen
  · intro i out hi
    dsimp only
    rw [run_group_6_loop0.body, Wire.range_next_ge _ _ (by simpa using hi.ge), bind_ok]
    rfl
  · intro i out hi hl hp
    obtain ⟨j,hj,ej⟩ := Wire.range_next_lt i xs.len (by simpa using hi)
    let x := xs.val[i.val]
    have read : Slice.index_usize xs i = ok x := slice_read xs i hi
    have write := slice_read out i (by omega)
    have hv := hf x
    unfold slh_dsa_gate_a.verify at hv
    refine ⟨j,out.set i (f x),?_,by omega,by omega,?_,?_⟩
    · dsimp only
      rw [run_group_6_loop0.body,hj,Sponge.bind_pair]
      dsimp only
      rw [read,bind_ok]
      generalize x = y at hv ⊢
      obtain ⟨vk,m,c,s⟩ := y
      dsimp only at hv ⊢
      change Std.bind (try_verify_with_context vk m c s) _ = _
      rw [hv,bind_ok]
      cases e : f (vk,m,c,s) <;>
        simp only [Bool.false_eq_true, ↓reduceIte, core.result.Result.is_ok,
          bind_ok, Slice.index_mut_usize, write, bind_tc_ok] <;> rfl
    · simp [Slice.set, Slice.setAtNat, hl]
    · rw [ej]
      simp only [Slice.set, Slice.setAtNat, Slice.from_val]
      exact write_one xs.val f out.val i.val hi hl hp

include hf in
theorem group (xs : Slice Item) (init : Slice Bool) (hlen : init.val.length = xs.val.length) :
    ∃ result, run_group_6 xs init = ok result ∧ result.val = xs.val.map f := by
  obtain ⟨out,hout,eq⟩ := scalar_loop f hf xs init hlen
  refine ⟨out,?_,eq⟩
  have one : typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.USIZE = 1#usize := by
    unfold typenum.uint.UInt_4.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  by_cases h : xs.len ≤ 1#usize
  · simp only [run_group_6,h,↓reduceIte,Mono.range_into_iter,bind_ok]
    exact hout
  · simp only [run_group_6,h,one,↓reduceIte,Mono.range_into_iter,bind_ok]
    exact hout

end SlhRelease.Batch
