import Release.Matrix
import Release.Shake

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.sampling ml_dsa.sampling.parallel ml_dsa.crypto
open ml_dsa.sampling.parallel.expand_matrix.CoSched.Insts.KeccakBackendsBackendClosure
namespace MlRelease.Matrix
open Wire DecodeStrict
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

theorem clone_state (s : shake.Shake) :
    shake.Shake.Insts.CoreCloneClone.clone s = ok s := by
  have cl (l : List U64) : Mono.cloneListLen (fun x : U64 => ok x) l = ok ⟨l,rfl⟩ := by
    induction l with
    | nil => rfl
    | cons x xs ih => rw [Mono.cloneListLen,bind_ok,ih,bind_ok]
  have he : Mono.ha_clone s.state = ok s.state := by
    simp only [Mono.ha_clone,Mono.MonoClone.clone]
    rw [cl,bind_ok]
    congr 1
    apply (Array.eq_iff _ _).mpr; exact Array.from_val _ _
  rw [shake.Shake.Insts.CoreCloneClone.clone,he,bind_ok,
    sponge_cursor.SpongeCursor.Insts.CoreCloneClone.clone,lift,bind_ok,bind_ok,
    keccak.Keccak.Insts.CoreCloneClone.clone,bind_ok]

theorem tr_refines (data : Slice U8) :
    ∃ s t tr last, ShakeState.Insts.CoreDefaultDefault.default = ok s ∧
      ShakeStateShake136.absorb s data = ok t ∧ ShakeStateShake136.squeeze_new_1 t = ok (tr,last) ∧
      wire tr = Spec.Keccak.shake256 (bytes data) 64 := by
  let buf := Array.repeat 64#usize 0#u8
  have init : (Mono.ha_default : Result (Array U8 64#usize)) = ok buf := by
    change Std.bind (ok 0#u8) (fun x => ok (Array.repeat 64#usize x)) = _
    rw [bind_ok]
  obtain ⟨s,t,reader,last,out,hs,ht,hf,hr,er⟩ := shake256_refines data buf.to_slice
  have ol : out.val.length = (64#usize).val := by
    simpa [bytes,Spec.Keccak.shake256,Spec.Keccak.sponge,Spec.Keccak.squeeze_length]
      using congrArg List.length er
  refine ⟨.Absorbing s,.Absorbing t,Array.from_slice buf out,.Squeezing last,?_,?_,?_,?_⟩
  · rw [ShakeState.Insts.CoreDefaultDefault.default,hs,bind_ok]
  · rw [ShakeStateShake136.absorb,ht,bind_ok]
  · simp only [ShakeStateShake136.squeeze_new_1,init,bind_ok,Mono.ha_as_mut_slice,Array.to_slice_mut]
    have he : ShakeStateShake136.squeeze (.Absorbing t) buf.to_slice = ok (.Squeezing last,id,out) := by
      rw [ShakeStateShake136.squeeze,clone_state,bind_ok,hf,bind_ok,hr,bind_ok]; rfl
    apply bind_step he; rfl
  · rw [wire,Array.from_slice_val _ _ ol]
    rw [Array.val_to_slice,Array.property] at er; exact er

/-- The one-lane path expands all 56 entries into boxed matrix rows. -/
theorem expand_refines (rho : Slice U8) (m : Ref)
    (h : expandA mlDsa87 (bytes rho) = some m) :
    ∃ b, expand_a rho = ok b ∧
      (∀ row ∈ b.val, ∀ p ∈ row.inner.val, canonicalPoly p) ∧
      (b.val.map fun row => (row.inner.val.map residues).toArray).toArray = m := by
  let a : Mat := Array.repeat 8#usize ⟨Array.repeat 7#usize (Array.repeat 256#usize 0#u32)⟩
  obtain ⟨b,hb,cb,eb⟩ := rows_refines rho m h a
  let f : expand_matrix.CoSched := ⟨rho,(Std.Array.empty Std.U8).to_slice,a,Array.repeat 64#usize 0#u8⟩
  have soft : call_once_2 f = ok ({f with matrix := b},f) := by
    rw [call_once_2,matrix_nonces_eq,bind_ok,
      ite_eq_left (by unfold typenum.uint.UInt_5.Insts.TypenumMarker_traitsUnsigned.USIZE; decide)]
    simp [f,core.iter.adapters.flatten.FlatMap.Insts.CoreIterTraitsCollectIntoIterator.into_iter,hb]
  have init : ml_dsa.algebra.NttMatrixUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0UInt_29UInt_30UInt_5UTermB1B1B1.from_fn () = ok a := by
    unfold ml_dsa.algebra.NttMatrixUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0UInt_29UInt_30UInt_5UTermB1B1B1.from_fn
    rw [hybrid_array.from_fn.Array_9MaybeBox_2NttVectorBaseFieldUInt_29UInt_30UInt_5UTermB1B1B1UInt_26UInt_27UInt_28UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0.from_fn,bind_ok]; rfl
  refine ⟨b,?_,cb,eb⟩
  rw [expand_a,init,bind_ok,fill_matrix,lift,bind_ok,expand_matrix,new_portable,bind_ok,
    expand_portable]
  erw [soft]
  simp [f]

end MlRelease.Matrix
