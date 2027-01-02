import Release.SecretKey

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open ml_dsa.algebra module_lattice.algebra ml_dsa.verifying
open ml_dsa.verifying.PrecomputedValuesMlDsa87
namespace MlRelease.Cache
open Wire DecodeStrict Power KeyMath
set_option maxHeartbeats 650000
set_option maxRecDepth 4000

private def sh (x : U32) := x.wrapping_shl (IScalar.hcast .U32 13#i32)

private theorem shift_loop (s : Slice U32) (xs : List U32) (i : Nat) (h : s.val.drop i = xs)
    (f : Iter → Iter) :
    ∃ t, shift_left_13_loop ⟨s,i⟩ f = ok (f t) ∧ t.slice.val = s.val.take i ++ xs.map sh := by
  induction xs generalizing i f with
  | nil =>
    refine ⟨⟨s,i⟩,?_,?_⟩
    · unfold shift_left_13_loop
      rw [loop.eq_1]; simp [shift_left_13_loop.body,next_none _ _ h]
    · simpa [h] using (List.take_append_drop i s.val).symm
  | cons x xs ih =>
    let g := fun t => f (write t i (sh x))
    obtain ⟨t,he,et⟩ := ih (i+1) (by rw [← List.drop_drop,h];rfl) g
    refine ⟨write t i (sh x),?_,restore _ _ _ _ _ h _ _ et⟩
    have step : shift_left_13_loop ⟨s,i⟩ f = shift_left_13_loop ⟨s,i+1⟩ g := by
      unfold shift_left_13_loop
      rw [loop.eq_1];simp [shift_left_13_loop.body,next_some _ _ _ _ h,lift,ElemBaseField.new,g,sh,write]
    exact step.trans he

private theorem shift (a : Polynomial) (ha : ∀ x ∈ a.val, High x) :
    ∃ b, shift_left_13 a = ok b ∧ canonicalPoly b := by
  obtain ⟨t,ht,et⟩ := shift_loop a.to_slice a.val 0 (by simp) id
  simp only [List.take_zero,List.nil_append] at et
  have el : t.slice.val.length = (256#usize).val := by simp [et]
  refine ⟨Array.from_slice a t.slice,?_,?_⟩
  · rw [shift_left_13,MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
      Sponge.bind_pair,Mono.identity_mut,Sponge.bind_pair]
    apply bind_step ht; rfl
  · intro x hx
    rw [Array.from_slice_val _ _ el,et] at hx
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
    have bound : v.val < 1024 := ha v hv
    change (v.bv <<< (13:Nat)).toNat < 8380417
    rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,UScalar.bv_toNat];omega

private theorem cloneArray {α : Type} {n : Usize} [inst : Mono.MonoClone α]
    (h : inst.clone = fun x => ok x) (a : Array α n) : Mono.ha_clone a = ok a := by
  have cl (l : List α) : Mono.cloneListLen (fun x : α => ok x) l = ok ⟨l,rfl⟩ := by
    induction l with
    | nil => rfl
    | cons x xs ih => rw [Mono.cloneListLen,bind_ok,ih,bind_ok]
  simp only [Mono.ha_clone,Mono.MonoClone.clone] at *
  rw [h,cl,bind_ok]
  congr 1
  apply (Array.eq_iff _ _).mpr;exact Array.from_val _ _

theorem clone_matrix (a : NttMatrix) : NttMatrix.Insts.CoreCloneClone.clone a = ok a := by
  rw [NttMatrix.Insts.CoreCloneClone.clone,cloneArray (by rfl) a,bind_ok]

private theorem clone_poly (a : Polynomial) : Polynomial.Insts.CoreCloneClone.clone a = ok a := by
  rw [Polynomial.Insts.CoreCloneClone.clone,cloneArray (by rfl) a,bind_ok]

/-- The cached shifted transforms are also computed before returning a verifying key. -/
theorem precompute_ok (x : Vec) (hx : All High x) (m : NttMatrix) (tr : Seeds.Long) :
    ∃ b, precompute x tr m = ok b := by
  obtain ⟨d,hd⟩ : ∃ d, NttVector_1.Insts.CoreDefaultDefault.default = ok d := by
    simp [NttVector_1.Insts.CoreDefaultDefault.default,Mono.ha_default,Mono.MonoDefault.default,
      NttPolynomial,Elem]
  have aux : ∃ out, precompute_loop ⟨0#usize,8#usize⟩ x d = ok out ∧
      ∀ j hj, canonicalPoly (entry out j hj) := by
    apply rows d (fun i a => precompute_loop ⟨i,8#usize⟩ x a) (fun _ _ p => canonicalPoly p)
    · intro i ei a
      unfold precompute_loop
      rw [loop.eq_1];simp [precompute_loop.body,range_next_ge i 8#usize (by simp [ei])]
    · intro i k hi a hn _
      let p := entry x i.val hi
      obtain ⟨q,hq,cq⟩ := shift p (hx _ (List.getElem_mem _))
      obtain ⟨r,hr,cr,_⟩ := forward_into_refines q (entry a i.val hi) cq
      refine ⟨r,?_,cr⟩
      have step : precompute_loop.body ⟨i,8#usize⟩ x a = ok (.cont (⟨k,8#usize⟩,x,a.set i r)) := by
        rw [precompute_loop.body,hn,Sponge.bind_pair]; dsimp only
        apply bind_step (ha_index_ok x i hi)
        apply bind_step (clone_poly p)
        apply bind_step hq
        apply bind_step (ha_index_mut_ok a i hi)
        apply bind_step hr; rfl
      unfold precompute_loop
      rw [loop.eq_1];dsimp only;rw [step,bind_ok]
  obtain ⟨out,ho,_⟩ := aux
  rw [precompute,hd,bind_ok,Mono.range_into_iter,bind_ok,
    typenum.uint.UInt_2.Insts.TypenumMarker_traitsUnsigned.USIZE,ho,bind_ok]
  exact ⟨_,rfl⟩

theorem new_key (rho : Seeds.Seed) (x : Vec) (hx : All High x) (m : NttMatrix) (tr : Seeds.Long) :
    ∃ vk, VerifyingKeyMlDsa87.new rho x m tr = ok vk ∧ vk.rho = rho ∧ vk.t1.inner = x := by
  obtain ⟨b,hb⟩ := precompute_ok x hx m tr
  simp [VerifyingKeyMlDsa87.new,hb,
    module_lattice.maybe_box.MaybeBox_3Vector_1BaseFieldUInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0UInt_26UInt_27UInt_28UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.new,
    module_lattice.maybe_box.MaybeBox_4PrecomputedValuesMlDsa87.new]

end MlRelease.Cache
