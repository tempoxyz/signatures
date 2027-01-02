import Release.Stage

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open module_lattice.montgomery module_lattice.algebra
namespace MlRelease65.Transform
open Montgomery DecodeStrict

set_option maxHeartbeats 400000
set_option maxRecDepth 5000

/-- All eight forward layers of the scalar transform, including the
input conversion, index assertion and final array reconstruction. -/
theorem forward_refines (tab : Zetas) (ht : Valid tab) (hq : tab.q = 8380417#i32)
    (input : Polynomial) (hc : canonicalPoly input) :
    ∃ out, ntt input tab = ok out ∧ canonicalPoly out ∧
      residues out = Spec.Ntt.ntt (residues input) := by
  obtain ⟨a0,h0,_,e⟩ := signed_input input hc
  obtain ⟨b0,ev⟩ := begin_view a0 input hc e
  obtain ⟨a1,h1,b1,e1⟩ := layer_refines false tab ht 128#usize 1#usize 1#usize 2#usize
    (by decide) (by decide) (by unfold Room; decide) (by unfold after; decide) a0 _ (by decide) b0
  obtain ⟨a2,h2,b2,e2⟩ := layer_refines false tab ht 64#usize 2#usize 2#usize 4#usize
    (by decide) (by decide) (by unfold Room; decide) (by unfold after; decide) a1 _ (by decide) b1
  obtain ⟨a3,h3,b3,e3⟩ := layer_refines false tab ht 32#usize 4#usize 4#usize 8#usize
    (by decide) (by decide) (by unfold Room; decide) (by unfold after; decide) a2 _ (by decide) b2
  obtain ⟨a4,h4,b4,e4⟩ := layer_refines false tab ht 16#usize 8#usize 8#usize 16#usize
    (by decide) (by decide) (by unfold Room; decide) (by unfold after; decide) a3 _ (by decide) b3
  obtain ⟨a5,h5,b5,e5⟩ := layer_refines false tab ht 8#usize 16#usize 16#usize 32#usize
    (by decide) (by decide) (by unfold Room; decide) (by unfold after; decide) a4 _ (by decide) b4
  obtain ⟨a6,h6,b6,e6⟩ := layer_refines false tab ht 4#usize 32#usize 32#usize 64#usize
    (by decide) (by decide) (by unfold Room; decide) (by unfold after; decide) a5 _ (by decide) b5
  obtain ⟨a7,h7,b7,e7⟩ := layer_refines false tab ht 2#usize 64#usize 64#usize 128#usize
    (by decide) (by decide) (by unfold Room; decide) (by unfold after; decide) a6 _ (by decide) b6
  obtain ⟨a8,h8,b8,e8⟩ := layer_refines false tab ht 1#usize 128#usize 128#usize 256#usize
    (by decide) (by decide) (by unfold Room; decide) (by unfold after; decide) a7 _ (by decide) b7
  obtain ⟨out,ho,eo⟩ := finish_ntt false a8 (by
    intro x hx
    have h := b8 x hx
    simp [bounds,Bounded] at h ⊢;omega)
  refine ⟨out,?_,end_canonical false a8 out eo,?_⟩
  · rw [module_lattice.montgomery.ntt,params_ok,bind_ok]
    simp only [hq,Mono.partial_eq_eq,Mono.MonoPartialEq.eq,beq_self_eq_true,bind_ok,
      ↓reduceIte,h0,forward_0,forward_1,forward_2,forward_3,forward_4,forward_5,forward_6,forward_7]
    apply bind_step h1
    apply bind_step h2
    apply bind_step h3
    apply bind_step h4
    apply bind_step h5
    apply bind_step h6
    apply bind_step h7
    apply bind_step h8
    apply bind_step (show massert true = ok () by rfl)
    exact ho
  · have e0 : view false a0 1#usize = (input.val.map (·.val),0) := by
      rw [view,ev]; rfl
    have layers : (a8.val.map valQ) =
        (List.foldl (specLayer false) (input.val.map (·.val),0) [128,64,32,16,8,4,2,1]).1 := by
      change (view false a8 256#usize).1 = _
      simp only [e8,e7,e6,e5,e4,e3,e2,e1,e0,List.foldl_cons,List.foldl_nil,
        show (1#usize).val = 1 by rfl,show (2#usize).val = 2 by rfl,
        show (4#usize).val = 4 by rfl,show (8#usize).val = 8 by rfl,
        show (16#usize).val = 16 by rfl,show (32#usize).val = 32 by rfl,
        show (64#usize).val = 64 by rfl,show (128#usize).val = 128 by rfl]
    have hinit := spec_input input hc
    dsimp only at hinit
    simp only [specLayer,Bool.false_eq_true,↓reduceIte] at layers
    rw [show normalize false = id by rfl,List.map_id] at eo
    simp only [Spec.Ntt.ntt,hinit,← layers,← eo]
    rfl


private def invUnscaled (fHat : Spec.Ntt.Poly) : List Nat :=
  let xs := (fHat.toList.take Spec.Ntt.n).map (· % Spec.Ntt.q)
  let padded := xs ++ List.replicate (Spec.Ntt.n - xs.length) 0
  (List.foldl Spec.Ntt.invNttLayer (padded,256) [1,2,4,8,16,32,64,128]).1

private theorem inv_form (a : Spec.Ntt.Poly) :
    Spec.Ntt.invNtt a = ((invUnscaled a).map (normalize true)).toArray := by
  have h : normalize true = fun x => x * Spec.Ntt.nInv % Spec.Ntt.q := by
    funext x
    exact ite_eq_left rfl
  exact congrArg List.toArray (congrArg (fun g => (invUnscaled a).map g) h.symm)

/-- All eight inverse layers of the scalar transform, including the
input conversion, index assertion and final array reconstruction. -/
theorem inverse_refines (tab : Zetas) (ht : Valid tab) (hq : tab.q = 8380417#i32)
    (hi : tab.inv_scale = 16382#i32) (hm : tab.inv_scale_qinv.bv = tab.inv_scale.bv * QINV_I32.bv)
    (input : Polynomial) (hc : canonicalPoly input) :
    ∃ out, ntt_inverse input tab = ok out ∧ canonicalPoly out ∧
      residues out = Spec.Ntt.invNtt (residues input) := by
  obtain ⟨a0,_,h0,e⟩ := signed_input input hc
  obtain ⟨b0,ev⟩ := begin_view a0 input hc e
  obtain ⟨a1,h1,b1,e1⟩ := layer_refines true tab ht 1#usize 128#usize 255#usize 127#usize
    (by decide) (by decide) (by unfold Room; decide) (by unfold after; decide) a0 _ (by decide) b0
  obtain ⟨a2,h2,b2,e2⟩ := layer_refines true tab ht 2#usize 64#usize 127#usize 63#usize
    (by decide) (by decide) (by unfold Room; decide) (by unfold after; decide) a1 _ (by decide) b1
  obtain ⟨a3,h3,b3,e3⟩ := layer_refines true tab ht 4#usize 32#usize 63#usize 31#usize
    (by decide) (by decide) (by unfold Room; decide) (by unfold after; decide) a2 _ (by decide) b2
  obtain ⟨a4,h4,b4,e4⟩ := layer_refines true tab ht 8#usize 16#usize 31#usize 15#usize
    (by decide) (by decide) (by unfold Room; decide) (by unfold after; decide) a3 _ (by decide) b3
  obtain ⟨a5,h5,b5,e5⟩ := layer_refines true tab ht 16#usize 8#usize 15#usize 7#usize
    (by decide) (by decide) (by unfold Room; decide) (by unfold after; decide) a4 _ (by decide) b4
  obtain ⟨a6,h6,b6,e6⟩ := layer_refines true tab ht 32#usize 4#usize 7#usize 3#usize
    (by decide) (by decide) (by unfold Room; decide) (by unfold after; decide) a5 _ (by decide) b5
  obtain ⟨a7,h7,b7,e7⟩ := layer_refines true tab ht 64#usize 2#usize 3#usize 1#usize
    (by decide) (by decide) (by unfold Room; decide) (by unfold after; decide) a6 _ (by decide) b6
  obtain ⟨a8,h8,b8,e8⟩ := layer_refines true tab ht 128#usize 1#usize 1#usize 0#usize
    (by decide) (by decide) (by unfold Room; decide) (by unfold after; decide) a7 _ (by decide) b7
  obtain ⟨out,ho,eo⟩ := finish_ntt true a8 (by
    intro x hx
    have h := b8 x hx
    simp [bounds,Bounded] at h ⊢;omega)
  refine ⟨out,?_,end_canonical true a8 out eo,?_⟩
  · rw [module_lattice.montgomery.ntt_inverse,params_ok,bind_ok]
    have em : tab.inv_scale_qinv = I32.wrapping_mul 16382#i32 QINV_I32 := by
      rw [hi] at hm
      apply IScalar.eq_of_val_eq
      change tab.inv_scale_qinv.bv.toInt = _
      rw [hm];rfl
    have sub : Usize.wrapping_sub 256#usize 1#usize = 255#usize :=
      UScalar.eq_of_val_eq (wrapping_sub_val _ _ (by decide))
    rw [hi,em]
    simp only [hq,Mono.partial_eq_eq,Mono.MonoPartialEq.eq,beq_self_eq_true,bind_ok,
      ↓reduceIte,lift,sub,h0,inverse_0,inverse_1,inverse_2,inverse_3,inverse_4,inverse_5,inverse_6,inverse_7]
    apply bind_step h1
    apply bind_step h2
    apply bind_step h3
    apply bind_step h4
    apply bind_step h5
    apply bind_step h6
    apply bind_step h7
    apply bind_step h8
    apply bind_step (show massert true = ok () by rfl)
    exact ho
  · have e0 : view true a0 255#usize = (input.val.map (·.val),256) := by
      rw [view,ev]; rfl
    have layers : (a8.val.map valQ) =
        (List.foldl (specLayer true) (input.val.map (·.val),256) [1,2,4,8,16,32,64,128]).1 := by
      change (view true a8 0#usize).1 = _
      simp only [e8,e7,e6,e5,e4,e3,e2,e1,e0,List.foldl_cons,List.foldl_nil,
        show (1#usize).val = 1 by rfl,show (2#usize).val = 2 by rfl,
        show (4#usize).val = 4 by rfl,show (8#usize).val = 8 by rfl,
        show (16#usize).val = 16 by rfl,show (32#usize).val = 32 by rfl,
        show (64#usize).val = 64 by rfl,show (128#usize).val = 128 by rfl]
    have hinit := spec_input input hc
    dsimp only at hinit
    simp only [specLayer,↓reduceIte] at layers
    let f := fun xs : List Nat =>
      (List.foldl Spec.Ntt.invNttLayer (xs,256) [1,2,4,8,16,32,64,128]).1
    have el : a8.val.map valQ = f _ := layers.trans (congrArg f hinit.symm)
    rw [inv_form]
    exact congrArg List.toArray (eo.trans
      (congrArg (List.map (normalize true)) el))

end MlRelease65.Transform
