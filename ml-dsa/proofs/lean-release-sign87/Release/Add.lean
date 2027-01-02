import Release.Vector

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open ml_dsa.algebra module_lattice.algebra
namespace MlRelease87.KeyMath
open Wire DecodeStrict Wide
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

private def rawSum (x y : U32) := core.num.U32.wrapping_sub (x.wrapping_add y) 8380417#u32

private theorem add_first (x y : Polynomial) :
    ∃ out, add_assign_coefficients_inline_loop ⟨0#usize,256#usize⟩ x y = ok out ∧
      ∀ j hj, get out j hj = rawSum (get x j hj) (get y j hj) := by
  apply walk x (fun i a => add_assign_coefficients_inline_loop ⟨i,256#usize⟩ a y)
    (fun j hj v => v = rawSum (get x j hj) (get y j hj))
  · intro i ei a
    unfold add_assign_coefficients_inline_loop
    rw [loop.eq_1]; simp [add_assign_coefficients_inline_loop.body,range_next_ge i 256#usize (by simp [ei])]
  · intro i k hi a hn e
    refine ⟨_,?_,rfl⟩
    have step : add_assign_coefficients_inline_loop.body y ⟨i,256#usize⟩ a =
        ok (.cont (⟨k,256#usize⟩,a.set i (rawSum (get x i.val hi) (get y i.val hi)))) := by
      rw [add_assign_coefficients_inline_loop.body,hn,Sponge.bind_pair]
      unfold Wide.get at e
      simp only [array_index_ok a i hi,array_index_ok y i hi,lift,array_index_mut_ok a i hi,
        bind_ok,e,ElemBaseField.new,BaseField.Insts.Module_latticeAlgebraField.Q];rfl
    unfold add_assign_coefficients_inline_loop
    rw [loop.eq_1]; dsimp only; rw [step,bind_ok]

private theorem mask_loop (x : Polynomial) :
    add_q_if_negative_inline_loop0 ⟨0#usize,256#usize⟩ x (Array.repeat 256#usize 0#u32) = ok (masks x) := by
  have aux : ∃ out, add_q_if_negative_inline_loop0 ⟨0#usize,256#usize⟩ x
      (Array.repeat 256#usize 0#u32) = ok out ∧ ∀ j hj, get out j hj = signMask (get x j hj) := by
    apply walk _ (fun i a => add_q_if_negative_inline_loop0 ⟨i,256#usize⟩ x a)
      (fun j hj v => v = signMask (get x j hj))
    · intro i ei a
      unfold add_q_if_negative_inline_loop0
      rw [loop.eq_1];simp [add_q_if_negative_inline_loop0.body,range_next_ge i 256#usize (by simp [ei])]
    · intro i k hi a hn _
      refine ⟨_,?_,rfl⟩
      have step : add_q_if_negative_inline_loop0.body x ⟨i,256#usize⟩ a =
          ok (.cont (⟨k,256#usize⟩,a.set i (signMask (get x i.val hi)))) := by
        rw [add_q_if_negative_inline_loop0.body,hn,Sponge.bind_pair]
        simp only [array_index_ok x i hi,lift,array_index_mut_ok a i hi,
          bind_ok,core.num.U32.cast_signed,core.num.I32.cast_unsigned];rfl
      unfold add_q_if_negative_inline_loop0
      rw [loop.eq_1]; dsimp only; rw [step,bind_ok]
  obtain ⟨out,ho,eo⟩ := aux
  rw [ho]
  congr 1
  apply (Array.eq_iff _ _).mpr
  apply List.ext_getElem (by simp)
  intro j hj _
  simp only [masks,Array.from_val,List.getElem_map]
  exact eo j (by simpa using hj)

private theorem adjust (x : Polynomial) :
    ∃ out, add_q_if_negative_inline x = ok out ∧
      ∀ j hj, get out j hj = correct (get x j hj) := by
  simp [add_q_if_negative_inline,Mono.range_into_iter,mask_loop,Mono.identity_mut]
  apply walk x (fun i a => add_q_if_negative_inline_loop1 ⟨i,256#usize⟩ a (masks x))
    (fun j hj v => v = correct (get x j hj))
  · intro i ei a
    unfold add_q_if_negative_inline_loop1
    rw [loop.eq_1]; simp [add_q_if_negative_inline_loop1.body,range_next_ge i 256#usize (by simp [ei])]
  · intro i k hi a hn e
    refine ⟨_,?_,rfl⟩
    have step : add_q_if_negative_inline_loop1.body (masks x) ⟨i,256#usize⟩ a =
        ok (.cont (⟨k,256#usize⟩,a.set i (correct (get x i.val hi)))) := by
      rw [add_q_if_negative_inline_loop1.body,hn,Sponge.bind_pair]
      unfold Wide.get at e
      simp only [array_index_ok a i hi,array_index_ok (masks x) i hi,lift,array_index_mut_ok a i hi,
        ElemBaseField.new,bind_ok,e,BaseField.Insts.Module_latticeAlgebraField.Q]
      simp only [masks,
        Array.from_val,List.getElem_map]; rfl
    unfold add_q_if_negative_inline_loop1
    rw [loop.eq_1]; dsimp only; rw [step,bind_ok]

theorem add_poly (x y : Polynomial) (hx : canonicalPoly x) (hy : canonicalPoly y) :
    ∃ out, add_assign_coefficients x y = ok out ∧ canonicalPoly out ∧
      residues out = Spec.Ntt.polyAdd (residues x) (residues y) := by
  obtain ⟨a,ha,ea⟩ := add_first x y
  obtain ⟨b,hb,eb⟩ := adjust a
  have eq (j : Nat) (hj : j < 256) :
      (get b j hj).val = Spec.Ntt.addModQ (get x j hj).val (get y j hj).val := by
    have ex : (get x j hj).val < 8380417 := hx _ (List.getElem_mem _)
    have ey : (get y j hj).val < 8380417 := hy _ (List.getElem_mem _)
    have sum : ((get x j hj).wrapping_add (get y j hj)).val = (get x j hj).val + (get y j hj).val := by
      rw [U32.wrapping_add_val_eq,UScalar.size_def,Nat.mod_eq_of_lt (by change _ < 2^32;omega)]
    rw [eb,ea,rawSum,correct_val _ (by rw [sum];omega),sum];rfl
  refine ⟨b,?_,?_,?_⟩
  · simp [add_assign_coefficients,has_avx512,has_avx2,add_assign_coefficients_inline,
      Mono.range_into_iter,ha,hb]
  · intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hv
    exact (eq j (by simpa using hj)).symm ▸ Nat.mod_lt _ (by decide : 0 < 8380417)
  · apply _root_.Array.ext
    · simp [residues,Spec.Ntt.polyAdd,Spec.Ntt.n]
    intro j hj _
    have h : j < 256 := by simpa [residues] using hj
    simp only [Spec.Ntt.polyAdd,_root_.Array.getElem_ofFn,residue_at x j h,residue_at y j h]
    rw [
      ← getElem!_pos (residues b) j hj,residue_at b j h,eq]

private theorem sub_first (x y : Polynomial) :
    ∃ out, sub_assign_coefficients_inline_loop ⟨0#usize,256#usize⟩ x y = ok out ∧
      ∀ j hj, get out j hj = core.num.U32.wrapping_sub (get x j hj) (get y j hj) := by
  apply walk x (fun i a => sub_assign_coefficients_inline_loop ⟨i,256#usize⟩ a y)
    (fun j hj v => v = core.num.U32.wrapping_sub (get x j hj) (get y j hj))
  · intro i ei a
    unfold sub_assign_coefficients_inline_loop
    rw [loop.eq_1]; simp [sub_assign_coefficients_inline_loop.body,range_next_ge i 256#usize (by simp [ei])]
  · intro i k hi a hn e
    refine ⟨_,?_,rfl⟩
    have step : sub_assign_coefficients_inline_loop.body y ⟨i,256#usize⟩ a =
        ok (.cont (⟨k,256#usize⟩,a.set i (core.num.U32.wrapping_sub (get x i.val hi) (get y i.val hi)))) := by
      rw [sub_assign_coefficients_inline_loop.body,hn,Sponge.bind_pair]
      unfold Wide.get at e
      simp only [array_index_ok a i hi,array_index_ok y i hi,lift,array_index_mut_ok a i hi,
        bind_ok,e,ElemBaseField.new];rfl
    unfold sub_assign_coefficients_inline_loop
    rw [loop.eq_1]; dsimp only; rw [step,bind_ok]

theorem sub_poly (x y : Polynomial) (hx : canonicalPoly x) (hy : canonicalPoly y) :
    ∃ out, sub_assign_coefficients x y = ok out ∧ canonicalPoly out ∧
      residues out = Spec.Ntt.polySub (residues x) (residues y) := by
  obtain ⟨a,ha,ea⟩ := sub_first x y
  obtain ⟨b,hb,eb⟩ := adjust a
  have eq (j : Nat) (hj : j < 256) :
      (get b j hj).val = Spec.Ntt.subModQ (get x j hj).val (get y j hj).val := by
    have ex : (get x j hj).val < 8380417 := hx _ (List.getElem_mem _)
    have ey : (get y j hj).val < 8380417 := hy _ (List.getElem_mem _)
    let s : U32 := ⟨BitVec.ofNat 32 ((get x j hj).val + 8380417 - (get y j hj).val)⟩
    have es : s.val = (get x j hj).val + 8380417 - (get y j hj).val := by
      change (BitVec.ofNat 32 _).toNat = _
      rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    have sub : core.num.U32.wrapping_sub (get x j hj) (get y j hj) =
        core.num.U32.wrapping_sub s 8380417#u32 := by
      apply UScalar.eq_of_val_eq
      change ((get x j hj).bv - (get y j hj).bv).toNat = (s.bv - 8380417#32).toNat
      rw [BitVec.toNat_sub,BitVec.toNat_sub,UScalar.bv_toNat,UScalar.bv_toNat,
        UScalar.bv_toNat,es,show (8380417#32).toNat = 8380417 by rfl]
      omega
    rw [eb,ea,sub,correct_val _ (by omega),es,Spec.Ntt.subModQ,Spec.Ntt.q,
      Nat.mod_eq_of_lt ex,Nat.mod_eq_of_lt ey]
  refine ⟨b,?_,?_,?_⟩
  · simp [sub_assign_coefficients,has_avx512,has_avx2,sub_assign_coefficients_inline,
      Mono.range_into_iter,ha,hb]
  · intro v hv
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hv
    exact (eq j (by simpa using hj)).symm ▸ Nat.mod_lt _ (by decide : 0 < 8380417)
  · apply _root_.Array.ext
    · simp [residues,Spec.Ntt.polySub,Spec.Ntt.n]
    intro j hj _
    have h : j < 256 := by simpa [residues] using hj
    simp only [Spec.Ntt.polySub,_root_.Array.getElem_ofFn,residue_at x j h,residue_at y j h]
    rw [
      ← getElem!_pos (residues b) j hj,residue_at b j h,eq]

end MlRelease87.KeyMath
