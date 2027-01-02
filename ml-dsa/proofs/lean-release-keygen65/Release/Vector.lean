import Release.NTT
import Release.WideDot

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open module_lattice.algebra ml_dsa.ntt Spec.Fips204
open ml_dsa.algebra.BaseField.Insts.Module_latticeNttNttFieldUInt_24UInt_25UInt_26UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0

namespace MlRelease
open Wire DecodeStrict
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

theorem forward_into_refines (a : Polynomial) (dest : NttPolynomial) (ha : canonicalPoly a) :
    ∃ out, forward_into a dest = ok out ∧ canonicalPoly out ∧
      residues out = Spec.Ntt.ntt (residues a) := by
  obtain ⟨tab,ht,hq,_,_,et⟩ := Twiddle.zetas_refines
  obtain ⟨out,ho,co,eo⟩ := Transform.forward_refines tab et hq a ha
  exact ⟨out,by rw [forward_portable,ht,bind_ok,ho,bind_ok],co,eo⟩

theorem ntt_default : ∃ d, NttPolynomial.Insts.CoreDefaultDefault.default = ok d := by
  simp [NttPolynomial.Insts.CoreDefaultDefault.default,Mono.ha_default,Mono.MonoDefault.default,Elem]

theorem row_refines (a b : Wide.Row) (dest : Polynomial)
    (la : a.val.length = mlDsa65.l) (lb : b.val.length = mlDsa65.l)
    (ha : ∀ x ∈ a.val, canonicalPoly x) (hb : ∀ y ∈ b.val, canonicalPoly y) :
    ∃ out, kernel.dot_minus_ntt_inverse a b none dest = ok out ∧ canonicalPoly out ∧
      residues out = Spec.Ntt.invNtt (Wide.dot a b mlDsa65.l) := by
  obtain ⟨p,hp,cp,ep⟩ := Wide.dot_refines a b la lb ha hb
  obtain ⟨tab,ht,hq,hi,hm,et⟩ := Twiddle.zetas_refines
  obtain ⟨out,ho,co,eo⟩ := Transform.inverse_refines tab et hq hi hm p cp
  refine ⟨out,?_,co,eo.trans (congrArg Spec.Ntt.invNtt ep)⟩
  rw [row_portable _ _ _ _ la lb,hp,bind_ok,ht,bind_ok,ho,bind_ok]

def vectorView {m : Usize} (v : Array Polynomial m) := (v.val.map residues).toArray

def CanonicalVec {m : Usize} (v : Array Polynomial m) := ∀ p ∈ v.val, canonicalPoly p

theorem vector_refines (v : module_lattice.algebra.Vector) (hc : ∀ p ∈ v.val, canonicalPoly p) :
    ∃ out, ntt_vector v = ok out ∧ CanonicalVec out ∧
      vectorView out = (vectorView v).map Spec.Ntt.ntt := by
  let f := fun p : Polynomial => Spec.Ntt.ntt (residues p)
  let inv (out : NttVector) (i : Nat) :=
    (∀ p ∈ out.val.take i, canonicalPoly p) ∧
      (out.val.take i).map residues = (v.val.take i).map f
  have go (rem : Nat) (i : Usize) (hr : i.val+rem = 5) (out : NttVector) (h : inv out i.val) :
      ∃ b, ntt_vector_loop ⟨i,5#usize⟩ v out = ok b ∧ inv b 5 := by
    induction rem generalizing i out with
    | zero =>
      have e : i.val = 5 := by omega
      refine ⟨out,?_,e ▸ h⟩
      unfold ntt_vector_loop
      rw [loop.eq_1];simp [ntt_vector_loop.body,range_next_ge i 5#usize (by simp [e])]
    | succ n ih =>
      have hi : i.val < (5#usize).val := by change i.val < 5; omega
      have il : i.val < v.val.length := by rw [v.property];exact hi
      let p := v.val[i.val]
      let q := out.val[i.val]'(by rw [out.property];exact hi)
      obtain ⟨k,hk,ek⟩ := range_next_lt i 5#usize hi
      have cp : canonicalPoly p := hc _ (List.getElem_mem il)
      obtain ⟨r,he,cr,er⟩ := forward_into_refines p q cp
      let a := out.set i r
      have step : ntt_vector_loop.body ⟨i,5#usize⟩ v out = ok (.cont (⟨k,5#usize⟩,v,a)) := by
        rw [ntt_vector_loop.body,hk,Sponge.bind_pair]
        dsimp only
        apply bind_step (ha_index_ok v i hi)
        apply bind_step (ha_index_mut_ok out i hi)
        apply bind_step he; rfl
      have ha : inv a k.val := by
        unfold inv a
        rw [ek,Array.set_val_eq,prefix_write _ _ _ (by rw [out.property];exact hi),
          List.take_succ_eq_append_getElem il]
        refine ⟨?_,?_⟩
        · simp only [List.mem_append,List.mem_singleton,or_imp,forall_and,forall_eq]
          exact ⟨h.1,cr⟩
        · have e : residues r = f p := er
          simp only [List.map_append,List.map_singleton,h.2,e];rfl
      obtain ⟨b,hb,eb⟩ := ih k (by omega) a ha
      refine ⟨b,?_,eb⟩
      unfold ntt_vector_loop at hb ⊢
      rw [loop.eq_1];dsimp only;rw [step,bind_ok];exact hb
  obtain ⟨d,hd⟩ : ∃ d, NttVector.Insts.CoreDefaultDefault.default = ok d := by
    simp [NttVector.Insts.CoreDefaultDefault.default,Mono.ha_default,Mono.MonoDefault.default,
      NttPolynomial,Elem]
  obtain ⟨out,ho,eo⟩ := go 5 0#usize rfl d (by simp [inv])
  unfold inv at eo
  rw [List.take_of_length_le (by simp : out.val.length ≤ 5),
    List.take_of_length_le (by simp : v.val.length ≤ 5)] at eo
  refine ⟨out,?_,eo.1,?_⟩
  · rw [ntt_vector,hd,bind_ok,Mono.range_into_iter,bind_ok,
      typenum.uint.UInt_27.Insts.TypenumMarker_traitsUnsigned.USIZE,ho]
  · rw [vectorView,eo.2,vectorView,List.map_toArray,List.map_map];rfl

theorem vectorK_refines (v : module_lattice.algebra.Vector_1) (hc : ∀ p ∈ v.val, canonicalPoly p) :
    ∃ out, ntt_vector_1 v = ok out ∧ CanonicalVec out ∧
      vectorView out = (vectorView v).map Spec.Ntt.ntt := by
  let f := fun p : Polynomial => Spec.Ntt.ntt (residues p)
  let inv (out : NttVector_1) (i : Nat) :=
    (∀ p ∈ out.val.take i, canonicalPoly p) ∧
      (out.val.take i).map residues = (v.val.take i).map f
  have go (rem : Nat) (i : Usize) (hr : i.val+rem = 6) (out : NttVector_1) (h : inv out i.val) :
      ∃ b, ntt_vector_1_loop ⟨i,6#usize⟩ v out = ok b ∧ inv b 6 := by
    induction rem generalizing i out with
    | zero =>
      have e : i.val = 6 := by omega
      refine ⟨out,?_,e ▸ h⟩
      unfold ntt_vector_1_loop
      rw [loop.eq_1];simp [ntt_vector_1_loop.body,range_next_ge i 6#usize (by simp [e])]
    | succ n ih =>
      have hi : i.val < (6#usize).val := by change i.val < 6; omega
      have il : i.val < v.val.length := by rw [v.property];exact hi
      let p := v.val[i.val]
      let q := out.val[i.val]'(by rw [out.property];exact hi)
      obtain ⟨k,hk,ek⟩ := range_next_lt i 6#usize hi
      have cp : canonicalPoly p := hc _ (List.getElem_mem il)
      obtain ⟨r,he,cr,er⟩ := forward_into_refines p q cp
      let a := out.set i r
      have step : ntt_vector_1_loop.body ⟨i,6#usize⟩ v out = ok (.cont (⟨k,6#usize⟩,v,a)) := by
        rw [ntt_vector_1_loop.body,hk,Sponge.bind_pair]
        dsimp only
        apply bind_step (ha_index_ok v i hi)
        apply bind_step (ha_index_mut_ok out i hi)
        apply bind_step he; rfl
      have ha : inv a k.val := by
        unfold inv a
        rw [ek,Array.set_val_eq,prefix_write _ _ _ (by rw [out.property];exact hi),
          List.take_succ_eq_append_getElem il]
        refine ⟨?_,?_⟩
        · simp only [List.mem_append,List.mem_singleton,or_imp,forall_and,forall_eq]
          exact ⟨h.1,cr⟩
        · have e : residues r = f p := er
          simp only [List.map_append,List.map_singleton,h.2,e];rfl
      obtain ⟨b,hb,eb⟩ := ih k (by omega) a ha
      refine ⟨b,?_,eb⟩
      unfold ntt_vector_1_loop at hb ⊢
      rw [loop.eq_1];dsimp only;rw [step,bind_ok];exact hb
  obtain ⟨d,hd⟩ : ∃ d, NttVector_1.Insts.CoreDefaultDefault.default = ok d := by
    simp [NttVector_1.Insts.CoreDefaultDefault.default,Mono.ha_default,Mono.MonoDefault.default,
      NttPolynomial,Elem]
  obtain ⟨out,ho,eo⟩ := go 6 0#usize rfl d (by simp [inv])
  unfold inv at eo
  rw [List.take_of_length_le (by simp : out.val.length ≤ 6),
    List.take_of_length_le (by simp : v.val.length ≤ 6)] at eo
  refine ⟨out,?_,eo.1,?_⟩
  · rw [ntt_vector_1,hd,bind_ok,Mono.range_into_iter,bind_ok,
      typenum.uint.UInt_28.Insts.TypenumMarker_traitsUnsigned.USIZE,ho]
  · rw [vectorView,eo.2,vectorView,List.map_toArray,List.map_map];rfl

end MlRelease
