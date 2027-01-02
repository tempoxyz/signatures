import Release.NTT
import Release.WideDot
import Release.Keccak

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open module_lattice.algebra ml_dsa.ntt Spec.Fips204
open ml_dsa.algebra.BaseField.Insts.Module_latticeNttNttFieldUInt_26UInt_27UInt_28UInt_21UInt_22UInt_23UInt_24UInt_25UInt_10UTermB1B0B0B0B0B0B0B0B0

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

theorem challenge_ntt (a : Polynomial) (ha : canonicalPoly a) :
    ∃ out, Polynomial.Insts.Module_latticeNttNtt.ntt a = ok out ∧ canonicalPoly out ∧
      residues out = Spec.Ntt.ntt (residues a) := by
  obtain ⟨d,hd⟩ := ntt_default
  rw [Polynomial.Insts.Module_latticeNttNtt.ntt,forward,hd,bind_ok]
  exact forward_into_refines a d ha

theorem row_refines (a b : Wide.Row) (c d : NttPolynomial) (dest : Polynomial)
    (la : a.val.length = mlDsa65.l) (lb : b.val.length = mlDsa65.l)
    (ha : ∀ x ∈ a.val, canonicalPoly x) (hb : ∀ y ∈ b.val, canonicalPoly y)
    (hc : canonicalPoly c) (hd : canonicalPoly d) :
    ∃ out, kernel.dot_minus_ntt_inverse a b (some (c,d)) dest = ok out ∧ canonicalPoly out ∧
      residues out = Spec.Ntt.invNtt (Spec.Ntt.polySub (Wide.dot a b mlDsa65.l)
        (Spec.Ntt.multiplyNTTs (residues c) (residues d))) := by
  obtain ⟨p,hp,cp,ep⟩ := Wide.dot_minus_refines a b c d la lb ha hb hc hd
  obtain ⟨tab,ht,hq,hi,hm,et⟩ := Twiddle.zetas_refines
  obtain ⟨out,ho,co,eo⟩ := Transform.inverse_refines tab et hq hi hm p cp
  refine ⟨out,?_,co,eo.trans (congrArg Spec.Ntt.invNtt ep)⟩
  rw [row_portable _ _ _ _ la lb,hp,bind_ok,ht,bind_ok,ho,bind_ok]

/-- Portable scalar backend refinement for mlDsa65: runtime dispatch selects
the scalar NTT and portable Keccak paths when AVX2/AVX-512 are unavailable,
`forward_into` refines `Spec.Ntt.ntt`, `dot_minus_ntt_inverse` refines
`Spec.Ntt.invNtt` over the wide row dot-product minus challenge product, and
`keccak.backends.soft.keccak_p` refines `Spec.Keccak.keccakF1600`. -/
theorem scalar_backend_refines :
    ml_dsa.ntt.kernel.has_avx2 = ok false ∧
    ml_dsa.ntt.kernel.has_avx512 = ok false ∧
    (∀ (a : Polynomial) (dest : NttPolynomial), canonicalPoly a →
      ∃ out, forward_into a dest = ok out ∧ canonicalPoly out ∧
        residues out = Spec.Ntt.ntt (residues a)) ∧
    (∀ (a b : Wide.Row) (c d : NttPolynomial) (dest : Polynomial),
      a.val.length = mlDsa65.l → b.val.length = mlDsa65.l →
      (∀ x ∈ a.val, canonicalPoly x) → (∀ y ∈ b.val, canonicalPoly y) →
      canonicalPoly c → canonicalPoly d →
      ∃ out, kernel.dot_minus_ntt_inverse a b (some (c, d)) dest = ok out ∧
        canonicalPoly out ∧
        residues out = Spec.Ntt.invNtt (Spec.Ntt.polySub (Wide.dot a b mlDsa65.l)
          (Spec.Ntt.multiplyNTTs (residues c) (residues d)))) ∧
    (∀ (a : Array U64 25#usize),
      keccak.backends.soft.keccak_p a = ok (words (Spec.Keccak.keccakF1600 (state a)))) :=
  ⟨has_avx2, has_avx512, forward_into_refines, row_refines, keccak_soft_refines⟩

private theorem center_mod (a : Polynomial) (hc : canonicalPoly a) :
    (a.val.map center).toArray.map intToModQ = residues a := by
  rw [List.map_toArray,List.map_map,residues]
  apply congrArg List.toArray
  apply List.map_congr_left
  intro x hx
  have := hc x hx
  simp only [Function.comp_def,intToModQ,center,Spec.Ntt.q]
  split <;> omega

def vectorView (v : NttVector) := (v.val.map residues).toArray

def CanonicalVec (v : NttVector) := ∀ p ∈ v.val, canonicalPoly p

theorem vector_refines (v : module_lattice.algebra.Vector_1) (hc : ∀ p ∈ v.val, canonicalPoly p) :
    ∃ out, ntt_vector v = ok out ∧ CanonicalVec out ∧
      vectorView out = (zView v.val).map (fun p => Spec.Ntt.ntt (p.map intToModQ)) := by
  let f := fun p : Polynomial => Spec.Ntt.ntt ((p.val.map center).toArray.map intToModQ)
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
        · have e : residues r = f p := by unfold f; rw [er,center_mod p cp]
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
      typenum.uint.UInt_29.Insts.TypenumMarker_traitsUnsigned.USIZE,ho]
  · rw [vectorView,eo.2,zView,List.map_toArray,List.map_map];rfl

end MlRelease
