import Release.Compute
import Release.Ball

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.ntt module_lattice.algebra ml_dsa.signing.steps
namespace MlRelease65.KeyMath
open Wire DecodeStrict
set_option maxHeartbeats 900000
set_option maxRecDepth 4000

private def one (c : NttPolynomial) := (Array.make 1#usize [c]).to_slice

private theorem single_dot (a b : NttPolynomial) :
    Wide.dot (one a) (one b) 1 = Spec.Ntt.multiplyNTTs (residues a) (residues b) := by
  have v (a : NttPolynomial) : (Wide.view (one a))[0]! = residues a := by
    simp [Wide.view,one]
  change Spec.Ntt.polyAdd Spec.Ntt.zeroPoly
    (Spec.Ntt.multiplyNTTs (Wide.view (one a))[0]! (Wide.view (one b))[0]!) = _
  rw [v,v]
  apply _root_.Array.ext
  · simp [Spec.Ntt.polyAdd,Spec.Ntt.multiplyNTTs]
  intro j hj _
  have jl : j < Spec.Ntt.n := by simpa [Spec.Ntt.polyAdd] using hj
  simp only [Spec.Ntt.polyAdd,_root_.Array.getElem_ofFn,Spec.Ntt.multiplyNTTs,
    getElem!_pos Spec.Ntt.zeroPoly j (by simp [Spec.Ntt.zeroPoly,jl]),
    getElem!_pos (_root_.Array.ofFn (n := Spec.Ntt.n) _) j (by simp [jl])]
  simp [Spec.Ntt.zeroPoly,Spec.Ntt.addModQ,Spec.Ntt.mulModQ]

theorem scalar_refines (c : NttPolynomial) (v : NttVector_1) (hc : canonicalPoly c)
    (hv : CanonicalVec v) :
    ∃ out, mul_ntt_inverse_1 c v = ok out ∧ CanonicalVec out ∧
      vectorView out = scalarVecInv (residues c) (vectorView v) := by
  obtain ⟨d,hd⟩ := defaultVec
  let f (j : Nat) (hj : j < 6) :=
    Spec.Ntt.invNtt (Spec.Ntt.multiplyNTTs (residues c) (residues (entry v j hj)))
  have aux : ∃ out, mul_ntt_inverse_1_loop ⟨0#usize,6#usize⟩ c v d = ok out ∧
      ∀ j hj, canonicalPoly (entry out j hj) ∧ residues (entry out j hj) = f j hj := by
    apply rows d (fun i a => mul_ntt_inverse_1_loop ⟨i,6#usize⟩ c v a)
      (fun j hj p => canonicalPoly p ∧ residues p = f j hj)
    · intro i ei a
      unfold mul_ntt_inverse_1_loop
      rw [loop.eq_1];simp [mul_ntt_inverse_1_loop.body,range_next_ge i 6#usize (by simp [ei])]
    · intro i k hi a hn _
      let r := entry v i.val hi
      have hr : canonicalPoly r := hv _ (List.getElem_mem _)
      obtain ⟨p,hp,cp,ep⟩ := row_refines (one c) (one r) (entry a i.val hi) 1 (by decide)
        (by simp [one]) (by simp [one]) (by simpa [one] using hc) (by simpa [one] using hr)
      rw [single_dot] at ep
      refine ⟨p,?_,cp,ep⟩
      have step : mul_ntt_inverse_1_loop.body c ⟨i,6#usize⟩ v a =
          ok (.cont (⟨k,6#usize⟩,v,a.set i p)) := by
        rw [mul_ntt_inverse_1_loop.body,hn,Sponge.bind_pair]
        simp only [core.slice.raw.from_ref,bind_ok,ha_index_ok v i hi]
        apply bind_step (ha_index_mut_ok a i hi)
        apply bind_step hp;rfl
      unfold mul_ntt_inverse_1_loop
      rw [loop.eq_1];dsimp only;rw [step,bind_ok]
  obtain ⟨out,ho,eo⟩ := aux
  refine ⟨out,?_,all_rows (fun i hi => (eo i hi).1),?_⟩
  · rw [mul_ntt_inverse_1,hd,bind_ok,Mono.range_into_iter,bind_ok,
      typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.USIZE,ho]
  · apply _root_.Array.ext
    · simp [vectorView,scalarVecInv]
    intro i hi _
    have il : i < 6 := by simpa [vectorView] using hi
    rw [← getElem!_pos (vectorView out) i hi,view_at out i il,(eo i il).2]
    simp [f,scalarVecInv,entry,vectorView]

theorem scalar_refinesL (c : NttPolynomial) (v : NttVector) (hc : canonicalPoly c)
    (hv : CanonicalVec v) :
    ∃ out, mul_ntt_inverse c v = ok out ∧ CanonicalVec out ∧
      vectorView out = scalarVecInv (residues c) (vectorView v) := by
  obtain ⟨d,hd⟩ := defaultVecL
  let f (j : Nat) (hj : j < 5) :=
    Spec.Ntt.invNtt (Spec.Ntt.multiplyNTTs (residues c) (residues (entry v j hj)))
  have aux : ∃ out, mul_ntt_inverse_loop ⟨0#usize,5#usize⟩ c v d = ok out ∧
      ∀ j hj, canonicalPoly (entry out j hj) ∧ residues (entry out j hj) = f j hj := by
    apply rows d (fun i a => mul_ntt_inverse_loop ⟨i,5#usize⟩ c v a)
      (fun j hj p => canonicalPoly p ∧ residues p = f j hj)
    · intro i ei a
      unfold mul_ntt_inverse_loop
      rw [loop.eq_1];simp [mul_ntt_inverse_loop.body,range_next_ge i 5#usize (by simp [ei])]
    · intro i k hi a hn _
      let r := entry v i.val hi
      have hr : canonicalPoly r := hv _ (List.getElem_mem _)
      obtain ⟨p,hp,cp,ep⟩ := row_refines (one c) (one r) (entry a i.val hi) 1 (by decide)
        (by simp [one]) (by simp [one]) (by simpa [one] using hc) (by simpa [one] using hr)
      rw [single_dot] at ep
      refine ⟨p,?_,cp,ep⟩
      have step : mul_ntt_inverse_loop.body c ⟨i,5#usize⟩ v a =
          ok (.cont (⟨k,5#usize⟩,v,a.set i p)) := by
        rw [mul_ntt_inverse_loop.body,hn,Sponge.bind_pair]
        simp only [core.slice.raw.from_ref,bind_ok,ha_index_ok v i hi]
        apply bind_step (ha_index_mut_ok a i hi)
        apply bind_step hp;rfl
      unfold mul_ntt_inverse_loop
      rw [loop.eq_1];dsimp only;rw [step,bind_ok]
  obtain ⟨out,ho,eo⟩ := aux
  refine ⟨out,?_,all_rows (fun i hi => (eo i hi).1),?_⟩
  · rw [mul_ntt_inverse,hd,bind_ok,Mono.range_into_iter,bind_ok,
      typenum.uint.UInt_18.Insts.TypenumMarker_traitsUnsigned.USIZE,ho]
  · apply _root_.Array.ext
    · simp [vectorView,scalarVecInv]
    intro i hi _
    have il : i < 5 := by simpa [vectorView] using hi
    rw [← getElem!_pos (vectorView out) i hi,view_at out i il,(eo i il).2]
    simp [f,scalarVecInv,entry,vectorView]

private theorem sum_commL (x y : _root_.Array Spec.Ntt.Poly) : sumL x y = sumL y x := by
  unfold sumL Spec.Ntt.polyAdd Spec.Ntt.addModQ
  apply congrArg _root_.Array.ofFn
  funext i
  apply congrArg _root_.Array.ofFn
  funext j
  exact congrArg (fun a => a % Spec.Ntt.q) (Nat.add_comm _ _)

theorem response_refines (y : VecL) (c : NttPolynomial) (v : NttVector)
    (hy : CanonicalVec y) (hc : canonicalPoly c) (hv : CanonicalVec v) :
    ∃ z, response y c v = ok z ∧ CanonicalVec z ∧
      vectorView z = sumL (vectorView y) (scalarVecInv (residues c) (vectorView v)) := by
  obtain ⟨a,ha,ca,ea⟩ := scalar_refinesL c v hc hv
  obtain ⟨z,hz,cz,ez⟩ := add_refinesL a y ca hy
  refine ⟨z,by rw [response,ha,bind_ok,hz],cz,?_⟩
  exact ez.trans ((sum_commL _ _).trans (congrArg (sumL (vectorView y)) ea))

theorem low_bits_refines (w : Vec) (c : NttPolynomial) (v : NttVector_1)
    (hw : CanonicalVec w) (hc : canonicalPoly c) (hv : CanonicalVec v) :
    ∃ r, low_bits w c v = ok r ∧ CanonicalVec r ∧
      vectorView r = diff (vectorView w) (scalarVecInv (residues c) (vectorView v)) := by
  obtain ⟨a,ha,ca,ea⟩ := scalar_refines c v hc hv
  obtain ⟨r,hr,cr,er⟩ := sub_refines w a hw ca
  exact ⟨r,by rw [low_bits,ha,bind_ok,hr],cr,by rw [er,ea]⟩

theorem hint_polynomials_refines (r : Vec) (c : NttPolynomial) (v : NttVector_1)
    (hr : CanonicalVec r) (hc : canonicalPoly c) (hv : CanonicalVec v) :
    ∃ a w, hint_polynomials r c v = ok (a,w) ∧ CanonicalVec a ∧ CanonicalVec w ∧
      vectorView a = scalarVecInv (residues c) (vectorView v) ∧
      vectorView w = sum (vectorView r) (vectorView a) := by
  obtain ⟨a,ha,ca,ea⟩ := scalar_refines c v hc hv
  obtain ⟨w,hw,cw,ew⟩ := add_refines r a hr ca
  exact ⟨a,w,by rw [hint_polynomials,ha,bind_ok,hw,bind_ok],ca,cw,ea,ew⟩

open ml_dsa.algebra.BaseField.Insts.Module_latticeNttNttFieldUInt_19UInt_20UInt_17UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0 in
theorem ball_ntt_refines (rho : Slice U8) (p : Spec.Ntt.Poly)
    (h : sampleInBall (bytes rho) mlDsa65.tau = some p) :
    ∃ c ch, ml_dsa.sampling.sample_in_ball rho ml_dsa.MlDsa65.Insts.Ml_dsaParamParameterSet.TAU = ok c ∧
      Polynomial.Insts.Module_latticeNttNtt.ntt c = ok ch ∧
      canonicalPoly ch ∧ residues ch = Spec.Ntt.ntt p := by
  obtain ⟨c,he,hc,ec⟩ := Ball.sample_in_ball_refines rho p h
  obtain ⟨d,hd⟩ := ntt_default
  obtain ⟨ch,ht,ct,et⟩ := forward_into_refines c d hc
  exact ⟨c,ch,he,by rw [Polynomial.Insts.Module_latticeNttNtt.ntt,forward,hd,bind_ok,ht],
    ct,by rw [et,ec]⟩

end MlRelease65.KeyMath
