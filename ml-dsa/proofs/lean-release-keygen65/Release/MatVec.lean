import Release.Vector
import Release.Expand

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.algebra module_lattice.algebra
open NttMatrixUInt_28UInt_15UInt_5UTermB1B1B0UInt_27UInt_4UInt_5UTermB1B0B1
namespace MlRelease.KeyMath
open Wire DecodeStrict
set_option maxHeartbeats 650000
set_option maxRecDepth 4000

abbrev RowK (α : Type) := Array α 6#usize
abbrev entry {α : Type} (a : RowK α) (j : Nat) (hj : j < 6) := a.val[j]'(by simp; omega)

/-- Sequential writes preserve each lane until its turn. -/
theorem rows {α : Type} (start : RowK α) (run : Usize → RowK α → Result (RowK α))
    (post : (j : Nat) → j < 6 → α → Prop)
    (stop : ∀ i : Usize, i.val = 6 → ∀ a, run i a = ok a)
    (step : ∀ (i k : Usize) (hi : i.val < 6) (a : RowK α),
      Mono.range_next_usize ⟨i,6#usize⟩ = ok (some i,⟨k,6#usize⟩) →
      entry a i.val hi = entry start i.val hi →
      ∃ v, run i a = run k (a.set i v) ∧ post i.val hi v) :
    ∃ out, run 0#usize start = ok out ∧ ∀ j hj, post j hj (entry out j hj) := by
  let inv (n : Nat) (a : RowK α) := ∀ j (hj : j < 6),
    if j < n then post j hj (entry a j hj) else entry a j hj = entry start j hj
  have go (rem : Nat) (i : Usize) (a : RowK α) (hr : i.val + rem = 6) (ha : inv i.val a) :
      ∃ out, run i a = ok out ∧ inv 6 out := by
    induction rem generalizing i a with
    | zero =>
      have e : i.val = 6 := by omega
      exact ⟨a,stop i e a,e ▸ ha⟩
    | succ n ih =>
      have hi : i.val < 6 := by omega
      obtain ⟨k,hk,ek⟩ := range_next_lt i 6#usize hi
      obtain ⟨v,hv,ev⟩ := step i k hi a hk (by simpa using ha i.val hi)
      rw [hv]
      apply ih k _ (by omega)
      intro j hj
      by_cases h : i.val = j
      · subst j
        rw [ite_eq_left (by omega)]
        simpa only [entry, Array.set_val_eq, List.getElem_set_self] using ev
      · simpa only [entry, Array.set_val_eq, List.getElem_set_ne h,
          show (j < k.val) ↔ (j < i.val) by omega] using ha j hj
  obtain ⟨out,ho,eo⟩ := go 6 0#usize start rfl (by simp [inv])
  exact ⟨out,ho,fun j hj => by simpa only [hj,↓reduceIte] using eo j hj⟩

abbrev Vec := module_lattice.algebra.Vector_1
def matrixView (m : NttMatrix) := (m.val.map fun r => vectorView r.inner).toArray
def CanonicalMat (m : NttMatrix) := ∀ row ∈ m.val, CanonicalVec row.inner

theorem defaultVec : ∃ d, module_lattice.algebra.Vector_1.Insts.CoreDefaultDefault.default = ok d := by
  simp [module_lattice.algebra.Vector_1.Insts.CoreDefaultDefault.default,
    Mono.ha_default,Mono.MonoDefault.default,Polynomial,Elem]

theorem view_at (v : Vec) (i : Nat) (hi : i < 6) :
    (vectorView v)[i]! = residues (entry v i hi) := by
  rw [getElem!_pos _ _ (by simp [vectorView,hi])]
  simp only [vectorView,List.getElem_toArray,List.getElem_map,entry]

theorem all_rows {v : Vec} {P : Polynomial → Prop} (h : ∀ i hi, P (entry v i hi)) :
    ∀ p ∈ v.val, P p := by
  intro p hp
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hp
  exact h i (by simpa using hi)

theorem mat_vec_refines (m : NttMatrix) (v : NttVector) (hm : CanonicalMat m) (hv : CanonicalVec v) :
    ∃ out, mul_ntt_inverse m v = ok out ∧ CanonicalVec out ∧
      vectorView out = matVecInv mlDsa65 (matrixView m) (vectorView v) := by
  obtain ⟨d,hd⟩ := defaultVec
  let f (i : Nat) (hi : i < 6) :=
    Spec.Ntt.invNtt (rowDot mlDsa65.l (vectorView (entry m i hi).inner) (vectorView v))
  have aux : ∃ out, mul_ntt_inverse_loop ⟨0#usize,6#usize⟩ m v d = ok out ∧
      ∀ j hj, canonicalPoly (entry out j hj) ∧ residues (entry out j hj) = f j hj := by
    apply rows d (fun i a => mul_ntt_inverse_loop ⟨i,6#usize⟩ m v a)
      (fun j hj p => canonicalPoly p ∧ residues p = f j hj)
    · intro i ei a
      unfold mul_ntt_inverse_loop
      rw [loop.eq_1];simp [mul_ntt_inverse_loop.body,range_next_ge i 6#usize (by simp [ei])]
    · intro i k hi a hn _
      let r := (entry m i.val hi).inner
      have hc : CanonicalVec r := hm _ (List.getElem_mem _)
      obtain ⟨p,hp,cp,ep⟩ := row_refines r.to_slice v.to_slice (entry a i.val hi)
        (by simp; rfl) (by simp; rfl) (by rw [Array.val_to_slice];exact hc)
        (by rw [Array.val_to_slice];exact hv)
      have e : residues p = f i.val hi := by
        unfold Wide.dot Wide.view at ep
        rw [Array.val_to_slice,Array.val_to_slice] at ep
        exact ep
      refine ⟨p,?_,cp,e⟩
      have step : mul_ntt_inverse_loop.body ⟨i,6#usize⟩ m v a =
          ok (.cont (⟨k,6#usize⟩,m,v,a.set i p)) := by
        rw [mul_ntt_inverse_loop.body,hn,Sponge.bind_pair]
        dsimp only
        apply bind_step (ha_index_ok m i hi)
        simp only [module_lattice.maybe_box.MaybeBox_2.Insts.CoreOpsDerefDeref.deref,bind_ok,
          Mono.ha_as_slice]
        apply bind_step (ha_index_mut_ok a i hi)
        apply bind_step hp; rfl
      unfold mul_ntt_inverse_loop
      rw [loop.eq_1];dsimp only;rw [step,bind_ok]
  obtain ⟨out,ho,eo⟩ := aux
  refine ⟨out,?_,all_rows (fun i hi => (eo i hi).1),?_⟩
  · rw [mul_ntt_inverse,hd,bind_ok,Mono.range_into_iter,bind_ok,
      typenum.uint.UInt_28.Insts.TypenumMarker_traitsUnsigned.USIZE,ho]
  · apply _root_.Array.ext
    · simp [vectorView,matVecInv];rfl
    intro i hi hj
    have il : i < 6 := by simpa [vectorView] using hi
    have e : (matrixView m)[i]! = vectorView (entry m i il).inner := by
      rw [getElem!_pos _ _ (by simp [matrixView,il])]
      simp only [matrixView,List.getElem_toArray,List.getElem_map,entry]
    simp only [matVecInv,_root_.Array.getElem_ofFn,e]
    rw [← getElem!_pos (vectorView out) i hi,view_at out i il]
    exact (eo i il).2

end MlRelease.KeyMath
