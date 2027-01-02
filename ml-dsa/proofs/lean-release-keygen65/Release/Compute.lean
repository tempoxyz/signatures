import Release.MatVec
import Release.Add

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.algebra module_lattice.algebra
namespace MlRelease.KeyMath
open Wire DecodeStrict
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

def sum (x y : _root_.Array Spec.Ntt.Poly) :=
  _root_.Array.ofFn (n := mlDsa65.k) fun i => Spec.Ntt.polyAdd x[i.val]! y[i.val]!

theorem add_refines (x y : Vec) (hx : CanonicalVec x) (hy : CanonicalVec y) :
    ∃ out, add_assign x y = ok out ∧ CanonicalVec out ∧
      vectorView out = sum (vectorView x) (vectorView y) := by
  let f (i : Nat) (hi : i < 6) :=
    Spec.Ntt.polyAdd (residues (entry x i hi)) (residues (entry y i hi))
  have aux : ∃ out, add_assign_loop ⟨0#usize,6#usize⟩ x y = ok out ∧
      ∀ j hj, canonicalPoly (entry out j hj) ∧ residues (entry out j hj) = f j hj := by
    apply rows x (fun i a => add_assign_loop ⟨i,6#usize⟩ a y)
      (fun j hj p => canonicalPoly p ∧ residues p = f j hj)
    · intro i ei a
      unfold add_assign_loop
      rw [loop.eq_1];simp [add_assign_loop.body,range_next_ge i 6#usize (by simp [ei])]
    · intro i k hi a hn e
      obtain ⟨p,hp,cp,ep⟩ := add_poly (entry x i.val hi) (entry y i.val hi)
        (hx _ (List.getElem_mem _)) (hy _ (List.getElem_mem _))
      refine ⟨p,?_,cp,ep⟩
      have step : add_assign_loop.body ⟨i,6#usize⟩ a y =
          ok (.cont (⟨k,6#usize⟩,a.set i p,y)) := by
        rw [add_assign_loop.body,hn,Sponge.bind_pair]
        dsimp only
        apply bind_step (ha_index_mut_ok a i hi)
        rw [← e] at hp
        simp only [Mono.identity_mut,bind_ok,ha_index_ok y i hi,Mono.identity]
        apply bind_step hp; rfl
      unfold add_assign_loop
      rw [loop.eq_1];dsimp only;rw [step,bind_ok]
  obtain ⟨out,ho,eo⟩ := aux
  refine ⟨out,?_,all_rows (fun i hi => (eo i hi).1),?_⟩
  · rw [add_assign,Mono.range_into_iter,bind_ok,
      typenum.uint.UInt_28.Insts.TypenumMarker_traitsUnsigned.USIZE,ho]
  · apply _root_.Array.ext
    · simp [vectorView,sum];rfl
    intro i hi _
    have il : i < 6 := by simpa [vectorView] using hi
    simp only [sum,_root_.Array.getElem_ofFn,view_at x i il,view_at y i il]
    rw [← getElem!_pos (vectorView out) i hi,view_at out i il]
    exact (eo i il).2

end MlRelease.KeyMath
