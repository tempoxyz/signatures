import Release.MaskRows
import Release.Root

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.sampling ml_dsa.sampling.parallel module_lattice.algebra
namespace MlRelease65.Mask
open Wire DecodeStrict Signing KeyMath
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

/-- With more than four components the release root never creates a
lookahead pool. The scalar sampler fills exactly one vector per attempt. -/
theorem expand_refines (rho : Slice U8) (i : Nat) (hi : i < 13107) :
    ∃ y, expand_mask rho (nonce i) = ok y ∧ CanonicalVec y ∧
      vectorView y = expandMask mlDsa65 (bytes rho) (5*i) := by
  obtain ⟨d,hd⟩ := defaultVecL
  obtain ⟨en,hn⟩ := nonce_val i hi
  obtain ⟨a,ha,la,good⟩ := serial rho (nonce i) 5#usize (by change _ + 5 ≤ 65536;omega)
    d.to_slice (by simp)
  rw [en] at good
  let y := Array.from_slice d a
  have ey : y.val = a.val := Array.from_slice_val _ _ la
  have g (j : Nat) (hj : j < 5) : Correct (bytes rho) (5*i+j) (entry y j hj) := by
    simpa only [entry,ey] using good j (by rw [la];exact hj)
  refine ⟨y,?_,all_rows (fun j hj => (g j hj).1),?_⟩
  · simp only [expand_mask,hd,bind_ok,fill_mask,Mono.ha_as_mut_slice,Array.to_slice_mut]
    apply bind_step ha;rfl
  · apply _root_.Array.ext
    · simp [vectorView,expandMask];rfl
    intro j hj _
    have jl : j < 5 := by simpa [vectorView] using hj
    rw [← getElem!_pos (vectorView y) j hj,view_at y j jl]
    simp only [expandMask,_root_.Array.getElem_ofFn]
    exact (g j jl).2

end MlRelease65.Mask
