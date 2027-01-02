import MlReleaseAvx2.Wide

open Aeneas Aeneas.Std Result ml_dsa_gate_a CoreArch.Raw
open module_lattice.algebra module_lattice.simd.avx2 ml_dsa.ntt.kernel.avx2

namespace MlReleaseAvx2
set_option maxHeartbeats 1200000

private theorem success {α : Type} {r : Result α} {p : α → Prop} (h : Std.WP.spec r p) :
    ∃ v, r = ok v ∧ p v := by
  cases r with
  | ret v => exact ⟨v, rfl, (Std.WP.spec_ok v).mp h⟩
  | vis ev k => exact False.elim ((Std.WP.spec_vis ev k).mp h)
  | div => exact False.elim (Std.WP.spec_div.mp h)

theorem load_dwords (h : Features) (xs : Array I32 8#usize) :
    ∃ p, core.ptr.const_ptr.RawPtrConstI32.cast (Array.to_slice xs).val = ok p ∧
      core.core_arch.x86.avx._mm256_loadu_si256 p = ok p.v ∧
      ∀ j (hj : j < 8), lane p.v j = xs.val[j]'(by simp; omega) := by
  have n : 8 ≤ (Array.to_slice xs).val.length := by simp
  unfold core.ptr.const_ptr.RawPtrConstI32.cast
  rw [dite_eq_left n]
  refine ⟨_, rfl, ?_, fun j hj => ?_⟩
  · simp [core.core_arch.x86.avx._mm256_loadu_si256, TargetFeature.require, h.avx]
  · unfold lane
    rw [getLane_packLanes _ _ hj (by omega), dite_eq_left hj]
    simp

theorem load_factors (h : Features) (p : PairedFactors32) :
    ∃ f, PairedFactors328380417.load p = ok f ∧
      ∀ j (hj : j < 8), lane f.value j = p.values.val[j]'(by simp; omega) ∧
        lane f.qinv_multiple j = p.qinv_multiples.val[j]'(by simp; omega) := by
  obtain ⟨x,hx,lx,ex⟩ := load_dwords h p.values
  obtain ⟨y,hy,ly,ey⟩ := load_dwords h p.qinv_multiples
  refine ⟨⟨x.v,y.v⟩,?_,fun j hj => ⟨ex j hj,ey j hj⟩⟩
  simp only [PairedFactors328380417.load,massert,h.avx2,↓reduceIte,bind_ok,lift,
    core.slice.SliceI32.as_ptr,hx,lx,hy,ly]

def coeff (a : NttPolynomial) (j : Nat) : U32 := a.val[j]!

theorem coefficients_refines (h : Features) (a : NttPolynomial) (i : Usize) (hi : i.val < 32) :
    ∃ r, coefficients a i = ok r ∧ ∀ j, j < 8 →
      lane r j = UScalar.hcast .I32 (coeff a (8*i.val+j)) := by
  let cb := coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut
  let post := fun (j : Nat) (x : I32) => x = UScalar.hcast .I32 (coeff a (8*i.val+j))
  have build := core.array.from_fn.spec 8#usize (Mono.fn_mut cb) (a,i)
    (fun _ c => c = (a,i)) post rfl (by
      rintro j c hj rfl
      change j.val < 8 at hj
      let idx := (Usize.wrapping_mul 8#usize i).wrapping_add j
      have e : idx.val = 8*i.val+j.val := by
        unfold idx
        rw [Usize.wrapping_add_val_eq,Usize.wrapping_mul_val_eq,show (8#usize).val = 8 by rfl,
          Nat.mod_eq_of_lt (show 8*i.val < UScalar.size .Usize by rw [UScalar.size_def]; scalar_tac),
          Nat.mod_eq_of_lt (by rw [UScalar.size_def]; scalar_tac)]
      have ix : Array.index_usize a idx = ok (coeff a (8*i.val+j.val)) := by
        obtain ⟨_,hx,rfl⟩ := success (Array.index_usize_spec a idx (by simp; omega))
        rw [hx, coeff, ← e, getElem!_pos _ _ (by simp; omega)]
      change Std.WP.spec (cb (a,i) j) _
      unfold cb coefficients.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut
      simp only [lift,bind_ok,Mono.ha_index_usize]
      change Std.WP.spec (Aeneas.Std.bind (Array.index_usize a idx) (fun e => ok (UScalar.hcast .I32 e, (a,i)))) _
      erw [ix,bind_ok,Std.WP.spec_ok]; exact ⟨rfl,rfl⟩)
  obtain ⟨xs,hxs,exs⟩ := success build
  obtain ⟨v,hv,lv,ev⟩ := load_dwords h xs
  refine ⟨v.v,?_,fun j hj => (ev j hj).trans (exs j (by simp;omega))⟩
  unfold coefficients
  unfold cb at hxs
  simp only [massert,h.avx2,↓reduceIte,bind_ok,Mono.array_from_fn_mut,hxs,lift,
    core.slice.SliceI32.as_ptr,hv,lv]

end MlReleaseAvx2
