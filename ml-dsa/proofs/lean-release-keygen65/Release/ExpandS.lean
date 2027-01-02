import Release.SecretRows
import Release.Vector

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.sampling ml_dsa.sampling.parallel module_lattice.algebra
open sample.Sample_1.Insts.KeccakBackendsBackendClosure
namespace MlRelease.Secret
open Wire DecodeStrict Bounded
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

private theorem sample_spec (rho : Bytes) (s t : Vec)
    (h : expandS mlDsa65 rho = some (s,t)) :
    s.size = 5 ∧ t.size = 6 ∧ ∀ i (hi : i < (s.toList ++ t.toList).length),
      rejBoundedPoly (rho ++ twoBytesLE i) 4 = some (s.toList ++ t.toList)[i] := by
  unfold expandS at h
  split at h
  · rename_i x y hx hy
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    obtain ⟨lx,ex⟩ := Matrix.collect_ok _ _ _ hx
    obtain ⟨ly,ey⟩ := Matrix.collect_ok _ _ _ hy
    change x.size = 5 at lx
    change y.size = 6 at ly
    refine ⟨lx,ly,?_⟩
    intro i hi
    simp [lx,ly] at hi
    by_cases il : i < 5
    · have e := ex i il
      rw [getElem!_pos x i (by omega)] at e
      rw [List.getElem_append_left (by simp [lx,il]),_root_.Array.getElem_toList]
      exact e
    · have e := ey (i-5) (by change i-5 < 6;omega)
      rw [getElem!_pos y (i-5) (by omega),show i-5+mlDsa65.l = i by change i-5+5=i;omega] at e
      rw [List.getElem_append_right (by simp [lx];omega),_root_.Array.getElem_toList]
      simp only [_root_.Array.length_toList,lx]
      exact e
  · cases h

private theorem scalar (rho : Slice U8) (u v : Rows) (lu : u.val.length = 5) (lv : v.val.length = 6)
    (a b : Rows) (he : call_once_loop1_2 ⟨0#usize,11#usize⟩ rho u 0#u16 v = ok (a,b)) :
    sample_1 rho u (some v) 0#u16 = ok (a,some b) := by
  let f : sample.Sample_1 := ⟨rho,u,some v,0#u16,()⟩
  have count : u.len.wrapping_add v.len = 11#usize := by
    obtain ⟨w,hw,ew⟩ := wrapping_add_ok u.len v.len (by simp [Slice.len,lu,lv];scalar_tac)
    rw [hw]
    apply UScalar.eq_of_val_eq
    simp [ew,Slice.len,lu,lv]
  have stop : call_once_loop0_2 rho u 0#u16 1#usize false v 11#usize 0#usize = ok (u,v,0#usize) := by
    unfold call_once_loop0_2
    rw [loop.eq_1];simp [call_once_loop0.body_2]
  have soft : call_once_2 f = ok ({f with first := a},{f with second := some b}) := by
    rw [call_once_2,typenum.uint.UInt_5.Insts.TypenumMarker_traitsUnsigned.USIZE,
      ite_eq_right (by decide),bind_ok]
    simp only [f,Mono.unwrap_or_default_mut_slice,lift,bind_ok]
    have stop' := stop
    rw [← count] at stop'
    apply bind_step stop'
    apply bind_step (show Mono.range_into_iter ⟨0#usize,u.len.wrapping_add v.len⟩ =
        ok ⟨0#usize,11#usize⟩ by rw [count];rfl)
    apply bind_step he; rfl
  rw [sample_1,new_portable,bind_ok,keccak.Keccak.with_backend_2,avx512_get,bind_ok,
    ite_eq_right (by decide),avx2_get,bind_ok,ite_eq_right (by decide)]
  erw [soft]
  simp [f]

/-- All 11 serial nonces, including the transition from s₁ to s₂. -/
theorem expand_s_refines (rho : Slice U8) (s t : Vec)
    (h : expandS mlDsa65 (bytes rho) = some (s,t)) :
    ∃ a b, expand_s_pair rho .Four = ok (a,b) ∧
      (∀ p ∈ a.val, Good p) ∧ (∀ p ∈ b.val, Good p) ∧
      vectorView a = s ∧ vectorView b = t := by
  obtain ⟨ls,lt,hs⟩ := sample_spec _ _ _ h
  obtain ⟨d,hd⟩ : ∃ d, module_lattice.algebra.Vector.Insts.CoreDefaultDefault.default = ok d := by
    simp [module_lattice.algebra.Vector.Insts.CoreDefaultDefault.default,
      Mono.ha_default,Mono.MonoDefault.default,Polynomial,Elem]
  obtain ⟨d',hd'⟩ : ∃ d, module_lattice.algebra.Vector_1.Insts.CoreDefaultDefault.default = ok d := by
    simp [module_lattice.algebra.Vector_1.Insts.CoreDefaultDefault.default,
      Mono.ha_default,Mono.MonoDefault.default,Polynomial,Elem]
  obtain ⟨a,b,he,la,lb,g,e⟩ := run rho _ (by simp [ls,lt]) hs d.to_slice d'.to_slice (by simp) (by simp)
  have sf := scalar rho _ _ (by simp) (by simp) a b he
  rw [List.map_append] at e
  obtain ⟨ea,eb⟩ := List.append_inj e (by simp [la,ls])
  refine ⟨Array.from_slice d a,Array.from_slice d' b,?_,?_⟩
  · rw [expand_s_pair,hd,bind_ok,hd',bind_ok]
    simp only [fill_pair_1,Mono.ha_as_mut_slice,Array.to_slice_mut,bind_ok]
    apply bind_step sf; rfl
  · simp only [vectorView,Array.from_slice_val d a la,Array.from_slice_val d' b lb,ea,eb,
      _root_.Array.toArray_toList,and_true]
    simpa only [List.mem_append,or_imp,forall_and] using g

end MlRelease.Secret
