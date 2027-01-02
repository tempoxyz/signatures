import Release.Layers
import Release.Plan
import Release.Worker

open Aeneas Aeneas.Std Result slh_dsa_gate_b Spec.Fips205
open slh_dsa_gate_b.slh_dsa.parallel_sign
open SlhSignRelease SlhSignRelease.Direct SlhSignRelease.Sponge SlhSignRelease.Ht
namespace SlhParallel
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

abbrev Buf := Aeneas.Std.alloc.vec.Vec
abbrev Coord := U64 × U32

def locations : Nat → U64 → U32 → List Coord
  | 0, _, _ => []
  | n+1, t, i => (t,i) :: locations n (up t) (UScalar.cast .U32 (mask t))

theorem location_count (n : Nat) (t : U64) (i : U32) :
    (locations n t i).length = n := by
  induction n generalizing t i <;> simp [locations, *]

theorem locations_eq (n j : Nat) (t : U64) (i : U32) :
    (locations n t i).map (fun c => (c.1.val,c.2.val)) =
      (Plan.coords n j t.val i.val).map (fun s => (s.tree,s.leaf)) := by
  induction n generalizing j t i with
  | zero => rfl
  | succ n ih =>
    obtain ⟨_,he,ht⟩ := indices t
    rw [locations, Plan.coords, List.map_cons, List.map_cons, ih (j+1), he, ht,
      Nat.shiftRight_eq_div_pow]

theorem coordinates (t : U64) (i : U32) :
    ∃ v, compute_layer_coords t i = ok v ∧ v.val = locations 7 t i := by
  have go (n : Nat) (j : Usize) (t : U64) (i : U32) (v : Buf Coord)
      (hj : j.val+n = 7) (hv : v.val.length = j.val) :
      ∃ w, compute_layer_coords_loop ⟨j,7#usize⟩ t i v = ok w ∧
        w.val = v.val ++ locations n (up t) (UScalar.cast .U32 (mask t)) := by
    induction n generalizing j t i v with
    | zero =>
      refine ⟨v,?_,by simp [locations]⟩
      rw [compute_layer_coords_loop,loop.eq_1]
      dsimp only
      rw [compute_layer_coords_loop.body,Wire.range_next_ge _ _ (by simp;omega),bind_pair,bind_ok]
    | succ n ih =>
      obtain ⟨k,hk,ek⟩ := Wire.range_next_lt j 7#usize (by simp;omega)
      obtain ⟨ht,_,_⟩ := indices t
      let l := UScalar.cast .U32 (mask t)
      obtain ⟨w,hw,ew⟩ := success
        (Aeneas.Std.alloc.vec.Vec.push_spec v (up t,l) (by scalar_tac))
      obtain ⟨u,hu,eu⟩ := ih k (up t) l w (by omega) (by simp [ew,hv,ek])
      refine ⟨u,?_,by rw [eu,ew,locations,List.append_assoc];rfl⟩
      unfold compute_layer_coords_loop at hu ⊢
      rw [loop.eq_1]; dsimp only
      rw [compute_layer_coords_loop.body,hk,bind_pair]
      simp only [typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.U32,
        typenum.uint.UInt_15.Insts.TypenumMarker_traitsUnsigned.U64, lift, bind_ok]
      erw [ht,bind_ok,Mono.result_expect,bind_ok,alloc.vec.VecPairU64U32Global.push,hw,
        bind_ok,bind_ok]
      exact hu
  let v := Aeneas.Std.alloc.vec.Vec.with_capacity Coord 7#usize
  have e : v.val = [] := rfl
  obtain ⟨w,hw,ew⟩ := success
    (Aeneas.Std.alloc.vec.Vec.push_spec v (t,i) (by rw [e];scalar_tac))
  obtain ⟨u,hu,eu⟩ := go 6 1#usize t i w (by decide) (by simp [ew,e])
  refine ⟨u,?_,by rw [eu,ew,e,locations];rfl⟩
  erw [compute_layer_coords,alloc.vec.VecPairU64U32Global.with_capacity,bind_ok,
    alloc.vec.VecPairU64U32Global.push,hw,bind_ok,Mono.range_into_iter,bind_ok]
  unfold typenum.uint.UInt_7.Insts.TypenumMarker_traitsUnsigned.USIZE
  exact hu

end SlhParallel
