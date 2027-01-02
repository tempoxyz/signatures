import Release.RoundPoly

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open module_lattice.algebra module_lattice.algebra.Vector_1.Insts.Ml_dsaAlgebraAlgebraExt
namespace MlRelease.Power
open Wire DecodeStrict KeyMath
set_option maxHeartbeats 750000
set_option maxRecDepth 4000

def upper (p : Polynomial) := transform high p
def lower (p : Polynomial) := transform Wide.correct (transform low p)
def All {m : Usize} (P : U32 → Prop) (v : Array Polynomial m) := ∀ p ∈ v.val, ∀ z ∈ p.val, P z
abbrev Enum := core.iter.adapters.enumerate.Enumerate (core.slice.iter.Iter Polynomial)
def iter (x : Vec) (i : Usize) : Enum := ⟨⟨x.to_slice,i.val⟩,i⟩

private theorem enumerated (x : Vec) (i : Usize) (hi : i.val < 6) :
    ∃ k, Mono.enumerate_next (iter x i) = ok (some (i,entry x i.val hi),iter x k) ∧
      k.val = i.val + 1 := by
  obtain ⟨k,hk,ek⟩ := usize_add_ok i 1#usize (by scalar_tac)
  have il : i.val < x.to_slice.val.length := by simp [hi]
  obtain ⟨he,_⟩ := iter_cons x.to_slice i.val _ _ (List.drop_eq_getElem_cons il)
  refine ⟨k,?_,ek⟩
  simp [Mono.enumerate_next,core.iter.adapters.enumerate.IteratorEnumerate.next,iter,
    he,hk,ek,entry]

private theorem loop_rows (x d : Vec) :
    ∃ a b, power2round_loop d d (iter x 0#usize) = ok (a,b) ∧
      a.val = x.val.map upper ∧ b.val = x.val.map lower := by
  let inv (a b : Vec) (i : Nat) := a.val.take i = (x.val.take i).map upper ∧
    b.val.take i = (x.val.take i).map lower
  have go (rem : Nat) (i : Usize) (hr : i.val + rem = 6) (a b : Vec) (h : inv a b i.val) :
      ∃ c d, power2round_loop a b (iter x i) = ok (c,d) ∧ inv c d 6 := by
    induction rem generalizing i a b with
    | zero =>
      have e : i.val = 6 := by omega
      have done : Mono.enumerate_next (iter x i) = ok (none,iter x i) := by
        have he := iter_nil x.to_slice i.val (by simp [e])
        simp [Mono.enumerate_next,core.iter.adapters.enumerate.IteratorEnumerate.next,iter,
          he]
      refine ⟨a,b,?_,e ▸ h⟩
      unfold power2round_loop
      rw [loop.eq_1];simp [power2round_loop.body,done]
    | succ n ih =>
      have hi : i.val < 6 := by omega
      have il : i.val < x.val.length := by simp [hi]
      obtain ⟨k,hk,ek⟩ := enumerated x i hi
      let p := entry x i.val hi
      let c := a.set i (upper p)
      let d := b.set i (lower p)
      have step : power2round_loop.body a b (iter x i) = ok (.cont (c,d,iter x k)) := by
        rw [power2round_loop.body,hk,Sponge.bind_pair];dsimp only
        apply bind_step (poly p)
        apply bind_step (ha_index_mut_ok a i hi)
        apply bind_step (ha_index_mut_ok b i hi);rfl
      have h' : inv c d k.val := by
        unfold inv c d
        rw [ek,Array.set_val_eq,Array.set_val_eq,prefix_write _ _ _ (by simp [hi]),
          prefix_write _ _ _ (by simp [hi]),List.take_succ_eq_append_getElem il]
        simp only [h.1,h.2,p,entry,List.map_append,List.map_singleton,and_self]
      obtain ⟨u,v,hu,eh⟩ := ih k (by omega) c d h'
      refine ⟨u,v,?_,eh⟩
      unfold power2round_loop at hu ⊢
      rw [loop.eq_1];dsimp only;rw [step,bind_ok];exact hu
  obtain ⟨a,b,he,h⟩ := go 6 0#usize rfl d d (by simp [inv])
  unfold inv at h
  rw [List.take_of_length_le (by simp : a.val.length ≤ 6),
    List.take_of_length_le (by simp : b.val.length ≤ 6),
    List.take_of_length_le (by simp : x.val.length ≤ 6)] at h
  exact ⟨a,b,he,h⟩

/-- Algorithm 35 on all 1536 coefficients, with the bounds needed for serialization. -/
theorem power2round_refines (x : Vec) (hx : CanonicalVec x) :
    ∃ a b, power2round x = ok (a,b) ∧ All High a ∧ All Low b ∧
      (vectorView a,vectorView b) = power2RoundVec (vectorView x) := by
  obtain ⟨d,hd⟩ := defaultVec
  obtain ⟨a,b,he,ea,eb⟩ := loop_rows x d
  refine ⟨a,b,?_,?_,?_,?_⟩
  · simp [power2round,hd,Mono.ha_iter,core.slice.Slice.iter,Mono.iter_enumerate,
      Mono.identity,iter] at he ⊢
    exact he
  · intro q hq w hw
    rw [ea] at hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    rw [upper,transform,Array.from_val] at hw
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hw
    exact (lane z (hx p hp z hz)).1
  · intro q hq w hw
    rw [eb] at hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    rw [lower,transform,Array.from_val,transform,Array.from_val] at hw
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hw
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hu
    exact (lane z (hx p hp z hz)).2.1
  · simp only [vectorView,ea,eb,power2RoundVec,List.map_toArray,List.map_map,Prod.mk.injEq]
    constructor <;> apply congrArg List.toArray <;> apply List.map_congr_left <;>
      intro p hp <;> simp only [Function.comp_def,residues,upper,lower,transform,
        Array.from_val,List.map_toArray,List.map_map] <;>
      apply congrArg List.toArray <;> apply List.map_congr_left <;> intro z hz
    · exact (lane z (hx p hp z hz)).2.2.1
    · exact (lane z (hx p hp z hz)).2.2.2

end MlRelease.Power
