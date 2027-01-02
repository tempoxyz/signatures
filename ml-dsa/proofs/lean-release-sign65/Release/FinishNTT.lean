import Release.Arithmetic
import Release.Canonical
import Release.Pointwise

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open module_lattice.montgomery module_lattice.algebra
namespace MlRelease65.Transform
open Montgomery
set_option maxHeartbeats 950000
set_option maxRecDepth 4000

abbrev Iter := core.slice.iter.IterMut I32

def valQ (a : I32) : Nat := (a.val % 8380417).toNat

def Bounded (B : Int) (a : I32) : Prop := -B ≤ a.val ∧ a.val ≤ B

def Within (B : Int) (xs : List I32) := ∀ x ∈ xs, Bounded B x

theorem cast_valQ (x : I32) : (valQ x : Int) = x.val % 8380417 :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide))

theorem valQ_lt (x : I32) : valQ x < 8380417 := by
  unfold valQ; omega

theorem next_some (s : Slice I32) (i : Nat) (xs : List I32) (x : I32)
    (h : s.val.drop i = x :: xs) :
    core.slice.iter.IteratorIterMut.next ⟨s,i⟩ =
      ok (some x,⟨s,i+1⟩,fun it v => match v with
        | none => it | some y => {it with slice := it.slice.setAtNat i y}) := by
  have hi : i < s.val.length := by
    have := congrArg List.length h; simp only [List.length_drop,List.length_cons] at this;omega
  rw [List.drop_eq_getElem_cons hi,List.cons.injEq] at h
  rw [← h.1,core.slice.iter.IteratorIterMut.next,dite_eq_left (by simpa [Slice.len] using hi)]
  dsimp only; congr 3
  funext it v; cases v <;> rfl

theorem next_none (s : Slice I32) (i : Nat) (h : s.val.drop i = []) :
    core.slice.iter.IteratorIterMut.next ⟨s,i⟩ = ok (none,⟨s,i⟩,fun it _ => it) := by
  have hi : ¬ i < s.len.val := by
    have := congrArg List.length h
    simp only [List.length_drop,List.length_nil] at this; simp [Slice.len]; omega
  exact dite_eq_right hi

theorem restore (s : Slice I32) (i : Nat) (xs : List I32) (x y : I32)
    (h : s.val.drop i = x :: xs) (t : Slice I32) (ys : List I32)
    (et : t.val = s.val.take (i+1) ++ ys) :
    (t.setAtNat i y).val = s.val.take i ++ y :: ys := by
  have hi : i < s.val.length := by
    have := congrArg List.length h; simp only [List.length_drop,List.length_cons] at this; omega
  have eq : s.val.take (i+1) = s.val.take i ++ [x] := by
    rw [List.drop_eq_getElem_cons hi,List.cons.injEq] at h
    rw [List.take_succ_eq_append_getElem hi,h.1]
  rw [Slice.setAtNat,Slice.from_val,et,eq,List.append_assoc,List.singleton_append,
    List.set_append_right _ _ (by simp),List.length_take,Nat.min_eq_left (by omega),Nat.sub_self]
  rfl

private def lastLoop (inv : Bool) (it : Iter) (back : Iter → Iter) : Result Iter :=
  if inv then ntt_inverse_loop it back 16382#i32 (I32.wrapping_mul 16382#i32 QINV_I32) 8380417#i32
  else ntt_loop it back

private def lastOp (inv : Bool) (x : I32) : Result I32 :=
  if inv then I32.Insts.Module_latticeMontgomeryLane.fqmul x 16382#i32
    (I32.wrapping_mul 16382#i32 QINV_I32) 8380417#i32
  else ml_dsa.algebra.BaseField.Insts.Module_latticeMontgomeryMontgomeryField.reduce x

def normalize (inv : Bool) (x : Nat) : Nat :=
  if inv then x * Spec.Ntt.nInv % Spec.Ntt.q else x

private theorem normalize_lane (inv : Bool) (x : I32) (h : Bounded (20*8380417) x) :
    ∃ y, lastOp inv x = ok y ∧ Bounded 8380416 y ∧ valQ y = normalize inv (valQ x) := by
  cases inv with
  | false =>
    obtain ⟨y,hy,ly,uy,ey⟩ := basefield_reduce_spec x h
    refine ⟨y,hy,⟨by omega,by omega⟩,?_⟩
    exact congrArg Int.toNat ey
  | true =>
    obtain ⟨y,hy,ly,uy,ey⟩ := inverse_scale x
    refine ⟨y,hy,⟨ly,uy⟩,?_⟩
    apply Int.ofNat_inj.mp
    simp only [normalize,↓reduceIte,Int.natCast_emod,Int.natCast_mul,cast_valQ]
    change (y.val % (Spec.Ntt.q : Int)) = _
    rw [ey,Int.mul_emod,Int.mul_emod (x.val % 8380417),show (Spec.Ntt.q : Int) = 8380417 by rfl,Int.emod_emod]

private theorem normalize_loop (inv : Bool) (s : Slice I32) (i : Nat) (xs : List I32)
    (h : s.val.drop i = xs) (hx : Within (20*8380417) xs) (back : Iter → Iter) :
    ∃ j t ys, lastLoop inv ⟨s,i⟩ back = ok (back ⟨t,j⟩) ∧
      t.val = s.val.take i ++ ys ∧ Within 8380416 ys ∧
      ys.map valQ = (xs.map valQ).map (normalize inv) := by
  induction xs generalizing i back with
  | nil =>
    refine ⟨i,s,[],?_,?_,by simp [Within],rfl⟩
    · cases inv <;> simp only [lastLoop,Bool.false_eq_true,↓reduceIte,ntt_loop,ntt_inverse_loop] <;>
        rw [loop.eq_1] <;> simp [ntt_loop.body,ntt_inverse_loop.body,next_none s i h]
    · simpa [h] using (List.take_append_drop i s.val).symm
  | cons x xs ih =>
    obtain ⟨y,hy,by',ey⟩ := normalize_lane inv x (hx x (by simp))
    let f := fun it : Iter => back {it with slice := it.slice.setAtNat i y}
    have ht : s.val.drop (i+1) = xs := by
      rw [← List.drop_drop,h];rfl
    obtain ⟨j,t,ys,he,et,bt,eo⟩ := ih (i+1) ht (fun u hu => hx u (by simp [hu])) f
    refine ⟨j,t.setAtNat i y,y::ys,?_,restore _ _ _ _ _ h t ys et,?_,?_⟩
    · have step : lastLoop inv ⟨s,i⟩ back = lastLoop inv ⟨s,i+1⟩ f := by
        cases inv <;> simp only [lastOp,lastLoop,Bool.false_eq_true,↓reduceIte] at hy ⊢
        · unfold ntt_loop
          rw [loop.eq_1]; simp [ntt_loop.body,next_some _ _ _ _ h,hy,f]
        · unfold ntt_inverse_loop
          rw [loop.eq_1]; simp [ntt_inverse_loop.body,next_some _ _ _ _ h,hy,f]
      rw [step];exact he
    · intro u hu
      rcases List.mem_cons.mp hu with rfl|hu
      · exact by'
      · exact bt u hu
    · rw [List.map_cons,List.map_cons,List.map_cons,ey,eo]

/-- The final mutable traversal and canonicalization, including the
inverse factor 256⁻¹ in the inverse direction. -/
theorem finish_ntt (inv : Bool) (a : Array I32 256#usize) (ha : Within (20*8380417) a.val) :
    ∃ out, (do
      let (iter,back) ← MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter a
      let it ← (if inv then ntt_inverse_loop iter id 16382#i32
        (I32.wrapping_mul 16382#i32 QINV_I32) 8380417#i32 else ntt_loop iter id)
      canonicalize (back it)) = ok out ∧
      (out.val.map (·.val)) = (a.val.map valQ).map (normalize inv) := by
  obtain ⟨j,t,ys,he,et,bt,eo⟩ := normalize_loop inv a.to_slice 0 a.val (by simp)
    ha id
  simp only [List.take_zero,List.nil_append] at et
  have el : t.val.length = (256#usize).val := by
    have := congrArg List.length eo
    simp only [List.length_map,a.property] at this; rw [et,this]
  have e : (Array.from_slice a t).val = ys := (Array.from_slice_val a t el).trans et
  obtain ⟨out,ho,er⟩ := canonicalize_refines (Array.from_slice a t) (by
    intro x hx;rw [e] at hx;obtain ⟨l,u⟩ := bt x hx;omega)
  refine ⟨out,?_,?_⟩
  · rw [MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,Sponge.bind_pair]
    exact DecodeStrict.bind_step he ho
  · rw [e] at er
    have eq := congrArg (List.map Int.toNat) er
    rw [← eo]
    simp only [List.map_map,Function.comp_def,Int.toNat_natCast] at eq
    exact eq

end MlRelease65.Transform
