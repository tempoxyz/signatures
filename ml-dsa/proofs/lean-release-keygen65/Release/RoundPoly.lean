import Release.RoundLane

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.algebra module_lattice.algebra
open power2round_array_inline.closure.Insts.CoreOpsFunctionFnMutTupleU32
namespace MlRelease.Power
open Wire DecodeStrict Wide
set_option maxHeartbeats 750000
set_option maxRecDepth 4000

theorem next_some (s : Slice U32) (i : Nat) (xs : List U32) (x : U32)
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

theorem next_none (s : Slice U32) (i : Nat) (h : s.val.drop i = []) :
    core.slice.iter.IteratorIterMut.next ⟨s,i⟩ = ok (none,⟨s,i⟩,fun it _ => it) := by
  have hi : ¬ i < s.len.val := by
    have := congrArg List.length h
    simp only [List.length_drop,List.length_nil] at this; simp [Slice.len]; omega
  exact dite_eq_right hi

theorem restore (s : Slice U32) (i : Nat) (xs : List U32) (x y : U32)
    (h : s.val.drop i = x :: xs) (t : Slice U32) (ys : List U32)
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

private theorem mask_map (a : Block U32) :
    core.array.Array.map (Mono.fn_mut call_mut) a () = ok (masks a) := by
  have h := core.array.Array.map.spec (Mono.fn_mut call_mut) a ()
    (fun _ _ => True) (fun i v => (masks a).val[i]? = some v) trivial (by
      intro i hi g _
      cases g
      simp only [Mono.fn_mut,call_mut,core.num.U32.cast_signed,core.num.I32.cast_unsigned,
        lift,bind_ok,WP.spec_ok]
      constructor
      · rw [List.getElem?_eq_getElem (by simp;exact hi)]
        simp only [masks,Array.from_val,List.getElem_map]; rfl
      · trivial)
  obtain ⟨b,hb,eb⟩ := Sponge.success h
  have e : masks a = b := by
    apply (Array.eq_iff _ _).mpr
    apply List.ext_getElem (by simp)
    intro i hi hj
    exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans (eb i hj))
  exact hb.trans (congrArg ok e.symm)

abbrev Iter := core.slice.iter.IterMut U32
abbrev Zip := core.iter.adapters.zip.Zip Iter (List U32)
def write (it : Iter) (i : Nat) (x : U32) : Iter := {it with slice := it.slice.setAtNat i x}

private theorem adjust_loop (s : Slice U32) (i : Nat) (xs : List U32)
    (h : s.val.drop i = xs) (back : Zip → Iter) :
    ∃ it f t, power2round_array_inline_loop1 back ⟨⟨s,i⟩,xs.map signMask⟩ = ok (it,f) ∧
      f it = back ⟨t,xs.map signMask⟩ ∧ t.slice.val = s.val.take i ++ xs.map correct := by
  induction xs generalizing i back with
  | nil =>
    refine ⟨⟨⟨s,i⟩,[]⟩,fun z => back ⟨z.fst,[]⟩,⟨s,i⟩,?_,rfl,?_⟩
    · unfold power2round_array_inline_loop1
      rw [loop.eq_1]
      simp [power2round_array_inline_loop1.body,
        core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next_2,next_none _ _ h]
    · simpa [h] using (List.take_append_drop i s.val).symm
  | cons x xs ih =>
    let f := fun z : Zip => back ⟨write z.fst i (correct x), (x::xs).map signMask⟩
    obtain ⟨it,g,t,he,eg,et⟩ := ih (i+1) (by rw [← List.drop_drop,h];rfl) f
    refine ⟨it,g,write t i (correct x),?_,eg,restore _ _ _ _ _ h _ _ et⟩
    have step : power2round_array_inline_loop1 back ⟨⟨s,i⟩,(x::xs).map signMask⟩ =
        power2round_array_inline_loop1 f ⟨⟨s,i+1⟩,xs.map signMask⟩ := by
      unfold power2round_array_inline_loop1
      rw [loop.eq_1]
      simp [power2round_array_inline_loop1.body,
        core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next_2,next_some _ _ _ _ h,
        lift,BaseField.Insts.Module_latticeAlgebraField.Q,correct,f,write]
    exact step.trans he

theorem poly (x : Polynomial) :
    Polynomial.Insts.Ml_dsaAlgebraAlgebraExt.power2round x =
      ok (transform high x,transform correct (transform low x)) := by
  let a := transform low x
  obtain ⟨it,f,t,he,ef,et⟩ := adjust_loop a.to_slice 0 a.val (by simp) (fun z => z.fst)
  simp only [List.take_zero,List.nil_append] at et
  have e : Array.from_slice a t.slice = transform correct a := by
    apply (Array.eq_iff _ _).mpr
    rw [Array.from_slice_val _ _ (by simp [et]),et,transform,Array.from_val]
  have h : power2round_array_inline x = ok (transform high x,transform correct a) := by
    rw [power2round_array_inline,Mono.range_into_iter,bind_ok,round_loop,Sponge.bind_pair,mask_map,bind_ok]
    simp only [Mono.identity_mut,bind_ok,lift,Array.to_slice_mut,core.slice.Slice.iter_mut,
      core.iter.traits.iterator.Iterator.zip_into_iter_1.default]
    have em : (masks a).val = a.val.map signMask := Array.from_val _ _
    rw [← em] at he
    apply bind_step he
    change ok (transform high x,Array.from_slice a (f it).slice) = _
    rw [ef];exact congrArg (fun b => ok (transform high x,b)) e
  rw [Polynomial.Insts.Ml_dsaAlgebraAlgebraExt.power2round,Mono.identity,bind_ok,
    power2round_array,has_avx512,bind_ok,ite_eq_right (by decide),has_avx2,bind_ok,
    ite_eq_right (by decide),h,Sponge.bind_pair,elem_map,bind_ok]
  simp [Mono.into,Mono.MonoFrom.fromVal,elem_map,a]

end MlRelease.Power
