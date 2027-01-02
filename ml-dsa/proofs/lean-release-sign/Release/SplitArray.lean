import Release.Split
import Release.WideReduce

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open ml_dsa.algebra module_lattice.algebra module_lattice.montgomery
namespace MlRelease.Split
open Wire DecodeStrict Wide
set_option maxHeartbeats 1000000
set_option maxRecDepth 5000

def transform (f : U32 → U32) (a : Block U32) : Block U32 :=
  Array.from (a.val.map f) (by simp)

theorem next_some {α : Type} (s : Slice α) (i : Nat) (xs : List α) (x : α)
    (h : s.val.drop i = x :: xs) :
    core.slice.iter.IteratorIterMut.next ⟨s,i⟩ =
      ok (some x,⟨s,i+1⟩,fun it v => match v with
        | none => it | some y => {it with slice := it.slice.setAtNat i y}) := by
  have hi : i < s.val.length := by
    have := congrArg List.length h; simp only [List.length_drop,List.length_cons] at this;omega
  rw [List.drop_eq_getElem_cons hi,List.cons.injEq] at h
  rw [← h.1,core.slice.iter.IteratorIterMut.next,dite_eq_left (by simpa [Slice.len] using hi)]
  dsimp only; congr 3

theorem next_none {α : Type} (s : Slice α) (i : Nat) (h : s.val.drop i = []) :
    core.slice.iter.IteratorIterMut.next ⟨s,i⟩ = ok (none,⟨s,i⟩,fun it _ => it) := by
  have hi : ¬ i < s.len.val := by
    have := congrArg List.length h
    simp only [List.length_drop,List.length_nil] at this; simp [Slice.len]; omega
  exact dite_eq_right hi

theorem restore {α : Type} (s : Slice α) (i : Nat) (xs : List α) (x y : α)
    (h : s.val.drop i = x :: xs) (t : Slice α) (ys : List α)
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

abbrev Iter := core.slice.iter.IterMut U32
abbrev Zip := core.iter.adapters.zip.Zip Iter (List U32)
def write {α : Type} (it : core.slice.iter.IterMut α) (i : Nat) (x : α) :=
  {it with slice := it.slice.setAtNat i x}

private theorem wrap_loop (s : Slice U32) (i : Nat) (xs : List U32)
    (h : s.val.drop i = xs) (back : Zip → Iter) :
    ∃ t : Iter, high_bits_array_inline_loop0 back ⟨⟨s,i⟩,xs.map wrapMask⟩ =
      ok (back ⟨t,xs.map wrapMask⟩) ∧ t.slice.val = s.val.take i ++ xs.map wrap := by
  induction xs generalizing i back with
  | nil =>
    refine ⟨⟨s,i⟩,?_,?_⟩
    · unfold high_bits_array_inline_loop0
      rw [loop.eq_1]
      simp [high_bits_array_inline_loop0.body,
        core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next_5,next_none _ _ h]
    · simpa [h] using (List.take_append_drop i s.val).symm
  | cons x xs ih =>
    let f := fun z : Zip => back ⟨write z.fst i (wrap x), (x::xs).map wrapMask⟩
    obtain ⟨t,he,et⟩ := ih (i+1) (by rw [← List.drop_drop,h];rfl) f
    refine ⟨write t i (wrap x),?_,restore _ _ _ _ _ h _ _ et⟩
    have step : high_bits_array_inline_loop0 back ⟨⟨s,i⟩,(x::xs).map wrapMask⟩ =
        high_bits_array_inline_loop0 f ⟨⟨s,i+1⟩,xs.map wrapMask⟩ := by
      unfold high_bits_array_inline_loop0
      rw [loop.eq_1]
      simp [high_bits_array_inline_loop0.body,
        core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next_5,next_some _ _ _ _ h,
        lift,wrap,f,write]
    exact step.trans he

private theorem correct_loop (s : Slice U32) (i : Nat) (xs : List U32)
    (h : s.val.drop i = xs) (back : Zip → Iter) :
    ∃ t : Iter, decompose_array_inline_loop back ⟨⟨s,i⟩,xs.map signMask⟩ =
      ok (back ⟨t,xs.map signMask⟩) ∧ t.slice.val = s.val.take i ++ xs.map correct := by
  induction xs generalizing i back with
  | nil =>
    refine ⟨⟨s,i⟩,?_,?_⟩
    · unfold decompose_array_inline_loop
      rw [loop.eq_1]
      simp [decompose_array_inline_loop.body,
        core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next_5,next_none _ _ h]
    · simpa [h] using (List.take_append_drop i s.val).symm
  | cons x xs ih =>
    let f := fun z : Zip => back ⟨write z.fst i (correct x), (x::xs).map signMask⟩
    obtain ⟨t,he,et⟩ := ih (i+1) (by rw [← List.drop_drop,h];rfl) f
    refine ⟨write t i (correct x),?_,restore _ _ _ _ _ h _ _ et⟩
    have step : decompose_array_inline_loop back ⟨⟨s,i⟩,(x::xs).map signMask⟩ =
        decompose_array_inline_loop f ⟨⟨s,i+1⟩,xs.map signMask⟩ := by
      unfold decompose_array_inline_loop
      rw [loop.eq_1]
      simp [decompose_array_inline_loop.body,
        core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next_5,next_some _ _ _ _ h,
        lift,BaseField.Insts.Module_latticeAlgebraField.Q,correct,f,write]
    exact step.trans he

private theorem high_array (x : Polynomial) : high_bits_array_inline x = ok (transform upper x) := by
  let a := transform quotientWord x
  have qa : Mono.array_from_fn_mut 256#usize
      high_bits_array_inline.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut x = ok a := by
    apply tabulate
    intro i hi
    simp only [high_bits_array_inline.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut,
      array_index_ok x i hi,lift,bind_ok,typenum.uint.UInt_71.Insts.TypenumMarker_traitsUnsigned.U32,
      TWO_GAMMA2_44,↓reduceIte,wrapping_mul_u32,USE_SOFT_MUL,Bool.false_eq_true,
      a,transform,Array.from_val,List.getElem_map];rfl
  have wa : Mono.array_from_fn_mut 256#usize
      high_bits_array_inline.closure_1.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut a =
        ok (transform wrapMask a) := by
    apply tabulate
    intro i hi
    simp only [high_bits_array_inline.closure_1.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut,
      array_index_ok a i hi,lift,bind_ok,core.num.U32.cast_signed,core.num.I32.cast_unsigned,
      transform,Array.from_val,List.getElem_map];rfl
  obtain ⟨t,he,et⟩ := wrap_loop a.to_slice 0 a.val (by simp) (fun z => z.fst)
  simp only [List.take_zero,List.nil_append] at et
  have e : Array.from_slice a t.slice = transform upper x := by
    apply (Array.eq_iff _ _).mpr
    rw [Array.from_slice_val _ _ (by simp [et]),et]
    simp only [a,transform,Array.from_val,List.map_map];rfl
  rw [high_bits_array_inline,qa,bind_ok,
    typenum.uint.UInt_71.Insts.TypenumMarker_traitsUnsigned.U32,TWO_GAMMA2_44,
    ite_eq_left rfl,wa,bind_ok]
  simp only [Mono.identity_mut,bind_ok,lift,Array.to_slice_mut,core.slice.Slice.iter_mut,
    core.iter.traits.iterator.Iterator.zip_into_iter_4.default]
  rw [← show (transform wrapMask a).val = a.val.map wrapMask from Array.from_val _ _] at he
  apply bind_step he;exact congrArg ok e

theorem array (x : Polynomial) :
    decompose_array_inline x = ok (transform upper x,transform lower x) := by
  let a := transform lowerRaw x
  have ca : Mono.array_from_fn_mut 256#usize
      decompose_array_inline.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut (x,transform upper x) =
        ok a := by
    apply tabulate
    intro i hi
    unfold decompose_array_inline.closure.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut
    apply bind_step (array_index_ok x i hi)
    apply bind_step (array_index_ok (transform upper x) i hi)
    simp only [lift,bind_ok,typenum.uint.UInt_71.Insts.TypenumMarker_traitsUnsigned.U32,
      wrapping_mul_u32,USE_SOFT_MUL,Bool.false_eq_true,↓reduceIte,
      a,transform,Array.from_val,List.getElem_map];rfl
  have wa : Mono.array_from_fn_mut 256#usize
      decompose_array_inline.closure_1.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut a =
        ok (transform signMask a) := by
    apply tabulate
    intro i hi
    simp only [decompose_array_inline.closure_1.Insts.CoreOpsFunctionFnMutTupleUsize.call_mut,
      array_index_ok a i hi,lift,bind_ok,core.num.U32.cast_signed,core.num.I32.cast_unsigned,
      transform,Array.from_val,List.getElem_map];rfl
  obtain ⟨t,he,et⟩ := correct_loop a.to_slice 0 a.val (by simp) (fun z => z.fst)
  simp only [List.take_zero,List.nil_append] at et
  have e : Array.from_slice a t.slice = transform lower x := by
    apply (Array.eq_iff _ _).mpr
    rw [Array.from_slice_val _ _ (by simp [et]),et]
    simp only [a,transform,Array.from_val,List.map_map];rfl
  rw [decompose_array_inline,high_array,bind_ok,ca,bind_ok,wa,bind_ok]
  simp only [Mono.identity_mut,bind_ok,lift,Array.to_slice_mut,core.slice.Slice.iter_mut,
    core.iter.traits.iterator.Iterator.zip_into_iter_4.default]
  rw [← show (transform signMask a).val = a.val.map signMask from Array.from_val _ _] at he
  apply bind_step he;exact congrArg (fun y => ok (transform upper x,y)) e

end MlRelease.Split
