import Release.SplitArray
import Release.MatVec

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Fips204
open ml_dsa.algebra module_lattice.algebra
namespace MlRelease87.Split
open DecodeStrict KeyMath
set_option maxHeartbeats 1500000
set_option maxRecDepth 5000

abbrev Pair := core.iter.adapters.zip.Zip Iter Iter
abbrev Joint := core.iter.adapters.zip.Zip Pair (core.iter.adapters.zip.Zip (List U32) (List U32))

def joint (a b : Slice U32) (i : Nat) (xs : List U32) : Joint :=
  ⟨⟨⟨a,i⟩,⟨b,i⟩⟩,⟨xs.map upper,xs.map lower⟩⟩

private theorem coeffs (a b : Slice U32) (i : Nat) (xs ys : List U32)
    (ha : a.val.drop i = xs) (hb : b.val.drop i = ys) (len : xs.length = ys.length)
    (f g : Joint → Iter) :
    ∃ u v : Iter, decompose_coefficients_inline_loop f g (joint a b i xs) =
      ok (f {joint a b i xs with fst := ⟨u,⟨b,i⟩⟩},g {joint a b i xs with fst := ⟨⟨a,i⟩,v⟩}) ∧
      u.slice.val = a.val.take i ++ xs.map lower ∧
      v.slice.val = b.val.take i ++ xs.map upper := by
  induction xs generalizing i ys f g with
  | nil =>
    have e : ys = [] := List.eq_nil_of_length_eq_zero len.symm
    cases e
    refine ⟨⟨a,i⟩,⟨b,i⟩,?_,?_,?_⟩
    · unfold decompose_coefficients_inline_loop
      rw [loop.eq_1]
      simp [decompose_coefficients_inline_loop.body,joint,
        core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next_1,next_none _ _ ha]
    · simpa [ha] using (List.take_append_drop i a.val).symm
    · simpa [hb] using (List.take_append_drop i b.val).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      let t := joint a b i (x::xs)
      let f' := fun z : Joint => f {t with fst := ⟨write z.fst.fst i (lower x),⟨b,i⟩⟩}
      let g' := fun z : Joint => g {t with fst := ⟨⟨a,i⟩,write z.fst.snd i (upper x)⟩}
      obtain ⟨u,v,e,eu,ev⟩ := ih (i+1) ys (by rw [← List.drop_drop,ha];rfl)
        (by rw [← List.drop_drop,hb];rfl) (by simpa using len) f' g'
      refine ⟨write u i (lower x),write v i (upper x),?_,
        restore _ _ _ _ _ ha _ _ eu,restore _ _ _ _ _ hb _ _ ev⟩
      have step : decompose_coefficients_inline_loop f g t =
          decompose_coefficients_inline_loop f' g' (joint a b (i+1) xs) := by
        unfold decompose_coefficients_inline_loop
        rw [loop.eq_1]
        simp [decompose_coefficients_inline_loop.body,t,joint,
          core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next_1,
          next_some _ _ _ _ ha,next_some _ _ _ _ hb,ElemBaseField.new,f',g',write]
      exact step.trans e

theorem polynomial (d x : Polynomial) :
    decompose_coefficients d x = ok (transform upper x,transform lower x) := by
  obtain ⟨u,v,e,eu,ev⟩ := coeffs x.to_slice d.to_slice 0 x.val d.val (by simp) (by simp)
    (by simp) (fun z => z.fst.fst) (fun z => z.fst.snd)
  simp only [List.take_zero,List.nil_append] at eu ev
  have lo : Array.from_slice x u.slice = transform lower x := by
    apply (Array.eq_iff _ _).mpr
    rw [Array.from_slice_val _ _ (by simp [eu]),eu,transform,Array.from_val]
  have hi : Array.from_slice d v.slice = transform upper x := by
    apply (Array.eq_iff _ _).mpr
    rw [Array.from_slice_val _ _ (by simp [ev]),ev,transform,Array.from_val]
  rw [decompose_coefficients,has_avx512,bind_ok,ite_eq_right (by decide),has_avx2,
    bind_ok,ite_eq_right (by decide),decompose_coefficients_inline,array,Sponge.bind_pair]
  simp only [lift,Array.to_slice_mut,core.slice.Slice.iter_mut,bind_ok,
    ml_dsa_gate_a.Aeneas.Std.Mono.iter_zip_mut,ZipRestore.run,singleRestore,
    ArrayU32256.Insts.CoreIterTraitsCollectIntoIterator.into_iter,
    core.iter.traits.iterator.Iterator.zip_into_iter.default,
    core.iter.traits.iterator.Iterator.zip_into_iter_1.default,
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsCollectIntoIterator.into_iter_1,
    transform,Array.from_val]
  apply bind_step e
  exact congrArg ok (Prod.ext hi lo : (Array.from_slice d v.slice,Array.from_slice x u.slice) = _)

abbrev PI := core.slice.iter.IterMut Polynomial
abbrev PZ := core.iter.adapters.zip.Zip PI PI

private theorem polys (a b : Slice Polynomial) (i : Nat) (xs ys : List Polynomial)
    (ha : a.val.drop i = xs) (hb : b.val.drop i = ys) (len : xs.length = ys.length)
    (f g : PZ → PI) :
    ∃ u v : PI, decompose_loop f g ⟨⟨a,i⟩,⟨b,i⟩⟩ =
      ok (f ⟨u,⟨b,i⟩⟩,g ⟨⟨a,i⟩,v⟩) ∧
      u.slice.val = a.val.take i ++ ys.map (transform upper) ∧
      v.slice.val = b.val.take i ++ ys.map (transform lower) := by
  induction xs generalizing i ys f g with
  | nil =>
    have e : ys = [] := List.eq_nil_of_length_eq_zero len.symm
    cases e
    refine ⟨⟨a,i⟩,⟨b,i⟩,?_,?_,?_⟩
    · unfold decompose_loop
      rw [loop.eq_1]
      simp [decompose_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next,
        next_none _ _ ha]
    · simpa [ha] using (List.take_append_drop i a.val).symm
    · simpa [hb] using (List.take_append_drop i b.val).symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at len
    | cons y ys =>
      let f' := fun z : PZ => f ⟨write z.fst i (transform upper y),⟨b,i⟩⟩
      let g' := fun z : PZ => g ⟨⟨a,i⟩,write z.snd i (transform lower y)⟩
      obtain ⟨u,v,e,eu,ev⟩ := ih (i+1) ys (by rw [← List.drop_drop,ha];rfl)
        (by rw [← List.drop_drop,hb];rfl) (by simpa using len) f' g'
      refine ⟨write u i (transform upper y),write v i (transform lower y),?_,
        restore _ _ _ _ _ ha _ _ eu,restore _ _ _ _ _ hb _ _ ev⟩
      have step : decompose_loop f g ⟨⟨a,i⟩,⟨b,i⟩⟩ =
          decompose_loop f' g' ⟨⟨a,i+1⟩,⟨b,i+1⟩⟩ := by
        unfold decompose_loop
        rw [loop.eq_1]
        simp [decompose_loop.body,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIterator.next,
          next_some _ _ _ _ ha,next_some _ _ _ _ hb,Mono.identity_mut,polynomial,f',g',write]
      exact step.trans e

def applyVec (f : U32 → U32) (v : Vec) : Vec :=
  Array.from (v.val.map (transform f)) (by simp)

theorem vector (d x : Vec) : decompose d x = ok (applyVec upper x,applyVec lower x) := by
  obtain ⟨u,v,e,eu,ev⟩ := polys d.to_slice x.to_slice 0 d.val x.val (by simp) (by simp)
    (by simp) (fun z => z.fst) (fun z => z.snd)
  simp only [List.take_zero,List.nil_append] at eu ev
  have hi : Array.from_slice d u.slice = applyVec upper x := by
    apply (Array.eq_iff _ _).mpr
    rw [Array.from_slice_val _ _ (by simp [eu]),eu,applyVec,Array.from_val]
  have lo : Array.from_slice x v.slice = applyVec lower x := by
    apply (Array.eq_iff _ _).mpr
    rw [Array.from_slice_val _ _ (by simp [ev]),ev,applyVec,Array.from_val]
  simp only [decompose,MutAArray.Insts.CoreIterTraitsCollectIntoIteratorMutATIterMut.into_iter,
    ml_dsa_gate_a.Aeneas.Std.Mono.iter_zip_mut,ZipRestore.run,singleRestore,bind_ok,
    core.iter.adapters.zip.Zip.Insts.CoreIterTraitsCollectIntoIterator.into_iter]
  apply bind_step e
  exact congrArg ok (Prod.ext hi lo : (Array.from_slice d u.slice,Array.from_slice x v.slice) = _)

private theorem view_map (f : U32 → U32) (g : Nat → Nat) (v : Vec)
    (hc : CanonicalVec v) (he : ∀ x : U32, x.val < 8380417 → (f x).val = g x.val) :
    vectorView (applyVec f v) = (vectorView v).map fun p => p.map g := by
  simp only [applyVec,vectorView,Array.from_val,List.map_toArray,List.map_map]
  apply congrArg List.toArray
  apply List.map_congr_left
  intro p hp
  simp only [Function.comp_def,residues,transform,Array.from_val,List.map_toArray,List.map_map]
  apply congrArg List.toArray
  apply List.map_congr_left
  exact fun x hx => he x (hc p hp x hx)

private theorem bound_map (f : U32 → U32) (v : Vec) (n : Nat)
    (hc : CanonicalVec v) (he : ∀ x : U32, x.val < 8380417 → (f x).val < n) :
    ∀ p ∈ (applyVec f v).val, ∀ x ∈ p.val, x.val < n := by
  simp only [applyVec,transform,Array.from_val,List.forall_mem_map]
  exact fun p hp x hx => he x (hc p hp x hx)

def lowView (v : _root_.Array Spec.Ntt.Poly) :=
  (lowBitsVec mlDsa87 v).map fun p => p.map intToModQ

theorem decompose_refines (d x : Vec) (hx : CanonicalVec x) :
    ∃ hi lo, decompose d x = ok (hi,lo) ∧
      (∀ p ∈ hi.val, ∀ z ∈ p.val, z.val < 16) ∧ CanonicalVec lo ∧
      vectorView hi = highBitsVec mlDsa87 (vectorView x) ∧
      vectorView lo = lowView (vectorView x) := by
  refine ⟨_,_,vector d x,bound_map upper x 16 hx (fun z h => (lane z h).1),
    bound_map lower x 8380417 hx (fun z h => (lane z h).2.1),?_,?_⟩
  · exact view_map _ _ _ hx (fun z h => (lane z h).2.2.1)
  · simp only [lowView,lowBitsVec,_root_.Array.map_map,Function.comp_def]
    exact view_map _ (fun n => intToModQ (Spec.Rounding.lowBits n mlDsa87.gamma2)) _ hx
      (fun z h => (lane z h).2.2.2)

end MlRelease87.Split
