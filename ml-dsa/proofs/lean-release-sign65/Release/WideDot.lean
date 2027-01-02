import Release.WideReduce

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Ntt
open ml_dsa.ntt.kernel.wide module_lattice.algebra
namespace MlRelease65.Wide
open Wire DecodeStrict
set_option maxHeartbeats 420000
set_option maxRecDepth 4000

abbrev Row := Slice NttPolynomial
def view (a : Row) := (a.val.map residues).toArray

def dot (a b : Row) (n : Nat) : Poly :=
  (List.range n).foldl (fun acc j =>
    polyAdd acc (multiplyNTTs (view a)[j]! (view b)[j]!)) zeroPoly

private theorem size_dot (a b : Row) (i : Nat) : (dot a b i).size = 256 := by
  cases i with
  | zero => simp [dot, zeroPoly, Spec.Ntt.n]
  | succ i => simp [dot, List.range_succ, polyAdd, Spec.Ntt.n]

theorem residue_at (x : NttPolynomial) (j : Nat) (hj : j < 256) :
    (residues x)[j]! = (get x j hj).val := by
  rw [getElem!_pos _ _ (by simp [residues,hj])]
  simp only [residues,List.getElem_toArray,List.getElem_map,get]

private theorem product_at (x y : NttPolynomial) (j : Nat) (hj : j < 256) :
    (multiplyNTTs (residues x) (residues y))[j]! =
      (get x j hj).val * (get y j hj).val % q := by
  rw [multiplyNTTs,getElem!_pos _ _ (by rw [_root_.Array.size_ofFn]; exact hj),
    _root_.Array.getElem_ofFn,residue_at _ j hj,residue_at _ j hj]; rfl

private theorem dot_succ (a b : Row) (i : Nat) (ha : i < a.val.length) (hb : i < b.val.length)
    (j : Nat) (hj : j < 256) :
    (dot a b (i+1))[j]! = ((dot a b i)[j]! +
       (get a.val[i] j hj).val * (get b.val[i] j hj).val % q) % q := by
  have ea : (view a)[i]! = residues a.val[i] := by
    rw [getElem!_pos _ _ (by simp [view,ha])]; simp [view]
  have eb : (view b)[i]! = residues b.val[i] := by
    rw [getElem!_pos _ _ (by simp [view,hb])]; simp [view]
  have e : dot a b (i+1) = polyAdd (dot a b i)
      (multiplyNTTs (view a)[i]! (view b)[i]!) := by
    rw [dot,List.range_succ,List.foldl_append]; rfl
  rw [e,ea,eb,polyAdd,getElem!_pos _ _ (by rw [_root_.Array.size_ofFn]; exact hj),
    _root_.Array.getElem_ofFn,
    product_at _ _ j hj]; rfl

private theorem product_bound (a b : NttPolynomial) (ha : canonicalPoly a) (hb : canonicalPoly b)
    (j : Nat) (hj : j < 256) : (get a j hj).val * (get b j hj).val ≤ 8380417^2 := by
  rw [sq]
  exact Nat.mul_le_mul (Nat.le_of_lt (ha _ (List.getElem_mem _)))
    (Nat.le_of_lt (hb _ (List.getElem_mem _)))

private def sumsOk (a b : Row) (i : Nat) (s : Block U64) :=
  ∀ j hj, (get s j hj).val ≤ i * 8380417^2 ∧
    (get s j hj).val % q = (dot a b i)[j]!

private theorem accumulate (a b : Row) (width : Nat) (hw : width ≤ 5)
    (la : a.val.length = width) (lb : b.val.length = width)
    (ha : ∀ x ∈ a.val, canonicalPoly x) (hb : ∀ y ∈ b.val, canonicalPoly y)
    (rem i : Nat) (hi : i + rem = width) (s : Block U64) (hs : sumsOk a b i s) :
    ∃ t, dot_minus_loop0 s ⟨a,i⟩ ⟨b,i⟩ = ok t ∧ sumsOk a b width t := by
  induction rem generalizing i s with
  | zero =>
    have ei : i = width := by omega
    have h := iter_nil a i (List.drop_eq_nil_of_le (by omega))
    have hz : Mono.zip_next (⟨⟨a,i⟩,⟨b,i⟩⟩ : Rows) = ok (none,⟨⟨a,i⟩,⟨b,i⟩⟩) := by
      unfold Mono.zip_next core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      dsimp only
      erw [h,bind_ok]; rfl
    refine ⟨s,?_,ei ▸ hs⟩
    unfold dot_minus_loop0
    rw [loop.eq_1]; simp [dot_minus_loop0.body,hz]
  | succ n ih =>
    have ia : i < a.val.length := by omega
    have ib : i < b.val.length := by omega
    obtain ⟨ea,_⟩ := iter_cons a i _ _ (List.drop_eq_getElem_cons ia)
    obtain ⟨eb,_⟩ := iter_cons b i _ _ (List.drop_eq_getElem_cons ib)
    let z : Rows := ⟨⟨a,i+1⟩,⟨b,i+1⟩⟩
    have hz : Mono.zip_next (⟨⟨a,i⟩,⟨b,i⟩⟩ : Rows) = ok (some (a.val[i], b.val[i]),z) := by
      unfold Mono.zip_next core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
      dsimp only
      erw [ea,Sponge.bind_pair]
      dsimp only
      erw [eb,bind_ok]; rfl
    have bound := product_bound _ _ (ha _ (List.getElem_mem ia)) (hb _ (List.getElem_mem ib))
    obtain ⟨t,ht,et⟩ := accumulate_refines a.val[i] b.val[i] z s (by
      intro j hj
      have := bound j hj
      have := (hs j hj).1
      unfold get at *; omega)
    have inv : sumsOk a b (i+1) t := by
      intro j hj
      obtain ⟨up,eq⟩ := hs j hj
      have e : (get t j hj).val = (get s j hj).val +
        (get a.val[i] j hj).val * (get b.val[i] j hj).val := et j hj
      have := bound j hj
      refine ⟨by omega, ?_⟩
      rw [e, Nat.add_mod, eq, dot_succ a b i ia ib j hj]
    obtain ⟨u,hu,eu⟩ := ih (i+1) (by omega) t inv
    have step : dot_minus_loop0.body s ⟨a,i⟩ ⟨b,i⟩ = ok (.cont (t,z.fst,z.snd)) := by
      rw [dot_minus_loop0.body, hz, Sponge.bind_pair]
      simp [Mono.range_into_iter,ht]
    refine ⟨u,?_,eu⟩
    unfold dot_minus_loop0 at hu ⊢
    rw [loop.eq_1]; dsimp only; rw [step,bind_ok]; exact hu

theorem elem_map (a : Block U32) :
    core.array.Array.map (BuiltinFnMut _ _) a ElemBaseField.new = ok a := by
  have h := core.array.Array.map.spec (BuiltinFnMut _ _) a ElemBaseField.new
    (fun _ g => g = ElemBaseField.new) (fun i v => a.val[i]? = some v) rfl (by
      intro i hi g e
      subst g
      simp only [BuiltinFnMut, ElemBaseField.new, bind_ok, WP.spec_ok]
      exact ⟨List.getElem?_eq_getElem (by rw [a.property]; exact hi),rfl⟩)
  obtain ⟨b,hb,eb⟩ := Sponge.success h
  have e : a = b := by
    apply (Array.eq_iff _ _).mpr
    apply List.ext_getElem (by simp)
    intro i hi hj
    exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans (eb i hj))
  exact hb.trans (congrArg ok e.symm)

private theorem init (a b : Row) : sumsOk a b 0 (Array.repeat 256#usize 0#u64) := by
  intro j hj
  have e : (dot a b 0)[j]! = 0 := by
    change zeroPoly[j]! = 0
    rw [zeroPoly,getElem!_pos _ _ (by rw [_root_.Array.size_replicate]; exact hj),
      _root_.Array.getElem_replicate]
  simp only [get,Array.repeat_val,List.getElem_replicate,show (0#u64).val = 0 by rfl,e]
  decide

private theorem by_coeff (a b : Poly) (ha : a.size = 256) (hb : b.size = 256)
    (he : ∀ j, j < 256 → a[j]! = b[j]!) : a = b := by
  apply _root_.Array.ext (ha.trans hb.symm)
  intro i hi hj
  exact (getElem!_pos a i hi).symm.trans ((he i (by omega)).trans (getElem!_pos b i hj))

/-- Both signing products start from zero and subtract no product. -/
theorem dot_refines (a b : Row) (width : Nat) (hw : width ≤ 5)
    (la : a.val.length = width) (lb : b.val.length = width)
    (ha : ∀ x ∈ a.val, canonicalPoly x) (hb : ∀ y ∈ b.val, canonicalPoly y) :
    ∃ out, dot_minus a b none = ok out ∧ canonicalPoly out ∧
      residues out = dot a b width := by
  obtain ⟨s,hs,es⟩ := accumulate a b width hw la lb ha hb width 0 (Nat.zero_add width) _ (init a b)
  obtain ⟨out,ho,eo⟩ := reduce_refines s (by
    intro j hj
    have := (es j hj).1
    omega)
  refine ⟨out,?_,?_,?_⟩
  · unfold dot_minus ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q
    simp only [lift,bind_ok,core.option.Option.is_some,Option.isSome_none,Bool.false_eq_true,↓reduceIte,
      core.slice.Slice.iter,Mono.iter_zip_slice,Mono.iter_zip,Mono.identity]
    apply bind_step hs
    apply bind_step ho
    apply bind_step (elem_map out)
    simp [Mono.into,Mono.MonoFrom.fromVal,
      NttPolynomialBaseFieldUInt_19UInt_20UInt_17UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.new]
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    have h : j < 256 := by simpa using hj
    exact (eo j h).symm ▸ Nat.mod_lt _ (by decide : 0 < q)
  · apply by_coeff _ _ (by simp [residues]) (size_dot a b width)
    intro j h
    rw [residue_at out j h,eo]
    exact (es j h).2

end MlRelease65.Wide
