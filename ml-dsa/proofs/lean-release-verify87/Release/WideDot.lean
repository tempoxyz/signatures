import Release.WideReduce

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Ntt
open ml_dsa.ntt.kernel.wide module_lattice.algebra
namespace MlRelease.Wide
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

private theorem residue_at (x : NttPolynomial) (j : Nat) (hj : j < 256) :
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
  ∀ j hj, 8380417^2 ≤ (get s j hj).val ∧ (get s j hj).val ≤ (i+1) * 8380417^2 ∧
    (get s j hj).val % q = (dot a b i)[j]!

private theorem accumulate (a b : Row) (la : a.val.length = 7) (lb : b.val.length = 7)
    (ha : ∀ x ∈ a.val, canonicalPoly x) (hb : ∀ y ∈ b.val, canonicalPoly y)
    (rem i : Nat) (hi : i + rem = 7) (s : Block U64) (hs : sumsOk a b i s) :
    ∃ t, dot_minus_loop0 s ⟨a,i⟩ ⟨b,i⟩ = ok t ∧ sumsOk a b 7 t := by
  induction rem generalizing i s with
  | zero =>
    have ei : i = 7 := by omega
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
      have := (hs j hj).2.1
      unfold get at *; omega)
    have inv : sumsOk a b (i+1) t := by
      intro j hj
      obtain ⟨lo,up,eq⟩ := hs j hj
      have e : (get t j hj).val = (get s j hj).val +
        (get a.val[i] j hj).val * (get b.val[i] j hj).val := et j hj
      have := bound j hj
      refine ⟨by omega, by omega, ?_⟩
      rw [e, Nat.add_mod, eq, dot_succ a b i ia ib j hj]
    obtain ⟨u,hu,eu⟩ := ih (i+1) (by omega) t inv
    have step : dot_minus_loop0.body s ⟨a,i⟩ ⟨b,i⟩ = ok (.cont (t,z.fst,z.snd)) := by
      rw [dot_minus_loop0.body, hz, Sponge.bind_pair]
      simp [Mono.range_into_iter,ht]
    refine ⟨u,?_,eu⟩
    unfold dot_minus_loop0 at hu ⊢
    rw [loop.eq_1]; dsimp only; rw [step,bind_ok]; exact hu

private theorem subtract (c d : NttPolynomial) (hc : canonicalPoly c) (hd : canonicalPoly d)
    (s : Block U64) (hs : ∀ j hj, 8380417^2 ≤ (get s j hj).val) :
    ∃ t, dot_minus_loop1 ⟨0#usize,256#usize⟩ c d s = ok t ∧
      ∀ j hj, (get t j hj).val = (get s j hj).val - (get c j hj).val * (get d j hj).val := by
  apply walk s (fun i a => dot_minus_loop1 ⟨i,256#usize⟩ c d a)
    (fun j hj v => v.val = (get s j hj).val - (get c j hj).val * (get d j hj).val)
  · intro i ei a
    unfold dot_minus_loop1
    rw [loop.eq_1]; simp [dot_minus_loop1.body,range_next_ge i 256#usize (by simp [ei])]
  · intro i k hi a hn e
    let x := core.convert.num.FromU64U32.from (get c i.val hi)
    let y := core.convert.num.FromU64U32.from (get d i.val hi)
    let v := (get a i.val hi).wrapping_sub (x.wrapping_mul y)
    have step : dot_minus_loop1.body ⟨i,256#usize⟩ c d a =
        ok (.cont (⟨k,256#usize⟩,c,d,a.set i v)) := by
      rw [dot_minus_loop1.body,hn,Sponge.bind_pair]
      simp [ha_index_ok c i hi,ha_index_ok d i hi,array_index_ok a i hi,
        array_index_mut_ok a i hi,lift,v,x,y,get]
    refine ⟨v,?_,?_⟩
    · unfold dot_minus_loop1
      rw [loop.eq_1]; dsimp only; rw [step,bind_ok]
    · have h := product_bound c d hc hd i.val hi
      have hv : (x.wrapping_mul y).val = (get c i.val hi).val * (get d i.val hi).val := by
        unfold x y
        rw [U64.wrapping_mul_val_eq,core.convert.num.FromU64U32.from_val_eq,
          core.convert.num.FromU64U32.from_val_eq,UScalar.size_def,
          Nat.mod_eq_of_lt (lt_of_le_of_lt h (by decide))]
      unfold v
      rw [e]
      erw [wrapping_sub_val (get s i.val hi) (x.wrapping_mul y) (by rw [hv]; exact h.trans (hs _ _)),hv]

private theorem elem_map (a : Block U32) :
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

private theorem sub_mod (x y : Nat) (h : y ≤ x) :
    (x - y) % q = subModQ (x % q) (y % q) := by
  unfold subModQ
  rw [Nat.mod_mod,Nat.mod_mod]
  have e : x-y + 8380417*(y/8380417+1) =
      x%8380417+8380417-y%8380417 + 8380417*(x/8380417) := by omega
  have t := congrArg (· % 8380417) e
  simp only [Nat.add_mul_mod_self_left] at t
  exact t

private def offset := U64.wrapping_mul (core.convert.num.FromU64U32.from 8380417#u32)
    (core.convert.num.FromU64U32.from 8380417#u32)

private theorem init (a b : Row) : sumsOk a b 0 (Array.repeat 256#usize offset) := by
  intro j hj
  have e : (dot a b 0)[j]! = 0 := by
    change zeroPoly[j]! = 0
    rw [zeroPoly,getElem!_pos _ _ (by rw [_root_.Array.size_replicate]; exact hj),
      _root_.Array.getElem_replicate]
  simp only [get,Array.repeat_val,List.getElem_replicate,show offset.val = 8380417^2 by rfl,e]
  decide

/-- Algorithm 8 row arithmetic in the NTT domain. The initial q² offset
covers the entire product being subtracted, and seven columns keep each
accumulator below the 50-bit limit of the extracted reduction. -/
theorem dot_minus_refines (a b : Row) (c d : NttPolynomial)
    (la : a.val.length = Spec.Fips204.mlDsa87.l) (lb : b.val.length = Spec.Fips204.mlDsa87.l)
    (ha : ∀ x ∈ a.val, canonicalPoly x) (hb : ∀ y ∈ b.val, canonicalPoly y)
    (hc : canonicalPoly c) (hd : canonicalPoly d) :
    ∃ out, dot_minus a b (some (c,d)) = ok out ∧ canonicalPoly out ∧
      residues out = polySub (dot a b Spec.Fips204.mlDsa87.l)
        (multiplyNTTs (residues c) (residues d)) := by
  obtain ⟨s,hs,es⟩ := accumulate a b la lb ha hb 7 0 rfl _ (init a b)
  obtain ⟨t,ht,et⟩ := subtract c d hc hd s (fun j hj => (es j hj).1)
  obtain ⟨out,ho,eo⟩ := reduce_refines t (by
    intro j hj
    rw [et]
    have := (es j hj).2.1
    omega)
  refine ⟨out,?_,?_,?_⟩
  · unfold dot_minus ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q
    simp only [lift,bind_ok,core.option.Option.is_some,Option.isSome_some,↓reduceIte,
      core.slice.Slice.iter,Mono.iter_zip_slice,Mono.iter_zip,Mono.identity,Mono.range_into_iter]
    apply bind_step hs
    apply bind_step ht
    apply bind_step ho
    apply bind_step (elem_map out)
    simp [Mono.into,Mono.MonoFrom.fromVal,
      NttPolynomialBaseFieldUInt_26UInt_27UInt_28UInt_23UInt_24UInt_25UInt_22UInt_10UInt_11UTermB1B0B0B0B0B0B0B0B0.new]
  · intro x hx
    obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hx
    have h : j < 256 := by simpa using hj
    exact (eo j h).symm ▸ Nat.mod_lt _ (by decide : 0 < q)
  · apply _root_.Array.ext
    · simp [residues,polySub,Spec.Ntt.n]
    intro j hj _
    have h : j < 256 := by simpa [residues] using hj
    have bound := product_bound c d hc hd j h
    simp only [polySub,_root_.Array.getElem_ofFn,product_at c d j h]
    rw [← getElem!_pos (residues out) j hj,residue_at out j h]
    rw [show Spec.Fips204.mlDsa87.l = 7 by rfl]
    rw [eo,et,sub_mod _ _ (bound.trans (es j h).1),(es j h).2.2]

end MlRelease.Wide
