import MlReleaseAvx2.Load
import MlReleaseAvx2.Reduce
import Release.WideDot

open Aeneas Aeneas.Std Result ml_dsa_gate_a Spec.Ntt
open module_lattice.algebra module_lattice.simd.avx2 ml_dsa.ntt.kernel.avx2

namespace MlReleaseAvx2.Row
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096

abbrev Polys := Slice NttPolynomial
abbrev Iter := core.iter.adapters.zip.Zip (core.slice.iter.Iter NttPolynomial)
  (core.slice.iter.Iter NttPolynomial)

def canonicalPoly (a : NttPolynomial) : Prop := ∀ j, j < 256 → (coeff a j).val < q
open MlRelease (residues)
open MlRelease.Wide (dot view)

private theorem residue_at (x : NttPolynomial) (j : Nat) (hj : j < 256) :
    (residues x)[j]! = (coeff x j).val := by
  rw [getElem!_pos _ _ (by simp [residues,hj]), coeff, getElem!_pos _ _ (by simp;omega)]
  simp only [residues,List.getElem_toArray,List.getElem_map]

private theorem product_at (x y : NttPolynomial) (j : Nat) (hj : j < 256) :
    (multiplyNTTs (residues x) (residues y))[j]! =
      (coeff x j).val * (coeff y j).val % q := by
  rw [multiplyNTTs,getElem!_pos _ _ (by rw [_root_.Array.size_ofFn]; exact hj),
    _root_.Array.getElem_ofFn,residue_at _ j hj,residue_at _ j hj]; rfl

private theorem dot_succ (a b : Polys) (i : Nat) (ha : i < a.val.length) (hb : i < b.val.length)
    (j : Nat) (hj : j < 256) :
    (dot a b (i+1))[j]! = ((dot a b i)[j]! +
       (coeff a.val[i] j).val * (coeff b.val[i] j).val % q) % q := by
  have ea : (view a)[i]! = residues a.val[i] := by
    rw [getElem!_pos _ _ (by simp [view,ha])]; simp [view]
  have eb : (view b)[i]! = residues b.val[i] := by
    rw [getElem!_pos _ _ (by simp [view,hb])]; simp [view]
  have e : dot a b (i+1) = polyAdd (dot a b i)
      (multiplyNTTs (view a)[i]! (view b)[i]!) := by
    rw [dot,List.range_succ,List.foldl_append]; rfl
  rw [e,ea,eb,polyAdd,getElem!_pos _ _ (by rw [_root_.Array.size_ofFn]; exact hj),
    _root_.Array.getElem_ofFn,product_at _ _ j hj]; rfl

private theorem cast_coeff (a : NttPolynomial) (ha : canonicalPoly a) (j : Nat) (hj : j < 256) :
    (UScalar.hcast .I32 (coeff a j)).val = ((coeff a j).val : Int) := by
  have ha' : (coeff a j).bv.toNat < 8380417 := ha j hj
  change (coeff a j).bv.toInt = ((coeff a j).bv.toNat : Int)
  rw [BitVec.toInt_eq_toNat_cond,ite_eq_left (by omega)]

theorem pointwise_refines (h : Features) (a b : NttPolynomial)
    (ha : canonicalPoly a) (hb : canonicalPoly b) (i : Usize) (hi : i.val < 32) :
    ∃ x y e o, coefficients a i = ok x ∧ coefficients b i = ok y ∧
      widening_multiply32 x y = ok (e,o) ∧ ∀ j, j < 8 →
        0 ≤ (interleave e o j).toInt ∧ (interleave e o j).toInt ≤ 8380417^2 ∧
        (interleave e o j).toInt =
          ↑((coeff a (8*i.val+j)).val * (coeff b (8*i.val+j)).val) ∧
        (interleave e o j).toInt % 8380417 =
          ↑(multiplyNTTs (residues a) (residues b))[8*i.val+j]! := by
  obtain ⟨x,hx,ex⟩ := coefficients_refines h a i hi
  obtain ⟨y,hy,ey⟩ := coefficients_refines h b i hi
  obtain ⟨e,o,he,ee⟩ := widening_refines h x y
  refine ⟨x,y,e,o,hx,hy,he,fun j hj => ?_⟩
  have hj' : 8*i.val+j < 256 := by omega
  have bd : (coeff a (8*i.val+j)).val * (coeff b (8*i.val+j)).val ≤ 8380417^2 :=
    Nat.mul_le_mul (Nat.le_of_lt (ha _ hj')) (Nat.le_of_lt (hb _ hj'))
  rw [ee _ hj,ex _ hj,ey _ hj,cast_coeff a ha _ hj',cast_coeff b hb _ hj',
    ← Int.natCast_mul,product_at _ _ _ hj',Int.natCast_emod]
  exact ⟨by omega,by omega,rfl,rfl⟩

private def sums (a b : Polys) (idx : Usize) (n : Nat) (e o : Reg) : Prop :=
  ∀ j, j < 8 → 0 ≤ (interleave e o j).toInt ∧
    (interleave e o j).toInt ≤ (n:Int) * 8380417^2 ∧
    (interleave e o j).toInt % 8380417 = ↑(dot a b n)[8*idx.val+j]!

private theorem accumulate (h : Features) (a b : Polys) (la : a.val.length = 4) (lb : b.val.length = 4)
    (ha : ∀ x ∈ a.val, canonicalPoly x) (hb : ∀ y ∈ b.val, canonicalPoly y)
    (idx : Usize) (hi : idx.val < 32) (rem i : Nat) (hr : i + rem = 4)
    (e o : Reg) (hs : sums a b idx i e o) :
    ∃ x y, dot_minus_montgomery_loop idx e o ⟨⟨a,i⟩,⟨b,i⟩⟩ = ok (x,y) ∧ sums a b idx 4 x y := by
  induction rem generalizing i e o with
  | zero =>
    have ei : i = 4 := by omega
    have hz : Mono.zip_next (⟨⟨a,i⟩,⟨b,i⟩⟩ : Iter) = ok (none,⟨⟨a,i⟩,⟨b,i⟩⟩) := by
      simp [Mono.zip_next,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
        core.slice.iter.IteratorSliceIter.next,ei,la]
    refine ⟨e,o,?_,ei ▸ hs⟩
    unfold dot_minus_montgomery_loop
    rw [loop.eq_1]; simp [dot_minus_montgomery_loop.body,hz]
  | succ n ih =>
    have ia : i < a.val.length := by omega
    have ib : i < b.val.length := by omega
    let z : Iter := ⟨⟨a,i+1⟩,⟨b,i+1⟩⟩
    have hz : Mono.zip_next (⟨⟨a,i⟩,⟨b,i⟩⟩ : Iter) = ok (some (a.val[i],b.val[i]),z) := by
      simp [Mono.zip_next,core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
        core.slice.iter.IteratorSliceIter.next,ia,ib,z]
      exact ⟨rfl,rfl⟩
    obtain ⟨u,v,p,t,hu,hv,hp,ep⟩ := pointwise_refines h _ _
      (ha _ (List.getElem_mem ia)) (hb _ (List.getElem_mem ib)) idx hi
    obtain ⟨x,hx,ex⟩ := add64 h e p
    obtain ⟨y,hy,ey⟩ := add64 h o t
    have hs' : sums a b idx (i+1) x y := by
      intro j hj
      obtain ⟨l,u',eq⟩ := hs j hj
      obtain ⟨l',u'',eq',_⟩ := ep j hj
      have aa : interleave x y j = interleave e o j + interleave p t j := by
        unfold interleave; split
        · exact ex _ (by omega)
        · exact ey _ (by omega)
      have lte : (i:Int) * 8380417^2 ≤ 4*8380417^2 := by omega
      rw [aa,BitVec.toInt_add,Int.bmod_eq_of_le (by omega) (by omega)]
      refine ⟨by omega, by omega, ?_⟩
      rw [Int.add_emod,eq,eq',dot_succ _ _ _ ia ib _ (by omega),
        Int.natCast_emod,Int.natCast_add,Int.natCast_emod]; rfl
    obtain ⟨r,s,he,es⟩ := ih (i+1) (by omega) x y hs'
    refine ⟨r,s,?_,es⟩
    have body : dot_minus_montgomery_loop.body idx e o ⟨⟨a,i⟩,⟨b,i⟩⟩ =
        ok (.cont (x,y,z)) := by
      simp [dot_minus_montgomery_loop.body,hz,hu,hv,hp,hx,hy]
    unfold dot_minus_montgomery_loop at he ⊢
    rw [loop.eq_1]; dsimp only; rw [body,bind_ok]; exact he

private theorem diff_mod (x y : Int) (a b : Nat)
    (hx : x % 8380417 = a) (hy : y % 8380417 = b) :
    (x-y) % 8380417 = (subModQ a b : Int) := by
  have ha : a < 8380417 := by omega
  have hb : b < 8380417 := by omega
  unfold subModQ q
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Int.sub_emod, hx, hy,
    Int.natCast_emod, Int.ofNat_sub (by omega),Int.natCast_add]
  change _ = ((a : Int) + 8380417 - b) % 8380417
  rw [add_sub_right_comm,Int.add_emod_right]

/-- Every eight-coefficient block of a full four-column verification row,
including subtraction and conversion by the Montgomery radix. -/
theorem dot_minus_montgomery_refines (h : Features) (a b : Polys) (c d : NttPolynomial)
    (la : a.val.length = Spec.Fips204.mlDsa44.l) (lb : b.val.length = Spec.Fips204.mlDsa44.l)
    (ha : ∀ x ∈ a.val, canonicalPoly x) (hb : ∀ y ∈ b.val, canonicalPoly y)
    (hc : canonicalPoly c) (hd : canonicalPoly d)
    (idx : Usize) (hi : idx.val < 32) :
    ∃ r, dot_minus_montgomery a b (some (c,d)) idx = ok r ∧ ∀ j, j < 8 →
      -8380416 ≤ (lane r j).val ∧ (lane r j).val ≤ 8380416 ∧
      (lane r j).val * 2^32 % (q : Int) =
        ↑(polySub (dot a b Spec.Fips204.mlDsa44.l)
          (multiplyNTTs (residues c) (residues d)))[8*idx.val+j]! := by
  let z : Reg := { bits := 0 }
  have hz : CoreArch.core.core_arch.x86.avx._mm256_setzero_si256 = ok z := by
    simp [CoreArch.core.core_arch.x86.avx._mm256_setzero_si256,TargetFeature.require,h.avx]; rfl
  have init : sums a b idx 0 z z := by
    intro j hj
    have zero : (dot a b 0)[8*idx.val+j]! = 0 := by
      change zeroPoly[8*idx.val+j]! = 0
      rw [zeroPoly,getElem!_pos _ _ (by simp [Spec.Ntt.n];omega),_root_.Array.getElem_replicate]
    simp [interleave,z,wide,CoreArch.Raw.getLane,zero]
  obtain ⟨e,o,he,es⟩ := accumulate h a b la lb ha hb idx hi 4 0 rfl z z init
  obtain ⟨u,v,p,t,hu,hv,hp,ep⟩ := pointwise_refines h c d hc hd idx hi
  obtain ⟨x,hx,ex⟩ := sub64 h e p
  obtain ⟨y,hy,ey⟩ := sub64 h o t
  have diff (j : Nat) (hj : j < 8) :
      (interleave x y j).toInt = (interleave e o j).toInt - (interleave p t j).toInt := by
    have sub : interleave x y j = interleave e o j - interleave p t j := by
      unfold interleave; split
      · exact ex _ (by omega)
      · exact ey _ (by omega)
    obtain ⟨l,r,_⟩ := es j hj
    obtain ⟨l',r',_⟩ := ep j hj
    rw [sub,BitVec.toInt_sub,Int.bmod_eq_of_le (by omega) (by omega)]
  obtain ⟨r,hr,er⟩ := reduce_refines h x y (by
    intro j hj
    obtain ⟨l,r,_⟩ := es j hj
    obtain ⟨l',r',_⟩ := ep j hj
    rw [diff _ hj]; omega)
  refine ⟨r,?_,fun j hj => ⟨(er j hj).1,(er j hj).2.1,?_⟩⟩
  · simp [dot_minus_montgomery,h.avx2,massert,hz,core.slice.Slice.iter,
      Mono.iter_zip_slice,Mono.iter_zip,Mono.identity,he,hu,hv,hp,hx,hy,hr]
  · have es' := (es j hj).2.2
    have ep' := (ep j hj).2.2.2
    rw [polySub,getElem!_pos _ _ (by simp [Spec.Ntt.n];omega),_root_.Array.getElem_ofFn]
    exact ((er j hj).2.2.trans (congrArg (· % 8380417) (diff _ hj))).trans
      (diff_mod _ _ _ _ es' ep')

end MlReleaseAvx2.Row
