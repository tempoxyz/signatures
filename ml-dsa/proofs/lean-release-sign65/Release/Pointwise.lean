import Release.Partial

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open ml_dsa.ntt.kernel.wide module_lattice.algebra Spec.Ntt
namespace MlRelease65
set_option maxHeartbeats 3000000

/-- The unsigned coefficients of an extracted NTT polynomial, in storage order. -/
def residues (a : NttPolynomial) : Poly := (a.val.map fun x => x.val).toArray

abbrev Rows := core.iter.adapters.zip.Zip (core.slice.iter.Iter NttPolynomial)
  (core.slice.iter.Iter NttPolynomial)

private theorem read256 {α : Type} (a : Array α 256#usize) (i : Usize) (hi : i.val < 256) :
    Array.index_usize a i = ok (a.val[i.val]'(by simp; omega)) := by
  obtain ⟨_, heq, rfl⟩ := Sponge.success (Array.index_usize_spec a i (by simp; omega))
  exact heq

/-- One complete 256-coefficient product accumulation. The bound on the
incoming sums rules out wrap in the wide adder. -/
theorem accumulate_refines (a b : NttPolynomial) (z : Rows) (s : Array U64 256#usize)
    (h : ∀ j (hj : j < 256), (s.val[j]'(by simp; omega)).val +
      (a.val[j]'(by simp; omega)).val * (b.val[j]'(by simp; omega)).val < 2^64) :
    ∃ out : Array U64 256#usize,
      dot_minus_loop0_loop0 ⟨0#usize, 256#usize⟩ s a b z = ok (out, z.fst, z.snd) ∧
      ∀ j (hj : j < 256), (out.val[j]'(by simp; omega)).val =
        (s.val[j]'(by simp; omega)).val +
        (a.val[j]'(by simp; omega)).val * (b.val[j]'(by simp; omega)).val := by
  let inv (i : Nat) (v : Array U64 256#usize) := ∀ j (hj : j < 256),
    (v.val[j]'(by simp; omega)).val = (s.val[j]'(by simp; omega)).val +
      if j < i then (a.val[j]'(by simp; omega)).val * (b.val[j]'(by simp; omega)).val else 0
  have go (rem : Nat) (i : Usize) (v : Array U64 256#usize) (hr : i.val + rem = 256)
      (hv : inv i.val v) : ∃ out, dot_minus_loop0_loop0 ⟨i,256#usize⟩ v a b z =
        ok (out, z.fst, z.snd) ∧ inv 256 out := by
    induction rem generalizing i v with
    | zero =>
      have ei : i.val = 256 := by omega
      refine ⟨v, ?_, ei ▸ hv⟩
      unfold dot_minus_loop0_loop0
      rw [loop.eq_1]; dsimp only
      have done : dot_minus_loop0_loop0.body z ⟨i,256#usize⟩ v a b =
          ok (.done (v, z.fst, z.snd)) := by
        rw [dot_minus_loop0_loop0.body, Wire.range_next_ge i 256#usize (by simp [ei]), bind_ok]; rfl
      rw [done, bind_ok]
    | succ n ih =>
      have hi : i.val < 256 := by omega
      obtain ⟨k,hk,ek⟩ := Wire.range_next_lt i 256#usize hi
      let x := core.convert.num.FromU64U32.from (a.val[i.val]'(by simp; omega))
      let y := core.convert.num.FromU64U32.from (b.val[i.val]'(by simp; omega))
      let w := (v.val[i.val]'(by simp; omega)).wrapping_add (x.wrapping_mul y)
      let next := v.set i w
      have body : dot_minus_loop0_loop0.body z ⟨i,256#usize⟩ v a b =
          ok (.cont (⟨k,256#usize⟩, next, a, b)) := by
        rw [dot_minus_loop0_loop0.body, hk, Sponge.bind_pair]
        simp only [Mono.ha_index_usize, read256 _ _ hi, Array.index_mut_usize, bind_tc_ok, bind_ok, lift]
        rfl
      have hw : inv k.val next := by
        intro j hj
        simp only [next, Std.Array.set_val_eq]
        by_cases he : i.val = j
        · subst j
          rw [List.getElem_set_self, ite_eq_left (by omega)]
          have hm := h i.val hi
          simp only [w, x, y, U64.wrapping_add_val_eq, U64.wrapping_mul_val_eq,
            core.convert.num.FromU64U32.from_val_eq, hv i.val hi, lt_self_iff_false, ↓reduceIte,
            Nat.add_zero]
          have hm' : (a.val[i.val]'(by simp; omega)).val * (b.val[i.val]'(by simp; omega)).val < 2^64 :=
            lt_of_le_of_lt (Nat.le_add_left _ _) hm
          simp only [UScalar.size_def, show UScalarTy.U64.numBits = 64 by rfl,
            Nat.mod_eq_of_lt hm', Nat.mod_eq_of_lt hm]
        · rw [List.getElem_set_ne he, hv j hj]
          split_ifs <;> first | rfl | omega
      obtain ⟨out,ho,eo⟩ := ih k next (by omega) hw
      refine ⟨out, ?_, eo⟩
      unfold dot_minus_loop0_loop0 at ho ⊢
      rw [loop.eq_1]; dsimp only; rw [body, bind_ok]; exact ho
  obtain ⟨out,ho,eo⟩ := go 256 0#usize s (by simp) (by simp [inv])
  refine ⟨out,ho,fun j hj => ?_⟩
  rw [eo j hj, ite_eq_left hj]

/-- With a zero accumulator the extracted inner loop computes Algorithm 45
on every pair of 32-bit input polynomials, before the final reduction. -/
theorem multiplyNTTs_refines (a b : NttPolynomial) (z : Rows) :
    ∃ out : Array U64 256#usize,
      dot_minus_loop0_loop0 ⟨0#usize, 256#usize⟩ (Array.repeat 256#usize 0#u64) a b z =
        ok (out, z.fst, z.snd) ∧
      (out.val.map fun x => x.val % q).toArray = multiplyNTTs (residues a) (residues b) := by
  have h (x y : U32) : x.val * y.val < 2^64 := by
    have hx : x.val ≤ 4294967295 := by scalar_tac
    have hy : y.val ≤ 4294967295 := by scalar_tac
    exact lt_of_le_of_lt (Nat.mul_le_mul hx hy) (by decide)
  obtain ⟨out,ho,eo⟩ := accumulate_refines a b z (Array.repeat 256#usize 0#u64)
    (by intro j hj; simp only [Array.repeat_val, List.getElem_replicate, show (0#u64).val = 0 by rfl, Nat.zero_add]; exact h _ _)
  refine ⟨out, ho, ?_⟩
  apply _root_.Array.ext
  · simp [multiplyNTTs, Spec.Ntt.n]
  intro i hi _
  have hi' : i < 256 := by simpa using hi
  have ha : i < (residues a).size := by simp [residues, hi']
  have hb : i < (residues b).size := by simp [residues, hi']
  simp only [List.getElem_toArray, List.getElem_map, multiplyNTTs, _root_.Array.getElem_ofFn,
    getElem!_pos (residues a) i ha, getElem!_pos (residues b) i hb, mulModQ, eo i hi']
  simp only [Array.repeat_val, List.getElem_replicate, show (0#u64).val = 0 by rfl, Nat.zero_add, residues, List.getElem_toArray, List.getElem_map]

end MlRelease65
