/-
The FORS signature `slh_sign_internal::<16>` builds is FIPS 205's `fors_sign` (Algorithm 16).
Address-free: only `Sig16FMath`'s description and `Spec`.
-/
import Harness.Shake.Sig16FMath
import Harness.Shake.ForsSpec
open Harness.Adrs

namespace Harness.Shake.Sig16

theorem flatMap_congr' {α β : Type} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.flatMap_cons, h x (List.mem_cons_self ..),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Tree `i` with leaf `d`: `fors_skGen` of the leaf and its authentication path. -/
theorem treeSig_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 16)
    (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (a i d : Nat) (hI : (i + 1) * 2 ^ a ≤ 2 ^ 32) (hd : d < 2 ^ a) :
    treeSig seed sk layer tree kp a i d =
      Spec.forsSkGen p sk seed ⟨layer.toNat, tree.toNat, Spec.FORS_TREE, kp.toNat, 0, 0⟩
          (i * 2 ^ a + d) ++
        (List.range a).flatMap fun j =>
          Spec.forsNode p sk (i * 2 ^ (a - j) + (d / 2 ^ j ^^^ 1)) j seed
            ⟨layer.toNat, tree.toNat, Spec.FORS_TREE, kp.toNat, 0, 0⟩ := by
  have hlt : i * 2 ^ a + d < 2 ^ 32 := by rw [Nat.succ_mul] at hI; omega
  unfold treeSig
  congr 1
  · simp only [skB, Spec.forsSkGen, Spec.PRF, hf, hn]
    congr 3
    simp [toSpec, Spec.Adrs.setTypeAndClear, Spec.FORS_PRF, Nat.mod_eq_of_lt hlt]
  · rw [← List.range_eq_range']
    refine flatMap_congr' fun j hj => ?_
    have hj : j < a := List.mem_range.mp hj
    have hpj : 2 ^ a = 2 ^ (a - j) * 2 ^ j := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have hq : d / 2 ^ j < 2 ^ (a - j) :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hpj]; exact hd)
    have hs : d / 2 ^ j ^^^ 1 < 2 ^ (a - j) :=
      Nat.xor_lt_two_pow hq (Nat.one_lt_two_pow (by omega))
    have hv1 : i * 2 ^ (a - j) + (d / 2 ^ j ^^^ 1) + 1 ≤ (i + 1) * 2 ^ (a - j) := by
      rw [Nat.succ_mul]; omega
    have hv2 : (i * 2 ^ (a - j) + (d / 2 ^ j ^^^ 1) + 1) * 2 ^ j ≤ 2 ^ 32 := by
      refine Nat.le_trans (Nat.mul_le_mul_right _ hv1) ?_
      rw [Nat.mul_assoc, ← hpj]; exact hI
    have hv3 : i * 2 ^ (a - j) + (d / 2 ^ j ^^^ 1) < 2 ^ 32 := by
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have := Nat.le_mul_of_pos_right (i * 2 ^ (a - j) + (d / 2 ^ j ^^^ 1) + 1) this
      omega
    have ht : (BitVec.ofNat 32 (i * 2 ^ (a - j) + (d / 2 ^ j ^^^ 1))).toNat =
        i * 2 ^ (a - j) + (d / 2 ^ j ^^^ 1) := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv3]
    unfold authB
    rw [Fors16.fors16_eq_spec p hf hn seed sk layer tree kp j _ (by rw [ht]; exact hv2), ht]

/-- The whole FORS signature: `fors_sign` (Algorithm 16) of `md`, when `ds` are the digits
`base_2b(md, a, k)`. -/
theorem forsSigL_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 16)
    (seed sk md : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (ds : List Nat) (hds : Spec.base2b md p.a p.k = ds) (hlen : ds.length = p.k) (hdsa : ∀ x ∈ ds, x < 2 ^ p.a)
    (hk : p.k * 2 ^ p.a ≤ 2 ^ 32) :
    forsSigL seed sk layer tree kp p.a ds p.k =
      Spec.forsSign p md sk seed ⟨layer.toNat, tree.toNat, Spec.FORS_TREE, kp.toNat, 0, 0⟩ := by
  unfold forsSigL Spec.forsSign
  simp only [hds]
  refine flatMap_congr' fun i hi => ?_
  have hik : i < p.k := List.mem_range.mp hi
  have hg : ds.getD i 0 = ds[i]! := by
    simp [List.getD_eq_getElem?_getD, hlen ▸ hik]
  rw [hg]
  have hd : ds[i]! < 2 ^ p.a := by
    rw [getElem!_pos ds i (by omega)]; exact hdsa _ (List.getElem_mem _)
  rw [treeSig_spec p hf hn seed sk layer tree kp p.a i ds[i]! (Nat.le_trans
    (Nat.mul_le_mul_right _ (by omega)) hk) hd]

end Harness.Shake.Sig16
