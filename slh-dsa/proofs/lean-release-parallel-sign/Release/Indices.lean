import Release.Wire

open Aeneas Aeneas.Std Result Spec.Fips205
namespace SlhSignRelease.Fors
set_option maxHeartbeats 2000000

theorem base2bGo_lt (x : Bytes) (b : Nat) :
    ∀ out inp bits total, ∀ v ∈ base2bGo x b out inp bits total, v < 2 ^ b := by
  intro out
  induction out with
  | zero => intro _ _ _ v hv; simp [base2bGo] at hv
  | succ out ih =>
    intro inp bits total v hv
    simp only [base2bGo, List.mem_cons] at hv
    rcases hv with rfl | hv
    · exact Nat.mod_lt _ (Nat.two_pow_pos b)
    · exact ih _ _ _ v hv

theorem base2b_lt (x : Bytes) (b outLen : Nat) : ∀ v ∈ base2b x b outLen, v < 2 ^ b :=
  base2bGo_lt x b outLen 0 0 0

theorem xor_one (n : Nat) : n ^^^ 1 = sibling n := by
  have h : (n ^^^ 1) / 2 = n / 2 := by rw [Nat.xor_div_two]; simp
  have he : (n ^^^ 1) % 2 = 1 ↔ n % 2 ≠ 1 := by rw [Nat.xor_mod_two_eq_one]; simp
  unfold sibling
  split <;> omega

theorem index_cast (i : U32) : (UScalar.cast .Usize i).val = i.val := by
  simp only [UScalar.cast, UScalar.val, BitVec.toNat_setWidth]
  rw [Nat.mod_eq_of_lt]; change i.val < _; scalar_tac

theorem parent_index (i : U32) (hi : i.val < 14) (idx : U16) (hd : idx.val < 4096)
    (j : U32) (hj : j.val < 12) :
    let q := U16.wrapping_shr idx j ^^^ 1#u16
    let p := U32.wrapping_shl i (U32.wrapping_sub 12#u32 j)
    let node := U32.wrapping_add p (core.convert.num.FromU32U16.from q)
    node.val = i.val * 2^(12-j.val) + sibling (idx.val / 2^j.val) ∧
    node.val < 14 * 2^(12-j.val) := by
  intro q p node
  have eq : q.val = idx.val / 2^j.val ^^^ 1 := by
    change ((idx.bv >>> (j.val % 16)) ^^^ 1#16).toNat = _
    rw [BitVec.toNat_xor, BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (by omega),
      Nat.shiftRight_eq_div_pow, UScalar.bv_toNat]
    rfl
  have hq : q.val < 2^(12-j.val) := by
    rw [eq]
    apply Nat.xor_lt_two_pow
    · rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
      exact hd
    · exact Nat.one_lt_pow (by omega) (by decide)
  have hp : 2^(12-j.val) ≤ 4096 := Nat.pow_le_pow_right (by decide) (by omega : 12-j.val ≤ 12)
  have hm := Nat.mul_le_mul_right (2^(12-j.val)) (show i.val+1 ≤ 14 by omega)
  rw [Nat.succ_mul] at hm
  have es : (U32.wrapping_sub 12#u32 j).val = 12 - j.val := by
    simp [UScalar.size_def]
    omega
  have ep : p.val = i.val * 2^(12-j.val) := by
    change (i.bv <<< ((U32.wrapping_sub 12#u32 j).val % 32)).toNat = _
    rw [BitVec.toNat_shiftLeft, es, Nat.mod_eq_of_lt (by omega : 12-j.val < 32),
      UScalar.bv_toNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  have en : node.val = i.val * 2^(12-j.val) + q.val := by
    rw [show node = _ from rfl, U32.wrapping_add_val_eq, ep, core.convert.num.FromU32U16.from_val_eq,
      UScalar.size_def, Nat.mod_eq_of_lt (by scalar_tac)]
  exact ⟨by rw [en,eq,xor_one],by omega⟩

end SlhSignRelease.Fors
