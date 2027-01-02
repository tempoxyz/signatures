import Release.Transform

open Aeneas Aeneas.Std Result ml_dsa_gate_a
open module_lattice.montgomery
namespace MlRelease87.Montgomery
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000

abbrev QINV_I32 : I32 := 58728449#i32

theorem q_mul_qinv_mod : (8380417 : Int) * 58728449 % (2 ^ 32 : Int) = 1 := by decide

/-- `mul_i32_low a b` returns `⟨a.bv * b.bv⟩`. -/
theorem mul_i32_low_spec (a b : I32) :
    module_lattice.montgomery.mul_i32_low a b = ok ⟨a.bv * b.bv⟩ := by
  unfold module_lattice.montgomery.mul_i32_low module_lattice.montgomery.wrapping_mul_u32
  simp only [module_lattice.montgomery.USE_SOFT_MUL, Bool.false_eq_true, ↓reduceIte,
    core.num.I32.cast_unsigned, core.num.U32.cast_signed, core.num.U32.wrapping_mul, bind_ok]
  rfl

/-- `mul_i32 a b` returns the exact signed 64-bit product `a.val * b.val`. -/
theorem mul_i32_spec (a b : I32) :
    ∃ p : I64, module_lattice.montgomery.mul_i32 a b = ok p ∧
      p.val = a.val * b.val := by
  unfold module_lattice.montgomery.mul_i32
  have ha : (core.convert.num.FromI64I32.from a).val = a.val := by
    change (BitVec.signExtend 64 a.bv).toInt = a.bv.toInt
    rw [BitVec.toInt_signExtend_of_le (by decide)]
  have hb : (core.convert.num.FromI64I32.from b).val = b.val := by
    change (BitVec.signExtend 64 b.bv).toInt = b.bv.toInt
    rw [BitVec.toInt_signExtend_of_le (by decide)]
  have hab_lo : -(2^31 : Int) ≤ a.val := by scalar_tac
  have hab_hi : a.val ≤ 2^31 - 1 := by scalar_tac
  have hbb_lo : -(2^31 : Int) ≤ b.val := by scalar_tac
  have hbb_hi : b.val ≤ 2^31 - 1 := by scalar_tac
  simp only [lift, bind_ok]
  refine ⟨_,rfl,?_⟩
  rw [I64.wrapping_mul_val_eq, ha, hb, Int.bmod_eq_of_le] <;> norm_num <;> nlinarith

/-- Helper: `x.val % 2^32` agrees with `x.bv.toNat`. -/
private theorem i32_val_mod_2p32 (x : I32) :
    x.val % (2 ^ 32 : Int) = (x.bv.toNat : Int) := by
  have h1 : x.val = x.bv.toInt := rfl
  rw [h1, BitVec.toInt_eq_toNat_cond]
  have hlt : x.bv.toNat < 2 ^ 32 := x.bv.isLt
  split <;> omega

private theorem i32_mul_bv_mod (a b : I32) :
    ((⟨a.bv * b.bv⟩ : I32).val : Int) % (2 ^ 32 : Int) = (a.val * b.val) % (2 ^ 32 : Int) := by
  rw [i32_val_mod_2p32]
  have hmul : (a.bv * b.bv).toNat = (a.bv.toNat * b.bv.toNat) % 2 ^ 32 := by
    simp [BitVec.toNat_mul]
  rw [hmul]
  have ha := i32_val_mod_2p32 a
  have hb := i32_val_mod_2p32 b
  have h1 : (a.val * b.val) % (2 ^ 32 : Int) =
      ((a.val % (2 ^ 32 : Int)) * (b.val % (2 ^ 32 : Int))) % (2 ^ 32 : Int) := by
    rw [Int.mul_emod]
  rw [h1, ha, hb]; norm_cast

/-- Truncating a 64-bit vector to 32 bits via `signExtend 32` equals `setWidth 32`. -/
private theorem signExtend_32_eq_setWidth (xb : BitVec 64) :
    BitVec.signExtend 32 xb = BitVec.setWidth 32 xb := by
  ext k hk
  simp [BitVec.getElem_signExtend, show k < 64 by omega]

/-- Casting an `I64` within `I32` bounds preserves `.val`. -/
theorem i64_cast_i32_val (x : I64) (hlo : -(2^31 : Int) ≤ x.val) (hhi : x.val ≤ 2^31 - 1) :
    (IScalar.cast .I32 x).val = x.val := by
  let xb : BitVec 64 := x.bv
  have h1 : (IScalar.cast .I32 x).val = (BitVec.signExtend 32 xb).toInt := rfl
  rw [h1, signExtend_32_eq_setWidth, BitVec.toInt_setWidth]
  have hxv : xb.toInt = x.val := rfl
  rw [BitVec.toInt_eq_toNat_cond] at hxv
  have hlt : xb.toNat < 2 ^ 64 := xb.isLt
  split at hxv
  · rw [hxv, Int.bmod_eq_of_le (by omega) (by omega)]
  · have hnat : (xb.toNat : Int) = x.val + 2 ^ 64 := by omega
    rw [hnat]
    have hmod : (x.val + 2 ^ 64 : Int).bmod (2 ^ 32) = x.val.bmod (2 ^ 32) := by
      rw [Int.bmod_def, Int.bmod_def]
      have : (x.val + 2 ^ 64) % ((2 ^ 32 : Nat) : Int) = x.val % ((2 ^ 32 : Nat) : Int) := by
        rw [show (2 ^ 64 : Int) = (2 ^ 32 : Int) * ((2 ^ 32 : Nat) : Int) by decide, Int.add_mul_emod_self_right]
      rw [this]
    rw [hmod, Int.bmod_eq_of_le (by omega) (by omega)]

/-- Core specification of `I32::fqmul` for `q = 8380417#i32`. -/
theorem fqmul_lane_spec (a b b_qinv : I32)
    (hqinv : b_qinv.bv = b.bv * QINV_I32.bv)
    (hb : -4190208 ≤ b.val ∧ b.val ≤ 4190208) :
    ∃ r : I32,
      I32.Insts.Module_latticeMontgomeryLane.fqmul a b b_qinv 8380417#i32 = ok r ∧
      -8380416 ≤ r.val ∧ r.val ≤ 8380416 ∧
      (r.val * 2^32) % (Spec.Ntt.q : Int) = (a.val * b.val) % (Spec.Ntt.q : Int) := by
  unfold I32.Insts.Module_latticeMontgomeryLane.fqmul
  have hbits : core.num.I32.BITS = 32#u32 := by unfold core.num.I32.BITS; rfl
  have hclos : ∀ (x y : I32),
      ∃ p s : I64,
        module_lattice.montgomery.LaneI32.fqmul.closure.Insts.CoreOpsFunctionFnPairI32I32.call () (x, y) =
          ok (IScalar.cast .I32 s) ∧
        p.val = x.val * y.val ∧ s.val = p.val / (2 ^ 32 : Int) := by
    intro x y
    unfold module_lattice.montgomery.LaneI32.fqmul.closure.Insts.CoreOpsFunctionFnPairI32I32.call
    obtain ⟨p, hp, hpv⟩ := mul_i32_spec x y
    refine ⟨p, p.wrapping_shr 32#u32, ?_, hpv, ?_⟩
    · change Aeneas.Std.bind (mul_i32 x y) (fun i =>
        Aeneas.Std.bind (lift (I64.wrapping_shr i core.num.I32.BITS)) (fun j =>
          ok (IScalar.cast .I32 j))) = _
      rw [hp, hbits, bind_ok, lift, bind_ok]
    · change (p.bv.sshiftRight 32).toInt = _
      rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]; rfl
  obtain ⟨p1, s1, hcall1, hp1_val, hs1_val⟩ := hclos a b
  rw [hcall1, bind_ok, mul_i32_low_spec, bind_ok]
  set t : I32 := ⟨a.bv * b_qinv.bv⟩
  obtain ⟨p2, s2, hcall2, hp2_val, hs2_val⟩ := hclos t 8380417#i32
  rw [hcall2, bind_ok]
  have ha_lo : -(2^31 : Int) ≤ a.val := by scalar_tac
  have ha_hi : a.val ≤ 2^31 - 1 := by scalar_tac
  have ht_lo : -(2^31 : Int) ≤ t.val := by scalar_tac
  have ht_hi : t.val ≤ 2^31 - 1 := by scalar_tac
  have hq_val : (8380417#i32).val = 8380417 := by decide
  have hs1_bd : -2095104 ≤ s1.val ∧ s1.val ≤ 2095104 := by
    rw [hs1_val, hp1_val]
    have h1 : -(2095104 * 2 ^ 32 : Int) ≤ a.val * b.val := by nlinarith
    have h2 : a.val * b.val ≤ 2095104 * 2 ^ 32 := by nlinarith
    constructor <;> omega
  have hs2_bd : -4190209 ≤ s2.val ∧ s2.val ≤ 4190208 := by
    rw [hs2_val, hp2_val, hq_val]
    have h1 : -(4190209 * 2 ^ 32 : Int) ≤ t.val * 8380417 := by nlinarith
    have h2 : t.val * 8380417 < 4190209 * 2 ^ 32 := by nlinarith
    constructor <;> omega
  have hc1 : (IScalar.cast .I32 s1).val = s1.val := i64_cast_i32_val s1 (by omega) (by omega)
  have hc2 : (IScalar.cast .I32 s2).val = s2.val := i64_cast_i32_val s2 (by omega) (by omega)
  refine ⟨_, rfl, ?_⟩
  rw [I32.wrapping_sub_val_eq, hc1, hc2, Int.bmod_eq_of_le (by omega) (by omega)]
  refine ⟨by omega, by omega, ?_⟩
  have hmod_t : t.val % (2 ^ 32 : Int) = (a.val * b.val * 58728449) % (2 ^ 32 : Int) := by
    have ht1 : t.val % (2 ^ 32 : Int) = (a.val * b_qinv.val) % (2 ^ 32 : Int) := i32_mul_bv_mod a b_qinv
    have hbq : b_qinv.val % (2 ^ 32 : Int) = (b.val * 58728449) % (2 ^ 32 : Int) := by
      have h0 : b_qinv = ⟨b.bv * QINV_I32.bv⟩ := by cases b_qinv; simpa using hqinv
      rw [h0]; simpa [show QINV_I32.val = 58728449 by decide] using i32_mul_bv_mod b QINV_I32
    rw [ht1, Int.mul_emod, hbq, ← Int.mul_emod, mul_assoc]
  have hmod_eq : (t.val * 8380417) % (2 ^ 32 : Int) = (a.val * b.val) % (2 ^ 32 : Int) := by
    rw [Int.mul_emod, hmod_t, ← Int.mul_emod]
    have : a.val * b.val * 58728449 * 8380417 = (a.val * b.val) * (8380417 * 58728449) := by ring
    rw [this, Int.mul_emod, q_mul_qinv_mod, mul_one, Int.emod_emod]
  have hmul_eq : (s1.val - s2.val) * (2 ^ 32 : Int) = a.val * b.val - t.val * 8380417 := by
    rw [hs1_val, hs2_val, hp1_val, hp2_val, hq_val]
    have h1 := Int.mul_ediv_add_emod (a.val * b.val) (2 ^ 32 : Int)
    have h2 := Int.mul_ediv_add_emod (t.val * 8380417) (2 ^ 32 : Int)
    linarith [hmod_eq]
  change _ % 8380417 = _ % 8380417
  rw [hmul_eq, Int.sub_mul_emod_self_right]

/-- Inverse transform scaling for the centered Montgomery representation
of the inverse of the polynomial degree. -/
theorem inverse_scale (x : I32) :
    ∃ y, I32.Insts.Module_latticeMontgomeryLane.fqmul x 16382#i32
        (I32.wrapping_mul 16382#i32 QINV_I32) 8380417#i32 = ok y ∧
      -8380416 ≤ y.val ∧ y.val ≤ 8380416 ∧
      y.val % (Spec.Ntt.q : Int) = (x.val * (Spec.Ntt.nInv : Int)) % (Spec.Ntt.q : Int) := by
  obtain ⟨y, he, hl, hu, hm⟩ := fqmul_lane_spec x 16382#i32 (I32.wrapping_mul 16382#i32 QINV_I32) rfl (by decide)
  refine ⟨y, he, hl, hu, ?_⟩
  change (y.val * 2^32) % 8380417 = (x.val * 16382) % 8380417 at hm
  change y.val % 8380417 = (x.val * 8347681) % 8380417
  have hi : ((2: Int)^32 * 8265825) % 8380417 = 1 := by decide
  have hc : ((16382: Int) * 8265825) % 8380417 = 8347681 := by decide
  have e : (y.val * 2^32 * 8265825) % 8380417 = (x.val * 16382 * 8265825) % 8380417 := by
    rw [Int.mul_emod, hm, ← Int.mul_emod]
  rw [mul_assoc, mul_assoc x.val, Int.mul_emod, hi, mul_one, Int.emod_emod,
    Int.mul_emod x.val, hc] at e
  rw [e, Int.mul_emod x.val, show (8347681 : Int) % 8380417 = 8347681 by decide]

/-- Core specification of `BaseField::reduce` (`a - ((a + 2^22) >>> 23) * q`). -/
theorem basefield_reduce_spec (a : I32) (ha : -(20 * 8380417 : Int) ≤ a.val ∧ a.val ≤ 20 * 8380417) :
    ∃ r : I32,
      ml_dsa.algebra.BaseField.Insts.Module_latticeMontgomeryMontgomeryField.reduce a = ok r ∧
      -4366336 ≤ r.val ∧ r.val ≤ 4366336 ∧
      r.val % (Spec.Ntt.q : Int) = a.val % (Spec.Ntt.q : Int) := by
  unfold ml_dsa.algebra.BaseField.Insts.Module_latticeMontgomeryMontgomeryField.reduce
    ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q wrapping_mul_u32
  simp only [USE_SOFT_MUL, Bool.false_eq_true, ↓reduceIte, lift, bind_ok,
    core.num.I32.cast_unsigned, core.num.U32.cast_signed]
  let t := I32.wrapping_shr (a.wrapping_add 4194304#i32) (IScalar.hcast .U32 23#i32)
  have ht : t.val = (a.val + 4194304) / 2^23 := by
    change ((a.wrapping_add 4194304#i32).bv.sshiftRight 23).toInt = _
    rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, IScalar.bv_toInt_eq,
      I32.wrapping_add_val_eq, show (4194304#i32).val = 4194304 by rfl,
      Int.bmod_eq_of_le (by omega) (by omega)]
    rfl
  refine ⟨a.wrapping_sub (t.wrapping_mul 8380417#i32), rfl, ?_⟩
  rw [I32.wrapping_sub_val_eq, I32.wrapping_mul_val_eq, show (8380417#i32).val = 8380417 by rfl,
    show (t.val * 8380417).bmod (2^32) = t.val * 8380417 from
      Int.bmod_eq_of_le (by omega) (by omega), Int.bmod_eq_of_le (by omega) (by omega)]
  refine ⟨by omega, by omega, ?_⟩
  change _ % 8380417 = _ % 8380417
  rw [Int.sub_mul_emod_self_right]

end MlRelease87.Montgomery
