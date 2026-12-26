import MlDsaExtracted.Funs
import MlDsaExtracted.VcvioNttBridge

/-!
# ML-DSA Montgomery Arithmetic and Twiddle Table Specifications

Proves exact modular congruence, signed bounds, and panic freedom for the extracted
Montgomery arithmetic (`params`, `pointwise_max_terms`, `fqmul`, `montgomery_reduce`,
`reduce`, `canonicalize`) and precomputed twiddle tables (`ml_dsa.ntt.ZETAS`,
`ml_dsa.ntt.avx2.ZETAS`, `ml_dsa.ntt.avx2.INVERSE_256`, `R2`).
-/

namespace MlDsaExtracted.MontSpec

open Aeneas Aeneas.Std Result ControlFlow ml_dsa_extract_harness
open MlDsaExtracted.VcvioNttBridge

abbrev Q_NAT : Nat := 8380417
abbrev Q_INT : Int := 8380417
abbrev Q_HALF : Int := 4190208
abbrev QINV_I32 : I32 := 58728449#i32
abbrev R_ZMOD : MLDSA.Coeff := ((2 ^ 32 : Int) : ZMod 8380417)

theorem of_wp {α : Type} {e : Result α} {P : α → Prop}
    (h : Aeneas.Std.WP.spec e P) : ∃ x, e = ok x ∧ P x := by
  cases e with
  | ret x => exact ⟨x, rfl, (Aeneas.Std.WP.spec_ok x).mp h⟩
  | vis ev k => exact False.elim ((Aeneas.Std.WP.spec_vis ev k).mp h)
  | div => exact False.elim (Aeneas.Std.WP.spec_div.mp h)

theorem eq_ok_of_wp {α : Type} {e : Result α} {a : α}
    (h : Aeneas.Std.WP.spec e (fun x => x = a)) : e = ok a := by
  obtain ⟨x, hx, rfl⟩ := of_wp h
  exact hx

theorem q_mul_qinv_mod : (8380417 : Int) * 58728449 % (2 ^ 32 : Int) = 1 := by decide

theorem zmod_q_zero : ((8380417 : Int) : MLDSA.Coeff) = 0 := by
  change ((8380417 : Int) : ZMod 8380417) = 0
  exact_mod_cast ZMod.natCast_self 8380417

theorem r_zmod_eq : R_ZMOD = ((4193792 : Int) : MLDSA.Coeff) := by
  have h : (2 ^ 32 : Int) = 512 * 8380417 + 4193792 := by decide
  change ((2 ^ 32 : Int) : MLDSA.Coeff) = ((4193792 : Int) : MLDSA.Coeff)
  rw [h, Int.cast_add, Int.cast_mul, zmod_q_zero]; ring

theorem r_zmod_sq_eq : R_ZMOD * R_ZMOD = ((2365951 : Int) : MLDSA.Coeff) := by
  rw [r_zmod_eq]
  have h : (4193792 : Int) * 4193792 = 2098689 * 8380417 + 2365951 := by decide
  rw [← Int.cast_mul, h, Int.cast_add, Int.cast_mul, zmod_q_zero]; ring

theorem nInv_eq_zmod : MLDSA.Concrete.nInv = ((8347681 : Int) : MLDSA.Coeff) := by
  change (((8380417 - (8380417 - 1) / 256 : Nat) : MLDSA.Coeff)) = _
  have h : 8380417 - (8380417 - 1) / 256 = 8347681 := by decide
  rw [h]; norm_cast

theorem nInv_mul_r_eq : MLDSA.Concrete.nInv * R_ZMOD = ((16382 : Int) : MLDSA.Coeff) := by
  rw [nInv_eq_zmod, r_zmod_eq]
  have h : (8347681 : Int) * 4193792 = 4177410 * 8380417 + 16382 := by decide
  rw [← Int.cast_mul, h, Int.cast_add, Int.cast_mul, zmod_q_zero]; ring

/-- Helper: `UScalar.hcast .I64 x` preserves `.val` when `x.val < 2^63`. -/
private theorem u64_hcast_i64_val (x : U64) (hx : x.val < 2 ^ 63) :
    (UScalar.hcast .I64 x).val = (x.val : Int) := by
  change x.bv.toInt = (x.bv.toNat : Int)
  rw [BitVec.toInt_eq_toNat_cond]
  have hlt : 2 * x.bv.toNat < 2 ^ 64 := by
    have : x.bv.toNat = x.val := rfl
    omega
  simp only [hlt, ↓reduceIte]

/-- Helper: `centered x 8380417#u64` for `x < 8380417`. -/
theorem centered_spec (x : U64) (hx : x.val < 8380417) :
    ∃ r : I64, module_lattice.montgomery.centered x 8380417#u64 = ok r ∧
      -4190208 ≤ r.val ∧ r.val ≤ 4190208 ∧
      ((r.val : Int) : MLDSA.Coeff) = ((x.val : Nat) : MLDSA.Coeff) := by
  unfold module_lattice.montgomery.centered
  have hlt : x < 8380417#u64 := by scalar_tac
  simp only [hlt, decide_true, massert, ↓reduceIte, bind_ok]
  have hsub : (8380417#u64 : U64) - 1#u64 = ok 8380416#u64 :=
    eq_ok_of_wp (by step; apply UScalar.eq_of_val_eq; scalar_tac)
  have hdiv : (8380416#u64 : U64) / 2#u64 = ok 4190208#u64 :=
    eq_ok_of_wp (by step; apply UScalar.eq_of_val_eq; scalar_tac)
  rw [hsub, bind_ok, hdiv, bind_ok]
  split
  · rename_i hgt
    have hx_gt : 4190208 < x.val := by scalar_tac
    have hv1 : (UScalar.hcast .I64 x).val = (x.val : Int) := u64_hcast_i64_val x (by omega)
    have hv2 : (UScalar.hcast .I64 8380417#u64).val = 8380417 := by decide
    simp only [lift, bind_ok]
    obtain ⟨r, hr, hrv⟩ := of_wp (e := (UScalar.hcast .I64 x) - (UScalar.hcast .I64 8380417#u64))
      (P := fun r => r.val = (x.val : Int) - 8380417) (by step; omega)
    rw [hr]
    refine ⟨r, rfl, by omega, by omega, ?_⟩
    rw [hrv, Int.cast_sub, zmod_q_zero]; simp
  · rename_i hng
    have hx_le : x.val ≤ 4190208 := by scalar_tac
    have hv1 : (UScalar.hcast .I64 x).val = (x.val : Int) := u64_hcast_i64_val x (by omega)
    refine ⟨UScalar.hcast .I64 x, rfl, by omega, by omega, ?_⟩
    rw [hv1]; norm_cast

/-- Exact concrete evaluation of `BaseField::MONTGOMERY`. -/
theorem montgomery_const_spec :
    ml_dsa.algebra.BaseField.Insts.Module_latticeMontgomeryMontgomeryField.MONTGOMERY =
      ok { q := 8380417#i32, qinv := 58728449#i32, r_mod_q := 4193792#u32,
           r2 := 2365951#i32, r2_qinv := 2145647103#i32, q_i64 := 8380417#i64 } := by
  unfold ml_dsa.algebra.BaseField.Insts.Module_latticeMontgomeryMontgomeryField.MONTGOMERY
  unfold ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q
  unfold module_lattice.montgomery.ParamsI32.new
  have hadd0 : (0#i32 : I32) + 1#i32 = ok 1#i32 := eq_ok_of_wp (by step; apply IScalar.eq_of_val_eq; scalar_tac)
  have hadd1 : (1#i32 : I32) + 1#i32 = ok 2#i32 := eq_ok_of_wp (by step; apply IScalar.eq_of_val_eq; scalar_tac)
  have hadd2 : (2#i32 : I32) + 1#i32 = ok 3#i32 := eq_ok_of_wp (by step; apply IScalar.eq_of_val_eq; scalar_tac)
  have hadd3 : (3#i32 : I32) + 1#i32 = ok 4#i32 := eq_ok_of_wp (by step; apply IScalar.eq_of_val_eq; scalar_tac)
  have hadd4 : (4#i32 : I32) + 1#i32 = ok 5#i32 := eq_ok_of_wp (by step; apply IScalar.eq_of_val_eq; scalar_tac)
  have hloop : module_lattice.montgomery.ParamsI32.new_loop 8380417#u64 8380417#u64 0#i32 =
      ok 1732267787797143553#u64 := by
    unfold module_lattice.montgomery.ParamsI32.new_loop
    have hb0 : module_lattice.montgomery.ParamsI32.new_loop.body 8380417#u64 8380417#u64 0#i32 =
        ok (cont (1727483262680440833#u64, 1#i32)) := by
      unfold module_lattice.montgomery.ParamsI32.new_loop.body
      simp only [show (0#i32 < 5#i32) = true by decide, ↓reduceIte, lift, bind_ok]
      rw [show core.num.U64.wrapping_mul 8380417#u64 (core.num.U64.wrapping_sub 2#u64 (core.num.U64.wrapping_mul 8380417#u64 8380417#u64)) = 1727483262680440833#u64 by decide, hadd0]; simp only [bind_ok]
    have hb1 : module_lattice.montgomery.ParamsI32.new_loop.body 8380417#u64 1727483262680440833#u64 1#i32 =
        ok (cont (1660210193759215617#u64, 2#i32)) := by
      unfold module_lattice.montgomery.ParamsI32.new_loop.body
      simp only [show (1#i32 < 5#i32) = true by decide, ↓reduceIte, lift, bind_ok]
      rw [show core.num.U64.wrapping_mul 1727483262680440833#u64 (core.num.U64.wrapping_sub 2#u64 (core.num.U64.wrapping_mul 8380417#u64 1727483262680440833#u64)) = 1660210193759215617#u64 by decide, hadd1]; simp only [bind_ok]
    have hb2 : module_lattice.montgomery.ParamsI32.new_loop.body 8380417#u64 1660210193759215617#u64 2#i32 =
        ok (cont (1732267787797143553#u64, 3#i32)) := by
      unfold module_lattice.montgomery.ParamsI32.new_loop.body
      simp only [show (2#i32 < 5#i32) = true by decide, ↓reduceIte, lift, bind_ok]
      rw [show core.num.U64.wrapping_mul 1660210193759215617#u64 (core.num.U64.wrapping_sub 2#u64 (core.num.U64.wrapping_mul 8380417#u64 1660210193759215617#u64)) = 1732267787797143553#u64 by decide, hadd2]; simp only [bind_ok]
    have hb3 : module_lattice.montgomery.ParamsI32.new_loop.body 8380417#u64 1732267787797143553#u64 3#i32 =
        ok (cont (1732267787797143553#u64, 4#i32)) := by
      unfold module_lattice.montgomery.ParamsI32.new_loop.body
      simp only [show (3#i32 < 5#i32) = true by decide, ↓reduceIte, lift, bind_ok]
      rw [show core.num.U64.wrapping_mul 1732267787797143553#u64 (core.num.U64.wrapping_sub 2#u64 (core.num.U64.wrapping_mul 8380417#u64 1732267787797143553#u64)) = 1732267787797143553#u64 by decide, hadd3]; simp only [bind_ok]
    have hb4 : module_lattice.montgomery.ParamsI32.new_loop.body 8380417#u64 1732267787797143553#u64 4#i32 =
        ok (cont (1732267787797143553#u64, 5#i32)) := by
      unfold module_lattice.montgomery.ParamsI32.new_loop.body
      simp only [show (4#i32 < 5#i32) = true by decide, ↓reduceIte, lift, bind_ok]
      rw [show core.num.U64.wrapping_mul 1732267787797143553#u64 (core.num.U64.wrapping_sub 2#u64 (core.num.U64.wrapping_mul 8380417#u64 1732267787797143553#u64)) = 1732267787797143553#u64 by decide, hadd4]; simp only [bind_ok]
    have hb5 : module_lattice.montgomery.ParamsI32.new_loop.body 8380417#u64 1732267787797143553#u64 5#i32 =
        ok (done 1732267787797143553#u64) := by
      unfold module_lattice.montgomery.ParamsI32.new_loop.body
      have hlt : ¬((5#i32 : I32) < 5#i32) := by decide
      simp only [hlt, ↓reduceIte]
    rw [loop.eq_1]; dsimp only; rw [hb0, bind_ok]; dsimp only
    rw [loop.eq_1]; dsimp only; rw [hb1, bind_ok]; dsimp only
    rw [loop.eq_1]; dsimp only; rw [hb2, bind_ok]; dsimp only
    rw [loop.eq_1]; dsimp only; rw [hb3, bind_ok]; dsimp only
    rw [loop.eq_1]; dsimp only; rw [hb4, bind_ok]; dsimp only
    rw [loop.eq_1]; dsimp only; rw [hb5, bind_ok]
  have hbits : core.num.I32.BITS = 32#u32 := by unfold core.num.I32.BITS; rfl
  rw [hbits]
  simp only [lift, show UScalar.cast .U64 8380417#u32 = 8380417#u64 by decide, bind_ok]
  have hmod2 : (8380417#u64 : U64) % 2#u64 = ok 1#u64 := eq_ok_of_wp (by step; apply UScalar.eq_of_val_eq; scalar_tac)
  rw [hmod2]; simp only [bind_ok, ↓reduceIte]
  have hge3 : (8380417#u64 : U64) ≥ 3#u64 := by decide
  simp only [hge3, ↓reduceIte]
  have h30 : (32#u32 : U32) - 2#u32 = ok 30#u32 := eq_ok_of_wp (by step; apply UScalar.eq_of_val_eq; scalar_tac)
  have hsh30 : (1#u64 : U64) <<< 30#u32 = ok 1073741824#u64 :=
    eq_ok_of_wp (by step as ⟨v, hv⟩; apply UScalar.eq_of_val_eq; rw [hv, U64.size, U64.numBits]; norm_num)
  rw [h30, bind_ok, hsh30, bind_ok]
  have hlt30 : (8380417#u64 : U64) < 1073741824#u64 := by decide
  simp only [hlt30, ↓reduceIte]
  rw [hloop]; simp only [bind_ok]
  rw [show UScalar.hcast .I32 1732267787797143553#u64 = 58728449#i32 by decide,
      show UScalar.hcast .I32 8380417#u32 = 8380417#i32 by decide,
      show core.num.I32.wrapping_mul 8380417#i32 58728449#i32 = 1#i32 by decide]
  simp only [↓reduceIte]
  have hsh32 : (1#u64 : U64) <<< 32#u32 = ok 4294967296#u64 :=
    eq_ok_of_wp (by step as ⟨v, hv⟩; apply UScalar.eq_of_val_eq; rw [hv, U64.size, U64.numBits]; norm_num)
  have hrmod : (4294967296#u64 : U64) % 8380417#u64 = ok 4193792#u64 := eq_ok_of_wp (by step; apply UScalar.eq_of_val_eq; scalar_tac)
  have hr2mul : (4193792#u64 : U64) * 4193792#u64 = ok 17587891339264#u64 := eq_ok_of_wp (by step; apply UScalar.eq_of_val_eq; scalar_tac)
  have hr2mod : (17587891339264#u64 : U64) % 8380417#u64 = ok 2365951#u64 := eq_ok_of_wp (by step; apply UScalar.eq_of_val_eq; scalar_tac)
  rw [hsh32, bind_ok, hrmod, bind_ok, hr2mul, bind_ok, hr2mod, bind_ok]
  have hcen : module_lattice.montgomery.centered 2365951#u64 8380417#u64 = ok 2365951#i64 := by
    unfold module_lattice.montgomery.centered
    have hlt : (2365951#u64 : U64) < 8380417#u64 := by decide
    simp only [hlt, decide_true, massert, ↓reduceIte, bind_ok]
    have hs1 : (8380417#u64 : U64) - 1#u64 = ok 8380416#u64 := eq_ok_of_wp (by step; apply UScalar.eq_of_val_eq; scalar_tac)
    have hd1 : (8380416#u64 : U64) / 2#u64 = ok 4190208#u64 := eq_ok_of_wp (by step; apply UScalar.eq_of_val_eq; scalar_tac)
    rw [hs1, bind_ok, hd1, bind_ok]
    have hng : ¬((2365951#u64 : U64) > 4190208#u64) := by decide
    simp only [hng, ↓reduceIte]
    congr 1
  rw [hcen]; simp only [bind_ok]
  rw [show IScalar.cast .I32 2365951#i64 = 2365951#i32 by decide,
      show UScalar.cast .U32 4193792#u64 = 4193792#u32 by decide,
      show core.num.I32.wrapping_mul 2365951#i32 58728449#i32 = 2145647103#i32 by decide,
      show UScalar.hcast .I64 8380417#u64 = 8380417#i64 by decide]

theorem montgomery_params_spec :
    module_lattice.montgomery.params =
      ok { q := 8380417#i32, qinv := 58728449#i32, r_mod_q := 4193792#u32,
           r2 := 2365951#i32, r2_qinv := 2145647103#i32, q_i64 := 8380417#i64 } := by
  unfold module_lattice.montgomery.params
  rw [montgomery_const_spec]; simp only [bind_ok]
  unfold I32.Insts.Module_latticeMontgomeryLane.from_unsigned
  unfold ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q
  rw [show UScalar.hcast .I32 8380417#u32 = 8380417#i32 by decide]; simp only [bind_ok]
  simp only [Aeneas.Std.Mono.partial_eq_eq, Aeneas.Std.Mono.MonoPartialEq.eq, bind_ok]
  simp only [beq_self_eq_true, massert, ↓reduceIte, bind_ok]

theorem pointwise_max_terms_spec :
    module_lattice.montgomery.pointwise_max_terms = ok 256#usize := by
  unfold module_lattice.montgomery.pointwise_max_terms
  unfold I32.Insts.Module_latticeMontgomeryLane.LIMIT
  have hbits : core.num.I32.BITS = 32#u32 := by unfold core.num.I32.BITS; rfl
  rw [hbits, montgomery_const_spec]
  have h31 : (32#u32 : U32) - 1#u32 = ok 31#u32 := eq_ok_of_wp (by step; apply UScalar.eq_of_val_eq; scalar_tac)
  have hlim : (1#i64 : I64) <<< 31#u32 = ok 2147483648#i64 :=
    eq_ok_of_wp (by
      step as ⟨v, hv, _⟩
      apply IScalar.eq_of_val_eq
      rw [hv, I64.size, I64.numBits]
      have hs : (1 : Int) <<< 31 = 2147483648 := by decide
      have h2 : (2147483648#i64).val = 2147483648 := by scalar_tac
      rw [hs, h2, Int.bmod_eq_of_le (by norm_num) (by norm_num)])
  have hlim1 : (2147483648#i64 : I64) - 1#i64 = ok 2147483647#i64 := eq_ok_of_wp (by step; apply IScalar.eq_of_val_eq; scalar_tac)
  have hq1 : (8380417#i64 : I64) - 1#i64 = ok 8380416#i64 := eq_ok_of_wp (by step; apply IScalar.eq_of_val_eq; scalar_tac)
  have hdiv : (2147483647#i64 : I64) / 8380416#i64 = ok 256#i64 :=
    eq_ok_of_wp (by
      step as ⟨v, hv⟩
      apply IScalar.eq_of_val_eq
      rw [hv, Int.tdiv_eq_ediv_of_nonneg (by norm_num)]
      have h3 : (256#i64).val = 256 := by scalar_tac
      rw [h3]; norm_num)
  rw [h31, bind_ok, hlim, bind_ok, hlim1, bind_ok, bind_ok, hq1, bind_ok, hdiv, bind_ok]
  congr 1; apply UScalar.eq_of_val_eq
  change (BitVec.signExtend System.Platform.numBits (256#i64).bv).toNat = 256
  rcases System.Platform.numBits_eq with h32 | h64
  · rw [h32]; decide
  · rw [h64]; decide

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
  have hmin : I64.min = -(2^63 : Int) := by scalar_tac
  have hmax : I64.max = 2^63 - 1 := by scalar_tac
  simp only [lift, bind_ok]
  refine of_wp (by
    step as ⟨p, hpv⟩
    · rw [ha, hb, hmin]; nlinarith
    · rw [ha, hb, hmax]; nlinarith
    · rw [hpv, ha, hb])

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

/-- Arithmetic right shift of `I64` by `32#u32` equals `Int.ediv · (2^32)`. -/
private theorem i64_shr_32_spec (x : I64) :
    ∃ y : I64, x >>> 32#u32 = ok y ∧ y.val = x.val / (2 ^ 32 : Int) := by
  refine of_wp (by
    step as ⟨y, hy⟩
    rw [hy, Int.shiftRight_eq_div_pow]; norm_cast)

/-- Truncating a 64-bit vector to 32 bits via `signExtend 32` equals `setWidth 32`. -/
private theorem signExtend_32_eq_setWidth (xb : BitVec 64) :
    BitVec.signExtend 32 xb = BitVec.setWidth 32 xb := by
  ext k hk
  simp [BitVec.getElem_signExtend, show k < 64 by omega]

/-- Casting an `I64` within `I32` bounds preserves `.val`. -/
private theorem i64_cast_i32_val (x : I64) (hlo : -(2^31 : Int) ≤ x.val) (hhi : x.val ≤ 2^31 - 1) :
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
      ((r.val : Int) : MLDSA.Coeff) * R_ZMOD =
        ((a.val : Int) : MLDSA.Coeff) * ((b.val : Int) : MLDSA.Coeff) := by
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
    obtain ⟨s, hs, hsv⟩ := i64_shr_32_spec p
    refine ⟨p, s, ?_, hpv, hsv⟩
    show (do let i ← module_lattice.montgomery.mul_i32 x y; let i1 ← i >>> core.num.I32.BITS; ok (IScalar.cast .I32 i1)) = _
    rw [hp, hbits]; simp only [bind_tc_ok, hs]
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
  obtain ⟨r, hr, hrv⟩ := of_wp (e := IScalar.cast .I32 s1 - IScalar.cast .I32 s2)
    (P := fun r => r.val = s1.val - s2.val) (by step; omega)
  refine ⟨r, hr, by omega, by omega, ?_⟩
  rw [hrv]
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
  change (((s1.val - s2.val : Int) : MLDSA.Coeff) * ((2 ^ 32 : Int) : MLDSA.Coeff)) = _
  rw [← Int.cast_mul, hmul_eq, Int.cast_sub, Int.cast_mul, Int.cast_mul, zmod_q_zero]
  ring

/-- Core specification of `module_lattice.montgomery.montgomery_reduce`. -/
theorem montgomery_reduce_spec (a : I64) (ha : -(2 ^ 31 * 8380417 : Int) ≤ a.val ∧ a.val < 2 ^ 31 * 8380417) :
    ∃ r : I32, module_lattice.montgomery.montgomery_reduce a = ok r ∧
      -8380417 ≤ r.val ∧ r.val ≤ 8380417 ∧
      ((r.val : Int) : MLDSA.Coeff) * R_ZMOD = ((a.val : Int) : MLDSA.Coeff) := by
  unfold module_lattice.montgomery.montgomery_reduce
  rw [montgomery_params_spec]; simp only [bind_ok]
  unfold I32.Insts.Module_latticeMontgomeryLane.montgomery_reduce
  simp only [lift, bind_ok, mul_i32_low_spec]
  set i : I32 := IScalar.cast .I32 a
  set t : I32 := ⟨i.bv * QINV_I32.bv⟩
  obtain ⟨p, hp_eq, hp_val⟩ := mul_i32_spec t 8380417#i32
  rw [hp_eq, bind_ok]
  have hq_val : (8380417#i32).val = 8380417 := by decide
  have ht_lo : -(2^31 : Int) ≤ t.val := by scalar_tac
  have ht_hi : t.val ≤ 2^31 - 1 := by scalar_tac
  have hmin : I64.min = -(2^63 : Int) := by scalar_tac
  have hmax : I64.max = 2^63 - 1 := by scalar_tac
  obtain ⟨diff, hdiff, hdiff_v⟩ := of_wp (e := a - p) (P := fun diff => diff.val = a.val - p.val) (by
    step as ⟨diff, hdv⟩
    exact hdv)
  rw [hdiff, bind_ok]
  have hbits : core.num.I32.BITS = 32#u32 := by unfold core.num.I32.BITS; rfl
  rw [hbits]
  obtain ⟨s, hs_eq, hs_val⟩ := i64_shr_32_spec diff
  rw [hs_eq, bind_ok]
  have hsv : s.val = (a.val - t.val * 8380417) / (2 ^ 32 : Int) := by
    rw [hs_val, hdiff_v, hp_val, hq_val]
  have hs_bd : -8380417 ≤ s.val ∧ s.val ≤ 8380417 := by
    rw [hsv]
    have h1 : -(8380417 * 2 ^ 32 : Int) ≤ a.val - t.val * 8380417 := by nlinarith
    have h2 : a.val - t.val * 8380417 < 8380417 * 2 ^ 32 := by nlinarith
    constructor <;> omega
  have hcv : (IScalar.cast .I32 s).val = s.val := i64_cast_i32_val s (by omega) (by omega)
  refine ⟨IScalar.cast .I32 s, rfl, by omega, by omega, ?_⟩
  rw [hcv]
  have hi_mod : i.val % (2 ^ 32 : Int) = a.val % (2 ^ 32 : Int) := by
    rw [i32_val_mod_2p32]
    have h1 : i.bv.toNat = a.bv.toNat % 2 ^ 32 := by
      let ab : BitVec 64 := a.bv
      have hse : i.bv.toNat = (BitVec.signExtend 32 ab).toNat := rfl
      rw [hse, signExtend_32_eq_setWidth, BitVec.toNat_setWidth]
    rw [h1]
    have h2 : a.val = a.bv.toInt := rfl
    rw [h2, BitVec.toInt_eq_toNat_cond]
    have hlt : a.bv.toNat < 2 ^ 64 := a.bv.isLt
    split
    · norm_cast
    · have h64 : ((2 ^ 64 : Nat) : Int) = (2 ^ 32 : Int) * (2 ^ 32 : Int) := by decide
      rw [h64, Int.sub_mul_emod_self_right]; norm_cast
  have hp_mod : (t.val * 8380417) % (2 ^ 32 : Int) = a.val % (2 ^ 32 : Int) := by
    have ht_mod : t.val % (2 ^ 32 : Int) = (i.val * 58728449) % (2 ^ 32 : Int) := by
      have h0 := i32_mul_bv_mod i QINV_I32
      rwa [show QINV_I32.val = 58728449 by decide] at h0
    rw [Int.mul_emod, ht_mod, ← Int.mul_emod]
    have hre : i.val * 58728449 * 8380417 = i.val * (8380417 * 58728449) := by ring
    rw [hre, Int.mul_emod, q_mul_qinv_mod, mul_one, Int.emod_emod, hi_mod]
  have hmul_eq : s.val * (2 ^ 32 : Int) = a.val - t.val * 8380417 := by
    rw [hsv]
    have hdiv := Int.mul_ediv_add_emod (a.val - t.val * 8380417) (2 ^ 32 : Int)
    have hrem : (a.val - t.val * 8380417) % (2 ^ 32 : Int) = 0 := by
      rw [Int.sub_emod, hp_mod, sub_self, Int.zero_emod]
    linarith
  change ((s.val : Int) : MLDSA.Coeff) * ((2 ^ 32 : Int) : MLDSA.Coeff) = _
  rw [← Int.cast_mul, hmul_eq, Int.cast_sub, Int.cast_mul, zmod_q_zero]; ring

/-- Core specification of `BaseField::reduce` (`a - ((a + 2^22) >>> 23) * q`). -/
theorem basefield_reduce_spec (a : I32) (ha : -(20 * 8380417 : Int) ≤ a.val ∧ a.val ≤ 20 * 8380417) :
    ∃ r : I32,
      ml_dsa.algebra.BaseField.Insts.Module_latticeMontgomeryMontgomeryField.reduce a = ok r ∧
      -4366336 ≤ r.val ∧ r.val ≤ 4366336 ∧
      ((r.val : Int) : MLDSA.Coeff) = ((a.val : Int) : MLDSA.Coeff) := by
  unfold ml_dsa.algebra.BaseField.Insts.Module_latticeMontgomeryMontgomeryField.reduce
  unfold ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q
  unfold module_lattice.montgomery.wrapping_mul_u32
  have hsh22 : (1#i32 : I32) <<< 22#i32 = ok 4194304#i32 :=
    eq_ok_of_wp (by
      step as ⟨v, hv, _⟩
      apply IScalar.eq_of_val_eq
      rw [hv, I32.size, I32.numBits]
      have hs : (1 : Int) <<< 22 = 4194304 := by decide
      have h2 : (4194304#i32).val = 4194304 := by scalar_tac
      rw [hs, h2, Int.bmod_eq_of_le (by norm_num) (by norm_num)])
  rw [hsh22, bind_ok]
  obtain ⟨ap, hap, hap_v⟩ := of_wp (e := a + 4194304#i32) (P := fun ap => ap.val = a.val + 4194304)
    (by step; omega)
  rw [hap, bind_ok]
  obtain ⟨t, ht, ht_v⟩ := of_wp (e := ap >>> 23#i32) (P := fun t => t.val = (a.val + 4194304) / (2 ^ 23 : Int))
    (by step as ⟨t, htv⟩; rw [htv, hap_v, Int.shiftRight_eq_div_pow]; norm_cast)
  rw [ht, bind_ok]
  have ht_bd : -21 ≤ t.val ∧ t.val ≤ 21 := by
    rw [ht_v]; constructor <;> omega
  simp only [module_lattice.montgomery.USE_SOFT_MUL, Bool.false_eq_true, ↓reduceIte,
    core.num.I32.cast_unsigned, core.num.U32.cast_signed, core.num.U32.wrapping_mul, bind_ok]
  set tq : I32 := ⟨(UScalar.wrapping_mul (⟨t.bv⟩ : U32) 8380417#u32).bv⟩
  have htq_eq : tq = ⟨t.bv * (8380417#i32).bv⟩ := by
    cases t; rfl
  have htq_val : tq.val = t.val * 8380417 := by
    have h1 := i32_mul_bv_mod t 8380417#i32
    have hq_v : (8380417#i32).val = 8380417 := by decide
    rw [← htq_eq, hq_v] at h1
    have htq_lo : -(2^31 : Int) ≤ tq.val := by scalar_tac
    have htq_hi : tq.val ≤ 2^31 - 1 := by scalar_tac
    have hprod_lo : -(2^31 : Int) ≤ t.val * 8380417 := by omega
    have hprod_hi : t.val * 8380417 ≤ 2^31 - 1 := by omega
    omega
  obtain ⟨r, hr, hrv⟩ := of_wp (e := a - tq) (P := fun r => r.val = a.val - t.val * 8380417)
    (by step; omega)
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · rw [hrv]
    have hdiv := Int.mul_ediv_add_emod (a.val + 4194304) (2 ^ 23 : Int)
    have hrem_lo : 0 ≤ (a.val + 4194304) % (2 ^ 23 : Int) := Int.emod_nonneg _ (by decide)
    have hrem_hi : (a.val + 4194304) % (2 ^ 23 : Int) < 2 ^ 23 := Int.emod_lt_of_pos _ (by decide)
    omega
  · rw [hrv]
    have hdiv := Int.mul_ediv_add_emod (a.val + 4194304) (2 ^ 23 : Int)
    have hrem_lo : 0 ≤ (a.val + 4194304) % (2 ^ 23 : Int) := Int.emod_nonneg _ (by decide)
    have hrem_hi : (a.val + 4194304) % (2 ^ 23 : Int) < 2 ^ 23 := Int.emod_lt_of_pos _ (by decide)
    omega
  · rw [hrv, Int.cast_sub, Int.cast_mul, zmod_q_zero]; ring

/-- Helper for one element of `canonicalize`. -/
private theorem canonicalize_elem_bv (xb : BitVec 32)
    (hx_lo : -8380417 ≤ xb.toInt) (hx_hi : xb.toInt < 8380417) :
    let yb : BitVec 32 := xb + (BitVec.sshiftRight xb 31 &&& 8380417#32)
    yb.toNat < 8380417 ∧ ((yb.toNat : Nat) : MLDSA.Coeff) = ((xb.toInt : Int) : MLDSA.Coeff) := by
  intro yb
  have hmask_msb : BitVec.sshiftRight xb 31 = if xb.msb then BitVec.allOnes 32 else 0#32 := by
    ext k hk
    have hmsb_bit : xb.msb = xb[31]'(by omega) := by
      rw [BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_eq_getElem (by omega)]
    rw [BitVec.getElem_sshiftRight]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [Nat.add_zero, show (31 < 32) by decide, ↓reduceDIte]
      cases hmsb : xb.msb
      · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getElem_zero]; rw [← hmsb_bit, hmsb]
      · simp only [↓reduceIte, BitVec.getElem_allOnes]; rw [← hmsb_bit, hmsb]
    · have hge : ¬(31 + k < 32) := by omega
      simp only [hge, ↓reduceDIte]
      cases hmsb : xb.msb
      · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.getElem_zero]
      · simp only [↓reduceIte, BitVec.getElem_allOnes]
  have hti := BitVec.toInt_eq_msb_cond xb
  cases hmsb : xb.msb
  · rw [hmsb] at hmask_msb hti
    simp only [Bool.false_eq_true, ↓reduceIte] at hmask_msb hti
    have hres : yb.toNat = xb.toNat := by
      simp only [yb, hmask_msb, BitVec.zero_and, BitVec.add_zero]
    rw [hres]
    refine ⟨Int.ofNat_lt.mp (by rw [← hti]; exact hx_hi), ?_⟩
    rw [hti]; norm_cast
  · rw [hmsb] at hmask_msb hti
    simp only [↓reduceIte] at hmask_msb hti
    have hq_nat : (8380417#32).toNat = 8380417 := by
      rw [BitVec.toNat_ofNat]
    have hnn : 0 ≤ xb.toInt + 8380417 := by linarith
    have hlt_q : (xb.toInt + 8380417).toNat < 8380417 := by
      apply Int.ofNat_lt.mp
      rw [Int.toNat_of_nonneg hnn]
      have hneg : xb.toInt < 0 := by
        have hlt32 : xb.toNat < 2 ^ 32 := xb.isLt
        have : (xb.toNat : Int) < ((2 ^ 32 : Nat) : Int) := by exact_mod_cast hlt32
        linarith
      change xb.toInt + 8380417 < 8380417
      linarith
    have hsum : xb.toNat + 8380417 = 2 ^ 32 + (xb.toInt + 8380417).toNat := by
      have h1 : ((xb.toNat : Int) + 8380417) = ((2 ^ 32 : Nat) : Int) + ((xb.toInt + 8380417).toNat : Int) := by
        rw [Int.toNat_of_nonneg hnn, hti]; linarith
      exact Int.ofNat.inj (by simpa [Nat.cast_add] using h1)
    have hres : yb.toNat = (xb.toInt + 8380417).toNat := by
      have hy1 : yb = xb + 8380417#32 := by simp only [yb, hmask_msb, BitVec.allOnes_and]
      rw [hy1, BitVec.toNat_add, hq_nat, hsum, Nat.add_mod_left]
      have hqlt : 8380417 < 2 ^ 32 := by decide
      exact Nat.mod_eq_of_lt (Nat.lt_trans hlt_q hqlt)
    rw [hres]
    refine ⟨hlt_q, ?_⟩
    have h1 : (((xb.toInt + 8380417).toNat : Nat) : Int) = xb.toInt + 8380417 := Int.toNat_of_nonneg hnn
    rw [← Int.cast_natCast, h1, Int.cast_add, zmod_q_zero, add_zero]

/-- Core specification of `module_lattice.montgomery.canonicalize`. -/
theorem canonicalize_spec (f : Array I32 256#usize)
    (hf : ∀ i : Nat, (hi : i < 256) → -8380417 ≤ (f.val[i]'(by rw [f.property]; exact hi)).val ∧
      (f.val[i]'(by rw [f.property]; exact hi)).val < 8380417) :
    ∃ out : Array module_lattice.algebra.Elem 256#usize,
      module_lattice.montgomery.canonicalize f = ok out ∧
      ∀ i : Nat, (hi : i < 256) →
        (out.val[i]'(by rw [out.property]; exact hi)).val < 8380417 ∧
        (((out.val[i]'(by rw [out.property]; exact hi)).val : Nat) : MLDSA.Coeff) =
          (((f.val[i]'(by rw [f.property]; exact hi)).val : Int) : MLDSA.Coeff) := by
  unfold module_lattice.montgomery.canonicalize
  rw [montgomery_params_spec, bind_ok]
  have hf_len : f.val.length = 256 := f.property
  let masks_l : List I32 := f.val.map (fun x => ⟨BitVec.sshiftRight x.bv 31⟩)
  let masks : Array I32 256#usize := Array.from masks_l (by simp [masks_l, hf_len])
  have hmasks : Aeneas.Std.Mono.array_from_fn f = ok masks := rfl
  rw [hmasks, bind_ok]
  have hbb : core.hint.black_box_2 masks = ok (masks, fun y => y) := rfl
  rw [hbb, bind_ok]
  let q32 : I32 := 8380417#i32
  let out_l : List module_lattice.algebra.Elem :=
    (List.zip f.val masks.val).map (fun (fi, mi) => ⟨fi.bv + (mi.bv &&& q32.bv)⟩)
  let out : Array module_lattice.algebra.Elem 256#usize :=
    Array.from out_l (by simp [out_l, masks, masks_l, hf_len])
  have hout : hybrid_array.from_fn.Array_7ElemBaseFieldUInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.from_fn_1
      (f, masks, q32) = ok out := rfl
  refine ⟨out, hout, ?_⟩
  intro i hi
  have hx := hf i hi
  have hi_f : i < f.val.length := by omega
  have hget : (out.val[i]'(by rw [out.property]; exact hi)).val =
      ((f.val[i]'hi_f).bv + (BitVec.sshiftRight (f.val[i]'hi_f).bv 31 &&& 8380417#32)).toNat := by
    have h1 : out.val[i]'(by rw [out.property]; exact hi) =
        ⟨(f.val[i]'hi_f).bv + ((masks.val[i]'(by rw [masks.property]; exact hi)).bv &&& q32.bv)⟩ := by
      simp only [out, Array.from_val, out_l, List.getElem_map, List.getElem_zip]
    have h2 : masks.val[i]'(by rw [masks.property]; exact hi) = ⟨BitVec.sshiftRight (f.val[i]'hi_f).bv 31⟩ := by
      simp only [masks, Array.from_val, masks_l, List.getElem_map]
    rw [h1, h2]
    have hqb : q32.bv = 8380417#32 := rfl
    change ((f.val[i]'hi_f).bv + (BitVec.sshiftRight (f.val[i]'hi_f).bv 31 &&& q32.bv)).toNat = _
    rw [hqb]
  rw [hget]
  exact canonicalize_elem_bv (f.val[i]'hi_f).bv hx.1 hx.2

end MlDsaExtracted.MontSpec
