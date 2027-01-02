import Release.Portable
import Spec.Fips204

open Aeneas Aeneas.Std Result ControlFlow ml_dsa_gate_a
open ml_dsa.ntt.kernel module_lattice.algebra module_lattice.montgomery

namespace MlRelease
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

theorem transform_parameters :
    ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q.val = Spec.Ntt.q ∧
    ZETAS = (do
      let p ← ml_dsa.algebra.BaseField.Insts.Module_latticeMontgomeryMontgomeryField.MONTGOMERY
      ZetasI32256.new p (⟨BitVec.ofNat 32 Spec.Ntt.zeta⟩ : U32)) := by
  unfold ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q ZETAS
  exact ⟨rfl, rfl⟩

theorem montgomery_constants :
    ml_dsa.algebra.BaseField.Insts.Module_latticeMontgomeryMontgomeryField.MONTGOMERY =
      ok { q := 8380417#i32, qinv := 58728449#i32, r_mod_q := 4193792#u32,
           r2 := 2365951#i32, r2_qinv := 2145647103#i32, q_i64 := 8380417#i64 } := by
  have h : ParamsI32.new_loop 8380417#u64 8380417#u64 0#i32 = ok 1732267787797143553#u64 := by
    unfold ParamsI32.new_loop
    have h0 : ParamsI32.new_loop.body 8380417#u64 8380417#u64 0#i32 =
        ok (cont (1727483262680440833#u64, 1#i32)) := by
      simp only [ParamsI32.new_loop.body, show (0#i32 < 5#i32) = true by decide,
        ↓reduceIte, lift, bind_ok]
      rfl
    rw [loop.eq_1]; dsimp only; rw [h0, bind_ok]; dsimp only
    have h1 : ParamsI32.new_loop.body 8380417#u64 1727483262680440833#u64 1#i32 =
        ok (cont (1660210193759215617#u64, 2#i32)) := by
      simp only [ParamsI32.new_loop.body, show (1#i32 < 5#i32) = true by decide,
        ↓reduceIte, lift, bind_ok]
      rfl
    rw [loop.eq_1]; dsimp only; rw [h1, bind_ok]; dsimp only
    have h2 : ParamsI32.new_loop.body 8380417#u64 1660210193759215617#u64 2#i32 =
        ok (cont (1732267787797143553#u64, 3#i32)) := by
      simp only [ParamsI32.new_loop.body, show (2#i32 < 5#i32) = true by decide,
        ↓reduceIte, lift, bind_ok]
      rfl
    rw [loop.eq_1]; dsimp only; rw [h2, bind_ok]; dsimp only
    have h3 : ParamsI32.new_loop.body 8380417#u64 1732267787797143553#u64 3#i32 =
        ok (cont (1732267787797143553#u64, 4#i32)) := by
      simp only [ParamsI32.new_loop.body, show (3#i32 < 5#i32) = true by decide,
        ↓reduceIte, lift, bind_ok]
      rfl
    rw [loop.eq_1]; dsimp only; rw [h3, bind_ok]; dsimp only
    have h4 : ParamsI32.new_loop.body 8380417#u64 1732267787797143553#u64 4#i32 =
        ok (cont (1732267787797143553#u64, 5#i32)) := by
      simp only [ParamsI32.new_loop.body, show (4#i32 < 5#i32) = true by decide,
        ↓reduceIte, lift, bind_ok]
      rfl
    rw [loop.eq_1]; dsimp only; rw [h4, bind_ok]; dsimp only
    have h5 : ParamsI32.new_loop.body 8380417#u64 1732267787797143553#u64 5#i32 =
        ok (done 1732267787797143553#u64) := by
      simp only [ParamsI32.new_loop.body, show (5#i32 < 5#i32) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
    rw [loop.eq_1]; dsimp only; rw [h5, bind_ok]
  unfold ml_dsa.algebra.BaseField.Insts.Module_latticeMontgomeryMontgomeryField.MONTGOMERY
    ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q ParamsI32.new
  simp only [lift, bind_ok]
  rw [show core.num.I32.BITS = 32#u32 by unfold core.num.I32.BITS; rfl]
  erw [h]
  simp only [bind_ok]
  have he : (UScalar.cast .U64 8380417#u32 % 2#u64 : Result U64) = ok 1#u64 := by rfl
  rw [he, bind_ok]
  simp only [↓reduceIte, show UScalar.cast .U64 8380417#u32 ≥ 3#u64 by decide,
    show UScalar.cast .U64 8380417#u32 < U64.wrapping_shl 1#u64 (U32.wrapping_sub 32#u32 2#u32) by decide,
    show core.num.I32.wrapping_mul (UScalar.hcast .I32 8380417#u32)
      (UScalar.hcast .I32 1732267787797143553#u64) = 1#i32 by decide]
  have hr : (4294967296#u64 % 8380417#u64 : Result U64) = ok 4193792#u64 := by rfl
  have hs : (17587891339264#u64 % 8380417#u64 : Result U64) = ok 2365951#u64 := by rfl
  rw [show U64.wrapping_shl 1#u64 32#u32 = 4294967296#u64 by decide,
    show UScalar.cast .U64 8380417#u32 = 8380417#u64 by decide, hr, bind_ok,
    show U64.wrapping_mul 4193792#u64 4193792#u64 = 17587891339264#u64 by decide, hs, bind_ok]
  simp only [centered, show 2365951#u64 < 8380417#u64 by decide, decide_true, massert,
    ↓reduceIte, lift, bind_ok]
  have hd : (8380416#u64 / 2#u64 : Result U64) = ok 4190208#u64 := by rfl
  rw [show U64.wrapping_sub 8380417#u64 1#u64 = 8380416#u64 by decide, hd, bind_ok,
    ite_eq_right (show ¬ 2365951#u64 > 4190208#u64 by decide), bind_ok]
  rfl

theorem row_limit : pointwise_max_terms = ok 256#usize := by
  unfold pointwise_max_terms
  rw [montgomery_constants]
  have h : IScalar.hcast .Usize 256#i64 = 256#usize := by
    apply UScalar.eq_of_val_eq
    change (BitVec.signExtend System.Platform.numBits (256#i64).bv).toNat = 256
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> decide
  have hlim : I32.Insts.Module_latticeMontgomeryLane.LIMIT = ok 2147483648#i64 := by
    unfold I32.Insts.Module_latticeMontgomeryLane.LIMIT core.num.I32.BITS
    erw [show (32#u32 - 1#u32 : Result U32) = ok 31#u32 by rfl, bind_ok]
    rfl
  simp only [hlim, bind_ok, lift]
  have hd : (2147483647#i64 / 8380416#i64 : Result I64) = ok 256#i64 := by
    suffices Aeneas.Std.WP.spec (2147483647#i64 / 8380416#i64 : Result I64) (· = 256#i64) by
      cases he : (2147483647#i64 / 8380416#i64 : Result I64) with
      | ret v => rw [he] at this; exact congrArg Result.ok ((Std.WP.spec_ok v).mp this)
      | vis ev k => rw [he] at this; exact False.elim ((Std.WP.spec_vis ev k).mp this)
      | div => rw [he] at this; exact False.elim (Std.WP.spec_div.mp this)
    step as ⟨v, hv⟩
    apply IScalar.eq_of_val_eq
    rw [hv, Int.tdiv_eq_ediv_of_nonneg (by norm_num)]
    norm_num
  erw [hd, bind_ok, h]

open ml_dsa.algebra.BaseField.Insts.Module_latticeNttNttFieldUInt_26UInt_27UInt_28UInt_21UInt_22UInt_23UInt_24UInt_25UInt_10UTermB1B0B0B0B0B0B0B0B0

theorem forward_portable (f : Polynomial) (out : NttPolynomial) :
    forward_into f out = (do
      let z ← ZETAS
      let a ← ntt f z
      ok a) := by
  simp only [forward_into, has_avx512, has_avx2, bind_ok, Bool.false_eq_true, ↓reduceIte]
  rfl

theorem row_portable (a b : Slice NttPolynomial)
    (minus : Option (NttPolynomial × NttPolynomial)) (out : Polynomial)
    (ha : a.val.length = Spec.Fips204.mlDsa65.l) (hb : b.val.length = Spec.Fips204.mlDsa65.l) :
    dot_minus_ntt_inverse a b minus out = (do
      let p ← wide.dot_minus a b minus
      let z ← ZETAS
      let v ← ntt_inverse p z
      ok v) := by
  have e : a.len = b.len := by apply UScalar.eq_of_val_eq; simp [Slice.len, ha, hb]
  have ha' : a.len.val = 5 := by simp [Slice.len, ha]; rfl
  have hw : a.len ≤ wide.TERMS := by unfold wide.TERMS; change a.len.val ≤ 15; omega
  have hn : a.len ≤ 256#usize := by change a.len.val ≤ 256; omega
  have hcheck : assert_row_bound a b = ok () := by
    simp only [assert_row_bound, ite_eq_left e, bind_ok, row_limit, ite_eq_left hn]
  have hd : dot_minus_portable a b minus = wide.dot_minus a b minus := by
    simp only [dot_minus_portable, ite_eq_left e, ite_eq_left hw]
  cases minus <;> simp only [dot_minus_ntt_inverse, hcheck, bind_ok, has_avx512, has_avx2,
    Bool.false_eq_true, ↓reduceIte] <;> rw [hd] <;> rfl

end MlRelease
