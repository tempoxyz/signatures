import MlDsaExtracted.Funs
import MlDsaExtracted.VcvioEncodingBridge
import MlDsaExtracted.DecodeSpec
import MlDsaExtracted.SigDecodeSpec
import LatticeCrypto.MLDSA.Concrete.Rounding

/-!
# Extracted ML-DSA-65 `use_hint` refinement against VCVio (Step 4)

Proves bottom-up over the Aeneas-extracted Rust MIR:
1. `high_bits_array_inline_spec`: `ml_dsa.algebra.high_bits_array_inline` on canonical
   polynomials equals VCVio's `MLDSA.Concrete.highBitsCoeff _ 261888`.
2. `decompose_array_inline_spec`: `ml_dsa.algebra.decompose_array_inline` agrees with
   VCVio's `MLDSA.Concrete.decomposeCoeff _ 261888`.
3. `use_hint_polynomial_refines_vcvio`: `ml_dsa.hint.use_hint_polynomial` (for both
   portable and AVX2 dispatch branches) agrees with `MLDSA.Concrete.useHint MLDSA.mldsa65`.
4. `hint_use_hint_refines_vcvio`: `ml_dsa.hint.Hint_1MlDsa65.use_hint` is panic-free on
   canonical 6-vectors, produces coefficients `< 16`, and agrees coordinatewise with
   `MLDSA.Concrete.useHint MLDSA.mldsa65`.
-/

open Aeneas Aeneas.Std Result ControlFlow
open ml_dsa_extract_harness
open MLDSA MLDSA.Concrete
open MlDsaExtracted.VcvioEncodingBridge
open MlDsaExtracted.DecodeSpec
open MlDsaExtracted.SigDecodeSpec

namespace MlDsaExtracted.UseHintSpec

/-! ## Local helpers -/

private theorem loop_step_done {α β : Type} {f : α → Result (ControlFlow α β)} {a : α} {b : β}
    (h : f a = ok (done b)) : loop f a = ok b := by
  rw [loop.eq_1, h, bind_ok]

private theorem loop_step_cont {α β : Type} {f : α → Result (ControlFlow α β)} {a a' : α} {b : β}
    (h : f a = ok (cont a')) (h2 : loop f a' = ok b) : loop f a = ok b := by
  rw [loop.eq_1, h, bind_ok]; exact h2

private theorem array_index_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Array.index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  unfold Array.index_usize
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) = ok _
  rw [List.getElem?_eq_getElem hlt]

private theorem ha_index_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Aeneas.Std.Mono.ha_index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact hi)) :=
  array_index_ok a i hi

private theorem array_index_mut_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Array.index_mut_usize a i =
      ok (a.val[i.val]'(by rw [a.property]; exact hi), fun v => Std.Array.set a i v) := by
  unfold Array.index_mut_usize
  apply bind_step (array_index_ok a i hi); rfl

private theorem ha_index_mut_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Aeneas.Std.Mono.ha_index_mut_usize a i =
      ok (a.val[i.val]'(by rw [a.property]; exact hi), fun v => Std.Array.set a i v) :=
  array_index_mut_ok a i hi

private theorem u32_add_ok (a b : Std.U32) (h : a.val + b.val < 2 ^ 32) :
    ∃ c : Std.U32, (a + b : Result Std.U32) = ok c ∧ c.val = a.val + b.val := by
  change ∃ c, UScalar.add a b = ok c ∧ c.val = a.val + b.val
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt ofOption UScalar.check_bounds
  have hcb : decide (a.val + b.val < 2 ^ UScalarTy.U32.numBits) = true := by
    simp only [decide_eq_true_eq]; exact h
  rw [dite_eq_left hcb]
  exact ⟨_, rfl, by simp [UScalar.ofNatCore_val_eq]⟩

private theorem u32_sub_ok (a b : Std.U32) (h : b.val ≤ a.val) :
    ∃ c : Std.U32, (a - b : Result Std.U32) = ok c ∧ c.val = a.val - b.val := by
  change ∃ c, UScalar.sub a b = ok c ∧ c.val = a.val - b.val
  unfold UScalar.sub
  rw [ite_eq_right (by omega)]
  refine ⟨_, rfl, ?_⟩
  simp only [UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := a.bv.isLt; omega)

private theorem u32_mul_ok (a b : Std.U32) (h : a.val * b.val < 2 ^ 32) :
    ∃ c : Std.U32, (a * b : Result Std.U32) = ok c ∧ c.val = a.val * b.val := by
  change ∃ c, UScalar.mul a b = ok c ∧ c.val = a.val * b.val
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt ofOption UScalar.check_bounds
  have hcb : decide (a.val * b.val < 2 ^ UScalarTy.U32.numBits) = true := by
    simp only [decide_eq_true_eq]; exact h
  rw [dite_eq_left hcb]
  exact ⟨_, rfl, by simp [UScalar.ofNatCore_val_eq]⟩

private theorem u32_shr_i32_ok (x : Std.U32) (sh : Std.I32) (hlo : 0 ≤ sh.val) (hhi : sh.val < 32) :
    ∃ y : Std.U32, (x >>> sh : Result Std.U32) = ok y ∧ y.val = x.val / 2 ^ sh.val.toNat := by
  unfold HShiftRight.hShiftRight instHShiftRightUScalarIScalarResult UScalar.shiftRight_IScalar
  have h0 : (0 : ℤ) ≤ sh.val := hlo
  have h1 : sh.val.toNat < UScalarTy.U32.numBits := by change sh.val.toNat < 32; omega
  simp only [h0, ↓reduceIte, UScalar.shiftRight, h1]
  refine ⟨_, rfl, ?_⟩
  change (x.bv >>> sh.val.toNat).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

private theorem wrapping_mul_u32_ok (a b : Std.U32) :
    module_lattice.montgomery.wrapping_mul_u32 a b = ok (core.num.U32.wrapping_mul a b) := by
  unfold module_lattice.montgomery.wrapping_mul_u32 module_lattice.montgomery.USE_SOFT_MUL
  rfl

private theorem u32_sign_mask (x : Std.U32) :
    (do
      let i2 ← core.num.U32.cast_signed x
      let i3 ← i2 >>> 31#i32
      core.num.I32.cast_unsigned i3) =
    ok (if 2 ^ 31 ≤ x.val then 4294967295#u32 else 0#u32) := by
  let sx : Std.I32 := ⟨x.bv⟩
  have hcs : core.num.U32.cast_signed x = ok sx := rfl
  apply bind_step hcs
  have hshr : ∃ y : Std.I32, (sx >>> 31#i32 : Result Std.I32) = ok y ∧ y.bv = BitVec.sshiftRight sx.bv 31 := by
    unfold HShiftRight.hShiftRight instHShiftRightIScalarResult IScalar.shiftRight_IScalar
    have h0 : (0 : ℤ) ≤ (31#i32).val := by decide
    have h1 : (31#i32).val.toNat < IScalarTy.I32.numBits := by decide
    simp only [h0, ↓reduceIte, IScalar.shiftRight, h1]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨y, hy_ok, hy_bv⟩ := hshr
  apply bind_step hy_ok
  have hxlt : x.val < 2 ^ 32 := x.hBounds
  by_cases hneg : 2 ^ 31 ≤ x.val
  · rw [ite_eq_left hneg]
    have hx_int : x.bv.toInt = (x.val : ℤ) - 2 ^ 32 := by
      rw [BitVec.toInt_eq_toNat_cond,
          ite_eq_right (show ¬ (2 * x.bv.toNat < 2 ^ 32) from by change ¬ (2 * x.val < 2 ^ 32); omega)]
      rfl
    have hy_eq : y = (-1)#i32 := by
      apply IScalar.eq_of_val_eq
      change y.bv.toInt = (-1 : ℤ)
      rw [hy_bv, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
      change x.bv.toInt / 2 ^ 31 = -1
      rw [hx_int]; omega
    rw [hy_eq]; rfl
  · rw [ite_eq_right hneg]
    have hx_int : x.bv.toInt = (x.val : ℤ) := by
      rw [BitVec.toInt_eq_toNat_cond,
          ite_eq_left (show 2 * x.bv.toNat < 2 ^ 32 from by change 2 * x.val < 2 ^ 32; omega)]
      rfl
    have hy_eq : y = 0#i32 := by
      apply IScalar.eq_of_val_eq
      change y.bv.toInt = (0 : ℤ)
      rw [hy_bv, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
      change x.bv.toInt / 2 ^ 31 = 0
      rw [hx_int]; omega
    rw [hy_eq]; rfl

/-! ## Part 1: Scalar arithmetic equivalence for ML-DSA-65 (`2γ₂ = 523776`) -/

private theorem high_bits_65_scalar (x : ℕ) (hx : x < 8380417) :
    ((((x + 127) / 128) * 1025 + 2097152) / 4194304) % 16 =
      (MLDSA.Concrete.decomposeCoeff (x : Coeff) 261888).1 := by
  unfold MLDSA.Concrete.decomposeCoeff
  have hval : ((x : Coeff)).val = x := ZMod.val_natCast_of_lt hx
  have hmod : MLDSA.modulus = 8380417 := rfl
  simp only [hval, hmod]
  set b := x / 523776
  set e := (x + 127) / 128
  by_cases hmid : x % 523776 ≤ 261888
  · have he_lo : 4092 * b ≤ e := by omega
    have he_hi : e ≤ 4092 * b + 2046 := by omega
    have hc : (e * 1025 + 2097152) / 4194304 = b := by omega
    rw [hc]; split_ifs <;> omega
  · have he_lo : 4092 * b + 2047 ≤ e := by omega
    have he_hi : e ≤ 4092 * (b + 1) := by omega
    have hc : (e * 1025 + 2097152) / 4194304 = b + 1 := by omega
    rw [hc]; split_ifs <;> omega

private theorem decompose_65_r0_scalar (x : ℕ) (hx : x < 8380417) :
    let d := MLDSA.Concrete.decomposeCoeff (x : Coeff) 261888
    let r1 := d.1
    let r0_raw : ℕ := (2 ^ 32 + x - r1 * 523776) % 2 ^ 32
    let r0_canon : ℕ := if 2 ^ 31 ≤ r0_raw then (r0_raw + 8380417) % 2 ^ 32 else r0_raw
    r1 < 16 ∧
    r0_canon < 8380417 ∧
    ((r0_canon + 2 ^ 32 - 1) % 2 ^ 32 < 261888 ↔ d.2 > 0) := by
  unfold MLDSA.Concrete.decomposeCoeff
  have hval : ((x : Coeff)).val = x := ZMod.val_natCast_of_lt hx
  have hmod : MLDSA.modulus = 8380417 := rfl
  simp only [hval, hmod]
  split_ifs <;> refine ⟨by omega, by omega, by omega⟩

/-! ## Part 2: Extracted `high_bits_array_inline` and `decompose_array_inline` -/

private theorem ui39_val : typenum.uint.UInt_39.Insts.TypenumMarker_traitsUnsigned.U32 = 523776#u32 := by
  unfold typenum.uint.UInt_39.Insts.TypenumMarker_traitsUnsigned.U32; rfl

private theorem ui9_val : typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE = 6#usize := by
  unfold typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl

private theorem basefield_Q_eq : ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q = 8380417#u32 := by
  unfold ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q; rfl

theorem high_bits_array_inline_spec (x : Array module_lattice.algebra.Elem 256#usize)
    (hcanon : isCanonicalPoly x) :
    ∃ r1 : Array Std.U32 256#usize,
      ml_dsa.algebra.high_bits_array_inline x = ok r1 ∧
      (∀ idx (hidx : idx < 256),
        (r1.val[idx]'(by rw [r1.property]; exact hidx)).val =
          (MLDSA.Concrete.decomposeCoeff ((x.val[idx]'(by rw [x.property]; exact hidx)).val : Coeff) 261888).1) := by
  have hne44 : ¬ (typenum.uint.UInt_39.Insts.TypenumMarker_traitsUnsigned.U32 = ml_dsa.algebra.TWO_GAMMA2_44) := by
    rw [ui39_val]; unfold ml_dsa.algebra.TWO_GAMMA2_44; decide
  have hshl21 : (1#u32 <<< 21#i32 : Result Std.U32) = ok 2097152#u32 := by
    unfold HShiftLeft.hShiftLeft instHShiftLeftUScalarIScalarResult UScalar.shiftLeft_IScalar UScalar.shiftLeft
    have h0 : (0 : ℤ) ≤ (21#i32).val := by decide
    have h1 : (21#i32).val.toNat < UScalarTy.U32.numBits := by decide
    simp only [h0, h1, ↓reduceIte]; rfl
  have hloop0 : ∀ rem : ℕ, ∀ start : Usize, rem = 256 - start.val → start.val ≤ 256 →
      ∀ acc : Array Std.U32 256#usize,
      ∃ acc' : Array Std.U32 256#usize,
        ml_dsa.algebra.high_bits_array_inline_loop0 { start := start, «end» := 256#usize } x acc = ok acc' ∧
        (∀ idx (hidx : idx < 256),
          if start.val ≤ idx then
            (acc'.val[idx]'(by rw [acc'.property]; exact hidx)).val =
              ((((x.val[idx]'(by rw [x.property]; exact hidx)).val + 127) / 128) * 1025 + 2097152) / 4194304
          else
            acc'.val[idx]'(by rw [acc'.property]; exact hidx) = acc.val[idx]'(by rw [acc.property]; exact hidx)) := by
    intro rem
    induction rem with
    | zero =>
      intro start hrem hle acc
      refine ⟨acc, ?_, ?_⟩
      · unfold ml_dsa.algebra.high_bits_array_inline_loop0
        apply loop_step_done
        unfold ml_dsa.algebra.high_bits_array_inline_loop0.body
        apply bind_step (range_next_ge start 256#usize (by change ¬ start.val < 256; omega)); rfl
      · intro idx hidx; rw [ite_eq_right (by omega)]
    | succ r ih =>
      intro start hrem hle acc
      have hs_lt : start.val < 256 := by omega
      obtain ⟨start1, hnext, hs1_val⟩ := range_next_lt start 256#usize hs_lt
      let e := x.val[start.val]'(by rw [x.property]; exact hs_lt)
      have he_lt : e.val < 8380417 := hcanon start.val hs_lt
      have hxe : Array.index_usize x start = ok e := array_index_ok x start hs_lt
      obtain ⟨i1, hi1_ok, hi1_val⟩ := u32_add_ok e 127#u32 (by change e.val + 127 < 2 ^ 32; omega)
      obtain ⟨a1, ha1_ok, ha1_val⟩ := u32_shr_i32_ok i1 7#i32 (by decide) (by decide)
      have ha1_eq : a1.val = (e.val + 127) / 128 := by
        rw [ha1_val, hi1_val]; rfl
      let i3 := core.num.U32.wrapping_mul a1 1025#u32
      have hi3_ok : module_lattice.montgomery.wrapping_mul_u32 a1 1025#u32 = ok i3 := wrapping_mul_u32_ok a1 1025#u32
      have hi3_val : i3.val = a1.val * 1025 := by
        change (a1.bv * BitVec.ofNat 32 1025).toNat = a1.val * 1025
        rw [BitVec.toNat_mul]; change (a1.val * 1025) % 2 ^ 32 = a1.val * 1025
        exact Nat.mod_eq_of_lt (by omega)
      obtain ⟨i5, hi5_ok, hi5_val⟩ := u32_add_ok i3 2097152#u32 (by change i3.val + 2097152 < 2 ^ 32; omega)
      obtain ⟨i2, hi2_ok, hi2_val⟩ := u32_shr_i32_ok i5 22#i32 (by decide) (by decide)
      have hi2_eq : i2.val = (((e.val + 127) / 128) * 1025 + 2097152) / 4194304 := by
        rw [hi2_val, hi5_val, hi3_val, ha1_eq]; rfl
      let acc1 : Array Std.U32 256#usize := Std.Array.set acc start i2
      have hmut := array_index_mut_ok acc start hs_lt
      obtain ⟨acc', hloop', hacc'⟩ := ih start1 (by omega) (by omega) acc1
      refine ⟨acc', ?_, ?_⟩
      · unfold ml_dsa.algebra.high_bits_array_inline_loop0
        apply loop_step_cont (a' := ({ start := start1, «end» := 256#usize }, acc1))
        · unfold ml_dsa.algebra.high_bits_array_inline_loop0.body
          apply bind_step hnext
          apply bind_step hxe
          apply bind_step hi1_ok
          apply bind_step ha1_ok
          have hbranch : (if typenum.uint.UInt_39.Insts.TypenumMarker_traitsUnsigned.U32 = ml_dsa.algebra.TWO_GAMMA2_44
              then do let i3 ← module_lattice.montgomery.wrapping_mul_u32 a1 11275#u32; let i4 ← 1#u32 <<< 23#i32; let i5 ← i3 + i4; i5 >>> 24#i32
              else do let i3 ← module_lattice.montgomery.wrapping_mul_u32 a1 1025#u32; let i4 ← 1#u32 <<< 21#i32; let i5 ← i3 + i4; i5 >>> 22#i32) = ok i2 := by
            rw [ite_eq_right hne44]
            apply bind_step hi3_ok
            apply bind_step hshl21
            apply bind_step hi5_ok
            exact hi2_ok
          apply bind_step hbranch
          apply bind_step hmut; rfl
        · exact hloop'
      · intro idx hidx
        have hrec := hacc' idx hidx
        by_cases hgt : start1.val ≤ idx
        · rw [ite_eq_left hgt] at hrec; rw [ite_eq_left (by omega)]; exact hrec
        · rw [ite_eq_right hgt] at hrec
          by_cases heq : idx = start.val
          · subst heq; rw [ite_eq_left (le_refl _), hrec]
            simp only [acc1, Std.Array.set, Array.from_val, List.getElem_set_self]; exact hi2_eq
          · rw [ite_eq_right (by omega), hrec]
            simp only [acc1, Std.Array.set, Array.from_val]
            exact List.getElem_set_ne (by omega : start.val ≠ idx) _
  obtain ⟨r11, hr11_ok, hr11_spec⟩ := hloop0 256 0#usize rfl (by decide) (Array.repeat 256#usize 0#u32)
  have hloop3 : ∀ rem : ℕ, ∀ start : Usize, rem = 256 - start.val → start.val ≤ 256 →
      ∀ acc : Array Std.U32 256#usize,
      (∀ idx (hidx : idx < 256), start.val ≤ idx →
        acc.val[idx]'(by rw [acc.property]; exact hidx) = r11.val[idx]'(by rw [r11.property]; exact hidx)) →
      ∃ acc' : Array Std.U32 256#usize,
        ml_dsa.algebra.high_bits_array_inline_loop3 { start := start, «end» := 256#usize } acc = ok acc' ∧
        (∀ idx (hidx : idx < 256),
          if start.val ≤ idx then
            (acc'.val[idx]'(by rw [acc'.property]; exact hidx)).val =
              (r11.val[idx]'(by rw [r11.property]; exact hidx)).val % 16
          else
            acc'.val[idx]'(by rw [acc'.property]; exact hidx) = acc.val[idx]'(by rw [acc.property]; exact hidx)) := by
    intro rem
    induction rem with
    | zero =>
      intro start hrem hle acc _
      refine ⟨acc, ?_, ?_⟩
      · unfold ml_dsa.algebra.high_bits_array_inline_loop3
        apply loop_step_done
        unfold ml_dsa.algebra.high_bits_array_inline_loop3.body
        apply bind_step (range_next_ge start 256#usize (by change ¬ start.val < 256; omega)); rfl
      · intro idx hidx; rw [ite_eq_right (by omega)]
    | succ r ih =>
      intro start hrem hle acc hacc_eq
      have hs_lt : start.val < 256 := by omega
      obtain ⟨start1, hnext, hs1_val⟩ := range_next_lt start 256#usize hs_lt
      let v := r11.val[start.val]'(by rw [r11.property]; exact hs_lt)
      have hv_ok : Array.index_usize acc start = ok v := by
        rw [array_index_ok acc start hs_lt]
        exact congrArg ok (hacc_eq start.val hs_lt (le_refl _))
      let v15 : Std.U32 := v &&& 15#u32
      have hv15_val : v15.val = v.val % 16 := by
        change (v.bv &&& BitVec.ofNat 32 15).toNat = v.val % 16
        rw [BitVec.toNat_and]
        have h15 : (BitVec.ofNat 32 15).toNat = 2 ^ 4 - 1 := by decide
        rw [h15, Nat.and_two_pow_sub_one_eq_mod]; rfl
      let acc1 : Array Std.U32 256#usize := Std.Array.set acc start v15
      have hmut := array_index_mut_ok acc start hs_lt
      have hacc1_eq : ∀ idx (hidx : idx < 256), start1.val ≤ idx →
          acc1.val[idx]'(by rw [acc1.property]; exact hidx) = r11.val[idx]'(by rw [r11.property]; exact hidx) := by
        intro idx hidx hge
        simp only [acc1, Std.Array.set, Array.from_val]
        rw [List.getElem_set_ne (by omega : start.val ≠ idx) _]
        exact hacc_eq idx hidx (by omega)
      obtain ⟨acc', hloop', hacc'⟩ := ih start1 (by omega) (by omega) acc1 hacc1_eq
      refine ⟨acc', ?_, ?_⟩
      · unfold ml_dsa.algebra.high_bits_array_inline_loop3
        apply loop_step_cont (a' := ({ start := start1, «end» := 256#usize }, acc1))
        · unfold ml_dsa.algebra.high_bits_array_inline_loop3.body
          apply bind_step hnext
          apply bind_step hv_ok
          apply bind_step (rfl : lift v15 = ok v15)
          apply bind_step hmut; rfl
        · exact hloop'
      · intro idx hidx
        have hrec := hacc' idx hidx
        by_cases hgt : start1.val ≤ idx
        · rw [ite_eq_left hgt] at hrec; rw [ite_eq_left (by omega)]; exact hrec
        · rw [ite_eq_right hgt] at hrec
          by_cases heq : idx = start.val
          · subst heq; rw [ite_eq_left (le_refl _), hrec]
            simp only [acc1, Std.Array.set, Array.from_val, List.getElem_set_self]; exact hv15_val
          · rw [ite_eq_right (by omega), hrec]
            simp only [acc1, Std.Array.set, Array.from_val]
            exact List.getElem_set_ne (by omega : start.val ≠ idx) _
  obtain ⟨r1, hr1_ok, hr1_spec⟩ := hloop3 256 0#usize rfl (by decide) r11 (fun _ _ _ => rfl)
  refine ⟨r1, ?_, ?_⟩
  · unfold ml_dsa.algebra.high_bits_array_inline
    apply bind_step (rfl : Aeneas.Std.Mono.range_into_iter { start := 0#usize, «end» := 256#usize } = ok _)
    apply bind_step hr11_ok
    rw [ite_eq_right hne44]
    exact hr1_ok
  · intro idx hidx
    have h1 := hr1_spec idx hidx
    rw [ite_eq_left (show (0#usize).val ≤ idx from Nat.zero_le _)] at h1
    have h0 := hr11_spec idx hidx
    rw [ite_eq_left (show (0#usize).val ≤ idx from Nat.zero_le _)] at h0
    rw [h1, h0]
    exact high_bits_65_scalar _ (hcanon idx hidx)

theorem decompose_array_inline_spec (x : Array module_lattice.algebra.Elem 256#usize)
    (hcanon : isCanonicalPoly x) :
    ∃ (r1 r0 : Array Std.U32 256#usize),
      ml_dsa.algebra.decompose_array_inline x = ok (r1, r0) ∧
      (∀ idx (hidx : idx < 256),
        let d := MLDSA.Concrete.decomposeCoeff ((x.val[idx]'(by rw [x.property]; exact hidx)).val : Coeff) 261888
        (r1.val[idx]'(by rw [r1.property]; exact hidx)).val = d.1 ∧
        (r1.val[idx]'(by rw [r1.property]; exact hidx)).val < 16 ∧
        (r0.val[idx]'(by rw [r0.property]; exact hidx)).val < 8380417 ∧
        ((core.num.U32.wrapping_sub (r0.val[idx]'(by rw [r0.property]; exact hidx)) 1#u32).val < 261888 ↔ d.2 > 0)) := by
  obtain ⟨r1, hr1_ok, hr1_spec⟩ := high_bits_array_inline_spec x hcanon
  have hloop0 : ∀ rem : ℕ, ∀ start : Usize, rem = 256 - start.val → start.val ≤ 256 →
      ∀ acc : Array Std.U32 256#usize,
      ∃ acc' : Array Std.U32 256#usize,
        ml_dsa.algebra.decompose_array_inline_loop0 { start := start, «end» := 256#usize } x r1 acc = ok acc' ∧
        (∀ idx (hidx : idx < 256),
          if start.val ≤ idx then
            (acc'.val[idx]'(by rw [acc'.property]; exact hidx)).val =
              (2 ^ 32 + (x.val[idx]'(by rw [x.property]; exact hidx)).val -
                (r1.val[idx]'(by rw [r1.property]; exact hidx)).val * 523776) % 2 ^ 32
          else
            acc'.val[idx]'(by rw [acc'.property]; exact hidx) = acc.val[idx]'(by rw [acc.property]; exact hidx)) := by
    intro rem
    induction rem with
    | zero =>
      intro start hrem hle acc
      refine ⟨acc, ?_, ?_⟩
      · unfold ml_dsa.algebra.decompose_array_inline_loop0
        apply loop_step_done
        unfold ml_dsa.algebra.decompose_array_inline_loop0.body
        apply bind_step (range_next_ge start 256#usize (by change ¬ start.val < 256; omega)); rfl
      · intro idx hidx; rw [ite_eq_right (by omega)]
    | succ r ih =>
      intro start hrem hle acc
      have hs_lt : start.val < 256 := by omega
      obtain ⟨start1, hnext, hs1_val⟩ := range_next_lt start 256#usize hs_lt
      let e := x.val[start.val]'(by rw [x.property]; exact hs_lt)
      let i1 := r1.val[start.val]'(by rw [r1.property]; exact hs_lt)
      have hxe : Array.index_usize x start = ok e := array_index_ok x start hs_lt
      have hr1i : Array.index_usize r1 start = ok i1 := array_index_ok r1 start hs_lt
      have hi1_lt16 : i1.val < 16 := by
        have hs := decompose_65_r0_scalar e.val (hcanon start.val hs_lt)
        have heq := hr1_spec start.val hs_lt
        exact heq ▸ hs.1
      let i2 := core.num.U32.wrapping_mul i1 523776#u32
      have hi2_ok : module_lattice.montgomery.wrapping_mul_u32 i1 typenum.uint.UInt_39.Insts.TypenumMarker_traitsUnsigned.U32 = ok i2 := by
        rw [ui39_val]; exact wrapping_mul_u32_ok i1 523776#u32
      have hi2_val : i2.val = i1.val * 523776 := by
        change (i1.bv * BitVec.ofNat 32 523776).toNat = i1.val * 523776
        rw [BitVec.toNat_mul]; change (i1.val * 523776) % 2 ^ 32 = i1.val * 523776
        exact Nat.mod_eq_of_lt (by omega)
      let i3 := core.num.U32.wrapping_sub e i2
      have hi3_val : i3.val = (2 ^ 32 + e.val - i1.val * 523776) % 2 ^ 32 := by
        change (e.bv - i2.bv).toNat = _
        rw [BitVec.toNat_sub]; change (2 ^ 32 - i2.val + e.val) % 2 ^ 32 = _
        rw [hi2_val]; congr 1; omega
      let acc1 : Array Std.U32 256#usize := Std.Array.set acc start i3
      have hmut := array_index_mut_ok acc start hs_lt
      obtain ⟨acc', hloop', hacc'⟩ := ih start1 (by omega) (by omega) acc1
      refine ⟨acc', ?_, ?_⟩
      · unfold ml_dsa.algebra.decompose_array_inline_loop0
        apply loop_step_cont (a' := ({ start := start1, «end» := 256#usize }, acc1))
        · unfold ml_dsa.algebra.decompose_array_inline_loop0.body
          apply bind_step hnext
          apply bind_step hxe
          apply bind_step hr1i
          apply bind_step hi2_ok
          apply bind_step (rfl : lift i3 = ok i3)
          apply bind_step hmut; rfl
        · exact hloop'
      · intro idx hidx
        have hrec := hacc' idx hidx
        by_cases hgt : start1.val ≤ idx
        · rw [ite_eq_left hgt] at hrec; rw [ite_eq_left (by omega)]; exact hrec
        · rw [ite_eq_right hgt] at hrec
          by_cases heq : idx = start.val
          · subst heq; rw [ite_eq_left (le_refl _), hrec]
            simp only [acc1, Std.Array.set, Array.from_val, List.getElem_set_self]; exact hi3_val
          · rw [ite_eq_right (by omega), hrec]
            simp only [acc1, Std.Array.set, Array.from_val]
            exact List.getElem_set_ne (by omega : start.val ≠ idx) _
  obtain ⟨r01, hr01_ok, hr01_spec⟩ := hloop0 256 0#usize rfl (by decide) (Array.repeat 256#usize 0#u32)
  have hloop1 : ∀ rem : ℕ, ∀ start : Usize, rem = 256 - start.val → start.val ≤ 256 →
      ∀ acc : Array Std.U32 256#usize,
      ∃ acc' : Array Std.U32 256#usize,
        ml_dsa.algebra.decompose_array_inline_loop1 { start := start, «end» := 256#usize } r01 acc = ok acc' ∧
        (∀ idx (hidx : idx < 256),
          acc'.val[idx]'(by rw [acc'.property]; exact hidx) =
            if start.val ≤ idx then
              if 2 ^ 31 ≤ (r01.val[idx]'(by rw [r01.property]; exact hidx)).val then 4294967295#u32 else 0#u32
            else acc.val[idx]'(by rw [acc.property]; exact hidx)) := by
    intro rem
    induction rem with
    | zero =>
      intro start hrem hle acc
      refine ⟨acc, ?_, ?_⟩
      · unfold ml_dsa.algebra.decompose_array_inline_loop1
        apply loop_step_done
        unfold ml_dsa.algebra.decompose_array_inline_loop1.body
        apply bind_step (range_next_ge start 256#usize (by change ¬ start.val < 256; omega)); rfl
      · intro idx hidx; rw [ite_eq_right (by omega)]
    | succ r ih =>
      intro start hrem hle acc
      have hs_lt : start.val < 256 := by omega
      obtain ⟨start1, hnext, hs1_val⟩ := range_next_lt start 256#usize hs_lt
      let v := r01.val[start.val]'(by rw [r01.property]; exact hs_lt)
      have hv_ok : Array.index_usize r01 start = ok v := array_index_ok r01 start hs_lt
      have hmask := u32_sign_mask v
      let mval : Std.U32 := if 2 ^ 31 ≤ v.val then 4294967295#u32 else 0#u32
      let acc1 : Array Std.U32 256#usize := Std.Array.set acc start mval
      have hmut := array_index_mut_ok acc start hs_lt
      obtain ⟨acc', hloop', hacc'⟩ := ih start1 (by omega) (by omega) acc1
      refine ⟨acc', ?_, ?_⟩
      · unfold ml_dsa.algebra.decompose_array_inline_loop1
        apply loop_step_cont (a' := ({ start := start1, «end» := 256#usize }, acc1))
        · unfold ml_dsa.algebra.decompose_array_inline_loop1.body
          apply bind_step hnext
          apply bind_step hv_ok
          obtain ⟨i2, hi2, hr1⟩ := bind_eq_ok hmask
          obtain ⟨i3, hi3, hi4⟩ := bind_eq_ok hr1
          apply bind_step hi2; apply bind_step hi3; apply bind_step hi4
          apply bind_step hmut; rfl
        · exact hloop'
      · intro idx hidx
        have hrec := hacc' idx hidx
        rw [hrec]
        by_cases hgt : start1.val ≤ idx
        · rw [ite_eq_left hgt, ite_eq_left (show start.val ≤ idx by omega)]
        · rw [ite_eq_right hgt]
          by_cases heq : idx = start.val
          · subst heq; rw [ite_eq_left (le_refl _)]
            simp only [acc1, Std.Array.set, Array.from_val, List.getElem_set_self, mval, v]
          · rw [ite_eq_right (show ¬ (start.val ≤ idx) by omega)]
            simp only [acc1, Std.Array.set, Array.from_val]
            exact List.getElem_set_ne (by omega : start.val ≠ idx) _
  obtain ⟨neg1, hneg1_ok, hneg1_spec⟩ := hloop1 256 0#usize rfl (by decide) (Array.repeat 256#usize 0#u32)
  have hloop2 : ∀ rem : ℕ, ∀ start : Usize, rem = 256 - start.val → start.val ≤ 256 →
      ∀ acc : Array Std.U32 256#usize,
      (∀ idx (hidx : idx < 256), start.val ≤ idx →
        acc.val[idx]'(by rw [acc.property]; exact hidx) = r01.val[idx]'(by rw [r01.property]; exact hidx)) →
      ∃ acc' : Array Std.U32 256#usize,
        ml_dsa.algebra.decompose_array_inline_loop2 { start := start, «end» := 256#usize } acc neg1 = ok acc' ∧
        (∀ idx (hidx : idx < 256),
          if start.val ≤ idx then
            (acc'.val[idx]'(by rw [acc'.property]; exact hidx)).val =
              if 2 ^ 31 ≤ (r01.val[idx]'(by rw [r01.property]; exact hidx)).val then
                ((r01.val[idx]'(by rw [r01.property]; exact hidx)).val + 8380417) % 2 ^ 32
              else (r01.val[idx]'(by rw [r01.property]; exact hidx)).val
          else
            acc'.val[idx]'(by rw [acc'.property]; exact hidx) = acc.val[idx]'(by rw [acc.property]; exact hidx)) := by
    intro rem
    induction rem with
    | zero =>
      intro start hrem hle acc _
      refine ⟨acc, ?_, ?_⟩
      · unfold ml_dsa.algebra.decompose_array_inline_loop2
        apply loop_step_done
        unfold ml_dsa.algebra.decompose_array_inline_loop2.body
        apply bind_step (range_next_ge start 256#usize (by change ¬ start.val < 256; omega)); rfl
      · intro idx hidx; rw [ite_eq_right (by omega)]
    | succ r ih =>
      intro start hrem hle acc hacc_eq
      have hs_lt : start.val < 256 := by omega
      obtain ⟨start1, hnext, hs1_val⟩ := range_next_lt start 256#usize hs_lt
      let v := r01.val[start.val]'(by rw [r01.property]; exact hs_lt)
      have hv_ok : Array.index_usize acc start = ok v := by
        rw [array_index_ok acc start hs_lt]
        exact congrArg ok (hacc_eq start.val hs_lt (le_refl _))
      have hni : Array.index_usize neg1 start =
          ok (if 2 ^ 31 ≤ v.val then 4294967295#u32 else 0#u32) := by
        rw [array_index_ok neg1 start hs_lt]
        have hn := hneg1_spec start.val hs_lt
        rw [ite_eq_left (show (0#usize).val ≤ start.val from Nat.zero_le _)] at hn
        exact congrArg ok hn
      let mask := if 2 ^ 31 ≤ v.val then 4294967295#u32 else 0#u32
      let i3 := mask &&& ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q
      let i4 := core.num.U32.wrapping_add v i3
      have hi4_val : i4.val = if 2 ^ 31 ≤ v.val then (v.val + 8380417) % 2 ^ 32 else v.val := by
        by_cases hneg : 2 ^ 31 ≤ v.val
        · rw [ite_eq_left hneg]
          have hi3 : i3 = 8380417#u32 := by
            simp only [i3, mask, ite_eq_left hneg, basefield_Q_eq]; decide
          have hi4_eq : i4 = core.num.U32.wrapping_add v 8380417#u32 := by simp only [i4, hi3]
          rw [hi4_eq]; exact BitVec.toNat_add v.bv (8380417#u32).bv
        · rw [ite_eq_right hneg]
          have hi3 : i3 = 0#u32 := by
            simp only [i3, mask, ite_eq_right hneg, basefield_Q_eq]; decide
          have hi4_eq : i4 = core.num.U32.wrapping_add v 0#u32 := by simp only [i4, hi3]
          rw [hi4_eq]
          trans (v.val + 0) % 2 ^ 32
          · exact BitVec.toNat_add v.bv (0#u32).bv
          · omega
      let acc1 : Array Std.U32 256#usize := Std.Array.set acc start i4
      have hmut := array_index_mut_ok acc start hs_lt
      have hacc1_eq : ∀ idx (hidx : idx < 256), start1.val ≤ idx →
          acc1.val[idx]'(by rw [acc1.property]; exact hidx) = r01.val[idx]'(by rw [r01.property]; exact hidx) := by
        intro idx hidx hge
        simp only [acc1, Std.Array.set, Array.from_val]
        rw [List.getElem_set_ne (by omega : start.val ≠ idx) _]
        exact hacc_eq idx hidx (by omega)
      obtain ⟨acc', hloop', hacc'⟩ := ih start1 (by omega) (by omega) acc1 hacc1_eq
      refine ⟨acc', ?_, ?_⟩
      · unfold ml_dsa.algebra.decompose_array_inline_loop2
        apply loop_step_cont (a' := ({ start := start1, «end» := 256#usize }, acc1))
        · unfold ml_dsa.algebra.decompose_array_inline_loop2.body
          apply bind_step hnext
          apply bind_step hv_ok
          apply bind_step hni
          apply bind_step (rfl : lift i3 = ok i3)
          apply bind_step (rfl : lift i4 = ok i4)
          apply bind_step hmut; rfl
        · exact hloop'
      · intro idx hidx
        have hrec := hacc' idx hidx
        by_cases hgt : start1.val ≤ idx
        · rw [ite_eq_left hgt] at hrec; rw [ite_eq_left (by omega)]; exact hrec
        · rw [ite_eq_right hgt] at hrec
          by_cases heq : idx = start.val
          · subst heq; rw [ite_eq_left (le_refl _), hrec]
            simp only [acc1, Std.Array.set, Array.from_val, List.getElem_set_self]; exact hi4_val
          · rw [ite_eq_right (by omega), hrec]
            simp only [acc1, Std.Array.set, Array.from_val]
            exact List.getElem_set_ne (by omega : start.val ≠ idx) _
  obtain ⟨r02, hr02_ok, hr02_spec⟩ := hloop2 256 0#usize rfl (by decide) r01 (fun _ _ _ => rfl)
  refine ⟨r1, r02, ?_, ?_⟩
  · unfold ml_dsa.algebra.decompose_array_inline
    apply bind_step hr1_ok
    apply bind_step (rfl : Aeneas.Std.Mono.range_into_iter { start := 0#usize, «end» := 256#usize } = ok _)
    apply bind_step hr01_ok
    apply bind_step hneg1_ok
    apply bind_step (rfl : core.hint.black_box_3 neg1 = ok (neg1, fun y => y))
    apply bind_step hr02_ok; rfl
  · intro idx hidx
    have h1 := hr1_spec idx hidx
    have h01 := hr01_spec idx hidx
    rw [ite_eq_left (show (0#usize).val ≤ idx from Nat.zero_le _)] at h01
    have h02 := hr02_spec idx hidx
    rw [ite_eq_left (show (0#usize).val ≤ idx from Nat.zero_le _)] at h02
    have hsc := decompose_65_r0_scalar (x.val[idx]'(by rw [x.property]; exact hidx)).val (hcanon idx hidx)
    have hr0_eq : (r02.val[idx]'(by rw [r02.property]; exact hidx)).val =
        (let d := MLDSA.Concrete.decomposeCoeff ((x.val[idx]'(by rw [x.property]; exact hidx)).val : Coeff) 261888
         let r0_raw := (2 ^ 32 + (x.val[idx]'(by rw [x.property]; exact hidx)).val - d.1 * 523776) % 2 ^ 32
         if 2 ^ 31 ≤ r0_raw then (r0_raw + 8380417) % 2 ^ 32 else r0_raw) := by
      rw [h02, h01, h1]
    refine ⟨h1, h1 ▸ hsc.1, hr0_eq ▸ hsc.2.1, ?_⟩
    have hws : (core.num.U32.wrapping_sub (r02.val[idx]'(by rw [r02.property]; exact hidx)) 1#u32).val =
        ((r02.val[idx]'(by rw [r02.property]; exact hidx)).val + 2 ^ 32 - 1) % 2 ^ 32 := by
      change ((r02.val[idx]'(by rw [r02.property]; exact hidx)).bv - 1#32).toNat = _
      rw [BitVec.toNat_sub]; change (2 ^ 32 - 1 + (r02.val[idx]'(by rw [r02.property]; exact hidx)).val) % 2 ^ 32 = _
      congr 1; omega
    rw [hws, hr0_eq]
    exact hsc.2.2

/-! ## Part 3: Extracted `use_hint_polynomial` and `Hint_1MlDsa65.use_hint` -/

private theorem from_u32_bool_val (b : Bool) :
    (core.convert.num.FromU32Bool.from b).val = if b then 1 else 0 := by
  cases b <;> rfl

def toVcvioHintPoly (h : Array Bool 256#usize) : Hint :=
  Vector.ofFn fun j : Fin ringDegree => h.val[j.val]'(by rw [h.property]; exact j.isLt)

def isCanonicalVec6 (v : module_lattice.algebra.Vector_2) : Prop :=
  ∀ i (hi : i < 6), isCanonicalPoly (v.val[i]'(by rw [v.property]; exact hi))

def toVcvioVec6 (v : module_lattice.algebra.Vector_2) : MLDSA.RqVec MLDSA.mldsa65.k :=
  Vector.ofFn fun i : Fin MLDSA.mldsa65.k =>
    toVcvioPoly (v.val[i.val]'(by rw [v.property]; exact i.isLt))

theorem use_hint_polynomial_refines_vcvio (h : Array Bool 256#usize)
    (r : module_lattice.algebra.Polynomial) (hcanon : isCanonicalPoly r) :
    ∃ p : module_lattice.algebra.Polynomial,
      ml_dsa.hint.use_hint_polynomial h r = ok p ∧
      (∀ idx (hidx : idx < 256), (p.val[idx]'(by rw [p.property]; exact hidx)).val < 16) ∧
      toVcvioPoly p = MLDSA.Concrete.useHint MLDSA.mldsa65 (toVcvioHintPoly h) (toVcvioPoly r) := by
  obtain ⟨r1, r0, hdec_ok, hdec_spec⟩ := decompose_array_inline_spec r hcanon
  have hloop : ∀ rem : ℕ, ∀ start : Usize, rem = 256 - start.val → start.val ≤ 256 →
      ∀ acc : Array module_lattice.algebra.Elem 256#usize,
      ∃ acc' : Array module_lattice.algebra.Elem 256#usize,
        ml_dsa.hint.use_hint_inline_loop { start := start, «end» := 256#usize } h acc 16#u32 261888#u32 r1 r0 = ok acc' ∧
        (∀ idx (hidx : idx < 256),
          if start.val ≤ idx then
            (acc'.val[idx]'(by rw [acc'.property]; exact hidx)).val =
              MLDSA.Concrete.useHintCoeff
                (h.val[idx]'(by rw [h.property]; exact hidx))
                ((r.val[idx]'(by rw [r.property]; exact hidx)).val : Coeff) 261888 ∧
            (acc'.val[idx]'(by rw [acc'.property]; exact hidx)).val < 16
          else
            acc'.val[idx]'(by rw [acc'.property]; exact hidx) = acc.val[idx]'(by rw [acc.property]; exact hidx)) := by
    intro rem
    induction rem with
    | zero =>
      intro start hrem hle acc
      refine ⟨acc, ?_, ?_⟩
      · unfold ml_dsa.hint.use_hint_inline_loop
        apply loop_step_done
        unfold ml_dsa.hint.use_hint_inline_loop.body
        apply bind_step (range_next_ge start 256#usize (by change ¬ start.val < 256; omega)); rfl
      · intro idx hidx; rw [ite_eq_right (by omega)]
    | succ k ih =>
      intro start hrem hle acc
      have hs_lt : start.val < 256 := by omega
      obtain ⟨start1, hnext, hs1_val⟩ := range_next_lt start 256#usize hs_lt
      let b := h.val[start.val]'(by rw [h.property]; exact hs_lt)
      have hb_ok : Aeneas.Std.Mono.ha_index_usize h start = ok b := ha_index_ok h start hs_lt
      let hinted := core.convert.num.FromU32Bool.from b
      let rv0 := r0.val[start.val]'(by rw [r0.property]; exact hs_lt)
      have hrv0_ok : Array.index_usize r0 start = ok rv0 := array_index_ok r0 start hs_lt
      let i1 := core.num.U32.wrapping_sub rv0 1#u32
      let up := core.convert.num.FromU32Bool.from (decide (i1 < 261888#u32))
      let rv1 := r1.val[start.val]'(by rw [r1.property]; exact hs_lt)
      have hrv1_ok : Array.index_usize r1 start = ok rv1 := array_index_ok r1 start hs_lt
      have hd := hdec_spec start.val hs_lt
      have hhint_val : hinted.val = if b then 1 else 0 := from_u32_bool_val b
      have hup_val : up.val = if i1.val < 261888 then 1 else 0 := by
        rw [show up = core.convert.num.FromU32Bool.from (decide (i1.val < 261888)) from rfl, from_u32_bool_val]
        by_cases hlt : i1.val < 261888 <;> simp [hlt]
      have hup_le1 : up.val ≤ 1 := by rw [hup_val]; split_ifs <;> omega
      have hhint_le1 : hinted.val ≤ 1 := by rw [hhint_val]; split_ifs <;> omega
      have hrv1_lt16 : rv1.val < 16 := hd.2.1
      obtain ⟨i3, hi3_ok, hi3_val⟩ := u32_sub_ok 1#u32 up (by change up.val ≤ 1; exact hup_le1)
      have hi3_eq : i3.val = 1 - up.val := hi3_val
      obtain ⟨i4, hi4_ok, hi4_val⟩ := u32_sub_ok 16#u32 1#u32 (by decide)
      have hi4_eq : i4.val = 15 := hi4_val
      obtain ⟨i5, hi5_ok, hi5_val⟩ := u32_mul_ok i3 i4 (by rw [hi3_eq, hi4_eq]; omega)
      have hi5_eq : i5.val = (1 - up.val) * 15 := by rw [hi5_val, hi3_eq, hi4_eq]
      obtain ⟨i6, hi6_ok, hi6_val⟩ := u32_add_ok up i5 (by rw [hi5_eq]; omega)
      have hi6_eq : i6.val = up.val + (1 - up.val) * 15 := by rw [hi6_val, hi5_eq]
      obtain ⟨i7, hi7_ok, hi7_val⟩ := u32_mul_ok hinted i6 (by rw [hi6_eq]; have : hinted.val * (up.val + (1 - up.val) * 15) ≤ 1 * 15 := Nat.mul_le_mul hhint_le1 (by omega); omega)
      have hi7_eq : i7.val = hinted.val * (up.val + (1 - up.val) * 15) := by rw [hi7_val, hi6_eq]
      have hi7_le15 : i7.val ≤ 15 := by
        rw [hi7_eq]; exact le_trans (Nat.mul_le_mul hhint_le1 (show up.val + (1 - up.val) * 15 ≤ 15 by omega)) (by omega)
      obtain ⟨moved, hmoved_ok, hmoved_val⟩ := u32_add_ok rv1 i7 (by omega)
      let i8 := core.convert.num.FromU32Bool.from (decide (moved ≥ 16#u32))
      have hi8_val : i8.val = if moved.val ≥ 16 then 1 else 0 := by
        rw [show i8 = core.convert.num.FromU32Bool.from (decide (moved.val ≥ 16)) from rfl, from_u32_bool_val]
        by_cases hge : moved.val ≥ 16 <;> simp [hge]
      have hi8_le1 : i8.val ≤ 1 := by rw [hi8_val]; split_ifs <;> omega
      obtain ⟨i9, hi9_ok, hi9_val⟩ := u32_mul_ok 16#u32 i8 (by change 16 * i8.val < 2 ^ 32; omega)
      have hi9_eq : i9.val = 16 * i8.val := hi9_val
      have hi9_le : i9.val ≤ moved.val := by rw [hi9_eq, hi8_val]; split_ifs <;> omega
      obtain ⟨i10, hi10_ok, hi10_val⟩ := u32_sub_ok moved i9 hi9_le
      have hi10_spec : i10.val =
          MLDSA.Concrete.useHintCoeff b ((r.val[start.val]'(by rw [r.property]; exact hs_lt)).val : Coeff) 261888 ∧
          i10.val < 16 := by
        unfold MLDSA.Concrete.useHintCoeff
        have hm16 : (MLDSA.modulus - 1) / (2 * 261888) = 16 := rfl
        rw [hm16]
        have hr1_eq : rv1.val = (MLDSA.Concrete.decomposeCoeff ((r.val[start.val]'(by rw [r.property]; exact hs_lt)).val : Coeff) 261888).1 := hd.1
        have hpos_iff : i1.val < 261888 ↔ (MLDSA.Concrete.decomposeCoeff ((r.val[start.val]'(by rw [r.property]; exact hs_lt)).val : Coeff) 261888).2 > 0 := hd.2.2.2
        have hsub_eq : i10.val = if moved.val ≥ 16 then moved.val - 16 else moved.val := by
          rw [hi10_val, hi9_eq, hi8_val]; split_ifs <;> omega
        by_cases hb : b = true
        · rw [hb] at hhint_val ⊢
          simp only [↓reduceIte] at hhint_val ⊢
          by_cases hpos : (MLDSA.Concrete.decomposeCoeff ((r.val[start.val]'(by rw [r.property]; exact hs_lt)).val : Coeff) 261888).2 > 0
          · have hlt : i1.val < 261888 := hpos_iff.mpr hpos
            rw [ite_eq_left hpos]; rw [ite_eq_left hlt] at hup_val
            have hm_eq : moved.val = rv1.val + 1 := by rw [hmoved_val, hi7_eq, hhint_val, hup_val]
            rw [hsub_eq, hm_eq]; split_ifs <;> constructor <;> omega
          · have hlt : ¬ (i1.val < 261888) := fun h => hpos (hpos_iff.mp h)
            rw [ite_eq_right hpos]; rw [ite_eq_right hlt] at hup_val
            have hm_eq : moved.val = rv1.val + 15 := by rw [hmoved_val, hi7_eq, hhint_val, hup_val]
            rw [hsub_eq, hm_eq]; split_ifs <;> constructor <;> omega
        · have hbf : b = false := Bool.eq_false_iff.mpr hb
          rw [hbf] at hhint_val ⊢
          simp only [Bool.false_eq_true, ↓reduceIte] at hhint_val ⊢
          have hm_eq : moved.val = rv1.val := by rw [hmoved_val, hi7_eq, hhint_val]; simp
          rw [hsub_eq, hm_eq]; split_ifs <;> constructor <;> omega
      let acc1 : Array module_lattice.algebra.Elem 256#usize := Std.Array.set acc start i10
      have hmut := ha_index_mut_ok acc start hs_lt
      obtain ⟨acc', hloop', hacc'⟩ := ih start1 (by omega) (by omega) acc1
      refine ⟨acc', ?_, ?_⟩
      · unfold ml_dsa.hint.use_hint_inline_loop
        apply loop_step_cont (a' := ({ start := start1, «end» := 256#usize }, acc1))
        · unfold ml_dsa.hint.use_hint_inline_loop.body
          apply bind_step hnext
          apply bind_step hb_ok
          apply bind_step (rfl : lift hinted = ok hinted)
          apply bind_step hrv0_ok
          apply bind_step (rfl : lift i1 = ok i1)
          apply bind_step (rfl : lift up = ok up)
          apply bind_step hrv1_ok
          apply bind_step hi3_ok
          apply bind_step hi4_ok
          apply bind_step hi5_ok
          apply bind_step hi6_ok
          apply bind_step hi7_ok
          apply bind_step hmoved_ok
          apply bind_step (rfl : lift i8 = ok i8)
          apply bind_step hi9_ok
          apply bind_step hi10_ok
          apply bind_step (rfl : module_lattice.algebra.ElemBaseField.new i10 = ok i10)
          apply bind_step hmut; rfl
        · exact hloop'
      · intro idx hidx
        have hrec := hacc' idx hidx
        by_cases hgt : start1.val ≤ idx
        · rw [ite_eq_left hgt] at hrec; rw [ite_eq_left (by omega)]; exact hrec
        · rw [ite_eq_right hgt] at hrec
          by_cases heq : idx = start.val
          · subst heq; rw [ite_eq_left (le_refl _), hrec]
            simp only [acc1, Std.Array.set, Array.from_val, List.getElem_set_self]; exact hi10_spec
          · rw [ite_eq_right (by omega), hrec]
            simp only [acc1, Std.Array.set, Array.from_val]
            exact List.getElem_set_ne (by omega : start.val ≠ idx) _
  obtain ⟨p, hp_ok, hp_spec⟩ := hloop 256 0#usize rfl (by decide) r
  have hinline : ml_dsa.hint.use_hint_inline h r = ok p := by
    unfold ml_dsa.hint.use_hint_inline
    rw [basefield_Q_eq, ui39_val]
    obtain ⟨q1, hq1_ok, hq1_val⟩ := u32_sub_ok 8380417#u32 1#u32 (by decide)
    have hq1_eq : q1 = 8380416#u32 := UScalar.eq_of_val_eq (by change q1.val = 8380416; change q1.val = 8380417 - 1 at hq1_val; omega)
    subst hq1_eq
    apply bind_step hq1_ok
    have hdiv1 : (8380416#u32 / 523776#u32 : Result Std.U32) = ok 16#u32 := by
      change UScalar.div 8380416#u32 523776#u32 = ok 16#u32
      unfold UScalar.div; rw [ite_eq_left (by decide)]; rfl
    apply bind_step hdiv1
    have hdiv2 : (523776#u32 / 2#u32 : Result Std.U32) = ok 261888#u32 := by
      change UScalar.div 523776#u32 2#u32 = ok 261888#u32
      unfold UScalar.div; rw [ite_eq_left (by decide)]; rfl
    apply bind_step hdiv2
    apply bind_step (rfl : ArrayElemBaseField256.Insts.CoreConvertAsRefArrayElemBaseField256.as_ref r = ok r)
    apply bind_step hdec_ok
    apply bind_step (rfl : Aeneas.Std.Mono.range_into_iter { start := 0#usize, «end» := 256#usize } = ok _)
    apply bind_step hp_ok; rfl
  refine ⟨p, ?_, ?_, ?_⟩
  · unfold ml_dsa.hint.use_hint_polynomial ml_dsa.ntt.has_avx2 ml_dsa.ntt.avx2_cpuid.get
    apply bind_step (rfl : ok (target_feature_enabled "avx2") = ok _)
    cases (target_feature_enabled "avx2")
    · exact hinline
    · unfold ml_dsa.hint.use_hint_polynomial.avx2; exact hinline
  · intro idx hidx
    have h := hp_spec idx hidx
    rw [ite_eq_left (show (0#usize).val ≤ idx from Nat.zero_le _)] at h
    exact h.2
  · apply Vector.ext; intro idx hidx
    change (toVcvioPoly p).get ⟨idx, hidx⟩ =
      (MLDSA.Concrete.useHint MLDSA.mldsa65 (toVcvioHintPoly h) (toVcvioPoly r)).get ⟨idx, hidx⟩
    have hidx256 : idx < 256 := hidx
    have hgp : (toVcvioPoly p).get ⟨idx, hidx⟩ = ((p.val[idx]'(by rw [p.property]; exact hidx256)).val : Coeff) := by
      unfold toVcvioPoly; exact Vector.get_ofFn (n := 256) _ ⟨idx, hidx256⟩
    have hgr : (toVcvioPoly r).get ⟨idx, hidx⟩ = ((r.val[idx]'(by rw [r.property]; exact hidx256)).val : Coeff) := by
      unfold toVcvioPoly; exact Vector.get_ofFn (n := 256) _ ⟨idx, hidx256⟩
    have hgh : (toVcvioHintPoly h).get ⟨idx, hidx⟩ = h.val[idx]'(by rw [h.property]; exact hidx256) := by
      unfold toVcvioHintPoly; exact Vector.get_ofFn _ _
    unfold MLDSA.Concrete.useHint
    rw [hgp, Vector.get_ofFn, hgh, hgr]
    have h := hp_spec idx hidx
    rw [ite_eq_left (show (0#usize).val ≤ idx from Nat.zero_le _)] at h
    exact congrArg (fun n : ℕ => (n : Coeff)) h.1

/-- Full vector-level `Hint::use_hint` refinement for ML-DSA-65:
    panic-free on canonical 6-vectors, outputs coefficients `< 16`, and equals VCVio's
    `MLDSA.Concrete.useHint MLDSA.mldsa65` coordinatewise. -/
theorem hint_use_hint_refines_vcvio (h : ml_dsa.hint.Hint_1) (r : module_lattice.algebra.Vector_2)
    (hcanon : isCanonicalVec6 r) :
    ∃ w1 : module_lattice.algebra.Vector_2,
      ml_dsa.hint.Hint_1MlDsa65.use_hint h r = ok w1 ∧
      (∀ i (hi : i < 6) j (hj : j < 256),
        ((w1.val[i]'(by rw [w1.property]; exact hi)).val[j]'(by rw [(w1.val[i]'(by rw [w1.property]; exact hi)).property]; exact hj)).val < 16) ∧
      toVcvioVec6 w1 = Vector.ofFn fun i : Fin MLDSA.mldsa65.k =>
        MLDSA.Concrete.useHint MLDSA.mldsa65 ((toVcvioHint h).get i) ((toVcvioVec6 r).get i) := by
  have hloop : ∀ rem : ℕ, ∀ m : Usize, rem = 6 - m.val → m.val ≤ 6 →
      ∀ acc : module_lattice.algebra.Vector_2,
      (∀ i (hi : i < 6), m.val ≤ i →
        acc.val[i]'(by rw [acc.property]; exact hi) = r.val[i]'(by rw [r.property]; exact hi)) →
      ∃ acc' : module_lattice.algebra.Vector_2,
        ml_dsa.hint.Hint_1MlDsa65.use_hint_loop { start := m, «end» := 6#usize } h acc = ok acc' ∧
        (∀ idx (hidx : idx < 6),
          if m.val ≤ idx then
            (∀ j (hj : j < 256),
              ((acc'.val[idx]'(by rw [acc'.property]; exact hidx)).val[j]'(by rw [(acc'.val[idx]'(by rw [acc'.property]; exact hidx)).property]; exact hj)).val < 16) ∧
            toVcvioPoly (acc'.val[idx]'(by rw [acc'.property]; exact hidx)) =
              MLDSA.Concrete.useHint MLDSA.mldsa65
                (toVcvioHintPoly (h.inner.val[idx]'(by rw [h.inner.property]; exact hidx)))
                (toVcvioPoly (r.val[idx]'(by rw [r.property]; exact hidx)))
          else
            acc'.val[idx]'(by rw [acc'.property]; exact hidx) = acc.val[idx]'(by rw [acc.property]; exact hidx)) := by
    intro rem
    induction rem with
    | zero =>
      intro m hrem hle acc _
      refine ⟨acc, ?_, ?_⟩
      · unfold ml_dsa.hint.Hint_1MlDsa65.use_hint_loop
        apply loop_step_done
        unfold ml_dsa.hint.Hint_1MlDsa65.use_hint_loop.body
        apply bind_step (range_next_ge m 6#usize (by change ¬ m.val < 6; omega)); rfl
      · intro idx hidx; rw [ite_eq_right (by omega)]
    | succ k ih =>
      intro m hrem hle acc hacc_eq
      have hm_lt : m.val < 6 := by omega
      obtain ⟨m1, hnext, hm1_val⟩ := range_next_lt m 6#usize hm_lt
      let hm := h.inner.val[m.val]'(by rw [h.inner.property]; exact hm_lt)
      have hhm_ok : Aeneas.Std.Mono.ha_index_usize h.inner m = ok hm := ha_index_ok h.inner m hm_lt
      let pm := r.val[m.val]'(by rw [r.property]; exact hm_lt)
      have hmut : Aeneas.Std.Mono.ha_index_mut_usize acc m = ok (pm, fun v => Std.Array.set acc m v) := by
        rw [ha_index_mut_ok acc m hm_lt]
        exact congrArg (fun x => ok (x, fun v => Std.Array.set acc m v)) (hacc_eq m.val hm_lt (le_refl _))
      obtain ⟨p1, hp1_ok, hp1_lt16, hp1_vcvio⟩ := use_hint_polynomial_refines_vcvio hm pm (hcanon m.val hm_lt)
      let acc1 : module_lattice.algebra.Vector_2 := Std.Array.set acc m p1
      have hacc1_eq : ∀ i (hi : i < 6), m1.val ≤ i →
          acc1.val[i]'(by rw [acc1.property]; exact hi) = r.val[i]'(by rw [r.property]; exact hi) := by
        intro i hi hge
        simp only [acc1, Std.Array.set, Array.from_val]
        rw [List.getElem_set_ne (by omega : m.val ≠ i) _]
        exact hacc_eq i hi (by omega)
      obtain ⟨acc', hloop', hacc'⟩ := ih m1 (by omega) (by omega) acc1 hacc1_eq
      refine ⟨acc', ?_, ?_⟩
      · unfold ml_dsa.hint.Hint_1MlDsa65.use_hint_loop
        apply loop_step_cont (a' := ({ start := m1, «end» := 6#usize }, h, acc1))
        · unfold ml_dsa.hint.Hint_1MlDsa65.use_hint_loop.body
          apply bind_step hnext
          apply bind_step (rfl : module_lattice.maybe_box.MaybeBox_16.Insts.CoreOpsDerefDeref.deref h = ok h.inner)
          apply bind_step hhm_ok
          apply bind_step hmut
          apply bind_step hp1_ok; rfl
        · exact hloop'
      · intro idx hidx
        have hrec := hacc' idx hidx
        by_cases hgt : m1.val ≤ idx
        · rw [ite_eq_left hgt] at hrec; rw [ite_eq_left (by omega)]; exact hrec
        · rw [ite_eq_right hgt] at hrec
          by_cases heq : idx = m.val
          · subst heq; rw [ite_eq_left (le_refl _), hrec]
            simp only [acc1, Std.Array.set, Array.from_val, List.getElem_set_self]
            exact ⟨hp1_lt16, hp1_vcvio⟩
          · rw [ite_eq_right (by omega), hrec]
            simp only [acc1, Std.Array.set, Array.from_val]
            exact List.getElem_set_ne (by omega : m.val ≠ idx) _
  obtain ⟨w1, hw1_ok, hw1_spec⟩ := hloop 6 0#usize rfl (by decide) r (fun _ _ _ => rfl)
  refine ⟨w1, ?_, ?_, ?_⟩
  · unfold ml_dsa.hint.Hint_1MlDsa65.use_hint
    rw [ui9_val]
    apply bind_step (rfl : Aeneas.Std.Mono.range_into_iter { start := 0#usize, «end» := 6#usize } = ok _)
    exact hw1_ok
  · intro i hi
    have hsp := hw1_spec i hi
    rw [ite_eq_left (show (0#usize).val ≤ i from Nat.zero_le _)] at hsp
    exact hsp.1
  · apply Vector.ext; intro i hi
    have hi6 : i < 6 := hi
    change (toVcvioVec6 w1).get ⟨i, hi⟩ =
      (Vector.ofFn fun idx : Fin MLDSA.mldsa65.k =>
        MLDSA.Concrete.useHint MLDSA.mldsa65 ((toVcvioHint h).get idx) ((toVcvioVec6 r).get idx)).get ⟨i, hi⟩
    have h1 : (toVcvioVec6 w1).get ⟨i, hi⟩ = toVcvioPoly (w1.val[i]'(by rw [w1.property]; exact hi6)) := by
      unfold toVcvioVec6; exact Vector.get_ofFn _ _
    have h2 : (toVcvioVec6 r).get ⟨i, hi⟩ = toVcvioPoly (r.val[i]'(by rw [r.property]; exact hi6)) := by
      unfold toVcvioVec6; exact Vector.get_ofFn _ _
    have h3 : (toVcvioHint h).get ⟨i, hi⟩ = toVcvioHintPoly (h.inner.val[i]'(by rw [h.inner.property]; exact hi6)) := by
      unfold toVcvioHint toVcvioHintPoly; exact Vector.get_ofFn (n := 6) _ ⟨i, hi6⟩
    rw [h1, Vector.get_ofFn, h2, h3]
    have hsp := hw1_spec i hi6
    rw [ite_eq_left (show (0#usize).val ≤ i from Nat.zero_le _)] at hsp
    exact hsp.2

end MlDsaExtracted.UseHintSpec
