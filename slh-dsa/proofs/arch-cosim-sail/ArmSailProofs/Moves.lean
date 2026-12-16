import ArmSailProofs.Basic
import ArmSailProofs.Lanes
import ArmSailProofs.Sha512
import ArmSailProofs.Crypto
import ArmSailProofs.Lanes32
import ArmSailProofs.Sha256
import ArmSailProofs.Sha256Hash
import ArmSailProofs.Neon

/-! Sail `execute` = `Raw.AArch64` for the NEON permutes, shifts, lane moves and register
views: `EXT`, `REV32`/`REV64`, `SHL`/`USHR`/`SRI`, `DUP` (general), `INS` (general and
element), `UMOV`, `FMOV Dd, Xn`, plus the 64-bit read view of a V register and the
`vreinterpretq_*` identities. -/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace ArmSailProofs
open Sail ArmSailSimd ArmSailSimd.Functions
open Aeneas.Std.CoreArch.Raw Aeneas.Std.CoreArch.Raw.AArch64

theorem undefined_int_eq : (undefined_int () : SailM Int) = pure 0 := by
  funext s; cases s; rfl

theorem Elem_read_eq {N : Nat} (v : BitVec N) (e : Int) (size : Nat)
    (h0 : 0 ≤ e) (h : (e + 1) * size ≤ N) :
    Elem_read v e size = pure (getLane v size e.toNat) := by
  unfold Elem_read
  simp only [ConcurrencyInterfaceV1.PreSail.sail_assert, Sail.BitVec.length]
  rw [if_pos (by simp; omega)]
  simp only [pure_bind]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [getLane, BitVec.getLsbD_setWidth, Sail.BitVec.extractLsb, BitVec.getLsbD_extractLsb, BitVec.getLsbD_extractLsb']
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have e1 : ((k:Int) * (size:Int)).toNat = k*size := by rw [← Int.natCast_mul, Int.toNat_natCast]
  have hlt : i < ((k:Int) * size + size - 1).toNat - k*size + 1 := by omega
  simp [e1, hi]
  intro; omega

theorem Elem_set_eq {N : Nat} (v : BitVec N) (e : Int) (size : Nat) (x : BitVec size)
    (hs : 0 < size) (h0 : 0 ≤ e) (h : (e + 1) * size ≤ N) :
    Elem_set v e size x = pure (setLane v e.toNat x) := by
  unfold Elem_set
  simp only [ConcurrencyInterfaceV1.PreSail.sail_assert, Sail.BitVec.length]
  rw [if_pos (by simp; omega)]
  simp only [pure_bind]
  congr 1
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have e1 : ((k:Int) * (size:Int)).toNat = k*size := by rw [← Int.natCast_mul, Int.toNat_natCast]
  simp only [setLane, Sail.BitVec.updateSubrange, Sail.BitVec.updateSubrange', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, e1, Int.toNat_natCast]
  have e2 : (((k:Int) + 1) * size - 1).toNat - k*size + 1 = size := by
    have : ((k:Int) + 1) * size - 1 = ((k*size + size - 1 : Nat) : Int) := by push_cast; rw [Int.add_mul]; omega
    rw [this, Int.toNat_natCast]; omega
  rw [e2]
  rcases Nat.lt_or_ge (i - k*size) size with h2 | h2
  · simp [h2, hi, Bool.and_comm]
  · simp [h2, hi, Bool.and_comm]


/-- Unroll one iteration of a Sail integer for-loop with concrete bounds. -/
macro "sail_unroll" : tactic => `(tactic|
  (rw [IntRange.forIn'.loop.eq_1]
   first
   | rw [dif_pos (by decide)]
   | rw [dif_neg (by decide)]))

theorem getLane_setLane_same {n w : Nat} (v : BitVec n) (j : Nat) (x : BitVec w)
    (h : (j + 1) * w ≤ n) : getLane (setLane v j x) w j = x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have h1 : j * w + k < n := by rw [Nat.add_mul] at h; omega
  simp only [getLane, setLane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have h2 : ¬ (j * w + k < j * w) := by omega
  have h3 : k < n := by omega
  simp [hk, h1, h2, h3]

theorem getLane_setLane_ne {n w : Nat} (v : BitVec n) (i j : Nat) (x : BitVec w)
    (hne : i ≠ j) (hi : (i + 1) * w ≤ n) :
    getLane (setLane v j x) w i = getLane v w i := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have h1 : i * w + k < n := by rw [Nat.add_mul] at hi; omega
  simp only [getLane, setLane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_and,
    BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes]
  have h2 : ¬ (j * w ≤ i * w + k ∧ i * w + k < j * w + w) := by
    rintro ⟨h3, h4⟩
    rcases Nat.lt_or_gt_of_ne hne with h5 | h5
    · have : (i + 1) * w ≤ j * w := Nat.mul_le_mul_right w h5
      rw [Nat.add_mul] at this; omega
    · have : (j + 1) * w ≤ i * w := Nat.mul_le_mul_right w h5
      rw [Nat.add_mul] at this; omega
  by_cases h6 : i * w + k < j * w
  · simp [hk, h1, h6]
  · have h7 : ¬ (i * w + k - j * w < w) := by omega
    simp [hk, h1, h6, h7, BitVec.getLsbD_of_ge x _ (Nat.le_of_not_lt h7)]

theorem getLane_zero {n : Nat} (w i : Nat) : getLane (0 : BitVec n) w i = 0 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp [getLane]

theorem lanes_ext {n : Nat} (w count : Nat) (hn : n = count * w) (u v : BitVec n)
    (h : ∀ i, i < count → getLane u w i = getLane v w i) : u = v := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have hw : 0 < w := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hn; omega)
  have hq : k / w < count := by rw [Nat.div_lt_iff_lt_mul hw]; omega
  have := congrArg (fun x : BitVec w => x.getLsbD (k % w)) (h (k / w) hq)
  simp only [getLane, BitVec.getLsbD_extractLsb', Nat.mod_lt k hw, decide_true, Bool.true_and] at this
  rwa [Nat.mul_comm, Nat.div_add_mod] at this

theorem packLanesGo_high {n w : Nat} (f : Nat → BitVec w) (c m : Nat) (hm : c * w ≤ m) :
    (packLanesGo n w f c).getLsbD m = false := by
  induction c with
  | zero => simp [packLanesGo]
  | succ c ih =>
    have hc : (c + 1) * w = c * w + w := Nat.succ_mul c w
    simp only [packLanesGo, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    rw [ih (by omega), BitVec.getLsbD_of_ge (f c) (m - c * w) (by omega)]
    simp

theorem getLane_packLanesGo {n w : Nat} (f : Nat → BitVec w) (i c : Nat)
    (hi : i < c) (hc : c * w ≤ n) : getLane (packLanesGo n w f c) w i = f i := by
  induction c with
  | zero => omega
  | succ c ih =>
    have hc' : (c + 1) * w = c * w + w := Nat.succ_mul c w
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [getLane, packLanesGo, BitVec.getLsbD_extractLsb', BitVec.getLsbD_or,
      BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    rcases Nat.lt_or_ge i c with h | h
    · have hiw : (i + 1) * w ≤ c * w := Nat.mul_le_mul_right w h
      rw [Nat.succ_mul] at hiw
      have := congrArg (fun x : BitVec w => x.getLsbD k) (ih h (by omega))
      simp only [getLane, BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and] at this
      have h1 : i * w + k < c * w := by omega
      simp [hk, this, h1]
    · have hic : i = c := by omega
      subst hic
      rw [packLanesGo_high f i (i * w + k) (by omega)]
      have h1 : i * w + k < n := by omega
      have h2 : k < n := by omega
      simp [hk, h1, h2]

theorem getLane_packLanes {n w : Nat} (count : Nat) (f : Nat → BitVec w) (i : Nat)
    (hi : i < count) (hc : count * w ≤ n) : getLane (packLanes n w count f) w i = f i :=
  getLane_packLanesGo f i count hi hc


/-! ## Lane and shift helpers -/


theorem mov_ne_cvt : (FPConvOp.FPConvOp_MOV_ItoF == FPConvOp.FPConvOp_CVT_ItoF) = false := rfl
theorem movf_ne_cvt : (FPConvOp.FPConvOp_MOV_FtoI == FPConvOp.FPConvOp_CVT_ItoF) = false := rfl

macro "sail_simp" : tactic => `(tactic|
  simp (config := {decide := true}) only [ConcurrencyInterfaceV1.PreSail.sail_assert, undefined_bitvector_eq,
    undefined_int_eq, pure_bind, bind_assoc, if_true, ite_true, if_false, ite_false, Bool.false_eq_true,
    Bool.false_and, mov_ne_cvt, movf_ne_cvt, Int.reduceToNat, Int.reduceSub, Int.reduceAdd, Int.reduceMul])

theorem zeros_eq {n : Nat} : (Zeros : BitVec n) = 0 := rfl

theorem shiftRight_int_ofNat {w : Nat} (x : BitVec w) (k : Nat) : x >>> ((k : Nat) : Int) = x >>> k := by
  cases k with
  | zero => show BitVec.shiftLeft x 0 = x >>> 0; simp [BitVec.shiftLeft_eq]
  | succ k => rfl

theorem asl_Int_true {n : Nat} (x : BitVec n) : asl_Int x true = pure (x.toNat : Int) := by
  unfold asl_Int; simp

theorem RShr_false (v : Int) (sh : Nat) (h : 0 < sh) : RShr v (sh : Int) false = pure (Int.shiftr v sh) := by
  unfold RShr
  simp only [ConcurrencyInterfaceV1.PreSail.sail_assert]
  rw [if_pos (by simp; omega)]
  simp

theorem iterate_half (k a : Nat) :
    Sail.Nat.iterate (fun x : Int => x / 2) k (a : Int) = ((a / 2 ^ k : Nat) : Int) := by
  induction k generalizing a with
  | zero => simp [Sail.Nat.iterate]
  | succ k ih =>
    simp only [Sail.Nat.iterate]
    have : (a : Int) / 2 = ((a / 2 : Nat) : Int) := by omega
    rw [this, ih, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2]

theorem ushr_lane (x : BitVec 32) (sh : Nat) :
    0 + BitVec.setWidth 32 (integer_subrange (Int.shiftr (x.toNat : Int) (sh : Int)) 31 0) = x >>> sh := by
  rw [show ∀ y : BitVec 32, (0 : BitVec 32) + y = y from fun y => BitVec.zero_add y]
  apply BitVec.eq_of_toNat_eq
  have h1 : Int.shiftr (x.toNat : Int) (sh : Int) = ((x.toNat / 2 ^ sh : Nat) : Int) := iterate_half sh x.toNat
  rw [h1, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hlt : x.toNat / 2 ^ sh < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) x.isLt
  generalize x.toNat / 2 ^ sh = q at hlt ⊢
  simp [integer_subrange, Sail.get_slice_int]
  omega

theorem mask_lt : ∀ n, n < 64 → (BitVec.allOnes 64 >>> n) = (1#64 <<< (64 - n)) - 1#64 := by decide

theorem sri_lane (ai bi : BitVec 64) (sh : Nat) (h1 : sh ≤ 64) :
    ((ai &&& ~~~((Ones : BitVec 64) >>> sh)) ||| (bi >>> sh)) =
      (if sh ≥ 64 then ai else (ai &&& ~~~((1#64 <<< (64 - sh)) - 1#64)) ||| (bi >>> sh)) := by
  have ho : (Ones : BitVec 64) = BitVec.allOnes 64 := rfl
  rw [ho]
  by_cases h : sh ≥ 64
  · have : sh = 64 := by omega
    subst this
    have e1 : BitVec.allOnes 64 >>> 64 = 0#64 := by decide
    have e2 : bi >>> 64 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt bi.isLt]
      rfl
    rw [e1, e2, if_pos (Nat.le_refl 64), BitVec.or_zero,
      show ~~~(0#64) = BitVec.allOnes 64 from by decide, BitVec.and_allOnes]
  · rw [if_neg h, mask_lt sh (by omega)]

theorem ext_lane (a b : BitVec 128) (p : Nat) (hp : p ≤ 128) :
    BitVec.setWidth 128 (Sail.BitVec.extractLsb (BitVec.setWidth (128 * 2) (b +++ a)) ((p : Int) + (128 : Nat) - 1).toNat (p : Int).toNat)
      = (b ++ a).extractLsb' p 128 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have e1 : ((p : Int) + (128 : Nat) - 1).toNat = p + 127 := by omega
  have e2 : (p : Int).toNat = p := Int.toNat_natCast p
  simp only [e1, e2, Sail.BitVec.extractLsb, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb, BitVec.getLsbD_extractLsb', HAppend.hAppend]
  have h3 : i < p + 127 - p + 1 := by omega
  have h4 : p + i < 128 * 2 := by omega
  simp [hi, h3, h4]

theorem vread64_lane {w : Nat} (z : BitVec w) (_hw : 128 ≤ w) :
    BitVec.setWidth 64 (Sail.BitVec.extractLsb z (((64 : Nat) : Int) - 1).toNat 0) =
      vget_low_u8 (BitVec.setWidth 128 (Sail.BitVec.extractLsb z (((128 : Nat) : Int) - 1).toNat 0)) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have h1 : i < 128 := by omega
  simp [Sail.BitVec.extractLsb, vget_low_u8, hi, h1]

theorem combine_lane (a b : BitVec 128) :
    setLane a 1 (getLane b 64 0) = vcombine_u64 (vget_low_u8 a) (vget_low_u8 b) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [setLane, getLane, vcombine_u64, vget_low_u8, BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_allOnes, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h : i < 64
  · simp [h, hi]
  · have h1 : i - 64 < 64 := by omega
    have h2 : i - 64 < 128 := by omega
    simp [h, hi, h1, h2]

/-- `SHL Vd.4S, Vn.4S, #sh` = `vshlq_n_u32` -/
theorem shl4s_eq (d n sh : Nat) :
    execute_aarch64_instrs_vector_shift_left_sisd d 128 4 32 n sh =
      (do CheckFPAdvSIMDEnabled64 ()
          let a ← V_read n 128
          V_set d 128 (vshlq_n_u32 sh a)) := by
  unfold execute_aarch64_instrs_vector_shift_left_sisd
  sail_simp
  refine bind_congr fun _ => ?_
  refine bind_congr fun x => ?_
  simp only [forIn, ForIn'.forIn', IntRange.forIn', Int.reduceSub]
  repeat (sail_unroll; (try sail_simp); (try simp (disch := decide) only [Elem_read_eq, Elem_set_eq, pure_bind, bind_assoc, Int.reduceAdd, Int.reduceSub, Int.reduceToNat]))
  refine congrArg (V_set d 128) ?_
  apply (split128_32 _).trans
  simp (disch := decide) only [getLane_setLane_same, getLane_setLane_ne, shiftLeft_int_ofNat]
  rfl

/-- `FMOV Dd, Xn` = `vcreate_u64` (writes the low 64 bits of `Vd`, zeroing the rest) -/
theorem vcreate_u64_eq (d n : Nat) (hd : d < 32) (r : FPRounding) (u : Bool) :
    execute_aarch64_instrs_float_convert_int d 64 64 n .FPConvOp_MOV_ItoF 0 r u =
      (do CheckFPEnabled64 ()
          let fpcr ← FPCR_read ()
          let _ ← IsMerging fpcr
          let x ← X_read n 64
          V_set d 64 (vcreate_u64 x)) := by
  unfold execute_aarch64_instrs_float_convert_int
  sail_simp
  refine bind_congr fun _ => ?_
  refine bind_congr fun fpcr => ?_
  refine bind_congr fun mg => ?_
  refine bind_congr fun x => ?_
  unfold Vpart_set
  sail_simp
  rw [if_pos (by simp; omega), pure_bind]
  cases mg <;>
  · show V_set d 64 (BitVec.setWidth 64 (Sail.BitVec.extractLsb x 63 0)) = V_set d 64 x
    congr 1
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [Sail.BitVec.extractLsb, hi]
    try omega

/-- Reading the 64-bit view `Dn` of `Vn` = `vget_low_u8` of the 128-bit view -/
theorem vget_low_u8_eq (n : Nat) :
    V_read n 64 = (do let a ← V_read n 128; pure (vget_low_u8 a)) := by
  unfold V_read
  sail_simp
  refine bind_congr fun _ => ?_
  refine bind_congr fun z => ?_
  rw [vread64_lane _ (by decide)]

/-- `USHR Vd.4S, Vn.4S, #sh` (`0 < sh`) = `vshrq_n_u32` -/
theorem ushr4s_eq (d n sh : Nat) (h0 : 0 < sh) :
    execute_aarch64_instrs_vector_shift_right_sisd false d 128 4 32 n false sh true =
      (do CheckFPAdvSIMDEnabled64 ()
          let a ← V_read n 128
          V_set d 128 (vshrq_n_u32 sh a)) := by
  unfold execute_aarch64_instrs_vector_shift_right_sisd
  sail_simp
  refine bind_congr fun _ => ?_
  refine bind_congr fun x => ?_
  simp only [forIn, ForIn'.forIn', IntRange.forIn', Int.reduceSub]
  repeat (sail_unroll; (try sail_simp); (try simp (disch := first | decide | assumption) only [Elem_read_eq, Elem_set_eq, asl_Int_true, RShr_false, pure_bind, bind_assoc, Int.reduceAdd, Int.reduceSub, Int.reduceToNat]))
  refine congrArg (V_set d 128) ?_
  apply (split128_32 _).trans
  simp (disch := decide) only [getLane_setLane_same, getLane_setLane_ne, zeros_eq, getLane_zero, ushr_lane]
  rfl

/-- `SRI Vd.2D, Vn.2D, #sh` (`sh ≤ 64`) = `vsriq_n_u64` (old `Vd` is the insert target) -/
theorem sri2d_eq (d n sh : Nat) (h1 : sh ≤ 64) :
    execute_aarch64_instrs_vector_shift_right_insert_sisd d 128 2 64 n sh =
      (do CheckFPAdvSIMDEnabled64 ()
          let b ← V_read n 128
          let a ← V_read d 128
          V_set d 128 (vsriq_n_u64 sh a b)) := by
  unfold execute_aarch64_instrs_vector_shift_right_insert_sisd
  sail_simp
  refine bind_congr fun _ => ?_
  refine bind_congr fun b => ?_
  refine bind_congr fun a => ?_
  simp only [forIn, ForIn'.forIn', IntRange.forIn', Int.reduceSub]
  repeat (sail_unroll; (try sail_simp); (try simp (disch := decide) only [Elem_read_eq, Elem_set_eq, pure_bind, bind_assoc, Int.reduceAdd, Int.reduceSub, Int.reduceToNat]))
  refine congrArg (V_set d 128) ?_
  apply (split128 _).trans
  simp (disch := decide) only [getLane_setLane_same, getLane_setLane_ne, shiftRight_int_ofNat]
  rw [sri_lane _ _ _ h1, sri_lane _ _ _ h1]
  rfl

/-! ## Instruction theorems -/
/-- `REV64 Vd.16B, Vn.16B` = `vrev64q_u8` -/
theorem rev64_16b_eq (d n : Nat) :
    execute_aarch64_instrs_vector_arithmetic_unary_rev 2 d 128 8 8 n =
      (do CheckFPAdvSIMDEnabled64 ()
          let a ← V_read n 128
          V_set d 128 (vrev64q_u8 a)) := by
  unfold execute_aarch64_instrs_vector_arithmetic_unary_rev
  simp only [undefined_bitvector_eq, undefined_int_eq, pure_bind]
  refine bind_congr fun _ => ?_
  refine bind_congr fun a => ?_
  simp only [forIn, ForIn'.forIn', IntRange.forIn', Int.reduceSub]
  repeat (sail_unroll; simp (disch := decide) only [Elem_read_eq, Elem_set_eq, pure_bind, bind_assoc, Int.reduceAdd, Int.reduceSub, Int.reduceToNat])
  refine congrArg (V_set d 128) ?_
  apply lanes_ext 8 16 rfl
  intro i hi
  iterate 16 (rcases i with _ | i; · simp (disch := decide) only [vrev64q_u8, getLane_setLane_same, getLane_setLane_ne, getLane_packLanes, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, Nat.zero_add])
  omega


/-- `REV32 Vd.16B, Vn.16B` = `vrev32q_u8` -/
theorem rev32_16b_eq (d n : Nat) :
    execute_aarch64_instrs_vector_arithmetic_unary_rev 4 d 128 4 8 n =
      (do CheckFPAdvSIMDEnabled64 ()
          let a ← V_read n 128
          V_set d 128 (vrev32q_u8 a)) := by
  unfold execute_aarch64_instrs_vector_arithmetic_unary_rev
  simp only [undefined_bitvector_eq, undefined_int_eq, pure_bind]
  refine bind_congr fun _ => ?_
  refine bind_congr fun a => ?_
  simp only [forIn, ForIn'.forIn', IntRange.forIn', Int.reduceSub]
  repeat (sail_unroll; simp (disch := decide) only [Elem_read_eq, Elem_set_eq, pure_bind, bind_assoc, Int.reduceAdd, Int.reduceSub, Int.reduceToNat])
  refine congrArg (V_set d 128) ?_
  apply lanes_ext 8 16 rfl
  intro i hi
  iterate 16 (rcases i with _ | i; · simp (disch := decide) only [vrev32q_u8, getLane_setLane_same, getLane_setLane_ne, getLane_packLanes, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, Nat.zero_add])
  omega

/-- `REV32 Vd.8H, Vn.8H` = `vrev32q_u16` -/
theorem rev32_8h_eq (d n : Nat) :
    execute_aarch64_instrs_vector_arithmetic_unary_rev 4 d 128 2 16 n =
      (do CheckFPAdvSIMDEnabled64 ()
          let a ← V_read n 128
          V_set d 128 (vrev32q_u16 a)) := by
  unfold execute_aarch64_instrs_vector_arithmetic_unary_rev
  simp only [undefined_bitvector_eq, undefined_int_eq, pure_bind]
  refine bind_congr fun _ => ?_
  refine bind_congr fun a => ?_
  simp only [forIn, ForIn'.forIn', IntRange.forIn', Int.reduceSub]
  repeat (sail_unroll; simp (disch := decide) only [Elem_read_eq, Elem_set_eq, pure_bind, bind_assoc, Int.reduceAdd, Int.reduceSub, Int.reduceToNat])
  refine congrArg (V_set d 128) ?_
  apply lanes_ext 16 8 rfl
  intro i hi
  iterate 8 (rcases i with _ | i; · simp (disch := decide) only [vrev32q_u16, getLane_setLane_same, getLane_setLane_ne, getLane_packLanes, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, Nat.zero_add])
  omega


/-- `DUP Vd.4S, Wn` = `vdupq_n_u32` -/
theorem dup4s_eq (d n : Nat) :
    execute_aarch64_instrs_vector_transfer_integer_dup d 128 4 32 n =
      (do CheckFPAdvSIMDEnabled64 ()
          let x ← X_read n 32
          V_set d 128 (vdupq_n_u32 x)) := by
  unfold execute_aarch64_instrs_vector_transfer_integer_dup
  sail_simp
  refine bind_congr fun _ => ?_
  refine bind_congr fun x => ?_
  simp only [forIn, ForIn'.forIn', IntRange.forIn', Int.reduceSub]
  repeat (sail_unroll; (try sail_simp); (try simp (disch := decide) only [Elem_read_eq, Elem_set_eq, pure_bind, bind_assoc, Int.reduceAdd, Int.reduceSub, Int.reduceToNat]))
  refine congrArg (V_set d 128) ?_
  apply (split128_32 _).trans
  simp (disch := decide) only [getLane_setLane_same, getLane_setLane_ne]
  rfl

/-- `DUP Vd.2D, Xn` = `vdupq_n_u64` -/
theorem dup2d_eq (d n : Nat) :
    execute_aarch64_instrs_vector_transfer_integer_dup d 128 2 64 n =
      (do CheckFPAdvSIMDEnabled64 ()
          let x ← X_read n 64
          V_set d 128 (vdupq_n_u64 x)) := by
  unfold execute_aarch64_instrs_vector_transfer_integer_dup
  sail_simp
  refine bind_congr fun _ => ?_
  refine bind_congr fun x => ?_
  simp only [forIn, ForIn'.forIn', IntRange.forIn', Int.reduceSub]
  repeat (sail_unroll; (try sail_simp); (try simp (disch := decide) only [Elem_read_eq, Elem_set_eq, pure_bind, bind_assoc, Int.reduceAdd, Int.reduceSub, Int.reduceToNat]))
  refine congrArg (V_set d 128) ?_
  apply (split128 _).trans
  simp (disch := decide) only [getLane_setLane_same, getLane_setLane_ne]
  rfl

/-- `DUP Vd.8B, Wn` = `vdup_n_u8` -/
theorem dup8b_eq (d n : Nat) :
    execute_aarch64_instrs_vector_transfer_integer_dup d 64 8 8 n =
      (do CheckFPAdvSIMDEnabled64 ()
          let x ← X_read n 8
          V_set d 64 (vdup_n_u8 x)) := by
  unfold execute_aarch64_instrs_vector_transfer_integer_dup
  sail_simp
  refine bind_congr fun _ => ?_
  refine bind_congr fun x => ?_
  simp only [forIn, ForIn'.forIn', IntRange.forIn', Int.reduceSub]
  repeat (sail_unroll; (try sail_simp); (try simp (disch := decide) only [Elem_read_eq, Elem_set_eq, pure_bind, bind_assoc, Int.reduceAdd, Int.reduceSub, Int.reduceToNat]))
  refine congrArg (V_set d 64) ?_
  apply lanes_ext 8 8 rfl
  intro i hi
  iterate 8 (rcases i with _ | i; · simp (disch := decide) only [vdup_n_u8, getLane_setLane_same, getLane_setLane_ne, getLane_packLanes, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reduceSub, Nat.zero_add])
  omega

/-- `SHL Vd.2D, Vn.2D, #sh` = `vshlq_n_u64` -/
theorem shl2d_eq (d n sh : Nat) :
    execute_aarch64_instrs_vector_shift_left_sisd d 128 2 64 n sh =
      (do CheckFPAdvSIMDEnabled64 ()
          let a ← V_read n 128
          V_set d 128 (vshlq_n_u64 sh a)) := by
  unfold execute_aarch64_instrs_vector_shift_left_sisd
  sail_simp
  refine bind_congr fun _ => ?_
  refine bind_congr fun x => ?_
  simp only [forIn, ForIn'.forIn', IntRange.forIn', Int.reduceSub]
  repeat (sail_unroll; (try sail_simp); (try simp (disch := decide) only [Elem_read_eq, Elem_set_eq, pure_bind, bind_assoc, Int.reduceAdd, Int.reduceSub, Int.reduceToNat]))
  refine congrArg (V_set d 128) ?_
  apply (split128 _).trans
  simp (disch := decide) only [getLane_setLane_same, getLane_setLane_ne, shiftLeft_int_ofNat]
  rfl

/-- `EXT Vd.16B, Vn.16B, Vm.16B, #(p/8)`: bits `[p, p+128)` of `Vm ++ Vn` -/
theorem ext_gen (d m n p : Nat) (hp : p ≤ 128) :
    execute_aarch64_instrs_vector_transfer_vector_extract d 128 m n (p : Int) =
      (do CheckFPAdvSIMDEnabled64 ()
          let b ← V_read m 128
          let a ← V_read n 128
          V_set d 128 ((b ++ a).extractLsb' p 128)) := by
  unfold execute_aarch64_instrs_vector_transfer_vector_extract
  sail_simp
  refine bind_congr fun _ => ?_
  refine bind_congr fun b => ?_
  refine bind_congr fun a => ?_
  rw [if_pos (by simp; omega), pure_bind, ext_lane a b _ hp]

/-- `EXT` at u16 lane `k` = `vextq_u16 k` -/
theorem ext_8h_eq (d m n k : Nat) (hk : k < 8) :
    execute_aarch64_instrs_vector_transfer_vector_extract d 128 m n ((k * 16 : Nat) : Int) =
      (do CheckFPAdvSIMDEnabled64 ()
          let b ← V_read m 128
          let a ← V_read n 128
          V_set d 128 (vextq_u16 k a b)) := by
  rw [ext_gen d m n (k * 16) (by omega)]
  simp only [vextq_u16, Nat.mod_eq_of_lt hk]

/-- `EXT` at u32 lane `k` = `vextq_u32 k` -/
theorem ext_4s_eq (d m n k : Nat) (hk : k < 4) :
    execute_aarch64_instrs_vector_transfer_vector_extract d 128 m n ((k * 32 : Nat) : Int) =
      (do CheckFPAdvSIMDEnabled64 ()
          let b ← V_read m 128
          let a ← V_read n 128
          V_set d 128 (vextq_u32 k a b)) := by
  rw [ext_gen d m n (k * 32) (by omega)]
  simp only [vextq_u32, Nat.mod_eq_of_lt hk]

/-- `EXT` at u64 lane `k` = `vextq_u64 k` -/
theorem ext_2d_eq (d m n k : Nat) (hk : k < 2) :
    execute_aarch64_instrs_vector_transfer_vector_extract d 128 m n ((k * 64 : Nat) : Int) =
      (do CheckFPAdvSIMDEnabled64 ()
          let b ← V_read m 128
          let a ← V_read n 128
          V_set d 128 (vextq_u64 k a b)) := by
  rw [ext_gen d m n (k * 64) (by omega)]
  simp only [vextq_u64, Nat.mod_eq_of_lt hk]

/-- `INS Vd.H[k], Wn` = `vsetq_lane_u16 k` -/
theorem ins_h_eq (d n k : Nat) (hk : k < 8) :
    execute_aarch64_instrs_vector_transfer_integer_insert d 128 16 (k : Int) n =
      (do CheckFPAdvSIMDEnabled64 ()
          let x ← X_read n 16
          let a ← V_read d 128
          V_set d 128 (vsetq_lane_u16 k x a)) := by
  unfold execute_aarch64_instrs_vector_transfer_integer_insert
  sail_simp
  refine bind_congr fun _ => ?_
  refine bind_congr fun x => ?_
  refine bind_congr fun a => ?_
  rw [Elem_set_eq _ _ _ _ (by decide) (by omega) (by omega), pure_bind, vsetq_lane_u16, Nat.mod_eq_of_lt hk, Int.toNat_natCast]

/-- `INS Vd.S[k], Wn` = `vsetq_lane_u32 k` -/
theorem ins_s_eq (d n k : Nat) (hk : k < 4) :
    execute_aarch64_instrs_vector_transfer_integer_insert d 128 32 (k : Int) n =
      (do CheckFPAdvSIMDEnabled64 ()
          let x ← X_read n 32
          let a ← V_read d 128
          V_set d 128 (vsetq_lane_u32 k x a)) := by
  unfold execute_aarch64_instrs_vector_transfer_integer_insert
  sail_simp
  refine bind_congr fun _ => ?_
  refine bind_congr fun x => ?_
  refine bind_congr fun a => ?_
  rw [Elem_set_eq _ _ _ _ (by decide) (by omega) (by omega), pure_bind, vsetq_lane_u32, Nat.mod_eq_of_lt hk, Int.toNat_natCast]

/-- `UMOV Xd, Vn.D[k]` = `vgetq_lane_u64 k` -/
theorem umov_d_eq (d n k : Nat) (hk : k < 2) :
    execute_aarch64_instrs_vector_transfer_integer_move_unsigned d 64 64 128 (k : Int) n =
      (do (if ((k : Int) == 0) = true then CheckFPEnabled64 () else CheckFPAdvSIMDEnabled64 ())
          let a ← V_read n 128
          X_set d 64 (vgetq_lane_u64 k a)) := by
  unfold execute_aarch64_instrs_vector_transfer_integer_move_unsigned
  sail_simp
  refine bind_congr fun _ => ?_
  refine bind_congr fun a => ?_
  rw [Elem_read_eq _ _ _ (by omega) (by omega), pure_bind, vgetq_lane_u64, Nat.mod_eq_of_lt hk, Int.toNat_natCast]
  congr 1

/-- `INS Vd.D[1], Vn.D[0]` = `vcombine_u64 (low Vd) (low Vn)` -/
theorem vcombine_u64_eq (d n : Nat) :
    execute_aarch64_instrs_vector_transfer_vector_insert d 1 64 128 n 0 =
      (do CheckFPAdvSIMDEnabled64 ()
          let b ← V_read n 128
          let a ← V_read d 128
          V_set d 128 (vcombine_u64 (vget_low_u8 a) (vget_low_u8 b))) := by
  unfold execute_aarch64_instrs_vector_transfer_vector_insert
  sail_simp
  refine bind_congr fun _ => ?_
  refine bind_congr fun b => ?_
  refine bind_congr fun a => ?_
  simp (disch := decide) only [Elem_read_eq, Elem_set_eq, pure_bind, Int.reduceToNat]
  rw [combine_lane]

/-- `INS Vd.D[1], Vn.D[0]` = `vcombine_u8 (low Vd) (low Vn)` -/
theorem vcombine_u8_eq (d n : Nat) :
    execute_aarch64_instrs_vector_transfer_vector_insert d 1 64 128 n 0 =
      (do CheckFPAdvSIMDEnabled64 ()
          let b ← V_read n 128
          let a ← V_read d 128
          V_set d 128 (vcombine_u8 (vget_low_u8 a) (vget_low_u8 b))) := vcombine_u64_eq d n

/-- `FMOV Dd, Xn` = `vdup_n_u64` -/
theorem vdup_n_u64_eq (d n : Nat) (hd : d < 32) (r : FPRounding) (u : Bool) :
    execute_aarch64_instrs_float_convert_int d 64 64 n .FPConvOp_MOV_ItoF 0 r u =
      (do CheckFPEnabled64 ()
          let fpcr ← FPCR_read ()
          let _ ← IsMerging fpcr
          let x ← X_read n 64
          V_set d 64 (vdup_n_u64 x)) := vcreate_u64_eq d n hd r u

/-- `vreinterpretq_*` is the identity on the 128-bit register value (no instruction). -/
theorem reinterpretq_u16_u32_eq (n : Nat) : (do let a ← V_read n 128; pure (vreinterpretq_u16_u32 a)) = V_read n 128 := bind_pure _
theorem reinterpretq_u16_u64_eq (n : Nat) : (do let a ← V_read n 128; pure (vreinterpretq_u16_u64 a)) = V_read n 128 := bind_pure _
theorem reinterpretq_u32_u16_eq (n : Nat) : (do let a ← V_read n 128; pure (vreinterpretq_u32_u16 a)) = V_read n 128 := bind_pure _
theorem reinterpretq_u32_u8_eq (n : Nat) : (do let a ← V_read n 128; pure (vreinterpretq_u32_u8 a)) = V_read n 128 := bind_pure _
theorem reinterpretq_u64_u8_eq (n : Nat) : (do let a ← V_read n 128; pure (vreinterpretq_u64_u8 a)) = V_read n 128 := bind_pure _
theorem reinterpretq_u8_u32_eq (n : Nat) : (do let a ← V_read n 128; pure (vreinterpretq_u8_u32 a)) = V_read n 128 := bind_pure _
theorem reinterpretq_u8_u64_eq (n : Nat) : (do let a ← V_read n 128; pure (vreinterpretq_u8_u64 a)) = V_read n 128 := bind_pure _

end ArmSailProofs
