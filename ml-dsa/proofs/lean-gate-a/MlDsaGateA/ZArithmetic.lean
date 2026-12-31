import MlDsaGateA.Norm
import MlDsaGateA.ZBits

namespace MlDsaGateA.DecodeStrict
open Aeneas Aeneas.Std Result ControlFlow ml_dsa_gate_a ml_dsa.encode module_lattice.algebra

/-- The numerical interpretation of the coefficient and its delayed correction mask
between the two passes of unpack_z_coeffs_inline. -/
def adjust (x neg : Std.U32) : Std.U32 :=
  core.num.U32.wrapping_add x (neg &&& 8380417#u32)

theorem raw_coeff (v mask : Std.U64) (bits : Nat) (hb : bits ≤ 20) (hm : mask.val = 2^bits - 1) :
    ∃ u, U32.Insts.Module_latticeTruncateTruncateU64.truncate (v &&& mask) = ok u ∧
    u.val = v.val % 2^bits := by
  let y : Std.U64 := v &&& mask
  have hy : y.val = v.val % 2^bits := by
    have he : y.val = v.val &&& mask.val := BitVec.toNat_and v.bv mask.bv
    rw [he, hm, Nat.and_two_pow_sub_one_eq_mod]
  have hlt : y.val < 2^32 := by
    rw [hy]; exact lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
      (Nat.pow_le_pow_right (by decide) (by omega))
  let m := core.convert.num.FromU64U32.from core.num.U32.MAX
  have hmask : (y &&& m : Std.U64) = y := by
    apply UScalar.eq_of_val_eq
    have he : (y &&& m : Std.U64).val = y.val &&& m.val := BitVec.toNat_and y.bv m.bv
    rw [he, show m.val = 2^32 - 1 from rfl, Nat.and_two_pow_sub_one_of_lt_two_pow hlt]
  refine ⟨UScalar.cast .U32 y, ?_, ?_⟩
  · unfold U32.Insts.Module_latticeTruncateTruncateU64.truncate
    rw [show lift (core.convert.num.FromU64U32.from core.num.U32.MAX) = ok m from rfl, bind_ok]
    change (do let i ← lift (y &&& m); ok (UScalar.cast .U32 i)) = _
    simp [hmask, lift]
  · change (y.bv.setWidth 32).toNat = _
    rw [BitVec.toNat_setWidth]
    change y.val % 2^32 = _
    rw [Nat.mod_eq_of_lt hlt, hy]

theorem z_coeff_eq (v mask : Std.U64) (b : Std.U32) (bits : Nat)
    (hb : bits ≤ 20) (hm : mask.val = 2^bits - 1) (hgamma : 2^bits = 2 * b.val) :
    ∃ x n, z_coeff v mask b = ok (x,n) ∧ (adjust x n).val < 8380417 ∧
      center (adjust x n) = (b.val : Int) - (v.val % 2^bits : Nat) := by
  obtain ⟨u,hu,hv⟩ := raw_coeff v mask bits hb hm
  have hpow : 2^bits ≤ 2^20 := Nat.pow_le_pow_right (by decide) hb
  have hlim : u.val < 2^bits := hv.symm ▸ Nat.mod_lt v.val (Nat.two_pow_pos bits)
  let d := core.num.U32.wrapping_sub b u
  have hd : d.val = (2^32 - u.val + b.val) % 2^32 := by
    change (b.bv - u.bv).toNat = _
    rw [BitVec.toNat_sub]; rfl
  obtain ⟨s,hs,hsv⟩ := u32_shr_i32_ok d 31#i32 (by decide) (by decide)
  change s.val = d.val / 2^31 at hsv
  refine ⟨d, core.num.U32.wrapping_sub 0#u32 s, ?_, ?_⟩
  · unfold z_coeff
    simp [lift, hu, ElemBaseField.new, ← show d = core.num.U32.wrapping_sub b u from rfl, hs]
  · rw [← hv]
    by_cases h : u.val ≤ b.val
    · have hs0 : s = 0#u32 := UScalar.eq_of_val_eq (by change s.val = 0; omega)
      have he : (adjust d (core.num.U32.wrapping_sub 0#u32 s)).val = d.val := by
        rw [hs0]
        change (d.bv + 0#32).toNat = d.bv.toNat
        simp
      unfold center
      rw [he]; split <;> omega
    · have hs1 : s = 1#u32 := UScalar.eq_of_val_eq (by change s.val = 1; omega)
      have he : (adjust d (core.num.U32.wrapping_sub 0#u32 s)).val = (d.val + 8380417) % 2^32 := by
        rw [hs1]
        change (d.bv + 8380417#32).toNat = _
        rw [BitVec.toNat_add]; rfl
      unfold center
      rw [he]; split <;> omega

/-- Little-endian value of a list of `Std.U8` bytes as a `Nat`. -/
def leBytesNat : List Std.U8 → Nat
  | [] => 0
  | b :: bs => b.val + 256 * leBytesNat bs

theorem leBytesNat_lt (l : List Std.U8) : leBytesNat l < 2 ^ (8 * l.length) := by
  induction l with
  | nil => simp [leBytesNat]
  | cons b bs ih =>
    simp only [leBytesNat, List.length_cons]
    have hb : b.val < 256 := b.hBounds
    have hpow : 2 ^ (8 * (bs.length + 1)) = 256 * 2 ^ (8 * bs.length) := by
      rw [Nat.mul_add, Nat.pow_add]; norm_num; ring
    rw [hpow]; omega

theorem nat_lor_shift8 (a b : Nat) (ha : a < 256) : a ||| (b * 256) = a + 256 * b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  have hmul : b * 256 = b <<< 8 := by rw [Nat.shiftLeft_eq]
  rw [hmul, Nat.testBit_shiftLeft]
  by_cases hi : i < 8
  · have hge : ¬ (8 ≤ i) := by omega
    simp only [hge, decide_false, Bool.false_and, Bool.or_false]
    have hdiv : (a + 256 * b) / 2 ^ i = a / 2 ^ i + 2 ^ (8 - i) * b := by
      have h256 : 256 = 2 ^ i * 2 ^ (8 - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
      rw [h256, Nat.mul_assoc, Nat.add_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.add_comm]
    have heven : 2 ∣ 2 ^ (8 - i) := by
      have : 8 - i = (7 - i) + 1 := by omega
      rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left 2 _
    obtain ⟨m, hm⟩ := heven
    simp only [Nat.testBit_eq_decide_div_mod_eq, hdiv, hm, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  · have hge : 8 ≤ i := by omega
    have ha_bit : a.testBit i = false := by
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hpow : 256 ≤ 2 ^ i := by
        calc 256 = 2 ^ 8 := by norm_num
          _ ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) hge
      rw [Nat.div_eq_of_lt (by omega)]; rfl
    simp only [ha_bit, hge, decide_true, Bool.true_and, Bool.false_or]
    have hdiv : (a + 256 * b) / 2 ^ i = b / 2 ^ (i - 8) := by
      have hpow : 2 ^ i = 256 * 2 ^ (i - 8) := by
        have : 256 = 2 ^ 8 := by norm_num
        rw [this, ← Nat.pow_add, Nat.add_sub_of_le hge]
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_comm, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt ha, Nat.add_zero]
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
private theorem bitvec_fromLEBytes_toNat (l : List Std.U8) :
    (BitVec.fromLEBytes (l.map Std.U8.bv)).toNat = leBytesNat l := by
  induction l with
  | nil => rfl
  | cons b bs ih =>
    rw [List.map_cons]
    unfold BitVec.fromLEBytes
    simp only [leBytesNat, BitVec.toNat_or, BitVec.toNat_setWidth,
               BitVec.toNat_shiftLeft, List.length_cons, List.length_map]
    rw [ih]
    have hb : b.bv.toNat = b.val := rfl
    have hb_lt : b.val < 256 := b.hBounds
    have hpow : 2 ^ (8 * (bs.length + 1)) = 256 * 2 ^ (8 * bs.length) := by
      rw [Nat.mul_add, Nat.pow_add]; norm_num; ring
    have hblt : b.val < 2 ^ (8 * (bs.length + 1)) := by
      rw [hpow]; have := Nat.two_pow_pos (8 * bs.length); nlinarith
    have hbslt : leBytesNat bs < 2 ^ (8 * bs.length) := leBytesNat_lt bs
    have hbslt' : leBytesNat bs < 2 ^ (8 * (bs.length + 1)) := by
      rw [hpow]; nlinarith
    have hshlt : leBytesNat bs * 256 < 2 ^ (8 * (bs.length + 1)) := by
      rw [hpow]; nlinarith
    rw [hb, Nat.mod_eq_of_lt hblt, Nat.mod_eq_of_lt hbslt', Nat.shiftLeft_eq]
    change b.val ||| (leBytesNat bs * 256) % 2 ^ (8 * (bs.length + 1)) = b.val + 256 * leBytesNat bs
    rw [Nat.mod_eq_of_lt hshlt, nat_lor_shift8 _ _ hb_lt]
theorem u64_from_le_bytes_val (a : Array Std.U8 8#usize) :
    (core.num.U64.from_le_bytes a).val = leBytesNat a.val := by
  unfold core.num.U64.from_le_bytes
  simp only [UScalar.val, BitVec.toNat_cast, bitvec_fromLEBytes_toNat]

theorem usize_sub_ok (a b : Usize) (h : b.val ≤ a.val) :
    ∃ c : Usize, (a - b : Result Usize) = ok c ∧ c.val = a.val - b.val := by
  change ∃ c, UScalar.sub a b = ok c ∧ c.val = a.val - b.val
  unfold UScalar.sub
  rw [ite_eq_right (by omega)]
  refine ⟨_, rfl, ?_⟩
  simp only [UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := a.bv.isLt; omega)

theorem u64_sub_ok (a b : Std.U64) (h : b.val ≤ a.val) :
    ∃ c : Std.U64, (a - b : Result Std.U64) = ok c ∧ c.val = a.val - b.val := by
  change ∃ c, UScalar.sub a b = ok c ∧ c.val = a.val - b.val
  unfold UScalar.sub
  rw [ite_eq_right (by omega)]
  refine ⟨_, rfl, ?_⟩
  simp only [UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := a.bv.isLt; omega)

theorem u64_shl_usize_ok (x : Std.U64) (sh : Usize) (hhi : sh.val < 64) :
    ∃ y : Std.U64, (x <<< sh : Result Std.U64) = ok y ∧ y.val = (x.val * 2 ^ sh.val) % 2 ^ 64 := by
  unfold HShiftLeft.hShiftLeft instHShiftLeftUScalarResult UScalar.shiftLeft_UScalar
  have h1 : sh.val < UScalarTy.U64.numBits := hhi
  simp only [UScalar.shiftLeft, h1, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  change (x.bv <<< sh.val).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; rfl

theorem u64_shr_usize_ok (x : Std.U64) (sh : Usize) (hhi : sh.val < 64) :
    ∃ y : Std.U64, (x >>> sh : Result Std.U64) = ok y ∧ y.val = x.val / 2 ^ sh.val := by
  unfold HShiftRight.hShiftRight instHShiftRightUScalarResult UScalar.shiftRight_UScalar
  have h1 : sh.val < UScalarTy.U64.numBits := hhi
  simp only [UScalar.shiftRight, h1, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  change (x.bv >>> sh.val).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

theorem usize_shr_i32_ok (x : Usize) (sh : Std.I32) (hlo : 0 ≤ sh.val) (hhi : sh.val < 32) :
    ∃ y : Usize, (x >>> sh : Result Usize) = ok y ∧ y.val = x.val / 2 ^ sh.val.toNat := by
  unfold HShiftRight.hShiftRight instHShiftRightUScalarIScalarResult UScalar.shiftRight_IScalar
  have h0 : (0 : ℤ) ≤ sh.val := hlo
  have hnb : 32 ≤ UScalarTy.Usize.numBits := by
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  have h1 : sh.val.toNat < UScalarTy.Usize.numBits := by omega
  simp only [h0, ↓reduceIte, UScalar.shiftRight, h1]
  refine ⟨_, rfl, ?_⟩
  change (x.bv >>> sh.val.toNat).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

end MlDsaGateA.DecodeStrict
