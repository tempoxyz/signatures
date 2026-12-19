import MlDsaExtracted.DecodeSpec
import MlDsaExtracted.HintDecodeSpec
import LatticeCrypto.MLDSA.Arithmetic

/-!
# Step 3b: ML-DSA-65 Signature Decoding Refinement against VCVio

Proves over the Aeneas-extracted Rust MIR of `ml_dsa_extract_harness`:
1. `poly_z_unpack_refines_vcvio` and `decode_z_refines_vcvio`: the 20-bit `BitPack::unpack`
   fast path for ML-DSA-65 `z` refines VCVio's `MLDSA.Concrete.polyZUnpack MLDSA.mldsa65`
   and produces canonical field elements `< 8380417`.
2. `infinity_norm_chunk_spec`, `poly_infinity_norm_spec`, `vec_infinity_norm_spec`:
   the extracted branchless `Vector_1::infinity_norm` equals VCVio's `MLDSA.polyVecNorm`
   on canonical field elements.
3. `ml_dsa_65_sig_try_from_refines_vcvio`: extracted `ml_dsa_65_sig_try_from` never panics
   and returns `ok (some sig)` if and only if VCVio's `MLDSA.Concrete.sigDecode MLDSA.mldsa65`
   returns `some (cTilde, z, h)` **and** `MLDSA.polyVecNorm z < MLDSA.mldsa65.gamma1 - MLDSA.mldsa65.beta`,
   with equal fields (`toVcvioSig sig = (cTilde, z, h)`).
4. `ml_dsa_65_sig_decode_vs_vcvio_divergence`: explicit 3309-byte all-zero counterexample
   witnessing that VCVio's `sigDecode` omits the `‖z‖∞ < γ₁ - β` check (deferring it to
   `MLDSA.fipsVerify`), whereas Rust's `Signature::decode` / `try_from` enforces it eagerly.

Zero `sorry`, `admit`, `axiom`, `opaque`, `native_decide`, or `bv_decide`.
-/

namespace MlDsaExtracted.SigDecodeSpec

open Aeneas Aeneas.Std Result ControlFlow
open ml_dsa_extract_harness
open MLDSA MLDSA.Concrete
open MlDsaExtracted.VcvioEncodingBridge
open MlDsaExtracted.DecodeSpec
open MlDsaExtracted.HintDecodeSpec

/-! ## Canonicality predicates and generic Aeneas stepping helpers -/

/-- Canonical field element predicate: `val < q = 8380417`. -/
def isCanonicalPoly (p : module_lattice.algebra.Polynomial) : Prop :=
  ∀ i (hi : i < 256), (p.val[i]'(by rw [p.property]; exact hi)).val < 8380417

def isCanonicalVec5 (v : module_lattice.algebra.Vector_1) : Prop :=
  ∀ m (hm : m < 5), isCanonicalPoly (v.val[m]'(by rw [v.property]; exact hm))

private theorem basefield_Q_eq :
    ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q = 8380417#u32 := by
  unfold ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q; rfl

private theorem loop_step_done {α β : Type} {f : α → Result (ControlFlow α β)} {a : α} {b : β}
    (h : f a = ok (done b)) : loop f a = ok b := by
  rw [loop.eq_1, h, bind_ok]

private theorem loop_step_cont {α β : Type} {f : α → Result (ControlFlow α β)} {a a' : α} {b : β}
    (h : f a = ok (cont a')) (h2 : loop f a' = ok b) : loop f a = ok b := by
  rw [loop.eq_1, h, bind_ok]; exact h2

private theorem usize_sub_ok (a b : Usize) (h : b.val ≤ a.val) :
    ∃ c : Usize, (a - b : Result Usize) = ok c ∧ c.val = a.val - b.val := by
  change ∃ c, UScalar.sub a b = ok c ∧ c.val = a.val - b.val
  unfold UScalar.sub
  rw [ite_eq_right (by omega)]
  refine ⟨_, rfl, ?_⟩
  simp only [UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := a.bv.isLt; omega)

private theorem u32_sub_ok (a b : Std.U32) (h : b.val ≤ a.val) :
    ∃ c : Std.U32, (a - b : Result Std.U32) = ok c ∧ c.val = a.val - b.val := by
  change ∃ c, UScalar.sub a b = ok c ∧ c.val = a.val - b.val
  unfold UScalar.sub
  rw [ite_eq_right (by omega)]
  refine ⟨_, rfl, ?_⟩
  simp only [UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := a.bv.isLt; omega)

private theorem u64_sub_ok (a b : Std.U64) (h : b.val ≤ a.val) :
    ∃ c : Std.U64, (a - b : Result Std.U64) = ok c ∧ c.val = a.val - b.val := by
  change ∃ c, UScalar.sub a b = ok c ∧ c.val = a.val - b.val
  unfold UScalar.sub
  rw [ite_eq_right (by omega)]
  refine ⟨_, rfl, ?_⟩
  simp only [UScalar.val, BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt (by have := a.bv.isLt; omega)

private theorem array_index_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Array.index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  unfold Array.index_usize
  have hlt : i.val < a.val.length := by rw [a.property]; exact hi
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) = ok _
  rw [List.getElem?_eq_getElem hlt]

private theorem ha_index_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Aeneas.Std.Mono.ha_index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact hi)) :=
  array_index_ok a i hi

private theorem slice_index_ok {α : Type} (s : Slice α) (i : Usize) (hi : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val[i.val]'hi) := by
  unfold Slice.index_usize
  simp [hi]

private theorem array_index_mut_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Array.index_mut_usize a i =
      ok (a.val[i.val]'(by rw [a.property]; exact hi), fun v => Std.Array.set a i v) := by
  unfold Array.index_mut_usize
  apply bind_step (array_index_ok a i hi); rfl

private theorem ha_index_mut_ok {α : Type} {N : Usize} (a : Array α N) (i : Usize) (hi : i.val < N.val) :
    Aeneas.Std.Mono.ha_index_mut_usize a i =
      ok (a.val[i.val]'(by rw [a.property]; exact hi), fun v => Std.Array.set a i v) :=
  array_index_mut_ok a i hi

private theorem array_index_range_u32_ok {N : Usize} (a : Array Std.U32 N) (lo hi : Usize)
    (hle : lo.val ≤ hi.val) (hhi : hi.val ≤ N.val) :
    ∃ s : Slice Std.U32,
      Aeneas.Std.Mono.array_index_range a { start := lo, «end» := hi } = ok s ∧
      s.val = (a.val.drop lo.val).take (hi.val - lo.val) := by
  unfold Aeneas.Std.Mono.array_index_range Aeneas.Std.Mono.slice_index_range core.slice.index.SliceIndexRangeUsizeSlice.index
  have hle' : lo ≤ hi := hle
  have hhi' : hi.val ≤ (a.to_slice).length := by
    simp [Array.to_slice, Slice.length, Slice.from_val, a.property]; exact hhi
  simp only [hle', hhi', and_self, ↓reduceIte]
  exact ⟨_, rfl, by simp [Array.to_slice, Slice.from_val, List.slice]⟩

private theorem u64_shl_i32_ok (x : Std.U64) (sh : Std.I32) (hlo : 0 ≤ sh.val) (hhi : sh.val < 64) :
    ∃ y : Std.U64, (x <<< sh : Result Std.U64) = ok y ∧ y.val = (x.val * 2 ^ sh.val.toNat) % 2 ^ 64 := by
  unfold HShiftLeft.hShiftLeft instHShiftLeftUScalarIScalarResult UScalar.shiftLeft_IScalar
  have h0 : (0 : ℤ) ≤ sh.val := hlo
  have h1 : sh.val.toNat < UScalarTy.U64.numBits := by change sh.val.toNat < 64; omega
  simp only [h0, ↓reduceIte, UScalar.shiftLeft, h1]
  refine ⟨_, rfl, ?_⟩
  change (x.bv <<< sh.val.toNat).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; rfl

private theorem u64_shl_usize_ok (x : Std.U64) (sh : Usize) (hhi : sh.val < 64) :
    ∃ y : Std.U64, (x <<< sh : Result Std.U64) = ok y ∧ y.val = (x.val * 2 ^ sh.val) % 2 ^ 64 := by
  unfold HShiftLeft.hShiftLeft instHShiftLeftUScalarResult UScalar.shiftLeft_UScalar
  have h1 : sh.val < UScalarTy.U64.numBits := hhi
  simp only [UScalar.shiftLeft, h1, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  change (x.bv <<< sh.val).toNat = _
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; rfl

private theorem u64_shr_usize_ok (x : Std.U64) (sh : Usize) (hhi : sh.val < 64) :
    ∃ y : Std.U64, (x >>> sh : Result Std.U64) = ok y ∧ y.val = x.val / 2 ^ sh.val := by
  unfold HShiftRight.hShiftRight instHShiftRightUScalarResult UScalar.shiftRight_UScalar
  have h1 : sh.val < UScalarTy.U64.numBits := hhi
  simp only [UScalar.shiftRight, h1, ↓reduceIte]
  refine ⟨_, rfl, ?_⟩
  change (x.bv >>> sh.val).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

private theorem u32_shr_i32_ok (x : Std.U32) (sh : Std.I32) (hlo : 0 ≤ sh.val) (hhi : sh.val < 32) :
    ∃ y : Std.U32, (x >>> sh : Result Std.U32) = ok y ∧ y.val = x.val / 2 ^ sh.val.toNat := by
  unfold HShiftRight.hShiftRight instHShiftRightUScalarIScalarResult UScalar.shiftRight_IScalar
  have h0 : (0 : ℤ) ≤ sh.val := hlo
  have h1 : sh.val.toNat < UScalarTy.U32.numBits := by change sh.val.toNat < 32; omega
  simp only [h0, ↓reduceIte, UScalar.shiftRight, h1]
  refine ⟨_, rfl, ?_⟩
  change (x.bv >>> sh.val.toNat).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

private theorem usize_shr_i32_ok (x : Usize) (sh : Std.I32) (hlo : 0 ≤ sh.val) (hhi : sh.val < 32) :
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

private theorem from_u64_u8_val (b : Std.U8) : (core.convert.num.FromU64U8.from b).val = b.val := by
  unfold core.convert.num.FromU64U8.from
  change (b.bv.setWidth 64).toNat = b.bv.toNat
  rw [BitVec.toNat_setWidth]
  have hb : b.bv.toNat < 2 ^ 8 := b.bv.isLt
  exact Nat.mod_eq_of_lt (lt_trans hb (by decide))

/-! ## Part 1: 20-bit `BitPack::unpack` for `z` -/

/-- Helper: branchless `b - val mod Q` for `b = 524288` and `val < 2^20`. -/
private theorem z_sub_mod_q_spec (val : Std.U32) (hval : val.val < 2 ^ 20) :
    let diff := core.num.U32.wrapping_sub 524288#u32 val
    ∃ r : Std.U32,
      (do
        let i2 ← diff >>> 31#i32
        let i3 ← core.num.U32.wrapping_neg i2
        let i4 ← lift (ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q &&& i3)
        let i5 ← lift (core.num.U32.wrapping_add diff i4)
        module_lattice.algebra.ElemBaseField.new i5) = ok r ∧
      r.val < 8380417 ∧
      (r.val : Coeff) = (((524288 : ℤ) - (val.val : ℤ)) : Coeff) := by
  intro diff
  have hQ := basefield_Q_eq
  obtain ⟨i2, hi2_ok, hi2_val⟩ := u32_shr_i32_ok diff 31#i32 (by decide) (by decide)
  have h31 : (31#i32).val.toNat = 31 := rfl
  rw [h31] at hi2_val
  by_cases hle : val.val ≤ 524288
  · have hdiff_val : diff.val = 524288 - val.val := by
      change (BitVec.ofNat 32 524288 - val.bv).toNat = 524288 - val.val
      rw [BitVec.toNat_sub]; have hv : val.bv.toNat = val.val := rfl; rw [hv]; simp; omega
    have hi2_0 : i2 = 0#u32 := by
      apply UScalar.eq_of_val_eq; rw [hi2_val, hdiff_val]; change (524288 - val.val) / 2 ^ 31 = 0; omega
    have hneg : core.num.U32.wrapping_neg i2 = ok 0#u32 := by rw [hi2_0]; rfl
    have hand : (8380417#u32 &&& 0#u32) = 0#u32 := by decide
    have hadd : core.num.U32.wrapping_add diff 0#u32 = diff := by
      apply UScalar.eq_of_val_eq; change (diff.bv + 0#32).toNat = diff.bv.toNat; simp
    refine ⟨diff, ?_, by omega, ?_⟩
    · apply bind_step hi2_ok
      apply bind_step hneg
      rw [hQ, hand]
      apply bind_step (rfl : lift 0#u32 = ok 0#u32)
      rw [hadd]
      apply bind_step (rfl : lift diff = ok diff)
      unfold module_lattice.algebra.ElemBaseField.new; rfl
    · rw [hdiff_val]
      have hz : ((524288 - val.val : ℕ) : ℤ) = (524288 : ℤ) - (val.val : ℤ) := by omega
      rw [← Int.cast_natCast (R := Coeff), hz, Int.cast_sub, Int.cast_natCast]
  · have hdiff_val : diff.val = 2 ^ 32 + 524288 - val.val := by
      change (BitVec.ofNat 32 524288 - val.bv).toNat = 2 ^ 32 + 524288 - val.val
      rw [BitVec.toNat_sub]; have hv : val.bv.toNat = val.val := rfl; rw [hv]; simp; omega
    have hi2_1 : i2 = 1#u32 := by
      apply UScalar.eq_of_val_eq; rw [hi2_val, hdiff_val]; change (2 ^ 32 + 524288 - val.val) / 2 ^ 31 = 1; omega
    have hneg : core.num.U32.wrapping_neg i2 = ok 4294967295#u32 := by
      rw [hi2_1]; unfold core.num.U32.wrapping_neg; rfl
    have hand : (8380417#u32 &&& 4294967295#u32) = 8380417#u32 := by decide
    let r := core.num.U32.wrapping_add diff 8380417#u32
    have hr_val : r.val = 8380417 + 524288 - val.val := by
      change (diff.bv + BitVec.ofNat 32 8380417).toNat = 8380417 + 524288 - val.val
      rw [BitVec.toNat_add]; have hd : diff.bv.toNat = diff.val := rfl; rw [hd, hdiff_val]; simp; omega
    refine ⟨r, ?_, by omega, ?_⟩
    · apply bind_step hi2_ok
      apply bind_step hneg
      rw [hQ, hand]
      apply bind_step (rfl : lift 8380417#u32 = ok 8380417#u32)
      apply bind_step (rfl : lift r = ok r)
      unfold module_lattice.algebra.ElemBaseField.new; rfl
    · rw [hr_val]
      have hz : ((8380417 + 524288 - val.val : ℕ) : ℤ) = (8380417 : ℤ) + ((524288 : ℤ) - (val.val : ℤ)) := by omega
      rw [← Int.cast_natCast (R := Coeff), hz, Int.cast_add]
      have hq0 : ((8380417 : ℤ) : Coeff) = 0 := by decide
      rw [hq0, zero_add, Int.cast_sub, Int.cast_natCast]

/-- Two-iteration high-byte loader in `unpack_loop2_loop0`. -/
private theorem z_unpack_hi_spec (enc : Array Std.U8 640#usize) (b_off : Usize)
    (hboff : b_off.val + 10 ≤ 640) :
    ∃ hi : Std.U64,
      module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop2_loop0
        enc b_off 0#u64 10#usize = ok hi ∧
      hi.val = (enc.val[b_off.val + 8]'(by rw [enc.property]; change b_off.val + 8 < 640; omega)).val +
        256 * (enc.val[b_off.val + 9]'(by rw [enc.property]; change b_off.val + 9 < 640; omega)).val := by
  obtain ⟨c9, hsub1, hc9_val⟩ := usize_sub_ok 10#usize 1#usize (by decide)
  have hc9_eq : c9 = 9#usize := UScalar.eq_of_val_eq (by change c9.val = 9; change c9.val = 10 - 1 at hc9_val; omega)
  subst hc9_eq
  obtain ⟨c8, hsub2, hc8_val⟩ := usize_sub_ok 9#usize 1#usize (by decide)
  have hc8_eq : c8 = 8#usize := UScalar.eq_of_val_eq (by change c8.val = 8; change c8.val = 9 - 1 at hc8_val; omega)
  subst hc8_eq
  obtain ⟨idx9, hb9_add, hidx9_val⟩ := usize_add_ok b_off 9#usize (by scalar_tac)
  obtain ⟨idx8, hb8_add, hidx8_val⟩ := usize_add_ok b_off 8#usize (by scalar_tac)
  have hi9_eq : idx9.val = b_off.val + 9 := hidx9_val
  have hi8_eq : idx8.val = b_off.val + 8 := hidx8_val
  let b9 := enc.val[b_off.val + 9]'(by rw [enc.property]; change b_off.val + 9 < 640; omega)
  let b8 := enc.val[b_off.val + 8]'(by rw [enc.property]; change b_off.val + 8 < 640; omega)
  have hidx9 : Aeneas.Std.Mono.ha_index_usize enc idx9 = ok b9 := by
    rw [ha_index_ok enc idx9 (by change idx9.val < 640; omega)]
    congr 1; simp only [b9, hi9_eq]
  have hidx8 : Aeneas.Std.Mono.ha_index_usize enc idx8 = ok b8 := by
    rw [ha_index_ok enc idx8 (by change idx8.val < 640; omega)]
    congr 1; simp only [b8, hi8_eq]
  obtain ⟨z0, hshl1, hz0_val⟩ := u64_shl_i32_ok 0#u64 8#i32 (by decide) (by decide)
  have hz0_eq : z0 = 0#u64 := UScalar.eq_of_val_eq (by rw [hz0_val]; decide)
  subst hz0_eq
  let hi1 : Std.U64 := 0#u64 ||| core.convert.num.FromU64U8.from b9
  have hhi1_val : hi1.val = b9.val := by
    have hor : hi1.val = (0#u64).val ||| (core.convert.num.FromU64U8.from b9).val := by
      change (0#64 ||| (core.convert.num.FromU64U8.from b9).bv).toNat = _; rw [BitVec.toNat_or]; rfl
    rw [hor, from_u64_u8_val]; simp
  obtain ⟨s, hs_ok, hs_val⟩ := u64_shl_i32_ok hi1 8#i32 (by decide) (by decide)
  have hb9_lt : b9.val < 256 := b9.hBounds
  have hs_val' : s.val = b9.val * 256 := by
    rw [hs_val, hhi1_val]; change (b9.val * 2 ^ 8) % 2 ^ 64 = b9.val * 256
    rw [Nat.mod_eq_of_lt (by omega)]; rfl
  let hi2 : Std.U64 := s ||| core.convert.num.FromU64U8.from b8
  have hhi2_val : hi2.val = b8.val + 256 * b9.val := by
    have hb8_lt : b8.val < 256 := b8.hBounds
    have hor : hi2.val = s.val ||| (core.convert.num.FromU64U8.from b8).val := by
      change (s.bv ||| (core.convert.num.FromU64U8.from b8).bv).toNat = _; rw [BitVec.toNat_or]; rfl
    rw [hor, hs_val', from_u64_u8_val, Nat.lor_comm, nat_lor_shift8 _ _ hb8_lt]
  refine ⟨hi2, ?_, hhi2_val⟩
  unfold module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop2_loop0
  apply loop_step_cont (a' := (hi1, 9#usize))
  · unfold module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop2_loop0.body
    simp only [show (10#usize > 8#usize) from by decide, ↓reduceIte]
    apply bind_step hsub1; apply bind_step hshl1; apply bind_step hb9_add; apply bind_step hidx9
    apply bind_step (rfl : lift (core.convert.num.FromU64U8.from b9) = ok _)
    apply bind_step (rfl : lift hi1 = ok hi1); rfl
  apply loop_step_cont (a' := (hi2, 8#usize))
  · unfold module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop2_loop0.body
    simp only [show (9#usize > 8#usize) from by decide, ↓reduceIte]
    apply bind_step hsub2; apply bind_step hs_ok; apply bind_step hb8_add; apply bind_step hidx8
    apply bind_step (rfl : lift (core.convert.num.FromU64U8.from b8) = ok _)
    apply bind_step (rfl : lift hi2 = ok hi2); rfl
  apply loop_step_done
  unfold module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop2_loop0.body
  simp only [show ¬ (8#usize > 8#usize) from by decide, ↓reduceIte]

private theorem nat_lor_shift4 (a b : ℕ) (ha : a < 16) : a ||| (b * 16) = a + 16 * b := by
  apply Nat.eq_of_testBit_eq; intro t
  rw [Nat.testBit_or, show b * 16 = b <<< 4 from (Nat.shiftLeft_eq b 4).symm, Nat.testBit_shiftLeft]
  by_cases ht4 : t < 4
  · rw [decide_eq_false (by omega), Bool.false_and, Bool.or_false]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hpow4 : (16 : ℕ) = 2 ^ t * 2 ^ (4 - t) := by
      have : (16 : ℕ) = 2 ^ 4 := rfl
      rw [this, ← Nat.pow_add]; congr 1; omega
    have hdiv : (a + 16 * b) / 2 ^ t = a / 2 ^ t + 2 ^ (4 - t) * b := by
      rw [hpow4, Nat.mul_assoc, Nat.add_mul_div_left _ _ (Nat.two_pow_pos t)]
    rw [hdiv]
    have heven : 2 ^ (4 - t) = 2 * 2 ^ (3 - t) := by rw [← Nat.pow_succ']; congr 1; omega
    rw [heven, Nat.mul_assoc, Nat.add_mul_mod_self_left]
  · rw [Nat.testBit_lt_two_pow (show a < 2 ^ t from lt_of_lt_of_le (show a < 2 ^ 4 from ha) (Nat.pow_le_pow_right (by decide) (by omega))),
        Bool.false_or, decide_eq_true (by omega), Bool.true_and]
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv : (a + 16 * b) / 2 ^ t = b / 2 ^ (t - 4) := by
      have ht_eq : 2 ^ t = 16 * 2 ^ (t - 4) := by
        have : (16 : ℕ) = 2 ^ 4 := rfl
        rw [this, ← Nat.pow_add]; congr 1; omega
      have hdiv16 : (a + 16 * b) / 16 = b := by omega
      rw [ht_eq, ← Nat.div_div_eq_div_mul, hdiv16]
    rw [hdiv]

/-- Bitwise equality between the 4 unpacked 20-bit integers in a 10-byte block and VCVio's
    `Nat.ofDigits 2` over the corresponding 20 bits of `arrayToByteArray enc`. -/
private theorem z_block_20bit_val_eq (enc : Array Std.U8 640#usize)
    (block : ℕ) (hblock : block < 64)
    (lo hi : Std.U64)
    (hlo : lo.val = leBytesNat (List.ofFn fun j : Fin 8 => enc.val[block * 10 + j.val]'(by rw [enc.property]; change block * 10 + j.val < 640; omega)))
    (hhi : hi.val = (enc.val[block * 10 + 8]'(by rw [enc.property]; change block * 10 + 8 < 640; omega)).val +
      256 * (enc.val[block * 10 + 9]'(by rw [enc.property]; change block * 10 + 9 < 640; omega)).val)
    (k : Fin 4) :
    let raw : ℕ :=
      match k.val with
      | 0 => lo.val % 2 ^ 20
      | 1 => (lo.val / 2 ^ 20) % 2 ^ 20
      | 2 => (lo.val / 2 ^ 40) % 2 ^ 20
      | _ => ((lo.val / 2 ^ 60) ||| ((hi.val * 2 ^ 4) % 2 ^ 64)) % 2 ^ 20
    raw = Nat.ofDigits 2 (List.ofFn fun j : Fin 20 =>
      byteBit (getByteD (arrayToByteArray enc) (((block * 4 + k.val) * 20 + j.val) / 8))
        (((block * 4 + k.val) * 20 + j.val) % 8)) := by
  intro raw
  let bs10 : List Std.U8 := List.ofFn fun j : Fin 10 =>
    enc.val[block * 10 + j.val]'(by rw [enc.property]; change block * 10 + j.val < 640; omega)
  have hbs10_len : bs10.length = 10 := by simp [bs10]
  let W : ℕ := leBytesNat bs10
  have hW_split : W = lo.val + 2 ^ 64 * hi.val := by
    have h10 : bs10 = (List.ofFn fun j : Fin 8 => enc.val[block * 10 + j.val]'(by rw [enc.property]; change block * 10 + j.val < 640; omega)) ++
        [enc.val[block * 10 + 8]'(by rw [enc.property]; change block * 10 + 8 < 640; omega),
         enc.val[block * 10 + 9]'(by rw [enc.property]; change block * 10 + 9 < 640; omega)] := by
      apply List.ext_getElem (by simp [bs10])
      intro i hi1 hi2
      simp only [bs10, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
      by_cases hi8 : i < 8
      · simp [hi8]
      · simp only [hi8, ↓reduceDIte]
        have : i = 8 ∨ i = 9 := by simp [bs10] at hi1; omega
        rcases this with rfl | rfl <;> rfl
    change leBytesNat bs10 = _
    rw [h10, leBytesNat_append, ← hlo]
    simp [leBytesNat, hhi]
  have hraw_eq_W : raw = (W / 2 ^ (k.val * 20)) % 2 ^ 20 := by
    have hlo_lt : lo.val < 2 ^ 64 := lo.hBounds
    have hhi_lt : hi.val < 2 ^ 16 := by
      have h8 : (enc.val[block * 10 + 8]'(by rw [enc.property]; change block * 10 + 8 < 640; omega)).val < 256 :=
        (enc.val[block * 10 + 8]'(by rw [enc.property]; change block * 10 + 8 < 640; omega)).hBounds
      have h9 : (enc.val[block * 10 + 9]'(by rw [enc.property]; change block * 10 + 9 < 640; omega)).val < 256 :=
        (enc.val[block * 10 + 9]'(by rw [enc.property]; change block * 10 + 9 < 640; omega)).hBounds
      omega
    rcases k with ⟨kv, hkv⟩
    have hcases : kv = 0 ∨ kv = 1 ∨ kv = 2 ∨ kv = 3 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · change lo.val % 2 ^ 20 = (W / 1) % 2 ^ 20
      rw [Nat.div_one, hW_split, show (2 ^ 64 : ℕ) = 2 ^ 20 * 2 ^ 44 by decide, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    · change (lo.val / 2 ^ 20) % 2 ^ 20 = (W / 2 ^ 20) % 2 ^ 20
      rw [hW_split, show (2 ^ 64 : ℕ) = 2 ^ 20 * 2 ^ 44 by decide, Nat.mul_assoc,
          Nat.add_mul_div_left _ _ (by decide), show (2 ^ 44 : ℕ) * hi.val = 2 ^ 20 * (2 ^ 24 * hi.val) by ring,
          Nat.add_mul_mod_self_left]
    · change (lo.val / 2 ^ 40) % 2 ^ 20 = (W / 2 ^ 40) % 2 ^ 20
      rw [hW_split, show (2 ^ 64 : ℕ) = 2 ^ 40 * 2 ^ 24 by decide, Nat.mul_assoc,
          Nat.add_mul_div_left _ _ (by decide), show (2 ^ 24 : ℕ) * hi.val = 2 ^ 20 * (2 ^ 4 * hi.val) by ring,
          Nat.add_mul_mod_self_left]
    · change ((lo.val / 2 ^ 60) ||| ((hi.val * 2 ^ 4) % 2 ^ 64)) % 2 ^ 20 = (W / 2 ^ 60) % 2 ^ 20
      rw [Nat.mod_eq_of_lt (show hi.val * 2 ^ 4 < 2 ^ 64 by omega),
          hW_split, show (2 ^ 64 : ℕ) = 2 ^ 60 * 2 ^ 4 by decide, Nat.mul_assoc,
          Nat.add_mul_div_left _ _ (by decide)]
      have hlo60_lt : lo.val / 2 ^ 60 < 2 ^ 4 := by omega
      rw [show (2 ^ 4 : ℕ) = 16 from rfl, nat_lor_shift4 (lo.val / 2 ^ 60) hi.val hlo60_lt]
  rw [hraw_eq_W, ← ofDigits_two_bits W (k.val * 20) 20]
  apply congrArg (Nat.ofDigits 2)
  apply congrArg List.ofFn
  funext ⟨j, hj⟩
  have hpos_lt : (k.val * 20 + j) / 8 < bs10.length := by rw [hbs10_len]; omega
  rw [leBytesNat_bit bs10 (k.val * 20 + j) hpos_lt]
  have hdiv_eq : ((block * 4 + k.val) * 20 + j) / 8 = block * 10 + (k.val * 20 + j) / 8 := by omega
  have hmod_eq : ((block * 4 + k.val) * 20 + j) % 8 = (k.val * 20 + j) % 8 := by omega
  rw [hdiv_eq, hmod_eq]
  have hgb := getByteD_arrayToByteArray enc (block * 10 + (k.val * 20 + j) / 8) (by change block * 10 + (k.val * 20 + j) / 8 < 640; omega)
  rw [hgb]
  simp only [bs10, List.getElem_ofFn]
  unfold byteBit u8ToByte
  have hsh_lt : (k.val * 20 + j) % 8 < 8 := Nat.mod_lt _ (by decide)
  generalize enc.val[block * 10 + (k.val * 20 + j) / 8]'(by rw [enc.property]; change block * 10 + (k.val * 20 + j) / 8 < 640; omega) = b
  generalize (k.val * 20 + j) % 8 = sh at hsh_lt ⊢
  change (b.val / 2 ^ sh) % 2 = ((UInt8.ofBitVec b.bv >>> sh.toUInt8) &&& 1).toNat
  have hu8 : ((UInt8.ofBitVec b.bv >>> sh.toUInt8) &&& 1).toNat =
      ((b.bv >>> (sh % 8)) &&& 1#8).toNat := by
    change ((b.bv >>> (sh.toUInt8.toNat % 8)) &&& 1#8).toNat = _
    have hsh8 : sh.toUInt8.toNat % 8 = sh % 8 := by
      simp [Nat.toUInt8, UInt8.toNat_ofNat, Nat.mod_eq_of_lt (show sh < 256 by omega)]
    rw [hsh8]
  rw [hu8, Nat.mod_eq_of_lt hsh_lt, BitVec.toNat_and, BitVec.toNat_ushiftRight]
  have hbv : b.bv.toNat = b.val := rfl
  rw [hbv]; simp [Nat.shiftRight_eq_div_pow, Nat.and_one_is_mod]

/-- Unpacked 4-element inner loop `unpack_loop2_loop1`. -/
private theorem z_unpack_loop2_loop1_spec (vals : Array Std.U64 4#usize)
    (out_off : Usize) (hout : out_off.val + 4 ≤ 256)
    (decoded : module_lattice.algebra.Polynomial) :
    ∃ decoded' : module_lattice.algebra.Polynomial,
      module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop2_loop1
        { start := 0#usize, «end» := 4#usize } 524288#u32 1048575#u64 decoded vals out_off = ok (524288#u32, decoded') ∧
      (∀ idx (hidx : idx < 256),
        if h : out_off.val ≤ idx ∧ idx < out_off.val + 4 then
          let v : ℕ := (vals.val[idx - out_off.val]'(by rw [vals.property]; change idx - out_off.val < 4; omega)).val % 2 ^ 20
          (decoded'.val[idx]'(by rw [decoded'.property]; exact hidx)).val < 8380417 ∧
          ((decoded'.val[idx]'(by rw [decoded'.property]; exact hidx)).val : Coeff) =
            (((524288 : ℤ) - (v : ℤ)) : Coeff)
        else
          decoded'.val[idx]'(by rw [decoded'.property]; exact hidx) =
            decoded.val[idx]'(by rw [decoded.property]; exact hidx)) := by
  suffices hgen : ∀ rem : ℕ, ∀ start : Usize, rem = 4 - start.val → start.val ≤ 4 →
      ∀ acc : module_lattice.algebra.Polynomial,
      ∃ acc' : module_lattice.algebra.Polynomial,
        module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop2_loop1
          { start := start, «end» := 4#usize } 524288#u32 1048575#u64 acc vals out_off = ok (524288#u32, acc') ∧
        (∀ idx (hidx : idx < 256),
          if h : out_off.val + start.val ≤ idx ∧ idx < out_off.val + 4 then
            let v : ℕ := (vals.val[idx - out_off.val]'(by rw [vals.property]; change idx - out_off.val < 4; omega)).val % 2 ^ 20
            (acc'.val[idx]'(by rw [acc'.property]; exact hidx)).val < 8380417 ∧
            ((acc'.val[idx]'(by rw [acc'.property]; exact hidx)).val : Coeff) =
              (((524288 : ℤ) - (v : ℤ)) : Coeff)
          else
            acc'.val[idx]'(by rw [acc'.property]; exact hidx) =
              acc.val[idx]'(by rw [acc.property]; exact hidx)) by
    obtain ⟨d', hd', hspec⟩ := hgen 4 0#usize rfl (by decide) decoded
    refine ⟨d', hd', fun idx hidx => ?_⟩
    simpa only [show (0#usize).val = 0 from rfl, Nat.add_zero] using hspec idx hidx
  intro rem
  induction rem with
  | zero =>
    intro start hrem hle acc
    refine ⟨acc, ?_, ?_⟩
    · unfold module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop2_loop1
      apply loop_step_done
      unfold module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop2_loop1.body
      apply bind_step (range_next_ge start 4#usize (by change ¬ start.val < 4; omega)); rfl
    · intro idx hidx; rw [dite_eq_right (by omega)]
  | succ r ih =>
    intro start hrem hle acc
    have hs_lt : start.val < 4 := by omega
    obtain ⟨start1, hnext, hs1_val⟩ := range_next_lt start 4#usize hs_lt
    let raw64 := vals.val[start.val]'(by rw [vals.property]; exact hs_lt)
    have hidx_v : Array.index_usize vals start = ok raw64 := array_index_ok vals start hs_lt
    let masked : Std.U64 := raw64 &&& 1048575#u64
    let val32 : Std.U32 := UScalar.cast .U32 masked
    have hval32_eq : val32.val = raw64.val % 2 ^ 20 := by
      have hmasked : masked.val = raw64.val % 2 ^ 20 := by
        change (raw64.bv &&& BitVec.ofNat 64 1048575).toNat = raw64.val % 2 ^ 20
        rw [BitVec.toNat_and]
        have : (BitVec.ofNat 64 1048575).toNat = 2 ^ 20 - 1 := by decide
        rw [this, Nat.and_two_pow_sub_one_eq_mod]; rfl
      change masked.val % 2 ^ 32 = raw64.val % 2 ^ 20
      rw [hmasked, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ (by decide)) (by decide))]
    have hval32_lt : val32.val < 2 ^ 20 := by rw [hval32_eq]; exact Nat.mod_lt _ (by decide)
    obtain ⟨elem, helem_ok, helem_canon, helem_coeff⟩ := z_sub_mod_q_spec val32 hval32_lt
    obtain ⟨idx_out, hadd_out, hidx_out_val⟩ := usize_add_ok out_off start (by scalar_tac)
    let acc1 : module_lattice.algebra.Polynomial := Std.Array.set acc idx_out elem
    have hmut := ha_index_mut_ok acc idx_out (by change idx_out.val < 256; omega)
    obtain ⟨acc', hloop', hacc'⟩ := ih start1 (by omega) (by omega) acc1
    refine ⟨acc', ?_, ?_⟩
    · unfold module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop2_loop1
      apply loop_step_cont (a' := ({ start := start1, «end» := 4#usize }, 524288#u32, acc1))
      · unfold module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop2_loop1.body
        apply bind_step hnext
        apply bind_step hidx_v
        apply bind_step (rfl : lift masked = ok masked)
        apply bind_step (rfl : lift val32 = ok val32)
        apply bind_step (rfl : lift (core.num.U32.wrapping_sub 524288#u32 val32) = ok _)
        obtain ⟨i2, hi2, hrest1⟩ := bind_eq_ok helem_ok
        obtain ⟨i3, hi3, hrest2⟩ := bind_eq_ok hrest1
        obtain ⟨i4, hi4, hrest3⟩ := bind_eq_ok hrest2
        obtain ⟨i5, hi5, hnew⟩ := bind_eq_ok hrest3
        apply bind_step hi2; apply bind_step hi3; apply bind_step hi4; apply bind_step hi5; apply bind_step hnew
        apply bind_step hadd_out
        apply bind_step hmut
        rfl
      · exact hloop'
    · intro idx hidx
      have hrec := hacc' idx hidx
      by_cases hgt : out_off.val + start1.val ≤ idx ∧ idx < out_off.val + 4
      · rw [dite_eq_left hgt] at hrec; rw [dite_eq_left (by omega)]; exact hrec
      · rw [dite_eq_right hgt] at hrec
        by_cases heq : idx = out_off.val + start.val
        · rw [dite_eq_left (by omega)]
          have hacc1_eq : acc1.val[idx]'(by rw [acc1.property]; exact hidx) = elem := by
            subst heq; simp only [acc1, Std.Array.set, Array.from_val, hidx_out_val, List.getElem_set_self]
          rw [hrec, hacc1_eq]
          have hsub_eq : idx - out_off.val = start.val := by omega
          have hv_eq : (vals.val[idx - out_off.val]'(by rw [vals.property]; change idx - out_off.val < 4; omega)).val % 2 ^ 20 = val32.val := by
            rw [hval32_eq]; simp only [hsub_eq, raw64]
          exact ⟨helem_canon, by change _ = _; rw [hv_eq]; exact helem_coeff⟩
        · rw [dite_eq_right (by omega), hrec]
          simp only [acc1, Std.Array.set, Array.from_val]
          exact List.getElem_set_ne (by omega : idx_out.val ≠ idx) _

/-- Main polynomial-level `z` unpack theorem: Aeneas-extracted 20-bit `BitPack::unpack`
    produces canonical elements and equals VCVio's `MLDSA.Concrete.polyZUnpack MLDSA.mldsa65`. -/
theorem poly_z_unpack_refines_vcvio (enc : Array Std.U8 640#usize) :
    ∃ p : module_lattice.algebra.Polynomial,
      module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack enc = ok p ∧
      isCanonicalPoly p ∧
      toVcvioPoly p = MLDSA.Concrete.polyZUnpack MLDSA.mldsa65 (arrayToByteArray enc) := by
  have hloop2 : ∀ rem : ℕ, ∀ block : Usize, rem = 64 - block.val → block.val ≤ 64 →
      ∀ acc : module_lattice.algebra.Polynomial,
      ∃ acc' : module_lattice.algebra.Polynomial,
        module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop2
          { start := block, «end» := 64#usize } enc 524288#u32 20#usize 1048575#u64 10#usize acc = ok acc' ∧
        (∀ idx (hidx : idx < 256),
          if h : block.val * 4 ≤ idx then
            (acc'.val[idx]'(by rw [acc'.property]; exact hidx)).val < 8380417 ∧
            ((acc'.val[idx]'(by rw [acc'.property]; exact hidx)).val : Coeff) =
              (MLDSA.Concrete.polyZUnpack MLDSA.mldsa65 (arrayToByteArray enc)).get ⟨idx, hidx⟩
          else
            acc'.val[idx]'(by rw [acc'.property]; exact hidx) =
              acc.val[idx]'(by rw [acc.property]; exact hidx)) := by
    intro rem
    induction rem with
    | zero =>
      intro block hrem hle acc
      refine ⟨acc, ?_, ?_⟩
      · unfold module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop2
        apply loop_step_done
        unfold module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop2.body
        apply bind_step (range_next_ge block 64#usize (by change ¬ block.val < 64; omega)); rfl
      · intro idx hidx; rw [dite_eq_right (by omega)]
    | succ r ih =>
      intro block hrem hle acc
      have hb_lt : block.val < 64 := by omega
      obtain ⟨block1, hnext, hb1_val⟩ := range_next_lt block 64#usize hb_lt
      obtain ⟨b_off, hmul_boff, hboff_val⟩ := usize_mul_ok block 10#usize (by scalar_tac)
      have hboff_eq : b_off.val = block.val * 10 := hboff_val
      obtain ⟨j1, ha1, hj1⟩ := usize_add_ok b_off 1#usize (by scalar_tac)
      obtain ⟨j2, ha2, hj2⟩ := usize_add_ok b_off 2#usize (by scalar_tac)
      obtain ⟨j3, ha3, hj3⟩ := usize_add_ok b_off 3#usize (by scalar_tac)
      obtain ⟨j4, ha4, hj4⟩ := usize_add_ok b_off 4#usize (by scalar_tac)
      obtain ⟨j5, ha5, hj5⟩ := usize_add_ok b_off 5#usize (by scalar_tac)
      obtain ⟨j6, ha6, hj6⟩ := usize_add_ok b_off 6#usize (by scalar_tac)
      obtain ⟨j7, ha7, hj7⟩ := usize_add_ok b_off 7#usize (by scalar_tac)
      have hget : ∀ (u : Usize) (k : ℕ) (hk : k < 8), u.val = block.val * 10 + k →
          Aeneas.Std.Mono.ha_index_usize enc u =
            ok (enc.val[block.val * 10 + k]'(by rw [enc.property]; change block.val * 10 + k < 640; omega)) := by
        intro u k hk hu
        rw [ha_index_ok enc u (by change u.val < 640; omega)]
        congr 1; simp only [hu]
      let b0 := enc.val[block.val * 10 + 0]'(by rw [enc.property]; change block.val * 10 + 0 < 640; omega)
      let b1 := enc.val[block.val * 10 + 1]'(by rw [enc.property]; change block.val * 10 + 1 < 640; omega)
      let b2 := enc.val[block.val * 10 + 2]'(by rw [enc.property]; change block.val * 10 + 2 < 640; omega)
      let b3 := enc.val[block.val * 10 + 3]'(by rw [enc.property]; change block.val * 10 + 3 < 640; omega)
      let b4 := enc.val[block.val * 10 + 4]'(by rw [enc.property]; change block.val * 10 + 4 < 640; omega)
      let b5 := enc.val[block.val * 10 + 5]'(by rw [enc.property]; change block.val * 10 + 5 < 640; omega)
      let b6 := enc.val[block.val * 10 + 6]'(by rw [enc.property]; change block.val * 10 + 6 < 640; omega)
      let b7 := enc.val[block.val * 10 + 7]'(by rw [enc.property]; change block.val * 10 + 7 < 640; omega)
      let lo : Std.U64 := core.num.U64.from_le_bytes (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])
      have hlo_val : lo.val = leBytesNat (List.ofFn fun j : Fin 8 => enc.val[block.val * 10 + j.val]'(by rw [enc.property]; change block.val * 10 + j.val < 640; omega)) := by
        have h := u64_from_le_bytes_val (Array.make 8#usize [b0, b1, b2, b3, b4, b5, b6, b7])
        simpa [lo, Array.make, List.ofFn_succ, b0, b1, b2, b3, b4, b5, b6, b7] using h
      obtain ⟨hi, hhi_ok, hhi_val⟩ := z_unpack_hi_spec enc b_off (by omega)
      simp only [hboff_eq] at hhi_val
      obtain ⟨i15, hi15_ok, hi15_val⟩ := u64_shr_usize_ok lo 20#usize (by decide)
      obtain ⟨i17, hi17_ok, hi17_val⟩ := u64_shr_usize_ok lo 40#usize (by decide)
      obtain ⟨i19, hi19_ok, hi19_val⟩ := u64_shr_usize_ok lo 60#usize (by decide)
      obtain ⟨c40, hmul2, hc40⟩ := usize_mul_ok 2#usize 20#usize (by scalar_tac)
      have hc40_eq : c40 = 40#usize := UScalar.eq_of_val_eq (by change c40.val = 40; change c40.val = 2 * 20 at hc40; omega)
      subst hc40_eq
      obtain ⟨c60, hmul3, hc60⟩ := usize_mul_ok 3#usize 20#usize (by scalar_tac)
      have hc60_eq : c60 = 60#usize := UScalar.eq_of_val_eq (by change c60.val = 60; change c60.val = 3 * 20 at hc60; omega)
      subst hc60_eq
      obtain ⟨c4, hsub64, hc4⟩ := usize_sub_ok 64#usize 60#usize (by decide)
      have hc4_eq : c4 = 4#usize := UScalar.eq_of_val_eq (by change c4.val = 4; change c4.val = 64 - 60 at hc4; omega)
      subst hc4_eq
      obtain ⟨i21, hi21_ok, hi21_val⟩ := u64_shl_usize_ok hi 4#usize (by decide)
      let i22 : Std.U64 := i19 ||| i21
      have hi22_val : i22.val = (lo.val / 2 ^ 60) ||| ((hi.val * 2 ^ 4) % 2 ^ 64) := by
        change (i19.bv ||| i21.bv).toNat = _
        rw [BitVec.toNat_or]
        exact congrArg₂ (· ||| ·) hi19_val hi21_val
      obtain ⟨out_off, hmul_out, hout_val⟩ := usize_mul_ok block 4#usize (by scalar_tac)
      have hout_eq : out_off.val = block.val * 4 := hout_val
      let vals : Array Std.U64 4#usize := Array.make 4#usize [lo, i15, i17, i22]
      obtain ⟨acc1, hinner_ok, hinner_spec⟩ := z_unpack_loop2_loop1_spec vals out_off (by omega) acc
      obtain ⟨acc', hloop', hacc'⟩ := ih block1 (by omega) (by omega) acc1
      refine ⟨acc', ?_, ?_⟩
      · unfold module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop2
        apply loop_step_cont (a' := ({ start := block1, «end» := 64#usize }, 524288#u32, acc1))
        · unfold module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop2.body
          apply bind_step hnext
          apply bind_step hmul_boff
          apply bind_step (hget b_off 0 (by decide) (by omega))
          apply bind_step ha1; apply bind_step (hget j1 1 (by decide) (by rw [hj1, hboff_eq]; rfl))
          apply bind_step ha2; apply bind_step (hget j2 2 (by decide) (by rw [hj2, hboff_eq]; rfl))
          apply bind_step ha3; apply bind_step (hget j3 3 (by decide) (by rw [hj3, hboff_eq]; rfl))
          apply bind_step ha4; apply bind_step (hget j4 4 (by decide) (by rw [hj4, hboff_eq]; rfl))
          apply bind_step ha5; apply bind_step (hget j5 5 (by decide) (by rw [hj5, hboff_eq]; rfl))
          apply bind_step ha6; apply bind_step (hget j6 6 (by decide) (by rw [hj6, hboff_eq]; rfl))
          apply bind_step ha7; apply bind_step (hget j7 7 (by decide) (by rw [hj7, hboff_eq]; rfl))
          apply bind_step (rfl : lift lo = ok lo)
          apply bind_step hhi_ok
          apply bind_step hi15_ok
          apply bind_step hmul2
          apply bind_step hi17_ok
          apply bind_step hmul3
          apply bind_step hi19_ok
          apply bind_step hsub64
          apply bind_step hi21_ok
          apply bind_step (rfl : lift i22 = ok i22)
          apply bind_step hmul_out
          apply bind_step (rfl : Aeneas.Std.Mono.range_into_iter { start := 0#usize, «end» := 4#usize } = ok _)
          apply bind_step hinner_ok
          rfl
        · exact hloop'
      · intro idx hidx
        have hrec := hacc' idx hidx
        by_cases hgt : block1.val * 4 ≤ idx
        · rw [dite_eq_left hgt] at hrec; rw [dite_eq_left (by omega)]; exact hrec
        · rw [dite_eq_right hgt] at hrec
          by_cases hcur : block.val * 4 ≤ idx
          · rw [dite_eq_left hcur]
            have hcur' : out_off.val ≤ idx ∧ idx < out_off.val + 4 := by omega
            have hin := hinner_spec idx hidx
            rw [dite_eq_left hcur'] at hin
            rw [hrec]
            refine ⟨hin.1, ?_⟩
            rw [hin.2]
            unfold MLDSA.Concrete.polyZUnpack
            have hrw20 : rangeWidth (-(MLDSA.mldsa65.gamma1 : ℤ) + 1) MLDSA.mldsa65.gamma1 = 20 := by decide
            have hsz640 : (arrayToByteArray enc).size = 640 := arrayToByteArray_size enc
            have hsz_ok : (idx + 1) * rangeWidth (-(MLDSA.mldsa65.gamma1 : ℤ) + 1) MLDSA.mldsa65.gamma1 ≤ (arrayToByteArray enc).size * 8 := by
              rw [hrw20, hsz640]; omega
            rw [bitUnpackPoly_get_exact (arrayToByteArray enc) _ _ ⟨idx, hidx⟩ hsz_ok]
            have hg1 : (MLDSA.mldsa65.gamma1 : ℤ) = 524288 := rfl
            let kv : Fin 4 := ⟨idx - block.val * 4, by omega⟩
            have hblock_eq := z_block_20bit_val_eq enc block hb_lt lo hi hlo_val hhi_val kv
            have hidx_eq : block.val * 4 + kv.val = idx := by simp [kv]; omega
            simp only [hidx_eq] at hblock_eq
            have hval_match :
                (vals.val[idx - out_off.val]'(by rw [vals.property]; change idx - out_off.val < 4; omega)).val % 2 ^ 20 =
                match kv.val with
                | 0 => lo.val % 2 ^ 20
                | 1 => (lo.val / 2 ^ 20) % 2 ^ 20
                | 2 => (lo.val / 2 ^ 40) % 2 ^ 20
                | _ => ((lo.val / 2 ^ 60) ||| ((hi.val * 2 ^ 4) % 2 ^ 64)) % 2 ^ 20 := by
              have hsub : idx - out_off.val = kv.val := by simp [kv, hout_eq]
              simp only [hsub]
              have hkv_cases : kv.val = 0 ∨ kv.val = 1 ∨ kv.val = 2 ∨ kv.val = 3 := by omega
              rcases hkv_cases with h0 | h1 | h2 | h3
              · simp [vals, Array.make, h0]
              · simp [vals, Array.make, h1, hi15_val]
              · simp [vals, Array.make, h2, hi17_val]
              · simp [vals, Array.make, h3, hi22_val]
            have hnat_eq : (vals.val[idx - out_off.val]'(by rw [vals.property]; change idx - out_off.val < 4; omega)).val % 2 ^ 20 =
                Nat.ofDigits 2 (List.ofFn fun j : Fin (rangeWidth (-(MLDSA.mldsa65.gamma1 : ℤ) + 1) MLDSA.mldsa65.gamma1) =>
                  byteBit (getByteD (arrayToByteArray enc) ((idx * rangeWidth (-(MLDSA.mldsa65.gamma1 : ℤ) + 1) MLDSA.mldsa65.gamma1 + j.val) / 8))
                    ((idx * rangeWidth (-(MLDSA.mldsa65.gamma1 : ℤ) + 1) MLDSA.mldsa65.gamma1 + j.val) % 8)) := by
              rw [hval_match, hblock_eq]
              apply congrArg (Nat.ofDigits 2)
              apply List.ext_getElem (by simp [hrw20])
              intro j hj1 hj2; simp only [List.getElem_ofFn, hrw20, Fin.val_cast]
            rw [hnat_eq, Int.cast_sub, Int.cast_natCast, hg1]
          · rw [dite_eq_right hcur]
            have hin := hinner_spec idx hidx
            rw [dite_eq_right (by omega)] at hin
            rw [hrec, hin]
  let p0 : module_lattice.algebra.Polynomial := Array.repeat 256#usize 0#u32
  have hp0_ok : module_lattice.algebra.Polynomial.Insts.CoreDefaultDefault.default = ok p0 := by
    unfold module_lattice.algebra.Polynomial.Insts.CoreDefaultDefault.default
    simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default, p0]
  obtain ⟨p, hp_ok, hp_spec⟩ := hloop2 64 0#usize rfl (by decide) p0
  refine ⟨p, ?_, ?_, ?_⟩
  · unfold module_lattice.algebra.Polynomial.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack
    have hu92 : typenum.uint.UInt_92.Insts.TypenumMarker_traitsUnsigned.U32 = 524287#u32 := by
      unfold typenum.uint.UInt_92.Insts.TypenumMarker_traitsUnsigned.U32; rfl
    have hu101 : typenum.uint.UInt_101.Insts.TypenumMarker_traitsUnsigned.U32 = 524288#u32 := by
      unfold typenum.uint.UInt_101.Insts.TypenumMarker_traitsUnsigned.U32; rfl
    have hu113 : typenum.uint.UInt_113.Insts.TypenumMarker_traitsUnsigned.USIZE = 20#usize := by
      unfold typenum.uint.UInt_113.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
    have ha_new : module_lattice.algebra.ElemBaseField.new 524287#u32 = ok 524287#u32 := by
      unfold module_lattice.algebra.ElemBaseField.new; rfl
    have hb_new : module_lattice.algebra.ElemBaseField.new 524288#u32 = ok 524288#u32 := by
      unfold module_lattice.algebra.ElemBaseField.new; rfl
    have hadd_ab : module_lattice.algebra.Elem.Insts.CoreOpsArithAddElemBaseField.add 524287#u32 524288#u32 =
        ok 1048575#u32 := by
      unfold module_lattice.algebra.Elem.Insts.CoreOpsArithAddElemBaseField.add
        ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.small_reduce
      rw [basefield_Q_eq]
      have h1 : (524287#u32 + 524288#u32 : Result Std.U32) = ok 1048575#u32 := by
        change UScalar.add 524287#u32 524288#u32 = ok 1048575#u32
        unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt ofOption UScalar.check_bounds
        simp only [show decide ((524287#u32).val + (524288#u32).val < 2 ^ UScalarTy.U32.numBits) = true from by decide, ↓reduceDIte]; rfl
      apply bind_step h1
      have hred : (do
          let c ← Aeneas.Std.Mono.u32_ct_lt 1048575#u32 8380417#u32
          let i ← Aeneas.Std.Mono.u32_ct_select 8380417#u32 0#u32 c
          1048575#u32 - i) = ok 1048575#u32 := by
        have hlt : Aeneas.Std.Mono.u32_ct_lt 1048575#u32 8380417#u32 = ok { val := true } := rfl
        apply bind_step hlt
        have hsel : Aeneas.Std.Mono.u32_ct_select 8380417#u32 0#u32 { val := true } = ok 0#u32 := rfl
        apply bind_step hsel
        obtain ⟨c, hsub, hc⟩ := u32_sub_ok 1048575#u32 0#u32 (by decide)
        have hc_eq : c = 1048575#u32 := UScalar.eq_of_val_eq (by change c.val = 1048575; change c.val = 1048575 - 0 at hc; omega)
        subst hc_eq; exact hsub
      apply bind_step hred; rfl
    have hshl32 : (1#u32 <<< 20#usize : Result Std.U32) = ok 1048576#u32 := by
      unfold HShiftLeft.hShiftLeft instHShiftLeftUScalarResult UScalar.shiftLeft_UScalar UScalar.shiftLeft
      simp only [show (20#usize).val < UScalarTy.U32.numBits from by decide, ↓reduceIte]; rfl
    obtain ⟨c32, hsub32, hc32⟩ := u32_sub_ok 1048576#u32 1#u32 (by decide)
    have hc32_eq : c32 = 1048575#u32 := UScalar.eq_of_val_eq (by change c32.val = 1048575; change c32.val = 1048576 - 1 at hc32; omega)
    subst hc32_eq
    obtain ⟨s64, hshl64, hs64⟩ := u64_shl_usize_ok 1#u64 20#usize (by decide)
    have hs64_eq : s64 = 1048576#u64 := UScalar.eq_of_val_eq (by rw [hs64]; decide)
    subst hs64_eq
    obtain ⟨c64, hsub64, hc64⟩ := u64_sub_ok 1048576#u64 1#u64 (by decide)
    have hc64_eq : c64 = 1048575#u64 := UScalar.eq_of_val_eq (by change c64.val = 1048575; change c64.val = 1048576 - 1 at hc64; omega)
    subst hc64_eq
    obtain ⟨sh20, hshr20, hsh20⟩ := usize_shr_i32_ok 20#usize 1#i32 (by decide) (by decide)
    have hsh20_eq : sh20 = 10#usize := UScalar.eq_of_val_eq (by rw [hsh20]; decide)
    subst hsh20_eq
    rw [hu92, hu101, hu113]
    apply bind_step ha_new
    apply bind_step hb_new
    simp only [show ¬ ((20#usize : Usize) = 18#usize) from by decide, ↓reduceIte]
    apply bind_step hadd_ab
    apply bind_step hshl32
    apply bind_step hsub32
    simp only [↓reduceIte]
    apply bind_step hshl64
    apply bind_step hsub64
    apply bind_step hshr20
    apply bind_step hp0_ok
    apply bind_step (rfl : Aeneas.Std.Mono.range_into_iter { start := 0#usize, «end» := 64#usize } = ok _)
    exact hp_ok
  · intro i hi
    have h := hp_spec i hi
    rw [dite_eq_left (by change 0 * 4 ≤ i; omega)] at h
    exact h.1
  · apply Vector.ext; intro i hi
    have hi256 : i < 256 := hi
    have h := hp_spec i hi256
    rw [dite_eq_left (by change 0 * 4 ≤ i; omega)] at h
    change (toVcvioPoly p).get ⟨i, hi⟩ = (MLDSA.Concrete.polyZUnpack MLDSA.mldsa65 (arrayToByteArray enc)).get ⟨i, hi⟩
    unfold toVcvioPoly
    have hget : (Vector.ofFn (n := ringDegree) fun idx : Fin ringDegree =>
        ((p.val[idx.val]'(by rw [p.property]; exact idx.isLt)).val : Coeff)).get ⟨i, hi⟩ =
        ((p.val[i]'(by rw [p.property]; exact hi256)).val : Coeff) := Vector.get_ofFn _ _
    exact hget.trans h.2

/-- Vector-level `decode_z` refinement: Aeneas-extracted `MlDsa65::decode_z` produces canonical
    elements and equals VCVio's 5-polynomial `polyZUnpack` vector. -/
theorem decode_z_refines_vcvio (enc : Array Std.U8 3200#usize) :
    ∃ v : module_lattice.algebra.Vector_1,
      ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.decode_z enc = ok v ∧
      isCanonicalVec5 v ∧
      toVcvioZ v =
        Vector.ofFn fun i : Fin MLDSA.mldsa65.l =>
          MLDSA.Concrete.polyZUnpack MLDSA.mldsa65
            (sliceByteArray (arrayToByteArray enc) (i.val * 640) 640) := by
  have hloop : ∀ rem : ℕ, ∀ m : Usize, rem = 5 - m.val → m.val ≤ 5 →
      ∀ acc : Array module_lattice.algebra.Polynomial 5#usize,
      ∃ acc' : Array module_lattice.algebra.Polynomial 5#usize,
        module_lattice.algebra.Vector_1.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop
          { start := m, «end» := 5#usize } enc 640#usize acc = ok acc' ∧
        (∀ idx (hidx : idx < 5),
          if h : m.val ≤ idx then
            isCanonicalPoly (acc'.val[idx]'(by rw [acc'.property]; exact hidx)) ∧
            toVcvioPoly (acc'.val[idx]'(by rw [acc'.property]; exact hidx)) =
              MLDSA.Concrete.polyZUnpack MLDSA.mldsa65
                (sliceByteArray (arrayToByteArray enc) (idx * 640) 640)
          else
            acc'.val[idx]'(by rw [acc'.property]; exact hidx) =
              acc.val[idx]'(by rw [acc.property]; exact hidx)) := by
    intro rem
    induction rem with
    | zero =>
      intro m hrem hle acc
      refine ⟨acc, ?_, ?_⟩
      · unfold module_lattice.algebra.Vector_1.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop
        apply loop_step_done
        unfold module_lattice.algebra.Vector_1.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop.body
        apply bind_step (range_next_ge m 5#usize (by change ¬ m.val < 5; omega)); rfl
      · intro idx hidx; rw [dite_eq_right (by omega)]
    | succ r ih =>
      intro m hrem hle acc
      have hm_lt : m.val < 5 := by omega
      obtain ⟨m1, hnext, hm1_val⟩ := range_next_lt m 5#usize hm_lt
      obtain ⟨off, hmul_off, hoff_val⟩ := usize_mul_ok m 640#usize (by scalar_tac)
      obtain ⟨end_off, hadd_end, hend_val⟩ := usize_add_ok off 640#usize (by scalar_tac)
      have hoff_eq : off.val = m.val * 640 := hoff_val
      have hend_eq : end_off.val = off.val + 640 := hend_val
      let chunk0 : Array Std.U8 640#usize := Array.repeat 640#usize 0#u8
      have hchunk0_ok : (Aeneas.Std.Mono.ha_default : Result (Array Std.U8 640#usize)) = ok chunk0 := by
        simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default, chunk0]
      obtain ⟨sub, hslice_enc, hsub_val⟩ := array_index_range_ok enc off end_off (by omega) (by change end_off.val ≤ 3200; omega)
      have hcopy_len : sub.val.length = (640#usize).val := by
        rw [hsub_val, List.length_take, List.length_drop, enc.property]
        change min (end_off.val - off.val) (3200 - off.val) = 640; omega
      obtain ⟨s, back, hmut_s, hcopy_s, hback_val⟩ := ha_as_mut_slice_copy_ok chunk0 sub hcopy_len
      let chunk1 : Array Std.U8 640#usize := back sub
      obtain ⟨p, hp_ok, hp_canon, hp_vcvio⟩ := poly_z_unpack_refines_vcvio chunk1
      have hchunk1_bytes : arrayToByteArray chunk1 = sliceByteArray (arrayToByteArray enc) (m.val * 640) 640 := by
        have h := sliceByteArray_arrayToByteArray (M := 640#usize) enc (m.val * 640) (by change m.val * 640 + 640 ≤ 3200; omega)
        change arrayToByteArray chunk1 = sliceByteArray (arrayToByteArray enc) (m.val * 640) (640#usize).val
        rw [h]
        unfold arrayToByteArray
        congr 1; congr 1
        simp only [chunk1, hback_val, hsub_val, Array.from_val]
        have h2 : end_off.val - off.val = (640#usize).val := by change end_off.val - off.val = 640; omega
        rw [h2, hoff_eq]
      rw [hchunk1_bytes] at hp_vcvio
      let acc1 : Array module_lattice.algebra.Polynomial 5#usize := Std.Array.set acc m p
      have hmut := ha_index_mut_ok acc m hm_lt
      obtain ⟨acc', hloop', hacc'⟩ := ih m1 (by omega) (by omega) acc1
      refine ⟨acc', ?_, ?_⟩
      · unfold module_lattice.algebra.Vector_1.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop
        apply loop_step_cont (a' := ({ start := m1, «end» := 5#usize }, acc1))
        · unfold module_lattice.algebra.Vector_1.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack_loop.body
          apply bind_step hnext
          apply bind_step hmul_off
          apply bind_step hchunk0_ok
          apply bind_step hmut_s
          apply bind_step hadd_end
          apply bind_step hslice_enc
          apply bind_step hcopy_s
          apply bind_step hp_ok
          apply bind_step hmut
          rfl
        · exact hloop'
      · intro idx hidx
        have hrec := hacc' idx hidx
        by_cases hgt : m1.val ≤ idx
        · rw [dite_eq_left hgt] at hrec; rw [dite_eq_left (by omega)]; exact hrec
        · rw [dite_eq_right hgt] at hrec
          by_cases heq : idx = m.val
          · rw [dite_eq_left (by omega)]
            have hacc1_eq : acc1.val[idx]'(by rw [acc1.property]; exact hidx) = p := by
              subst heq; simp only [acc1, Std.Array.set, Array.from_val, List.getElem_set_self]
            rw [hrec, hacc1_eq, heq]
            exact ⟨hp_canon, hp_vcvio⟩
          · rw [dite_eq_right (by omega), hrec]
            simp only [acc1, Std.Array.set, Array.from_val]
            exact List.getElem_set_ne (by omega : m.val ≠ idx) _
  let acc0 : Array module_lattice.algebra.Polynomial 5#usize := Array.repeat 5#usize (Array.repeat 256#usize 0#u32)
  have hacc0_ok : (Aeneas.Std.Mono.ha_default : Result (Array module_lattice.algebra.Polynomial 5#usize)) = ok acc0 := by
    simp [Aeneas.Std.Mono.ha_default, Aeneas.Std.Mono.MonoDefault.default, acc0]
  have hu23 : typenum.uint.UInt_23.Insts.TypenumMarker_traitsUnsigned.USIZE = 5#usize := by
    unfold typenum.uint.UInt_23.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have hu114 : typenum.uint.UInt_114.Insts.TypenumMarker_traitsUnsigned.USIZE = 640#usize := by
    unfold typenum.uint.UInt_114.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  obtain ⟨v, hv_ok, hv_spec⟩ := hloop 5 0#usize rfl (by decide) acc0
  refine ⟨v, ?_, ?_, ?_⟩
  · unfold ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.decode_z
      module_lattice.algebra.Vector_1.Insts.Ml_dsaEncodeBitPackUInt_92UInt_93UInt_94UInt_95UInt_96UInt_97UInt_98UInt_99UInt_100UInt_48UInt_49UInt_50UInt_51UInt_52UInt_53UInt_19UInt_20UInt_10UInt_5UTermB1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1B1UInt_101UInt_102UInt_103UInt_104UInt_105UInt_106UInt_68UInt_69UInt_70UInt_71UInt_72UInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0B0.unpack
    rw [hu23, hu114]
    apply bind_step hacc0_ok
    apply bind_step (rfl : Aeneas.Std.Mono.range_into_iter { start := 0#usize, «end» := 5#usize } = ok _)
    apply bind_step hv_ok; rfl
  · intro m hm
    have h := hv_spec m hm
    rw [dite_eq_left (show (0#usize).val ≤ m from Nat.zero_le _)] at h
    exact h.1
  · apply Vector.ext; intro m hm
    have hm5 : m < 5 := hm
    have h := hv_spec m hm5
    rw [dite_eq_left (show (0#usize).val ≤ m from Nat.zero_le _)] at h
    change (toVcvioZ v).get ⟨m, hm⟩ = (Vector.ofFn fun i : Fin MLDSA.mldsa65.l =>
        MLDSA.Concrete.polyZUnpack MLDSA.mldsa65 (sliceByteArray (arrayToByteArray enc) (i.val * 640) 640)).get ⟨m, hm⟩
    have h1 : (toVcvioZ v).get ⟨m, hm⟩ = toVcvioPoly (v.val[m]'(by rw [v.property]; exact hm5)) := by
      unfold toVcvioZ; exact Vector.get_ofFn (n := 5) _ ⟨m, hm5⟩
    rw [h1, Vector.get_ofFn]; exact h.2

/-! ## Part 2: `infinity_norm` refinement against `MLDSA.polyVecNorm` -/

/-- Centered infinity norm of a canonical field element `e < 8380417`. -/
def elemCenteredNorm (e : Std.U32) : ℕ :=
  if e.val > 4190208 then 8380417 - e.val else e.val

theorem elemCenteredNorm_eq_natAbs_centeredRepr (e : Std.U32) (he : e.val < 8380417) :
    elemCenteredNorm e = (LatticeCrypto.centeredRepr (e.val : Coeff)).natAbs := by
  unfold elemCenteredNorm LatticeCrypto.centeredRepr
  rw [ZMod.valMinAbs_def_pos]
  have hval : ((e.val : Coeff)).val = e.val := ZMod.val_natCast_of_lt he
  rw [hval]
  have hq : MLDSA.modulus = 8380417 := rfl
  have hhalf : MLDSA.modulus / 2 = 4190208 := rfl
  by_cases hgt : e.val > 4190208
  · rw [ite_eq_left hgt]
    have hnot : ¬ (e.val ≤ MLDSA.modulus / 2) := by rw [hhalf]; omega
    rw [ite_eq_right hnot, hq]
    have : ((e.val : ℤ) - 8380417).natAbs = 8380417 - e.val := by omega
    exact this.symm
  · rw [ite_eq_right hgt]
    have hle : e.val ≤ MLDSA.modulus / 2 := by rw [hhalf]; omega
    rw [ite_eq_left hle]; simp

/-- Helper: branchless mask from `((wrapping_sub a b).cast_signed >>> 31).cast_unsigned`
    when `a, b < 2^31`. -/
private theorem u32_sub_sign_mask (a b : Std.U32) (ha : a.val < 2 ^ 31) (hb : b.val < 2 ^ 31) :
    (do
      let i1 ← lift (core.num.U32.wrapping_sub a b)
      let i2 ← core.num.U32.cast_signed i1
      let i3 ← i2 >>> 31#i32
      core.num.I32.cast_unsigned i3) =
    ok (if a.val < b.val then 4294967295#u32 else 0#u32) := by
  let diff := core.num.U32.wrapping_sub a b
  let sdiff : Std.I32 := ⟨diff.bv⟩
  have hcs : core.num.U32.cast_signed diff = ok sdiff := rfl
  apply bind_step (rfl : lift diff = ok diff)
  apply bind_step hcs
  have hshr_gen : ∀ x : Std.I32,
      ∃ y : Std.I32, (x >>> 31#i32 : Result Std.I32) = ok y ∧ y.bv = BitVec.sshiftRight x.bv 31 := by
    intro x
    unfold HShiftRight.hShiftRight instHShiftRightIScalarResult IScalar.shiftRight_IScalar
    have h0 : (0 : ℤ) ≤ (31#i32).val := by decide
    have h1 : (31#i32).val.toNat < IScalarTy.I32.numBits := by decide
    simp only [h0, ↓reduceIte, IScalar.shiftRight, h1]
    exact ⟨_, rfl, rfl⟩
  obtain ⟨y, hy_ok, hy_bv⟩ := hshr_gen sdiff
  apply bind_step hy_ok
  by_cases hlt : a.val < b.val
  · rw [ite_eq_left hlt]
    have hdiff_val : diff.val = 2 ^ 32 + a.val - b.val := by
      change (a.bv - b.bv).toNat = _
      rw [BitVec.toNat_sub]; change (2 ^ 32 - b.val + a.val) % 2 ^ 32 = _; omega
    have hdiff_int : diff.bv.toInt = (diff.val : ℤ) - 2 ^ 32 := by
      rw [BitVec.toInt_eq_toNat_cond, ite_eq_right (show ¬ (2 * diff.bv.toNat < 2 ^ 32) from by change ¬ (2 * diff.val < 2 ^ 32); omega)]
      rfl
    have hy_eq : y = (-1)#i32 := by
      apply IScalar.eq_of_val_eq
      change y.bv.toInt = (-1 : ℤ)
      rw [hy_bv, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
      change diff.bv.toInt / 2 ^ 31 = -1
      rw [hdiff_int, hdiff_val]; omega
    rw [hy_eq]; rfl
  · rw [ite_eq_right hlt]
    have hdiff_val : diff.val = a.val - b.val := by
      change (a.bv - b.bv).toNat = _
      rw [BitVec.toNat_sub]; change (2 ^ 32 - b.val + a.val) % 2 ^ 32 = _; omega
    have hdiff_int : diff.bv.toInt = (diff.val : ℤ) := by
      rw [BitVec.toInt_eq_toNat_cond, ite_eq_left (show 2 * diff.bv.toNat < 2 ^ 32 from by change 2 * diff.val < 2 ^ 32; omega)]
      rfl
    have hy_eq : y = 0#i32 := by
      apply IScalar.eq_of_val_eq
      change y.bv.toInt = (0 : ℤ)
      rw [hy_bv, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
      change diff.bv.toInt / 2 ^ 31 = 0
      rw [hdiff_int, hdiff_val]; omega
    rw [hy_eq]; rfl

/-- Helper: branchless select `a ^^^ ((a ^^^ b) &&& mask)`. -/
private theorem u32_xor_mask_select (a b : Std.U32) (cond : Bool) :
    (a ^^^ ((a ^^^ b) &&& (if cond then 4294967295#u32 else 0#u32))) =
    if cond then b else a := by
  cases cond
  · simp only [Bool.false_eq_true, ↓reduceIte]
    apply UScalar.eq_of_val_eq
    change (a.bv ^^^ ((a.bv ^^^ b.bv) &&& 0#32)).toNat = a.bv.toNat; simp
  · simp only [↓reduceIte]
    apply UScalar.eq_of_val_eq
    change (a.bv ^^^ ((a.bv ^^^ b.bv) &&& BitVec.allOnes 32)).toNat = b.bv.toNat
    have h1 : a.bv ^^^ ((a.bv ^^^ b.bv) &&& BitVec.allOnes 32) = b.bv := by
      rw [BitVec.and_allOnes, ← BitVec.xor_assoc, BitVec.xor_self, BitVec.zero_xor]
    rw [h1]

theorem ct_max_exact (a b : Std.U32) :
    ml_dsa.algebra.ct_max a b = ok (if a.val > b.val then a else b) := by
  unfold ml_dsa.algebra.ct_max U32.Insts.CtutilsTraitsCt_gtCtGt.ct_gt
  apply bind_step (rfl : ok ({ val := decide (a.val > b.val) } : ctutils.choice.Choice) = ok _)
  unfold Aeneas.Std.Mono.u32_ct_select
  by_cases h : a.val > b.val <;> simp [h]

/-- Chunk-level infinity norm specification over a 32-element slice of canonical field elements. -/
theorem infinity_norm_chunk_spec (x : Slice module_lattice.algebra.Elem)
    (hx : x.val.length = 32)
    (hcanon : ∀ i (hi : i < 32), (x.val[i]'(by rw [hx]; exact hi)).val < 8380417) :
    ∃ r : Std.U32,
      ml_dsa.algebra.infinity_norm_chunk x = ok r ∧
      r.val ≤ 4190208 ∧
      (∀ i (hi : i < 32), elemCenteredNorm (x.val[i]'(by rw [hx]; exact hi)) ≤ r.val) ∧
      (∃ i, ∃ hi : i < 32, r.val = elemCenteredNorm (x.val[i]'(by rw [hx]; exact hi))) := by
  have hloop0 : ∀ rem : ℕ, ∀ start : Usize, rem = 32 - start.val → start.val ≤ 32 →
      ∀ acc : Array Std.U32 32#usize,
      ∃ acc' : Array Std.U32 32#usize,
        ml_dsa.algebra.infinity_norm_chunk_loop0 { start := start, «end» := 32#usize } x 4190208#u32 acc = ok acc' ∧
        (∀ idx (hidx : idx < 32),
          acc'.val[idx]'(by rw [acc'.property]; exact hidx) =
            if start.val ≤ idx then
              if (x.val[idx]'(by rw [hx]; exact hidx)).val > 4190208 then 4294967295#u32 else 0#u32
            else acc.val[idx]'(by rw [acc.property]; exact hidx)) := by
    intro rem
    induction rem with
    | zero =>
      intro start hrem hle acc
      refine ⟨acc, ?_, ?_⟩
      · unfold ml_dsa.algebra.infinity_norm_chunk_loop0
        apply loop_step_done
        unfold ml_dsa.algebra.infinity_norm_chunk_loop0.body
        apply bind_step (range_next_ge start 32#usize (by change ¬ start.val < 32; omega)); rfl
      · intro idx hidx; rw [ite_eq_right (by omega)]
    | succ r ih =>
      intro start hrem hle acc
      have hs_lt : start.val < 32 := by omega
      obtain ⟨start1, hnext, hs1_val⟩ := range_next_lt start 32#usize hs_lt
      let e := x.val[start.val]'(by rw [hx]; exact hs_lt)
      have hxe : Slice.index_usize x start = ok e := slice_index_ok x start (by rw [hx]; exact hs_lt)
      have hmask := u32_sub_sign_mask 4190208#u32 e (by decide) (lt_trans (hcanon start.val hs_lt) (by decide))
      let mval : Std.U32 := if 4190208 < e.val then 4294967295#u32 else 0#u32
      let acc1 : Array Std.U32 32#usize := Std.Array.set acc start mval
      have hmut := array_index_mut_ok acc start hs_lt
      obtain ⟨acc', hloop', hacc'⟩ := ih start1 (by omega) (by omega) acc1
      refine ⟨acc', ?_, ?_⟩
      · unfold ml_dsa.algebra.infinity_norm_chunk_loop0
        apply loop_step_cont (a' := ({ start := start1, «end» := 32#usize }, acc1))
        · unfold ml_dsa.algebra.infinity_norm_chunk_loop0.body
          apply bind_step hnext
          apply bind_step hxe
          obtain ⟨i1, hi1, hr1⟩ := bind_eq_ok hmask
          obtain ⟨i2, hi2, hr2⟩ := bind_eq_ok hr1
          obtain ⟨i3, hi3, hi4⟩ := bind_eq_ok hr2
          apply bind_step hi1; apply bind_step hi2; apply bind_step hi3; apply bind_step hi4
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
            simp only [acc1, Std.Array.set, Array.from_val, List.getElem_set_self, mval, e]
          · rw [ite_eq_right (show ¬ (start.val ≤ idx) by omega)]
            simp only [acc1, Std.Array.set, Array.from_val]
            exact List.getElem_set_ne (by omega : start.val ≠ idx) _
  obtain ⟨upper1, hupper_ok, hupper_spec⟩ := hloop0 32 0#usize rfl (by decide) (Array.repeat 32#usize 0#u32)
  have hloop1 : ∀ rem : ℕ, ∀ start : Usize, rem = 32 - start.val → start.val ≤ 32 →
      ∀ acc : Array Std.U32 32#usize,
      ∃ acc' : Array Std.U32 32#usize,
        ml_dsa.algebra.infinity_norm_chunk_loop1 { start := start, «end» := 32#usize } x upper1 acc = ok acc' ∧
        (∀ idx (hidx : idx < 32),
          if start.val ≤ idx then
            (acc'.val[idx]'(by rw [acc'.property]; exact hidx)).val = elemCenteredNorm (x.val[idx]'(by rw [hx]; exact hidx))
          else
            acc'.val[idx]'(by rw [acc'.property]; exact hidx) = acc.val[idx]'(by rw [acc.property]; exact hidx)) := by
    intro rem
    induction rem with
    | zero =>
      intro start hrem hle acc
      refine ⟨acc, ?_, ?_⟩
      · unfold ml_dsa.algebra.infinity_norm_chunk_loop1
        apply loop_step_done
        unfold ml_dsa.algebra.infinity_norm_chunk_loop1.body
        apply bind_step (range_next_ge start 32#usize (by change ¬ start.val < 32; omega)); rfl
      · intro idx hidx; rw [ite_eq_right (by omega)]
    | succ r ih =>
      intro start hrem hle acc
      have hs_lt : start.val < 32 := by omega
      obtain ⟨start1, hnext, hs1_val⟩ := range_next_lt start 32#usize hs_lt
      let e := x.val[start.val]'(by rw [hx]; exact hs_lt)
      have he_lt : e.val < 8380417 := hcanon start.val hs_lt
      have hxe : Slice.index_usize x start = ok e := slice_index_ok x start (by rw [hx]; exact hs_lt)
      obtain ⟨qme, hsub_q, hqme_val⟩ := u32_sub_ok 8380417#u32 e (by change e.val ≤ 8380417; omega)
      have hsub_q' : ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q - e = ok qme := by
        rw [basefield_Q_eq]; exact hsub_q
      have hup_i : Array.index_usize upper1 start =
          ok (if e.val > 4190208 then 4294967295#u32 else 0#u32) := by
        rw [array_index_ok upper1 start hs_lt]
        have hu := hupper_spec start.val hs_lt
        rw [ite_eq_left (show (0#usize).val ≤ start.val from Nat.zero_le _)] at hu
        exact congrArg ok hu
      let sel := e ^^^ ((e ^^^ qme) &&& (if e.val > 4190208 then 4294967295#u32 else 0#u32))
      have hsel_val : sel.val = elemCenteredNorm e := by
        have h := u32_xor_mask_select e qme (decide (e.val > 4190208))
        have hsel_eq : sel = if e.val > 4190208 then qme else e := by
          by_cases hgt : e.val > 4190208 <;> simpa [sel, hgt] using h
        rw [hsel_eq]; unfold elemCenteredNorm
        split_ifs <;> simp [hqme_val]
      let acc1 : Array Std.U32 32#usize := Std.Array.set acc start sel
      have hmut := array_index_mut_ok acc start hs_lt
      obtain ⟨acc', hloop', hacc'⟩ := ih start1 (by omega) (by omega) acc1
      refine ⟨acc', ?_, ?_⟩
      · unfold ml_dsa.algebra.infinity_norm_chunk_loop1
        apply loop_step_cont (a' := ({ start := start1, «end» := 32#usize }, acc1))
        · unfold ml_dsa.algebra.infinity_norm_chunk_loop1.body
          apply bind_step hnext
          apply bind_step hxe
          apply bind_step hsub_q'
          apply bind_step (rfl : lift (e ^^^ qme) = ok _)
          apply bind_step hup_i
          apply bind_step (rfl : lift ((e ^^^ qme) &&& _) = ok _)
          apply bind_step hmut
          apply bind_step (rfl : lift sel = ok sel); rfl
        · exact hloop'
      · intro idx hidx
        have hrec := hacc' idx hidx
        by_cases hgt : start1.val ≤ idx
        · rw [ite_eq_left hgt] at hrec; rw [ite_eq_left (by omega)]; exact hrec
        · rw [ite_eq_right hgt] at hrec
          by_cases heq : idx = start.val
          · subst heq; rw [ite_eq_left (le_refl _), hrec]
            simp only [acc1, Std.Array.set, Array.from_val, List.getElem_set_self]; exact hsel_val
          · rw [ite_eq_right (by omega), hrec]
            simp only [acc1, Std.Array.set, Array.from_val]
            exact List.getElem_set_ne (by omega : start.val ≠ idx) _
  obtain ⟨v1, hv1_ok, hv1_spec⟩ := hloop1 32 0#usize rfl (by decide) (Array.repeat 32#usize 0#u32)
  have hpass : ∀ (v : Array Std.U32 32#usize) (len : Usize)
      (_ : 0 < len.val) (hlen_le : len.val ≤ 16),
      (∀ i (hi : i < 2 * len.val), (v.val[i]'(by rw [v.property]; change i < 32; omega)).val ≤ 4190208) →
      ∃ (v' : Array Std.U32 32#usize) (len' : Usize),
        len'.val = len.val / 2 ∧
        ml_dsa.algebra.infinity_norm_chunk_loop2.body v len = ok (cont (v', len')) ∧
        (∀ i (hi : i < len.val),
          (v'.val[i]'(by rw [v'.property]; change i < 32; omega)).val =
            max (v.val[i]'(by rw [v.property]; change i < 32; omega)).val
                (v.val[i + len.val]'(by rw [v.property]; change i + len.val < 32; omega)).val) := by
    intro v len hlen_pos hlen_le hv_bnd
    have hl0 : ∀ rem : ℕ, ∀ start : Usize, rem = len.val - start.val → start.val ≤ len.val →
        ∀ acc : Array Std.U32 16#usize,
        ∃ acc' : Array Std.U32 16#usize,
          ml_dsa.algebra.infinity_norm_chunk_loop2_loop0 { start := start, «end» := len } v len acc = ok acc' ∧
          (∀ idx (hidx : idx < len.val),
            acc'.val[idx]'(by rw [acc'.property]; change idx < 16; omega) =
              if start.val ≤ idx then
                if (v.val[idx]'(by rw [v.property]; change idx < 32; omega)).val <
                   (v.val[idx + len.val]'(by rw [v.property]; change idx + len.val < 32; omega)).val
                then 4294967295#u32 else 0#u32
              else acc.val[idx]'(by rw [acc.property]; change idx < 16; omega)) := by
      intro rem
      induction rem with
      | zero =>
        intro start hrem hle acc
        refine ⟨acc, ?_, ?_⟩
        · unfold ml_dsa.algebra.infinity_norm_chunk_loop2_loop0
          apply loop_step_done
          unfold ml_dsa.algebra.infinity_norm_chunk_loop2_loop0.body
          apply bind_step (range_next_ge start len (by omega)); rfl
        · intro idx hidx; rw [ite_eq_right (by omega)]
      | succ r ih =>
        intro start hrem hle acc
        have hs_lt : start.val < len.val := by omega
        obtain ⟨start1, hnext, hs1_val⟩ := range_next_lt start len hs_lt
        let a := v.val[start.val]'(by rw [v.property]; change start.val < 32; omega)
        let b := v.val[start.val + len.val]'(by rw [v.property]; change start.val + len.val < 32; omega)
        have ha_ok : Array.index_usize v start = ok a := array_index_ok v start (by change start.val < 32; omega)
        obtain ⟨i2, hadd, hi2_val⟩ := usize_add_ok start len (by scalar_tac)
        have hb_ok : Array.index_usize v i2 = ok b := by
          rw [array_index_ok v i2 (by change i2.val < 32; omega)]
          congr 1; simp only [b, hi2_val]
        have hmask := u32_sub_sign_mask a b
          (lt_of_le_of_lt (hv_bnd start.val (by omega)) (by decide))
          (lt_of_le_of_lt (hv_bnd (start.val + len.val) (by omega)) (by decide))
        let mval : Std.U32 := if a.val < b.val then 4294967295#u32 else 0#u32
        let acc1 : Array Std.U32 16#usize := Std.Array.set acc start mval
        have hmut := array_index_mut_ok acc start (by change start.val < 16; omega)
        obtain ⟨acc', hloop', hacc'⟩ := ih start1 (by omega) (by omega) acc1
        refine ⟨acc', ?_, ?_⟩
        · unfold ml_dsa.algebra.infinity_norm_chunk_loop2_loop0
          apply loop_step_cont (a' := ({ start := start1, «end» := len }, acc1))
          · unfold ml_dsa.algebra.infinity_norm_chunk_loop2_loop0.body
            apply bind_step hnext
            apply bind_step ha_ok
            apply bind_step hadd
            apply bind_step hb_ok
            obtain ⟨i4, hi4, hr1⟩ := bind_eq_ok hmask
            obtain ⟨i5, hi5, hr2⟩ := bind_eq_ok hr1
            obtain ⟨i6, hi6, hi7⟩ := bind_eq_ok hr2
            apply bind_step hi4; apply bind_step hi5; apply bind_step hi6; apply bind_step hi7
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
              simp only [acc1, Std.Array.set, Array.from_val, List.getElem_set_self, mval, a, b]
            · rw [ite_eq_right (show ¬ (start.val ≤ idx) by omega)]
              simp only [acc1, Std.Array.set, Array.from_val]
              exact List.getElem_set_ne (by omega : start.val ≠ idx) _
    obtain ⟨less1, hless_ok, hless_spec⟩ := hl0 len.val 0#usize (by change len.val = len.val - 0; omega) (Nat.zero_le _) (Array.repeat 16#usize 0#u32)
    have hl1 : ∀ rem : ℕ, ∀ start : Usize, rem = len.val - start.val → start.val ≤ len.val →
        ∀ acc : Array Std.U32 32#usize,
        (∀ idx (hidx : idx < 2 * len.val), start.val ≤ idx →
          acc.val[idx]'(by rw [acc.property]; change idx < 32; omega) = v.val[idx]'(by rw [v.property]; change idx < 32; omega)) →
        ∃ acc' : Array Std.U32 32#usize,
          ml_dsa.algebra.infinity_norm_chunk_loop2_loop1 { start := start, «end» := len } acc len less1 = ok acc' ∧
          (∀ idx (hidx : idx < len.val),
            if start.val ≤ idx then
              (acc'.val[idx]'(by rw [acc'.property]; change idx < 32; omega)).val =
                max (v.val[idx]'(by rw [v.property]; change idx < 32; omega)).val
                    (v.val[idx + len.val]'(by rw [v.property]; change idx + len.val < 32; omega)).val
            else
              acc'.val[idx]'(by rw [acc'.property]; change idx < 32; omega) = acc.val[idx]'(by rw [acc.property]; change idx < 32; omega)) := by
      intro rem
      induction rem with
      | zero =>
        intro start hrem hle acc _
        refine ⟨acc, ?_, ?_⟩
        · unfold ml_dsa.algebra.infinity_norm_chunk_loop2_loop1
          apply loop_step_done
          unfold ml_dsa.algebra.infinity_norm_chunk_loop2_loop1.body
          apply bind_step (range_next_ge start len (by omega)); rfl
        · intro idx hidx; rw [ite_eq_right (by omega)]
      | succ r ih =>
        intro start hrem hle acc hacc_eq
        have hs_lt : start.val < len.val := by omega
        obtain ⟨start1, hnext, hs1_val⟩ := range_next_lt start len hs_lt
        let a := v.val[start.val]'(by rw [v.property]; change start.val < 32; omega)
        let b := v.val[start.val + len.val]'(by rw [v.property]; change start.val + len.val < 32; omega)
        have ha_ok : Array.index_usize acc start = ok a := by
          rw [array_index_ok acc start (by change start.val < 32; omega)]
          exact congrArg ok (hacc_eq start.val (by omega) (le_refl _))
        obtain ⟨i2, hadd, hi2_val⟩ := usize_add_ok start len (by scalar_tac)
        have hb_ok : Array.index_usize acc i2 = ok b := by
          rw [array_index_ok acc i2 (by change i2.val < 32; omega)]
          congr 1; simp only [hi2_val]; exact hacc_eq (start.val + len.val) (by omega) (by omega)
        have hless_i : Array.index_usize less1 start =
            ok (if a.val < b.val then 4294967295#u32 else 0#u32) := by
          rw [array_index_ok less1 start (by change start.val < 16; omega)]
          have hls := hless_spec start.val hs_lt
          rw [ite_eq_left (show (0#usize).val ≤ start.val from Nat.zero_le _)] at hls
          exact congrArg ok hls
        let sel := a ^^^ ((a ^^^ b) &&& (if a.val < b.val then 4294967295#u32 else 0#u32))
        have hsel_val : sel.val = max a.val b.val := by
          have h := u32_xor_mask_select a b (decide (a.val < b.val))
          have hsel_eq : sel = if a.val < b.val then b else a := by
            by_cases hlt : a.val < b.val <;> simpa [sel, hlt] using h
          rw [hsel_eq]
          by_cases hlt : a.val < b.val
          · rw [ite_eq_left hlt]; omega
          · rw [ite_eq_right hlt]; omega
        let acc1 : Array Std.U32 32#usize := Std.Array.set acc start sel
        have hmut := array_index_mut_ok acc start (by change start.val < 32; omega)
        have hacc1_eq : ∀ idx (hidx : idx < 2 * len.val), start1.val ≤ idx →
            acc1.val[idx]'(by rw [acc1.property]; change idx < 32; omega) = v.val[idx]'(by rw [v.property]; change idx < 32; omega) := by
          intro idx hidx hge
          simp only [acc1, Std.Array.set, Array.from_val]
          rw [List.getElem_set_ne (by omega)]
          exact hacc_eq idx hidx (by omega)
        obtain ⟨acc', hloop', hacc'⟩ := ih start1 (by omega) (by omega) acc1 hacc1_eq
        refine ⟨acc', ?_, ?_⟩
        · unfold ml_dsa.algebra.infinity_norm_chunk_loop2_loop1
          apply loop_step_cont (a' := ({ start := start1, «end» := len }, acc1))
          · unfold ml_dsa.algebra.infinity_norm_chunk_loop2_loop1.body
            apply bind_step hnext
            apply bind_step ha_ok
            apply bind_step hadd
            apply bind_step hb_ok
            apply bind_step (rfl : lift (a ^^^ b) = ok _)
            apply bind_step hless_i
            apply bind_step (rfl : lift ((a ^^^ b) &&& _) = ok _)
            apply bind_step (rfl : lift sel = ok sel)
            apply bind_step hmut; rfl
          · exact hloop'
        · intro idx hidx
          have hrec := hacc' idx hidx
          by_cases hgt : start1.val ≤ idx
          · rw [ite_eq_left hgt] at hrec; rw [ite_eq_left (by omega)]; exact hrec
          · rw [ite_eq_right hgt] at hrec
            by_cases heq : idx = start.val
            · subst heq; rw [ite_eq_left (le_refl _), hrec]
              simp only [acc1, Std.Array.set, Array.from_val, List.getElem_set_self]; exact hsel_val
            · rw [ite_eq_right (by omega), hrec]
              simp only [acc1, Std.Array.set, Array.from_val]
              exact List.getElem_set_ne (by omega : start.val ≠ idx) _
    obtain ⟨v', hv'_ok, hv'_spec⟩ := hl1 len.val 0#usize (by change len.val = len.val - 0; omega) (Nat.zero_le _) v (fun _ _ _ => rfl)
    obtain ⟨len', hshr_len, hlen'_val⟩ := usize_shr_i32_ok len 1#i32 (by decide) (by decide)
    have hlen'_val' : len'.val = len.val / 2 := by simpa using hlen'_val
    refine ⟨v', len', hlen'_val', ?_, ?_⟩
    · unfold ml_dsa.algebra.infinity_norm_chunk_loop2.body
      rw [ite_eq_left (show len > 0#usize from hlen_pos)]
      apply bind_step (rfl : Aeneas.Std.Mono.range_into_iter { start := 0#usize, «end» := len } = ok _)
      apply bind_step hless_ok
      apply bind_step (rfl : core.hint.black_box_1 less1 = ok (less1, fun y => y))
      apply bind_step (rfl : Aeneas.Std.Mono.range_into_iter { start := 0#usize, «end» := len } = ok _)
      apply bind_step hv'_ok
      apply bind_step hshr_len; rfl
    · intro i hi
      have h := hv'_spec i hi
      rw [ite_eq_left (show (0#usize).val ≤ i from Nat.zero_le _)] at h
      exact h
  have hv1_bnd : ∀ i (hi : i < 32), (v1.val[i]'(by rw [v1.property]; exact hi)).val ≤ 4190208 := by
    intro i hi
    have h := hv1_spec i hi; rw [ite_eq_left (show (0#usize).val ≤ i from Nat.zero_le _)] at h; rw [h]
    unfold elemCenteredNorm; have := hcanon i hi; split_ifs <;> omega
  obtain ⟨v16, l8, hl8_v, hp16, hs16⟩ := hpass v1 16#usize (by decide) (by decide) (fun i hi => hv1_bnd i hi)
  have hl8_eq : l8 = 8#usize := UScalar.eq_of_val_eq (by change l8.val = 8; change l8.val = 16 / 2 at hl8_v; omega)
  subst hl8_eq
  have hv16_bnd : ∀ i (hi : i < 16), (v16.val[i]'(by rw [v16.property]; change i < 32; omega)).val ≤ 4190208 := by
    intro i hi; rw [hs16 i hi]; exact Nat.max_le.mpr ⟨hv1_bnd i (by omega), hv1_bnd (i + 16) (by omega)⟩
  obtain ⟨v8, l4, hl4_v, hp8, hs8⟩ := hpass v16 8#usize (by decide) (by decide) (fun i hi => hv16_bnd i hi)
  have hl4_eq : l4 = 4#usize := UScalar.eq_of_val_eq (by change l4.val = 4; change l4.val = 8 / 2 at hl4_v; omega)
  subst hl4_eq
  have hv8_bnd : ∀ i (hi : i < 8), (v8.val[i]'(by rw [v8.property]; change i < 32; omega)).val ≤ 4190208 := by
    intro i hi; rw [hs8 i hi]; exact Nat.max_le.mpr ⟨hv16_bnd i (by omega), hv16_bnd (i + 8) (by omega)⟩
  obtain ⟨v4, l2, hl2_v, hp4, hs4⟩ := hpass v8 4#usize (by decide) (by decide) (fun i hi => hv8_bnd i hi)
  have hl2_eq : l2 = 2#usize := UScalar.eq_of_val_eq (by change l2.val = 2; change l2.val = 4 / 2 at hl2_v; omega)
  subst hl2_eq
  have hv4_bnd : ∀ i (hi : i < 4), (v4.val[i]'(by rw [v4.property]; change i < 32; omega)).val ≤ 4190208 := by
    intro i hi; rw [hs4 i hi]; exact Nat.max_le.mpr ⟨hv8_bnd i (by omega), hv8_bnd (i + 4) (by omega)⟩
  obtain ⟨v2, l1, hl1_v, hp2, hs2⟩ := hpass v4 2#usize (by decide) (by decide) (fun i hi => hv4_bnd i hi)
  have hl1_eq : l1 = 1#usize := UScalar.eq_of_val_eq (by change l1.val = 1; change l1.val = 2 / 2 at hl1_v; omega)
  subst hl1_eq
  have hv2_bnd : ∀ i (hi : i < 2), (v2.val[i]'(by rw [v2.property]; change i < 32; omega)).val ≤ 4190208 := by
    intro i hi; rw [hs2 i hi]; exact Nat.max_le.mpr ⟨hv4_bnd i (by omega), hv4_bnd (i + 2) (by omega)⟩
  obtain ⟨v0, l0, hl0_v, hp1, hs1⟩ := hpass v2 1#usize (by decide) (by decide) (fun i hi => hv2_bnd i hi)
  have hl0_eq : l0 = 0#usize := UScalar.eq_of_val_eq (by change l0.val = 0; change l0.val = 1 / 2 at hl0_v; omega)
  subst hl0_eq
  let r := v0.val[0]'(by rw [v0.property]; decide)
  have hloop2_ok : ml_dsa.algebra.infinity_norm_chunk_loop2 v1 16#usize = ok v0 := by
    unfold ml_dsa.algebra.infinity_norm_chunk_loop2
    apply loop_step_cont hp16
    apply loop_step_cont hp8
    apply loop_step_cont hp4
    apply loop_step_cont hp2
    apply loop_step_cont hp1
    apply loop_step_done
    unfold ml_dsa.algebra.infinity_norm_chunk_loop2.body
    simp only [show ¬ ((0#usize : Usize) > 0#usize) from by decide, ↓reduceIte]
  have hs16' : ∀ i (hi : i < 16), (v16.val[i]'(by rw [v16.property]; change i < 32; omega)).val =
      max (v1.val[i]'(by rw [v1.property]; change i < 32; omega)).val
          (v1.val[i + 16]'(by rw [v1.property]; change i + 16 < 32; omega)).val :=
    fun i hi => hs16 i hi
  have hs8' : ∀ i (hi : i < 8), (v8.val[i]'(by rw [v8.property]; change i < 32; omega)).val =
      max (v16.val[i]'(by rw [v16.property]; change i < 32; omega)).val
          (v16.val[i + 8]'(by rw [v16.property]; change i + 8 < 32; omega)).val :=
    fun i hi => hs8 i hi
  have hs4' : ∀ i (hi : i < 4), (v4.val[i]'(by rw [v4.property]; change i < 32; omega)).val =
      max (v8.val[i]'(by rw [v8.property]; change i < 32; omega)).val
          (v8.val[i + 4]'(by rw [v8.property]; change i + 4 < 32; omega)).val :=
    fun i hi => hs4 i hi
  have hs2' : ∀ i (hi : i < 2), (v2.val[i]'(by rw [v2.property]; change i < 32; omega)).val =
      max (v4.val[i]'(by rw [v4.property]; change i < 32; omega)).val
          (v4.val[i + 2]'(by rw [v4.property]; change i + 2 < 32; omega)).val :=
    fun i hi => hs2 i hi
  have hs1' : r.val =
      max (v2.val[0]'(by rw [v2.property]; decide)).val
          (v2.val[1]'(by rw [v2.property]; decide)).val :=
    hs1 0 (by decide)
  have hr_ge : ∀ i (hi : i < 32), (v1.val[i]'(by rw [v1.property]; exact hi)).val ≤ r.val := by
    intro i hi
    have h1 : (v1.val[i]'(by rw [v1.property]; exact hi)).val ≤ (v16.val[i % 16]'(by rw [v16.property]; change i % 16 < 32; omega)).val := by
      rw [hs16' (i % 16) (by omega)]
      by_cases hlt : i < 16
      · have hmod : i % 16 = i := Nat.mod_eq_of_lt hlt
        simp only [hmod]; exact Nat.le_max_left _ _
      · have hmod : i % 16 + 16 = i := by omega
        simp only [hmod]; exact Nat.le_max_right _ _
    have h2 : (v16.val[i % 16]'(by rw [v16.property]; change i % 16 < 32; omega)).val ≤ (v8.val[i % 8]'(by rw [v8.property]; change i % 8 < 32; omega)).val := by
      rw [hs8' (i % 8) (by omega)]
      by_cases hlt : i % 16 < 8
      · have hmod : i % 8 = i % 16 := by omega
        simp only [hmod]; exact Nat.le_max_left _ _
      · have hmod : i % 8 + 8 = i % 16 := by omega
        simp only [hmod]; exact Nat.le_max_right _ _
    have h3 : (v8.val[i % 8]'(by rw [v8.property]; change i % 8 < 32; omega)).val ≤ (v4.val[i % 4]'(by rw [v4.property]; change i % 4 < 32; omega)).val := by
      rw [hs4' (i % 4) (by omega)]
      by_cases hlt : i % 8 < 4
      · have hmod : i % 4 = i % 8 := by omega
        simp only [hmod]; exact Nat.le_max_left _ _
      · have hmod : i % 4 + 4 = i % 8 := by omega
        simp only [hmod]; exact Nat.le_max_right _ _
    have h4 : (v4.val[i % 4]'(by rw [v4.property]; change i % 4 < 32; omega)).val ≤ (v2.val[i % 2]'(by rw [v2.property]; change i % 2 < 32; omega)).val := by
      rw [hs2' (i % 2) (by omega)]
      by_cases hlt : i % 4 < 2
      · have hmod : i % 2 = i % 4 := by omega
        simp only [hmod]; exact Nat.le_max_left _ _
      · have hmod : i % 2 + 2 = i % 4 := by omega
        simp only [hmod]; exact Nat.le_max_right _ _
    have h5 : (v2.val[i % 2]'(by rw [v2.property]; change i % 2 < 32; omega)).val ≤ r.val := by
      rw [hs1']
      rcases Nat.mod_two_eq_zero_or_one i with h0 | h1'
      · simp only [h0]; exact Nat.le_max_left _ _
      · simp only [h1']; exact Nat.le_max_right _ _
    omega
  have hr_ex : ∃ i, ∃ hi : i < 32, r.val = (v1.val[i]'(by rw [v1.property]; exact hi)).val := by
    have h1 : ∃ i, ∃ hi : i < 2, r.val = (v2.val[i]'(by rw [v2.property]; change i < 32; omega)).val := by
      by_cases hle : (v2.val[0]'(by rw [v2.property]; decide)).val ≤ (v2.val[1]'(by rw [v2.property]; decide)).val
      · exact ⟨1, by decide, hs1'.trans (Nat.max_eq_right hle)⟩
      · exact ⟨0, by decide, hs1'.trans (Nat.max_eq_left (by omega))⟩
    rcases h1 with ⟨i2, hi2, hr2⟩
    have h2 : ∃ i, ∃ hi : i < 4, r.val = (v4.val[i]'(by rw [v4.property]; change i < 32; omega)).val := by
      have h := hr2.trans (hs2' i2 hi2)
      by_cases hle : (v4.val[i2]'(by rw [v4.property]; change i2 < 32; omega)).val ≤ (v4.val[i2 + 2]'(by rw [v4.property]; change i2 + 2 < 32; omega)).val
      · exact ⟨i2 + 2, by omega, h.trans (Nat.max_eq_right hle)⟩
      · exact ⟨i2, by omega, h.trans (Nat.max_eq_left (by omega))⟩
    rcases h2 with ⟨i4, hi4, hr4⟩
    have h3 : ∃ i, ∃ hi : i < 8, r.val = (v8.val[i]'(by rw [v8.property]; change i < 32; omega)).val := by
      have h := hr4.trans (hs4' i4 hi4)
      by_cases hle : (v8.val[i4]'(by rw [v8.property]; change i4 < 32; omega)).val ≤ (v8.val[i4 + 4]'(by rw [v8.property]; change i4 + 4 < 32; omega)).val
      · exact ⟨i4 + 4, by omega, h.trans (Nat.max_eq_right hle)⟩
      · exact ⟨i4, by omega, h.trans (Nat.max_eq_left (by omega))⟩
    rcases h3 with ⟨i8, hi8, hr8⟩
    have h4 : ∃ i, ∃ hi : i < 16, r.val = (v16.val[i]'(by rw [v16.property]; change i < 32; omega)).val := by
      have h := hr8.trans (hs8' i8 hi8)
      by_cases hle : (v16.val[i8]'(by rw [v16.property]; change i8 < 32; omega)).val ≤ (v16.val[i8 + 8]'(by rw [v16.property]; change i8 + 8 < 32; omega)).val
      · exact ⟨i8 + 8, by omega, h.trans (Nat.max_eq_right hle)⟩
      · exact ⟨i8, by omega, h.trans (Nat.max_eq_left (by omega))⟩
    rcases h4 with ⟨i16, hi16, hr16⟩
    have h := hr16.trans (hs16' i16 hi16)
    by_cases hle : (v1.val[i16]'(by rw [v1.property]; change i16 < 32; omega)).val ≤ (v1.val[i16 + 16]'(by rw [v1.property]; change i16 + 16 < 32; omega)).val
    · exact ⟨i16 + 16, by omega, h.trans (Nat.max_eq_right hle)⟩
    · exact ⟨i16, by omega, h.trans (Nat.max_eq_left (by omega))⟩
  obtain ⟨hq_half, hq_shr, hq_val⟩ := u32_shr_i32_ok 8380417#u32 1#i32 (by decide) (by decide)
  have hq_eq : hq_half = 4190208#u32 := UScalar.eq_of_val_eq (by rw [hq_val]; decide)
  subst hq_eq
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · unfold ml_dsa.algebra.infinity_norm_chunk
    rw [basefield_Q_eq]
    apply bind_step hq_shr
    apply bind_step (rfl : Aeneas.Std.Mono.range_into_iter { start := 0#usize, «end» := 32#usize } = ok _)
    apply bind_step hupper_ok
    apply bind_step (rfl : core.hint.black_box upper1 = ok (upper1, fun y => y))
    apply bind_step hv1_ok
    apply bind_step hloop2_ok
    exact array_index_ok v0 0#usize (by decide)
  · rcases hr_ex with ⟨i, hi, heq⟩; rw [heq]; exact hv1_bnd i hi
  · intro i hi
    have h := hv1_spec i hi; rw [ite_eq_left (show (0#usize).val ≤ i from Nat.zero_le _)] at h
    rw [← h]; exact hr_ge i hi
  · rcases hr_ex with ⟨i, hi, heq⟩
    have h := hv1_spec i hi; rw [ite_eq_left (show (0#usize).val ≤ i from Nat.zero_le _)] at h
    exact ⟨i, hi, heq.trans h⟩

/-- Polynomial-level `infinity_norm` equals VCVio's `MLDSA.polyNorm` on canonical polynomials. -/
theorem poly_infinity_norm_spec (p : module_lattice.algebra.Polynomial) (hcanon : isCanonicalPoly p) :
    ∃ r : Std.U32,
      module_lattice.algebra.Polynomial.Insts.Ml_dsaAlgebraAlgebraExt.infinity_norm p = ok r ∧
      r.val = MLDSA.polyNorm (toVcvioPoly p) := by
  have hloop : ∀ rem : ℕ, ∀ chunk : Usize, rem = 8 - chunk.val → chunk.val ≤ 8 →
      ∀ max0 : Std.U32,
      ∃ r : Std.U32,
        module_lattice.algebra.Polynomial.Insts.Ml_dsaAlgebraAlgebraExt.infinity_norm_loop
          { start := chunk, «end» := 8#usize } p max0 = ok r ∧
        (max0.val ≤ r.val) ∧
        (∀ i (hi : i < 256), chunk.val * 32 ≤ i →
          elemCenteredNorm (p.val[i]'(by rw [p.property]; exact hi)) ≤ r.val) ∧
        (r.val = max0.val ∨ ∃ i, ∃ hi : i < 256, chunk.val * 32 ≤ i ∧
          r.val = elemCenteredNorm (p.val[i]'(by rw [p.property]; exact hi))) := by
    intro rem
    induction rem with
    | zero =>
      intro chunk hrem hle max0
      refine ⟨max0, ?_, le_refl _, fun i hi hge => by omega, Or.inl rfl⟩
      unfold module_lattice.algebra.Polynomial.Insts.Ml_dsaAlgebraAlgebraExt.infinity_norm_loop
      apply loop_step_done
      unfold module_lattice.algebra.Polynomial.Insts.Ml_dsaAlgebraAlgebraExt.infinity_norm_loop.body
      apply bind_step (range_next_ge chunk 8#usize (by change ¬ chunk.val < 8; omega)); rfl
    | succ r ih =>
      intro chunk hrem hle max0
      have hc_lt : chunk.val < 8 := by omega
      obtain ⟨chunk1, hnext, hc1_val⟩ := range_next_lt chunk 8#usize hc_lt
      obtain ⟨off, hmul, hoff_val⟩ := usize_mul_ok chunk 32#usize (by scalar_tac)
      obtain ⟨end_off, hadd, hend_val⟩ := usize_add_ok off 32#usize (by scalar_tac)
      have hoff_eq : off.val = chunk.val * 32 := hoff_val
      have hend_eq : end_off.val = off.val + 32 := hend_val
      obtain ⟨s, hs_ok, hs_val⟩ := array_index_range_u32_ok p off end_off (by omega) (by change end_off.val ≤ 256; omega)
      have hs_len : s.val.length = 32 := by
        rw [hs_val, List.length_take, List.length_drop, p.property]
        change min (end_off.val - off.val) (256 - off.val) = 32; omega
      have hs_get : ∀ j (hj : j < 32),
          s.val[j]'(by rw [hs_len]; exact hj) = p.val[chunk.val * 32 + j]'(by rw [p.property]; change chunk.val * 32 + j < 256; omega) := by
        intro j hj
        simp only [hs_val, List.getElem_take, List.getElem_drop, hoff_eq]
      obtain ⟨cmax, hcmax_ok, _, hcmax_ge, hcmax_ex⟩ := infinity_norm_chunk_spec s hs_len (fun j hj => by
        rw [hs_get j hj]; exact hcanon (chunk.val * 32 + j) (by omega))
      let max1 : Std.U32 := if max0.val > cmax.val then max0 else cmax
      have hmax1_ok : ml_dsa.algebra.ct_max max0 cmax = ok max1 := ct_max_exact max0 cmax
      obtain ⟨res, hloop', hge_m1, hge_rest, hex_rest⟩ := ih chunk1 (by omega) (by omega) max1
      refine ⟨res, ?_, ?_, ?_, ?_⟩
      · unfold module_lattice.algebra.Polynomial.Insts.Ml_dsaAlgebraAlgebraExt.infinity_norm_loop
        apply loop_step_cont (a' := ({ start := chunk1, «end» := 8#usize }, p, max1))
        · unfold module_lattice.algebra.Polynomial.Insts.Ml_dsaAlgebraAlgebraExt.infinity_norm_loop.body
          apply bind_step hnext
          apply bind_step hmul
          apply bind_step hadd
          apply bind_step hs_ok
          apply bind_step hcmax_ok
          apply bind_step hmax1_ok; rfl
        · exact hloop'
      · have : max0.val ≤ max1.val := by dsimp only [max1]; split_ifs <;> omega
        omega
      · intro i hi hge
        by_cases hgt : chunk1.val * 32 ≤ i
        · exact hge_rest i hi hgt
        · have hj : i - chunk.val * 32 < 32 := by omega
          have h1 := hcmax_ge (i - chunk.val * 32) hj
          rw [hs_get (i - chunk.val * 32) hj] at h1
          have hi_eq : chunk.val * 32 + (i - chunk.val * 32) = i := by omega
          simp only [hi_eq] at h1
          have : cmax.val ≤ max1.val := by dsimp only [max1]; split_ifs <;> omega
          omega
      · rcases hex_rest with hres_m1 | ⟨i, hi, hge, heq⟩
        · by_cases hgt : max0.val > cmax.val
          · left; rw [hres_m1]; dsimp only [max1]; rw [ite_eq_left hgt]
          · right
            rcases hcmax_ex with ⟨j, hj, hceq⟩
            rw [hs_get j hj] at hceq
            refine ⟨chunk.val * 32 + j, by omega, by omega, ?_⟩
            rw [hres_m1]; dsimp only [max1]; rw [ite_eq_right hgt]; exact hceq
        · right; exact ⟨i, hi, by omega, heq⟩
  obtain ⟨r, hr_ok, _, hr_ge, hr_ex⟩ := hloop 8 0#usize rfl (by decide) 0#u32
  refine ⟨r, ?_, ?_⟩
  · unfold module_lattice.algebra.Polynomial.Insts.Ml_dsaAlgebraAlgebraExt.infinity_norm
    apply bind_step (rfl : Aeneas.Std.Mono.range_into_iter { start := 0#usize, «end» := 8#usize } = ok _)
    exact hr_ok
  · apply Nat.le_antisymm
    · rcases hr_ex with h0 | ⟨i, hi, _, heq⟩
      · rw [h0]; exact Nat.zero_le _
      · rw [heq, elemCenteredNorm_eq_natAbs_centeredRepr _ (hcanon i hi)]
        rw [MLDSA.polyNorm_eq_cInfNorm]
        have hget : (toVcvioPoly p).get ⟨i, hi⟩ = ((p.val[i]'(by rw [p.property]; exact hi)).val : Coeff) := by
          unfold toVcvioPoly; exact Vector.get_ofFn _ _
        rw [← hget]
        exact LatticeCrypto.coeff_le_cInfNorm (toVcvioPoly p) ⟨i, hi⟩
    · rw [MLDSA.polyNorm_eq_cInfNorm, LatticeCrypto.cInfNorm_le_iff]
      intro i
      have hget : (toVcvioPoly p).get i = ((p.val[i.val]'(by rw [p.property]; exact i.isLt)).val : Coeff) := by
        unfold toVcvioPoly; exact Vector.get_ofFn _ _
      rw [hget, ← elemCenteredNorm_eq_natAbs_centeredRepr _ (hcanon i.val i.isLt)]
      exact hr_ge i.val i.isLt (Nat.zero_le _)

/-- Vector-level `infinity_norm` equals VCVio's `MLDSA.polyVecNorm` on canonical 5-vectors. -/
theorem vec_infinity_norm_spec (v : module_lattice.algebra.Vector_1) (hcanon : isCanonicalVec5 v) :
    ∃ r : Std.U32,
      module_lattice.algebra.Vector_1.Insts.Ml_dsaAlgebraAlgebraExt.infinity_norm v = ok r ∧
      r.val = MLDSA.polyVecNorm (toVcvioZ v) := by
  have hloop : ∀ rem : ℕ, ∀ m : Usize, rem = 5 - m.val → m.val ≤ 5 →
      ∀ max0 : Std.U32,
      ∃ r : Std.U32,
        module_lattice.algebra.Vector_1.Insts.Ml_dsaAlgebraAlgebraExt.infinity_norm_loop
          { start := m, «end» := 5#usize } v max0 = ok r ∧
        (max0.val ≤ r.val) ∧
        (∀ j (hj : j < 5), m.val ≤ j →
          MLDSA.polyNorm (toVcvioPoly (v.val[j]'(by rw [v.property]; exact hj))) ≤ r.val) ∧
        (r.val = max0.val ∨ ∃ j, ∃ hj : j < 5, m.val ≤ j ∧
          r.val = MLDSA.polyNorm (toVcvioPoly (v.val[j]'(by rw [v.property]; exact hj)))) := by
    intro rem
    induction rem with
    | zero =>
      intro m hrem hle max0
      refine ⟨max0, ?_, le_refl _, fun j hj hge => by omega, Or.inl rfl⟩
      unfold module_lattice.algebra.Vector_1.Insts.Ml_dsaAlgebraAlgebraExt.infinity_norm_loop
      apply loop_step_done
      unfold module_lattice.algebra.Vector_1.Insts.Ml_dsaAlgebraAlgebraExt.infinity_norm_loop.body
      apply bind_step (range_next_ge m 5#usize (by change ¬ m.val < 5; omega)); rfl
    | succ r ih =>
      intro m hrem hle max0
      have hm_lt : m.val < 5 := by omega
      obtain ⟨m1, hnext, hm1_val⟩ := range_next_lt m 5#usize hm_lt
      let p := v.val[m.val]'(by rw [v.property]; exact hm_lt)
      have hp_idx : Aeneas.Std.Mono.ha_index_usize v m = ok p := ha_index_ok v m hm_lt
      obtain ⟨pnorm, hpnorm_ok, hpnorm_eq⟩ := poly_infinity_norm_spec p (hcanon m.val hm_lt)
      let max1 : Std.U32 := if max0.val > pnorm.val then max0 else pnorm
      have hmax1_ok : ml_dsa.algebra.ct_max max0 pnorm = ok max1 := ct_max_exact max0 pnorm
      obtain ⟨res, hloop', hge_m1, hge_rest, hex_rest⟩ := ih m1 (by omega) (by omega) max1
      refine ⟨res, ?_, ?_, ?_, ?_⟩
      · unfold module_lattice.algebra.Vector_1.Insts.Ml_dsaAlgebraAlgebraExt.infinity_norm_loop
        apply loop_step_cont (a' := ({ start := m1, «end» := 5#usize }, v, max1))
        · unfold module_lattice.algebra.Vector_1.Insts.Ml_dsaAlgebraAlgebraExt.infinity_norm_loop.body
          apply bind_step hnext
          apply bind_step hp_idx
          apply bind_step hpnorm_ok
          apply bind_step hmax1_ok; rfl
        · exact hloop'
      · have : max0.val ≤ max1.val := by dsimp only [max1]; split_ifs <;> omega
        omega
      · intro j hj hge
        by_cases hgt : m1.val ≤ j
        · exact hge_rest j hj hgt
        · have hjeq : j = m.val := by omega
          subst hjeq
          have hpm : pnorm.val ≤ max1.val := by dsimp only [max1]; split_ifs <;> omega
          rw [← hpnorm_eq]; omega
      · rcases hex_rest with hres_m1 | ⟨j, hj, hge, heq⟩
        · by_cases hgt : max0.val > pnorm.val
          · left; rw [hres_m1]; dsimp only [max1]; rw [ite_eq_left hgt]
          · right; refine ⟨m.val, hm_lt, le_refl _, ?_⟩
            rw [hres_m1]; dsimp only [max1]; rw [ite_eq_right hgt]; exact hpnorm_eq
        · right; exact ⟨j, hj, by omega, heq⟩
  have hu23 : typenum.uint.UInt_23.Insts.TypenumMarker_traitsUnsigned.USIZE = 5#usize := by
    unfold typenum.uint.UInt_23.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  obtain ⟨r, hr_ok, _, hr_ge, hr_ex⟩ := hloop 5 0#usize rfl (by decide) 0#u32
  refine ⟨r, ?_, ?_⟩
  · unfold module_lattice.algebra.Vector_1.Insts.Ml_dsaAlgebraAlgebraExt.infinity_norm
    rw [hu23]
    apply bind_step (rfl : Aeneas.Std.Mono.range_into_iter { start := 0#usize, «end» := 5#usize } = ok _)
    exact hr_ok
  · apply Nat.le_antisymm
    · rcases hr_ex with h0 | ⟨j, hj, _, heq⟩
      · rw [h0]; exact Nat.zero_le _
      · rw [heq]
        have hget : (toVcvioZ v).get ⟨j, hj⟩ = toVcvioPoly (v.val[j]'(by rw [v.property]; exact hj)) := by
          unfold toVcvioZ; exact Vector.get_ofFn (n := 5) _ ⟨j, hj⟩
        rw [← hget, MLDSA.polyNorm_eq_cInfNorm, LatticeCrypto.cInfNorm_le_iff]
        intro i
        exact MLDSA.natAbs_centeredRepr_le_polyVecNorm (toVcvioZ v) ⟨j, hj⟩ i
    · rw [MLDSA.polyVecNorm_le_iff]
      intro j i
      have h1 : (LatticeCrypto.centeredRepr (((toVcvioZ v).get j).get i)).natAbs ≤
          MLDSA.polyNorm ((toVcvioZ v).get j) := by
        rw [MLDSA.polyNorm_eq_cInfNorm]
        exact LatticeCrypto.coeff_le_cInfNorm ((toVcvioZ v).get j) i
      have hj5 : j.val < 5 := j.isLt
      have hget : (toVcvioZ v).get j = toVcvioPoly (v.val[j.val]'(by rw [v.property]; exact hj5)) := by
        unfold toVcvioZ; exact Vector.get_ofFn (n := 5) _ ⟨j.val, hj5⟩
      rw [hget] at h1 ⊢
      have h2 := hr_ge j.val hj5 (show (0#usize).val ≤ j.val from Nat.zero_le _)
      omega

/-! ## Part 3: Full `ml_dsa_65_sig_try_from` refinement against VCVio `sigDecode` -/

private theorem gamma1_minus_beta_val :
    ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.GAMMA1_MINUS_BETA = ok 524092#u32 := by
  have hbeta : ml_dsa.param.ParameterSet.BETA.default = ok 196#u32 := by
    unfold ml_dsa.param.ParameterSet.BETA.default
      ml_dsa.MlDsa65.Insts.Ml_dsaParamParameterSet.TAU
      typenum.uint.UInt_3.Insts.TypenumMarker_traitsUnsigned.U32
    have hcast : (UScalar.cast .U32 49#usize : Std.U32) = 49#u32 := by
      apply UScalar.eq_of_val_eq
      change (BitVec.setWidth 32 (49#usize).bv).toNat = 49
      rw [BitVec.toNat_setWidth]
      have h49 : (49#usize).bv.toNat = 49 := rfl
      rw [h49]
    rw [hcast]
    apply bind_step (rfl : lift 49#u32 = ok 49#u32)
    change UScalar.mul 49#u32 4#u32 = ok 196#u32
    unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt ofOption UScalar.check_bounds
    simp only [show decide ((49#u32).val * (4#u32).val < 2 ^ UScalarTy.U32.numBits) = true from by decide, ↓reduceDIte]; rfl
  unfold ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.GAMMA1_MINUS_BETA
    typenum.uint.UInt_101.Insts.TypenumMarker_traitsUnsigned.U32
  apply bind_step hbeta
  obtain ⟨c, hsub, hc⟩ := u32_sub_ok 524288#u32 196#u32 (by decide)
  have hc_eq : c = 524092#u32 := UScalar.eq_of_val_eq (by change c.val = 524092; change c.val = 524288 - 196 at hc; omega)
  subst hc_eq; exact hsub

private theorem sliceByteArray_3309_c (enc : Array Std.U8 3309#usize)
    (c_tilde : Array Std.U8 48#usize)
    (hc : c_tilde.val = (enc.val.take 3248).take 48) :
    arrayToBytes c_tilde = byteArrayToVector (arrayToByteArray enc) 0 48 := by
  apply Vector.ext; intro i hi
  have hi48 : i < 48 := hi
  change (arrayToBytes c_tilde).get ⟨i, hi⟩ = (byteArrayToVector (arrayToByteArray enc) 0 48).get ⟨i, hi⟩
  have h1 : (arrayToBytes c_tilde).get ⟨i, hi⟩ = u8ToByte (c_tilde.val[i]'(by rw [c_tilde.property]; exact hi)) := by
    unfold arrayToBytes; simp only [Vector.get, List.getElem_toArray, List.getElem_map, Fin.val_cast]
  have h2 : (byteArrayToVector (arrayToByteArray enc) 0 48).get ⟨i, hi⟩ =
      getByteD (arrayToByteArray enc) (0 + i) := by
    unfold byteArrayToVector; exact Vector.get_ofFn _ _
  rw [h1, h2, Nat.zero_add, getByteD_arrayToByteArray enc i (by change i < 3309; omega)]
  apply congrArg u8ToByte
  simp only [hc, List.getElem_take]

private theorem sliceByteArray_3309_z (enc : Array Std.U8 3309#usize)
    (z_arr : Array Std.U8 3200#usize)
    (hz : z_arr.val = (enc.val.take 3248).drop 48) :
    arrayToByteArray z_arr = sliceByteArray (arrayToByteArray enc) 48 3200 := by
  change arrayToByteArray z_arr = sliceByteArray (arrayToByteArray enc) 48 (3200#usize).val
  rw [sliceByteArray_arrayToByteArray (M := 3200#usize) enc 48 (by decide)]
  unfold arrayToByteArray
  congr 1; congr 1
  rw [Array.from_val, hz, List.drop_take]; rfl

private theorem sliceByteArray_3309_h (enc : Array Std.U8 3309#usize)
    (h_arr : Array Std.U8 61#usize)
    (hh : h_arr.val = enc.val.drop 3248) :
    arrayToByteArray h_arr = sliceByteArray (arrayToByteArray enc) 3248 61 := by
  change arrayToByteArray h_arr = sliceByteArray (arrayToByteArray enc) 3248 (61#usize).val
  rw [sliceByteArray_arrayToByteArray (M := 61#usize) enc 3248 (by decide)]
  unfold arrayToByteArray
  congr 1; congr 1
  rw [Array.from_val, hh]
  have hlen : (enc.val.drop 3248).length = 61 := by rw [List.length_drop, enc.property]; decide
  rw [List.take_of_length_le (by change (enc.val.drop 3248).length ≤ 61; omega)]

/-- Complete Step 3b theorem for ML-DSA-65 signature decoding:
    1. `ml_dsa_65_sig_try_from` never panics (`ok o`) on any byte slice.
    2. It returns `some sig` if and only if VCVio's `sigDecode MLDSA.mldsa65` returns
       `some (cTilde, z, h)` **and** `MLDSA.polyVecNorm z < MLDSA.mldsa65.gamma1 - MLDSA.mldsa65.beta`.
    3. Whenever it returns `some sig`, `toVcvioSig sig = (cTilde, z, h)`. -/
theorem ml_dsa_65_sig_try_from_refines_vcvio (bytes : Slice Std.U8) :
    ∃ o : Option ml_dsa.Signature_1,
      ml_dsa_65_sig_try_from bytes = ok o ∧
      (∀ sig, o = some sig →
        ∃ cTilde z h,
          MLDSA.Concrete.sigDecode MLDSA.mldsa65 (sliceToByteArray bytes) = some (cTilde, z, h) ∧
          MLDSA.polyVecNorm z < MLDSA.mldsa65.gamma1 - MLDSA.mldsa65.beta ∧
          toVcvioSig sig = (cTilde, z, h)) ∧
      (o = none ↔
        ∀ cTilde z h,
          MLDSA.Concrete.sigDecode MLDSA.mldsa65 (sliceToByteArray bytes) = some (cTilde, z, h) →
          MLDSA.mldsa65.gamma1 - MLDSA.mldsa65.beta ≤ MLDSA.polyVecNorm z) := by
  have hsig_eq := VcvioEncodingBridge.sigDecode_eq MLDSA.mldsa65 (sliceToByteArray bytes)
  have hclen : MLDSA.mldsa65.lambda / 4 = 48 := rfl
  have hzlen : MLDSA.mldsa65.l * polyZPackedBytes MLDSA.mldsa65 = 3200 := by decide
  have hhlen : MLDSA.mldsa65.omega + MLDSA.mldsa65.k = 61 := rfl
  have hgb_val : MLDSA.mldsa65.gamma1 - MLDSA.mldsa65.beta = 524092 := rfl
  by_cases hlen : bytes.val.length = (3309#usize).val
  · let enc : Array Std.U8 3309#usize := Array.from bytes.val hlen
    have htry : ArrayU83309.Insts.CoreConvertTryFromSharedSliceU8.try_from bytes =
        ok (core.result.Result.Ok enc) := by
      unfold ArrayU83309.Insts.CoreConvertTryFromSharedSliceU8.try_from
      rw [dite_eq_left hlen]
    have hba : sliceToByteArray bytes = arrayToByteArray enc := by
      unfold sliceToByteArray arrayToByteArray; simp [enc, Array.from_val]
    have hsz : (sliceToByteArray bytes).size = 3309 := by rw [sliceToByteArray_size, hlen]; rfl
    have hlen_enc1 : (enc.val.take 3248).length = (3248#usize).val := by
      rw [List.length_take, enc.property]; decide
    have hlen_h : (enc.val.drop 3248).length = (61#usize).val := by
      rw [List.length_drop, enc.property]; decide
    let enc1 : Array Std.U8 3248#usize := Array.from (enc.val.take 3248) hlen_enc1
    let h_arr : Array Std.U8 61#usize := Array.from (enc.val.drop 3248) hlen_h
    have hlen_c : (enc1.val.take 48).length = (48#usize).val := by
      rw [List.length_take, enc1.property]; decide
    have hlen_z : (enc1.val.drop 48).length = (3200#usize).val := by
      rw [List.length_drop, enc1.property]; decide
    let c_arr : Array Std.U8 48#usize := Array.from (enc1.val.take 48) hlen_c
    let z_arr : Array Std.U8 3200#usize := Array.from (enc1.val.drop 48) hlen_z
    have hsplit : ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.split_sig enc =
        ok (c_arr, z_arr, h_arr) := by
      unfold ml_dsa.MlDsa65.Insts.Ml_dsaParamSignatureParams.split_sig
        hybrid_array.Array_5U8UInt_54UInt_55UInt_56UInt_57UInt_58UInt_59UInt_60UInt_61UInt_8UInt_9UInt_10UInt_5UTermB1B1B0B0B1B1B1B0B1B1B0B1.split_ref
        hybrid_array.Array_27U8UInt_86UInt_87UInt_88UInt_89UInt_90UInt_91UInt_79UInt_61UInt_8UInt_9UInt_10UInt_5UTermB1B1B0B0B1B0B1B1B0B0B0B0.split_ref
        haSplitRef
      simp only [bind_ok]; rfl
    obtain ⟨v, hv_ok, hv_canon, hv_vcvio⟩ := decode_z_refines_vcvio z_arr
    obtain ⟨oh, hhint_ok, hhint_map⟩ := hint_bit_unpack_refines_vcvio h_arr
    obtain ⟨norm, hnorm_ok, hnorm_eq⟩ := vec_infinity_norm_spec v hv_canon
    have hc_vcvio := sliceByteArray_3309_c enc c_arr (by simp only [c_arr, enc1, Array.from_val])
    have hz_vcvio := sliceByteArray_3309_z enc z_arr (by simp only [z_arr, enc1, Array.from_val])
    have hh_vcvio := sliceByteArray_3309_h enc h_arr (by simp only [h_arr, Array.from_val])
    have hsig_eval :
        MLDSA.Concrete.sigDecode MLDSA.mldsa65 (sliceToByteArray bytes) =
          match oh.map toVcvioHint with
          | some h => some (arrayToBytes c_arr, toVcvioZ v, h)
          | none => none := by
      rw [hsig_eq]; dsimp only
      have hne : ¬ ((sliceToByteArray bytes).size ≠
          MLDSA.mldsa65.lambda / 4 + MLDSA.mldsa65.l * polyZPackedBytes MLDSA.mldsa65 +
            (MLDSA.mldsa65.omega + MLDSA.mldsa65.k)) := by
        rw [hsz, hclen, hzlen, hhlen]; decide
      rw [ite_eq_right hne]
      have hhint_eq' : MLDSA.Concrete.hintBitUnpack MLDSA.mldsa65
          (sliceByteArray (sliceToByteArray bytes)
            (MLDSA.mldsa65.lambda / 4 + MLDSA.mldsa65.l * polyZPackedBytes MLDSA.mldsa65)
            (MLDSA.mldsa65.omega + MLDSA.mldsa65.k)) = oh.map toVcvioHint := by
        rw [hclen, hzlen, hhlen, hba, ← hh_vcvio, ← hhint_map]
      rw [hhint_eq']
      cases oh with
      | none => rfl
      | some h1 =>
        simp only [Option.map_some]
        apply congrArg some
        refine Prod.ext ?_ (Prod.ext ?_ rfl)
        · rw [hba]; exact hc_vcvio.symm
        · dsimp only
          have hzp : polyZPackedBytes MLDSA.mldsa65 = 640 := by decide
          rw [hv_vcvio, hz_vcvio, ← hba, hclen, hzlen, hzp]
    cases oh with
    | none =>
      refine ⟨none, ?_, fun _ h => (by cases h), ⟨fun _ => ?_, fun _ => rfl⟩⟩
      · have hdec : ml_dsa.Signature_1MlDsa65.decode enc = ok none := by
          unfold ml_dsa.Signature_1MlDsa65.decode
          apply bind_step hsplit
          apply bind_step (ha_clone_u8_ok c_arr)
          apply bind_step hv_ok
          apply bind_step (rfl : module_lattice.maybe_box.MaybeBox_9Vector_1BaseFieldUInt_23UInt_4UInt_5UTermB1B0B1.new v = ok { inner := v })
          apply bind_step hhint_ok; rfl
        have htry_res : ml_dsa.Signature_1.Insts.CoreConvertTryFromSharedSliceU8.try_from bytes =
            ok (core.result.Result.Err ()) := by
          unfold ml_dsa.Signature_1.Insts.CoreConvertTryFromSharedSliceU8.try_from
          apply bind_step htry
          apply bind_step hdec
          apply bind_step (rfl : signature.error.Error.new = ok ()); rfl
        unfold ml_dsa_65_sig_try_from
        apply bind_step htry_res; rfl
      · intro cTilde z h hs; rw [hsig_eval] at hs; simp at hs
    | some h1 =>
      by_cases hbad_norm : norm.val ≥ 524092
      · refine ⟨none, ?_, fun _ h => (by cases h), ⟨fun _ => ?_, fun _ => rfl⟩⟩
        · have hdec : ml_dsa.Signature_1MlDsa65.decode enc = ok none := by
            unfold ml_dsa.Signature_1MlDsa65.decode
            apply bind_step hsplit
            apply bind_step (ha_clone_u8_ok c_arr)
            apply bind_step hv_ok
            apply bind_step (rfl : module_lattice.maybe_box.MaybeBox_9Vector_1BaseFieldUInt_23UInt_4UInt_5UTermB1B0B1.new v = ok { inner := v })
            apply bind_step hhint_ok
            apply bind_step (rfl : module_lattice.maybe_box.MaybeBox_9.Insts.CoreOpsDerefDeref.deref { inner := v } = ok v)
            apply bind_step hnorm_ok
            apply bind_step gamma1_minus_beta_val
            rw [ite_eq_left (show norm ≥ 524092#u32 from hbad_norm)]
          have htry_res : ml_dsa.Signature_1.Insts.CoreConvertTryFromSharedSliceU8.try_from bytes =
              ok (core.result.Result.Err ()) := by
            unfold ml_dsa.Signature_1.Insts.CoreConvertTryFromSharedSliceU8.try_from
            apply bind_step htry
            apply bind_step hdec
            apply bind_step (rfl : signature.error.Error.new = ok ()); rfl
          unfold ml_dsa_65_sig_try_from
          apply bind_step htry_res; rfl
        · intro cTilde z h hs
          rw [hsig_eval] at hs; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
          rcases hs with ⟨_, rfl, _⟩; omega
      · let sig : ml_dsa.Signature_1 := { c_tilde := c_arr, z := { inner := v }, h := h1 }
        refine ⟨some sig, ?_, ?_, ?_⟩
        · have hdec : ml_dsa.Signature_1MlDsa65.decode enc = ok (some sig) := by
            unfold ml_dsa.Signature_1MlDsa65.decode
            apply bind_step hsplit
            apply bind_step (ha_clone_u8_ok c_arr)
            apply bind_step hv_ok
            apply bind_step (rfl : module_lattice.maybe_box.MaybeBox_9Vector_1BaseFieldUInt_23UInt_4UInt_5UTermB1B0B1.new v = ok { inner := v })
            apply bind_step hhint_ok
            apply bind_step (rfl : module_lattice.maybe_box.MaybeBox_9.Insts.CoreOpsDerefDeref.deref { inner := v } = ok v)
            apply bind_step hnorm_ok
            apply bind_step gamma1_minus_beta_val
            rw [ite_eq_right (show ¬ (norm ≥ 524092#u32) from hbad_norm)]
          have htry_res : ml_dsa.Signature_1.Insts.CoreConvertTryFromSharedSliceU8.try_from bytes =
              ok (core.result.Result.Ok sig) := by
            unfold ml_dsa.Signature_1.Insts.CoreConvertTryFromSharedSliceU8.try_from
            apply bind_step htry
            apply bind_step hdec; rfl
          unfold ml_dsa_65_sig_try_from
          apply bind_step htry_res; rfl
        · intro sig' hsig'
          injection hsig' with hseq; subst hseq
          refine ⟨arrayToBytes c_arr, toVcvioZ v, toVcvioHint h1, ?_, ?_, rfl⟩
          · rw [hsig_eval]; rfl
          · omega
        · constructor
          · intro h; cases h
          · intro hall
            have hle := hall (arrayToBytes c_arr) (toVcvioZ v) (toVcvioHint h1) (by rw [hsig_eval]; rfl)
            omega
  · have htry : ArrayU83309.Insts.CoreConvertTryFromSharedSliceU8.try_from bytes =
        ok (core.result.Result.Err ()) := by
      unfold ArrayU83309.Insts.CoreConvertTryFromSharedSliceU8.try_from
      rw [dite_eq_right hlen]
    have hsig_none : MLDSA.Concrete.sigDecode MLDSA.mldsa65 (sliceToByteArray bytes) = none := by
      rw [hsig_eq]; dsimp only
      have hne : (sliceToByteArray bytes).size ≠
          MLDSA.mldsa65.lambda / 4 + MLDSA.mldsa65.l * polyZPackedBytes MLDSA.mldsa65 +
            (MLDSA.mldsa65.omega + MLDSA.mldsa65.k) := by
        rw [sliceToByteArray_size, hclen, hzlen, hhlen]
        change bytes.val.length ≠ 3309 at hlen; omega
      rw [ite_eq_left hne]
    refine ⟨none, ?_, fun _ h => (by cases h),
      ⟨fun _ _ _ _ hs => (by rw [hsig_none] at hs; cases hs), fun _ => rfl⟩⟩
    have htry_err : ml_dsa.Signature_1.Insts.CoreConvertTryFromSharedSliceU8.try_from bytes =
        ok (core.result.Result.Err ()) := by
      unfold ml_dsa.Signature_1.Insts.CoreConvertTryFromSharedSliceU8.try_from
      apply bind_step htry
      apply bind_step (rfl : signature.error.Error.new = ok ()); rfl
    unfold ml_dsa_65_sig_try_from
    apply bind_step htry_err; rfl

/-- Explicit counterexample witnessing the specification difference between VCVio's `sigDecode`
    and Rust's `Signature::decode` / `try_from`:
    On the 3309-byte all-zero slice, `hintBitUnpack` succeeds (all cuts are 0, tail is all 0),
    and every `z` coefficient unpacks to `γ₁ - 0 = 524288 ≥ γ₁ - β = 524092`.
    VCVio's `sigDecode` returns `some` (leaving the norm check to `MLDSA.fipsVerify`),
    while Rust's `ml_dsa_65_sig_try_from` rejects it eagerly with `ok none`. -/
theorem ml_dsa_65_sig_decode_vs_vcvio_divergence :
    let zeros : Slice Std.U8 := Slice.from (List.replicate 3309 0#u8) (by rw [List.length_replicate]; scalar_tac)
    MLDSA.Concrete.sigDecode MLDSA.mldsa65 (sliceToByteArray zeros) ≠ none ∧
    ml_dsa_65_sig_try_from zeros = ok none := by
  intro zeros
  have hlen : zeros.val.length = (3309#usize).val := by
    change (Slice.from (List.replicate 3309 0#u8) _).val.length = 3309
    rw [Slice.from_val, List.length_replicate]
  obtain ⟨o, hok, _, hnone⟩ := ml_dsa_65_sig_try_from_refines_vcvio zeros
  have hsig_eq := VcvioEncodingBridge.sigDecode_eq MLDSA.mldsa65 (sliceToByteArray zeros)
  have hclen : MLDSA.mldsa65.lambda / 4 = 48 := rfl
  have hzlen : MLDSA.mldsa65.l * polyZPackedBytes MLDSA.mldsa65 = 3200 := by decide
  have hhlen : MLDSA.mldsa65.omega + MLDSA.mldsa65.k = 61 := rfl
  have hsz : (sliceToByteArray zeros).size = 3309 := by rw [sliceToByteArray_size, hlen]; rfl
  have hba : sliceToByteArray zeros = arrayToByteArray (Array.from zeros.val hlen) := by
    unfold sliceToByteArray arrayToByteArray; simp [Array.from_val]
  let h0arr : Array Std.U8 61#usize := Array.repeat 61#usize 0#u8
  have hh0_val : h0arr.val = List.replicate 61 0#u8 := by
    unfold h0arr Array.repeat; rw [Array.from_val]; rfl
  have hzeros_val : zeros.val = List.replicate 3309 0#u8 := Slice.from_val _ _
  have hhint_arr : sliceByteArray (arrayToByteArray (Array.from zeros.val hlen)) 3248 61 =
      arrayToByteArray h0arr := by
    change sliceByteArray (arrayToByteArray (Array.from zeros.val hlen)) 3248 (61#usize).val = _
    rw [sliceByteArray_arrayToByteArray (M := 61#usize) _ 3248 (by decide)]
    unfold arrayToByteArray; apply congrArg (fun l : List Std.U8 => ByteArray.mk (l.map u8ToByte).toArray)
    rw [Array.from_val, Array.from_val, hzeros_val, hh0_val]
    apply List.ext_getElem
    · simp only [List.length_take, List.length_drop, List.length_replicate]; change min 61 (3309 - 3248) = 61; omega
    · intro i hi1 hi2; simp only [List.getElem_take, List.getElem_drop, List.getElem_replicate]
  have hhint_some : MLDSA.Concrete.hintBitUnpack MLDSA.mldsa65
      (sliceByteArray (sliceToByteArray zeros) 3248 61) =
      some (expectedHint h0arr) := by
    rw [hba, hhint_arr, vcvio_hint_bit_unpack_spec]
    have hcut_zero : ∀ n, cutAt h0arr n = 0 := by
      intro n
      cases n with
      | zero => rfl
      | succ k =>
        dsimp only [cutAt]
        split_ifs
        · simp only [hh0_val, List.getElem_replicate]; rfl
        · rfl
    have hv : validHintBytes h0arr := by
      refine ⟨?_, ?_, ?_⟩
      · intro m hm; rw [hcut_zero m, hcut_zero (m + 1)]; omega
      · intro j hj _; simp only [hh0_val, List.getElem_replicate]; rfl
      · intro m hm j hj h1 h2; rw [hcut_zero (m + 1)] at h2; omega
    rw [@decide_eq_true _ (Classical.propDecidable _) hv]; rfl
  let zVec : RqVec MLDSA.mldsa65.l := Vector.ofFn fun i : Fin MLDSA.mldsa65.l =>
    MLDSA.Concrete.polyZUnpack MLDSA.mldsa65
      (sliceByteArray (sliceByteArray (sliceToByteArray zeros) 48 3200) (i.val * 640) 640)
  have hsig_some : MLDSA.Concrete.sigDecode MLDSA.mldsa65 (sliceToByteArray zeros) =
      some (byteArrayToVector (sliceToByteArray zeros) 0 48, zVec, expectedHint h0arr) := by
    rw [hsig_eq]; dsimp only
    have hne : ¬ ((sliceToByteArray zeros).size ≠
        MLDSA.mldsa65.lambda / 4 + MLDSA.mldsa65.l * polyZPackedBytes MLDSA.mldsa65 +
          (MLDSA.mldsa65.omega + MLDSA.mldsa65.k)) := by
      rw [hsz, hclen, hzlen, hhlen]; decide
    rw [ite_eq_right hne]
    have hhint_some' : MLDSA.Concrete.hintBitUnpack MLDSA.mldsa65
        (sliceByteArray (sliceToByteArray zeros)
          (MLDSA.mldsa65.lambda / 4 + MLDSA.mldsa65.l * polyZPackedBytes MLDSA.mldsa65)
          (MLDSA.mldsa65.omega + MLDSA.mldsa65.k)) =
        some (expectedHint h0arr) := by
      rw [hclen, hzlen, hhlen]; exact hhint_some
    rw [hhint_some']; rfl
  have hz00 : ((zVec.get ⟨0, by decide⟩).get ⟨0, by decide⟩) = (524288 : Coeff) := by
    change (MLDSA.Concrete.polyZUnpack MLDSA.mldsa65
      (sliceByteArray (sliceByteArray (sliceToByteArray zeros) 48 3200) 0 640)).get ⟨0, by decide⟩ = _
    unfold MLDSA.Concrete.polyZUnpack
    have hrw20 : rangeWidth (-(MLDSA.mldsa65.gamma1 : ℤ) + 1) MLDSA.mldsa65.gamma1 = 20 := by decide
    let z0arr : Array Std.U8 640#usize := Array.repeat 640#usize 0#u8
    have hz0_val : z0arr.val = List.replicate 640 0#u8 := by
      unfold z0arr Array.repeat; rw [Array.from_val]; rfl
    have hslice_eq : sliceByteArray (sliceByteArray (sliceToByteArray zeros) 48 3200) 0 640 =
        arrayToByteArray z0arr := by
      have h3200 : sliceByteArray (sliceToByteArray zeros) 48 3200 =
          arrayToByteArray (Array.repeat 3200#usize 0#u8) := by
        rw [hba]
        change sliceByteArray (arrayToByteArray (Array.from zeros.val hlen)) 48 (3200#usize).val = _
        rw [sliceByteArray_arrayToByteArray (M := 3200#usize) _ 48 (by decide)]
        unfold arrayToByteArray; apply congrArg (fun l : List Std.U8 => ByteArray.mk (l.map u8ToByte).toArray)
        have hrep3200 : (Array.repeat 3200#usize 0#u8).val = List.replicate 3200 0#u8 := by
          unfold Array.repeat; rw [Array.from_val]; rfl
        rw [Array.from_val, Array.from_val, hzeros_val, hrep3200]
        apply List.ext_getElem
        · simp only [List.length_take, List.length_drop, List.length_replicate]; change min 3200 (3309 - 48) = 3200; omega
        · intro i hi1 hi2; simp only [List.getElem_take, List.getElem_drop, List.getElem_replicate]
      rw [h3200]
      change sliceByteArray (arrayToByteArray (Array.repeat 3200#usize 0#u8)) 0 (640#usize).val = _
      rw [sliceByteArray_arrayToByteArray (M := 640#usize) _ 0 (by decide)]
      unfold arrayToByteArray; apply congrArg (fun l : List Std.U8 => ByteArray.mk (l.map u8ToByte).toArray)
      have hrep3200 : (Array.repeat 3200#usize 0#u8).val = List.replicate 3200 0#u8 := by
        unfold Array.repeat; rw [Array.from_val]; rfl
      rw [Array.from_val, hrep3200, hz0_val]
      apply List.ext_getElem
      · simp only [List.length_take, List.length_drop, List.length_replicate]; change min 640 (3200 - 0) = 640; omega
      · intro i hi1 hi2; simp only [List.getElem_take, List.getElem_drop, List.getElem_replicate]
    rw [hslice_eq]
    have hsz640 : (arrayToByteArray z0arr).size = 640 := arrayToByteArray_size _
    rw [bitUnpackPoly_get_exact _ _ _ ⟨0, by decide⟩ (by rw [hrw20, hsz640]; decide)]
    have hzero_list : (List.ofFn fun j : Fin (rangeWidth (-(MLDSA.mldsa65.gamma1 : ℤ) + 1) MLDSA.mldsa65.gamma1) =>
        byteBit (getByteD (arrayToByteArray z0arr)
          ((0 * rangeWidth (-(MLDSA.mldsa65.gamma1 : ℤ) + 1) MLDSA.mldsa65.gamma1 + j.val) / 8))
          ((0 * rangeWidth (-(MLDSA.mldsa65.gamma1 : ℤ) + 1) MLDSA.mldsa65.gamma1 + j.val) % 8)) =
        List.replicate 20 0 := by
      apply List.ext_getElem (by simp [hrw20])
      intro j hj1 hj2
      rw [List.getElem_ofFn, List.getElem_replicate]
      have hj20 : j < 20 := by simpa [hrw20] using hj1
      have hgb : getByteD (arrayToByteArray z0arr)
          ((0 * rangeWidth (-(MLDSA.mldsa65.gamma1 : ℤ) + 1) MLDSA.mldsa65.gamma1 + j) / 8) = 0 := by
        rw [getByteD_arrayToByteArray _ _ (by change (0 * rangeWidth _ _ + j) / 8 < 640; omega)]
        simp only [hz0_val, List.getElem_replicate, u8ToByte]; rfl
      rw [hgb]; unfold byteBit
      change (((0#8 >>> _) &&& 1#8).toNat) = 0; simp
    rw [hzero_list]
    have hof0 : Nat.ofDigits 2 (List.replicate 20 0) = 0 := by decide
    rw [hof0]
    change (((524288 : ℤ) - (0 : ℤ)) : Coeff) = (524288 : Coeff); simp
  have hnorm_ge : MLDSA.mldsa65.gamma1 - MLDSA.mldsa65.beta ≤ MLDSA.polyVecNorm zVec := by
    have h1 := MLDSA.natAbs_centeredRepr_le_polyVecNorm zVec ⟨0, by decide⟩ ⟨0, by decide⟩
    rw [hz00] at h1
    have h2 : (LatticeCrypto.centeredRepr (524288 : Coeff)).natAbs = 524288 := by
      have h := elemCenteredNorm_eq_natAbs_centeredRepr 524288#u32 (by decide)
      change elemCenteredNorm 524288#u32 = (LatticeCrypto.centeredRepr (524288 : Coeff)).natAbs at h
      rw [← h]; rfl
    rw [h2] at h1
    change 524092 ≤ MLDSA.polyVecNorm zVec; omega
  constructor
  · rw [hsig_some]; exact Option.some_ne_none _
  · have ho_none : o = none := hnone.mpr fun cTilde z h hs => by
      rw [hsig_some] at hs
      have hprod := Option.some.inj hs
      have hzeq : z = zVec := (congrArg (fun t => t.2.1) hprod).symm
      rw [hzeq]; exact hnorm_ge
    rw [ho_none] at hok; exact hok

end MlDsaExtracted.SigDecodeSpec
