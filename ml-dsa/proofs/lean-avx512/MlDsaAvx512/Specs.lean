/-
Formal lane-level correctness specifications for the Aeneas MIR-extracted AVX-512F kernels
from `ml-dsa/src/ntt/avx512.rs`:
- `ml_dsa_avx512_canonical_centered`
- `ml_dsa_avx512_canonical`
- `ml_dsa_avx512_reduce`
- `ml_dsa_avx512_pack_montgomery_halves`
- `ml_dsa_avx512_montgomery_reduce`
- `ml_dsa_avx512_mul_splat`
- `ml_dsa_avx512_butterfly_splat`
- `ml_dsa_avx512_inv_butterfly_splat`
-/
module
public import MlDsaExtractAvx512

@[expose] public section

namespace MlDsaAvx512

open Aeneas Aeneas.Std Result
open Aeneas.Std.CoreArch
open Aeneas.Std.CoreArch.Raw
open Aeneas.Std.CoreArch.core.core_arch.x86
open ml_dsa_extract_avx512

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.internalConstructors false

/-- ML-DSA field modulus Q = 8380417 as a 32-bit BitVec. -/
def Q32 : BitVec 32 := 8380417#32

/-- ML-DSA Montgomery inverse QINV = 58728449 = Q^{-1} mod 2^32. -/
def QINV32 : BitVec 32 := 58728449#32

/-- Single-lane 32-bit Shoup multiplication (matches `MldsaAvx512X86.shoupMul` in Janus x86-64 ELF proof). -/
def shoupMulLane (x z zbar : BitVec 32) : BitVec 32 :=
  let qhat : BitVec 32 := ((x.signExtend 64 * zbar.signExtend 64) >>> 32).truncate 32
  x * z - qhat * Q32

/-- Single-lane 64→32 signed Montgomery reduction `hi32(v - sext64(lo32(v) * QINV) * Q)`. -/
def montgomeryReduceLane (v : BitVec 64) : BitVec 32 :=
  let m : BitVec 32 := v.truncate 32 * QINV32
  let t : BitVec 64 := m.signExtend 64 * Q32.signExtend 64
  ((v - t) >>> 32).truncate 32

/-! ## Helper lemmas on `getLane` and `CoreArch.Raw.X86` -/

private theorem getLane32_packLanes (f : Nat → BitVec 32) {i : Nat} (hi : i < 16) :
    getLane (packLanes 512 32 16 f) 32 i = f i :=
  getLane_packLanes f i hi (by omega)

private theorem getLane64_packLanes (f : Nat → BitVec 64) {k : Nat} (hk : k < 8) :
    getLane (packLanes 512 64 8 f) 64 k = f k :=
  getLane_packLanes f k hk (by omega)

private theorem getLane32_setzero {i : Nat} (hi : i < 16) :
    getLane X86.mm512_setzero_si512 32 i = 0#32 := by
  ext j hj; simp [X86.mm512_setzero_si512, getLane]

private theorem getLane32_set1 (c : BitVec 32) {i : Nat} (hi : i < 16) :
    getLane (X86.mm512_set1_epi32 c) 32 i = c := by
  unfold X86.mm512_set1_epi32; exact getLane32_packLanes _ hi

private theorem getLane64_set1 (c : BitVec 64) {k : Nat} (hk : k < 8) :
    getLane (X86.mm512_set1_epi64 c) 64 k = c := by
  unfold X86.mm512_set1_epi64; exact getLane64_packLanes _ hk

private theorem getLane32_of_getLane64_even (v : BitVec 512) {k : Nat} (hk : k < 8) :
    getLane v 32 (2 * k) = (getLane v 64 k).truncate 32 := by
  ext j hj
  simp [getLane, BitVec.getLsbD_extractLsb', hj, show j < 64 by omega,
        show 2 * k * 32 + j = k * 64 + j by omega]

private theorem getLane32_of_getLane64_odd (v : BitVec 512) {k : Nat} (hk : k < 8) :
    getLane v 32 (2 * k + 1) = ((getLane v 64 k) >>> 32).truncate 32 := by
  ext j hj
  simp [getLane, BitVec.getLsbD_extractLsb', hj, show 32 + j < 64 by omega,
        show (2 * k + 1) * 32 + j = k * 64 + (32 + j) by omega]

private theorem getLsbD_ternarylogic_F8 (a b c : BitVec 512) (pos : Nat) (hpos : pos < 512) :
    (X86.ternarylogic 0xF8#8 a b c).getLsbD pos =
      (a.getLsbD pos || (b.getLsbD pos && c.getLsbD pos)) := by
  unfold X86.ternarylogic
  have hzero : BitVec.getLsbD (0 : BitVec 512) pos = false := by simp
  simp only [show (0xF8#8).getLsbD 0 = false by decide,
    show (0xF8#8).getLsbD 1 = false by decide,
    show (0xF8#8).getLsbD 2 = false by decide,
    show (0xF8#8).getLsbD 3 = true by decide,
    show (0xF8#8).getLsbD 4 = true by decide,
    show (0xF8#8).getLsbD 5 = true by decide,
    show (0xF8#8).getLsbD 6 = true by decide,
    show (0xF8#8).getLsbD 7 = true by decide,
    Bool.false_eq_true, ↓reduceIte,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
    BitVec.getLsbD_allOnes, hzero, hpos, decide_true]
  cases a.getLsbD pos <;> cases b.getLsbD pos <;> cases c.getLsbD pos <;> rfl

private theorem hi32mask_lo : ∀ k < 32, (0xFFFFFFFF00000000#64).getLsbD k = false := by decide
private theorem hi32mask_hi : ∀ k < 32, (0xFFFFFFFF00000000#64).getLsbD (32 + k) = true := by decide

private theorem getLane32_pack_halves (ev od : BitVec 512) {i : Nat} (hi : i < 16) :
    getLane
      (X86.mm512_ternarylogic_epi32 0xF8#8
        (X86.mm512_srli_epi64 32 ev) od (X86.mm512_set1_epi64 0xFFFFFFFF00000000#64)) 32 i =
      if i % 2 = 0 then ((getLane ev 64 (i / 2)) >>> 32).truncate 32
      else ((getLane od 64 (i / 2)) >>> 32).truncate 32 := by
  have hk : i / 2 < 8 := by omega
  ext j hj
  have hbit : i * 32 + j < 512 := by omega
  change (BitVec.extractLsb' (i * 32) 32 (X86.ternarylogic 0xF8#8 (X86.mm512_srli_epi64 32 ev) od (X86.mm512_set1_epi64 0xFFFFFFFF00000000#64))).getLsbD j =
    (if i % 2 = 0 then ((getLane ev 64 (i / 2)) >>> 32).truncate 32 else ((getLane od 64 (i / 2)) >>> 32).truncate 32).getLsbD j
  rw [BitVec.getLsbD_extractLsb', show decide (j < 32) = true from decide_eq_true hj, Bool.true_and,
      getLsbD_ternarylogic_F8 _ _ _ (i * 32 + j) hbit]
  have hlt32 : 32 + j < 64 := by omega
  have hcomm : j + 32 = 32 + j := by omega
  have hev_bit : (X86.mm512_srli_epi64 32 ev).getLsbD (i * 32 + j) =
      if i % 2 = 0 then ev.getLsbD ((i / 2) * 64 + (32 + j)) else false := by
    unfold X86.mm512_srli_epi64
    simp only [show ¬(32 ≥ 64) by decide, ↓reduceIte]
    have h1 := congrArg (fun bv : BitVec 64 => bv.getLsbD ((i * 32 + j) % 64))
      (getLane64_packLanes (fun k => getLane ev 64 k >>> 32) hk)
    simp only [getLane, BitVec.getLsbD_extractLsb', show (i * 32 + j) % 64 < 64 by omega,
      decide_true, Bool.true_and] at h1
    have hpos : (i / 2) * 64 + (i * 32 + j) % 64 = i * 32 + j := by omega
    rw [hpos] at h1
    change (packLanes 512 64 8 fun k => BitVec.extractLsb' (k * 64) 64 ev >>> 32).getLsbD (i * 32 + j) = _
    rw [h1]
    by_cases hmod : i % 2 = 0
    · have hm : (i * 32 + j) % 64 = j := by omega
      simp only [hmod, ↓reduceIte, hm, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
        hcomm, hlt32, decide_true, Bool.true_and]
    · have hm : (i * 32 + j) % 64 = 32 + j := by omega
      have hge : ¬(32 + (32 + j) < 64) := by omega
      simp only [hmod, ↓reduceIte, hm, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_extractLsb',
        hge, decide_false, Bool.false_and]
  have hmask_bit : (X86.mm512_set1_epi64 0xFFFFFFFF00000000#64).getLsbD (i * 32 + j) =
      decide (i % 2 = 1) := by
    have h1 := congrArg (fun bv : BitVec 64 => bv.getLsbD ((i * 32 + j) % 64))
      (getLane64_set1 0xFFFFFFFF00000000#64 hk)
    simp only [getLane, BitVec.getLsbD_extractLsb', show (i * 32 + j) % 64 < 64 by omega,
      decide_true, Bool.true_and] at h1
    have hpos : (i / 2) * 64 + (i * 32 + j) % 64 = i * 32 + j := by omega
    rw [hpos] at h1
    rw [h1]
    by_cases hmod : i % 2 = 0
    · have hm : (i * 32 + j) % 64 = j := by omega
      rw [hm, hi32mask_lo j hj]; simp [show ¬(i % 2 = 1) by omega]
    · have hm : (i * 32 + j) % 64 = 32 + j := by omega
      rw [hm, hi32mask_hi j hj]; simp [show i % 2 = 1 by omega]
  rw [hev_bit, hmask_bit]
  by_cases hmod : i % 2 = 0
  · simp only [hmod, ↓reduceIte, show decide (0 = 1) = false by decide, Bool.and_false, Bool.or_false,
      getLane, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_extractLsb', hj, hcomm, hlt32, decide_true, Bool.true_and]
  · have hpos : (i / 2) * 64 + (32 + j) = i * 32 + j := by omega
    have hmod1 : i % 2 = 1 := by omega
    simp only [hmod, hmod1, show ¬(1 = 0) by decide, ↓reduceIte, decide_true, Bool.and_true, Bool.false_or,
      getLane, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_extractLsb', hj, hcomm, hlt32, hpos, decide_true, Bool.true_and]

/-! ## Exact values of extracted constants -/

private theorem montgomery_step (inv : U64) (cnt cnt' : I32) (hcnt : cnt < 5#i32) (hnext : cnt'.val = cnt.val + 1) :
    module_lattice.montgomery.ParamsI32U32I64.new_loop.body 8380417#u64 inv cnt
      ⦃ r => r = .cont (core.num.U64.wrapping_mul inv (core.num.U64.wrapping_sub 2#u64 (core.num.U64.wrapping_mul 8380417#u64 inv)), cnt') ⦄ := by
  unfold module_lattice.montgomery.ParamsI32U32I64.new_loop.body
  simp only [hcnt, ↓reduceIte]
  step*
  subst_vars
  congr 2
  scalar_tac

@[step]
theorem montgomery_new_loop_8380417 :
    module_lattice.montgomery.ParamsI32U32I64.new_loop 8380417#u64 8380417#u64 0#i32
      ⦃ r => r = 1732267787797143553#u64 ⦄ := by
  unfold module_lattice.montgomery.ParamsI32U32I64.new_loop
  have step1 : ∀ (inv : U64) (cnt : I32) (inv' : U64) (cnt' : I32),
      cnt < 5#i32 →
      inv' = core.num.U64.wrapping_mul inv (core.num.U64.wrapping_sub 2#u64 (core.num.U64.wrapping_mul 8380417#u64 inv)) →
      cnt'.val = cnt.val + 1 →
      loop (fun x => module_lattice.montgomery.ParamsI32U32I64.new_loop.body 8380417#u64 x.1 x.2) (inv', cnt') ⦃ r => r = 1732267787797143553#u64 ⦄ →
      loop (fun x => module_lattice.montgomery.ParamsI32U32I64.new_loop.body 8380417#u64 x.1 x.2) (inv, cnt) ⦃ r => r = 1732267787797143553#u64 ⦄ := by
    intro inv cnt inv' cnt' hlt hinv hcnt hrest
    unfold loop
    apply WP.spec_bind (montgomery_step inv cnt cnt' hlt hcnt)
    intro r hr; rw [hr, ← hinv]; exact hrest
  apply step1 8380417#u64 0#i32 _ 1#i32 (by decide) rfl (by decide)
  apply step1 _ 1#i32 _ 2#i32 (by decide) rfl (by decide)
  apply step1 _ 2#i32 _ 3#i32 (by decide) rfl (by decide)
  apply step1 _ 3#i32 _ 4#i32 (by decide) rfl (by decide)
  apply step1 _ 4#i32 1732267787797143553#u64 5#i32 (by decide) (by decide) (by decide)
  unfold loop module_lattice.montgomery.ParamsI32U32I64.new_loop.body
  simp only [show ¬(5#i32 < 5#i32) by decide, ↓reduceIte]
  step*

@[step]
theorem avx512_Q_spec : ml_dsa.ntt.kernel.avx512.Q ⦃ r => r = 8380417#i32 ⦄ := by
  unfold ml_dsa.ntt.kernel.avx512.Q
    ml_dsa.algebra.BaseField.Insts.Module_latticeMontgomeryMontgomeryFieldI32U32U64U128ParseIntErrorParseIntErrorParseIntErrorI64.MONTGOMERY
    ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraFieldU32U64U128ParseIntErrorParseIntErrorParseIntError.Q
    module_lattice.montgomery.ParamsI32U32I64.new
    module_lattice.montgomery.ParamsI32U32I64.q
    module_lattice.montgomery.centered
  step as ⟨ q_u64, hq ⟩
  have hq_val : q_u64 = 8380417#u64 := by rw [hq]; decide
  subst hq_val
  step*
  · subst_vars; decide
  · split <;> step*

/-! ## Headline Theorems on Live Aeneas-Extracted AVX-512F MIR Kernels -/

/-- 1. `canonical_centered`: maps each 32-bit signed lane `a[i]` to `a[i] + Q` if negative, else `a[i]`. -/
@[step]
theorem canonical_centered_lane_spec (a : __m512i)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa_avx512_canonical_centered a ⦃ r =>
      ∀ i < 16, getLane r.bits 32 i =
        if BitVec.slt (getLane a.bits 32 i) 0#32
        then getLane a.bits 32 i + Q32
        else getLane a.bits 32 i ⦄ := by
  unfold ml_dsa_avx512_canonical_centered ml_dsa.proof_harness.avx512_canonical_centered
    ml_dsa.ntt.kernel.avx512.canonical_centered
  simp only [avx512f._mm512_setzero_si512, avx512f._mm512_cmplt_epi32_mask,
    avx512f._mm512_set1_epi32, avx512f._mm512_mask_add_epi32,
    avx512f.need512f, TargetFeature.require, TargetFeature.hasAllNames, List.all_cons, List.all_nil,
    Bool.and_true, hfeat, ↓reduceIte]
  step*
  subst_vars
  intro i hi
  unfold X86.mm512_mask_add_epi32 X86.mm512_cmplt_epi32_mask
  rw [getLane32_packLanes _ hi, X86.getLsbD_packMask16 _ i hi,
      getLane32_setzero hi, getLane32_set1 _ hi]
  rfl

/-- 2. `canonical`: maps each lane `a[i]` in `(-Q, 2Q)` to its canonical representative in `[0, Q)`. -/
theorem canonical_lane_spec (a : __m512i)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa_avx512_canonical a ⦃ r =>
      ∀ i < 16,
        let nonneg := if BitVec.slt (getLane a.bits 32 i) 0#32
                      then getLane a.bits 32 i + Q32 else getLane a.bits 32 i
        getLane r.bits 32 i =
          if BitVec.ult 8380416#32 nonneg then nonneg - Q32 else nonneg ⦄ := by
  have hcc : ml_dsa.ntt.kernel.avx512.canonical_centered a ⦃ r0 =>
      ∀ i < 16, getLane r0.bits 32 i =
        if BitVec.slt (getLane a.bits 32 i) 0#32
        then getLane a.bits 32 i + Q32
        else getLane a.bits 32 i ⦄ := by
    have h := canonical_centered_lane_spec a hfeat
    unfold ml_dsa_avx512_canonical_centered ml_dsa.proof_harness.avx512_canonical_centered at h
    simpa [massert, hfeat] using h
  unfold ml_dsa_avx512_canonical ml_dsa.proof_harness.avx512_canonical ml_dsa.ntt.kernel.avx512.canonical
  simp only [avx512f._mm512_set1_epi32, avx512f._mm512_cmplt_epu32_mask, avx512f._mm512_mask_sub_epi32,
    avx512f.need512f, TargetFeature.require, TargetFeature.hasAllNames, List.all_cons, List.all_nil,
    Bool.and_true, hfeat, ↓reduceIte]
  step*
  subst ‹_ = 8380417#i32›
  have hsub : i1 = 8380416#i32 := by scalar_tac
  subst hsub
  intro i hi
  unfold X86.mm512_mask_sub_epi32 X86.mm512_cmplt_epu32_mask
  rw [getLane32_packLanes _ hi, X86.getLsbD_packMask16 _ i hi,
      getLane32_set1 _ hi, getLane32_set1 _ hi, nonneg_post i hi]
  rfl

/-- 3. `reduce`: 16-lane Barrett-like reduction `a[i] - ((a[i] + 2^22) >>a 23) * Q`. -/
theorem reduce_lane_spec (a : __m512i)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa_avx512_reduce a ⦃ r =>
      ∀ i < 16, getLane r.bits 32 i =
        getLane a.bits 32 i - BitVec.sshiftRight (getLane a.bits 32 i + 4194304#32) 23 * Q32 ⦄ := by
  unfold ml_dsa_avx512_reduce ml_dsa.proof_harness.avx512_reduce ml_dsa.ntt.kernel.avx512.reduce
  simp only [avx512f._mm512_set1_epi32, avx512f._mm512_add_epi32, avx512f._mm512_srai_epi32,
    avx512f._mm512_mullo_epi32, avx512f._mm512_sub_epi32,
    avx512f.need512f, TargetFeature.require, TargetFeature.hasAllNames, List.all_cons, List.all_nil,
    Bool.and_true, hfeat, ↓reduceIte]
  step*
  subst ‹_ = 8380417#i32›
  have hshl_eq : i.bv = 4194304#32 := i_post1.trans (by decide)
  intro k hk
  unfold X86.mm512_sub_epi32 X86.mm512_mullo_epi32 X86.mm512_srai_epi32 X86.mm512_add_epi32
  rw [getLane32_packLanes _ hk, getLane32_packLanes _ hk, getLane32_packLanes _ hk,
      getLane32_packLanes _ hk, getLane32_set1 _ hk, getLane32_set1 _ hk, hshl_eq]
  rfl

/-- 4. `pack_montgomery_halves`: interleaves high 32 bits of 8 even and 8 odd 64-bit lanes. -/
theorem pack_montgomery_halves_lane_spec (even_diff odd_diff : __m512i)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa_avx512_pack_montgomery_halves even_diff odd_diff ⦃ r =>
      ∀ i < 16, getLane r.bits 32 i =
        if i % 2 = 0 then ((getLane even_diff.bits 64 (i / 2)) >>> 32).truncate 32
        else ((getLane odd_diff.bits 64 (i / 2)) >>> 32).truncate 32 ⦄ := by
  unfold ml_dsa_avx512_pack_montgomery_halves ml_dsa.proof_harness.avx512_pack_montgomery_halves
    ml_dsa.ntt.kernel.avx512.pack_montgomery_halves
  simp only [avx512f._mm512_srli_epi64, avx512f._mm512_set1_epi64, avx512f._mm512_ternarylogic_epi32,
    avx512f.need512f, TargetFeature.require, TargetFeature.hasAllNames, List.all_cons, List.all_nil,
    Bool.and_true, hfeat, ↓reduceIte]
  step*
  subst_vars
  intro k hk
  rw [show I64.bv (UScalar.hcast .I64 18446744069414584320#u64) = 0xFFFFFFFF00000000#64 by decide,
      show BitVec.extractLsb' 0 8 (I32.bv 248#i32) = 0xF8#8 by decide,
      show (U32.bv 32#u32).toNat = 32 by decide]
  exact getLane32_pack_halves even_diff.bits odd_diff.bits hk

/-- 5. `montgomery_reduce`: exact 16-lane signed Montgomery reduction of 8 even + 8 odd 64-bit products. -/
theorem montgomery_reduce_lane_spec (even odd : __m512i)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa_avx512_montgomery_reduce even odd ⦃ r =>
      ∀ i < 16, getLane r.bits 32 i =
        if i % 2 = 0 then montgomeryReduceLane (getLane even.bits 64 (i / 2))
        else montgomeryReduceLane (getLane odd.bits 64 (i / 2)) ⦄ := by
  unfold ml_dsa_avx512_montgomery_reduce ml_dsa.proof_harness.avx512_montgomery_reduce
    ml_dsa.ntt.kernel.avx512.montgomery_reduce ml_dsa.ntt.kernel.avx512.pack_montgomery_halves
  simp only [ml_dsa.ntt.kernel.avx512.QINV,
    avx512f._mm512_set1_epi32, avx512f._mm512_mullo_epi32, avx512f._mm512_mul_epi32,
    avx512f._mm512_sub_epi64, avx512f._mm512_srli_epi64, avx512f._mm512_set1_epi64,
    avx512f._mm512_ternarylogic_epi32, avx512f.need512f, TargetFeature.require,
    TargetFeature.hasAllNames, List.all_cons, List.all_nil, Bool.and_true, hfeat, ↓reduceIte]
  step*
  subst_vars
  intro k hk
  have hk2 : k / 2 < 8 := by omega
  rw [show I64.bv (UScalar.hcast .I64 18446744069414584320#u64) = 0xFFFFFFFF00000000#64 by decide,
      show BitVec.extractLsb' 0 8 (I32.bv 248#i32) = 0xF8#8 by decide,
      show (U32.bv 32#u32).toNat = 32 by decide]
  rw [getLane32_pack_halves _ _ hk]
  unfold X86.mm512_sub_epi64 X86.mm512_mul_epi32 X86.mm512_mullo_epi32 montgomeryReduceLane
  split
  · rw [getLane64_packLanes _ hk2, getLane64_packLanes _ hk2,
        getLane32_packLanes _ (by omega : 2 * (k / 2) < 16),
        getLane32_set1 _ (by omega : 2 * (k / 2) < 16),
        getLane32_set1 _ (by omega : 2 * (k / 2) < 16),
        getLane32_of_getLane64_even even.bits hk2]
    rfl
  · rw [getLane64_packLanes _ hk2, getLane64_packLanes _ hk2,
        getLane32_packLanes _ (by omega : 2 * (k / 2) < 16),
        getLane32_set1 _ (by omega : 2 * (k / 2) < 16),
        getLane32_set1 _ (by omega : 2 * (k / 2) < 16),
        getLane32_of_getLane64_even odd.bits hk2]
    rfl

/-- 6. `mul_splat`: exact 16-lane Shoup multiplication matching Janus x86-64 ELF `shoupMul`. -/
theorem mul_splat_lane_spec (x : __m512i) (z z_bar : I32)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa_avx512_mul_splat x z z_bar ⦃ r =>
      ∀ i < 16, getLane r.bits 32 i = shoupMulLane (getLane x.bits 32 i) z.bv z_bar.bv ⦄ := by
  unfold ml_dsa_avx512_mul_splat ml_dsa.proof_harness.avx512_mul_splat
    ml_dsa.ntt.kernel.avx512.mul_splat ml_dsa.ntt.kernel.avx512.pack_montgomery_halves
  simp only [avx512f._mm512_set1_epi32, avx512f._mm512_srli_epi64, avx512f._mm512_mul_epi32,
    avx512f._mm512_set1_epi64, avx512f._mm512_ternarylogic_epi32, avx512f._mm512_mullo_epi32,
    avx512f._mm512_sub_epi32, avx512f.need512f, TargetFeature.require,
    TargetFeature.hasAllNames, List.all_cons, List.all_nil, Bool.and_true, hfeat, ↓reduceIte]
  step*
  subst_vars
  intro k hk
  have hk2 : k / 2 < 8 := by omega
  rw [show I64.bv (UScalar.hcast .I64 18446744069414584320#u64) = 0xFFFFFFFF00000000#64 by decide,
      show BitVec.extractLsb' 0 8 (I32.bv 248#i32) = 0xF8#8 by decide,
      show (U32.bv 32#u32).toNat = 32 by decide]
  unfold X86.mm512_sub_epi32 X86.mm512_mullo_epi32 shoupMulLane
  rw [getLane32_packLanes _ hk, getLane32_packLanes _ hk, getLane32_packLanes _ hk,
      getLane32_set1 _ hk, getLane32_set1 _ hk, getLane32_pack_halves _ _ hk]
  unfold X86.mm512_mul_epi32 X86.mm512_srli_epi64
  simp only [show ¬(32 ≥ 64) by decide, ↓reduceIte]
  by_cases hmod : k % 2 = 0
  · simp only [hmod, ↓reduceIte]
    rw [getLane64_packLanes _ hk2, getLane32_set1 _ (by omega : 2 * (k / 2) < 16),
        show 2 * (k / 2) = k by omega]
    rfl
  · simp only [hmod, ↓reduceIte]
    rw [getLane64_packLanes _ hk2, getLane32_set1 _ (by omega : 2 * (k / 2) < 16),
        getLane32_of_getLane64_even _ hk2, getLane64_packLanes _ hk2,
        ← getLane32_of_getLane64_odd x.bits hk2, show 2 * (k / 2) + 1 = k by omega]
    rfl

private theorem mul_splat_inner_spec (x : __m512i) (z z_bar : I32)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.mul_splat x z z_bar ⦃ r =>
      ∀ i < 16, getLane r.bits 32 i = shoupMulLane (getLane x.bits 32 i) z.bv z_bar.bv ⦄ := by
  have h := mul_splat_lane_spec x z z_bar hfeat
  unfold ml_dsa_avx512_mul_splat ml_dsa.proof_harness.avx512_mul_splat at h
  simpa [massert, hfeat] using h

/-- 7. `butterfly_splat`: exact 16-lane Cooley-Tukey Shoup butterfly `(a + t, a - t)`. -/
theorem butterfly_splat_lane_spec (a b : __m512i) (z z_bar : I32)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa_avx512_butterfly_splat a b z z_bar ⦃ res =>
      ∀ i < 16,
        let t := shoupMulLane (getLane b.bits 32 i) z.bv z_bar.bv
        getLane res.1.bits 32 i = getLane a.bits 32 i + t ∧
        getLane res.2.bits 32 i = getLane a.bits 32 i - t ⦄ := by
  have hmul := mul_splat_inner_spec b z z_bar hfeat
  unfold ml_dsa_avx512_butterfly_splat ml_dsa.proof_harness.avx512_butterfly_splat
    ml_dsa.ntt.kernel.avx512.butterfly_splat
  simp only [avx512f._mm512_add_epi32, avx512f._mm512_sub_epi32,
    avx512f.need512f, TargetFeature.require, TargetFeature.hasAllNames, List.all_cons, List.all_nil,
    Bool.and_true, hfeat, ↓reduceIte]
  step*
  intro k hk
  unfold X86.mm512_add_epi32 X86.mm512_sub_epi32
  rw [getLane32_packLanes _ hk, getLane32_packLanes _ hk, t_post k hk]
  exact ⟨rfl, rfl⟩

/-- 8. `inv_butterfly_splat`: exact 16-lane Gentleman-Sande Shoup butterfly `(a + b, shoupMul(a - b))`. -/
theorem inv_butterfly_splat_lane_spec (a b : __m512i) (z z_bar : I32)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa_avx512_inv_butterfly_splat a b z z_bar ⦃ res =>
      ∀ i < 16,
        getLane res.1.bits 32 i = getLane a.bits 32 i + getLane b.bits 32 i ∧
        getLane res.2.bits 32 i = shoupMulLane (getLane a.bits 32 i - getLane b.bits 32 i) z.bv z_bar.bv ⦄ := by
  unfold ml_dsa_avx512_inv_butterfly_splat ml_dsa.proof_harness.avx512_inv_butterfly_splat
    ml_dsa.ntt.kernel.avx512.inv_butterfly_splat
  simp only [avx512f._mm512_add_epi32, avx512f._mm512_sub_epi32,
    avx512f.need512f, TargetFeature.require, TargetFeature.hasAllNames, List.all_cons, List.all_nil,
    Bool.and_true, hfeat, ↓reduceIte]
  have hmul := mul_splat_inner_spec ⟨X86.mm512_sub_epi32 a.bits b.bits⟩ z z_bar hfeat
  step*
  intro k hk
  constructor
  · unfold X86.mm512_add_epi32; rw [getLane32_packLanes _ hk]
  · rw [mi2_post k hk]; unfold X86.mm512_sub_epi32; rw [getLane32_packLanes _ hk]

end MlDsaAvx512
