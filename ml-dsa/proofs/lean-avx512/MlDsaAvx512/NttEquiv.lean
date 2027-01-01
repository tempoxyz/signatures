/-
Live Aeneas-extracted MIR equivalence proofs for the full 256-coefficient AVX-512F
ML-DSA forward and inverse NTT (`ml-dsa/src/ntt/avx512.rs`):
  1. `fwd_short_pair_equiv_scalar`: layers 4, 5, 6, 7 + sequential unshuffle on 32 coeffs.
  2. `inv_short_pair_equiv_scalar`: layers 7, 6, 5, 4 + sequential unshuffle on 32 coeffs.
  3. `avx512_ntt_256_equiv_scalar`: full 8-layer 256-coeff forward AVX-512F NTT + canonical
     reduction equals the 8-layer scalar Cooley-Tukey Shoup NTT + canonical reduction.
  4. `avx512_ntt_inverse_256_equiv_scalar`: full 8-layer 256-coeff inverse AVX-512F NTT +
     folded scaling + canonical reduction equals the 8-layer scalar Gentleman-Sande Shoup
     inverse NTT + folded scaling + canonical reduction.
-/
module
public import MlDsaAvx512.Specs
public import MlDsaAvx512.ParallelSamplingEquiv

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.Result Aeneas.Std.CoreArch Aeneas.Std.CoreArch.Raw
open Aeneas.Std.CoreArch.core.core_arch.x86
open ml_dsa_extract_avx512

namespace MlDsaAvx512

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.internalConstructors false

/-! ## 32-bit lane lemmas for AVX-512F shuffles and unpacks -/

private theorem getLane32_packLanes (f : Nat → BitVec 32) {i : Nat} (hi : i < 16) :
    getLane (packLanes 512 32 16 f) 32 i = f i :=
  getLane_packLanes f i hi (by omega)

private theorem getLane64_packLanes' (f : Nat → BitVec 64) {k : Nat} (hk : k < 8) :
    getLane (packLanes 512 64 8 f) 64 k = f k :=
  getLane_packLanes f k hk (by omega)

private theorem getLane32_set1 (c : BitVec 32) {i : Nat} (hi : i < 16) :
    getLane (X86.mm512_set1_epi32 c) 32 i = c := by
  unfold X86.mm512_set1_epi32; exact getLane32_packLanes _ hi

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

private theorem getLane32_getLane64 (x : BitVec 512) (q : Nat) (k : Nat) (hk : k < 2) :
    getLane (getLane x 64 q) 32 k = getLane x 32 (2 * q + k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLane, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  have hlt : k * 32 + i < 64 := by omega
  simp only [hlt, decide_true, Bool.true_and]
  congr 1; omega

theorem getLane32_unpacklo_epi32 (a b : BitVec 512) {i : Nat} (hi : i < 16) :
    getLane (X86.mm512_unpacklo_epi32 a b) 32 i =
      let lane := i / 4
      match i % 4 with
      | 0 => getLane a 32 (4 * lane)
      | 1 => getLane b 32 (4 * lane)
      | 2 => getLane a 32 (4 * lane + 1)
      | _ => getLane b 32 (4 * lane + 1) := by
  have hi4 : i = 4 * (i / 4) + i % 4 := by omega
  rw [hi4, ← getLane32_getLane128 _ (i / 4) (i % 4) (by omega)]
  unfold X86.mm512_unpacklo_epi32
  rw [getLane128_packLanes _ (by omega), getLane32_ofU32x4 _ _ _ _ (by omega)]
  clear hi4
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
               i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [getLane32_getLane128]

theorem getLane32_unpackhi_epi32 (a b : BitVec 512) {i : Nat} (hi : i < 16) :
    getLane (X86.mm512_unpackhi_epi32 a b) 32 i =
      let lane := i / 4
      match i % 4 with
      | 0 => getLane a 32 (4 * lane + 2)
      | 1 => getLane b 32 (4 * lane + 2)
      | 2 => getLane a 32 (4 * lane + 3)
      | _ => getLane b 32 (4 * lane + 3) := by
  have hi4 : i = 4 * (i / 4) + i % 4 := by omega
  rw [hi4, ← getLane32_getLane128 _ (i / 4) (i % 4) (by omega)]
  unfold X86.mm512_unpackhi_epi32
  rw [getLane128_packLanes _ (by omega), getLane32_ofU32x4 _ _ _ _ (by omega)]
  clear hi4
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
               i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [getLane32_getLane128]

theorem getLane32_unpacklo_epi64 (a b : BitVec 512) {i : Nat} (hi : i < 16) :
    getLane (X86.mm512_unpacklo_epi64 a b) 32 i =
      let q := i / 2
      if q % 2 = 0 then getLane a 32 (4 * (q / 2) + i % 2)
      else getLane b 32 (4 * (q / 2) + i % 2) := by
  have hi2 : i = 2 * (i / 2) + i % 2 := by omega
  rw [hi2, ← getLane32_getLane64 _ (i / 2) (i % 2) (by omega),
      getLane64_unpacklo_epi64 a b (by omega)]
  simp only [show (2 * (i / 2) + i % 2) / 2 = i / 2 by omega,
             show (2 * (i / 2) + i % 2) % 2 = i % 2 by omega]
  split <;> rw [getLane32_getLane64 _ _ _ (by omega)] <;> congr 1 <;> omega

theorem getLane32_unpackhi_epi64 (a b : BitVec 512) {i : Nat} (hi : i < 16) :
    getLane (X86.mm512_unpackhi_epi64 a b) 32 i =
      let q := i / 2
      if q % 2 = 0 then getLane a 32 (4 * (q / 2) + 2 + i % 2)
      else getLane b 32 (4 * (q / 2) + 2 + i % 2) := by
  have hi2 : i = 2 * (i / 2) + i % 2 := by omega
  rw [hi2, ← getLane32_getLane64 _ (i / 2) (i % 2) (by omega),
      getLane64_unpackhi_epi64 a b (by omega)]
  simp only [show (2 * (i / 2) + i % 2) / 2 = i / 2 by omega,
             show (2 * (i / 2) + i % 2) % 2 = i % 2 by omega]
  split <;> rw [getLane32_getLane64 _ _ _ (by omega)] <;> congr 1 <;> omega

theorem getLane32_shuffle_i32x4 (imm : Nat) (a b : BitVec 512) {i : Nat} (hi : i < 16) :
    getLane (X86.mm512_shuffle_i32x4 imm a b) 32 i =
      let j := i / 4
      let sel := (imm / (4 ^ j)) % 4
      if j < 2 then getLane a 32 (4 * sel + i % 4) else getLane b 32 (4 * sel + i % 4) := by
  have hi4 : i = 4 * (i / 4) + i % 4 := by omega
  rw [hi4, ← getLane32_getLane128 _ (i / 4) (i % 4) (by omega)]
  unfold X86.mm512_shuffle_i32x4
  rw [getLane128_packLanes _ (by omega)]
  simp only [show (4 * (i / 4) + i % 4) / 4 = i / 4 by omega,
             show (4 * (i / 4) + i % 4) % 4 = i % 4 by omega]
  split <;> rw [getLane32_getLane128 _ _ _ (by omega)]

theorem getLane32_shuffle_ps (imm : Nat) (a b : BitVec 512) {i : Nat} (hi : i < 16) :
    getLane (X86.mm512_shuffle_ps imm a b) 32 i =
      let lane := i / 4
      let k := i % 4
      let sel := (imm / (4 ^ k)) % 4
      if k < 2 then getLane a 32 (4 * lane + sel) else getLane b 32 (4 * lane + sel) := by
  have hi4 : i = 4 * (i / 4) + i % 4 := by omega
  rw [hi4, ← getLane32_getLane128 _ (i / 4) (i % 4) (by omega)]
  unfold X86.mm512_shuffle_ps
  rw [getLane128_packLanes _ (by omega), getLane_packLanes _ (i % 4) (by omega) (by omega)]
  simp only [show (4 * (i / 4) + i % 4) / 4 = i / 4 by omega,
             show (4 * (i / 4) + i % 4) % 4 = i % 4 by omega]
  split <;> rw [getLane32_getLane128 _ _ _ (by omega)]

/-! ## Pure scalar reference definitions -/

/-- Single-lane Barrett-like reduction matching `avx512::reduce`. -/
def reduceLane (a : BitVec 32) : BitVec 32 :=
  a - BitVec.sshiftRight (a + 4194304#32) 23 * Q32

/-- Single-lane canonical reduction to `[0, Q)` matching `avx512::canonical`. -/
def canonicalLane (a : BitVec 32) : BitVec 32 :=
  let nonneg := if BitVec.slt a 0#32 then a + Q32 else a
  if BitVec.ult 8380416#32 nonneg then nonneg - Q32 else nonneg

/-- One scalar forward Cooley-Tukey Shoup NTT layer of half-stride `len`. -/
def scalarFwdLayer (len : Nat) (z zb : Nat → BitVec 32) (f : Nat → BitVec 32) (i : Nat) : BitVec 32 :=
  let blk := i / (2 * len)
  let pos := i % (2 * len)
  if pos < len then
    f i + shoupMulLane (f (i + len)) (z blk) (zb blk)
  else
    f (i - len) - shoupMulLane (f i) (z blk) (zb blk)

/-- One scalar inverse Gentleman-Sande Shoup NTT layer of half-stride `len`. -/
def scalarInvLayer (len : Nat) (z zb : Nat → BitVec 32) (f : Nat → BitVec 32) (i : Nat) : BitVec 32 :=
  let blk := i / (2 * len)
  let pos := i % (2 * len)
  if pos < len then
    f i + f (i + len)
  else
    shoupMulLane (f (i - len) - f i) (z blk) (zb blk)

/-- 32-coefficient 4-layer forward scalar short NTT (layers 4, 5, 6, 7: `len = 8, 4, 2, 1`). -/
def scalarFwdShort32
    (z4 z4b z5 z5b z6 z6b z7 z7b : Nat → BitVec 32)
    (f : Nat → BitVec 32) : Nat → BitVec 32 :=
  scalarFwdLayer 1 z7 z7b
    (scalarFwdLayer 2 z6 z6b
      (scalarFwdLayer 4 z5 z5b
        (scalarFwdLayer 8 z4 z4b f)))

/-- 32-coefficient 4-layer inverse scalar short NTT (layers 7, 6, 5, 4: `len = 1, 2, 4, 8`). -/
def scalarInvShort32
    (z4 z4b z5 z5b z6 z6b z7 z7b : Nat → BitVec 32)
    (f : Nat → BitVec 32) : Nat → BitVec 32 :=
  scalarInvLayer 8 z4 z4b
    (scalarInvLayer 4 z5 z5b
      (scalarInvLayer 2 z6 z6b
        (scalarInvLayer 1 z7 z7b f)))

/-- Exact lane-to-block tables from `build_short_tables(false)` in `ml-dsa/src/ntt/avx512.rs`. -/
def fwdZ4Blk (l : Nat) : Nat := if l < 8 then 0 else 1
def fwdZ5Blk (l : Nat) : Nat := match l / 4 with | 0 => 0 | 1 => 2 | 2 => 1 | _ => 3
def fwdZ6Blk (l : Nat) : Nat :=
  match l / 2 with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 5 | 4 => 2 | 5 => 3 | 6 => 6 | _ => 7
def fwdZ7Blk (l : Nat) : Nat :=
  match l with
  | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3
  | 4 => 8 | 5 => 10 | 6 => 9 | 7 => 11
  | 8 => 4 | 9 => 6 | 10 => 5 | 11 => 7
  | 12 => 12 | 13 => 14 | 14 => 13 | _ => 15

/-- Exact lane-to-block tables from `build_short_tables(true)` in `ml-dsa/src/ntt/avx512.rs`. -/
def invZ4Blk (l : Nat) : Nat := if (l / 4) % 2 = 0 then 0 else 1
def invZ5Blk (l : Nat) : Nat := l / 4
def invZ6Blk (l : Nat) : Nat :=
  match l / 2 with | 0 => 0 | 1 => 4 | 2 => 1 | 3 => 5 | 4 => 2 | 5 => 6 | 6 => 3 | _ => 7
def invZ7Blk (l : Nat) : Nat :=
  match l with
  | 0 => 0 | 1 => 1 | 2 => 8 | 3 => 9
  | 4 => 2 | 5 => 3 | 6 => 10 | 7 => 11
  | 8 => 4 | 9 => 5 | 10 => 12 | 11 => 13
  | 12 => 6 | 13 => 7 | 14 => 14 | _ => 15

/-! ## Inner `@[step]` specs for AVX-512F NTT building blocks -/

private theorem reduce_inner_spec (a : __m512i)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.reduce a ⦃ r =>
      ∀ i < 16, getLane r.bits 32 i = reduceLane (getLane a.bits 32 i) ⦄ := by
  have h := reduce_lane_spec a hfeat
  unfold ml_dsa_avx512_reduce at h
  simpa [massert, hfeat, reduceLane] using h

private theorem canonical_inner_spec (a : __m512i)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.canonical a ⦃ r =>
      ∀ i < 16, getLane r.bits 32 i = canonicalLane (getLane a.bits 32 i) ⦄ := by
  have h := canonical_lane_spec a hfeat
  unfold ml_dsa_avx512_canonical at h
  simpa [massert, hfeat, canonicalLane] using h

private theorem mul_splat_inner_spec' (x : __m512i) (z zb : I32)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.mul_splat x z zb ⦃ r =>
      ∀ i < 16, getLane r.bits 32 i = shoupMulLane (getLane x.bits 32 i) z.bv zb.bv ⦄ := by
  have h := mul_splat_lane_spec x z zb hfeat
  unfold ml_dsa_avx512_mul_splat at h
  simpa [massert, hfeat] using h

theorem butterfly_splat_inner_spec (a b : __m512i) (z zb : I32)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.butterfly_splat a b z zb ⦃ res =>
      ∀ i < 16,
        let t := shoupMulLane (getLane b.bits 32 i) z.bv zb.bv
        getLane res.1.bits 32 i = getLane a.bits 32 i + t ∧
        getLane res.2.bits 32 i = getLane a.bits 32 i - t ⦄ := by
  have h := butterfly_splat_lane_spec a b z zb hfeat
  unfold ml_dsa_avx512_butterfly_splat at h
  simpa [massert, hfeat] using h

private theorem inv_butterfly_splat_inner_spec (a b : __m512i) (z zb : I32)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.inv_butterfly_splat a b z zb ⦃ res =>
      ∀ i < 16,
        getLane res.1.bits 32 i = getLane a.bits 32 i + getLane b.bits 32 i ∧
        getLane res.2.bits 32 i = shoupMulLane (getLane a.bits 32 i - getLane b.bits 32 i) z.bv zb.bv ⦄ := by
  have h := inv_butterfly_splat_lane_spec a b z zb hfeat
  unfold ml_dsa_avx512_inv_butterfly_splat at h
  simpa [massert, hfeat] using h

private theorem pack_montgomery_halves_inner_spec (ev od : __m512i)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.pack_montgomery_halves ev od ⦃ r =>
      ∀ i < 16, getLane r.bits 32 i =
        if i % 2 = 0 then ((getLane ev.bits 64 (i / 2)) >>> 32).truncate 32
        else ((getLane od.bits 64 (i / 2)) >>> 32).truncate 32 ⦄ := by
  have h := pack_montgomery_halves_lane_spec ev od hfeat
  unfold ml_dsa_avx512_pack_montgomery_halves at h
  simpa [massert, hfeat] using h

private theorem mul_vec_inner_spec (x zv zb : __m512i)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.mul_vec x zv zb ⦃ r =>
      ∀ i < 16, getLane r.bits 32 i =
        shoupMulLane (getLane x.bits 32 i) (getLane zv.bits 32 i) (getLane zb.bits 32 i) ⦄ := by
  unfold ml_dsa.ntt.kernel.avx512.mul_vec
  simp only [avx512f._mm512_set1_epi32, avx512f._mm512_srli_epi64, avx512f._mm512_mul_epi32,
    avx512f._mm512_mullo_epi32, avx512f._mm512_sub_epi32, avx512f.need512f,
    TargetFeature.require, TargetFeature.hasAllNames, List.all_cons, List.all_nil,
    Bool.and_true, hfeat, ↓reduceIte, massert, bind_tc_ok]
  step*
  step with pack_montgomery_halves_inner_spec _ _ hfeat as ⟨qhat, hqhat⟩
  intro k hk
  have hk2 : k / 2 < 8 := by omega
  have h32 : (U32.bv 32#u32).toNat = 32 := by decide
  unfold X86.mm512_sub_epi32 X86.mm512_mullo_epi32 shoupMulLane
  rw [getLane32_packLanes _ hk, getLane32_packLanes _ hk, getLane32_packLanes _ hk,
      getLane32_set1 _ hk, hqhat k hk]
  subst ‹i = 8380417#i32›
  unfold X86.mm512_mul_epi32 X86.mm512_srli_epi64
  simp only [h32, show ¬(32 ≥ 64) by decide, ↓reduceIte]
  by_cases hmod : k % 2 = 0
  · simp only [hmod, ↓reduceIte]
    rw [getLane64_packLanes' _ hk2, show 2 * (k / 2) = k by omega]
    rfl
  · simp only [hmod, ↓reduceIte]
    rw [getLane64_packLanes' _ hk2,
        getLane32_of_getLane64_even _ hk2, getLane64_packLanes' _ hk2,
        ← getLane32_of_getLane64_odd x.bits hk2,
        getLane32_of_getLane64_even _ hk2, getLane64_packLanes' _ hk2,
        ← getLane32_of_getLane64_odd zb.bits hk2,
        show 2 * (k / 2) + 1 = k by omega]
    rfl

private theorem mul_vec_paired_inner_spec (x zv zb : __m512i)
    (hpair : ∀ i < 16, getLane zb.bits 32 (2 * (i / 2)) = getLane zb.bits 32 i)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.mul_vec_paired x zv zb ⦃ r =>
      ∀ i < 16, getLane r.bits 32 i =
        shoupMulLane (getLane x.bits 32 i) (getLane zv.bits 32 i) (getLane zb.bits 32 i) ⦄ := by
  unfold ml_dsa.ntt.kernel.avx512.mul_vec_paired
  simp only [avx512f._mm512_set1_epi32, avx512f._mm512_srli_epi64, avx512f._mm512_mul_epi32,
    avx512f._mm512_mullo_epi32, avx512f._mm512_sub_epi32, avx512f.need512f,
    TargetFeature.require, TargetFeature.hasAllNames, List.all_cons, List.all_nil,
    Bool.and_true, hfeat, ↓reduceIte, massert, bind_tc_ok]
  step*
  step with pack_montgomery_halves_inner_spec _ _ hfeat as ⟨qhat, hqhat⟩
  intro k hk
  have hk2 : k / 2 < 8 := by omega
  have h32 : (U32.bv 32#u32).toNat = 32 := by decide
  unfold X86.mm512_sub_epi32 X86.mm512_mullo_epi32 shoupMulLane
  rw [getLane32_packLanes _ hk, getLane32_packLanes _ hk, getLane32_packLanes _ hk,
      getLane32_set1 _ hk, hqhat k hk]
  subst ‹i = 8380417#i32›
  unfold X86.mm512_mul_epi32 X86.mm512_srli_epi64
  simp only [h32, show ¬(32 ≥ 64) by decide, ↓reduceIte]
  by_cases hmod : k % 2 = 0
  · simp only [hmod, ↓reduceIte]
    rw [getLane64_packLanes' _ hk2, show 2 * (k / 2) = k by omega]
    rfl
  · simp only [hmod, ↓reduceIte]
    rw [getLane64_packLanes' _ hk2,
        getLane32_of_getLane64_even _ hk2, getLane64_packLanes' _ hk2,
        ← getLane32_of_getLane64_odd x.bits hk2,
        hpair k hk, show 2 * (k / 2) + 1 = k by omega]
    rfl

private theorem butterfly_vec_inner_spec (a b zv zb : __m512i)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.butterfly_vec a b zv zb ⦃ res =>
      ∀ i < 16,
        let t := shoupMulLane (getLane b.bits 32 i) (getLane zv.bits 32 i) (getLane zb.bits 32 i)
        getLane res.1.bits 32 i = getLane a.bits 32 i + t ∧
        getLane res.2.bits 32 i = getLane a.bits 32 i - t ⦄ := by
  unfold ml_dsa.ntt.kernel.avx512.butterfly_vec
  simp only [avx512f._mm512_add_epi32, avx512f._mm512_sub_epi32, avx512f.need512f,
    TargetFeature.require, TargetFeature.hasAllNames, List.all_cons, List.all_nil,
    Bool.and_true, hfeat, ↓reduceIte, massert, bind_tc_ok]
  step with mul_vec_inner_spec b zv zb hfeat as ⟨t, ht⟩
  intro k hk
  unfold X86.mm512_add_epi32 X86.mm512_sub_epi32
  rw [getLane32_packLanes _ hk, getLane32_packLanes _ hk, ht k hk]
  exact ⟨rfl, rfl⟩

private theorem butterfly_vec_paired_inner_spec (a b zv zb : __m512i)
    (hpair : ∀ i < 16, getLane zb.bits 32 (2 * (i / 2)) = getLane zb.bits 32 i)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.butterfly_vec_paired a b zv zb ⦃ res =>
      ∀ i < 16,
        let t := shoupMulLane (getLane b.bits 32 i) (getLane zv.bits 32 i) (getLane zb.bits 32 i)
        getLane res.1.bits 32 i = getLane a.bits 32 i + t ∧
        getLane res.2.bits 32 i = getLane a.bits 32 i - t ⦄ := by
  unfold ml_dsa.ntt.kernel.avx512.butterfly_vec_paired
  simp only [avx512f._mm512_add_epi32, avx512f._mm512_sub_epi32, avx512f.need512f,
    TargetFeature.require, TargetFeature.hasAllNames, List.all_cons, List.all_nil,
    Bool.and_true, hfeat, ↓reduceIte, massert, bind_tc_ok]
  step with mul_vec_paired_inner_spec b zv zb hpair hfeat as ⟨t, ht⟩
  intro k hk
  unfold X86.mm512_add_epi32 X86.mm512_sub_epi32
  rw [getLane32_packLanes _ hk, getLane32_packLanes _ hk, ht k hk]
  exact ⟨rfl, rfl⟩

private theorem inv_butterfly_vec_inner_spec (a b zv zb : __m512i)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.inv_butterfly_vec a b zv zb ⦃ res =>
      ∀ i < 16,
        getLane res.1.bits 32 i = getLane a.bits 32 i + getLane b.bits 32 i ∧
        getLane res.2.bits 32 i =
          shoupMulLane (getLane a.bits 32 i - getLane b.bits 32 i) (getLane zv.bits 32 i) (getLane zb.bits 32 i) ⦄ := by
  unfold ml_dsa.ntt.kernel.avx512.inv_butterfly_vec
  simp only [avx512f._mm512_add_epi32, avx512f._mm512_sub_epi32, avx512f.need512f,
    TargetFeature.require, TargetFeature.hasAllNames, List.all_cons, List.all_nil,
    Bool.and_true, hfeat, ↓reduceIte, massert, bind_tc_ok]
  step with mul_vec_inner_spec _ zv zb hfeat as ⟨mi2, hmi2⟩
  intro k hk
  constructor
  · unfold X86.mm512_add_epi32; rw [getLane32_packLanes _ hk]
  · rw [hmi2 k hk]; unfold X86.mm512_sub_epi32; rw [getLane32_packLanes _ hk]

private theorem inv_butterfly_vec_paired_inner_spec (a b zv zb : __m512i)
    (hpair : ∀ i < 16, getLane zb.bits 32 (2 * (i / 2)) = getLane zb.bits 32 i)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa.ntt.kernel.avx512.inv_butterfly_vec_paired a b zv zb ⦃ res =>
      ∀ i < 16,
        getLane res.1.bits 32 i = getLane a.bits 32 i + getLane b.bits 32 i ∧
        getLane res.2.bits 32 i =
          shoupMulLane (getLane a.bits 32 i - getLane b.bits 32 i) (getLane zv.bits 32 i) (getLane zb.bits 32 i) ⦄ := by
  unfold ml_dsa.ntt.kernel.avx512.inv_butterfly_vec_paired
  simp only [avx512f._mm512_add_epi32, avx512f._mm512_sub_epi32, avx512f.need512f,
    TargetFeature.require, TargetFeature.hasAllNames, List.all_cons, List.all_nil,
    Bool.and_true, hfeat, ↓reduceIte, massert, bind_tc_ok]
  step with mul_vec_paired_inner_spec _ zv zb hpair hfeat as ⟨mi2, hmi2⟩
  intro k hk
  constructor
  · unfold X86.mm512_add_epi32; rw [getLane32_packLanes _ hk]
  · rw [hmi2 k hk]; unfold X86.mm512_sub_epi32; rw [getLane32_packLanes _ hk]

/-! ## 1. Live extracted forward short pair (layers 4, 5, 6, 7 on 32 coeffs) -/

/-- **Live MIR equivalence of `ml_dsa_avx512_fwd_short_pair`:**
    for any 32 coefficients packed in `(a, b)` and twiddle vectors `z4..z7q` matching
    `build_short_tables(false)`, the live extracted AVX-512F 4-layer short forward NTT
    produces the exact same 32 coefficients as `scalarFwdShort32`. -/
theorem fwd_short_pair_equiv_scalar
    (a b z4 z4q z5 z5q z6 z6q z7 z7q : __m512i)
    (z4f z4bf z5f z5bf z6f z6bf z7f z7bf : Nat → BitVec 32)
    (hz4 : ∀ l < 16, getLane z4.bits 32 l = z4f (fwdZ4Blk l))
    (hz4q : ∀ l < 16, getLane z4q.bits 32 l = z4bf (fwdZ4Blk l))
    (hz5 : ∀ l < 16, getLane z5.bits 32 l = z5f (fwdZ5Blk l))
    (hz5q : ∀ l < 16, getLane z5q.bits 32 l = z5bf (fwdZ5Blk l))
    (hz6 : ∀ l < 16, getLane z6.bits 32 l = z6f (fwdZ6Blk l))
    (hz6q : ∀ l < 16, getLane z6q.bits 32 l = z6bf (fwdZ6Blk l))
    (hz7 : ∀ l < 16, getLane z7.bits 32 l = z7f (fwdZ7Blk l))
    (hz7q : ∀ l < 16, getLane z7q.bits 32 l = z7bf (fwdZ7Blk l))
    (hfeat : target_feature_enabled "avx512f" = true) :
    let f0 : Nat → BitVec 32 := fun i => if i < 16 then getLane a.bits 32 i else getLane b.bits 32 (i - 16)
    let f4 := scalarFwdShort32 z4f z4bf z5f z5bf z6f z6bf z7f z7bf f0
    ml_dsa_avx512_fwd_short_pair a b z4 z4q z5 z5q z6 z6q z7 z7q ⦃ res =>
      (∀ i : Fin 16, getLane res.1.bits 32 i.val = f4 i.val) ∧
      (∀ i : Fin 16, getLane res.2.bits 32 i.val = f4 (16 + i.val)) ⦄ := by
  dsimp only
  have hp4 : ∀ l < 16, getLane z4q.bits 32 (2 * (l / 2)) = getLane z4q.bits 32 l := by
    intro l hl; rw [hz4q _ (by omega), hz4q _ hl]; congr 1; unfold fwdZ4Blk; split_ifs <;> omega
  have hp5 : ∀ l < 16, getLane z5q.bits 32 (2 * (l / 2)) = getLane z5q.bits 32 l := by
    intro l hl; rw [hz5q _ (by omega), hz5q _ hl]; congr 1; unfold fwdZ5Blk; rw [show 2 * (l / 2) / 4 = l / 4 by omega]
  have hp6 : ∀ l < 16, getLane z6q.bits 32 (2 * (l / 2)) = getLane z6q.bits 32 l := by
    intro l hl; rw [hz6q _ (by omega), hz6q _ hl]; congr 1; unfold fwdZ6Blk; rw [show 2 * (l / 2) / 2 = l / 2 by omega]
  unfold ml_dsa_avx512_fwd_short_pair
    ml_dsa.ntt.kernel.avx512.fwd_short_pair_with
  simp only [avx512f._mm512_shuffle_i64x2, avx512f._mm512_shuffle_i32x4,
    avx512f._mm512_unpacklo_epi64, avx512f._mm512_unpackhi_epi64,
    avx512f._mm512_unpacklo_epi32, avx512f._mm512_unpackhi_epi32,
    avx512f._mm512_castsi512_ps, avx512f._mm512_castps_si512, avx512f._mm512_shuffle_ps,
    avx512f.need512f, TargetFeature.require, TargetFeature.hasAllNames,
    List.all_cons, List.all_nil, Bool.and_true, hfeat, ↓reduceIte, massert, bind_tc_ok]
  step with butterfly_vec_paired_inner_spec _ _ z4 z4q hp4 hfeat as ⟨lo41, hi41, hp4_post⟩
  step with butterfly_vec_paired_inner_spec _ _ z5 z5q hp5 hfeat as ⟨a51, b51, hp5_post⟩
  step with butterfly_vec_paired_inner_spec _ _ z6 z6q hp6 hfeat as ⟨a61, b61, hp6_post⟩
  step with butterfly_vec_inner_spec _ _ z7 z7q hfeat as ⟨a71, b71, hp7_post⟩
  have h68 : (I32.bv 68#i32).toNat = 68 := by decide
  have h238 : (I32.bv 238#i32).toNat = 238 := by decide
  have h136 : (I32.bv 136#i32).toNat = 136 := by decide
  have h221 : (I32.bv 221#i32).toNat = 221 := by decide
  have h216 : (I32.bv 216#i32).toNat = 216 := by decide
  set f0 : Nat → BitVec 32 := fun i => if i < 16 then getLane a.bits 32 i else getLane b.bits 32 (i - 16)
  set f1 := scalarFwdLayer 8 z4f z4bf f0
  set f2 := scalarFwdLayer 4 z5f z5bf f1
  set f3 := scalarFwdLayer 2 z6f z6bf f2
  set f4 := scalarFwdLayer 1 z7f z7bf f3
  have hL4 : ∀ l < 16,
      getLane lo41.bits 32 l = f1 (16 * fwdZ4Blk l + l % 8) ∧
      getLane hi41.bits 32 l = f1 (16 * fwdZ4Blk l + 8 + l % 8) := by
    intro l hl
    have h := hp4_post l hl
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨
                 l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [f1, f0, scalarFwdLayer, fwdZ4Blk, h.1, h.2, getLane32_shuffle_i32x4, h68, h238, hz4, hz4q]
  have hL4a : ∀ l < 16, getLane lo41.bits 32 l = f1 (16 * fwdZ4Blk l + l % 8) := fun l hl => (hL4 l hl).1
  have hL4b : ∀ l < 16, getLane hi41.bits 32 l = f1 (16 * fwdZ4Blk l + 8 + l % 8) := fun l hl => (hL4 l hl).2
  have hL5 : ∀ l < 16,
      getLane a51.bits 32 l = f2 (8 * fwdZ5Blk l + l % 4) ∧
      getLane b51.bits 32 l = f2 (8 * fwdZ5Blk l + 4 + l % 4) := by
    intro l hl
    have h := hp5_post l hl
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨
                 l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [f2, scalarFwdLayer, fwdZ5Blk, fwdZ4Blk, h.1, h.2, getLane32_shuffle_i32x4, h136, h221, hz5, hz5q, hL4a, hL4b]
  have hL5a : ∀ l < 16, getLane a51.bits 32 l = f2 (8 * fwdZ5Blk l + l % 4) := fun l hl => (hL5 l hl).1
  have hL5b : ∀ l < 16, getLane b51.bits 32 l = f2 (8 * fwdZ5Blk l + 4 + l % 4) := fun l hl => (hL5 l hl).2
  have hL6 : ∀ l < 16,
      getLane a61.bits 32 l = f3 (4 * fwdZ6Blk l + l % 2) ∧
      getLane b61.bits 32 l = f3 (4 * fwdZ6Blk l + 2 + l % 2) := by
    intro l hl
    have h := hp6_post l hl
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨
                 l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [f3, scalarFwdLayer, fwdZ6Blk, fwdZ5Blk, h.1, h.2, getLane32_unpacklo_epi64, getLane32_unpackhi_epi64, hz6, hz6q, hL5a, hL5b]
  have hL6a : ∀ l < 16, getLane a61.bits 32 l = f3 (4 * fwdZ6Blk l + l % 2) := fun l hl => (hL6 l hl).1
  have hL6b : ∀ l < 16, getLane b61.bits 32 l = f3 (4 * fwdZ6Blk l + 2 + l % 2) := fun l hl => (hL6 l hl).2
  have hL7 : ∀ l < 16,
      getLane a71.bits 32 l = f4 (2 * fwdZ7Blk l) ∧
      getLane b71.bits 32 l = f4 (2 * fwdZ7Blk l + 1) := by
    intro l hl
    have h := hp7_post l hl
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨
                 l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [f4, scalarFwdLayer, fwdZ7Blk, fwdZ6Blk, h.1, h.2, getLane32_shuffle_ps, h136, h221, hz7, hz7q, hL6a, hL6b]
  have hL7a : ∀ l < 16, getLane a71.bits 32 l = f4 (2 * fwdZ7Blk l) := fun l hl => (hL7 l hl).1
  have hL7b : ∀ l < 16, getLane b71.bits 32 l = f4 (2 * fwdZ7Blk l + 1) := fun l hl => (hL7 l hl).2
  have hf4_eq : scalarFwdShort32 z4f z4bf z5f z5bf z6f z6bf z7f z7bf f0 = f4 := rfl
  rw [hf4_eq]
  constructor <;> (
    intro i
    fin_cases i <;>
      simp only [fwdZ7Blk,
            getLane32_shuffle_i32x4, getLane32_unpacklo_epi64, getLane32_unpackhi_epi64,
            getLane32_unpacklo_epi32, getLane32_unpackhi_epi32, h136, h221, h216, hL7a, hL7b,
            Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reducePow,
            Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte]
  )

/-! ## 2. Live extracted inverse short pair (layers 7, 6, 5, 4 on 32 coeffs) -/

/-- **Live MIR equivalence of `ml_dsa_avx512_inv_short_pair`:**
    for any 32 coefficients packed in `(a, b)` and twiddle vectors `z4..z7q` matching
    `build_short_tables(true)`, the live extracted AVX-512F 4-layer short inverse NTT
    produces the exact same 32 coefficients as `scalarInvShort32`. -/
theorem inv_short_pair_equiv_scalar
    (a b z4 z4q z5 z5q z6 z6q z7 z7q : __m512i)
    (z4f z4bf z5f z5bf z6f z6bf z7f z7bf : Nat → BitVec 32)
    (hz4 : ∀ l < 16, getLane z4.bits 32 l = z4f (invZ4Blk l))
    (hz4q : ∀ l < 16, getLane z4q.bits 32 l = z4bf (invZ4Blk l))
    (hz5 : ∀ l < 16, getLane z5.bits 32 l = z5f (invZ5Blk l))
    (hz5q : ∀ l < 16, getLane z5q.bits 32 l = z5bf (invZ5Blk l))
    (hz6 : ∀ l < 16, getLane z6.bits 32 l = z6f (invZ6Blk l))
    (hz6q : ∀ l < 16, getLane z6q.bits 32 l = z6bf (invZ6Blk l))
    (hz7 : ∀ l < 16, getLane z7.bits 32 l = z7f (invZ7Blk l))
    (hz7q : ∀ l < 16, getLane z7q.bits 32 l = z7bf (invZ7Blk l))
    (hfeat : target_feature_enabled "avx512f" = true) :
    let f0 : Nat → BitVec 32 := fun i => if i < 16 then getLane a.bits 32 i else getLane b.bits 32 (i - 16)
    let f4 := scalarInvShort32 z4f z4bf z5f z5bf z6f z6bf z7f z7bf f0
    ml_dsa_avx512_inv_short_pair a b z4 z4q z5 z5q z6 z6q z7 z7q ⦃ res =>
      (∀ i : Fin 16, getLane res.1.bits 32 i.val = f4 i.val) ∧
      (∀ i : Fin 16, getLane res.2.bits 32 i.val = f4 (16 + i.val)) ⦄ := by
  dsimp only
  have hp4 : ∀ l < 16, getLane z4q.bits 32 (2 * (l / 2)) = getLane z4q.bits 32 l := by
    intro l hl; rw [hz4q _ (by omega), hz4q _ hl]; congr 1; unfold invZ4Blk; rw [show 2 * (l / 2) / 4 = l / 4 by omega]
  have hp5 : ∀ l < 16, getLane z5q.bits 32 (2 * (l / 2)) = getLane z5q.bits 32 l := by
    intro l hl; rw [hz5q _ (by omega), hz5q _ hl]; congr 1; unfold invZ5Blk; omega
  have hp6 : ∀ l < 16, getLane z6q.bits 32 (2 * (l / 2)) = getLane z6q.bits 32 l := by
    intro l hl; rw [hz6q _ (by omega), hz6q _ hl]; congr 1; unfold invZ6Blk; rw [show 2 * (l / 2) / 2 = l / 2 by omega]
  unfold ml_dsa_avx512_inv_short_pair
    ml_dsa.ntt.kernel.avx512.inv_short_pair_with
  simp only [avx512f._mm512_shuffle_i64x2, avx512f._mm512_shuffle_i32x4,
    avx512f._mm512_unpacklo_epi64, avx512f._mm512_unpackhi_epi64,
    avx512f._mm512_unpacklo_epi32, avx512f._mm512_unpackhi_epi32,
    avx512f._mm512_castsi512_ps, avx512f._mm512_castps_si512, avx512f._mm512_shuffle_ps,
    avx512f.need512f, TargetFeature.require, TargetFeature.hasAllNames,
    List.all_cons, List.all_nil, Bool.and_true, hfeat, ↓reduceIte, massert, bind_tc_ok]
  step with inv_butterfly_vec_inner_spec _ _ z7 z7q hfeat as ⟨a71, b71, hp7_post⟩
  step with inv_butterfly_vec_paired_inner_spec _ _ z6 z6q hp6 hfeat as ⟨a61, b61, hp6_post⟩
  step with inv_butterfly_vec_paired_inner_spec _ _ z5 z5q hp5 hfeat as ⟨a51, b51, hp5_post⟩
  step with inv_butterfly_vec_paired_inner_spec _ _ z4 z4q hp4 hfeat as ⟨lo41, hi41, hp4_post⟩
  have h136 : (I32.bv 136#i32).toNat = 136 := by decide
  have h221 : (I32.bv 221#i32).toNat = 221 := by decide
  set f0 : Nat → BitVec 32 := fun i => if i < 16 then getLane a.bits 32 i else getLane b.bits 32 (i - 16)
  set g1 := scalarInvLayer 1 z7f z7bf f0
  set g2 := scalarInvLayer 2 z6f z6bf g1
  set g3 := scalarInvLayer 4 z5f z5bf g2
  set g4 := scalarInvLayer 8 z4f z4bf g3
  have hL7 : ∀ l < 16,
      getLane a71.bits 32 l = g1 (2 * invZ7Blk l) ∧
      getLane b71.bits 32 l = g1 (2 * invZ7Blk l + 1) := by
    intro l hl
    have h := hp7_post l hl
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨
                 l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [g1, f0, scalarInvLayer, invZ7Blk, h.1, h.2, getLane32_shuffle_ps, h136, h221, hz7, hz7q]
  have hL7a : ∀ l < 16, getLane a71.bits 32 l = g1 (2 * invZ7Blk l) := fun l hl => (hL7 l hl).1
  have hL7b : ∀ l < 16, getLane b71.bits 32 l = g1 (2 * invZ7Blk l + 1) := fun l hl => (hL7 l hl).2
  have hL6 : ∀ l < 16,
      getLane a61.bits 32 l = g2 (4 * invZ6Blk l + l % 2) ∧
      getLane b61.bits 32 l = g2 (4 * invZ6Blk l + 2 + l % 2) := by
    intro l hl
    have h := hp6_post l hl
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨
                 l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [g2, scalarInvLayer, invZ6Blk, invZ7Blk, h.1, h.2,
            getLane32_unpacklo_epi64, getLane32_unpackhi_epi64,
            getLane32_unpacklo_epi32, getLane32_unpackhi_epi32, hz6, hz6q, hL7a, hL7b]
  have hL6a : ∀ l < 16, getLane a61.bits 32 l = g2 (4 * invZ6Blk l + l % 2) := fun l hl => (hL6 l hl).1
  have hL6b : ∀ l < 16, getLane b61.bits 32 l = g2 (4 * invZ6Blk l + 2 + l % 2) := fun l hl => (hL6 l hl).2
  have hL5 : ∀ l < 16,
      getLane a51.bits 32 l = g3 (8 * invZ5Blk l + l % 4) ∧
      getLane b51.bits 32 l = g3 (8 * invZ5Blk l + 4 + l % 4) := by
    intro l hl
    have h := hp5_post l hl
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨
                 l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [g3, scalarInvLayer, invZ5Blk, invZ6Blk, h.1, h.2,
            getLane32_shuffle_i32x4, getLane32_unpacklo_epi64, getLane32_unpackhi_epi64, h136, h221, hz5, hz5q, hL6a, hL6b]
  have hL5a : ∀ l < 16, getLane a51.bits 32 l = g3 (8 * invZ5Blk l + l % 4) := fun l hl => (hL5 l hl).1
  have hL5b : ∀ l < 16, getLane b51.bits 32 l = g3 (8 * invZ5Blk l + 4 + l % 4) := fun l hl => (hL5 l hl).2
  have hL4 : ∀ l < 16,
      getLane lo41.bits 32 l = g4 (16 * invZ4Blk l + (if l < 8 then l % 4 else 4 + l % 4)) ∧
      getLane hi41.bits 32 l = g4 (16 * invZ4Blk l + 8 + (if l < 8 then l % 4 else 4 + l % 4)) := by
    intro l hl
    have h := hp4_post l hl
    rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 ∨ l = 4 ∨ l = 5 ∨ l = 6 ∨ l = 7 ∨
                 l = 8 ∨ l = 9 ∨ l = 10 ∨ l = 11 ∨ l = 12 ∨ l = 13 ∨ l = 14 ∨ l = 15 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [g4, scalarInvLayer, invZ4Blk, invZ5Blk, h.1, h.2, getLane32_shuffle_i32x4, h136, h221, hz4, hz4q, hL5a, hL5b]
  have hL4a : ∀ l < 16, getLane lo41.bits 32 l = g4 (16 * invZ4Blk l + (if l < 8 then l % 4 else 4 + l % 4)) := fun l hl => (hL4 l hl).1
  have hL4b : ∀ l < 16, getLane hi41.bits 32 l = g4 (16 * invZ4Blk l + 8 + (if l < 8 then l % 4 else 4 + l % 4)) := fun l hl => (hL4 l hl).2
  have hg4_eq : scalarInvShort32 z4f z4bf z5f z5bf z6f z6bf z7f z7bf f0 = g4 := rfl
  rw [hg4_eq]
  constructor <;> (
    intro i
    fin_cases i <;>
      simp only [invZ4Blk, getLane32_shuffle_i32x4, h136, h221, hL4a, hL4b,
            Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.reducePow,
            Nat.reduceLT, Nat.reduceEqDiff, ↓reduceIte]
  )

/-! ## 3. Full 256-coefficient forward and inverse scalar NTT specs -/

/-- Extract the 256 32-bit coefficients from 16 ZMM registers. -/
def polyOfRegs (v : Aeneas.Std.Array __m512i 16#usize) (i : Nat) : BitVec 32 :=
  if hi : i < 256 then
    getLane (v.val[i / 16]'(by rw [v.property]; scalar_tac)).bits 32 (i % 16)
  else 0#32

/-- Full 8-layer 256-coefficient scalar forward Cooley-Tukey Shoup NTT + canonical reduction. -/
def scalarFwdNtt256 (z zb : Nat → BitVec 32) (f0 : Nat → BitVec 32) (i : Nat) : BitVec 32 :=
  let f1 := scalarFwdLayer 128 (fun b => z (1 + b)) (fun b => zb (1 + b)) f0
  let f2 := scalarFwdLayer 64  (fun b => z (2 + b)) (fun b => zb (2 + b)) f1
  let f3 := scalarFwdLayer 32  (fun b => z (4 + b)) (fun b => zb (4 + b)) f2
  let f4 := scalarFwdLayer 16  (fun b => z (8 + b)) (fun b => zb (8 + b)) f3
  let f5 := scalarFwdLayer 8   (fun b => z (16 + b)) (fun b => zb (16 + b)) f4
  let f6 := scalarFwdLayer 4   (fun b => z (32 + b)) (fun b => zb (32 + b)) f5
  let f7 := scalarFwdLayer 2   (fun b => z (64 + b)) (fun b => zb (64 + b)) f6
  let f8 := scalarFwdLayer 1   (fun b => z (128 + b)) (fun b => zb (128 + b)) f7
  canonicalLane (reduceLane (f8 i))

/-- Full 8-layer 256-coefficient scalar inverse Gentleman-Sande Shoup NTT + folded scaling + canonical reduction. -/
def scalarInvNtt256
    (z zb : Nat → BitVec 32)
    (last last_b scale scale_b : BitVec 32)
    (f0 : Nat → BitVec 32) (i : Nat) : BitVec 32 :=
  let g1 := scalarInvLayer 1   (fun b => z (255 - b)) (fun b => zb (255 - b)) f0
  let g2 := scalarInvLayer 2   (fun b => z (127 - b)) (fun b => zb (127 - b)) g1
  let g3 := scalarInvLayer 4   (fun b => z (63 - b))  (fun b => zb (63 - b))  g2
  let g4 := scalarInvLayer 8   (fun b => z (31 - b))  (fun b => zb (31 - b))  g3
  let g5 := scalarInvLayer 16  (fun b => z (15 - b))  (fun b => zb (15 - b))  g4
  let g6 := scalarInvLayer 32  (fun b => z (7 - b))   (fun b => zb (7 - b))   g5
  let g7 := scalarInvLayer 64  (fun b => z (3 - b))   (fun b => zb (3 - b))   g6
  if i < 128 then
    canonicalLane (shoupMulLane (g7 i + g7 (i + 128)) scale scale_b)
  else
    canonicalLane (shoupMulLane (g7 (i - 128) - g7 i) last last_b)

/-! ### Shift lemmas & `Range<Usize>` iterator specs -/

theorem scalarFwdLayer_shift (len off : Nat) (hlen : 0 < len) (z zb f : Nat → BitVec 32)
    (hdvd : ∃ m, off = m * (2 * len)) (i : Nat) :
    scalarFwdLayer len (fun b => z (off / (2 * len) + b)) (fun b => zb (off / (2 * len) + b))
      (fun j => f (off + j)) i =
    scalarFwdLayer len z zb f (off + i) := by
  rcases hdvd with ⟨m, rfl⟩
  have h2l : 0 < 2 * len := by omega
  have hdiv : (m * (2 * len) + i) / (2 * len) = m + i / (2 * len) := by
    rw [Nat.mul_comm, Nat.mul_add_div h2l]
  have hmod : (m * (2 * len) + i) % (2 * len) = i % (2 * len) := by
    rw [Nat.mul_comm, Nat.mul_add_mod]
  have hdiv0 : m * (2 * len) / (2 * len) = m := Nat.mul_div_cancel m h2l
  unfold scalarFwdLayer
  simp only [hdiv, hmod, hdiv0]
  by_cases hpos : i % (2 * len) < len
  · simp only [hpos, ↓reduceIte, Nat.add_assoc]
  · simp only [hpos, ↓reduceIte]
    have hge : len ≤ i := by
      have := Nat.div_add_mod i (2 * len); omega
    rw [show m * (2 * len) + (i - len) = m * (2 * len) + i - len by omega]

theorem scalarInvLayer_shift (len off : Nat) (hlen : 0 < len) (z zb f : Nat → BitVec 32)
    (hdvd : ∃ m, off = m * (2 * len)) (i : Nat) :
    scalarInvLayer len (fun b => z (off / (2 * len) + b)) (fun b => zb (off / (2 * len) + b))
      (fun j => f (off + j)) i =
    scalarInvLayer len z zb f (off + i) := by
  rcases hdvd with ⟨m, rfl⟩
  have h2l : 0 < 2 * len := by omega
  have hdiv : (m * (2 * len) + i) / (2 * len) = m + i / (2 * len) := by
    rw [Nat.mul_comm, Nat.mul_add_div h2l]
  have hmod : (m * (2 * len) + i) % (2 * len) = i % (2 * len) := by
    rw [Nat.mul_comm, Nat.mul_add_mod]
  have hdiv0 : m * (2 * len) / (2 * len) = m := Nat.mul_div_cancel m h2l
  unfold scalarInvLayer
  simp only [hdiv, hmod, hdiv0]
  by_cases hpos : i % (2 * len) < len
  · simp only [hpos, ↓reduceIte, Nat.add_assoc]
  · simp only [hpos, ↓reduceIte]
    have hge : len ≤ i := by
      have := Nat.div_add_mod i (2 * len); omega
    rw [show m * (2 * len) + (i - len) = m * (2 * len) + i - len by omega]

theorem scalarFwdLayer_congr {len : Nat} {z zb f g : Nat → BitVec 32}
    (h : ∀ j < 32, f j = g j) {i : Nat} (hi : i < 32) (hlen : len ≤ 8) (hdvd : 2 * len ∣ 32) :
    scalarFwdLayer len z zb f i = scalarFwdLayer len z zb g i := by
  unfold scalarFwdLayer
  by_cases hpos : i % (2 * len) < len
  · simp only [hpos, ↓reduceIte]
    have h1 : i + len < 32 := by
      rcases hdvd with ⟨q, hq⟩
      have hdiv_mod := Nat.div_add_mod i (2 * len)
      have hq_lt : i / (2 * len) < q := by
        by_contra hge
        have hle : q ≤ i / (2 * len) := by omega
        have hmul := Nat.mul_le_mul_left (2 * len) hle
        omega
      have hle1 : i / (2 * len) + 1 ≤ q := by omega
      have hmul1 := Nat.mul_le_mul_left (2 * len) hle1
      rw [Nat.mul_add, Nat.mul_one] at hmul1
      omega
    rw [h i hi, h (i + len) h1]
  · simp only [hpos, ↓reduceIte]
    have h1 : i - len < 32 := by omega
    rw [h (i - len) h1, h i hi]

theorem scalarInvLayer_congr {len : Nat} {z zb f g : Nat → BitVec 32}
    (h : ∀ j < 32, f j = g j) {i : Nat} (hi : i < 32) (hlen : len ≤ 8) (hdvd : 2 * len ∣ 32) :
    scalarInvLayer len z zb f i = scalarInvLayer len z zb g i := by
  unfold scalarInvLayer
  by_cases hpos : i % (2 * len) < len
  · simp only [hpos, ↓reduceIte]
    have h1 : i + len < 32 := by
      rcases hdvd with ⟨q, hq⟩
      have hdiv_mod := Nat.div_add_mod i (2 * len)
      have hq_lt : i / (2 * len) < q := by
        by_contra hge
        have hle : q ≤ i / (2 * len) := by omega
        have hmul := Nat.mul_le_mul_left (2 * len) hle
        omega
      have hle1 : i / (2 * len) + 1 ≤ q := by omega
      have hmul1 := Nat.mul_le_mul_left (2 * len) hle1
      rw [Nat.mul_add, Nat.mul_one] at hmul1
      omega
    rw [h i hi, h (i + len) h1]
  · simp only [hpos, ↓reduceIte]
    have h1 : i - len < 32 := by omega
    rw [h (i - len) h1, h i hi]

theorem range_next_usize_lt (iter : core.ops.range.Range Usize)
    (hlt : iter.start.val < iter.«end».val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter ⦃ res =>
      ∃ n : Usize, res = (some iter.start, { iter with start := n }) ∧ n.val = iter.start.val + 1 ⦄ := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.iter.range.UScalarStep.forward_checked core.cmp.PartialOrdUsize core.clone.CloneUsize
  have hmax : iter.start.val < UScalar.max .Usize := by scalar_tac
  simp [liftFun1, liftFun2, core.cmp.impls.PartialOrdUsize.lt, core.clone.impls.CloneUsize.clone,
    hlt, hmax, UScalar.ofNatCore_val_eq]

theorem range_next_usize_ge (iter : core.ops.range.Range Usize)
    (hge : ¬(iter.start.val < iter.«end».val)) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize iter ⦃ res =>
      res = (none, iter) ⦄ := by
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
    core.cmp.PartialOrdUsize
  simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt, hge]

theorem i32_bv_neg_of_val {a b : I32} (h : b.val = -a.val) : b.bv = -a.bv := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_neg]
  have ha : a.bv.toInt = a.val := rfl
  have hb : b.bv.toInt = b.val := rfl
  have hbm : -(2 ^ 31 : Int) ≤ b.val ∧ b.val < 2 ^ 31 := by
    have := b.hBounds; exact this
  rw [ha, hb, h, Int.bmod_eq_of_le (by omega) (by omega)]

/-! ### Forward 256-coeff loop specs -/

theorem fwd_short_pair_inner_spec
    (a b z4 z4q z5 z5q z6 z6q z7 z7q : __m512i)
    (z4f z4bf z5f z5bf z6f z6bf z7f z7bf : Nat → BitVec 32)
    (hz4 : ∀ l < 16, getLane z4.bits 32 l = z4f (fwdZ4Blk l))
    (hz4q : ∀ l < 16, getLane z4q.bits 32 l = z4bf (fwdZ4Blk l))
    (hz5 : ∀ l < 16, getLane z5.bits 32 l = z5f (fwdZ5Blk l))
    (hz5q : ∀ l < 16, getLane z5q.bits 32 l = z5bf (fwdZ5Blk l))
    (hz6 : ∀ l < 16, getLane z6.bits 32 l = z6f (fwdZ6Blk l))
    (hz6q : ∀ l < 16, getLane z6q.bits 32 l = z6bf (fwdZ6Blk l))
    (hz7 : ∀ l < 16, getLane z7.bits 32 l = z7f (fwdZ7Blk l))
    (hz7q : ∀ l < 16, getLane z7q.bits 32 l = z7bf (fwdZ7Blk l))
    (hfeat : target_feature_enabled "avx512f" = true) :
    let f0 : Nat → BitVec 32 := fun i => if i < 16 then getLane a.bits 32 i else getLane b.bits 32 (i - 16)
    let f4 := scalarFwdShort32 z4f z4bf z5f z5bf z6f z6bf z7f z7bf f0
    ml_dsa.ntt.kernel.avx512.fwd_short_pair_with a b z4 z4q z5 z5q z6 z6q z7 z7q ⦃ res =>
      (∀ i < 16, getLane res.1.bits 32 i = f4 i) ∧
      (∀ i < 16, getLane res.2.bits 32 i = f4 (16 + i)) ⦄ := by
  have h := fwd_short_pair_equiv_scalar a b z4 z4q z5 z5q z6 z6q z7 z7q
    z4f z4bf z5f z5bf z6f z6bf z7f z7bf hz4 hz4q hz5 hz5q hz6 hz6q hz7 hz7q hfeat
  unfold ml_dsa_avx512_fwd_short_pair at h
  simp [massert, hfeat] at h
  step with h as ⟨r, h1, h2⟩
  exact ⟨fun i hi => h1 ⟨i, hi⟩, fun i hi => h2 ⟨i, hi⟩⟩

private theorem inv_short_pair_inner_spec
    (a b z4 z4q z5 z5q z6 z6q z7 z7q : __m512i)
    (z4f z4bf z5f z5bf z6f z6bf z7f z7bf : Nat → BitVec 32)
    (hz4 : ∀ l < 16, getLane z4.bits 32 l = z4f (invZ4Blk l))
    (hz4q : ∀ l < 16, getLane z4q.bits 32 l = z4bf (invZ4Blk l))
    (hz5 : ∀ l < 16, getLane z5.bits 32 l = z5f (invZ5Blk l))
    (hz5q : ∀ l < 16, getLane z5q.bits 32 l = z5bf (invZ5Blk l))
    (hz6 : ∀ l < 16, getLane z6.bits 32 l = z6f (invZ6Blk l))
    (hz6q : ∀ l < 16, getLane z6q.bits 32 l = z6bf (invZ6Blk l))
    (hz7 : ∀ l < 16, getLane z7.bits 32 l = z7f (invZ7Blk l))
    (hz7q : ∀ l < 16, getLane z7q.bits 32 l = z7bf (invZ7Blk l))
    (hfeat : target_feature_enabled "avx512f" = true) :
    let f0 : Nat → BitVec 32 := fun i => if i < 16 then getLane a.bits 32 i else getLane b.bits 32 (i - 16)
    let g4 := scalarInvShort32 z4f z4bf z5f z5bf z6f z6bf z7f z7bf f0
    ml_dsa.ntt.kernel.avx512.inv_short_pair_with a b z4 z4q z5 z5q z6 z6q z7 z7q ⦃ res =>
      (∀ i < 16, getLane res.1.bits 32 i = g4 i) ∧
      (∀ i < 16, getLane res.2.bits 32 i = g4 (16 + i)) ⦄ := by
  have h := inv_short_pair_equiv_scalar a b z4 z4q z5 z5q z6 z6q z7 z7q
    z4f z4bf z5f z5bf z6f z6bf z7f z7bf hz4 hz4q hz5 hz5q hz6 hz6q hz7 hz7q hfeat
  unfold ml_dsa_avx512_inv_short_pair at h
  simp [massert, hfeat] at h
  step with h as ⟨r, h1, h2⟩
  exact ⟨fun i hi => h1 ⟨i, hi⟩, fun i hi => h2 ⟨i, hi⟩⟩

-- Specialize the shared register loops to the four extracted array adapters.
open ml_dsa.proof_harness.x86.avx512_ntt_256_regs

private abbrev fwdSource :=
  closure.Insts.CoreOpsFunctionFnPairShared0Array__m512i16Usize__m512i
private abbrev fwdScratch :=
  closure_1.Insts.CoreOpsFunctionFnPairShared0Array__m512i16Usize__m512i
private abbrev fwdStore :=
  closure_2.Insts.CoreOpsFunctionFnTupleArray__m512i16Usize__m512iArray__m512i16
private noncomputable abbrev fwdPair :=
  closure_3.Insts.CoreOpsFunctionFnTuple__m512i__m512iUsizePair__m512i__m512i

private theorem fwd_loop0_spec
    (z zb f0 : Nat → BitVec 32)
    (z0 z0b z1_0 z1_0b z1_1 z1_1b : I32)
    (hz0 : z0.bv = z 1) (hz0b : z0b.bv = zb 1)
    (hz10 : z1_0.bv = z 2) (hz10b : z1_0b.bv = zb 2)
    (hz11 : z1_1.bv = z 3) (hz11b : z1_1b.bv = zb 3)
    (hfeat : target_feature_enabled "avx512f" = true) :
    let f1 := scalarFwdLayer 128 (fun b => z (1 + b)) (fun b => zb (1 + b)) f0
    let f2 := scalarFwdLayer 64  (fun b => z (2 + b)) (fun b => zb (2 + b)) f1
    ∀ (rem : Nat) (s : Usize) (v : Aeneas.Std.Array __m512i 16#usize),
      s.val + rem = 4 →
      (∀ r (hr : r < 16) l (hl : l < 16),
        getLane (v.val[r]'(by rw [v.property]; scalar_tac)).bits 32 l =
          if r % 4 < s.val then f2 (16 * r + l) else f0 (16 * r + l)) →
      ml_dsa.ntt.kernel.avx512.ntt_256_regs_loop0 fwdSource fwdStore
        { start := s, «end» := 4#usize } v () () z0 z0b z1_0 z1_0b z1_1 z1_1b ⦃ out =>
          ∀ r (hr : r < 16) l (hl : l < 16),
            getLane (out.val[r]'(by rw [out.property]; scalar_tac)).bits 32 l = f2 (16 * r + l) ⦄ := by
  intro f1 f2 rem
  induction rem with
  | zero =>
    intro s v hs hinv
    unfold ml_dsa.ntt.kernel.avx512.ntt_256_regs_loop0 loop
      ml_dsa.ntt.kernel.avx512.ntt_256_regs_loop0.body
    step with range_next_usize_ge { start := s, «end» := 4#usize } (by scalar_tac) as ⟨r_res, hr_res⟩
    subst hr_res
    step*
  | succ rem ih =>
    intro s v hs hinv
    unfold ml_dsa.ntt.kernel.avx512.ntt_256_regs_loop0 loop
    have hbody : ml_dsa.ntt.kernel.avx512.ntt_256_regs_loop0.body fwdSource fwdStore () () z0 z0b z1_0 z1_0b z1_1 z1_1b
        { start := s, «end» := 4#usize } v ⦃ res =>
          ∃ s1 v1, res = .cont ({ start := s1, «end» := 4#usize }, v1) ∧ s1.val = s.val + 1 ∧
            ∀ r (hr : r < 16) l (hl : l < 16),
              getLane (v1.val[r]'(by rw [v1.property]; scalar_tac)).bits 32 l =
                if r % 4 < s1.val then f2 (16 * r + l) else f0 (16 * r + l) ⦄ := by
      unfold ml_dsa.ntt.kernel.avx512.ntt_256_regs_loop0.body
      simp only [fwdSource, fwdStore,
        closure.Insts.CoreOpsFunctionFnPairShared0Array__m512i16Usize__m512i,
        closure.Insts.CoreOpsFunctionFnPairShared0Array__m512i16Usize__m512i.call,
        closure_2.Insts.CoreOpsFunctionFnTupleArray__m512i16Usize__m512iArray__m512i16,
        closure_2.Insts.CoreOpsFunctionFnTupleArray__m512i16Usize__m512iArray__m512i16.call]
      step with range_next_usize_lt { start := s, «end» := 4#usize } (by scalar_tac) as ⟨o, iter1, next, ho, hiter1, hs1⟩
      subst ho; subst hiter1
      step*
      step with butterfly_splat_inner_spec s0 s2 z0 z0b hfeat as ⟨v0, v2, hv02⟩
      step with butterfly_splat_inner_spec s1 s3 z0 z0b hfeat as ⟨v1, v3, hv13⟩
      step with butterfly_splat_inner_spec v0 v1 z1_0 z1_0b hfeat as ⟨v01, v11, hv01⟩
      step with butterfly_splat_inner_spec v2 v3 z1_1 z1_1b hfeat as ⟨v21, v31, hv21⟩
      step*
      refine ⟨next, v7, rfl, hs1, fun r hr l hl => ?_⟩
      have hi0 : ∀ l < 16, getLane s0.bits 32 l = f0 (16 * s.val + l) := fun l hl => by
        rw [s0_post]; simpa [show ¬(s.val % 4 < s.val) by omega] using hinv s.val (by omega) l hl
      have hi1 : ∀ l < 16, getLane s2.bits 32 l = f0 (16 * (s.val + 8) + l) := fun l hl => by
        have h := hinv (s.val + 8) (by omega) l hl
        simp only [show ¬((s.val + 8) % 4 < s.val) by omega, ↓reduceIte] at h
        simp [s2_post, i2_post, h]
      have hi2 : ∀ l < 16, getLane s1.bits 32 l = f0 (16 * (s.val + 4) + l) := fun l hl => by
        have h := hinv (s.val + 4) (by omega) l hl
        simp only [show ¬((s.val + 4) % 4 < s.val) by omega, ↓reduceIte] at h
        simp [s1_post, i1_post, h]
      have hi3 : ∀ l < 16, getLane s3.bits 32 l = f0 (16 * (s.val + 12) + l) := fun l hl => by
        have h := hinv (s.val + 12) (by omega) l hl
        simp only [show ¬((s.val + 12) % 4 < s.val) by omega, ↓reduceIte] at h
        simp [s3_post, i3_post, h]
      have hv0_eq : getLane v0.bits 32 l = f1 (16 * s.val + l) := by
        rw [(hv02 l hl).1, hi0 l hl, hi1 l hl, hz0, hz0b]
        simp [f1, scalarFwdLayer, show (16 * s.val + l) / 256 = 0 by omega,
              show (16 * s.val + l) % 256 < 128 by omega,
              show 16 * s.val + l + 128 = 16 * (s.val + 8) + l by omega]
      have hv2_eq : getLane v2.bits 32 l = f1 (16 * (s.val + 8) + l) := by
        rw [(hv02 l hl).2, hi0 l hl, hi1 l hl, hz0, hz0b]
        simp [f1, scalarFwdLayer, show (16 * (s.val + 8) + l) / 256 = 0 by omega,
              show ¬((16 * (s.val + 8) + l) % 256 < 128) by omega,
              show 16 * (s.val + 8) + l - 128 = 16 * s.val + l by omega]
      have hv1_eq : getLane v1.bits 32 l = f1 (16 * (s.val + 4) + l) := by
        rw [(hv13 l hl).1, hi2 l hl, hi3 l hl, hz0, hz0b]
        simp [f1, scalarFwdLayer, show (16 * (s.val + 4) + l) / 256 = 0 by omega,
              show (16 * (s.val + 4) + l) % 256 < 128 by omega,
              show 16 * (s.val + 4) + l + 128 = 16 * (s.val + 12) + l by omega]
      have hv3_eq : getLane v3.bits 32 l = f1 (16 * (s.val + 12) + l) := by
        rw [(hv13 l hl).2, hi2 l hl, hi3 l hl, hz0, hz0b]
        simp [f1, scalarFwdLayer, show (16 * (s.val + 12) + l) / 256 = 0 by omega,
              show ¬((16 * (s.val + 12) + l) % 256 < 128) by omega,
              show 16 * (s.val + 12) + l - 128 = 16 * (s.val + 4) + l by omega]
      by_cases hr3 : r = s.val + 12
      · subst hr3
        simp only [v7_post, Array.set_val_eq, i3_post, List.getElem_set_self,
                   show (s.val + 12) % 4 < next.val by omega, ↓reduceIte]
        rw [(hv21 l hl).2, hv2_eq, hv3_eq, hz11, hz11b]
        simp [f2, scalarFwdLayer, show (16 * (s.val + 12) + l) / 128 = 1 by omega,
              show ¬((16 * (s.val + 12) + l) % 128 < 64) by omega,
              show 16 * (s.val + 12) + l - 64 = 16 * (s.val + 8) + l by omega]
      · by_cases hr1 : r = s.val + 8
        · subst hr1
          simp only [v7_post, v6_post, Array.set_val_eq, List.getElem_set_ne (show i3.val ≠ s.val + 8 by omega),
                     i2_post, List.getElem_set_self, show (s.val + 8) % 4 < next.val by omega, ↓reduceIte]
          rw [(hv21 l hl).1, hv2_eq, hv3_eq, hz11, hz11b]
          simp [f2, scalarFwdLayer, show (16 * (s.val + 8) + l) / 128 = 1 by omega,
                show (16 * (s.val + 8) + l) % 128 < 64 by omega,
                show 16 * (s.val + 8) + l + 64 = 16 * (s.val + 12) + l by omega]
        · by_cases hr2 : r = s.val + 4
          · subst hr2
            simp only [v7_post, v6_post, v5_post, Array.set_val_eq,
                       List.getElem_set_ne (show i3.val ≠ s.val + 4 by omega),
                       List.getElem_set_ne (show i2.val ≠ s.val + 4 by omega),
                       i1_post, List.getElem_set_self, show (s.val + 4) % 4 < next.val by omega, ↓reduceIte]
            rw [(hv01 l hl).2, hv0_eq, hv1_eq, hz10, hz10b]
            simp [f2, scalarFwdLayer, show (16 * (s.val + 4) + l) / 128 = 0 by omega,
                  show ¬((16 * (s.val + 4) + l) % 128 < 64) by omega,
                  show 16 * (s.val + 4) + l - 64 = 16 * s.val + l by omega]
          · by_cases hr0 : r = s.val
            · subst hr0
              simp only [v7_post, v6_post, v5_post, v4_post, Array.set_val_eq,
                         List.getElem_set_ne (show i3.val ≠ s.val by omega),
                         List.getElem_set_ne (show i2.val ≠ s.val by omega),
                         List.getElem_set_ne (show i1.val ≠ s.val by omega),
                         List.getElem_set_self, show s.val % 4 < next.val by omega, ↓reduceIte]
              rw [(hv01 l hl).1, hv0_eq, hv1_eq, hz10, hz10b]
              simp [f2, scalarFwdLayer, show (16 * s.val + l) / 128 = 0 by omega,
                    show (16 * s.val + l) % 128 < 64 by omega,
                    show 16 * s.val + l + 64 = 16 * (s.val + 4) + l by omega]
            · simp only [v7_post, v6_post, v5_post, v4_post, Array.set_val_eq,
                         List.getElem_set_ne (show i3.val ≠ r by omega),
                         List.getElem_set_ne (show i2.val ≠ r by omega),
                         List.getElem_set_ne (show i1.val ≠ r by omega),
                         List.getElem_set_ne (show s.val ≠ r by omega)]
              rw [hinv r hr l hl]
              have hiff : r % 4 < next.val ↔ r % 4 < s.val := by omega
              simp only [hiff]
    apply WP.spec_bind hbody
    intro res ⟨next, v1, hres, hs1, hinv1⟩
    rw [hres]
    exact ih next v1 (by omega) hinv1

set_option maxHeartbeats 400000 in
private theorem fwd_loop1_spec
    (z zb f0 : Nat → BitVec 32)
    (z_long zb_long : Aeneas.Std.Array I32 16#usize)
    (z4 z4q z5 z5q z6 z6q z7 z7q : Aeneas.Std.Array __m512i 8#usize)
    (hz_long : ∀ j (hj : j < 16), (z_long.val[j]'(by rw [z_long.property]; scalar_tac)).bv = z j)
    (hzb_long : ∀ j (hj : j < 16), (zb_long.val[j]'(by rw [zb_long.property]; scalar_tac)).bv = zb j)
    (hz4 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z4.val[k]'(by rw [z4.property]; scalar_tac)).bits 32 l = z (16 + 2 * k + fwdZ4Blk l))
    (hz4q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z4q.val[k]'(by rw [z4q.property]; scalar_tac)).bits 32 l = zb (16 + 2 * k + fwdZ4Blk l))
    (hz5 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z5.val[k]'(by rw [z5.property]; scalar_tac)).bits 32 l = z (32 + 4 * k + fwdZ5Blk l))
    (hz5q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z5q.val[k]'(by rw [z5q.property]; scalar_tac)).bits 32 l = zb (32 + 4 * k + fwdZ5Blk l))
    (hz6 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z6.val[k]'(by rw [z6.property]; scalar_tac)).bits 32 l = z (64 + 8 * k + fwdZ6Blk l))
    (hz6q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z6q.val[k]'(by rw [z6q.property]; scalar_tac)).bits 32 l = zb (64 + 8 * k + fwdZ6Blk l))
    (hz7 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z7.val[k]'(by rw [z7.property]; scalar_tac)).bits 32 l = z (128 + 16 * k + fwdZ7Blk l))
    (hz7q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z7q.val[k]'(by rw [z7q.property]; scalar_tac)).bits 32 l = zb (128 + 16 * k + fwdZ7Blk l))
    (hfeat : target_feature_enabled "avx512f" = true) :
    let f1 := scalarFwdLayer 128 (fun b => z (1 + b)) (fun b => zb (1 + b)) f0
    let f2 := scalarFwdLayer 64  (fun b => z (2 + b)) (fun b => zb (2 + b)) f1
    ∀ (rem : Nat) (s : Usize) (v : Aeneas.Std.Array __m512i 16#usize),
      s.val + rem = 4 →
      (∀ r (hr : r < 16) l (hl : l < 16),
        getLane (v.val[r]'(by rw [v.property]; scalar_tac)).bits 32 l =
          if r / 4 < s.val then scalarFwdNtt256 z zb f0 (16 * r + l) else f2 (16 * r + l)) →
      ml_dsa.ntt.kernel.avx512.ntt_256_regs_loop1 true fwdScratch fwdStore fwdPair
        { start := s, «end» := 4#usize } v () () z_long zb_long (z4, z4q, z5, z5q, z6, z6q, z7, z7q) ⦃ out =>
          ∀ r (hr : r < 16) l (hl : l < 16),
            getLane (out.val[r]'(by rw [out.property]; scalar_tac)).bits 32 l =
              scalarFwdNtt256 z zb f0 (16 * r + l) ⦄ := by
  intro f1 f2 rem
  induction rem with
  | zero =>
    intro s v hs hinv
    unfold ml_dsa.ntt.kernel.avx512.ntt_256_regs_loop1 loop
      ml_dsa.ntt.kernel.avx512.ntt_256_regs_loop1.body
    step with range_next_usize_ge { start := s, «end» := 4#usize } (by scalar_tac) as ⟨r_res, hr_res⟩
    subst hr_res
    step*
    intro r hr l hl
    simpa [show r / 4 < s.val by omega] using hinv r hr l hl
  | succ rem ih =>
    intro s v hs hinv
    unfold ml_dsa.ntt.kernel.avx512.ntt_256_regs_loop1 loop
    set f3 := scalarFwdLayer 32 (fun b => z (4 + b)) (fun b => zb (4 + b)) f2
    set f4 := scalarFwdLayer 16 (fun b => z (8 + b)) (fun b => zb (8 + b)) f3
    set f5 := scalarFwdLayer 8  (fun b => z (16 + b)) (fun b => zb (16 + b)) f4
    set f6 := scalarFwdLayer 4  (fun b => z (32 + b)) (fun b => zb (32 + b)) f5
    set f7 := scalarFwdLayer 2  (fun b => z (64 + b)) (fun b => zb (64 + b)) f6
    set f8 := scalarFwdLayer 1  (fun b => z (128 + b)) (fun b => zb (128 + b)) f7
    have hshort_eq : ∀ (k : Nat) (hk : k < 8) (a b : __m512i),
        (∀ l < 16, getLane a.bits 32 l = f4 (32 * k + l)) →
        (∀ l < 16, getLane b.bits 32 l = f4 (32 * k + 16 + l)) →
        ∀ j < 32,
          scalarFwdShort32
            (fun b => z (16 + 2 * k + b)) (fun b => zb (16 + 2 * k + b))
            (fun b => z (32 + 4 * k + b)) (fun b => zb (32 + 4 * k + b))
            (fun b => z (64 + 8 * k + b)) (fun b => zb (64 + 8 * k + b))
            (fun b => z (128 + 16 * k + b)) (fun b => zb (128 + 16 * k + b))
            (fun i => if i < 16 then getLane a.bits 32 i else getLane b.bits 32 (i - 16)) j =
          f8 (32 * k + j) := by
      intro k hk a b ha hb j hj
      have h0 : ∀ i < 32, (if i < 16 then getLane a.bits 32 i else getLane b.bits 32 (i - 16)) = f4 (32 * k + i) := by
        intro i hi; by_cases h16 : i < 16
        · simp [h16, ha i h16]
        · simp [h16, hb (i - 16) (by omega), show 32 * k + 16 + (i - 16) = 32 * k + i by omega]
      unfold scalarFwdShort32
      have hL4 : ∀ i < 32,
          scalarFwdLayer 8 (fun b => z (16 + 2 * k + b)) (fun b => zb (16 + 2 * k + b))
            (fun i => if i < 16 then getLane a.bits 32 i else getLane b.bits 32 (i - 16)) i = f5 (32 * k + i) := by
        intro i hi
        rw [scalarFwdLayer_congr h0 hi (by decide) (by decide)]
        simpa [f5, Nat.add_assoc, show 32 * k / 16 = 2 * k by omega] using
          scalarFwdLayer_shift 8 (32 * k) (by decide) (fun b => z (16 + b)) (fun b => zb (16 + b)) f4 ⟨2 * k, by omega⟩ i
      have hL5 : ∀ i < 32,
          scalarFwdLayer 4 (fun b => z (32 + 4 * k + b)) (fun b => zb (32 + 4 * k + b))
            (scalarFwdLayer 8 (fun b => z (16 + 2 * k + b)) (fun b => zb (16 + 2 * k + b))
              (fun i => if i < 16 then getLane a.bits 32 i else getLane b.bits 32 (i - 16))) i = f6 (32 * k + i) := by
        intro i hi
        rw [scalarFwdLayer_congr hL4 hi (by decide) (by decide)]
        simpa [f6, Nat.add_assoc, show 32 * k / 8 = 4 * k by omega] using
          scalarFwdLayer_shift 4 (32 * k) (by decide) (fun b => z (32 + b)) (fun b => zb (32 + b)) f5 ⟨4 * k, by omega⟩ i
      have hL6 : ∀ i < 32,
          scalarFwdLayer 2 (fun b => z (64 + 8 * k + b)) (fun b => zb (64 + 8 * k + b))
            (scalarFwdLayer 4 (fun b => z (32 + 4 * k + b)) (fun b => zb (32 + 4 * k + b))
              (scalarFwdLayer 8 (fun b => z (16 + 2 * k + b)) (fun b => zb (16 + 2 * k + b))
                (fun i => if i < 16 then getLane a.bits 32 i else getLane b.bits 32 (i - 16)))) i = f7 (32 * k + i) := by
        intro i hi
        rw [scalarFwdLayer_congr hL5 hi (by decide) (by decide)]
        simpa [f7, Nat.add_assoc, show 32 * k / 4 = 8 * k by omega] using
          scalarFwdLayer_shift 2 (32 * k) (by decide) (fun b => z (64 + b)) (fun b => zb (64 + b)) f6 ⟨8 * k, by omega⟩ i
      rw [scalarFwdLayer_congr hL6 hj (by decide) (by decide)]
      simpa [f8, Nat.add_assoc, show 32 * k / 2 = 16 * k by omega] using
        scalarFwdLayer_shift 1 (32 * k) (by decide) (fun b => z (128 + b)) (fun b => zb (128 + b)) f7 ⟨16 * k, by omega⟩ j
    have hbody : ml_dsa.ntt.kernel.avx512.ntt_256_regs_loop1.body true fwdScratch fwdStore fwdPair
        () () z_long zb_long (z4, z4q, z5, z5q, z6, z6q, z7, z7q)
        { start := s, «end» := 4#usize } v ⦃ res =>
          ∃ s1 v1, res = .cont ({ start := s1, «end» := 4#usize }, v1) ∧ s1.val = s.val + 1 ∧
            ∀ r (hr : r < 16) l (hl : l < 16),
              getLane (v1.val[r]'(by rw [v1.property]; scalar_tac)).bits 32 l =
                if r / 4 < s1.val then scalarFwdNtt256 z zb f0 (16 * r + l) else f2 (16 * r + l) ⦄ := by
      unfold ml_dsa.ntt.kernel.avx512.ntt_256_regs_loop1.body
      simp only [fwdScratch, fwdStore, fwdPair, ↓reduceIte, bind_assoc_eq, bind_tc_ok,
        closure_1.Insts.CoreOpsFunctionFnPairShared0Array__m512i16Usize__m512i,
        closure_1.Insts.CoreOpsFunctionFnPairShared0Array__m512i16Usize__m512i.call,
        closure_2.Insts.CoreOpsFunctionFnTupleArray__m512i16Usize__m512iArray__m512i16,
        closure_2.Insts.CoreOpsFunctionFnTupleArray__m512i16Usize__m512iArray__m512i16.call,
        closure_3.Insts.CoreOpsFunctionFnTuple__m512i__m512iUsizePair__m512i__m512i,
        closure_3.Insts.CoreOpsFunctionFnTuple__m512i__m512iUsizePair__m512i__m512i.call]
      step with range_next_usize_lt { start := s, «end» := 4#usize } (by scalar_tac) as ⟨o, iter1, s1, ho, hiter1, hs1⟩
      subst ho; subst hiter1
      step*
      step with butterfly_splat_inner_spec a0 a2 z2 z2b hfeat as ⟨a01, a21, ha02⟩
      step with butterfly_splat_inner_spec a1 a3 z2 z2b hfeat as ⟨a11, a31, ha13⟩
      step*
      step with butterfly_splat_inner_spec a01 a11 i5 i6 hfeat as ⟨a02, a12, ha01⟩
      step as ⟨mi, mi_post⟩
      step as ⟨mi1, mi1_post⟩
      step as ⟨mi2, mi2_post⟩
      step as ⟨mi3, mi3_post⟩
      step as ⟨mi4, mi4_post⟩
      step as ⟨mi5, mi5_post⟩
      step as ⟨mi6, mi6_post⟩
      step as ⟨mi7, mi7_post⟩
      step with fwd_short_pair_inner_spec a02 a12 mi mi1 mi2 mi3 mi4 mi5 mi6 mi7
        (fun b => z (16 + 2 * k0.val + b)) (fun b => zb (16 + 2 * k0.val + b))
        (fun b => z (32 + 4 * k0.val + b)) (fun b => zb (32 + 4 * k0.val + b))
        (fun b => z (64 + 8 * k0.val + b)) (fun b => zb (64 + 8 * k0.val + b))
        (fun b => z (128 + 16 * k0.val + b)) (fun b => zb (128 + 16 * k0.val + b))
        (fun l hl => by rw [mi_post]; exact hz4 k0.val (by omega) l hl)
        (fun l hl => by rw [mi1_post]; exact hz4q k0.val (by omega) l hl)
        (fun l hl => by rw [mi2_post]; exact hz5 k0.val (by omega) l hl)
        (fun l hl => by rw [mi3_post]; exact hz5q k0.val (by omega) l hl)
        (fun l hl => by rw [mi4_post]; exact hz6 k0.val (by omega) l hl)
        (fun l hl => by rw [mi5_post]; exact hz6q k0.val (by omega) l hl)
        (fun l hl => by rw [mi6_post]; exact hz7 k0.val (by omega) l hl)
        (fun l hl => by rw [mi7_post]; exact hz7q k0.val (by omega) l hl)
        hfeat as ⟨a03, a13, ha03, ha13_s⟩
      step with reduce_inner_spec a03 hfeat as ⟨mi8, hmi8⟩
      step with canonical_inner_spec mi8 hfeat as ⟨a04, ha04⟩
      step with reduce_inner_spec a13 hfeat as ⟨mi9, hmi9⟩
      step with canonical_inner_spec mi9 hfeat as ⟨a14, ha14⟩
      step*
      step with butterfly_splat_inner_spec a21 a31 i8 i9 hfeat as ⟨a22, a32, ha23⟩
      step as ⟨mi10, mi10_post⟩
      step as ⟨mi11, mi11_post⟩
      step as ⟨mi12, mi12_post⟩
      step as ⟨mi13, mi13_post⟩
      step as ⟨mi14, mi14_post⟩
      step as ⟨mi15, mi15_post⟩
      step as ⟨mi16, mi16_post⟩
      step as ⟨mi17, mi17_post⟩
      step with fwd_short_pair_inner_spec a22 a32 mi10 mi11 mi12 mi13 mi14 mi15 mi16 mi17
        (fun b => z (16 + 2 * k1.val + b)) (fun b => zb (16 + 2 * k1.val + b))
        (fun b => z (32 + 4 * k1.val + b)) (fun b => zb (32 + 4 * k1.val + b))
        (fun b => z (64 + 8 * k1.val + b)) (fun b => zb (64 + 8 * k1.val + b))
        (fun b => z (128 + 16 * k1.val + b)) (fun b => zb (128 + 16 * k1.val + b))
        (fun l hl => by rw [mi10_post]; exact hz4 k1.val (by omega) l hl)
        (fun l hl => by rw [mi11_post]; exact hz4q k1.val (by omega) l hl)
        (fun l hl => by rw [mi12_post]; exact hz5 k1.val (by omega) l hl)
        (fun l hl => by rw [mi13_post]; exact hz5q k1.val (by omega) l hl)
        (fun l hl => by rw [mi14_post]; exact hz6 k1.val (by omega) l hl)
        (fun l hl => by rw [mi15_post]; exact hz6q k1.val (by omega) l hl)
        (fun l hl => by rw [mi16_post]; exact hz7 k1.val (by omega) l hl)
        (fun l hl => by rw [mi17_post]; exact hz7q k1.val (by omega) l hl)
        hfeat as ⟨a23, a33, ha23_s, ha33_s⟩
      step with reduce_inner_spec a23 hfeat as ⟨mi18, hmi18⟩
      step with canonical_inner_spec mi18 hfeat as ⟨a24, ha24⟩
      step with reduce_inner_spec a33 hfeat as ⟨mi19, hmi19⟩
      step with canonical_inner_spec mi19 hfeat as ⟨a34, ha34⟩
      step*
      have ha0_f2 : ∀ l < 16, getLane a0.bits 32 l = f2 (16 * (4 * s.val) + l) := fun l hl => by
        rw [a0_post]; simpa [base_post, show ¬((4 * s.val) / 4 < s.val) by omega] using hinv (4 * s.val) (by omega) l hl
      have ha1_f2 : ∀ l < 16, getLane a1.bits 32 l = f2 (16 * (4 * s.val + 1) + l) := fun l hl => by
        rw [a1_post]; simpa [i_post, base_post, show ¬((4 * s.val + 1) / 4 < s.val) by omega] using hinv (4 * s.val + 1) (by omega) l hl
      have ha2_f2 : ∀ l < 16, getLane a2.bits 32 l = f2 (16 * (4 * s.val + 2) + l) := fun l hl => by
        rw [a2_post]; simpa [i1_post, base_post, show ¬((4 * s.val + 2) / 4 < s.val) by omega] using hinv (4 * s.val + 2) (by omega) l hl
      have ha3_f2 : ∀ l < 16, getLane a3.bits 32 l = f2 (16 * (4 * s.val + 3) + l) := fun l hl => by
        rw [a3_post]; simpa [i2_post, base_post, show ¬((4 * s.val + 3) / 4 < s.val) by omega] using hinv (4 * s.val + 3) (by omega) l hl
      have hz2_eq : z2.bv = z (4 + s.val) := by rw [z2_post]; simpa [i3_post] using hz_long (4 + s.val) (by omega)
      have hz2b_eq : z2b.bv = zb (4 + s.val) := by rw [z2b_post]; simpa [i3_post] using hzb_long (4 + s.val) (by omega)
      have ha01_f3 : ∀ l < 16, getLane a01.bits 32 l = f3 (16 * (4 * s.val) + l) := fun l hl => by
        rw [(ha02 l hl).1, ha0_f2 l hl, ha2_f2 l hl, hz2_eq, hz2b_eq]
        simp [f3, scalarFwdLayer, show (16 * (4 * s.val) + l) / 64 = s.val by omega,
              show (16 * (4 * s.val) + l) % 64 < 32 by omega,
              show 16 * (4 * s.val) + l + 32 = 16 * (4 * s.val + 2) + l by omega]
      have ha21_f3 : ∀ l < 16, getLane a21.bits 32 l = f3 (16 * (4 * s.val + 2) + l) := fun l hl => by
        rw [(ha02 l hl).2, ha0_f2 l hl, ha2_f2 l hl, hz2_eq, hz2b_eq]
        simp [f3, scalarFwdLayer, show (16 * (4 * s.val + 2) + l) / 64 = s.val by omega,
              show ¬((16 * (4 * s.val + 2) + l) % 64 < 32) by omega,
              show 16 * (4 * s.val + 2) + l - 32 = 16 * (4 * s.val) + l by omega]
      have ha11_f3 : ∀ l < 16, getLane a11.bits 32 l = f3 (16 * (4 * s.val + 1) + l) := fun l hl => by
        rw [(ha13 l hl).1, ha1_f2 l hl, ha3_f2 l hl, hz2_eq, hz2b_eq]
        simp [f3, scalarFwdLayer, show (16 * (4 * s.val + 1) + l) / 64 = s.val by omega,
              show (16 * (4 * s.val + 1) + l) % 64 < 32 by omega,
              show 16 * (4 * s.val + 1) + l + 32 = 16 * (4 * s.val + 3) + l by omega]
      have ha31_f3 : ∀ l < 16, getLane a31.bits 32 l = f3 (16 * (4 * s.val + 3) + l) := fun l hl => by
        rw [(ha13 l hl).2, ha1_f2 l hl, ha3_f2 l hl, hz2_eq, hz2b_eq]
        simp [f3, scalarFwdLayer, show (16 * (4 * s.val + 3) + l) / 64 = s.val by omega,
              show ¬((16 * (4 * s.val + 3) + l) % 64 < 32) by omega,
              show 16 * (4 * s.val + 3) + l - 32 = 16 * (4 * s.val + 1) + l by omega]
      have hi5_eq : i5.bv = z (8 + k0.val) := by rw [i5_post]; simpa [i4_post] using hz_long (8 + k0.val) (by omega)
      have hi6_eq : i6.bv = zb (8 + k0.val) := by rw [i6_post]; simpa [i4_post] using hzb_long (8 + k0.val) (by omega)
      have hi8_eq : i8.bv = z (8 + k1.val) := by rw [i8_post]; simpa [i7_post] using hz_long (8 + k1.val) (by omega)
      have hi9_eq : i9.bv = zb (8 + k1.val) := by rw [i9_post]; simpa [i7_post] using hzb_long (8 + k1.val) (by omega)
      have ha02_f4 : ∀ l < 16, getLane a02.bits 32 l = f4 (32 * k0.val + l) := fun l hl => by
        rw [(ha01 l hl).1, ha01_f3 l hl, ha11_f3 l hl, hi5_eq, hi6_eq, k0_post,
            show 32 * (2 * s.val) + l = 16 * (4 * s.val) + l by omega]
        simp [f4, scalarFwdLayer, show (16 * (4 * s.val) + l) / 32 = 2 * s.val by omega,
              show (16 * (4 * s.val) + l) % 32 < 16 by omega,
              show 16 * (4 * s.val) + l + 16 = 16 * (4 * s.val + 1) + l by omega]
      have ha12_f4 : ∀ l < 16, getLane a12.bits 32 l = f4 (32 * k0.val + 16 + l) := fun l hl => by
        rw [(ha01 l hl).2, ha01_f3 l hl, ha11_f3 l hl, hi5_eq, hi6_eq, k0_post,
            show 32 * (2 * s.val) + 16 + l = 16 * (4 * s.val + 1) + l by omega]
        simp [f4, scalarFwdLayer, show (16 * (4 * s.val + 1) + l) / 32 = 2 * s.val by omega,
              show ¬((16 * (4 * s.val + 1) + l) % 32 < 16) by omega,
              show 16 * (4 * s.val + 1) + l - 16 = 16 * (4 * s.val) + l by omega]
      have ha22_f4 : ∀ l < 16, getLane a22.bits 32 l = f4 (32 * k1.val + l) := fun l hl => by
        rw [(ha23 l hl).1, ha21_f3 l hl, ha31_f3 l hl, hi8_eq, hi9_eq, k1_post, k0_post,
            show 32 * (2 * s.val + 1) + l = 16 * (4 * s.val + 2) + l by omega]
        simp [f4, scalarFwdLayer, show (16 * (4 * s.val + 2) + l) / 32 = 2 * s.val + 1 by omega,
              show (16 * (4 * s.val + 2) + l) % 32 < 16 by omega,
              show 16 * (4 * s.val + 2) + l + 16 = 16 * (4 * s.val + 3) + l by omega]
      have ha32_f4 : ∀ l < 16, getLane a32.bits 32 l = f4 (32 * k1.val + 16 + l) := fun l hl => by
        rw [(ha23 l hl).2, ha21_f3 l hl, ha31_f3 l hl, hi8_eq, hi9_eq, k1_post, k0_post,
            show 32 * (2 * s.val + 1) + 16 + l = 16 * (4 * s.val + 3) + l by omega]
        simp [f4, scalarFwdLayer, show (16 * (4 * s.val + 3) + l) / 32 = 2 * s.val + 1 by omega,
              show ¬((16 * (4 * s.val + 3) + l) % 32 < 16) by omega,
              show 16 * (4 * s.val + 3) + l - 16 = 16 * (4 * s.val + 2) + l by omega]
      have hf8_eq : ∀ j, canonicalLane (reduceLane (f8 j)) = scalarFwdNtt256 z zb f0 j := fun _ => rfl
      refine ⟨s1, v4, rfl, hs1, fun r hr l hl => ?_⟩
      by_cases hr3 : r = 4 * s.val + 3
      · subst hr3
        simp only [v4_post, Array.set_val_eq, i2_post, base_post, List.getElem_set_self,
                   show (4 * s.val + 3) / 4 < s1.val by omega, ↓reduceIte]
        rw [ha34 l hl, hmi19 l hl, ha33_s l hl, hshort_eq k1.val (by omega) a22 a32 ha22_f4 ha32_f4 (16 + l) (by omega),
            show 32 * k1.val + (16 + l) = 16 * (4 * s.val + 3) + l by omega, hf8_eq]
      · by_cases hr2 : r = 4 * s.val + 2
        · subst hr2
          simp only [v4_post, v3_post, Array.set_val_eq,
                     List.getElem_set_ne (show i2.val ≠ 4 * s.val + 2 by omega),
                     i1_post, base_post, List.getElem_set_self,
                     show (4 * s.val + 2) / 4 < s1.val by omega, ↓reduceIte]
          rw [ha24 l hl, hmi18 l hl, ha23_s l hl, hshort_eq k1.val (by omega) a22 a32 ha22_f4 ha32_f4 l (by omega),
              show 32 * k1.val + l = 16 * (4 * s.val + 2) + l by omega, hf8_eq]
        · by_cases hr1 : r = 4 * s.val + 1
          · subst hr1
            simp only [v4_post, v3_post, v2_post, Array.set_val_eq,
                       List.getElem_set_ne (show i2.val ≠ 4 * s.val + 1 by omega),
                       List.getElem_set_ne (show i1.val ≠ 4 * s.val + 1 by omega),
                       i_post, base_post, List.getElem_set_self,
                       show (4 * s.val + 1) / 4 < s1.val by omega, ↓reduceIte]
            rw [ha14 l hl, hmi9 l hl, ha13_s l hl, hshort_eq k0.val (by omega) a02 a12 ha02_f4 ha12_f4 (16 + l) (by omega),
                show 32 * k0.val + (16 + l) = 16 * (4 * s.val + 1) + l by omega, hf8_eq]
          · by_cases hr0 : r = 4 * s.val
            · subst hr0
              simp only [v4_post, v3_post, v2_post, v1_post, Array.set_val_eq,
                         List.getElem_set_ne (show i2.val ≠ 4 * s.val by omega),
                         List.getElem_set_ne (show i1.val ≠ 4 * s.val by omega),
                         List.getElem_set_ne (show i.val ≠ 4 * s.val by omega),
                         base_post, List.getElem_set_self,
                         show (4 * s.val) / 4 < s1.val by omega, ↓reduceIte]
              rw [ha04 l hl, hmi8 l hl, ha03 l hl, hshort_eq k0.val (by omega) a02 a12 ha02_f4 ha12_f4 l (by omega),
                  show 32 * k0.val + l = 16 * (4 * s.val) + l by omega, hf8_eq]
            · simp only [v4_post, v3_post, v2_post, v1_post, Array.set_val_eq,
                         List.getElem_set_ne (show i2.val ≠ r by omega),
                         List.getElem_set_ne (show i1.val ≠ r by omega),
                         List.getElem_set_ne (show i.val ≠ r by omega),
                         List.getElem_set_ne (show base.val ≠ r by omega)]
              rw [hinv r hr l hl]
              have hiff : r / 4 < s1.val ↔ r / 4 < s.val := by omega
              simp only [hiff]
    apply WP.spec_bind hbody
    intro res ⟨s1, v1, hres, hs1, hinv1⟩
    rw [hres]
    exact ih s1 v1 (by omega) hinv1

/-- **Live MIR equivalence of full 256-coefficient forward AVX-512F NTT (`ml_dsa_avx512_ntt_256`):**
    for any 256 coefficients packed in 16 ZMM registers `v` and twiddle tables matching
    `ZETAS_STD` / `build_short_tables(false)`, `ml_dsa_avx512_ntt_256` produces the exact same
    256 canonicalized coefficients as `scalarFwdNtt256`. -/
theorem avx512_ntt_256_equiv_scalar
    (v : Aeneas.Std.Array __m512i 16#usize)
    (z_long zb_long : Aeneas.Std.Array I32 16#usize)
    (z4 z4q z5 z5q z6 z6q z7 z7q : Aeneas.Std.Array __m512i 8#usize)
    (z zb : Nat → BitVec 32)
    (hz_long : ∀ j (hj : j < 16), (z_long.val[j]'(by rw [z_long.property]; scalar_tac)).bv = z j)
    (hzb_long : ∀ j (hj : j < 16), (zb_long.val[j]'(by rw [zb_long.property]; scalar_tac)).bv = zb j)
    (hz4 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z4.val[k]'(by rw [z4.property]; scalar_tac)).bits 32 l = z (16 + 2 * k + fwdZ4Blk l))
    (hz4q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z4q.val[k]'(by rw [z4q.property]; scalar_tac)).bits 32 l = zb (16 + 2 * k + fwdZ4Blk l))
    (hz5 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z5.val[k]'(by rw [z5.property]; scalar_tac)).bits 32 l = z (32 + 4 * k + fwdZ5Blk l))
    (hz5q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z5q.val[k]'(by rw [z5q.property]; scalar_tac)).bits 32 l = zb (32 + 4 * k + fwdZ5Blk l))
    (hz6 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z6.val[k]'(by rw [z6.property]; scalar_tac)).bits 32 l = z (64 + 8 * k + fwdZ6Blk l))
    (hz6q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z6q.val[k]'(by rw [z6q.property]; scalar_tac)).bits 32 l = zb (64 + 8 * k + fwdZ6Blk l))
    (hz7 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z7.val[k]'(by rw [z7.property]; scalar_tac)).bits 32 l = z (128 + 16 * k + fwdZ7Blk l))
    (hz7q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z7q.val[k]'(by rw [z7q.property]; scalar_tac)).bits 32 l = zb (128 + 16 * k + fwdZ7Blk l))
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa_avx512_ntt_256 v z_long zb_long z4 z4q z5 z5q z6 z6q z7 z7q ⦃ out =>
      ∀ i < 256, polyOfRegs out i = scalarFwdNtt256 z zb (polyOfRegs v) i ⦄ := by
  unfold ml_dsa_avx512_ntt_256 ml_dsa.proof_harness.x86.avx512_ntt_256_regs
    ml_dsa.ntt.kernel.avx512.ntt_256_regs
  simp only [massert, hfeat, ↓reduceIte, bind_tc_ok]
  step*
  have hl0 := fwd_loop0_spec z zb (polyOfRegs v) z0 z0b z1_0 z1_0b z1_1 z1_1b
    (by rw [z0_post]; exact hz_long 1 (by decide))
    (by rw [z0b_post]; exact hzb_long 1 (by decide))
    (by rw [z1_0_post]; exact hz_long 2 (by decide))
    (by rw [z1_0b_post]; exact hzb_long 2 (by decide))
    (by rw [z1_1_post]; exact hz_long 3 (by decide))
    (by rw [z1_1b_post]; exact hzb_long 3 (by decide))
    hfeat 4 0#usize v (by decide)
    (fun r hr l hl => by
      simp only [show ¬(r % 4 < (0#usize).val) by scalar_tac, ↓reduceIte, polyOfRegs,
                 show 16 * r + l < 256 by omega, ↓reduceDIte,
                 show (16 * r + l) / 16 = r by omega, show (16 * r + l) % 16 = l by omega])
  step with hl0 as ⟨v1, hv1⟩
  have hl1 := fwd_loop1_spec z zb (polyOfRegs v) z_long zb_long z4 z4q z5 z5q z6 z6q z7 z7q
    hz_long hzb_long hz4 hz4q hz5 hz5q hz6 hz6q hz7 hz7q hfeat 4 0#usize v1 (by decide)
    (fun r hr l hl => by
      simp only [show ¬(r / 4 < (0#usize).val) by scalar_tac, ↓reduceIte]
      exact hv1 r hr l hl)
  step with hl1 as ⟨out, hout⟩
  rename_i i hi
  simp only [polyOfRegs, hi, ↓reduceDIte]
  simpa [show 16 * (i / 16) + i % 16 = i by omega] using hout (i / 16) (by omega) (i % 16) (by omega)

/-! ## 4. Full 256-coefficient inverse AVX-512F NTT equivalence -/

private theorem inv_loop0_spec
    (z zb f0 : Nat → BitVec 32)
    (z4 z4q z5 z5q z6 z6q z7 z7q : Aeneas.Std.Array __m512i 8#usize)
    (hz4 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z4.val[k]'(by rw [z4.property]; scalar_tac)).bits 32 l = z (31 - (2 * k + invZ4Blk l)))
    (hz4q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z4q.val[k]'(by rw [z4q.property]; scalar_tac)).bits 32 l = zb (31 - (2 * k + invZ4Blk l)))
    (hz5 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z5.val[k]'(by rw [z5.property]; scalar_tac)).bits 32 l = z (63 - (4 * k + invZ5Blk l)))
    (hz5q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z5q.val[k]'(by rw [z5q.property]; scalar_tac)).bits 32 l = zb (63 - (4 * k + invZ5Blk l)))
    (hz6 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z6.val[k]'(by rw [z6.property]; scalar_tac)).bits 32 l = z (127 - (8 * k + invZ6Blk l)))
    (hz6q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z6q.val[k]'(by rw [z6q.property]; scalar_tac)).bits 32 l = zb (127 - (8 * k + invZ6Blk l)))
    (hz7 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z7.val[k]'(by rw [z7.property]; scalar_tac)).bits 32 l = z (255 - (16 * k + invZ7Blk l)))
    (hz7q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z7q.val[k]'(by rw [z7q.property]; scalar_tac)).bits 32 l = zb (255 - (16 * k + invZ7Blk l)))
    (hfeat : target_feature_enabled "avx512f" = true) :
    let g1 := scalarInvLayer 1 (fun b => z (255 - b)) (fun b => zb (255 - b)) f0
    let g2 := scalarInvLayer 2 (fun b => z (127 - b)) (fun b => zb (127 - b)) g1
    let g3 := scalarInvLayer 4 (fun b => z (63 - b))  (fun b => zb (63 - b))  g2
    let g4 := scalarInvLayer 8 (fun b => z (31 - b))  (fun b => zb (31 - b))  g3
    ∀ (rem : Nat) (s : Usize) (v : Aeneas.Std.Array __m512i 16#usize),
      s.val + rem = 8 →
      (∀ r (hr : r < 16) l (hl : l < 16),
        getLane (v.val[r]'(by rw [v.property]; scalar_tac)).bits 32 l =
          if r / 2 < s.val then g4 (16 * r + l) else f0 (16 * r + l)) →
      ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop0
        { start := s, «end» := 8#usize } v z4 z4q z5 z5q z6 z6q z7 z7q ⦃ out =>
          ∀ r (hr : r < 16) l (hl : l < 16),
            getLane (out.val[r]'(by rw [out.property]; scalar_tac)).bits 32 l = g4 (16 * r + l) ⦄ := by
  intro g1 g2 g3 g4 rem
  induction rem with
  | zero =>
    intro s v hs hinv
    unfold ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop0 loop
      ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop0.body
    step with range_next_usize_ge { start := s, «end» := 8#usize } (by scalar_tac) as ⟨r_res, hr_res⟩
    subst hr_res
    step*
    intro r hr l hl
    simpa [show r / 2 < s.val by omega] using hinv r hr l hl
  | succ rem ih =>
    intro s v hs hinv
    unfold ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop0 loop
    have hbody : ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop0.body z4 z4q z5 z5q z6 z6q z7 z7q
        { start := s, «end» := 8#usize } v ⦃ res =>
          ∃ s1 v1, res = .cont ({ start := s1, «end» := 8#usize }, v1) ∧ s1.val = s.val + 1 ∧
            ∀ r (hr : r < 16) l (hl : l < 16),
              getLane (v1.val[r]'(by rw [v1.property]; scalar_tac)).bits 32 l =
                if r / 2 < s1.val then g4 (16 * r + l) else f0 (16 * r + l) ⦄ := by
      unfold ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop0.body
      step with range_next_usize_lt { start := s, «end» := 8#usize } (by scalar_tac) as ⟨o, iter1, s1, ho, hiter1, hs1⟩
      subst ho; subst hiter1
      step*
      step with inv_short_pair_inner_spec mi mi1 mi2 mi3 mi4 mi5 mi6 mi7 mi8 mi9
        (fun b => z (31 - (2 * s.val + b))) (fun b => zb (31 - (2 * s.val + b)))
        (fun b => z (63 - (4 * s.val + b))) (fun b => zb (63 - (4 * s.val + b)))
        (fun b => z (127 - (8 * s.val + b))) (fun b => zb (127 - (8 * s.val + b)))
        (fun b => z (255 - (16 * s.val + b))) (fun b => zb (255 - (16 * s.val + b)))
        (fun l hl => by rw [mi2_post]; exact hz4 s.val (by omega) l hl)
        (fun l hl => by rw [mi3_post]; exact hz4q s.val (by omega) l hl)
        (fun l hl => by rw [mi4_post]; exact hz5 s.val (by omega) l hl)
        (fun l hl => by rw [mi5_post]; exact hz5q s.val (by omega) l hl)
        (fun l hl => by rw [mi6_post]; exact hz6 s.val (by omega) l hl)
        (fun l hl => by rw [mi7_post]; exact hz6q s.val (by omega) l hl)
        (fun l hl => by rw [mi8_post]; exact hz7 s.val (by omega) l hl)
        (fun l hl => by rw [mi9_post]; exact hz7q s.val (by omega) l hl)
        hfeat as ⟨mi10, mi11, hmi10, hmi11⟩
      step*
      have h0 : ∀ j < 32, (if j < 16 then getLane mi.bits 32 j else getLane mi1.bits 32 (j - 16)) = f0 (32 * s.val + j) := by
        intro j hj; by_cases h16 : j < 16
        · simp only [h16, ↓reduceIte, mi_post]
          simpa [i_post, show ¬((2 * s.val) / 2 < s.val) by omega, show 16 * (2 * s.val) + j = 32 * s.val + j by omega]
            using hinv (2 * s.val) (by omega) j h16
        · simp only [h16, ↓reduceIte, mi1_post]
          simpa [i1_post, i_post, show ¬((2 * s.val + 1) / 2 < s.val) by omega,
                 show 16 * (2 * s.val + 1) + (j - 16) = 32 * s.val + j by omega]
            using hinv (2 * s.val + 1) (by omega) (j - 16) (by omega)
      have hshort : ∀ j < 32,
          scalarInvShort32
            (fun b => z (31 - (2 * s.val + b))) (fun b => zb (31 - (2 * s.val + b)))
            (fun b => z (63 - (4 * s.val + b))) (fun b => zb (63 - (4 * s.val + b)))
            (fun b => z (127 - (8 * s.val + b))) (fun b => zb (127 - (8 * s.val + b)))
            (fun b => z (255 - (16 * s.val + b))) (fun b => zb (255 - (16 * s.val + b)))
            (fun j => if j < 16 then getLane mi.bits 32 j else getLane mi1.bits 32 (j - 16)) j =
          g4 (32 * s.val + j) := by
        intro j hj
        unfold scalarInvShort32
        have hL7 : ∀ t < 32,
            scalarInvLayer 1 (fun b => z (255 - (16 * s.val + b))) (fun b => zb (255 - (16 * s.val + b)))
              (fun j => if j < 16 then getLane mi.bits 32 j else getLane mi1.bits 32 (j - 16)) t = g1 (32 * s.val + t) := by
          intro t ht
          rw [scalarInvLayer_congr h0 ht (by decide) (by decide)]
          simpa [g1, show 32 * s.val / 2 = 16 * s.val by omega] using
            scalarInvLayer_shift 1 (32 * s.val) (by decide) (fun b => z (255 - b)) (fun b => zb (255 - b)) f0 ⟨16 * s.val, by omega⟩ t
        have hL6 : ∀ t < 32,
            scalarInvLayer 2 (fun b => z (127 - (8 * s.val + b))) (fun b => zb (127 - (8 * s.val + b)))
              (scalarInvLayer 1 (fun b => z (255 - (16 * s.val + b))) (fun b => zb (255 - (16 * s.val + b)))
                (fun j => if j < 16 then getLane mi.bits 32 j else getLane mi1.bits 32 (j - 16))) t = g2 (32 * s.val + t) := by
          intro t ht
          rw [scalarInvLayer_congr hL7 ht (by decide) (by decide)]
          simpa [g2, show 32 * s.val / 4 = 8 * s.val by omega] using
            scalarInvLayer_shift 2 (32 * s.val) (by decide) (fun b => z (127 - b)) (fun b => zb (127 - b)) g1 ⟨8 * s.val, by omega⟩ t
        have hL5 : ∀ t < 32,
            scalarInvLayer 4 (fun b => z (63 - (4 * s.val + b))) (fun b => zb (63 - (4 * s.val + b)))
              (scalarInvLayer 2 (fun b => z (127 - (8 * s.val + b))) (fun b => zb (127 - (8 * s.val + b)))
                (scalarInvLayer 1 (fun b => z (255 - (16 * s.val + b))) (fun b => zb (255 - (16 * s.val + b)))
                  (fun j => if j < 16 then getLane mi.bits 32 j else getLane mi1.bits 32 (j - 16)))) t = g3 (32 * s.val + t) := by
          intro t ht
          rw [scalarInvLayer_congr hL6 ht (by decide) (by decide)]
          simpa [g3, show 32 * s.val / 8 = 4 * s.val by omega] using
            scalarInvLayer_shift 4 (32 * s.val) (by decide) (fun b => z (63 - b)) (fun b => zb (63 - b)) g2 ⟨4 * s.val, by omega⟩ t
        rw [scalarInvLayer_congr hL5 hj (by decide) (by decide)]
        simpa [g4, show 32 * s.val / 16 = 2 * s.val by omega] using
          scalarInvLayer_shift 8 (32 * s.val) (by decide) (fun b => z (31 - b)) (fun b => zb (31 - b)) g3 ⟨2 * s.val, by omega⟩ j
      refine ⟨s1, a, rfl, hs1, fun r hr l hl => ?_⟩
      by_cases hr1 : r = 2 * s.val + 1
      · subst hr1
        simp only [a_post, Array.set_val_eq, i2_post, i_post, List.getElem_set_self,
                   show (2 * s.val + 1) / 2 < s1.val by omega, ↓reduceIte]
        rw [hmi11 l hl, hshort (16 + l) (by omega), show 32 * s.val + (16 + l) = 16 * (2 * s.val + 1) + l by omega]
      · by_cases hr0 : r = 2 * s.val
        · subst hr0
          simp only [a_post, v1_post, Array.set_val_eq,
                     List.getElem_set_ne (show i2.val ≠ 2 * s.val by omega),
                     i_post, List.getElem_set_self, show (2 * s.val) / 2 < s1.val by omega, ↓reduceIte]
          rw [hmi10 l hl, hshort l (by omega), show 32 * s.val + l = 16 * (2 * s.val) + l by omega]
        · simp only [a_post, v1_post, Array.set_val_eq,
                     List.getElem_set_ne (show i2.val ≠ r by omega),
                     List.getElem_set_ne (show i.val ≠ r by omega)]
          rw [hinv r hr l hl]
          have hiff : r / 2 < s1.val ↔ r / 2 < s.val := by omega
          simp only [hiff]
    apply WP.spec_bind hbody
    intro res ⟨s1, v1, hres, hs1, hinv1⟩
    rw [hres]
    exact ih s1 v1 (by omega) hinv1

private theorem inv_loop1_spec
    (z zb g4 : Nat → BitVec 32)
    (z_long zb_long : Aeneas.Std.Array I32 16#usize)
    (hz_long : ∀ j (hj : j < 16), (z_long.val[j]'(by rw [z_long.property]; scalar_tac)).val > I32.min ∧
                                  -(z_long.val[j]'(by rw [z_long.property]; scalar_tac)).bv = z j)
    (hzb_long : ∀ j (hj : j < 16), (zb_long.val[j]'(by rw [zb_long.property]; scalar_tac)).val > I32.min ∧
                                   -(zb_long.val[j]'(by rw [zb_long.property]; scalar_tac)).bv = zb j)
    (hfeat : target_feature_enabled "avx512f" = true) :
    let g5 := scalarInvLayer 16 (fun b => z (15 - b)) (fun b => zb (15 - b)) g4
    ∀ (rem : Nat) (s : Usize) (v : Aeneas.Std.Array __m512i 16#usize),
      s.val + rem = 8 →
      (∀ r (hr : r < 16) l (hl : l < 16),
        getLane (v.val[r]'(by rw [v.property]; scalar_tac)).bits 32 l =
          if r / 2 < s.val then g5 (16 * r + l) else g4 (16 * r + l)) →
      ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop1
        { start := s, «end» := 8#usize } v z_long zb_long ⦃ out =>
          ∀ r (hr : r < 16) l (hl : l < 16),
            getLane (out.val[r]'(by rw [out.property]; scalar_tac)).bits 32 l = g5 (16 * r + l) ⦄ := by
  intro g5 rem
  induction rem with
  | zero =>
    intro s v hs hinv
    unfold ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop1 loop
      ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop1.body
    step with range_next_usize_ge { start := s, «end» := 8#usize } (by scalar_tac) as ⟨r_res, hr_res⟩
    subst hr_res
    step*
    intro r hr l hl; simpa [show r / 2 < s.val by omega] using hinv r hr l hl
  | succ rem ih =>
    intro s v hs hinv
    unfold ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop1 loop
    have hbody : ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop1.body z_long zb_long
        { start := s, «end» := 8#usize } v ⦃ res =>
          ∃ s1 v1, res = .cont ({ start := s1, «end» := 8#usize }, v1) ∧ s1.val = s.val + 1 ∧
            ∀ r (hr : r < 16) l (hl : l < 16),
              getLane (v1.val[r]'(by rw [v1.property]; scalar_tac)).bits 32 l =
                if r / 2 < s1.val then g5 (16 * r + l) else g4 (16 * r + l) ⦄ := by
      unfold ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop1.body
      step with range_next_usize_lt { start := s, «end» := 8#usize } (by scalar_tac) as ⟨o, iter1, s1, ho, hiter1, hs1⟩
      subst ho; subst hiter1
      have hmin_z := (hz_long (15 - s.val) (by omega)).1
      have hmin_zb := (hzb_long (15 - s.val) (by omega)).1
      step*
      step with inv_butterfly_splat_inner_spec mi mi1 i3 i5 hfeat as ⟨mi2, mi3, hmi23⟩
      step*
      have hi3_bv : i3.bv = z (15 - s.val) := by
        rw [i32_bv_neg_of_val i3_post, i2_post]; simpa [idx_post] using (hz_long (15 - s.val) (by omega)).2
      have hi5_bv : i5.bv = zb (15 - s.val) := by
        rw [i32_bv_neg_of_val i5_post, i4_post]; simpa [idx_post] using (hzb_long (15 - s.val) (by omega)).2
      refine ⟨s1, a, rfl, hs1, fun r hr l hl => ?_⟩
      by_cases hr1 : r = 2 * s.val + 1
      · subst hr1
        simp only [a_post, Array.set_val_eq, i6_post, i_post, List.getElem_set_self,
                   show (2 * s.val + 1) / 2 < s1.val by omega, ↓reduceIte]
        rw [(hmi23 l hl).2, hi3_bv, hi5_bv, mi_post, mi1_post]
        have h0 := hinv (2 * s.val) (by omega) l hl
        have h1 := hinv (2 * s.val + 1) (by omega) l hl
        simp only [show ¬((2 * s.val) / 2 < s.val) by omega, show ¬((2 * s.val + 1) / 2 < s.val) by omega, ↓reduceIte] at h0 h1
        simp [g5, scalarInvLayer, i_post, i1_post, h0, h1,
              show (16 * (2 * s.val + 1) + l) / 32 = s.val by omega,
              show ¬((16 * (2 * s.val + 1) + l) % 32 < 16) by omega,
              show 16 * (2 * s.val + 1) + l - 16 = 16 * (2 * s.val) + l by omega]
      · by_cases hr0 : r = 2 * s.val
        · subst hr0
          simp only [a_post, v1_post, Array.set_val_eq,
                     List.getElem_set_ne (show i6.val ≠ 2 * s.val by omega),
                     i_post, List.getElem_set_self, show (2 * s.val) / 2 < s1.val by omega, ↓reduceIte]
          rw [(hmi23 l hl).1, mi_post, mi1_post]
          have h0 := hinv (2 * s.val) (by omega) l hl
          have h1 := hinv (2 * s.val + 1) (by omega) l hl
          simp only [show ¬((2 * s.val) / 2 < s.val) by omega, show ¬((2 * s.val + 1) / 2 < s.val) by omega, ↓reduceIte] at h0 h1
          simp [g5, scalarInvLayer, i_post, i1_post, h0, h1,
                show (16 * (2 * s.val) + l) % 32 < 16 by omega,
                show 16 * (2 * s.val) + l + 16 = 16 * (2 * s.val + 1) + l by omega]
        · simp only [a_post, v1_post, Array.set_val_eq,
                     List.getElem_set_ne (show i6.val ≠ r by omega),
                     List.getElem_set_ne (show i.val ≠ r by omega)]
          rw [hinv r hr l hl]
          have hiff : r / 2 < s1.val ↔ r / 2 < s.val := by omega
          simp only [hiff]
    apply WP.spec_bind hbody
    intro res ⟨s1, v1, hres, hs1, hinv1⟩
    rw [hres]
    exact ih s1 v1 (by omega) hinv1

private theorem inv_loop2_inner_spec
    (z zb g5 : Nat → BitVec 32)
    (b : Usize) (hb : b.val < 4) (zv zbv : I32)
    (hzv : zv.bv = z (7 - b.val)) (hzbv : zbv.bv = zb (7 - b.val))
    (hfeat : target_feature_enabled "avx512f" = true) :
    let g6 := scalarInvLayer 32 (fun k => z (7 - k)) (fun k => zb (7 - k)) g5
    ∀ (rem : Nat) (s : Usize) (v : Aeneas.Std.Array __m512i 16#usize),
      s.val + rem = 2 →
      (∀ r (hr : r < 16) l (hl : l < 16),
        getLane (v.val[r]'(by rw [v.property]; scalar_tac)).bits 32 l =
          if r / 4 < b.val ∨ (r / 4 = b.val ∧ r % 2 < s.val) then g6 (16 * r + l) else g5 (16 * r + l)) →
      ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop2_loop0
        { start := s, «end» := 2#usize } v b zv zbv ⦃ out =>
          ∀ r (hr : r < 16) l (hl : l < 16),
            getLane (out.val[r]'(by rw [out.property]; scalar_tac)).bits 32 l =
              if r / 4 < b.val + 1 then g6 (16 * r + l) else g5 (16 * r + l) ⦄ := by
  intro g6 rem
  induction rem with
  | zero =>
    intro s v hs hinv
    unfold ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop2_loop0 loop
      ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop2_loop0.body
    step with range_next_usize_ge { start := s, «end» := 2#usize } (by scalar_tac) as ⟨r_res, hr_res⟩
    subst hr_res
    step*
    intro r hr l hl
    rw [hinv r hr l hl]
    have hiff : (r / 4 < b.val ∨ r / 4 = b.val ∧ r % 2 < s.val) ↔ r / 4 < b.val + 1 := by omega
    simp only [hiff]
  | succ rem ih =>
    intro s v hs hinv
    unfold ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop2_loop0 loop
    have hbody : ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop2_loop0.body b zv zbv
        { start := s, «end» := 2#usize } v ⦃ res =>
          ∃ s1 v1, res = .cont ({ start := s1, «end» := 2#usize }, v1) ∧ s1.val = s.val + 1 ∧
            ∀ r (hr : r < 16) l (hl : l < 16),
              getLane (v1.val[r]'(by rw [v1.property]; scalar_tac)).bits 32 l =
                if r / 4 < b.val ∨ (r / 4 = b.val ∧ r % 2 < s1.val) then g6 (16 * r + l) else g5 (16 * r + l) ⦄ := by
      unfold ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop2_loop0.body
      step with range_next_usize_lt { start := s, «end» := 2#usize } (by scalar_tac) as ⟨o, iter1, s1, ho, hiter1, hs1⟩
      subst ho; subst hiter1
      step*
      step with inv_butterfly_splat_inner_spec mi mi1 zv zbv hfeat as ⟨mi2, mi3, hmi23⟩
      step*
      refine ⟨s1, a, rfl, hs1, fun r hr l hl => ?_⟩
      by_cases hr1 : r = 4 * b.val + s.val + 2
      · subst hr1
        simp only [a_post, Array.set_val_eq, i7_post, i6_post, i1_post, List.getElem_set_self,
                   show (4 * b.val + s.val + 2) / 4 < b.val ∨ (4 * b.val + s.val + 2) / 4 = b.val ∧ (4 * b.val + s.val + 2) % 2 < s1.val by omega,
                   ↓reduceIte]
        rw [(hmi23 l hl).2, hzv, hzbv, mi_post, mi1_post]
        have h0 := hinv (4 * b.val + s.val) (by omega) l hl
        have h1 := hinv (4 * b.val + s.val + 2) (by omega) l hl
        simp only [show ¬((4 * b.val + s.val) / 4 < b.val ∨ (4 * b.val + s.val) / 4 = b.val ∧ (4 * b.val + s.val) % 2 < s.val) by omega,
                   show ¬((4 * b.val + s.val + 2) / 4 < b.val ∨ (4 * b.val + s.val + 2) / 4 = b.val ∧ (4 * b.val + s.val + 2) % 2 < s.val) by omega,
                   ↓reduceIte] at h0 h1
        simp [g6, scalarInvLayer, i2_post, i4_post, i3_post, i1_post, h0, h1,
              show (16 * (4 * b.val + s.val + 2) + l) / 64 = b.val by omega,
              show ¬((16 * (4 * b.val + s.val + 2) + l) % 64 < 32) by omega,
              show 16 * (4 * b.val + s.val + 2) + l - 32 = 16 * (4 * b.val + s.val) + l by omega]
      · by_cases hr0 : r = 4 * b.val + s.val
        · subst hr0
          simp only [a_post, v1_post, Array.set_val_eq,
                     List.getElem_set_ne (show i7.val ≠ 4 * b.val + s.val by omega),
                     i5_post, i1_post, List.getElem_set_self,
                     show (4 * b.val + s.val) / 4 < b.val ∨ (4 * b.val + s.val) / 4 = b.val ∧ (4 * b.val + s.val) % 2 < s1.val by omega,
                     ↓reduceIte]
          rw [(hmi23 l hl).1, mi_post, mi1_post]
          have h0 := hinv (4 * b.val + s.val) (by omega) l hl
          have h1 := hinv (4 * b.val + s.val + 2) (by omega) l hl
          simp only [show ¬((4 * b.val + s.val) / 4 < b.val ∨ (4 * b.val + s.val) / 4 = b.val ∧ (4 * b.val + s.val) % 2 < s.val) by omega,
                     show ¬((4 * b.val + s.val + 2) / 4 < b.val ∨ (4 * b.val + s.val + 2) / 4 = b.val ∧ (4 * b.val + s.val + 2) % 2 < s.val) by omega,
                     ↓reduceIte] at h0 h1
          simp [g6, scalarInvLayer, i2_post, i4_post, i3_post, i1_post, h0, h1,
                show (16 * (4 * b.val + s.val) + l) % 64 < 32 by omega,
                show 16 * (4 * b.val + s.val) + l + 32 = 16 * (4 * b.val + s.val + 2) + l by omega]
        · simp only [a_post, v1_post, Array.set_val_eq,
                     List.getElem_set_ne (show i7.val ≠ r by omega),
                     List.getElem_set_ne (show i5.val ≠ r by omega)]
          rw [hinv r hr l hl]
          have hiff : (r / 4 < b.val ∨ r / 4 = b.val ∧ r % 2 < s1.val) ↔ (r / 4 < b.val ∨ r / 4 = b.val ∧ r % 2 < s.val) := by omega
          simp only [hiff]
    apply WP.spec_bind hbody
    intro res ⟨s1, v1, hres, hs1, hinv1⟩
    rw [hres]
    exact ih s1 v1 (by omega) hinv1

private theorem inv_loop2_spec
    (zf zbf g5 : Nat → BitVec 32)
    (z_long zb_long : Aeneas.Std.Array I32 16#usize)
    (hz_long : ∀ j (hj : j < 16), (z_long.val[j]'(by rw [z_long.property]; scalar_tac)).val > I32.min ∧
                                  -(z_long.val[j]'(by rw [z_long.property]; scalar_tac)).bv = zf j)
    (hzb_long : ∀ j (hj : j < 16), (zb_long.val[j]'(by rw [zb_long.property]; scalar_tac)).val > I32.min ∧
                                   -(zb_long.val[j]'(by rw [zb_long.property]; scalar_tac)).bv = zbf j)
    (hfeat : target_feature_enabled "avx512f" = true) :
    let g6 := scalarInvLayer 32 (fun k => zf (7 - k)) (fun k => zbf (7 - k)) g5
    ∀ (rem : Nat) (b : Usize) (v : Aeneas.Std.Array __m512i 16#usize),
      b.val + rem = 4 →
      (∀ r (hr : r < 16) l (hl : l < 16),
        getLane (v.val[r]'(by rw [v.property]; scalar_tac)).bits 32 l =
          if r / 4 < b.val then g6 (16 * r + l) else g5 (16 * r + l)) →
      ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop2
        { start := b, «end» := 4#usize } v z_long zb_long ⦃ out =>
          ∀ r (hr : r < 16) l (hl : l < 16),
            getLane (out.val[r]'(by rw [out.property]; scalar_tac)).bits 32 l = g6 (16 * r + l) ⦄ := by
  intro g6 rem
  induction rem with
  | zero =>
    intro b v hb hinv
    unfold ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop2 loop
      ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop2.body
    step with range_next_usize_ge { start := b, «end» := 4#usize } (by scalar_tac) as ⟨r_res, hr_res⟩
    subst hr_res
    step*
    intro r hr l hl; simpa [show r / 4 < b.val by omega] using hinv r hr l hl
  | succ rem ih =>
    intro b v hb hinv
    unfold ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop2 loop
    have hbody : ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop2.body z_long zb_long
        { start := b, «end» := 4#usize } v ⦃ res =>
          ∃ b1 v1, res = .cont ({ start := b1, «end» := 4#usize }, v1) ∧ b1.val = b.val + 1 ∧
            ∀ r (hr : r < 16) l (hl : l < 16),
              getLane (v1.val[r]'(by rw [v1.property]; scalar_tac)).bits 32 l =
                if r / 4 < b1.val then g6 (16 * r + l) else g5 (16 * r + l) ⦄ := by
      unfold ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop2.body
      step with range_next_usize_lt { start := b, «end» := 4#usize } (by scalar_tac) as ⟨o, iter1, b1, ho, hiter1, hb1⟩
      subst ho; subst hiter1
      have hmin_z := (hz_long (7 - b.val) (by omega)).1
      have hmin_zb := (hzb_long (7 - b.val) (by omega)).1
      step*
      have hinner := inv_loop2_inner_spec zf zbf g5 b (by omega) z zb
        (by rw [i32_bv_neg_of_val z_post, i_post]; simpa [idx_post] using (hz_long (7 - b.val) (by omega)).2)
        (by rw [i32_bv_neg_of_val zb_post, i1_post]; simpa [idx_post] using (hzb_long (7 - b.val) (by omega)).2)
        hfeat 2 0#usize v (by decide)
        (fun r hr l hl => by
          simpa [show ¬(r % 2 < (0#usize).val) by scalar_tac] using hinv r hr l hl)
      step with hinner as ⟨v1, hv1⟩
      exact ⟨b1, v1, rfl, hb1, fun r hr l hl => by simpa [hb1] using hv1 r hr l hl⟩
    apply WP.spec_bind hbody
    intro res ⟨b1, v1, hres, hb1, hinv1⟩
    rw [hres]
    exact ih b1 v1 (by omega) hinv1

private theorem inv_loop3_inner_spec
    (z zb g6 : Nat → BitVec 32)
    (b : Usize) (hb : b.val < 2) (zv zbv : I32)
    (hzv : zv.bv = z (3 - b.val)) (hzbv : zbv.bv = zb (3 - b.val))
    (hfeat : target_feature_enabled "avx512f" = true) :
    let g7 := scalarInvLayer 64 (fun k => z (3 - k)) (fun k => zb (3 - k)) g6
    ∀ (rem : Nat) (s : Usize) (v : Aeneas.Std.Array __m512i 16#usize),
      s.val + rem = 4 →
      (∀ r (hr : r < 16) l (hl : l < 16),
        getLane (v.val[r]'(by rw [v.property]; scalar_tac)).bits 32 l =
          if r / 8 < b.val ∨ (r / 8 = b.val ∧ r % 4 < s.val) then g7 (16 * r + l) else g6 (16 * r + l)) →
      ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop3_loop0
        { start := s, «end» := 4#usize } v b zv zbv ⦃ out =>
          ∀ r (hr : r < 16) l (hl : l < 16),
            getLane (out.val[r]'(by rw [out.property]; scalar_tac)).bits 32 l =
              if r / 8 < b.val + 1 then g7 (16 * r + l) else g6 (16 * r + l) ⦄ := by
  intro g7 rem
  induction rem with
  | zero =>
    intro s v hs hinv
    unfold ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop3_loop0 loop
      ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop3_loop0.body
    step with range_next_usize_ge { start := s, «end» := 4#usize } (by scalar_tac) as ⟨r_res, hr_res⟩
    subst hr_res
    step*
    intro r hr l hl
    rw [hinv r hr l hl]
    have hiff : (r / 8 < b.val ∨ r / 8 = b.val ∧ r % 4 < s.val) ↔ r / 8 < b.val + 1 := by omega
    simp only [hiff]
  | succ rem ih =>
    intro s v hs hinv
    unfold ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop3_loop0 loop
    have hbody : ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop3_loop0.body b zv zbv
        { start := s, «end» := 4#usize } v ⦃ res =>
          ∃ s1 v1, res = .cont ({ start := s1, «end» := 4#usize }, v1) ∧ s1.val = s.val + 1 ∧
            ∀ r (hr : r < 16) l (hl : l < 16),
              getLane (v1.val[r]'(by rw [v1.property]; scalar_tac)).bits 32 l =
                if r / 8 < b.val ∨ (r / 8 = b.val ∧ r % 4 < s1.val) then g7 (16 * r + l) else g6 (16 * r + l) ⦄ := by
      unfold ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop3_loop0.body
      step with range_next_usize_lt { start := s, «end» := 4#usize } (by scalar_tac) as ⟨o, iter1, s1, ho, hiter1, hs1⟩
      subst ho; subst hiter1
      step*
      step with inv_butterfly_splat_inner_spec mi mi1 zv zbv hfeat as ⟨mi2, mi3, hmi23⟩
      step*
      refine ⟨s1, a, rfl, hs1, fun r hr l hl => ?_⟩
      by_cases hr1 : r = 8 * b.val + s.val + 4
      · subst hr1
        simp only [a_post, Array.set_val_eq, i7_post, i6_post, i1_post, List.getElem_set_self,
                   show (8 * b.val + s.val + 4) / 8 < b.val ∨ (8 * b.val + s.val + 4) / 8 = b.val ∧ (8 * b.val + s.val + 4) % 4 < s1.val by omega,
                   ↓reduceIte]
        rw [(hmi23 l hl).2, hzv, hzbv, mi_post, mi1_post]
        have h0 := hinv (8 * b.val + s.val) (by omega) l hl
        have h1 := hinv (8 * b.val + s.val + 4) (by omega) l hl
        simp only [show ¬((8 * b.val + s.val) / 8 < b.val ∨ (8 * b.val + s.val) / 8 = b.val ∧ (8 * b.val + s.val) % 4 < s.val) by omega,
                   show ¬((8 * b.val + s.val + 4) / 8 < b.val ∨ (8 * b.val + s.val + 4) / 8 = b.val ∧ (8 * b.val + s.val + 4) % 4 < s.val) by omega,
                   ↓reduceIte] at h0 h1
        simp [g7, scalarInvLayer, i2_post, i4_post, i3_post, i1_post, h0, h1,
              show (16 * (8 * b.val + s.val + 4) + l) / 128 = b.val by omega,
              show ¬((16 * (8 * b.val + s.val + 4) + l) % 128 < 64) by omega,
              show 16 * (8 * b.val + s.val + 4) + l - 64 = 16 * (8 * b.val + s.val) + l by omega]
      · by_cases hr0 : r = 8 * b.val + s.val
        · subst hr0
          simp only [a_post, v1_post, Array.set_val_eq,
                     List.getElem_set_ne (show i7.val ≠ 8 * b.val + s.val by omega),
                     i5_post, i1_post, List.getElem_set_self,
                     show (8 * b.val + s.val) / 8 < b.val ∨ (8 * b.val + s.val) / 8 = b.val ∧ (8 * b.val + s.val) % 4 < s1.val by omega,
                     ↓reduceIte]
          rw [(hmi23 l hl).1, mi_post, mi1_post]
          have h0 := hinv (8 * b.val + s.val) (by omega) l hl
          have h1 := hinv (8 * b.val + s.val + 4) (by omega) l hl
          simp only [show ¬((8 * b.val + s.val) / 8 < b.val ∨ (8 * b.val + s.val) / 8 = b.val ∧ (8 * b.val + s.val) % 4 < s.val) by omega,
                     show ¬((8 * b.val + s.val + 4) / 8 < b.val ∨ (8 * b.val + s.val + 4) / 8 = b.val ∧ (8 * b.val + s.val + 4) % 4 < s.val) by omega,
                     ↓reduceIte] at h0 h1
          simp [g7, scalarInvLayer, i2_post, i4_post, i3_post, i1_post, h0, h1,
                show (16 * (8 * b.val + s.val) + l) % 128 < 64 by omega,
                show 16 * (8 * b.val + s.val) + l + 64 = 16 * (8 * b.val + s.val + 4) + l by omega]
        · simp only [a_post, v1_post, Array.set_val_eq,
                     List.getElem_set_ne (show i7.val ≠ r by omega),
                     List.getElem_set_ne (show i5.val ≠ r by omega)]
          rw [hinv r hr l hl]
          have hiff : (r / 8 < b.val ∨ r / 8 = b.val ∧ r % 4 < s1.val) ↔ (r / 8 < b.val ∨ r / 8 = b.val ∧ r % 4 < s.val) := by omega
          simp only [hiff]
    apply WP.spec_bind hbody
    intro res ⟨s1, v1, hres, hs1, hinv1⟩
    rw [hres]
    exact ih s1 v1 (by omega) hinv1

private theorem inv_loop3_spec
    (zf zbf g6 : Nat → BitVec 32)
    (z_long zb_long : Aeneas.Std.Array I32 16#usize)
    (hz_long : ∀ j (hj : j < 16), (z_long.val[j]'(by rw [z_long.property]; scalar_tac)).val > I32.min ∧
                                  -(z_long.val[j]'(by rw [z_long.property]; scalar_tac)).bv = zf j)
    (hzb_long : ∀ j (hj : j < 16), (zb_long.val[j]'(by rw [zb_long.property]; scalar_tac)).val > I32.min ∧
                                   -(zb_long.val[j]'(by rw [zb_long.property]; scalar_tac)).bv = zbf j)
    (hfeat : target_feature_enabled "avx512f" = true) :
    let g7 := scalarInvLayer 64 (fun k => zf (3 - k)) (fun k => zbf (3 - k)) g6
    ∀ (rem : Nat) (b : Usize) (v : Aeneas.Std.Array __m512i 16#usize),
      b.val + rem = 2 →
      (∀ r (hr : r < 16) l (hl : l < 16),
        getLane (v.val[r]'(by rw [v.property]; scalar_tac)).bits 32 l =
          if r / 8 < b.val then g7 (16 * r + l) else g6 (16 * r + l)) →
      ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop3
        { start := b, «end» := 2#usize } v z_long zb_long ⦃ out =>
          ∀ r (hr : r < 16) l (hl : l < 16),
            getLane (out.val[r]'(by rw [out.property]; scalar_tac)).bits 32 l = g7 (16 * r + l) ⦄ := by
  intro g7 rem
  induction rem with
  | zero =>
    intro b v hb hinv
    unfold ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop3 loop
      ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop3.body
    step with range_next_usize_ge { start := b, «end» := 2#usize } (by scalar_tac) as ⟨r_res, hr_res⟩
    subst hr_res
    step*
    intro r hr l hl; simpa [show r / 8 < b.val by omega] using hinv r hr l hl
  | succ rem ih =>
    intro b v hb hinv
    unfold ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop3 loop
    have hbody : ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop3.body z_long zb_long
        { start := b, «end» := 2#usize } v ⦃ res =>
          ∃ b1 v1, res = .cont ({ start := b1, «end» := 2#usize }, v1) ∧ b1.val = b.val + 1 ∧
            ∀ r (hr : r < 16) l (hl : l < 16),
              getLane (v1.val[r]'(by rw [v1.property]; scalar_tac)).bits 32 l =
                if r / 8 < b1.val then g7 (16 * r + l) else g6 (16 * r + l) ⦄ := by
      unfold ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop3.body
      step with range_next_usize_lt { start := b, «end» := 2#usize } (by scalar_tac) as ⟨o, iter1, b1, ho, hiter1, hb1⟩
      subst ho; subst hiter1
      have hmin_z := (hz_long (3 - b.val) (by omega)).1
      have hmin_zb := (hzb_long (3 - b.val) (by omega)).1
      step*
      have hinner := inv_loop3_inner_spec zf zbf g6 b (by omega) z zb
        (by rw [i32_bv_neg_of_val z_post, i_post]; simpa [idx_post] using (hz_long (3 - b.val) (by omega)).2)
        (by rw [i32_bv_neg_of_val zb_post, i1_post]; simpa [idx_post] using (hzb_long (3 - b.val) (by omega)).2)
        hfeat 4 0#usize v (by decide)
        (fun r hr l hl => by
          simpa [show ¬(r % 4 < (0#usize).val) by scalar_tac] using hinv r hr l hl)
      step with hinner as ⟨v1, hv1⟩
      exact ⟨b1, v1, rfl, hb1, fun r hr l hl => by simpa [hb1] using hv1 r hr l hl⟩
    apply WP.spec_bind hbody
    intro res ⟨b1, v1, hres, hb1, hinv1⟩
    rw [hres]
    exact ih b1 v1 (by omega) hinv1

private theorem inv_loop4_spec
    (g7 : Nat → BitVec 32)
    (last last_b scale scale_b : I32)
    (hfeat : target_feature_enabled "avx512f" = true) :
    let g8 : Nat → BitVec 32 := fun i =>
      if i < 128 then canonicalLane (shoupMulLane (g7 i + g7 (i + 128)) scale.bv scale_b.bv)
      else canonicalLane (shoupMulLane (g7 (i - 128) - g7 i) last.bv last_b.bv)
    ∀ (rem : Nat) (s : Usize) (v : Aeneas.Std.Array __m512i 16#usize),
      s.val + rem = 8 →
      (∀ r (hr : r < 16) l (hl : l < 16),
        getLane (v.val[r]'(by rw [v.property]; scalar_tac)).bits 32 l =
          if r % 8 < s.val then g8 (16 * r + l) else g7 (16 * r + l)) →
      ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop4
        { start := s, «end» := 8#usize } v last last_b scale scale_b ⦃ out =>
          ∀ r (hr : r < 16) l (hl : l < 16),
            getLane (out.val[r]'(by rw [out.property]; scalar_tac)).bits 32 l = g8 (16 * r + l) ⦄ := by
  intro g8 rem
  induction rem with
  | zero =>
    intro s v hs hinv
    unfold ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop4 loop
      ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop4.body
    step with range_next_usize_ge { start := s, «end» := 8#usize } (by scalar_tac) as ⟨r_res, hr_res⟩
    subst hr_res
    step*
  | succ rem ih =>
    intro s v hs hinv
    unfold ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop4 loop
    have hbody : ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop4.body last last_b scale scale_b
        { start := s, «end» := 8#usize } v ⦃ res =>
          ∃ s1 v1, res = .cont ({ start := s1, «end» := 8#usize }, v1) ∧ s1.val = s.val + 1 ∧
            ∀ r (hr : r < 16) l (hl : l < 16),
              getLane (v1.val[r]'(by rw [v1.property]; scalar_tac)).bits 32 l =
                if r % 8 < s1.val then g8 (16 * r + l) else g7 (16 * r + l) ⦄ := by
      unfold ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs_loop4.body
      step with range_next_usize_lt { start := s, «end» := 8#usize } (by scalar_tac) as ⟨o, iter1, s1, ho, hiter1, hs1⟩
      subst ho; subst hiter1
      step*
      step with inv_butterfly_splat_inner_spec mi mi1 last last_b hfeat as ⟨lo, hi, hlohi⟩
      step with mul_splat_inner_spec' lo scale scale_b hfeat as ⟨mi2, hmi2⟩
      step with canonical_inner_spec mi2 hfeat as ⟨mi3, hmi3⟩
      step*
      step with canonical_inner_spec hi hfeat as ⟨mi4, hmi4⟩
      step*
      refine ⟨s1, a, rfl, hs1, fun r hr l hl => ?_⟩
      have h0 : getLane mi.bits 32 l = g7 (16 * s.val + l) := by
        rw [mi_post]; simpa [show ¬(s.val % 8 < s.val) by omega] using hinv s.val (by omega) l hl
      have h1 : getLane mi1.bits 32 l = g7 (16 * (s.val + 8) + l) := by
        rw [mi1_post]; simpa [i1_post, show ¬(s.val % 8 < s.val) by omega] using hinv (s.val + 8) (by omega) l hl
      by_cases hr1 : r = s.val + 8
      · subst hr1
        simp only [a_post, Array.set_val_eq, i1_post, List.getElem_set_self,
                   show (s.val + 8) % 8 < s1.val by omega, ↓reduceIte]
        rw [hmi4 l hl, (hlohi l hl).2, h0, h1]
        simp [g8, show ¬(16 * (s.val + 8) + l < 128) by omega,
              show 16 * (s.val + 8) + l - 128 = 16 * s.val + l by omega]
      · by_cases hr0 : r = s.val
        · subst hr0
          simp only [a_post, v1_post, Array.set_val_eq,
                     List.getElem_set_ne (show i1.val ≠ s.val by omega),
                     List.getElem_set_self, show s.val % 8 < s1.val by omega, ↓reduceIte]
          rw [hmi3 l hl, hmi2 l hl, (hlohi l hl).1, h0, h1]
          simp [g8, show 16 * s.val + l < 128 by omega,
                show 16 * s.val + l + 128 = 16 * (s.val + 8) + l by omega]
        · simp only [a_post, v1_post, Array.set_val_eq,
                     List.getElem_set_ne (show i1.val ≠ r by omega),
                     List.getElem_set_ne (show s.val ≠ r by omega)]
          rw [hinv r hr l hl]
          have hiff : r % 8 < s1.val ↔ r % 8 < s.val := by omega
          simp only [hiff]
    apply WP.spec_bind hbody
    intro res ⟨s1, v1, hres, hs1, hinv1⟩
    rw [hres]
    exact ih s1 v1 (by omega) hinv1

/-- **Live MIR equivalence of full 256-coefficient inverse AVX-512F NTT (`ml_dsa_avx512_ntt_inverse_256`):**
    for any 256 coefficients packed in 16 ZMM registers `v` and twiddle tables matching
    `-ZETAS_STD` / `build_short_tables(true)`, `ml_dsa_avx512_ntt_inverse_256` produces
    the exact same 256 scaled canonicalized coefficients as `scalarInvNtt256`. -/
theorem avx512_ntt_inverse_256_equiv_scalar
    (v : Aeneas.Std.Array __m512i 16#usize)
    (z_long zb_long : Aeneas.Std.Array I32 16#usize)
    (z4 z4q z5 z5q z6 z6q z7 z7q : Aeneas.Std.Array __m512i 8#usize)
    (last last_b scale scale_b : I32)
    (z zb : Nat → BitVec 32)
    (hz_long : ∀ j (hj : j < 16), (z_long.val[j]'(by rw [z_long.property]; scalar_tac)).val > I32.min ∧
                                  -(z_long.val[j]'(by rw [z_long.property]; scalar_tac)).bv = z j)
    (hzb_long : ∀ j (hj : j < 16), (zb_long.val[j]'(by rw [zb_long.property]; scalar_tac)).val > I32.min ∧
                                   -(zb_long.val[j]'(by rw [zb_long.property]; scalar_tac)).bv = zb j)
    (hz4 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z4.val[k]'(by rw [z4.property]; scalar_tac)).bits 32 l = z (31 - (2 * k + invZ4Blk l)))
    (hz4q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z4q.val[k]'(by rw [z4q.property]; scalar_tac)).bits 32 l = zb (31 - (2 * k + invZ4Blk l)))
    (hz5 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z5.val[k]'(by rw [z5.property]; scalar_tac)).bits 32 l = z (63 - (4 * k + invZ5Blk l)))
    (hz5q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z5q.val[k]'(by rw [z5q.property]; scalar_tac)).bits 32 l = zb (63 - (4 * k + invZ5Blk l)))
    (hz6 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z6.val[k]'(by rw [z6.property]; scalar_tac)).bits 32 l = z (127 - (8 * k + invZ6Blk l)))
    (hz6q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z6q.val[k]'(by rw [z6q.property]; scalar_tac)).bits 32 l = zb (127 - (8 * k + invZ6Blk l)))
    (hz7 : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z7.val[k]'(by rw [z7.property]; scalar_tac)).bits 32 l = z (255 - (16 * k + invZ7Blk l)))
    (hz7q : ∀ k (hk : k < 8) l (hl : l < 16), getLane (z7q.val[k]'(by rw [z7q.property]; scalar_tac)).bits 32 l = zb (255 - (16 * k + invZ7Blk l)))
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa_avx512_ntt_inverse_256 v z_long zb_long z4 z4q z5 z5q z6 z6q z7 z7q last last_b scale scale_b ⦃ out =>
      ∀ i < 256, polyOfRegs out i = scalarInvNtt256 z zb last.bv last_b.bv scale.bv scale_b.bv (polyOfRegs v) i ⦄ := by
  unfold ml_dsa_avx512_ntt_inverse_256
    ml_dsa.ntt.kernel.avx512.ntt_inverse_256_regs
  simp only [massert, hfeat, ↓reduceIte, bind_tc_ok]
  have hl0 := inv_loop0_spec z zb (polyOfRegs v) z4 z4q z5 z5q z6 z6q z7 z7q
    hz4 hz4q hz5 hz5q hz6 hz6q hz7 hz7q hfeat 8 0#usize v (by decide)
    (fun r hr l hl => by
      simp only [show ¬(r / 2 < (0#usize).val) by scalar_tac, ↓reduceIte, polyOfRegs,
                 show 16 * r + l < 256 by omega, ↓reduceDIte,
                 show (16 * r + l) / 16 = r by omega, show (16 * r + l) % 16 = l by omega])
  step with hl0 as ⟨v1, hv1⟩
  have hl1 := inv_loop1_spec z zb _ z_long zb_long hz_long hzb_long hfeat 8 0#usize v1 (by decide)
    (fun r hr l hl => by
      simp only [show ¬(r / 2 < (0#usize).val) by scalar_tac, ↓reduceIte]
      exact hv1 r hr l hl)
  step with hl1 as ⟨v2, hv2⟩
  have hl2 := inv_loop2_spec z zb _ z_long zb_long hz_long hzb_long hfeat 4 0#usize v2 (by decide)
    (fun r hr l hl => by
      simp only [show ¬(r / 4 < (0#usize).val) by scalar_tac, ↓reduceIte]
      exact hv2 r hr l hl)
  step with hl2 as ⟨v3, hv3⟩
  have hl3 := inv_loop3_spec z zb _ z_long zb_long hz_long hzb_long hfeat 2 0#usize v3 (by decide)
    (fun r hr l hl => by
      simp only [show ¬(r / 8 < (0#usize).val) by scalar_tac, ↓reduceIte]
      exact hv3 r hr l hl)
  step with hl3 as ⟨v4, hv4⟩
  have hl4 := inv_loop4_spec _ last last_b scale scale_b hfeat 8 0#usize v4 (by decide)
    (fun r hr l hl => by
      simp only [show ¬(r % 8 < (0#usize).val) by scalar_tac, ↓reduceIte]
      exact hv4 r hr l hl)
  step with hl4 as ⟨out, hout⟩
  rename_i i hi
  simp only [polyOfRegs, hi, ↓reduceDIte]
  simpa [scalarInvNtt256, show 16 * (i / 16) + i % 16 = i by omega] using
    hout (i / 16) (by omega) (i % 16) (by omega)

end MlDsaAvx512
