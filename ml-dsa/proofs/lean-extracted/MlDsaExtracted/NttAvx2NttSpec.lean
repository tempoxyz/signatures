import MlDsaExtracted.NttAvx2Spec
import MlDsaExtracted.NttPortableSpec

set_option maxHeartbeats 400000
set_option linter.internalConstructors false

namespace MlDsaExtracted.NttAvx2NttSpec

open Aeneas Aeneas.Std Result ControlFlow
open ml_dsa_extract_harness
open MlDsaExtracted.VcvioNttBridge
open MlDsaExtracted.MontSpec
open MlDsaExtracted.ZetasSpec
open MlDsaExtracted.NttPortableSpec
open MlDsaExtracted.NttAvx2Spec

abbrev M256 := CoreArch.core.core_arch.x86.__m256i

private theorem bind_tc_ok {α β : Type _} (x : α) (f : α → Result β) :
    (ok x >>= f) = f x := by simp

private theorem r_zmod_mul_inv : R_ZMOD * R_ZMOD⁻¹ = 1 := by
  rw [r_zmod_eq, ZMod.mul_inv_eq_gcd]
  have hgcd : Nat.gcd (ZMod.val ((4193792 : Nat) : MLDSA.Coeff)) MLDSA.modulus = 1 := by decide
  erw [hgcd]; rfl

private theorem bind_ok_prod {α β γ : Type _} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  simp [bind_ok]

private theorem bind_ok_prod3 {α β γ δ : Type _} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) ← ok (a, b, c); f x y z) = f a b c := by
  simp [bind_ok]

private theorem bind_ok_prod4 {α β γ δ ε : Type _} (a : α) (b : β) (c : γ) (d : δ)
    (f : α → β → γ → δ → Result ε) :
    (do let (x, y, z, w) ← ok (a, b, c, d); f x y z w) = f a b c d := by
  simp [bind_ok]

private theorem iscalar_eq_of_bv {ty} {a b : IScalar ty} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

private theorem loop_step_done {α β : Type} {f : α → Result (ControlFlow α β)} {a : α} {b : β}
    (h : f a = ok (done b)) : loop f a = ok b := by
  rw [loop]; simp [h]

private theorem loop_step_cont {α β : Type} {f : α → Result (ControlFlow α β)} {a a' : α} {b : β}
    (h1 : f a = ok (cont a')) (h2 : loop f a' = ok b) : loop f a = ok b := by
  rw [loop]; simp [h1, h2]

-- ============================================================================
-- Section 1: AVX2 Forward & Inverse Butterfly Specs
-- ============================================================================

/-- Signed 32-bit lane addition without overflow when `-(2^31) ≤ a + b < 2^31`. -/
private theorem i32_add_no_overflow (a b c : I32) (h : c.bv = a.bv + b.bv)
    (hlo : -(2 ^ 31 : Int) ≤ a.val + b.val) (hhi : a.val + b.val < 2 ^ 31) :
    c.val = a.val + b.val := by
  change c.bv.toInt = a.bv.toInt + b.bv.toInt
  rw [h, BitVec.toInt_add]
  exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)

/-- Signed 32-bit lane subtraction without overflow when `-(2^31) ≤ a - b < 2^31`. -/
private theorem i32_sub_no_overflow (a b c : I32) (h : c.bv = a.bv - b.bv)
    (hlo : -(2 ^ 31 : Int) ≤ a.val - b.val) (hhi : a.val - b.val < 2 ^ 31) :
    c.val = a.val - b.val := by
  change c.bv.toInt = a.bv.toInt - b.bv.toInt
  rw [h, BitVec.toInt_sub]
  exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)

theorem avx2_butterfly_spec (a b : M256) (f : ml_dsa.ntt.avx2.Factor) (B : Int)
    (hB : B + Q_INT ≤ 2 ^ 31)
    (ha : ∀ l : Fin 8, -B < (vecLane a l).val ∧ (vecLane a l).val < B)
    (hf : ∀ l : Fin 8,
      -4190208 ≤ (vecLane f.zeta l).val ∧ (vecLane f.zeta l).val ≤ 4190208 ∧
      (vecLane f.zeta_qinv l).bv = (vecLane f.zeta l).bv * QINV_I32.bv)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true) :
    ∃ a' b' : M256, ml_dsa.ntt.avx2.butterfly a b f = ok (a', b') ∧
      ∀ l : Fin 8,
        -(B + Q_INT) < (vecLane a' l).val ∧ (vecLane a' l).val < B + Q_INT ∧
        -(B + Q_INT) < (vecLane b' l).val ∧ (vecLane b' l).val < B + Q_INT ∧
        ((vecLane a' l).val : MLDSA.Coeff) =
          ((vecLane a l).val : MLDSA.Coeff) +
            ((vecLane b l).val : MLDSA.Coeff) * ((vecLane f.zeta l).val : MLDSA.Coeff) * R_ZMOD⁻¹ ∧
        ((vecLane b' l).val : MLDSA.Coeff) =
          ((vecLane a l).val : MLDSA.Coeff) -
            ((vecLane b l).val : MLDSA.Coeff) * ((vecLane f.zeta l).val : MLDSA.Coeff) * R_ZMOD⁻¹ := by
  unfold ml_dsa.ntt.avx2.butterfly
  obtain ⟨t, ht, ht_l⟩ := avx2_multiply_spec b f havx havx2 hf
  obtain ⟨a', ha', ha'_l⟩ := mm256_add_epi32_spec a t havx2
  obtain ⟨b', hb', hb'_l⟩ := mm256_sub_epi32_spec a t havx2
  rw [ht, bind_ok, ha', bind_ok, hb', bind_ok]
  refine ⟨a', b', rfl, fun l => ?_⟩
  have htl := ht_l l
  have hal := ha l
  have hadd : (vecLane a' l).val = (vecLane a l).val + (vecLane t l).val :=
    i32_add_no_overflow _ _ _ (ha'_l l) (by omega) (by omega)
  have hsub : (vecLane b' l).val = (vecLane a l).val - (vecLane t l).val :=
    i32_sub_no_overflow _ _ _ (hb'_l l) (by omega) (by omega)
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
  · rw [hadd, Int.cast_add, htl.2.2]
  · rw [hsub, Int.cast_sub, htl.2.2]

theorem avx2_inverse_butterfly_spec (a b : M256) (f : ml_dsa.ntt.avx2.Factor) (B : Int)
    (hB : 2 * B ≤ 2 ^ 31)
    (ha : ∀ l : Fin 8, -B < (vecLane a l).val ∧ (vecLane a l).val < B)
    (hb : ∀ l : Fin 8, -B < (vecLane b l).val ∧ (vecLane b l).val < B)
    (hf : ∀ l : Fin 8,
      -4190208 ≤ (vecLane f.zeta l).val ∧ (vecLane f.zeta l).val ≤ 4190208 ∧
      (vecLane f.zeta_qinv l).bv = (vecLane f.zeta l).bv * QINV_I32.bv)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true) :
    ∃ a' b' : M256, ml_dsa.ntt.avx2.inverse_butterfly a b f = ok (a', b') ∧
      ∀ l : Fin 8,
        -(2 * B) < (vecLane a' l).val ∧ (vecLane a' l).val < 2 * B ∧
        -Q_INT < (vecLane b' l).val ∧ (vecLane b' l).val < Q_INT ∧
        ((vecLane a' l).val : MLDSA.Coeff) =
          ((vecLane a l).val : MLDSA.Coeff) + ((vecLane b l).val : MLDSA.Coeff) ∧
        ((vecLane b' l).val : MLDSA.Coeff) =
          (((vecLane a l).val : MLDSA.Coeff) - ((vecLane b l).val : MLDSA.Coeff)) *
            ((vecLane f.zeta l).val : MLDSA.Coeff) * R_ZMOD⁻¹ := by
  unfold ml_dsa.ntt.avx2.inverse_butterfly
  obtain ⟨a', ha', ha'_l⟩ := mm256_add_epi32_spec a b havx2
  obtain ⟨d, hd, hd_l⟩ := mm256_sub_epi32_spec a b havx2
  obtain ⟨b', hb', hb'_l⟩ := avx2_multiply_spec d f havx havx2 hf
  rw [ha', bind_ok, hd, bind_ok, hb', bind_ok]
  refine ⟨a', b', rfl, fun l => ?_⟩
  have hal := ha l
  have hbl := hb l
  have hadd : (vecLane a' l).val = (vecLane a l).val + (vecLane b l).val :=
    i32_add_no_overflow _ _ _ (ha'_l l) (by omega) (by omega)
  have hsub : (vecLane d l).val = (vecLane a l).val - (vecLane b l).val :=
    i32_sub_no_overflow _ _ _ (hd_l l) (by omega) (by omega)
  have hm := hb'_l l
  refine ⟨by omega, by omega, hm.1, hm.2.1, ?_, ?_⟩
  · rw [hadd, Int.cast_add]
  · rw [hm.2.2, hsub, Int.cast_sub]

-- ============================================================================
-- Section 2: AVX2 Lane Shuffle Specs (swap_halves, swap_pairs, split_lanes, interleave_lanes)
-- ============================================================================

private theorem vecLane_ofLanes32 (x0 x1 x2 x3 x4 x5 x6 x7 : BitVec 32) :
    let v : M256 := ⟨ofLanes32 x0 x1 x2 x3 x4 x5 x6 x7⟩
    vecLane v 0 = ⟨x0⟩ ∧ vecLane v 1 = ⟨x1⟩ ∧ vecLane v 2 = ⟨x2⟩ ∧ vecLane v 3 = ⟨x3⟩ ∧
    vecLane v 4 = ⟨x4⟩ ∧ vecLane v 5 = ⟨x5⟩ ∧ vecLane v 6 = ⟨x6⟩ ∧ vecLane v 7 = ⟨x7⟩ := by
  dsimp only [vecLane]
  have h := fun (i : Fin 8) => getLane32_ofLanes32 x0 x1 x2 x3 x4 x5 x6 x7 i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply iscalar_eq_of_bv; exact h _)

private theorem vecLane_ofLanes64 (v0 v1 v2 v3 : M256) (k0 k1 k2 k3 : Fin 4) :
    let v : M256 := ⟨ofLanes64 (getLane64 v0.bits k0.val) (getLane64 v1.bits k1.val)
      (getLane64 v2.bits k2.val) (getLane64 v3.bits k3.val)⟩
    vecLane v 0 = vecLane v0 ⟨2 * k0.val, by omega⟩ ∧
    vecLane v 1 = vecLane v0 ⟨2 * k0.val + 1, by omega⟩ ∧
    vecLane v 2 = vecLane v1 ⟨2 * k1.val, by omega⟩ ∧
    vecLane v 3 = vecLane v1 ⟨2 * k1.val + 1, by omega⟩ ∧
    vecLane v 4 = vecLane v2 ⟨2 * k2.val, by omega⟩ ∧
    vecLane v 5 = vecLane v2 ⟨2 * k2.val + 1, by omega⟩ ∧
    vecLane v 6 = vecLane v3 ⟨2 * k3.val, by omega⟩ ∧
    vecLane v 7 = vecLane v3 ⟨2 * k3.val + 1, by omega⟩ := by
  intro v
  have h64 : ∀ (j : Fin 4),
      (vecLane64 v j).bv =
        match j.val with
        | 0 => (vecLane64 v0 k0).bv
        | 1 => (vecLane64 v1 k1).bv
        | 2 => (vecLane64 v2 k2).bv
        | _ => (vecLane64 v3 k3).bv := fun j =>
    getLane64_ofLanes64 _ _ _ _ j
  have hev : ∀ (j : Fin 4) (u : M256) (ku : Fin 4),
      (vecLane64 v j).bv = (vecLane64 u ku).bv →
      vecLane v ⟨2 * j.val, by omega⟩ = vecLane u ⟨2 * ku.val, by omega⟩ := fun j u ku h => by
    apply iscalar_eq_of_bv
    exact (vecLane_even_eq_trunc64 v j).trans ((congrArg (BitVec.truncate 32) h).trans (vecLane_even_eq_trunc64 u ku).symm)
  have hod : ∀ (j : Fin 4) (u : M256) (ku : Fin 4),
      (vecLane64 v j).bv = (vecLane64 u ku).bv →
      vecLane v ⟨2 * j.val + 1, by omega⟩ = vecLane u ⟨2 * ku.val + 1, by omega⟩ := fun j u ku h => by
    apply iscalar_eq_of_bv
    exact (vecLane_odd_eq_shr64 v j).trans ((congrArg (fun (x : BitVec 64) => (x >>> 32).truncate 32) h).trans (vecLane_odd_eq_shr64 u ku).symm)
  exact ⟨hev 0 v0 k0 (h64 0), hod 0 v0 k0 (h64 0),
         hev 1 v1 k1 (h64 1), hod 1 v1 k1 (h64 1),
         hev 2 v2 k2 (h64 2), hod 2 v2 k2 (h64 2),
         hev 3 v3 k3 (h64 3), hod 3 v3 k3 (h64 3)⟩

theorem avx2_swap_halves_spec (a b : M256) (havx2 : target_feature_enabled "avx2" = true) :
    ∃ r0 r1 : M256, ml_dsa.ntt.avx2.swap_halves a b = ok (r0, r1) ∧
      vecLane r0 0 = vecLane a 0 ∧ vecLane r0 1 = vecLane a 1 ∧
      vecLane r0 2 = vecLane a 2 ∧ vecLane r0 3 = vecLane a 3 ∧
      vecLane r0 4 = vecLane b 0 ∧ vecLane r0 5 = vecLane b 1 ∧
      vecLane r0 6 = vecLane b 2 ∧ vecLane r0 7 = vecLane b 3 ∧
      vecLane r1 0 = vecLane a 4 ∧ vecLane r1 1 = vecLane a 5 ∧
      vecLane r1 2 = vecLane a 6 ∧ vecLane r1 3 = vecLane a 7 ∧
      vecLane r1 4 = vecLane b 4 ∧ vecLane r1 5 = vecLane b 5 ∧
      vecLane r1 6 = vecLane b 6 ∧ vecLane r1 7 = vecLane b 7 := by
  unfold ml_dsa.ntt.avx2.swap_halves
    core.core_arch.x86.avx2._mm256_permute2x128_si256
    core.core_arch.x86.avx2._mm256_permute2x128_si256_1
  simp only [TargetFeature.require, TargetFeature.hasAllNames, havx2, List.all_cons, List.all_nil, Bool.and_true, ↓reduceIte, bind_ok]
  refine ⟨_, _, rfl, ?_⟩
  have h0 := vecLane_ofLanes64 a a b b 0 1 0 1
  have h1 := vecLane_ofLanes64 a a b b 2 3 2 3
  exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2,
         h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2⟩

theorem avx2_swap_pairs_spec (a b : M256) (havx2 : target_feature_enabled "avx2" = true) :
    ∃ r0 r1 : M256, ml_dsa.ntt.avx2.swap_pairs a b = ok (r0, r1) ∧
      vecLane r0 0 = vecLane a 0 ∧ vecLane r0 1 = vecLane a 1 ∧
      vecLane r0 2 = vecLane b 0 ∧ vecLane r0 3 = vecLane b 1 ∧
      vecLane r0 4 = vecLane a 4 ∧ vecLane r0 5 = vecLane a 5 ∧
      vecLane r0 6 = vecLane b 4 ∧ vecLane r0 7 = vecLane b 5 ∧
      vecLane r1 0 = vecLane a 2 ∧ vecLane r1 1 = vecLane a 3 ∧
      vecLane r1 2 = vecLane b 2 ∧ vecLane r1 3 = vecLane b 3 ∧
      vecLane r1 4 = vecLane a 6 ∧ vecLane r1 5 = vecLane a 7 ∧
      vecLane r1 6 = vecLane b 6 ∧ vecLane r1 7 = vecLane b 7 := by
  unfold ml_dsa.ntt.avx2.swap_pairs
    core.core_arch.x86.avx2._mm256_unpacklo_epi64
    core.core_arch.x86.avx2._mm256_unpackhi_epi64
  simp only [TargetFeature.require, TargetFeature.hasAllNames, havx2, List.all_cons, List.all_nil, Bool.and_true, ↓reduceIte, bind_ok]
  refine ⟨_, _, rfl, ?_⟩
  have h0 := vecLane_ofLanes64 a b a b 0 0 2 2
  have h1 := vecLane_ofLanes64 a b a b 1 1 3 3
  exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2,
         h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2⟩

theorem avx2_interleave_lanes_spec (a b : M256) (havx2 : target_feature_enabled "avx2" = true) :
    ∃ r0 r1 : M256, ml_dsa.ntt.avx2.interleave_lanes a b = ok (r0, r1) ∧
      vecLane r0 0 = vecLane a 0 ∧ vecLane r0 1 = vecLane b 0 ∧
      vecLane r0 2 = vecLane a 1 ∧ vecLane r0 3 = vecLane b 1 ∧
      vecLane r0 4 = vecLane a 4 ∧ vecLane r0 5 = vecLane b 4 ∧
      vecLane r0 6 = vecLane a 5 ∧ vecLane r0 7 = vecLane b 5 ∧
      vecLane r1 0 = vecLane a 2 ∧ vecLane r1 1 = vecLane b 2 ∧
      vecLane r1 2 = vecLane a 3 ∧ vecLane r1 3 = vecLane b 3 ∧
      vecLane r1 4 = vecLane a 6 ∧ vecLane r1 5 = vecLane b 6 ∧
      vecLane r1 6 = vecLane a 7 ∧ vecLane r1 7 = vecLane b 7 := by
  unfold ml_dsa.ntt.avx2.interleave_lanes
    core.core_arch.x86.avx2._mm256_unpacklo_epi32
    core.core_arch.x86.avx2._mm256_unpackhi_epi32
  simp only [TargetFeature.require, TargetFeature.hasAllNames, havx2, List.all_cons, List.all_nil, Bool.and_true, ↓reduceIte, bind_ok]
  refine ⟨_, _, rfl, ?_⟩
  have h0 := vecLane_ofLanes32 (getLane32 a.bits 0) (getLane32 b.bits 0)
    (getLane32 a.bits 1) (getLane32 b.bits 1) (getLane32 a.bits 4) (getLane32 b.bits 4)
    (getLane32 a.bits 5) (getLane32 b.bits 5)
  have h1 := vecLane_ofLanes32 (getLane32 a.bits 2) (getLane32 b.bits 2)
    (getLane32 a.bits 3) (getLane32 b.bits 3) (getLane32 a.bits 6) (getLane32 b.bits 6)
    (getLane32 a.bits 7) (getLane32 b.bits 7)
  exact ⟨h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1, h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2,
         h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1, h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2⟩

theorem avx2_split_lanes_spec (a b : M256) (havx2 : target_feature_enabled "avx2" = true) :
    ∃ r0 r1 : M256, ml_dsa.ntt.avx2.split_lanes a b = ok (r0, r1) ∧
      vecLane r0 0 = vecLane a 0 ∧ vecLane r0 1 = vecLane b 0 ∧
      vecLane r0 2 = vecLane a 2 ∧ vecLane r0 3 = vecLane b 2 ∧
      vecLane r0 4 = vecLane a 4 ∧ vecLane r0 5 = vecLane b 4 ∧
      vecLane r0 6 = vecLane a 6 ∧ vecLane r0 7 = vecLane b 6 ∧
      vecLane r1 0 = vecLane a 1 ∧ vecLane r1 1 = vecLane b 1 ∧
      vecLane r1 2 = vecLane a 3 ∧ vecLane r1 3 = vecLane b 3 ∧
      vecLane r1 4 = vecLane a 5 ∧ vecLane r1 5 = vecLane b 5 ∧
      vecLane r1 6 = vecLane a 7 ∧ vecLane r1 7 = vecLane b 7 := by
  unfold ml_dsa.ntt.avx2.split_lanes
  obtain ⟨m0, m1, hmid, hm⟩ := avx2_interleave_lanes_spec a b havx2
  unfold ml_dsa.ntt.avx2.interleave_lanes at hmid
  obtain ⟨r0, r1, hsp, hr⟩ := avx2_swap_pairs_spec m0 m1 havx2
  have hrun : (do
      let mi ← core.core_arch.x86.avx2._mm256_unpacklo_epi32 a b
      let mi1 ← core.core_arch.x86.avx2._mm256_unpackhi_epi32 a b
      ml_dsa.ntt.avx2.swap_pairs mi mi1) = ok (r0, r1) := by
    unfold core.core_arch.x86.avx2._mm256_unpacklo_epi32 core.core_arch.x86.avx2._mm256_unpackhi_epi32 at hmid ⊢
    simp only [TargetFeature.require, TargetFeature.hasAllNames, havx2, List.all_cons, List.all_nil, Bool.and_true, ↓reduceIte, bind_ok, Result.ok.injEq, Prod.mk.injEq] at hmid ⊢
    rw [hmid.1, hmid.2]; exact hsp
  refine ⟨r0, r1, hrun, ?_⟩
  rcases hm with ⟨hm00, hm01, hm02, hm03, hm04, hm05, hm06, hm07,
                  hm10, hm11, hm12, hm13, hm14, hm15, hm16, hm17⟩
  rcases hr with ⟨hr00, hr01, hr02, hr03, hr04, hr05, hr06, hr07,
                  hr10, hr11, hr12, hr13, hr14, hr15, hr16, hr17⟩
  exact ⟨hr00.trans hm00, hr01.trans hm01, hr02.trans hm10, hr03.trans hm11,
         hr04.trans hm04, hr05.trans hm05, hr06.trans hm14, hr07.trans hm15,
         hr10.trans hm02, hr11.trans hm03, hr12.trans hm12, hr13.trans hm13,
         hr14.trans hm06, hr15.trans hm07, hr16.trans hm16, hr17.trans hm17⟩

-- ============================================================================
-- Section 3: AVX2 Zeta / Inverse Zeta / Lanes.new / Lanes.factor Specs
-- ============================================================================

private theorem neg_i32_exact (x : I32) (hlo : -4190208 ≤ x.val) (hhi : x.val ≤ 4190208) :
    ∃ y : I32, (-. x) = ok y ∧ y.val = -x.val ∧ -4190208 ≤ y.val ∧ y.val ≤ 4190208 := by
  obtain ⟨y, hy, hy_val⟩ := of_wp (e := -. x) (P := fun y => y.val = -x.val) (by step; omega)
  exact ⟨y, hy, hy_val, by omega, by omega⟩

theorem avx2_zeta_spec (blocks j : Usize) (hidx : blocks.val + j.val < 256)
    (havx : target_feature_enabled "avx" = true) :
    ∃ f : ml_dsa.ntt.avx2.Factor, ml_dsa.ntt.avx2.zeta blocks j = ok f ∧
      ∀ l : Fin 8,
        -4190208 ≤ (vecLane f.zeta l).val ∧ (vecLane f.zeta l).val ≤ 4190208 ∧
        (vecLane f.zeta_qinv l).bv = (vecLane f.zeta l).bv * QINV_I32.bv ∧
        ((vecLane f.zeta l).val : MLDSA.Coeff) =
          vcvioZeta (blocks.val + j.val) * R_ZMOD := by
  unfold ml_dsa.ntt.avx2.zeta
  obtain ⟨zs, hzs, hzs_all⟩ := avx2_zetas_spec
  have hzs_bd := fun k hk => And.intro (hzs_all k hk).1 (hzs_all k hk).2.1
  have hzs_eq := fun k hk => (hzs_all k hk).2.2
  obtain ⟨idx, hidx_eq, hidx_val⟩ := of_wp (e := blocks + j)
    (P := fun x => x.val = blocks.val + j.val) (by step; omega)
  obtain ⟨zval, hzval, hzval_eq⟩ := of_wp (e := Array.index_usize zs idx)
    (P := fun x => x = zs.val[idx.val]'(by rw [zs.property]; show idx.val < 256; omega)) (by step; assumption)
  obtain ⟨f, hf, hfl⟩ := avx2_factor_splat_spec zval havx
  rw [hzs, bind_ok, hidx_eq, bind_ok, hzval, bind_ok, hf]
  refine ⟨f, rfl, fun l => ?_⟩
  have h1 := hfl l
  have hbd := hzs_bd (blocks.val + j.val) hidx
  have heq := hzs_eq (blocks.val + j.val) hidx
  have hzv : zval = zs.val[blocks.val + j.val]'(by rw [zs.property]; exact hidx) := by
    rw [hzval_eq]; simp only [hidx_val]
  rw [h1.1]
  exact ⟨by rw [hzv]; exact hbd.1, by rw [hzv]; exact hbd.2, h1.2, by rw [hzv]; exact heq⟩

theorem avx2_inverse_zeta_spec (blocks j : Usize)
    (hb_pos : 0 < blocks.val) (hb_le : blocks.val ≤ 128) (hj_lt : j.val < blocks.val)
    (havx : target_feature_enabled "avx" = true) :
    ∃ f : ml_dsa.ntt.avx2.Factor, ml_dsa.ntt.avx2.inverse_zeta blocks j = ok f ∧
      ∀ l : Fin 8,
        -4190208 ≤ (vecLane f.zeta l).val ∧ (vecLane f.zeta l).val ≤ 4190208 ∧
        (vecLane f.zeta_qinv l).bv = (vecLane f.zeta l).bv * QINV_I32.bv ∧
        ((vecLane f.zeta l).val : MLDSA.Coeff) =
          -(vcvioZeta (2 * blocks.val - 1 - j.val) * R_ZMOD) := by
  unfold ml_dsa.ntt.avx2.inverse_zeta
  obtain ⟨zs, hzs, hzs_all⟩ := avx2_zetas_spec
  have hzs_bd := fun k hk => And.intro (hzs_all k hk).1 (hzs_all k hk).2.1
  have hzs_eq := fun k hk => (hzs_all k hk).2.2
  obtain ⟨i, hi, hi_val⟩ := of_wp (e := 2#usize * blocks)
    (P := fun x => x.val = 2 * blocks.val) (by step; omega)
  obtain ⟨i1, hi1, hi1_val⟩ := of_wp (e := i - 1#usize)
    (P := fun x => x.val = 2 * blocks.val - 1) (by step; omega)
  obtain ⟨i2, hi2, hi2_val⟩ := of_wp (e := i1 - j)
    (P := fun x => x.val = 2 * blocks.val - 1 - j.val) (by step; omega)
  have hi2_lt : 2 * blocks.val - 1 - j.val < 256 := by omega
  obtain ⟨zval, hzval, hzval_eq⟩ := of_wp (e := Array.index_usize zs i2)
    (P := fun x => x = zs.val[i2.val]'(by rw [zs.property]; show i2.val < 256; omega)) (by step; assumption)
  have hzv : zval = zs.val[2 * blocks.val - 1 - j.val]'(by rw [zs.property]; exact hi2_lt) := by
    rw [hzval_eq]; simp only [hi2_val]
  have hbd := hzs_bd (2 * blocks.val - 1 - j.val) hi2_lt
  have heq := hzs_eq (2 * blocks.val - 1 - j.val) hi2_lt
  obtain ⟨nz, hnz, hnz_val, hnz_lo, hnz_hi⟩ := neg_i32_exact zval (by rw [hzv]; exact hbd.1) (by rw [hzv]; exact hbd.2)
  obtain ⟨f, hf, hfl⟩ := avx2_factor_splat_spec nz havx
  rw [hzs, bind_ok, hi, bind_ok, hi1, bind_ok, hi2, bind_ok, hzval, bind_ok, hnz, bind_ok, hf]
  refine ⟨f, rfl, fun l => ?_⟩
  have h1 := hfl l
  rw [h1.1]
  refine ⟨hnz_lo, hnz_hi, h1.2, ?_⟩
  rw [hnz_val, Int.cast_neg, hzv, heq]

/-- Specification of `Lanes.new first repeat is_inverse`. -/
theorem avx2_lanes_new_spec (first rep : Usize) (is_inv : Bool)
    (hrep : rep.val = 1 ∨ rep.val = 2 ∨ rep.val = 4)
    (hbound : if is_inv then 16 * (8 / rep.val) - 1 ≤ first.val ∧ first.val < 256
              else first.val + 16 * (8 / rep.val) ≤ 256) :
    ∃ L : ml_dsa.ntt.avx2.Lanes, ml_dsa.ntt.avx2.Lanes.new first rep is_inv = ok L ∧
      ∀ (pair : Fin 16) (lane : Fin 8),
        let z := (L.zeta.val[pair.val]'(by rw [L.zeta.property]; exact pair.isLt)).val[lane.val]'(by rw [(L.zeta.val[pair.val]'_).property]; exact lane.isLt);
        let zq := (L.zeta_qinv.val[pair.val]'(by rw [L.zeta_qinv.property]; exact pair.isLt)).val[lane.val]'(by rw [(L.zeta_qinv.val[pair.val]'_).property]; exact lane.isLt);
        let off := pair.val * (8 / rep.val) + lane.val / rep.val;
        -4190208 ≤ z.val ∧ z.val ≤ 4190208 ∧
        zq.bv = z.bv * QINV_I32.bv ∧
        ((z.val : Int) : MLDSA.Coeff) =
          if is_inv then -(vcvioZeta (first.val - off) * R_ZMOD)
          else vcvioZeta (first.val + off) * R_ZMOD := by
  obtain ⟨zs, hzs, hzs_all⟩ := avx2_zetas_spec
  have hzs_bd := fun k hk => And.intro (hzs_all k hk).1 (hzs_all k hk).2.1
  have hzs_eq := fun k hk => (hzs_all k hk).2.2
  have hrep_pos : 0 < rep.val := by omega
  have hinner : ∀ (pair : Usize) (hp : pair.val < 16) (rem : Nat) (lane0 : Usize)
      (a0 a10 : Array (Array I32 8#usize) 16#usize),
      lane0.val + rem = 8 →
      (∀ (p : Fin 16) (l : Fin 8), p.val = pair.val → l.val < lane0.val →
        let z := (a0.val[p.val]'(by rw [a0.property]; exact p.isLt)).val[l.val]'(by rw [(a0.val[p.val]'_).property]; exact l.isLt);
        let zq := (a10.val[p.val]'(by rw [a10.property]; exact p.isLt)).val[l.val]'(by rw [(a10.val[p.val]'_).property]; exact l.isLt);
        let off := p.val * (8 / rep.val) + l.val / rep.val;
        -4190208 ≤ z.val ∧ z.val ≤ 4190208 ∧ zq.bv = z.bv * QINV_I32.bv ∧
        ((z.val : Int) : MLDSA.Coeff) =
          if is_inv then -(vcvioZeta (first.val - off) * R_ZMOD)
          else vcvioZeta (first.val + off) * R_ZMOD) →
      ∃ af a1f : Array (Array I32 8#usize) 16#usize,
        ml_dsa.ntt.avx2.Lanes.new_loop0_loop0 first rep is_inv a0 a10 pair lane0 = ok (af, a1f) ∧
        (∀ (p : Fin 16), p.val ≠ pair.val →
          af.val[p.val]'(by rw [af.property]; exact p.isLt) = a0.val[p.val]'(by rw [a0.property]; exact p.isLt) ∧
          a1f.val[p.val]'(by rw [a1f.property]; exact p.isLt) = a10.val[p.val]'(by rw [a10.property]; exact p.isLt)) ∧
        (∀ (l : Fin 8),
          let z := (af.val[pair.val]'(by rw [af.property]; exact hp)).val[l.val]'(by rw [(af.val[pair.val]'_).property]; exact l.isLt);
          let zq := (a1f.val[pair.val]'(by rw [a1f.property]; exact hp)).val[l.val]'(by rw [(a1f.val[pair.val]'_).property]; exact l.isLt);
          let off := pair.val * (8 / rep.val) + l.val / rep.val;
          -4190208 ≤ z.val ∧ z.val ≤ 4190208 ∧ zq.bv = z.bv * QINV_I32.bv ∧
          ((z.val : Int) : MLDSA.Coeff) =
            if is_inv then -(vcvioZeta (first.val - off) * R_ZMOD)
            else vcvioZeta (first.val + off) * R_ZMOD) := by
    intro pair hp rem
    induction rem with
    | zero =>
      intro lane0 a0 a10 hl0 hpre
      refine ⟨a0, a10, ?_, fun _ _ => ⟨rfl, rfl⟩, fun l => hpre ⟨pair.val, hp⟩ l rfl (by omega)⟩
      unfold ml_dsa.ntt.avx2.Lanes.new_loop0_loop0
      apply loop_step_done; dsimp only; unfold ml_dsa.ntt.avx2.Lanes.new_loop0_loop0.body
      have hnl : ¬(lane0 < 8#usize) := by scalar_tac
      simp [hnl]
    | succ rem ih =>
      intro lane0 a0 a10 hl0 hpre
      have hl_lt : lane0.val < 8 := by omega
      have hlt : lane0 < 8#usize := by scalar_tac
      obtain ⟨i, hi, hi_val⟩ := of_wp (e := 8#usize / rep) (P := fun x => x.val = 8 / rep.val) (by step; omega)
      have hi_le : i.val ≤ 8 := by rw [hi_val]; rcases hrep with h | h | h <;> rw [h] <;> omega
      obtain ⟨i1, hi1, hi1_val⟩ := of_wp (e := pair * i) (P := fun x => x.val = pair.val * (8 / rep.val)) (by
        step; scalar_tac)
      obtain ⟨i2, hi2, hi2_val⟩ := of_wp (e := lane0 / rep) (P := fun x => x.val = lane0.val / rep.val) (by step; omega)
      have hi1_le : i1.val ≤ 128 := by rw [hi1_val]; rcases hrep with h | h | h <;> rw [h] <;> omega
      have hi2_le : i2.val ≤ 8 := by rw [hi2_val]; rcases hrep with h | h | h <;> rw [h] <;> omega
      obtain ⟨off, hoff, hoff_val⟩ := of_wp (e := i1 + i2) (P := fun x => x.val = pair.val * (8 / rep.val) + lane0.val / rep.val) (by
        step; scalar_tac)
      have hoff_lt : off.val < 16 * (8 / rep.val) := by
        rw [hoff_val]; rcases hrep with h | h | h <;> rw [h] <;> omega
      have hzeta_step : ∃ zv : I32,
          (if is_inv then do
             let a2 ← ml_dsa.ntt.avx2.ZETAS
             let i3 ← first - off
             let i4 ← Array.index_usize a2 i3
             -. i4
           else do
             let a2 ← ml_dsa.ntt.avx2.ZETAS
             let i3 ← first + off
             Array.index_usize a2 i3) = ok zv ∧
          -4190208 ≤ zv.val ∧ zv.val ≤ 4190208 ∧
          ((zv.val : Int) : MLDSA.Coeff) =
            if is_inv then -(vcvioZeta (first.val - off.val) * R_ZMOD)
            else vcvioZeta (first.val + off.val) * R_ZMOD := by
        cases is_inv with
        | true =>
          simp only [↓reduceIte] at hbound ⊢
          obtain ⟨i3, hi3, hi3_val⟩ := of_wp (e := first - off) (P := fun x => x.val = first.val - off.val) (by step <;> omega)
          have hi3_lt : first.val - off.val < 256 := by omega
          obtain ⟨i4, hi4, hi4_eq⟩ := of_wp (e := Array.index_usize zs i3)
            (P := fun x => x = zs.val[i3.val]'(by rw [zs.property]; show i3.val < 256; omega)) (by step; assumption)
          have hi4v : i4 = zs.val[first.val - off.val]'(by rw [zs.property]; exact hi3_lt) := by
            rw [hi4_eq]; simp only [hi3_val]
          have hbd := hzs_bd (first.val - off.val) hi3_lt
          have heq := hzs_eq (first.val - off.val) hi3_lt
          obtain ⟨nz, hnz, hnz_val, hnz_lo, hnz_hi⟩ := neg_i32_exact i4 (by rw [hi4v]; exact hbd.1) (by rw [hi4v]; exact hbd.2)
          refine ⟨nz, ?_, hnz_lo, hnz_hi, ?_⟩
          · rw [hzs, bind_ok, hi3, bind_ok, hi4, bind_ok, hnz]
          · rw [hnz_val, Int.cast_neg, hi4v, heq]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hbound ⊢
          obtain ⟨i3, hi3, hi3_val⟩ := of_wp (e := first + off) (P := fun x => x.val = first.val + off.val) (by step; omega)
          have hi3_lt : first.val + off.val < 256 := by omega
          obtain ⟨i4, hi4, hi4_eq⟩ := of_wp (e := Array.index_usize zs i3)
            (P := fun x => x = zs.val[i3.val]'(by rw [zs.property]; show i3.val < 256; omega)) (by step; assumption)
          have hi4v : i4 = zs.val[first.val + off.val]'(by rw [zs.property]; exact hi3_lt) := by
            rw [hi4_eq]; simp only [hi3_val]
          have hbd := hzs_bd (first.val + off.val) hi3_lt
          have heq := hzs_eq (first.val + off.val) hi3_lt
          refine ⟨i4, ?_, by rw [hi4v]; exact hbd.1, by rw [hi4v]; exact hbd.2, by rw [hi4v]; exact heq⟩
          rw [hzs, bind_ok, hi3, bind_ok, hi4]
      obtain ⟨zv, hzv, hzv_lo, hzv_hi, hzv_eq⟩ := hzeta_step
      set zqv : I32 := core.num.I32.wrapping_mul zv ml_dsa.ntt.avx2.QINV
      have hzqv_bv : zqv.bv = zv.bv * QINV_I32.bv := by
        unfold zqv core.num.I32.wrapping_mul IScalar.wrapping_mul ml_dsa.ntt.avx2.QINV QINV_I32; rfl
      obtain ⟨⟨r0, b0⟩, hr0, hr0_val, hb0⟩ := of_wp (e := Array.index_mut_usize a0 pair)
        (P := fun p => p.1 = a0.val[pair.val]'(by rw [a0.property]; exact hp) ∧
          ∀ x, (p.2 x).val = a0.val.set pair.val x) (by step as ⟨_, h1, hb⟩; exact ⟨h1, fun x => by rw [hb]; simp⟩)
      obtain ⟨⟨_, b1⟩, hr1, hb1⟩ := of_wp (e := Array.index_mut_usize r0 lane0)
        (P := fun p => ∀ x, (p.2 x).val = r0.val.set lane0.val x) (by step as ⟨_, _, hb⟩; rw [hb]; simp)
      obtain ⟨⟨r2, b2⟩, hr2, hr2_val, hb2⟩ := of_wp (e := Array.index_mut_usize a10 pair)
        (P := fun p => p.1 = a10.val[pair.val]'(by rw [a10.property]; exact hp) ∧
          ∀ x, (p.2 x).val = a10.val.set pair.val x) (by step as ⟨_, h1, hb⟩; exact ⟨h1, fun x => by rw [hb]; simp⟩)
      obtain ⟨⟨_, b3⟩, hr3, hb3⟩ := of_wp (e := Array.index_mut_usize r2 lane0)
        (P := fun p => ∀ x, (p.2 x).val = r2.val.set lane0.val x) (by step as ⟨_, _, hb⟩; rw [hb]; simp)
      obtain ⟨lane1, hlane1, hlane1_val⟩ := of_wp (e := lane0 + 1#usize)
        (P := fun x => x.val = lane0.val + 1) (by step; omega)
      set a_next := b0 (b1 zv)
      set a1_next := b2 (b3 zqv)
      have hpre_next : ∀ (p : Fin 16) (l : Fin 8), p.val = pair.val → l.val < lane1.val →
          let z := (a_next.val[p.val]'(by rw [a_next.property]; exact p.isLt)).val[l.val]'(by rw [(a_next.val[p.val]'_).property]; exact l.isLt);
          let zq := (a1_next.val[p.val]'(by rw [a1_next.property]; exact p.isLt)).val[l.val]'(by rw [(a1_next.val[p.val]'_).property]; exact l.isLt);
          let off_l := p.val * (8 / rep.val) + l.val / rep.val;
          -4190208 ≤ z.val ∧ z.val ≤ 4190208 ∧ zq.bv = z.bv * QINV_I32.bv ∧
          ((z.val : Int) : MLDSA.Coeff) =
            if is_inv then -(vcvioZeta (first.val - off_l) * R_ZMOD)
            else vcvioZeta (first.val + off_l) * R_ZMOD := by
        intro p l hp_eq hl_lt1
        have ha_p : a_next.val[p.val]'(by rw [a_next.property]; exact p.isLt) = b1 zv := by
          simp [a_next, hb0, hp_eq, a0.property, hp]
        have ha1_p : a1_next.val[p.val]'(by rw [a1_next.property]; exact p.isLt) = b3 zqv := by
          simp [a1_next, hb2, hp_eq, a10.property, hp]
        by_cases hleq : l.val = lane0.val
        · have hz_g : (a_next.val[p.val]'(by rw [a_next.property]; exact p.isLt)).val[l.val]'(by rw [(a_next.val[p.val]'_).property]; exact l.isLt) = zv := by
            simp only [ha_p, hb1, hleq, List.getElem_set_self]
          have hzq_g : (a1_next.val[p.val]'(by rw [a1_next.property]; exact p.isLt)).val[l.val]'(by rw [(a1_next.val[p.val]'_).property]; exact l.isLt) = zqv := by
            simp only [ha1_p, hb3, hleq, List.getElem_set_self]
          dsimp only; rw [hz_g, hzq_g, hp_eq, hleq, ← hoff_val]
          exact ⟨hzv_lo, hzv_hi, hzqv_bv, hzv_eq⟩
        · have hz_g : (a_next.val[p.val]'(by rw [a_next.property]; exact p.isLt)).val[l.val]'(by rw [(a_next.val[p.val]'_).property]; exact l.isLt) =
              (a0.val[p.val]'(by rw [a0.property]; exact p.isLt)).val[l.val]'(by rw [(a0.val[p.val]'_).property]; exact l.isLt) := by
            simp only [ha_p, hb1, List.getElem_set_ne (Ne.symm hleq)]
            have : r0 = a0.val[p.val]'(by rw [a0.property]; exact p.isLt) := hr0_val.trans (by simp only [hp_eq])
            simp only [this]
          have hzq_g : (a1_next.val[p.val]'(by rw [a1_next.property]; exact p.isLt)).val[l.val]'(by rw [(a1_next.val[p.val]'_).property]; exact l.isLt) =
              (a10.val[p.val]'(by rw [a10.property]; exact p.isLt)).val[l.val]'(by rw [(a10.val[p.val]'_).property]; exact l.isLt) := by
            simp only [ha1_p, hb3, List.getElem_set_ne (Ne.symm hleq)]
            have : r2 = a10.val[p.val]'(by rw [a10.property]; exact p.isLt) := hr2_val.trans (by simp only [hp_eq])
            simp only [this]
          dsimp only; rw [hz_g, hzq_g]; exact hpre p l hp_eq (by omega)
      obtain ⟨af, a1f, hloop, hpres, hpost⟩ := ih lane1 a_next a1_next (by omega) hpre_next
      refine ⟨af, a1f, ?_, ?_, hpost⟩
      · unfold ml_dsa.ntt.avx2.Lanes.new_loop0_loop0
        apply loop_step_cont (a' := (a_next, a1_next, lane1))
        · dsimp only; unfold ml_dsa.ntt.avx2.Lanes.new_loop0_loop0.body
          simp only [hlt, ↓reduceIte, hi, hi1, hi2, hoff, bind_ok]
          refine Eq.trans (congrArg (fun x => Std.bind x _) hzv) ?_
          rw [bind_ok, hr0, bind_ok_prod, hr1, bind_ok_prod, lift, bind_ok,
            hr2, bind_ok_prod, hr3, bind_ok_prod, hlane1, bind_ok]
        · exact hloop
      · intro p hp_ne
        have hp1 := hpres p hp_ne
        constructor
        · rw [hp1.1]; simp [a_next, hb0, List.getElem_set_ne (Ne.symm hp_ne)]
        · rw [hp1.2]; simp [a1_next, hb2, List.getElem_set_ne (Ne.symm hp_ne)]
  have houter : ∀ (rem : Nat) (pair0 : Usize) (a0 a10 : Array (Array I32 8#usize) 16#usize),
      pair0.val + rem = 16 →
      (∀ (p : Fin 16) (l : Fin 8), p.val < pair0.val →
        let z := (a0.val[p.val]'(by rw [a0.property]; exact p.isLt)).val[l.val]'(by rw [(a0.val[p.val]'_).property]; exact l.isLt);
        let zq := (a10.val[p.val]'(by rw [a10.property]; exact p.isLt)).val[l.val]'(by rw [(a10.val[p.val]'_).property]; exact l.isLt);
        let off := p.val * (8 / rep.val) + l.val / rep.val;
        -4190208 ≤ z.val ∧ z.val ≤ 4190208 ∧ zq.bv = z.bv * QINV_I32.bv ∧
        ((z.val : Int) : MLDSA.Coeff) =
          if is_inv then -(vcvioZeta (first.val - off) * R_ZMOD)
          else vcvioZeta (first.val + off) * R_ZMOD) →
      ∃ af a1f : Array (Array I32 8#usize) 16#usize,
        ml_dsa.ntt.avx2.Lanes.new_loop0 first rep is_inv a0 a10 pair0 = ok (af, a1f) ∧
        ∀ (p : Fin 16) (l : Fin 8),
          let z := (af.val[p.val]'(by rw [af.property]; exact p.isLt)).val[l.val]'(by rw [(af.val[p.val]'_).property]; exact l.isLt);
          let zq := (a1f.val[p.val]'(by rw [a1f.property]; exact p.isLt)).val[l.val]'(by rw [(a1f.val[p.val]'_).property]; exact l.isLt);
          let off := p.val * (8 / rep.val) + l.val / rep.val;
          -4190208 ≤ z.val ∧ z.val ≤ 4190208 ∧ zq.bv = z.bv * QINV_I32.bv ∧
          ((z.val : Int) : MLDSA.Coeff) =
            if is_inv then -(vcvioZeta (first.val - off) * R_ZMOD)
            else vcvioZeta (first.val + off) * R_ZMOD := by
    intro rem
    induction rem with
    | zero =>
      intro pair0 a0 a10 hp0 hpre
      refine ⟨a0, a10, ?_, fun p l => hpre p l (by omega)⟩
      unfold ml_dsa.ntt.avx2.Lanes.new_loop0
      apply loop_step_done; dsimp only; unfold ml_dsa.ntt.avx2.Lanes.new_loop0.body
      have hnl : ¬(pair0 < 16#usize) := by scalar_tac
      simp [hnl]
    | succ rem ih =>
      intro pair0 a0 a10 hp0 hpre
      have hp_lt : pair0.val < 16 := by omega
      have hlt : pair0 < 16#usize := by scalar_tac
      obtain ⟨a2, a3, hin, hpres, hpost⟩ := hinner pair0 hp_lt 8 0#usize a0 a10 (by simp)
        (fun _ _ _ h => by have : (0#usize).val = 0 := rfl; omega)
      obtain ⟨pair1, hpair1, hpair1_val⟩ := of_wp (e := pair0 + 1#usize)
        (P := fun x => x.val = pair0.val + 1) (by step; omega)
      have hpre1 : ∀ (p : Fin 16) (l : Fin 8), p.val < pair1.val →
          let z := (a2.val[p.val]'(by rw [a2.property]; exact p.isLt)).val[l.val]'(by rw [(a2.val[p.val]'_).property]; exact l.isLt);
          let zq := (a3.val[p.val]'(by rw [a3.property]; exact p.isLt)).val[l.val]'(by rw [(a3.val[p.val]'_).property]; exact l.isLt);
          let off := p.val * (8 / rep.val) + l.val / rep.val;
          -4190208 ≤ z.val ∧ z.val ≤ 4190208 ∧ zq.bv = z.bv * QINV_I32.bv ∧
          ((z.val : Int) : MLDSA.Coeff) =
            if is_inv then -(vcvioZeta (first.val - off) * R_ZMOD)
            else vcvioZeta (first.val + off) * R_ZMOD := by
        intro p l hpl
        by_cases hpeq : p.val = pair0.val
        · have := hpost l; dsimp only at this ⊢; simp only [hpeq]; exact this
        · have hp1 := hpres p hpeq
          dsimp only; rw [hp1.1, hp1.2]; exact hpre p l (by omega)
      obtain ⟨af, a1f, hloop, hfinal⟩ := ih pair1 a2 a3 (by omega) hpre1
      refine ⟨af, a1f, ?_, hfinal⟩
      unfold ml_dsa.ntt.avx2.Lanes.new_loop0
      apply loop_step_cont (a' := (a2, a3, pair1))
      · dsimp only; unfold ml_dsa.ntt.avx2.Lanes.new_loop0.body
        rw [if_pos hlt, hin, bind_ok_prod, hpair1, bind_ok]
      · exact hloop
  unfold ml_dsa.ntt.avx2.Lanes.new
  obtain ⟨af, a1f, hloop, hfinal⟩ := houter 16 0#usize
    (Array.repeat 16#usize (Array.repeat 8#usize 0#i32))
    (Array.repeat 16#usize (Array.repeat 8#usize 0#i32))
    (by decide) (fun _ _ h => by have : (0#usize).val = 0 := rfl; omega)
  dsimp only; rw [hloop, bind_ok_prod]
  exact ⟨{ zeta := af, zeta_qinv := a1f }, rfl, hfinal⟩

/-- Specification of `Lanes.factor`: bitcasts the 8-element `zeta[i]` and `zeta_qinv[i]` rows into a `Factor`. -/
theorem avx2_lanes_factor_spec (L : ml_dsa.ntt.avx2.Lanes) (i : Usize) (hi : i.val < 16) :
    ∃ f : ml_dsa.ntt.avx2.Factor, ml_dsa.ntt.avx2.Lanes.factor L i = ok f ∧
      ∀ l : Fin 8,
        vecLane f.zeta l =
          (L.zeta.val[i.val]'(by rw [L.zeta.property]; exact hi)).val[l.val]'(by rw [(L.zeta.val[i.val]'_).property]; exact l.isLt) ∧
        vecLane f.zeta_qinv l =
          (L.zeta_qinv.val[i.val]'(by rw [L.zeta_qinv.property]; exact hi)).val[l.val]'(by rw [(L.zeta_qinv.val[i.val]'_).property]; exact l.isLt) := by
  unfold ml_dsa.ntt.avx2.Lanes.factor
  obtain ⟨z, hz, hz_eq⟩ := of_wp (e := Array.index_usize L.zeta i)
    (P := fun x => x = L.zeta.val[i.val]'(by rw [L.zeta.property]; exact hi)) (by step; assumption)
  obtain ⟨zq, hzq, hzq_eq⟩ := of_wp (e := Array.index_usize L.zeta_qinv i)
    (P := fun x => x = L.zeta_qinv.val[i.val]'(by rw [L.zeta_qinv.property]; exact hi)) (by step; assumption)
  have hidx8 : ∀ (arr : Array I32 8#usize) (k : Usize) (n : Nat) (hn : k.val = n) (h8 : n < 8),
      Array.index_usize arr k = ok (arr.val[n]'(by rw [arr.property]; exact h8)) := fun arr k n hn h8 => by
    obtain ⟨v, hv, hv_eq⟩ := of_wp (e := Array.index_usize arr k)
      (P := fun x => x = arr.val[k.val]'(by rw [arr.property]; show k.val < 8; omega)) (by step; assumption)
    rw [hv, hv_eq]; simp only [hn]
  rw [hz, bind_ok, hzq, bind_ok,
    hidx8 z 0#usize 0 rfl (by decide), bind_ok, hidx8 z 1#usize 1 rfl (by decide), bind_ok,
    hidx8 z 2#usize 2 rfl (by decide), bind_ok, hidx8 z 3#usize 3 rfl (by decide), bind_ok,
    hidx8 z 4#usize 4 rfl (by decide), bind_ok, hidx8 z 5#usize 5 rfl (by decide), bind_ok,
    hidx8 z 6#usize 6 rfl (by decide), bind_ok, hidx8 z 7#usize 7 rfl (by decide), bind_ok]
  obtain ⟨mi, hmi, hmi_l⟩ := bitcast_i32_8_to_m256_spec
    (Array.make 8#usize [z.val[0]'(by rw [z.property]; decide), z.val[1]'(by rw [z.property]; decide),
      z.val[2]'(by rw [z.property]; decide), z.val[3]'(by rw [z.property]; decide),
      z.val[4]'(by rw [z.property]; decide), z.val[5]'(by rw [z.property]; decide),
      z.val[6]'(by rw [z.property]; decide), z.val[7]'(by rw [z.property]; decide)])
  rw [hmi, bind_ok,
    hidx8 zq 0#usize 0 rfl (by decide), bind_ok, hidx8 zq 1#usize 1 rfl (by decide), bind_ok,
    hidx8 zq 2#usize 2 rfl (by decide), bind_ok, hidx8 zq 3#usize 3 rfl (by decide), bind_ok,
    hidx8 zq 4#usize 4 rfl (by decide), bind_ok, hidx8 zq 5#usize 5 rfl (by decide), bind_ok,
    hidx8 zq 6#usize 6 rfl (by decide), bind_ok, hidx8 zq 7#usize 7 rfl (by decide), bind_ok]
  obtain ⟨mi1, hmi1, hmi1_l⟩ := bitcast_i32_8_to_m256_spec
    (Array.make 8#usize [zq.val[0]'(by rw [zq.property]; decide), zq.val[1]'(by rw [zq.property]; decide),
      zq.val[2]'(by rw [zq.property]; decide), zq.val[3]'(by rw [zq.property]; decide),
      zq.val[4]'(by rw [zq.property]; decide), zq.val[5]'(by rw [zq.property]; decide),
      zq.val[6]'(by rw [zq.property]; decide), zq.val[7]'(by rw [zq.property]; decide)])
  rw [hmi1, bind_ok]
  refine ⟨⟨mi, mi1⟩, rfl, fun l => ⟨?_, ?_⟩⟩
  · rw [hmi_l l, hz_eq]; fin_cases l <;> rfl
  · rw [hmi1_l l, hzq_eq]; fin_cases l <;> rfl

-- ============================================================================
-- Section 4: AVX2 Layer Specs (ntt_layer, ntt_layer_1, ntt_layer_2 and inverses)
-- ============================================================================

private theorem array8_index_usize (x : Array M256 8#usize) (k : Usize) (n : Nat) (hn : k.val = n) (h8 : n < 8) :
    Array.index_usize x k = ok (x.val[n]'(by rw [x.property]; exact h8)) := by
  obtain ⟨v, hv, hv_eq⟩ := of_wp (e := Array.index_usize x k)
    (P := fun v => v = x.val[k.val]'(by rw [x.property]; show k.val < 8; omega)) (by step; assumption)
  rw [hv, hv_eq]; simp only [hn]

/-- Forward layer with stride 4 on 8 vectors: pairs `(m, m+4)` for `m = 0..3` with `zeta blocks j`. -/
theorem avx2_ntt_layer_spec (x : Array M256 8#usize) (blocks j : Usize) (B : Int)
    (hidx : blocks.val + j.val < 256)
    (hB : B + Q_INT ≤ 2 ^ 31)
    (hx : ∀ (m : Fin 8) (l : Fin 8),
      -B < (vecLane (x.val[m.val]'(by rw [x.property]; exact m.isLt)) l).val ∧
      (vecLane (x.val[m.val]'(by rw [x.property]; exact m.isLt)) l).val < B)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true) :
    ∃ y : Array M256 8#usize, ml_dsa.ntt.avx2.ntt_layer x blocks j = ok y ∧
      (∀ (m : Fin 8) (l : Fin 8),
        -(B + Q_INT) < (vecLane (y.val[m.val]'(by rw [y.property]; exact m.isLt)) l).val ∧
        (vecLane (y.val[m.val]'(by rw [y.property]; exact m.isLt)) l).val < B + Q_INT) ∧
      (∀ (m : Fin 4) (l : Fin 8),
        let a := ((vecLane (x.val[m.val]'(by rw [x.property]; show _ < 8; omega)) l).val : MLDSA.Coeff);
        let b := ((vecLane (x.val[m.val + 4]'(by rw [x.property]; show _ < 8; omega)) l).val : MLDSA.Coeff);
        let z := vcvioZeta (blocks.val + j.val);
        ((vecLane (y.val[m.val]'(by rw [y.property]; show _ < 8; omega)) l).val : MLDSA.Coeff) = a + z * b ∧
        ((vecLane (y.val[m.val + 4]'(by rw [y.property]; show _ < 8; omega)) l).val : MLDSA.Coeff) = a - z * b) := by
  unfold ml_dsa.ntt.avx2.ntt_layer
  have hmul_z : ∀ (b z : MLDSA.Coeff), b * (z * R_ZMOD) * R_ZMOD⁻¹ = z * b := fun b z => by
    calc b * (z * R_ZMOD) * R_ZMOD⁻¹ = z * b * (R_ZMOD * R_ZMOD⁻¹) := by ring
      _ = z * b := by rw [r_zmod_mul_inv, mul_one]
  rw [array8_index_usize x 0#usize 0 rfl (by decide), bind_ok,
      array8_index_usize x 1#usize 1 rfl (by decide), bind_ok,
      array8_index_usize x 2#usize 2 rfl (by decide), bind_ok,
      array8_index_usize x 3#usize 3 rfl (by decide), bind_ok,
      array8_index_usize x 4#usize 4 rfl (by decide), bind_ok,
      array8_index_usize x 5#usize 5 rfl (by decide), bind_ok,
      array8_index_usize x 6#usize 6 rfl (by decide), bind_ok,
      array8_index_usize x 7#usize 7 rfl (by decide), bind_ok]
  obtain ⟨f, hf, hfl⟩ := avx2_zeta_spec blocks j hidx havx
  have hfb : ∀ l : Fin 8, -4190208 ≤ (vecLane f.zeta l).val ∧ (vecLane f.zeta l).val ≤ 4190208 ∧
      (vecLane f.zeta_qinv l).bv = (vecLane f.zeta l).bv * QINV_I32.bv :=
    fun l => ⟨(hfl l).1, (hfl l).2.1, (hfl l).2.2.1⟩
  obtain ⟨y0, y4, hb0, hbl0⟩ := avx2_butterfly_spec (x.val[0]'(by rw [x.property]; decide)) (x.val[4]'(by rw [x.property]; decide)) f B hB (hx 0) hfb havx havx2
  obtain ⟨y1, y5, hb1, hbl1⟩ := avx2_butterfly_spec (x.val[1]'(by rw [x.property]; decide)) (x.val[5]'(by rw [x.property]; decide)) f B hB (hx 1) hfb havx havx2
  obtain ⟨y2, y6, hb2, hbl2⟩ := avx2_butterfly_spec (x.val[2]'(by rw [x.property]; decide)) (x.val[6]'(by rw [x.property]; decide)) f B hB (hx 2) hfb havx havx2
  obtain ⟨y3, y7, hb3, hbl3⟩ := avx2_butterfly_spec (x.val[3]'(by rw [x.property]; decide)) (x.val[7]'(by rw [x.property]; decide)) f B hB (hx 3) hfb havx havx2
  rw [hf, bind_ok, hb0, bind_ok_prod, hb1, bind_ok_prod, hb2, bind_ok_prod, hb3, bind_ok_prod]
  refine ⟨_, rfl, ?_, ?_⟩
  · intro m l
    fin_cases m
    · exact ⟨(hbl0 l).1, (hbl0 l).2.1⟩
    · exact ⟨(hbl1 l).1, (hbl1 l).2.1⟩
    · exact ⟨(hbl2 l).1, (hbl2 l).2.1⟩
    · exact ⟨(hbl3 l).1, (hbl3 l).2.1⟩
    · exact ⟨(hbl0 l).2.2.1, (hbl0 l).2.2.2.1⟩
    · exact ⟨(hbl1 l).2.2.1, (hbl1 l).2.2.2.1⟩
    · exact ⟨(hbl2 l).2.2.1, (hbl2 l).2.2.2.1⟩
    · exact ⟨(hbl3 l).2.2.1, (hbl3 l).2.2.2.1⟩
  · intro m l
    fin_cases m
    · exact ⟨by erw [(hbl0 l).2.2.2.2.1, (hfl l).2.2.2, hmul_z],
             by erw [(hbl0 l).2.2.2.2.2, (hfl l).2.2.2, hmul_z]⟩
    · exact ⟨by erw [(hbl1 l).2.2.2.2.1, (hfl l).2.2.2, hmul_z],
             by erw [(hbl1 l).2.2.2.2.2, (hfl l).2.2.2, hmul_z]⟩
    · exact ⟨by erw [(hbl2 l).2.2.2.2.1, (hfl l).2.2.2, hmul_z],
             by erw [(hbl2 l).2.2.2.2.2, (hfl l).2.2.2, hmul_z]⟩
    · exact ⟨by erw [(hbl3 l).2.2.2.2.1, (hfl l).2.2.2, hmul_z],
             by erw [(hbl3 l).2.2.2.2.2, (hfl l).2.2.2, hmul_z]⟩

/-- Forward layer with stride 2 on 8 vectors: pairs `(0,2),(1,3)` with `zeta blocks j` and `(4,6),(5,7)` with `zeta blocks (j+1)`. -/
theorem avx2_ntt_layer_1_spec (x : Array M256 8#usize) (blocks j : Usize) (B : Int)
    (hidx : blocks.val + j.val + 1 < 256)
    (hB : B + Q_INT ≤ 2 ^ 31)
    (hx : ∀ (m : Fin 8) (l : Fin 8),
      -B < (vecLane (x.val[m.val]'(by rw [x.property]; exact m.isLt)) l).val ∧
      (vecLane (x.val[m.val]'(by rw [x.property]; exact m.isLt)) l).val < B)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true) :
    ∃ y : Array M256 8#usize, ml_dsa.ntt.avx2.ntt_layer_1 x blocks j = ok y ∧
      (∀ (m : Fin 8) (l : Fin 8),
        -(B + Q_INT) < (vecLane (y.val[m.val]'(by rw [y.property]; exact m.isLt)) l).val ∧
        (vecLane (y.val[m.val]'(by rw [y.property]; exact m.isLt)) l).val < B + Q_INT) ∧
      (∀ (blk : Fin 2) (m : Fin 2) (l : Fin 8),
        let a := ((vecLane (x.val[4 * blk.val + m.val]'(by rw [x.property]; show _ < 8; omega)) l).val : MLDSA.Coeff);
        let b := ((vecLane (x.val[4 * blk.val + m.val + 2]'(by rw [x.property]; show _ < 8; omega)) l).val : MLDSA.Coeff);
        let z := vcvioZeta (blocks.val + j.val + blk.val);
        ((vecLane (y.val[4 * blk.val + m.val]'(by rw [y.property]; show _ < 8; omega)) l).val : MLDSA.Coeff) = a + z * b ∧
        ((vecLane (y.val[4 * blk.val + m.val + 2]'(by rw [y.property]; show _ < 8; omega)) l).val : MLDSA.Coeff) = a - z * b) := by
  unfold ml_dsa.ntt.avx2.ntt_layer_1
  have hmul_z : ∀ (b z : MLDSA.Coeff), b * (z * R_ZMOD) * R_ZMOD⁻¹ = z * b := fun b z => by
    calc b * (z * R_ZMOD) * R_ZMOD⁻¹ = z * b * (R_ZMOD * R_ZMOD⁻¹) := by ring
      _ = z * b := by rw [r_zmod_mul_inv, mul_one]
  rw [array8_index_usize x 0#usize 0 rfl (by decide), bind_ok,
      array8_index_usize x 1#usize 1 rfl (by decide), bind_ok,
      array8_index_usize x 2#usize 2 rfl (by decide), bind_ok,
      array8_index_usize x 3#usize 3 rfl (by decide), bind_ok,
      array8_index_usize x 4#usize 4 rfl (by decide), bind_ok,
      array8_index_usize x 5#usize 5 rfl (by decide), bind_ok,
      array8_index_usize x 6#usize 6 rfl (by decide), bind_ok,
      array8_index_usize x 7#usize 7 rfl (by decide), bind_ok]
  obtain ⟨flo, hflo, hflol⟩ := avx2_zeta_spec blocks j (by omega) havx
  obtain ⟨j1, hj1, hj1_val⟩ := of_wp (e := j + 1#usize) (P := fun u => u.val = j.val + 1) (by step; omega)
  obtain ⟨fhi, hfhi, hfhil⟩ := avx2_zeta_spec blocks j1 (by omega) havx
  have hflob : ∀ l : Fin 8, -4190208 ≤ (vecLane flo.zeta l).val ∧ (vecLane flo.zeta l).val ≤ 4190208 ∧
      (vecLane flo.zeta_qinv l).bv = (vecLane flo.zeta l).bv * QINV_I32.bv :=
    fun l => ⟨(hflol l).1, (hflol l).2.1, (hflol l).2.2.1⟩
  have hfhib : ∀ l : Fin 8, -4190208 ≤ (vecLane fhi.zeta l).val ∧ (vecLane fhi.zeta l).val ≤ 4190208 ∧
      (vecLane fhi.zeta_qinv l).bv = (vecLane fhi.zeta l).bv * QINV_I32.bv :=
    fun l => ⟨(hfhil l).1, (hfhil l).2.1, (hfhil l).2.2.1⟩
  obtain ⟨y0, y2, hb0, hbl0⟩ := avx2_butterfly_spec (x.val[0]'(by rw [x.property]; decide)) (x.val[2]'(by rw [x.property]; decide)) flo B hB (hx 0) hflob havx havx2
  obtain ⟨y1, y3, hb1, hbl1⟩ := avx2_butterfly_spec (x.val[1]'(by rw [x.property]; decide)) (x.val[3]'(by rw [x.property]; decide)) flo B hB (hx 1) hflob havx havx2
  obtain ⟨y4, y6, hb4, hbl4⟩ := avx2_butterfly_spec (x.val[4]'(by rw [x.property]; decide)) (x.val[6]'(by rw [x.property]; decide)) fhi B hB (hx 4) hfhib havx havx2
  obtain ⟨y5, y7, hb5, hbl5⟩ := avx2_butterfly_spec (x.val[5]'(by rw [x.property]; decide)) (x.val[7]'(by rw [x.property]; decide)) fhi B hB (hx 5) hfhib havx havx2
  rw [hflo, bind_ok, hj1, bind_ok, hfhi, bind_ok,
      hb0, bind_ok_prod, hb1, bind_ok_prod, hb4, bind_ok_prod, hb5, bind_ok_prod]
  refine ⟨_, rfl, ?_, ?_⟩
  · intro m l
    fin_cases m
    · exact ⟨(hbl0 l).1, (hbl0 l).2.1⟩
    · exact ⟨(hbl1 l).1, (hbl1 l).2.1⟩
    · exact ⟨(hbl0 l).2.2.1, (hbl0 l).2.2.2.1⟩
    · exact ⟨(hbl1 l).2.2.1, (hbl1 l).2.2.2.1⟩
    · exact ⟨(hbl4 l).1, (hbl4 l).2.1⟩
    · exact ⟨(hbl5 l).1, (hbl5 l).2.1⟩
    · exact ⟨(hbl4 l).2.2.1, (hbl4 l).2.2.2.1⟩
    · exact ⟨(hbl5 l).2.2.1, (hbl5 l).2.2.2.1⟩
  · intro blk m l
    fin_cases blk <;> fin_cases m
    · exact ⟨by erw [(hbl0 l).2.2.2.2.1, (hflol l).2.2.2, hmul_z]; rfl,
             by erw [(hbl0 l).2.2.2.2.2, (hflol l).2.2.2, hmul_z]; rfl⟩
    · exact ⟨by erw [(hbl1 l).2.2.2.2.1, (hflol l).2.2.2, hmul_z]; rfl,
             by erw [(hbl1 l).2.2.2.2.2, (hflol l).2.2.2, hmul_z]; rfl⟩
    · exact ⟨by erw [(hbl4 l).2.2.2.2.1, (hfhil l).2.2.2, hj1_val, hmul_z, ← Nat.add_assoc]; rfl,
             by erw [(hbl4 l).2.2.2.2.2, (hfhil l).2.2.2, hj1_val, hmul_z, ← Nat.add_assoc]; rfl⟩
    · exact ⟨by erw [(hbl5 l).2.2.2.2.1, (hfhil l).2.2.2, hj1_val, hmul_z, ← Nat.add_assoc]; rfl,
             by erw [(hbl5 l).2.2.2.2.2, (hfhil l).2.2.2, hj1_val, hmul_z, ← Nat.add_assoc]; rfl⟩

/-- Forward layer with stride 1 on 8 vectors: pairs `(2*blk, 2*blk+1)` with `zeta blocks (j+blk)`. -/
theorem avx2_ntt_layer_2_spec (x : Array M256 8#usize) (blocks j : Usize) (B : Int)
    (hidx : blocks.val + j.val + 3 < 256)
    (hB : B + Q_INT ≤ 2 ^ 31)
    (hx : ∀ (m : Fin 8) (l : Fin 8),
      -B < (vecLane (x.val[m.val]'(by rw [x.property]; exact m.isLt)) l).val ∧
      (vecLane (x.val[m.val]'(by rw [x.property]; exact m.isLt)) l).val < B)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true) :
    ∃ y : Array M256 8#usize, ml_dsa.ntt.avx2.ntt_layer_2 x blocks j = ok y ∧
      (∀ (m : Fin 8) (l : Fin 8),
        -(B + Q_INT) < (vecLane (y.val[m.val]'(by rw [y.property]; exact m.isLt)) l).val ∧
        (vecLane (y.val[m.val]'(by rw [y.property]; exact m.isLt)) l).val < B + Q_INT) ∧
      (∀ (blk : Fin 4) (l : Fin 8),
        let a := ((vecLane (x.val[2 * blk.val]'(by rw [x.property]; show _ < 8; omega)) l).val : MLDSA.Coeff);
        let b := ((vecLane (x.val[2 * blk.val + 1]'(by rw [x.property]; show _ < 8; omega)) l).val : MLDSA.Coeff);
        let z := vcvioZeta (blocks.val + j.val + blk.val);
        ((vecLane (y.val[2 * blk.val]'(by rw [y.property]; show _ < 8; omega)) l).val : MLDSA.Coeff) = a + z * b ∧
        ((vecLane (y.val[2 * blk.val + 1]'(by rw [y.property]; show _ < 8; omega)) l).val : MLDSA.Coeff) = a - z * b) := by
  unfold ml_dsa.ntt.avx2.ntt_layer_2
  have hmul_z : ∀ (b z : MLDSA.Coeff), b * (z * R_ZMOD) * R_ZMOD⁻¹ = z * b := fun b z => by
    calc b * (z * R_ZMOD) * R_ZMOD⁻¹ = z * b * (R_ZMOD * R_ZMOD⁻¹) := by ring
      _ = z * b := by rw [r_zmod_mul_inv, mul_one]
  rw [array8_index_usize x 0#usize 0 rfl (by decide), bind_ok,
      array8_index_usize x 1#usize 1 rfl (by decide), bind_ok,
      array8_index_usize x 2#usize 2 rfl (by decide), bind_ok,
      array8_index_usize x 3#usize 3 rfl (by decide), bind_ok,
      array8_index_usize x 4#usize 4 rfl (by decide), bind_ok,
      array8_index_usize x 5#usize 5 rfl (by decide), bind_ok,
      array8_index_usize x 6#usize 6 rfl (by decide), bind_ok,
      array8_index_usize x 7#usize 7 rfl (by decide), bind_ok]
  obtain ⟨f0, hf0, hf0l⟩ := avx2_zeta_spec blocks j (by omega) havx
  obtain ⟨j1, hj1, hj1_val⟩ := of_wp (e := j + 1#usize) (P := fun u => u.val = j.val + 1) (by step; omega)
  obtain ⟨f1, hf1, hf1l⟩ := avx2_zeta_spec blocks j1 (by omega) havx
  obtain ⟨j2, hj2, hj2_val⟩ := of_wp (e := j + 2#usize) (P := fun u => u.val = j.val + 2) (by step; omega)
  obtain ⟨f2, hf2, hf2l⟩ := avx2_zeta_spec blocks j2 (by omega) havx
  obtain ⟨j3, hj3, hj3_val⟩ := of_wp (e := j + 3#usize) (P := fun u => u.val = j.val + 3) (by step; omega)
  obtain ⟨f3, hf3, hf3l⟩ := avx2_zeta_spec blocks j3 (by omega) havx
  obtain ⟨y0, y1, hb0, hbl0⟩ := avx2_butterfly_spec (x.val[0]'(by rw [x.property]; decide)) (x.val[1]'(by rw [x.property]; decide)) f0 B hB (hx 0) (fun l => ⟨(hf0l l).1, (hf0l l).2.1, (hf0l l).2.2.1⟩) havx havx2
  obtain ⟨y2, y3, hb1, hbl1⟩ := avx2_butterfly_spec (x.val[2]'(by rw [x.property]; decide)) (x.val[3]'(by rw [x.property]; decide)) f1 B hB (hx 2) (fun l => ⟨(hf1l l).1, (hf1l l).2.1, (hf1l l).2.2.1⟩) havx havx2
  obtain ⟨y4, y5, hb2, hbl2⟩ := avx2_butterfly_spec (x.val[4]'(by rw [x.property]; decide)) (x.val[5]'(by rw [x.property]; decide)) f2 B hB (hx 4) (fun l => ⟨(hf2l l).1, (hf2l l).2.1, (hf2l l).2.2.1⟩) havx havx2
  obtain ⟨y6, y7, hb3, hbl3⟩ := avx2_butterfly_spec (x.val[6]'(by rw [x.property]; decide)) (x.val[7]'(by rw [x.property]; decide)) f3 B hB (hx 6) (fun l => ⟨(hf3l l).1, (hf3l l).2.1, (hf3l l).2.2.1⟩) havx havx2
  rw [hf0, bind_ok, hb0, bind_ok_prod, hj1, bind_ok, hf1, bind_ok, hb1, bind_ok_prod,
      hj2, bind_ok, hf2, bind_ok, hb2, bind_ok_prod, hj3, bind_ok, hf3, bind_ok, hb3, bind_ok_prod]
  refine ⟨_, rfl, ?_, ?_⟩
  · intro m l
    fin_cases m
    · exact ⟨(hbl0 l).1, (hbl0 l).2.1⟩
    · exact ⟨(hbl0 l).2.2.1, (hbl0 l).2.2.2.1⟩
    · exact ⟨(hbl1 l).1, (hbl1 l).2.1⟩
    · exact ⟨(hbl1 l).2.2.1, (hbl1 l).2.2.2.1⟩
    · exact ⟨(hbl2 l).1, (hbl2 l).2.1⟩
    · exact ⟨(hbl2 l).2.2.1, (hbl2 l).2.2.2.1⟩
    · exact ⟨(hbl3 l).1, (hbl3 l).2.1⟩
    · exact ⟨(hbl3 l).2.2.1, (hbl3 l).2.2.2.1⟩
  · intro blk l
    fin_cases blk
    · exact ⟨by erw [(hbl0 l).2.2.2.2.1, (hf0l l).2.2.2, hmul_z]; rfl,
             by erw [(hbl0 l).2.2.2.2.2, (hf0l l).2.2.2, hmul_z]; rfl⟩
    · exact ⟨by erw [(hbl1 l).2.2.2.2.1, (hf1l l).2.2.2, hj1_val, hmul_z, ← Nat.add_assoc]; rfl,
             by erw [(hbl1 l).2.2.2.2.2, (hf1l l).2.2.2, hj1_val, hmul_z, ← Nat.add_assoc]; rfl⟩
    · exact ⟨by erw [(hbl2 l).2.2.2.2.1, (hf2l l).2.2.2, hj2_val, hmul_z, ← Nat.add_assoc]; rfl,
             by erw [(hbl2 l).2.2.2.2.2, (hf2l l).2.2.2, hj2_val, hmul_z, ← Nat.add_assoc]; rfl⟩
    · exact ⟨by erw [(hbl3 l).2.2.2.2.1, (hf3l l).2.2.2, hj3_val, hmul_z, ← Nat.add_assoc]; rfl,
             by erw [(hbl3 l).2.2.2.2.2, (hf3l l).2.2.2, hj3_val, hmul_z, ← Nat.add_assoc]; rfl⟩

/-- Inverse layer with stride 1 on 8 vectors: pairs `(2*blk, 2*blk+1)` with `inverse_zeta blocks (j+blk)`. -/
theorem avx2_ntt_inverse_layer_spec (x : Array M256 8#usize) (blocks j : Usize) (B : Int)
    (hb_pos : 0 < blocks.val) (hb_le : blocks.val ≤ 128) (hj_lt : j.val + 3 < blocks.val)
    (hB_ge : Q_INT ≤ B) (hB : 2 * B ≤ 2 ^ 31)
    (hx : ∀ (m : Fin 8) (l : Fin 8),
      -B < (vecLane (x.val[m.val]'(by rw [x.property]; exact m.isLt)) l).val ∧
      (vecLane (x.val[m.val]'(by rw [x.property]; exact m.isLt)) l).val < B)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true) :
    ∃ y : Array M256 8#usize, ml_dsa.ntt.avx2.ntt_inverse_layer x blocks j = ok y ∧
      (∀ (m : Fin 8) (l : Fin 8),
        -(2 * B) < (vecLane (y.val[m.val]'(by rw [y.property]; exact m.isLt)) l).val ∧
        (vecLane (y.val[m.val]'(by rw [y.property]; exact m.isLt)) l).val < 2 * B) ∧
      (∀ (blk : Fin 4) (l : Fin 8),
        let a := ((vecLane (x.val[2 * blk.val]'(by rw [x.property]; show _ < 8; omega)) l).val : MLDSA.Coeff);
        let b := ((vecLane (x.val[2 * blk.val + 1]'(by rw [x.property]; show _ < 8; omega)) l).val : MLDSA.Coeff);
        let z := vcvioZeta (2 * blocks.val - 1 - (j.val + blk.val));
        ((vecLane (y.val[2 * blk.val]'(by rw [y.property]; show _ < 8; omega)) l).val : MLDSA.Coeff) = a + b ∧
        ((vecLane (y.val[2 * blk.val + 1]'(by rw [y.property]; show _ < 8; omega)) l).val : MLDSA.Coeff) = z * (b - a)) := by
  unfold ml_dsa.ntt.avx2.ntt_inverse_layer
  have hmul_nz : ∀ (a b z : MLDSA.Coeff), (a - b) * -(z * R_ZMOD) * R_ZMOD⁻¹ = z * (b - a) := fun a b z => by
    calc (a - b) * -(z * R_ZMOD) * R_ZMOD⁻¹ = z * (b - a) * (R_ZMOD * R_ZMOD⁻¹) := by ring
      _ = z * (b - a) := by rw [r_zmod_mul_inv, mul_one]
  rw [array8_index_usize x 0#usize 0 rfl (by decide), bind_ok,
      array8_index_usize x 1#usize 1 rfl (by decide), bind_ok,
      array8_index_usize x 2#usize 2 rfl (by decide), bind_ok,
      array8_index_usize x 3#usize 3 rfl (by decide), bind_ok,
      array8_index_usize x 4#usize 4 rfl (by decide), bind_ok,
      array8_index_usize x 5#usize 5 rfl (by decide), bind_ok,
      array8_index_usize x 6#usize 6 rfl (by decide), bind_ok,
      array8_index_usize x 7#usize 7 rfl (by decide), bind_ok]
  obtain ⟨f0, hf0, hf0l⟩ := avx2_inverse_zeta_spec blocks j hb_pos hb_le (by omega) havx
  obtain ⟨j1, hj1, hj1_val⟩ := of_wp (e := j + 1#usize) (P := fun u => u.val = j.val + 1) (by step; omega)
  obtain ⟨f1, hf1, hf1l⟩ := avx2_inverse_zeta_spec blocks j1 hb_pos hb_le (by omega) havx
  obtain ⟨j2, hj2, hj2_val⟩ := of_wp (e := j + 2#usize) (P := fun u => u.val = j.val + 2) (by step; omega)
  obtain ⟨f2, hf2, hf2l⟩ := avx2_inverse_zeta_spec blocks j2 hb_pos hb_le (by omega) havx
  obtain ⟨j3, hj3, hj3_val⟩ := of_wp (e := j + 3#usize) (P := fun u => u.val = j.val + 3) (by step; omega)
  obtain ⟨f3, hf3, hf3l⟩ := avx2_inverse_zeta_spec blocks j3 hb_pos hb_le (by omega) havx
  obtain ⟨y0, y1, hb0, hbl0⟩ := avx2_inverse_butterfly_spec (x.val[0]'(by rw [x.property]; decide)) (x.val[1]'(by rw [x.property]; decide)) f0 B hB (hx 0) (hx 1) (fun l => ⟨(hf0l l).1, (hf0l l).2.1, (hf0l l).2.2.1⟩) havx havx2
  obtain ⟨y2, y3, hb1, hbl1⟩ := avx2_inverse_butterfly_spec (x.val[2]'(by rw [x.property]; decide)) (x.val[3]'(by rw [x.property]; decide)) f1 B hB (hx 2) (hx 3) (fun l => ⟨(hf1l l).1, (hf1l l).2.1, (hf1l l).2.2.1⟩) havx havx2
  obtain ⟨y4, y5, hb2, hbl2⟩ := avx2_inverse_butterfly_spec (x.val[4]'(by rw [x.property]; decide)) (x.val[5]'(by rw [x.property]; decide)) f2 B hB (hx 4) (hx 5) (fun l => ⟨(hf2l l).1, (hf2l l).2.1, (hf2l l).2.2.1⟩) havx havx2
  obtain ⟨y6, y7, hb3, hbl3⟩ := avx2_inverse_butterfly_spec (x.val[6]'(by rw [x.property]; decide)) (x.val[7]'(by rw [x.property]; decide)) f3 B hB (hx 6) (hx 7) (fun l => ⟨(hf3l l).1, (hf3l l).2.1, (hf3l l).2.2.1⟩) havx havx2
  rw [hf0, bind_ok, hb0, bind_ok_prod, hj1, bind_ok, hf1, bind_ok, hb1, bind_ok_prod,
      hj2, bind_ok, hf2, bind_ok, hb2, bind_ok_prod, hj3, bind_ok, hf3, bind_ok, hb3, bind_ok_prod]
  refine ⟨_, rfl, ?_, ?_⟩
  · intro m l
    fin_cases m
    · exact ⟨(hbl0 l).1, (hbl0 l).2.1⟩
    · exact ⟨by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl0 l).2.2.1; unfold Q_INT at *; omega, by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl0 l).2.2.2.1; unfold Q_INT at *; omega⟩
    · exact ⟨(hbl1 l).1, (hbl1 l).2.1⟩
    · exact ⟨by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl1 l).2.2.1; unfold Q_INT at *; omega, by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl1 l).2.2.2.1; unfold Q_INT at *; omega⟩
    · exact ⟨(hbl2 l).1, (hbl2 l).2.1⟩
    · exact ⟨by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl2 l).2.2.1; unfold Q_INT at *; omega, by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl2 l).2.2.2.1; unfold Q_INT at *; omega⟩
    · exact ⟨(hbl3 l).1, (hbl3 l).2.1⟩
    · exact ⟨by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl3 l).2.2.1; unfold Q_INT at *; omega, by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl3 l).2.2.2.1; unfold Q_INT at *; omega⟩
  · intro blk l
    fin_cases blk
    · exact ⟨(hbl0 l).2.2.2.2.1, by erw [(hbl0 l).2.2.2.2.2, (hf0l l).2.2.2, hmul_nz]; rfl⟩
    · exact ⟨(hbl1 l).2.2.2.2.1, by erw [(hbl1 l).2.2.2.2.2, (hf1l l).2.2.2, hj1_val, hmul_nz]; rfl⟩
    · exact ⟨(hbl2 l).2.2.2.2.1, by erw [(hbl2 l).2.2.2.2.2, (hf2l l).2.2.2, hj2_val, hmul_nz]; rfl⟩
    · exact ⟨(hbl3 l).2.2.2.2.1, by erw [(hbl3 l).2.2.2.2.2, (hf3l l).2.2.2, hj3_val, hmul_nz]; rfl⟩

/-- Inverse layer with stride 2 on 8 vectors. -/
theorem avx2_ntt_inverse_layer_1_spec (x : Array M256 8#usize) (blocks j : Usize) (B : Int)
    (hb_pos : 0 < blocks.val) (hb_le : blocks.val ≤ 128) (hj_lt : j.val + 1 < blocks.val)
    (hB_ge : Q_INT ≤ B) (hB : 2 * B ≤ 2 ^ 31)
    (hx : ∀ (m : Fin 8) (l : Fin 8),
      -B < (vecLane (x.val[m.val]'(by rw [x.property]; exact m.isLt)) l).val ∧
      (vecLane (x.val[m.val]'(by rw [x.property]; exact m.isLt)) l).val < B)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true) :
    ∃ y : Array M256 8#usize, ml_dsa.ntt.avx2.ntt_inverse_layer_1 x blocks j = ok y ∧
      (∀ (m : Fin 8) (l : Fin 8),
        -(2 * B) < (vecLane (y.val[m.val]'(by rw [y.property]; exact m.isLt)) l).val ∧
        (vecLane (y.val[m.val]'(by rw [y.property]; exact m.isLt)) l).val < 2 * B) ∧
      (∀ (blk : Fin 2) (m : Fin 2) (l : Fin 8),
        let a := ((vecLane (x.val[4 * blk.val + m.val]'(by rw [x.property]; show _ < 8; omega)) l).val : MLDSA.Coeff);
        let b := ((vecLane (x.val[4 * blk.val + m.val + 2]'(by rw [x.property]; show _ < 8; omega)) l).val : MLDSA.Coeff);
        let z := vcvioZeta (2 * blocks.val - 1 - (j.val + blk.val));
        ((vecLane (y.val[4 * blk.val + m.val]'(by rw [y.property]; show _ < 8; omega)) l).val : MLDSA.Coeff) = a + b ∧
        ((vecLane (y.val[4 * blk.val + m.val + 2]'(by rw [y.property]; show _ < 8; omega)) l).val : MLDSA.Coeff) = z * (b - a)) := by
  unfold ml_dsa.ntt.avx2.ntt_inverse_layer_1
  have hmul_nz : ∀ (a b z : MLDSA.Coeff), (a - b) * -(z * R_ZMOD) * R_ZMOD⁻¹ = z * (b - a) := fun a b z => by
    calc (a - b) * -(z * R_ZMOD) * R_ZMOD⁻¹ = z * (b - a) * (R_ZMOD * R_ZMOD⁻¹) := by ring
      _ = z * (b - a) := by rw [r_zmod_mul_inv, mul_one]
  rw [array8_index_usize x 0#usize 0 rfl (by decide), bind_ok,
      array8_index_usize x 1#usize 1 rfl (by decide), bind_ok,
      array8_index_usize x 2#usize 2 rfl (by decide), bind_ok,
      array8_index_usize x 3#usize 3 rfl (by decide), bind_ok,
      array8_index_usize x 4#usize 4 rfl (by decide), bind_ok,
      array8_index_usize x 5#usize 5 rfl (by decide), bind_ok,
      array8_index_usize x 6#usize 6 rfl (by decide), bind_ok,
      array8_index_usize x 7#usize 7 rfl (by decide), bind_ok]
  obtain ⟨flo, hflo, hflol⟩ := avx2_inverse_zeta_spec blocks j hb_pos hb_le (by omega) havx
  obtain ⟨j1, hj1, hj1_val⟩ := of_wp (e := j + 1#usize) (P := fun u => u.val = j.val + 1) (by step; omega)
  obtain ⟨fhi, hfhi, hfhil⟩ := avx2_inverse_zeta_spec blocks j1 hb_pos hb_le (by omega) havx
  obtain ⟨y0, y2, hb0, hbl0⟩ := avx2_inverse_butterfly_spec (x.val[0]'(by rw [x.property]; decide)) (x.val[2]'(by rw [x.property]; decide)) flo B hB (hx 0) (hx 2) (fun l => ⟨(hflol l).1, (hflol l).2.1, (hflol l).2.2.1⟩) havx havx2
  obtain ⟨y1, y3, hb1, hbl1⟩ := avx2_inverse_butterfly_spec (x.val[1]'(by rw [x.property]; decide)) (x.val[3]'(by rw [x.property]; decide)) flo B hB (hx 1) (hx 3) (fun l => ⟨(hflol l).1, (hflol l).2.1, (hflol l).2.2.1⟩) havx havx2
  obtain ⟨y4, y6, hb4, hbl4⟩ := avx2_inverse_butterfly_spec (x.val[4]'(by rw [x.property]; decide)) (x.val[6]'(by rw [x.property]; decide)) fhi B hB (hx 4) (hx 6) (fun l => ⟨(hfhil l).1, (hfhil l).2.1, (hfhil l).2.2.1⟩) havx havx2
  obtain ⟨y5, y7, hb5, hbl5⟩ := avx2_inverse_butterfly_spec (x.val[5]'(by rw [x.property]; decide)) (x.val[7]'(by rw [x.property]; decide)) fhi B hB (hx 5) (hx 7) (fun l => ⟨(hfhil l).1, (hfhil l).2.1, (hfhil l).2.2.1⟩) havx havx2
  rw [hflo, bind_ok, hj1, bind_ok, hfhi, bind_ok,
      hb0, bind_ok_prod, hb1, bind_ok_prod, hb4, bind_ok_prod, hb5, bind_ok_prod]
  refine ⟨_, rfl, ?_, ?_⟩
  · intro m l
    fin_cases m
    · exact ⟨(hbl0 l).1, (hbl0 l).2.1⟩
    · exact ⟨(hbl1 l).1, (hbl1 l).2.1⟩
    · exact ⟨by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl0 l).2.2.1; unfold Q_INT at *; omega, by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl0 l).2.2.2.1; unfold Q_INT at *; omega⟩
    · exact ⟨by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl1 l).2.2.1; unfold Q_INT at *; omega, by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl1 l).2.2.2.1; unfold Q_INT at *; omega⟩
    · exact ⟨(hbl4 l).1, (hbl4 l).2.1⟩
    · exact ⟨(hbl5 l).1, (hbl5 l).2.1⟩
    · exact ⟨by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl4 l).2.2.1; unfold Q_INT at *; omega, by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl4 l).2.2.2.1; unfold Q_INT at *; omega⟩
    · exact ⟨by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl5 l).2.2.1; unfold Q_INT at *; omega, by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl5 l).2.2.2.1; unfold Q_INT at *; omega⟩
  · intro blk m l
    fin_cases blk <;> fin_cases m
    · exact ⟨(hbl0 l).2.2.2.2.1, by erw [(hbl0 l).2.2.2.2.2, (hflol l).2.2.2, hmul_nz]; rfl⟩
    · exact ⟨(hbl1 l).2.2.2.2.1, by erw [(hbl1 l).2.2.2.2.2, (hflol l).2.2.2, hmul_nz]; rfl⟩
    · exact ⟨(hbl4 l).2.2.2.2.1, by erw [(hbl4 l).2.2.2.2.2, (hfhil l).2.2.2, hj1_val, hmul_nz]; rfl⟩
    · exact ⟨(hbl5 l).2.2.2.2.1, by erw [(hbl5 l).2.2.2.2.2, (hfhil l).2.2.2, hj1_val, hmul_nz]; rfl⟩

/-- Inverse layer with stride 4 on 8 vectors. -/
theorem avx2_ntt_inverse_layer_2_spec (x : Array M256 8#usize) (blocks j : Usize) (B : Int)
    (hb_pos : 0 < blocks.val) (hb_le : blocks.val ≤ 128) (hj_lt : j.val < blocks.val)
    (hB_ge : Q_INT ≤ B) (hB : 2 * B ≤ 2 ^ 31)
    (hx : ∀ (m : Fin 8) (l : Fin 8),
      -B < (vecLane (x.val[m.val]'(by rw [x.property]; exact m.isLt)) l).val ∧
      (vecLane (x.val[m.val]'(by rw [x.property]; exact m.isLt)) l).val < B)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true) :
    ∃ y : Array M256 8#usize, ml_dsa.ntt.avx2.ntt_inverse_layer_2 x blocks j = ok y ∧
      (∀ (m : Fin 8) (l : Fin 8),
        -(2 * B) < (vecLane (y.val[m.val]'(by rw [y.property]; exact m.isLt)) l).val ∧
        (vecLane (y.val[m.val]'(by rw [y.property]; exact m.isLt)) l).val < 2 * B) ∧
      (∀ (m : Fin 4) (l : Fin 8),
        let a := ((vecLane (x.val[m.val]'(by rw [x.property]; show _ < 8; omega)) l).val : MLDSA.Coeff);
        let b := ((vecLane (x.val[m.val + 4]'(by rw [x.property]; show _ < 8; omega)) l).val : MLDSA.Coeff);
        let z := vcvioZeta (2 * blocks.val - 1 - j.val);
        ((vecLane (y.val[m.val]'(by rw [y.property]; show _ < 8; omega)) l).val : MLDSA.Coeff) = a + b ∧
        ((vecLane (y.val[m.val + 4]'(by rw [y.property]; show _ < 8; omega)) l).val : MLDSA.Coeff) = z * (b - a)) := by
  unfold ml_dsa.ntt.avx2.ntt_inverse_layer_2
  have hmul_nz : ∀ (a b z : MLDSA.Coeff), (a - b) * -(z * R_ZMOD) * R_ZMOD⁻¹ = z * (b - a) := fun a b z => by
    calc (a - b) * -(z * R_ZMOD) * R_ZMOD⁻¹ = z * (b - a) * (R_ZMOD * R_ZMOD⁻¹) := by ring
      _ = z * (b - a) := by rw [r_zmod_mul_inv, mul_one]
  rw [array8_index_usize x 0#usize 0 rfl (by decide), bind_ok,
      array8_index_usize x 1#usize 1 rfl (by decide), bind_ok,
      array8_index_usize x 2#usize 2 rfl (by decide), bind_ok,
      array8_index_usize x 3#usize 3 rfl (by decide), bind_ok,
      array8_index_usize x 4#usize 4 rfl (by decide), bind_ok,
      array8_index_usize x 5#usize 5 rfl (by decide), bind_ok,
      array8_index_usize x 6#usize 6 rfl (by decide), bind_ok,
      array8_index_usize x 7#usize 7 rfl (by decide), bind_ok]
  obtain ⟨f, hf, hfl⟩ := avx2_inverse_zeta_spec blocks j hb_pos hb_le hj_lt havx
  have hfb : ∀ l : Fin 8, -4190208 ≤ (vecLane f.zeta l).val ∧ (vecLane f.zeta l).val ≤ 4190208 ∧
      (vecLane f.zeta_qinv l).bv = (vecLane f.zeta l).bv * QINV_I32.bv :=
    fun l => ⟨(hfl l).1, (hfl l).2.1, (hfl l).2.2.1⟩
  obtain ⟨y0, y4, hb0, hbl0⟩ := avx2_inverse_butterfly_spec (x.val[0]'(by rw [x.property]; decide)) (x.val[4]'(by rw [x.property]; decide)) f B hB (hx 0) (hx 4) hfb havx havx2
  obtain ⟨y1, y5, hb1, hbl1⟩ := avx2_inverse_butterfly_spec (x.val[1]'(by rw [x.property]; decide)) (x.val[5]'(by rw [x.property]; decide)) f B hB (hx 1) (hx 5) hfb havx havx2
  obtain ⟨y2, y6, hb2, hbl2⟩ := avx2_inverse_butterfly_spec (x.val[2]'(by rw [x.property]; decide)) (x.val[6]'(by rw [x.property]; decide)) f B hB (hx 2) (hx 6) hfb havx havx2
  obtain ⟨y3, y7, hb3, hbl3⟩ := avx2_inverse_butterfly_spec (x.val[3]'(by rw [x.property]; decide)) (x.val[7]'(by rw [x.property]; decide)) f B hB (hx 3) (hx 7) hfb havx havx2
  rw [hf, bind_ok, hb0, bind_ok_prod, hb1, bind_ok_prod, hb2, bind_ok_prod, hb3, bind_ok_prod]
  refine ⟨_, rfl, ?_, ?_⟩
  · intro m l
    fin_cases m
    · exact ⟨(hbl0 l).1, (hbl0 l).2.1⟩
    · exact ⟨(hbl1 l).1, (hbl1 l).2.1⟩
    · exact ⟨(hbl2 l).1, (hbl2 l).2.1⟩
    · exact ⟨(hbl3 l).1, (hbl3 l).2.1⟩
    · exact ⟨by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl0 l).2.2.1; unfold Q_INT at *; omega, by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl0 l).2.2.2.1; unfold Q_INT at *; omega⟩
    · exact ⟨by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl1 l).2.2.1; unfold Q_INT at *; omega, by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl1 l).2.2.2.1; unfold Q_INT at *; omega⟩
    · exact ⟨by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl2 l).2.2.1; unfold Q_INT at *; omega, by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl2 l).2.2.2.1; unfold Q_INT at *; omega⟩
    · exact ⟨by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl3 l).2.2.1; unfold Q_INT at *; omega, by simp only [Array.make, Array.from_val, List.getElem_cons_succ, List.getElem_cons_zero]; have := (hbl3 l).2.2.2.1; unfold Q_INT at *; omega⟩
  · intro m l
    fin_cases m
    · exact ⟨(hbl0 l).2.2.2.2.1, by erw [(hbl0 l).2.2.2.2.2, (hfl l).2.2.2, hmul_nz]⟩
    · exact ⟨(hbl1 l).2.2.2.2.1, by erw [(hbl1 l).2.2.2.2.2, (hfl l).2.2.2, hmul_nz]⟩
    · exact ⟨(hbl2 l).2.2.2.2.1, by erw [(hbl2 l).2.2.2.2.2, (hfl l).2.2.2, hmul_nz]⟩
    · exact ⟨(hbl3 l).2.2.2.2.1, by erw [(hbl3 l).2.2.2.2.2, (hfl l).2.2.2, hmul_nz]⟩

end MlDsaExtracted.NttAvx2NttSpec
