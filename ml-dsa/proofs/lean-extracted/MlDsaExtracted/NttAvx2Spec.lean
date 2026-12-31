-- Machine-checked refinement of Aeneas-extracted AVX2 NTT, inverse NTT,
-- dot_minus, and top-level CPUID-dispatched NTT/INTT/dot_minus against VCVio.
import Aeneas
import MlDsaExtracted.Funs
import MlDsaExtracted.VcvioNttBridge
import MlDsaExtracted.MontSpec
import MlDsaExtracted.ZetasSpec
import MlDsaExtracted.NttPortableSpec

set_option linter.internalConstructors false

namespace MlDsaExtracted.NttAvx2Spec

open Aeneas Aeneas.Std Result ControlFlow
open ml_dsa_extract_harness
open MlDsaExtracted.VcvioNttBridge
open MlDsaExtracted.MontSpec
open MlDsaExtracted.ZetasSpec
open MlDsaExtracted.NttPortableSpec

local instance : Fact (Nat.Prime MLDSA.modulus) := ⟨MLDSA.modulus_prime⟩

private abbrev M256 := CoreArch.core.core_arch.x86.__m256i

private theorem iscalar_eq_of_bv {ty} {a b : IScalar ty} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; simp at h; subst h; rfl

private theorem loop_step_done {α β : Type} {f : α → Result (ControlFlow α β)} {a : α} {b : β}
    (h : f a = ok (done b)) : loop f a = ok b := by
  rw [loop]; simp [h]

private theorem loop_step_cont {α β : Type} {f : α → Result (ControlFlow α β)} {a a' : α} {b : β}
    (h1 : f a = ok (cont a')) (h2 : loop f a' = ok b) : loop f a = ok b := by
  rw [loop]; simp [h1, h2]

private theorem bind_ok_prod {α β γ : Type _} (a : α) (b : β) (f : α → β → Result γ) :
    (do let (x, y) ← ok (a, b); f x y) = f a b := by
  simp [bind_ok]

private theorem bind_ok_triple {α β γ δ : Type _} (a : α) (b : β) (c : γ) (f : α → β → γ → Result δ) :
    (do let (x, y, z) ← ok (a, b, c); f x y z) = f a b c := by
  simp [bind_ok]

private theorem bv32_toInt_bounds (x : BitVec 32) : -(2 ^ 31 : Int) ≤ x.toInt ∧ x.toInt < 2 ^ 31 := by
  have h := (⟨x⟩ : I32).hBounds
  change -(2 ^ 31 : Int) ≤ (⟨x⟩ : I32).val ∧ (⟨x⟩ : I32).val < 2 ^ 31
  scalar_tac

-- ============================================================================
-- Section 1: 32-bit and 64-bit Lane Extraction Algebra on __m256i
-- ============================================================================

/-- Extract signed 32-bit lane i (0..7) of a 256-bit AVX2 register. -/
def vecLane (v : M256) (i : Fin 8) : I32 := ⟨getLane32 v.bits i.val⟩

/-- Extract signed 64-bit lane i (0..3) of a 256-bit AVX2 register. -/
def vecLane64 (v : M256) (i : Fin 4) : I64 := ⟨getLane64 v.bits i.val⟩

private theorem getLane32_eq_raw (v : BitVec 256) (i : Nat) :
    getLane32 v i = CoreArch.Raw.getLane v 32 i := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp [getLane32, CoreArch.Raw.getLane, BitVec.getLsbD_setWidth, hb, Nat.add_comm]

private theorem getLane64_eq_raw (v : BitVec 256) (i : Nat) :
    getLane64 v i = CoreArch.Raw.getLane v 64 i := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp [getLane64, CoreArch.Raw.getLane, BitVec.getLsbD_setWidth, hb, Nat.add_comm]

private theorem getLsbD_append_lt {n m} (a : BitVec n) (b : BitVec m) (i : Nat) (h : i < m) :
    (a ++ b).getLsbD i = b.getLsbD i := by
  simp [BitVec.getLsbD_append, h]

private theorem getLsbD_append_ge {n m} (a : BitVec n) (b : BitVec m) (i : Nat) (h : m ≤ i) :
    (a ++ b).getLsbD i = a.getLsbD (i - m) := by
  have hnot : ¬(i < m) := by omega
  simp [BitVec.getLsbD_append, hnot]

private theorem getLsbD_append_step {n m} (a : BitVec n) (b : BitVec m) (i j : Nat)
    (h1 : m ≤ i) (h2 : i - m = j) :
    (a ++ b).getLsbD i = a.getLsbD j := by
  rw [getLsbD_append_ge a b i h1, h2]

theorem getLane32_ofLanes32 (l0 l1 l2 l3 l4 l5 l6 l7 : BitVec 32) (i : Fin 8) :
    getLane32 (ofLanes32 l0 l1 l2 l3 l4 l5 l6 l7) i.val =
      match i.val with
      | 0 => l0 | 1 => l1 | 2 => l2 | 3 => l3
      | 4 => l4 | 5 => l5 | 6 => l6 | _ => l7 := by
  fin_cases i <;> (
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [getLane32, ofLanes32, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hb, decide_true, Bool.true_and])
  · rw [getLsbD_append_lt _ _ _ (by omega)]; congr 1; omega
  · rw [getLsbD_append_step _ _ _ b (by omega) (by omega), getLsbD_append_lt _ _ _ (by omega)]
  · rw [getLsbD_append_step _ _ _ (32 + b) (by omega) (by omega), getLsbD_append_step _ _ _ b (by omega) (by omega), getLsbD_append_lt _ _ _ (by omega)]
  · rw [getLsbD_append_step _ _ _ (64 + b) (by omega) (by omega), getLsbD_append_step _ _ _ (32 + b) (by omega) (by omega), getLsbD_append_step _ _ _ b (by omega) (by omega), getLsbD_append_lt _ _ _ (by omega)]
  · rw [getLsbD_append_step _ _ _ (96 + b) (by omega) (by omega), getLsbD_append_step _ _ _ (64 + b) (by omega) (by omega), getLsbD_append_step _ _ _ (32 + b) (by omega) (by omega), getLsbD_append_step _ _ _ b (by omega) (by omega), getLsbD_append_lt _ _ _ (by omega)]
  · rw [getLsbD_append_step _ _ _ (128 + b) (by omega) (by omega), getLsbD_append_step _ _ _ (96 + b) (by omega) (by omega), getLsbD_append_step _ _ _ (64 + b) (by omega) (by omega), getLsbD_append_step _ _ _ (32 + b) (by omega) (by omega), getLsbD_append_step _ _ _ b (by omega) (by omega), getLsbD_append_lt _ _ _ (by omega)]
  · rw [getLsbD_append_step _ _ _ (160 + b) (by omega) (by omega), getLsbD_append_step _ _ _ (128 + b) (by omega) (by omega), getLsbD_append_step _ _ _ (96 + b) (by omega) (by omega), getLsbD_append_step _ _ _ (64 + b) (by omega) (by omega), getLsbD_append_step _ _ _ (32 + b) (by omega) (by omega), getLsbD_append_step _ _ _ b (by omega) (by omega), getLsbD_append_lt _ _ _ (by omega)]
  · rw [getLsbD_append_step _ _ _ (192 + b) (by omega) (by omega), getLsbD_append_step _ _ _ (160 + b) (by omega) (by omega), getLsbD_append_step _ _ _ (128 + b) (by omega) (by omega), getLsbD_append_step _ _ _ (96 + b) (by omega) (by omega), getLsbD_append_step _ _ _ (64 + b) (by omega) (by omega), getLsbD_append_step _ _ _ (32 + b) (by omega) (by omega), getLsbD_append_step _ _ _ b (by omega) (by omega)]

theorem getLane64_ofLanes64 (l0 l1 l2 l3 : BitVec 64) (i : Fin 4) :
    getLane64 (ofLanes64 l0 l1 l2 l3) i.val =
      match i.val with
      | 0 => l0 | 1 => l1 | 2 => l2 | _ => l3 := by
  fin_cases i <;> (
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [getLane64, ofLanes64, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hb, decide_true, Bool.true_and])
  · rw [getLsbD_append_lt _ _ _ (by omega)]; congr 1; omega
  · rw [getLsbD_append_step _ _ _ b (by omega) (by omega), getLsbD_append_lt _ _ _ (by omega)]
  · rw [getLsbD_append_step _ _ _ (64 + b) (by omega) (by omega), getLsbD_append_step _ _ _ b (by omega) (by omega), getLsbD_append_lt _ _ _ (by omega)]
  · rw [getLsbD_append_step _ _ _ (128 + b) (by omega) (by omega), getLsbD_append_step _ _ _ (64 + b) (by omega) (by omega), getLsbD_append_step _ _ _ b (by omega) (by omega)]

private theorem getLane32_ofLanes64_even (l0 l1 l2 l3 : BitVec 64) (k : Fin 4) :
    getLane32 (ofLanes64 l0 l1 l2 l3) (2 * k.val) =
      (match k.val with | 0 => l0 | 1 => l1 | 2 => l2 | _ => l3).truncate 32 := by
  fin_cases k <;> (
    apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp only [getLane32, ofLanes64, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hb, decide_true, Bool.true_and])
  · rw [getLsbD_append_lt _ _ _ (by omega)]; congr 1; omega
  · rw [getLsbD_append_step _ _ _ b (by omega) (by omega), getLsbD_append_lt _ _ _ (by omega)]
  · rw [getLsbD_append_step _ _ _ (64 + b) (by omega) (by omega), getLsbD_append_step _ _ _ b (by omega) (by omega), getLsbD_append_lt _ _ _ (by omega)]
  · rw [getLsbD_append_step _ _ _ (128 + b) (by omega) (by omega), getLsbD_append_step _ _ _ (64 + b) (by omega) (by omega), getLsbD_append_step _ _ _ b (by omega) (by omega)]

private theorem getLane32_getLane64_even (v : BitVec 256) (k : Fin 4) :
    (getLane64 v k.val).truncate 32 = getLane32 v (2 * k.val) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [getLane32, getLane64, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hb, decide_true, Bool.true_and]
  have hlt : b < 64 := by omega
  simp only [hlt, decide_true, Bool.true_and]; congr 1; omega

theorem vecLane_even_eq_trunc64 (v : M256) (k : Fin 4) :
    (vecLane v ⟨2 * k.val, by omega⟩).bv = (vecLane64 v k).bv.truncate 32 :=
  (getLane32_getLane64_even v.bits k).symm

private theorem getLane32_getLane64_odd (v : BitVec 256) (k : Fin 4) :
    ((getLane64 v k.val) >>> 32).truncate 32 = getLane32 v (2 * k.val + 1) := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp [getLane32, getLane64, BitVec.getLsbD_setWidth, hb]
  have hlt : 32 + b < 64 := by omega
  simp [hlt]; congr 1; omega

theorem vecLane_odd_eq_shr64 (v : M256) (k : Fin 4) :
    (vecLane v ⟨2 * k.val + 1, by omega⟩).bv = ((vecLane64 v k).bv >>> 32).truncate 32 :=
  (getLane32_getLane64_odd v.bits k).symm

private theorem getLane32_ofU32x8 (l0 l1 l2 l3 l4 l5 l6 l7 : BitVec 32) (i : Fin 8) :
    getLane32 (CoreArch.Raw.ofU32x8 l0 l1 l2 l3 l4 l5 l6 l7) i.val =
      match i.val with
      | 0 => l0 | 1 => l1 | 2 => l2 | 3 => l3
      | 4 => l4 | 5 => l5 | 6 => l6 | _ => l7 :=
  getLane32_ofLanes32 l0 l1 l2 l3 l4 l5 l6 l7 i

-- ============================================================================
-- Section 2: Lane-Level Specs for All AVX / AVX2 Intrinsics & Bitcasts
-- ============================================================================

private theorem mm256_setzero_spec (havx : target_feature_enabled "avx" = true) :
    ∃ r : M256, CoreArch.core.core_arch.x86.avx._mm256_setzero_si256 = ok r ∧
      (∀ i : Fin 8, vecLane r i = 0#i32) ∧
      (∀ i : Fin 4, vecLane64 r i = 0#i64) := by
  refine ⟨⟨CoreArch.Raw.X86.mm256_setzero_si256⟩,
    by simp [CoreArch.core.core_arch.x86.avx._mm256_setzero_si256,
      TargetFeature.require, TargetFeature.hasAllNames, havx], ?_, ?_⟩
  · intro i; apply iscalar_eq_of_bv
    change getLane32 0#256 i.val = 0#32
    apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [getLane32, BitVec.getLsbD_setWidth, hb]
  · intro i; apply iscalar_eq_of_bv
    change getLane64 0#256 i.val = 0#64
    apply BitVec.eq_of_getLsbD_eq; intro b hb; simp [getLane64, BitVec.getLsbD_setWidth, hb]

private theorem mm256_set1_epi32_spec (a : I32) (havx : target_feature_enabled "avx" = true) :
    ∃ r : M256, CoreArch.core.core_arch.x86.avx._mm256_set1_epi32 a = ok r ∧
      ∀ i : Fin 8, vecLane r i = a := by
  refine ⟨⟨CoreArch.Raw.X86.mm256_set1_epi32 a.bv⟩,
    by simp [CoreArch.core.core_arch.x86.avx._mm256_set1_epi32,
      TargetFeature.require, TargetFeature.hasAllNames, havx], ?_⟩
  intro i; apply iscalar_eq_of_bv
  change getLane32 (CoreArch.Raw.X86.mm256_set1_epi32 a.bv) i.val = a.bv
  unfold CoreArch.Raw.X86.mm256_set1_epi32
  rw [getLane32_ofU32x8]
  fin_cases i <;> rfl

theorem mm256_add_epi32_spec (a b : M256) (havx2 : target_feature_enabled "avx2" = true) :
    ∃ r : M256, CoreArch.core.core_arch.x86.avx2._mm256_add_epi32 a b = ok r ∧
      ∀ i : Fin 8, (vecLane r i).bv = (vecLane a i).bv + (vecLane b i).bv := by
  refine ⟨⟨CoreArch.Raw.X86.mm256_add_epi32 a.bits b.bits⟩,
    by simp [CoreArch.core.core_arch.x86.avx2._mm256_add_epi32,
      TargetFeature.require, TargetFeature.hasAllNames, havx2], ?_⟩
  intro i
  change getLane32 (CoreArch.Raw.X86.mm256_add_epi32 a.bits b.bits) i.val =
    getLane32 a.bits i.val + getLane32 b.bits i.val
  rw [getLane32_eq_raw, getLane32_eq_raw, getLane32_eq_raw]
  unfold CoreArch.Raw.X86.mm256_add_epi32
  rw [CoreArch.Raw.getLane_packLanes _ i.val i.isLt (by omega)]

theorem mm256_sub_epi32_spec (a b : M256) (havx2 : target_feature_enabled "avx2" = true) :
    ∃ r : M256, core.core_arch.x86.avx2._mm256_sub_epi32 a b = ok r ∧
      ∀ i : Fin 8, (vecLane r i).bv = (vecLane a i).bv - (vecLane b i).bv := by
  refine ⟨_, by simp [core.core_arch.x86.avx2._mm256_sub_epi32, TargetFeature.require, TargetFeature.hasAllNames, havx2]; rfl, fun i => ?_⟩
  change getLane32 (ofLanes32 _ _ _ _ _ _ _ _) i.val = _
  rw [getLane32_ofLanes32]
  fin_cases i <;> rfl

private theorem mm256_add_epi64_spec (a b : M256) (havx2 : target_feature_enabled "avx2" = true) :
    ∃ r : M256, CoreArch.core.core_arch.x86.avx2._mm256_add_epi64 a b = ok r ∧
      ∀ i : Fin 4, (vecLane64 r i).bv = (vecLane64 a i).bv + (vecLane64 b i).bv := by
  refine ⟨⟨CoreArch.Raw.X86.mm256_add_epi64 a.bits b.bits⟩,
    by simp [CoreArch.core.core_arch.x86.avx2._mm256_add_epi64,
      TargetFeature.require, TargetFeature.hasAllNames, havx2], ?_⟩
  intro i
  change getLane64 (CoreArch.Raw.X86.mm256_add_epi64 a.bits b.bits) i.val =
    getLane64 a.bits i.val + getLane64 b.bits i.val
  rw [getLane64_eq_raw, getLane64_eq_raw, getLane64_eq_raw]
  unfold CoreArch.Raw.X86.mm256_add_epi64
  rw [CoreArch.Raw.getLane_packLanes _ i.val i.isLt (by omega)]

private theorem mm256_sub_epi64_spec (a b : M256) (havx2 : target_feature_enabled "avx2" = true) :
    ∃ r : M256, core.core_arch.x86.avx2._mm256_sub_epi64 a b = ok r ∧
      ∀ i : Fin 4, (vecLane64 r i).bv = (vecLane64 a i).bv - (vecLane64 b i).bv := by
  refine ⟨_, by simp [core.core_arch.x86.avx2._mm256_sub_epi64, TargetFeature.require, TargetFeature.hasAllNames, havx2]; rfl, fun i => ?_⟩
  change getLane64 (ofLanes64 _ _ _ _) i.val = _
  rw [getLane64_ofLanes64]
  fin_cases i <;> rfl

private theorem mm256_and_si256_spec (a b : M256) (havx2 : target_feature_enabled "avx2" = true) :
    ∃ r : M256, CoreArch.core.core_arch.x86.avx2._mm256_and_si256 a b = ok r ∧
      ∀ i : Fin 8, (vecLane r i).bv = (vecLane a i).bv &&& (vecLane b i).bv := by
  refine ⟨⟨CoreArch.Raw.X86.mm256_and_si256 a.bits b.bits⟩,
    by simp [CoreArch.core.core_arch.x86.avx2._mm256_and_si256,
      TargetFeature.require, TargetFeature.hasAllNames, havx2], ?_⟩
  intro i
  change getLane32 (a.bits &&& b.bits) i.val = getLane32 a.bits i.val &&& getLane32 b.bits i.val
  apply BitVec.eq_of_getLsbD_eq; intro bit hbit
  simp [getLane32, BitVec.getLsbD_setWidth, hbit]

private theorem mm256_mul_epi32_spec (a b : M256) (havx2 : target_feature_enabled "avx2" = true) :
    ∃ r : M256, core.core_arch.x86.avx2._mm256_mul_epi32 a b = ok r ∧
      ∀ k : Fin 4, (vecLane64 r k).bv =
        BitVec.signExtend 64 (vecLane a ⟨2 * k.val, by omega⟩).bv *
        BitVec.signExtend 64 (vecLane b ⟨2 * k.val, by omega⟩).bv := by
  refine ⟨_, by simp [core.core_arch.x86.avx2._mm256_mul_epi32, TargetFeature.require, TargetFeature.hasAllNames, havx2]; rfl, fun k => ?_⟩
  change getLane64 (ofLanes64 _ _ _ _) k.val = _
  rw [getLane64_ofLanes64]
  fin_cases k <;> rfl

private theorem mm256_srli_epi64_32_spec (a : M256) (havx2 : target_feature_enabled "avx2" = true) :
    ∃ r : M256, Aeneas.Std.Mono.mm256_srli_epi64_32 a = ok r ∧
      (∀ k : Fin 4, (vecLane r ⟨2 * k.val, by omega⟩).bv = (vecLane a ⟨2 * k.val + 1, by omega⟩).bv) ∧
      (∀ k : Fin 4, (vecLane64 r k).bv = (vecLane64 a k).bv >>> 32) := by
  refine ⟨_, by simp [Aeneas.Std.Mono.mm256_srli_epi64_32, TargetFeature.require, TargetFeature.hasAllNames, havx2]; rfl, ?_, ?_⟩
  · intro k
    change getLane32 (ofLanes64 (getLane64 a.bits 0 >>> 32) (getLane64 a.bits 1 >>> 32)
      (getLane64 a.bits 2 >>> 32) (getLane64 a.bits 3 >>> 32)) (2 * k.val) = getLane32 a.bits (2 * k.val + 1)
    rw [getLane32_ofLanes64_even]
    fin_cases k
    · exact getLane32_getLane64_odd a.bits 0
    · exact getLane32_getLane64_odd a.bits 1
    · exact getLane32_getLane64_odd a.bits 2
    · exact getLane32_getLane64_odd a.bits 3
  · intro k
    change getLane64 (ofLanes64 (getLane64 a.bits 0 >>> 32) (getLane64 a.bits 1 >>> 32)
      (getLane64 a.bits 2 >>> 32) (getLane64 a.bits 3 >>> 32)) k.val = getLane64 a.bits k.val >>> 32
    rw [getLane64_ofLanes64]
    fin_cases k <;> rfl

private theorem mm256_blend_epi32_spec (a b : M256) (havx2 : target_feature_enabled "avx2" = true) :
    ∃ r : M256, core.core_arch.x86.avx2._mm256_blend_epi32 a b = ok r ∧
      (∀ k : Fin 4, vecLane r ⟨2 * k.val, by omega⟩ = vecLane a ⟨2 * k.val, by omega⟩) ∧
      (∀ k : Fin 4, vecLane r ⟨2 * k.val + 1, by omega⟩ = vecLane b ⟨2 * k.val + 1, by omega⟩) := by
  refine ⟨_, by simp [core.core_arch.x86.avx2._mm256_blend_epi32, TargetFeature.require, TargetFeature.hasAllNames, havx2]; rfl, ?_, ?_⟩
  · intro k; apply iscalar_eq_of_bv
    change getLane32 (ofLanes32 _ _ _ _ _ _ _ _) (2 * k.val) = getLane32 a.bits (2 * k.val)
    rw [getLane32_ofLanes32 (i := ⟨2 * k.val, by omega⟩)]
    fin_cases k <;> rfl
  · intro k; apply iscalar_eq_of_bv
    change getLane32 (ofLanes32 _ _ _ _ _ _ _ _) (2 * k.val + 1) = getLane32 b.bits (2 * k.val + 1)
    rw [getLane32_ofLanes32 (i := ⟨2 * k.val + 1, by omega⟩)]
    fin_cases k <;> rfl

private theorem mm256_srai_epi32_31_spec (a : M256) (havx2 : target_feature_enabled "avx2" = true) :
    ∃ r : M256, core.core_arch.x86.avx2._mm256_srai_epi32 a = ok r ∧
      ∀ i : Fin 8, (vecLane r i).bv = BitVec.sshiftRight (vecLane a i).bv 31 := by
  refine ⟨_, by simp [core.core_arch.x86.avx2._mm256_srai_epi32, TargetFeature.require, TargetFeature.hasAllNames, havx2]; rfl, fun i => ?_⟩
  change getLane32 (ofLanes32 _ _ _ _ _ _ _ _) i.val = _
  rw [getLane32_ofLanes32]
  fin_cases i <;> rfl

private theorem mm256_srai_epi32_23_spec (a : M256) (havx2 : target_feature_enabled "avx2" = true) :
    ∃ r : M256, core.core_arch.x86.avx2._mm256_srai_epi32_1 a = ok r ∧
      ∀ i : Fin 8, (vecLane r i).bv = BitVec.sshiftRight (vecLane a i).bv 23 := by
  refine ⟨_, by simp [core.core_arch.x86.avx2._mm256_srai_epi32_1, TargetFeature.require, TargetFeature.hasAllNames, havx2]; rfl, fun i => ?_⟩
  change getLane32 (ofLanes32 _ _ _ _ _ _ _ _) i.val = _
  rw [getLane32_ofLanes32]
  fin_cases i <;> rfl

private theorem mm256_slli_epi32_23_spec (a : M256) (havx2 : target_feature_enabled "avx2" = true) :
    ∃ r : M256, Aeneas.Std.Mono.mm256_slli_epi32_23 a = ok r ∧
      ∀ i : Fin 8, (vecLane r i).bv = (vecLane a i).bv <<< 23 := by
  refine ⟨_, by simp [Aeneas.Std.Mono.mm256_slli_epi32_23, TargetFeature.require, TargetFeature.hasAllNames, havx2]; rfl, fun i => ?_⟩
  change getLane32 (ofLanes32 _ _ _ _ _ _ _ _) i.val = _
  rw [getLane32_ofLanes32]
  fin_cases i <;> rfl

private theorem mm256_slli_epi32_13_spec (a : M256) (havx2 : target_feature_enabled "avx2" = true) :
    ∃ r : M256, Aeneas.Std.Mono.mm256_slli_epi32_13 a = ok r ∧
      ∀ i : Fin 8, (vecLane r i).bv = (vecLane a i).bv <<< 13 := by
  refine ⟨_, by simp [Aeneas.Std.Mono.mm256_slli_epi32_13, TargetFeature.require, TargetFeature.hasAllNames, havx2]; rfl, fun i => ?_⟩
  change getLane32 (ofLanes32 _ _ _ _ _ _ _ _) i.val = _
  rw [getLane32_ofLanes32]
  fin_cases i <;> rfl

-- Bitcast specs between arrays and __m256i
theorem bitcast_i32_8_to_m256_spec (a : Array I32 8#usize) :
    ∃ r : M256, (CoreArch.bitcast a : Result M256) = ok r ∧
      ∀ l : Fin 8, vecLane r l = a.val[l.val]'(by rw [a.property]; exact l.isLt) := by
  refine ⟨CoreArch.BitRepr.ofBits (CoreArch.BitRepr.toBits a), rfl, fun l => ?_⟩
  apply iscalar_eq_of_bv
  change getLane32 (CoreArch.arrayToBits a) l.val = (a.val[l.val]'(by rw [a.property]; exact l.isLt)).bv
  rw [getLane32_eq_raw]
  unfold CoreArch.arrayToBits
  have hlt : l.val < (8#usize).val := l.isLt
  have hbd : (l.val + 1) * 32 ≤ (8#usize).val * 32 := Nat.mul_le_mul_right 32 hlt
  rw [CoreArch.Raw.getLane_packLanes _ l.val hlt hbd]
  have ha : l.val < a.val.length := by rw [a.property]; exact l.isLt
  simp [ha, CoreArch.BitRepr.toBits]

private theorem bitcast_extract {α β w} [CoreArch.BitRepr α w] [CoreArch.BitRepr β w] (x : α)
    (P : β → Prop)
    (h : ∀ y : β, CoreArch.BitRepr.toBits y = CoreArch.BitRepr.toBits x → P y) :
    ∃ y : β, (CoreArch.bitcast x : Result β) = ok y ∧ P y :=
  ⟨CoreArch.BitRepr.ofBits (CoreArch.BitRepr.toBits x), rfl, h _ (CoreArch.BitRepr.to_of _)⟩

private theorem bitcast_bind_extract {α β γ w} [CoreArch.BitRepr α w] [CoreArch.BitRepr β w]
    (x : α) (k : β → Result γ) (P : γ → Prop)
    (h : ∀ y : β, CoreArch.BitRepr.toBits y = CoreArch.BitRepr.toBits x → ∃ z, k y = ok z ∧ P z) :
    ∃ z : γ, (Std.bind (CoreArch.bitcast x : Result β) k) = ok z ∧ P z := by
  obtain ⟨z, hz, hp⟩ := h (CoreArch.BitRepr.ofBits (CoreArch.BitRepr.toBits x)) (CoreArch.BitRepr.to_of _)
  exact ⟨z, by unfold CoreArch.bitcast; rw [bind_ok]; exact hz, hp⟩

private theorem arrayToBits_getLsbD_i32 (a : Array I32 256#usize) (blk : Fin 32) (l : Fin 8)
    (bit : Nat) (hbit : bit < 32) :
    (CoreArch.arrayToBits a).getLsbD (blk.val * 256 + l.val * 32 + bit) =
      (a.val[8 * blk.val + l.val]'(by rw [a.property]; exact show 8 * blk.val + l.val < (256#usize).val by change 8 * blk.val + l.val < 256; omega)).bv.getLsbD bit := by
  unfold CoreArch.arrayToBits CoreArch.Raw.packLanes
  have h256 : (256#usize).val = 256 := rfl
  have htot : blk.val * 256 + l.val * 32 + bit < (256#usize).val * 32 := by omega
  rw [CoreArch.Raw.getLsbD_packLanesGo _ 32 _ (by decide)]
  simp only [htot, decide_true, Bool.true_and]
  have hdiv : (blk.val * 256 + l.val * 32 + bit) / 32 = 8 * blk.val + l.val := by omega
  have hmod : (blk.val * 256 + l.val * 32 + bit) % 32 = bit := by omega
  rw [hdiv, hmod]
  have ha : 8 * blk.val + l.val < 256 := by omega
  simp [ha, a.property, CoreArch.BitRepr.toBits]

private theorem arrayToBits_getLsbD_m256 (v : Array M256 32#usize) (blk : Fin 32) (l : Fin 8)
    (bit : Nat) (hbit : bit < 32) :
    (CoreArch.arrayToBits v).getLsbD (blk.val * 256 + l.val * 32 + bit) =
      (vecLane (v.val[blk.val]'(by rw [v.property]; exact blk.isLt)) l).bv.getLsbD bit := by
  unfold CoreArch.arrayToBits CoreArch.Raw.packLanes
  have h32 : (32#usize).val = 32 := rfl
  have htot : blk.val * 256 + l.val * 32 + bit < (32#usize).val * 256 := by omega
  rw [CoreArch.Raw.getLsbD_packLanesGo _ 256 _ (by decide)]
  simp only [htot, decide_true, Bool.true_and]
  have hdiv : (blk.val * 256 + l.val * 32 + bit) / 256 = blk.val := by omega
  have hmod : (blk.val * 256 + l.val * 32 + bit) % 256 = l.val * 32 + bit := by omega
  rw [hdiv, hmod]
  have hv : blk.val < v.val.length := by rw [v.property]; exact blk.isLt
  rw [dif_pos hv]
  change (v.val[blk.val]'hv).bits.getLsbD (l.val * 32 + bit) =
    (getLane32 (v.val[blk.val]'(by rw [v.property]; exact blk.isLt)).bits l.val).getLsbD bit
  simp only [getLane32, BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, hbit, decide_true, Bool.true_and]

-- ============================================================================
-- Section 3: AVX2 Montgomery & Barrett Arithmetic Specs
-- ============================================================================

private theorem truncate_signExtend_32 (x : BitVec 32) :
    (BitVec.signExtend 64 x).truncate 32 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, hb,
    decide_true, Bool.true_and, show b < 64 by omega, ↓reduceIte]

private theorem truncate_mul_signExtend_32 (x y : BitVec 32) :
    (BitVec.signExtend 64 x * BitVec.signExtend 64 y).truncate 32 = x * y := by
  apply BitVec.eq_of_toNat_eq
  have hx : (BitVec.signExtend 64 x).toNat % 2 ^ 32 = x.toNat := by
    have := congrArg BitVec.toNat (truncate_signExtend_32 x)
    simpa [BitVec.truncate, BitVec.toNat_setWidth] using this
  have hy : (BitVec.signExtend 64 y).toNat % 2 ^ 32 = y.toNat := by
    have := congrArg BitVec.toNat (truncate_signExtend_32 y)
    simpa [BitVec.truncate, BitVec.toNat_setWidth] using this
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_mul]
  have h1 : ((BitVec.signExtend 64 x).toNat * (BitVec.signExtend 64 y).toNat) % 2 ^ 64 % 2 ^ 32 =
      ((BitVec.signExtend 64 x).toNat * (BitVec.signExtend 64 y).toNat) % 2 ^ 32 :=
    Nat.mod_mod_of_dvd _ (by norm_num : 2 ^ 32 ∣ 2 ^ 64)
  rw [h1, Nat.mul_mod, hx, hy]

private theorem toInt_mul_signExtend_32 (x y : BitVec 32) :
    (BitVec.signExtend 64 x * BitVec.signExtend 64 y).toInt = x.toInt * y.toInt := by
  have hx := bv32_toInt_bounds x
  have hy := bv32_toInt_bounds y
  have h1 : (BitVec.signExtend 64 x).toInt = x.toInt := by
    rw [BitVec.toInt_signExtend]; simp only [show min 64 32 = 32 by decide]
    exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)
  have h2 : (BitVec.signExtend 64 y).toInt = y.toInt := by
    rw [BitVec.toInt_signExtend]; simp only [show min 64 32 = 32 by decide]
    exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)
  rw [BitVec.toInt_mul, h1, h2]
  have hlo : -(2 ^ 63 : Int) ≤ x.toInt * y.toInt := by nlinarith
  have hhi : x.toInt * y.toInt < 2 ^ 63 := by nlinarith
  exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)

private theorem bv64_dvd_toInt (d : BitVec 64) (hlow : d.toNat % 2 ^ 32 = 0) :
    (2 ^ 32 : Int) ∣ d.toInt := by
  have hq : d.toNat = 2 ^ 32 * (d.toNat / 2 ^ 32) := by
    have := Nat.div_add_mod d.toNat (2 ^ 32); rw [hlow, Nat.add_zero] at this; exact this.symm
  have h1 : (d.toNat : Int) = 2 ^ 32 * ((d.toNat / 2 ^ 32 : Nat) : Int) := by
    have h := congrArg (Nat.cast (R := Int)) hq
    simpa [Nat.cast_mul, Nat.cast_pow] using h
  rw [BitVec.toInt_eq_toNat_cond]
  split
  · exact ⟨((d.toNat / 2 ^ 32 : Nat) : Int), h1⟩
  · refine ⟨((d.toNat / 2 ^ 32 : Nat) : Int) - 2 ^ 32, ?_⟩
    have h64 : ((2 ^ 64 : Nat) : Int) = 2 ^ 32 * 2 ^ 32 := by norm_num
    rw [h1, h64, ← mul_sub]

private theorem bv64_shr32_toInt (d : BitVec 64) (k : Int) (hlo : -8380417 < k) (hhi : k < 8380417)
    (hd : d.toInt = 2 ^ 32 * k) :
    ((d >>> 32).truncate 32).toInt = k := by
  have hdiff_bv : d = BitVec.ofInt 64 (2 ^ 32 * k) := by
    apply BitVec.eq_of_toInt_eq
    rw [hd, BitVec.toInt_ofInt]
    exact (Int.bmod_eq_of_le (by norm_num; linarith) (by norm_num; linarith)).symm
  have hshift : (d >>> 32).truncate 32 = BitVec.ofInt 32 k := by
    rw [hdiff_bv]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofInt]
    by_cases hk0 : 0 ≤ k
    · have h1 : (2 ^ 32 * k) % ((2 ^ 64 : Nat) : Int) = 2 ^ 32 * k :=
        Int.emod_eq_of_lt (by norm_num; linarith) (by norm_num; linarith)
      have h2 : k % ((2 ^ 32 : Nat) : Int) = k :=
        Int.emod_eq_of_lt (by norm_num; linarith) (by norm_num; linarith)
      rw [h1, h2]
      have hnat1 : (2 ^ 32 * k).toNat = 2 ^ 32 * k.toNat := by omega
      rw [hnat1, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by norm_num)]
      exact Nat.mod_eq_of_lt (by omega)
    · have h1 : (2 ^ 32 * k) % ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) + 2 ^ 32 * k := by
        have h := Int.add_emod (2 ^ 64 : Int) (2 ^ 32 * k) (2 ^ 64 : Int)
        rw [Int.emod_self, zero_add, Int.emod_emod] at h
        have hc : ((2 ^ 64 : Nat) : Int) = (2 ^ 64 : Int) := by norm_num
        rw [hc, ← h]; exact Int.emod_eq_of_lt (by norm_num; linarith) (by norm_num; linarith)
      have h2 : k % ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) + k := by
        have h := Int.add_emod (2 ^ 32 : Int) k (2 ^ 32 : Int)
        rw [Int.emod_self, zero_add, Int.emod_emod] at h
        have hc : ((2 ^ 32 : Nat) : Int) = (2 ^ 32 : Int) := by norm_num
        rw [hc, ← h]; exact Int.emod_eq_of_lt (by norm_num; linarith) (by norm_num; linarith)
      rw [h1, h2]
      have hnat1 : ((2 ^ 64 : Int) + 2 ^ 32 * k).toNat = 2 ^ 32 * ((2 ^ 32 : Int) + k).toNat := by
        have h264 : (2 ^ 64 : Int) + 2 ^ 32 * k = (2 ^ 32 : Int) * ((2 ^ 32 : Int) + k) := by ring
        rw [h264]; omega
      rw [hnat1, Nat.shiftRight_eq_div_pow, Nat.mul_div_cancel_left _ (by norm_num)]
      exact Nat.mod_eq_of_lt (by omega)
  rw [hshift, BitVec.toInt_ofInt]
  exact Int.bmod_eq_of_le (by norm_num; linarith) (by norm_num; linarith)

private theorem truncate_sub_64 (a b : BitVec 64) :
    (a - b).truncate 32 = a.truncate 32 - b.truncate 32 := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_sub]
  have hdvd : 2 ^ 32 ∣ 2 ^ 64 := by norm_num
  rw [Nat.mod_mod_of_dvd _ hdvd]
  have hlt : b.toNat < 2 ^ 64 := b.isLt
  have hq_le : b.toNat / 2 ^ 32 ≤ 2 ^ 32 - 1 :=
    Nat.le_pred_of_lt (Nat.div_lt_of_lt_mul (show b.toNat < 2 ^ 32 * 2 ^ 32 by norm_num; exact hlt))
  have hrem : b.toNat % 2 ^ 32 ≤ 2 ^ 32 := le_of_lt (Nat.mod_lt _ (by norm_num))
  have h64 : 2 ^ 64 - b.toNat = 2 ^ 32 * (2 ^ 32 - 1 - b.toNat / 2 ^ 32) + (2 ^ 32 - b.toNat % 2 ^ 32) := by
    have hle : b.toNat ≤ 2 ^ 64 := le_of_lt hlt
    zify [hle, hq_le, hrem]
    have hqz := Int.mul_ediv_add_emod (b.toNat : Int) (2 ^ 32)
    have h232 : ((2 ^ 32 - 1 : Nat) : Int) = 2 ^ 32 - 1 := by norm_num
    rw [h232]; linarith
  rw [h64, Nat.add_assoc, Nat.mul_add_mod, Nat.add_mod, Nat.add_mod (2 ^ 32 - b.toNat % 2 ^ 32)]
  simp

private theorem avx2_mont_lane_math (t : BitVec 64)
    (ht_lo : -(2 ^ 31 * Q_INT) < t.toInt) (ht_hi : t.toInt < 2 ^ 31 * Q_INT) :
    let m : BitVec 64 := BitVec.signExtend 64 (t.truncate 32) * BitVec.signExtend 64 QINV_I32.bv;
    let mq : BitVec 64 := BitVec.signExtend 64 (m.truncate 32) * BitVec.signExtend 64 (8380417#i32).bv;
    let diff : BitVec 64 := t - mq;
    let res : I32 := ⟨(diff >>> 32).truncate 32⟩;
    -Q_INT < res.val ∧ res.val < Q_INT ∧
    ((res.val : Int) : MLDSA.Coeff) = ((t.toInt : Int) : MLDSA.Coeff) * R_ZMOD⁻¹ := by
  intro m mq diff res
  set m32 : BitVec 32 := m.truncate 32
  have hm32_bd : -(2 ^ 31 : Int) ≤ m32.toInt ∧ m32.toInt < 2 ^ 31 := bv32_toInt_bounds m32
  have hq32_val : ((8380417#i32).bv : BitVec 32).toInt = Q_INT := by
    change (8380417#i32).val = Q_INT; unfold Q_INT; scalar_tac
  have hmq_eq : mq.toInt = m32.toInt * Q_INT := by
    change (BitVec.signExtend 64 m32 * BitVec.signExtend 64 ((8380417#i32).bv : BitVec 32)).toInt = _
    rw [toInt_mul_signExtend_32, hq32_val]
  have hdiff_bd : -(2 ^ 32 * Q_INT) < t.toInt - m32.toInt * Q_INT ∧
      t.toInt - m32.toInt * Q_INT < 2 ^ 32 * Q_INT := by
    unfold Q_INT at *; constructor <;> linarith [hm32_bd.1, hm32_bd.2]
  have hdiff_eq : diff.toInt = t.toInt - m32.toInt * Q_INT := by
    change (t - mq).toInt = _
    rw [BitVec.toInt_sub, hmq_eq]
    have h63 : (2 ^ 32 : Int) * Q_INT < 2 ^ 63 := by unfold Q_INT; norm_num
    exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)
  have hdiv : (2 ^ 32 : Int) ∣ (t.toInt - m32.toInt * Q_INT) := by
    have hlow : (t - mq).truncate 32 = 0#32 := by
      have hm_eq : m32 = t.truncate 32 * (QINV_I32.bv : BitVec 32) :=
        truncate_mul_signExtend_32 (t.truncate 32) (QINV_I32.bv : BitVec 32)
      have hmq_tr : mq.truncate 32 = m32 * (show BitVec 32 from (8380417#i32).bv) :=
        truncate_mul_signExtend_32 m32 (show BitVec 32 from (8380417#i32).bv)
      have hsub_tr : (t - mq).truncate 32 = t.truncate 32 - mq.truncate 32 :=
        truncate_sub_64 t mq
      rw [hsub_tr, hmq_tr, hm_eq, mul_assoc]
      have hqmul : (show BitVec 32 from QINV_I32.bv) * (show BitVec 32 from (8380417#i32).bv) = 1#32 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_mul]
        have h1 : (show BitVec 32 from QINV_I32.bv).toNat = 58728449 := by
          unfold QINV_I32; simp [IScalar.ofInt, BitVec.toNat_ofInt]
        have h2 : (show BitVec 32 from (8380417#i32).bv).toNat = 8380417 := by
          simp [IScalar.ofInt, BitVec.toNat_ofInt]
        have h3 : (1#32 : BitVec 32).toNat = 1 := rfl
        rw [h1, h2, h3]
      rw [hqmul, BitVec.mul_one]; exact BitVec.sub_self _
    have hlow_nat : diff.toNat % 2 ^ 32 = 0 := by
      have h := congrArg BitVec.toNat hlow
      change (diff.truncate 32).toNat = (0#32).toNat at h
      rw [BitVec.truncate, BitVec.toNat_setWidth] at h
      exact h
    rw [← hdiff_eq]
    exact bv64_dvd_toInt diff hlow_nat
  obtain ⟨k, hk⟩ := hdiv
  have hk_bd : -Q_INT < k ∧ k < Q_INT := by
    rw [hk] at hdiff_bd; unfold Q_INT at *; constructor <;> linarith
  have hres_eq : res.val = k :=
    bv64_shr32_toInt diff k hk_bd.1 hk_bd.2 (by rw [hdiff_eq, hk])
  rw [hres_eq]
  refine ⟨hk_bd.1, hk_bd.2, ?_⟩
  have hz : ((2 ^ 32 * k : Int) : MLDSA.Coeff) = ((t.toInt : Int) : MLDSA.Coeff) := by
    rw [← hk, Int.cast_sub, Int.cast_mul, show (Q_INT : MLDSA.Coeff) = 0 from zmod_q_zero,
      mul_zero, sub_zero]
  have h232 : ((2 ^ 32 : Int) : MLDSA.Coeff) = R_ZMOD := by unfold R_ZMOD; norm_cast
  have hr_ne : R_ZMOD ≠ 0 := by
    intro h0; have := r_zmod_eq; rw [h0] at this
    have hval := congrArg ZMod.val this; change 0 = 4193792 % 8380417 at hval; omega
  rw [Int.cast_mul, h232] at hz
  rw [← hz, mul_comm R_ZMOD _, mul_assoc, mul_inv_cancel₀ hr_ne, mul_one]

theorem avx2_montgomery_reduce_spec (even odd : M256)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true)
    (heven : ∀ k : Fin 4, -(2 ^ 31 * Q_INT) < (vecLane64 even k).val ∧ (vecLane64 even k).val < 2 ^ 31 * Q_INT)
    (hodd : ∀ k : Fin 4, -(2 ^ 31 * Q_INT) < (vecLane64 odd k).val ∧ (vecLane64 odd k).val < 2 ^ 31 * Q_INT) :
    ∃ r : M256, ml_dsa.ntt.avx2.montgomery_reduce even odd = ok r ∧
      (∀ k : Fin 4,
        let v := vecLane r ⟨2 * k.val, by omega⟩;
        -Q_INT < v.val ∧ v.val < Q_INT ∧
        ((v.val : Int) : MLDSA.Coeff) = ((vecLane64 even k).val : MLDSA.Coeff) * R_ZMOD⁻¹) ∧
      (∀ k : Fin 4,
        let v := vecLane r ⟨2 * k.val + 1, by omega⟩;
        -Q_INT < v.val ∧ v.val < Q_INT ∧
        ((v.val : Int) : MLDSA.Coeff) = ((vecLane64 odd k).val : MLDSA.Coeff) * R_ZMOD⁻¹) := by
  unfold ml_dsa.ntt.avx2.montgomery_reduce
  rw [avx2_q_spec, bind_ok]
  obtain ⟨qvec, hqvec, hqvec_l⟩ := mm256_set1_epi32_spec 8380417#i32 havx
  obtain ⟨qinv_vec, hqinv, hqinv_l⟩ := mm256_set1_epi32_spec ml_dsa.ntt.avx2.QINV havx
  rw [hqvec, bind_ok, hqinv, bind_ok]
  obtain ⟨e1, he1, he1_l⟩ := mm256_mul_epi32_spec even qinv_vec havx2
  obtain ⟨e2, he2, he2_l⟩ := mm256_mul_epi32_spec e1 qvec havx2
  obtain ⟨e3, he3, he3_l⟩ := mm256_sub_epi64_spec even e2 havx2
  obtain ⟨e4, he4, he4_even, _⟩ := mm256_srli_epi64_32_spec e3 havx2
  obtain ⟨o1, ho1, ho1_l⟩ := mm256_mul_epi32_spec odd qinv_vec havx2
  obtain ⟨o2, ho2, ho2_l⟩ := mm256_mul_epi32_spec o1 qvec havx2
  obtain ⟨o3, ho3, ho3_l⟩ := mm256_sub_epi64_spec odd o2 havx2
  obtain ⟨r, hr, hr_even, hr_odd⟩ := mm256_blend_epi32_spec e4 o3 havx2
  have hcl_e : ml_dsa.ntt.avx2.montgomery_reduce.closure.Insts.CoreOpsFunctionFnTuple__m256i.call
      (qinv_vec, qvec) even = ok e3 := by
    unfold ml_dsa.ntt.avx2.montgomery_reduce.closure.Insts.CoreOpsFunctionFnTuple__m256i.call
    change (do let mi2 ← core.core_arch.x86.avx2._mm256_mul_epi32 even qinv_vec
               let mi3 ← core.core_arch.x86.avx2._mm256_mul_epi32 mi2 qvec
               core.core_arch.x86.avx2._mm256_sub_epi64 even mi3) = ok e3
    rw [he1, bind_ok, he2, bind_ok, he3]
  have hcl_o : ml_dsa.ntt.avx2.montgomery_reduce.closure.Insts.CoreOpsFunctionFnTuple__m256i.call
      (qinv_vec, qvec) odd = ok o3 := by
    unfold ml_dsa.ntt.avx2.montgomery_reduce.closure.Insts.CoreOpsFunctionFnTuple__m256i.call
    change (do let mi2 ← core.core_arch.x86.avx2._mm256_mul_epi32 odd qinv_vec
               let mi3 ← core.core_arch.x86.avx2._mm256_mul_epi32 mi2 qvec
               core.core_arch.x86.avx2._mm256_sub_epi64 odd mi3) = ok o3
    rw [ho1, bind_ok, ho2, bind_ok, ho3]
  have hqinv_eq : ml_dsa.ntt.avx2.QINV = QINV_I32 := by unfold ml_dsa.ntt.avx2.QINV QINV_I32; rfl
  refine ⟨r, ?_, ?_, ?_⟩
  · rw [hcl_e, bind_ok, he4, bind_ok, hcl_o, bind_ok, hr]
  · intro k
    have hlane : (vecLane r ⟨2 * k.val, by omega⟩).bv = ((vecLane64 e3 k).bv >>> 32).truncate 32 := by
      rw [hr_even k, he4_even k, vecLane_odd_eq_shr64]
    have he3_eq : (vecLane64 e3 k).bv =
        (vecLane64 even k).bv -
        BitVec.signExtend 64 ((BitVec.signExtend 64 ((vecLane64 even k).bv.truncate 32) *
          BitVec.signExtend 64 QINV_I32.bv).truncate 32) *
        BitVec.signExtend 64 (8380417#i32).bv := by
      rw [he3_l k, he2_l k, hqvec_l _, vecLane_even_eq_trunc64]
      have he1_k := he1_l k
      rw [hqinv_l _, hqinv_eq, vecLane_even_eq_trunc64] at he1_k
      rw [he1_k]
    have hm := avx2_mont_lane_math (vecLane64 even k).bv (heven k).1 (heven k).2
    have hrv : vecLane r ⟨2 * k.val, by omega⟩ = ⟨((vecLane64 e3 k).bv >>> 32).truncate 32⟩ :=
      iscalar_eq_of_bv hlane
    rw [hrv, he3_eq]; exact hm
  · intro k
    have hlane : (vecLane r ⟨2 * k.val + 1, by omega⟩).bv = ((vecLane64 o3 k).bv >>> 32).truncate 32 := by
      rw [hr_odd k, vecLane_odd_eq_shr64]
    have ho3_eq : (vecLane64 o3 k).bv =
        (vecLane64 odd k).bv -
        BitVec.signExtend 64 ((BitVec.signExtend 64 ((vecLane64 odd k).bv.truncate 32) *
          BitVec.signExtend 64 QINV_I32.bv).truncate 32) *
        BitVec.signExtend 64 (8380417#i32).bv := by
      rw [ho3_l k, ho2_l k, hqvec_l _, vecLane_even_eq_trunc64]
      have ho1_k := ho1_l k
      rw [hqinv_l _, hqinv_eq, vecLane_even_eq_trunc64] at ho1_k
      rw [ho1_k]
    have hm := avx2_mont_lane_math (vecLane64 odd k).bv (hodd k).1 (hodd k).2
    have hrv : vecLane r ⟨2 * k.val + 1, by omega⟩ = ⟨((vecLane64 o3 k).bv >>> 32).truncate 32⟩ :=
      iscalar_eq_of_bv hlane
    rw [hrv, ho3_eq]; exact hm

theorem avx2_widening_multiply_spec (a b : M256) (havx2 : target_feature_enabled "avx2" = true) :
    ∃ even odd : M256, ml_dsa.ntt.avx2.widening_multiply a b = ok (even, odd) ∧
      (∀ k : Fin 4,
        (vecLane64 even k).val =
          (vecLane a ⟨2 * k.val, by omega⟩).val * (vecLane b ⟨2 * k.val, by omega⟩).val) ∧
      (∀ k : Fin 4,
        (vecLane64 odd k).val =
          (vecLane a ⟨2 * k.val + 1, by omega⟩).val * (vecLane b ⟨2 * k.val + 1, by omega⟩).val) := by
  unfold ml_dsa.ntt.avx2.widening_multiply
  obtain ⟨e, he, he_l⟩ := mm256_mul_epi32_spec a b havx2
  obtain ⟨a', ha', ha'_even, _⟩ := mm256_srli_epi64_32_spec a havx2
  obtain ⟨b', hb', hb'_even, _⟩ := mm256_srli_epi64_32_spec b havx2
  obtain ⟨o, ho, ho_l⟩ := mm256_mul_epi32_spec a' b' havx2
  simp only [he, ha', hb', ho, bind_ok]
  have hmul64 := toInt_mul_signExtend_32
  refine ⟨e, o, rfl, ?_, ?_⟩
  · intro k; change (vecLane64 e k).bv.toInt = _; rw [he_l k]; exact hmul64 _ _
  · intro k; change (vecLane64 o k).bv.toInt = _; rw [ho_l k, ha'_even k, hb'_even k]; exact hmul64 _ _

theorem avx2_factor_splat_spec (zeta : I32) (havx : target_feature_enabled "avx" = true) :
    ∃ f : ml_dsa.ntt.avx2.Factor, ml_dsa.ntt.avx2.Factor.splat zeta = ok f ∧
      ∀ l : Fin 8,
        vecLane f.zeta l = zeta ∧
        (vecLane f.zeta_qinv l).bv = zeta.bv * QINV_I32.bv := by
  unfold ml_dsa.ntt.avx2.Factor.splat
  obtain ⟨z, hz, hz_l⟩ := mm256_set1_epi32_spec zeta havx
  set zq : I32 := core.num.I32.wrapping_mul zeta ml_dsa.ntt.avx2.QINV
  obtain ⟨zqv, hzq, hzq_l⟩ := mm256_set1_epi32_spec zq havx
  simp only [hz, lift, hzq, bind_ok]
  refine ⟨⟨z, zqv⟩, rfl, fun l => ⟨hz_l l, ?_⟩⟩
  rw [hzq_l l]; unfold zq core.num.I32.wrapping_mul IScalar.wrapping_mul ml_dsa.ntt.avx2.QINV QINV_I32; rfl

theorem avx2_multiply_spec (a : M256) (f : ml_dsa.ntt.avx2.Factor)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true)
    (hf : ∀ l : Fin 8,
      -4190208 ≤ (vecLane f.zeta l).val ∧ (vecLane f.zeta l).val ≤ 4190208 ∧
      (vecLane f.zeta_qinv l).bv = (vecLane f.zeta l).bv * QINV_I32.bv) :
    ∃ r : M256, ml_dsa.ntt.avx2.multiply a f = ok r ∧
      ∀ l : Fin 8,
        let v := vecLane r l;
        -Q_INT < v.val ∧ v.val < Q_INT ∧
        ((v.val : Int) : MLDSA.Coeff) =
          ((vecLane a l).val : MLDSA.Coeff) * ((vecLane f.zeta l).val : MLDSA.Coeff) * R_ZMOD⁻¹ := by
  unfold ml_dsa.ntt.avx2.multiply
  rw [avx2_q_spec, bind_ok]
  obtain ⟨qvec, hqvec, hqvec_l⟩ := mm256_set1_epi32_spec 8380417#i32 havx
  rw [hqvec, bind_ok]
  obtain ⟨et, het, het_l⟩ := mm256_mul_epi32_spec a f.zeta_qinv havx2
  obtain ⟨em, hem, hem_l⟩ := mm256_mul_epi32_spec a f.zeta havx2
  obtain ⟨emq, hemq, hemq_l⟩ := mm256_mul_epi32_spec et qvec havx2
  obtain ⟨ediff, hediff, hediff_l⟩ := mm256_sub_epi64_spec em emq havx2
  obtain ⟨a', ha', ha'_even, _⟩ := mm256_srli_epi64_32_spec a havx2
  obtain ⟨z', hz', hz'_even, _⟩ := mm256_srli_epi64_32_spec f.zeta havx2
  obtain ⟨zq', hzq', hzq'_even, _⟩ := mm256_srli_epi64_32_spec f.zeta_qinv havx2
  obtain ⟨ot, hot, hot_l⟩ := mm256_mul_epi32_spec a' zq' havx2
  obtain ⟨om, hom, hom_l⟩ := mm256_mul_epi32_spec a' z' havx2
  obtain ⟨omq, homq, homq_l⟩ := mm256_mul_epi32_spec ot qvec havx2
  obtain ⟨odiff, hodiff, hodiff_l⟩ := mm256_sub_epi64_spec om omq havx2
  obtain ⟨esh, hesh, hesh_even, _⟩ := mm256_srli_epi64_32_spec ediff havx2
  obtain ⟨r, hr, hr_even, hr_odd⟩ := mm256_blend_epi32_spec esh odiff havx2
  have hcl_e : ml_dsa.ntt.avx2.multiply.closure.Insts.CoreOpsFunctionFnTuple__m256i__m256i__m256i.call
      qvec (a, f.zeta, f.zeta_qinv) = ok ediff := by
    unfold ml_dsa.ntt.avx2.multiply.closure.Insts.CoreOpsFunctionFnTuple__m256i__m256i__m256i.call
    change (do let t ← core.core_arch.x86.avx2._mm256_mul_epi32 a f.zeta_qinv
               let mi ← core.core_arch.x86.avx2._mm256_mul_epi32 a f.zeta
               let mi1 ← core.core_arch.x86.avx2._mm256_mul_epi32 t qvec
               core.core_arch.x86.avx2._mm256_sub_epi64 mi mi1) = ok ediff
    rw [het, bind_ok, hem, bind_ok, hemq, bind_ok, hediff]
  have hcl_o : ml_dsa.ntt.avx2.multiply.closure.Insts.CoreOpsFunctionFnTuple__m256i__m256i__m256i.call
      qvec (a', z', zq') = ok odiff := by
    unfold ml_dsa.ntt.avx2.multiply.closure.Insts.CoreOpsFunctionFnTuple__m256i__m256i__m256i.call
    change (do let t ← core.core_arch.x86.avx2._mm256_mul_epi32 a' zq'
               let mi ← core.core_arch.x86.avx2._mm256_mul_epi32 a' z'
               let mi1 ← core.core_arch.x86.avx2._mm256_mul_epi32 t qvec
               core.core_arch.x86.avx2._mm256_sub_epi64 mi mi1) = ok odiff
    rw [hot, bind_ok, hom, bind_ok, homq, bind_ok, hodiff]
  have hrun : (Std.bind (ml_dsa.ntt.avx2.multiply.closure.Insts.CoreOpsFunctionFnTuple__m256i__m256i__m256i.call
      qvec (a, f.zeta, f.zeta_qinv)) fun even =>
      Std.bind (Aeneas.Std.Mono.mm256_srli_epi64_32 a) fun mi =>
      Std.bind (Aeneas.Std.Mono.mm256_srli_epi64_32 f.zeta) fun mi1 =>
      Std.bind (Aeneas.Std.Mono.mm256_srli_epi64_32 f.zeta_qinv) fun mi2 =>
      Std.bind (ml_dsa.ntt.avx2.multiply.closure.Insts.CoreOpsFunctionFnTuple__m256i__m256i__m256i.call
        qvec (mi, mi1, mi2)) fun odd =>
      Std.bind (Aeneas.Std.Mono.mm256_srli_epi64_32 even) fun mi3 =>
      core.core_arch.x86.avx2._mm256_blend_epi32 mi3 odd) = ok r := by
    rw [hcl_e, bind_ok, ha', bind_ok, hz', bind_ok, hzq', bind_ok, hcl_o, bind_ok, hesh, bind_ok, hr]
  have hlane_math : ∀ (x z zq : I32),
      -4190208 ≤ z.val → z.val ≤ 4190208 → zq.bv = z.bv * QINV_I32.bv →
      let t64 : BitVec 64 := BitVec.signExtend 64 x.bv * BitVec.signExtend 64 zq.bv;
      let m64 : BitVec 64 := BitVec.signExtend 64 x.bv * BitVec.signExtend 64 z.bv;
      let mq64 : BitVec 64 := BitVec.signExtend 64 (t64.truncate 32) * BitVec.signExtend 64 (8380417#i32).bv;
      let d64 : BitVec 64 := m64 - mq64;
      let res : I32 := ⟨(d64 >>> 32).truncate 32⟩;
      -Q_INT < res.val ∧ res.val < Q_INT ∧
      ((res.val : Int) : MLDSA.Coeff) = ((x.val : Int) : MLDSA.Coeff) * ((z.val : Int) : MLDSA.Coeff) * R_ZMOD⁻¹ := by
    intro x z zq hz_lo hz_hi hzq t64 m64 mq64 d64 res
    have hx_bd := bv32_toInt_bounds x.bv
    have hm64_val : m64.toInt = x.val * z.val := toInt_mul_signExtend_32 x.bv z.bv
    have hm64_bd : -(2 ^ 31 * Q_INT) < m64.toInt ∧ m64.toInt < 2 ^ 31 * Q_INT := by
      have hx_v : -(2 ^ 31 : Int) ≤ x.val ∧ x.val < 2 ^ 31 := hx_bd
      rw [hm64_val]; unfold Q_INT; constructor <;> nlinarith [hx_v.1, hx_v.2]
    have ht_eq : t64.truncate 32 = (BitVec.signExtend 64 (m64.truncate 32) * BitVec.signExtend 64 QINV_I32.bv).truncate 32 := by
      have h1 : t64.truncate 32 = x.bv * zq.bv := truncate_mul_signExtend_32 x.bv zq.bv
      have h2 : m64.truncate 32 = x.bv * z.bv := truncate_mul_signExtend_32 x.bv z.bv
      have h3 : (BitVec.signExtend 64 (m64.truncate 32) * BitVec.signExtend 64 QINV_I32.bv).truncate 32 =
          m64.truncate 32 * QINV_I32.bv := truncate_mul_signExtend_32 _ _
      rw [h1, h3, h2, hzq, mul_assoc]
    have hres_eq : d64 = m64 - BitVec.signExtend 64 ((BitVec.signExtend 64 (m64.truncate 32) *
        BitVec.signExtend 64 QINV_I32.bv).truncate 32) * BitVec.signExtend 64 (8380417#i32).bv := by
      dsimp only [d64, mq64]; rw [ht_eq]
    have hm := avx2_mont_lane_math m64 hm64_bd.1 hm64_bd.2
    have hrv : res = ⟨((m64 - BitVec.signExtend 64 ((BitVec.signExtend 64 (m64.truncate 32) *
        BitVec.signExtend 64 QINV_I32.bv).truncate 32) * BitVec.signExtend 64 (8380417#i32).bv) >>> 32).truncate 32⟩ := by
      dsimp only [res]; rw [hres_eq]
    rw [hrv]
    refine ⟨hm.1, hm.2.1, ?_⟩
    rw [hm.2.2, hm64_val, Int.cast_mul]
  refine ⟨r, hrun, fun l => ?_⟩
  by_cases hev : l.val % 2 = 0
  · set k : Fin 4 := ⟨l.val / 2, by omega⟩
    have hl_eq : l = ⟨2 * k.val, by omega⟩ := by ext; simp [k]; omega
    rw [hl_eq]
    have hrv : vecLane r ⟨2 * k.val, by omega⟩ = ⟨((vecLane64 ediff k).bv >>> 32).truncate 32⟩ := by
      apply iscalar_eq_of_bv
      rw [hr_even k]
      exact (hesh_even k).trans (vecLane_odd_eq_shr64 ediff k)
    have hed_eq : (vecLane64 ediff k).bv =
        BitVec.signExtend 64 (vecLane a ⟨2 * k.val, by omega⟩).bv *
          BitVec.signExtend 64 (vecLane f.zeta ⟨2 * k.val, by omega⟩).bv -
        BitVec.signExtend 64 ((BitVec.signExtend 64 (vecLane a ⟨2 * k.val, by omega⟩).bv *
          BitVec.signExtend 64 (vecLane f.zeta_qinv ⟨2 * k.val, by omega⟩).bv).truncate 32) *
          BitVec.signExtend 64 (8380417#i32).bv := by
      rw [hediff_l k, hem_l k, hemq_l k, hqvec_l _, vecLane_even_eq_trunc64 et k, het_l k]
    rw [hrv, hed_eq]
    have hfl := hf ⟨2 * k.val, by omega⟩
    exact hlane_math _ _ _ hfl.1 hfl.2.1 hfl.2.2
  · set k : Fin 4 := ⟨l.val / 2, by omega⟩
    have hl_eq : l = ⟨2 * k.val + 1, by omega⟩ := by ext; simp [k]; omega
    rw [hl_eq]
    have hrv : vecLane r ⟨2 * k.val + 1, by omega⟩ = ⟨((vecLane64 odiff k).bv >>> 32).truncate 32⟩ := by
      apply iscalar_eq_of_bv
      rw [hr_odd k]
      exact vecLane_odd_eq_shr64 odiff k
    have hod_eq : (vecLane64 odiff k).bv =
        BitVec.signExtend 64 (vecLane a ⟨2 * k.val + 1, by omega⟩).bv *
          BitVec.signExtend 64 (vecLane f.zeta ⟨2 * k.val + 1, by omega⟩).bv -
        BitVec.signExtend 64 ((BitVec.signExtend 64 (vecLane a ⟨2 * k.val + 1, by omega⟩).bv *
          BitVec.signExtend 64 (vecLane f.zeta_qinv ⟨2 * k.val + 1, by omega⟩).bv).truncate 32) *
          BitVec.signExtend 64 (8380417#i32).bv := by
      rw [hodiff_l k, hom_l k, homq_l k, hqvec_l _, vecLane_even_eq_trunc64 ot k,
        hot_l k, ha'_even k, hz'_even k, hzq'_even k]
    rw [hrv, hod_eq]
    have hfl := hf ⟨2 * k.val + 1, by omega⟩
    exact hlane_math _ _ _ hfl.1 hfl.2.1 hfl.2.2

theorem avx2_reduce_spec (a : M256)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true)
    (ha : ∀ l : Fin 8, -2000000000 ≤ (vecLane a l).val ∧ (vecLane a l).val ≤ 2000000000) :
    ∃ r : M256, ml_dsa.ntt.avx2.reduce a = ok r ∧
      ∀ l : Fin 8,
        let v := vecLane r l;
        -Q_INT < v.val ∧ v.val < Q_INT ∧
        ((v.val : Int) : MLDSA.Coeff) = ((vecLane a l).val : MLDSA.Coeff) := by
  unfold ml_dsa.ntt.avx2.reduce
  have hsh : (1#i32 : I32) <<< 22#i32 = ok 4194304#i32 :=
    eq_ok_of_wp (by
      step as ⟨v, hv⟩
      apply IScalar.eq_of_val_eq
      change v.val = (4194304#i32).val
      rw [hv]
      have hs : I32.size = 2 ^ 32 := by rw [I32.size, I32.numBits]; rfl
      have h4 : (4194304#i32).val = 4194304 := by decide
      rw [hs, h4]; decide)
  obtain ⟨c22, hc22, hc22_l⟩ := mm256_set1_epi32_spec 4194304#i32 havx
  obtain ⟨s1, hs1, hs1_l⟩ := mm256_add_epi32_spec a c22 havx2
  obtain ⟨t, ht, ht_l⟩ := mm256_srai_epi32_23_spec s1 havx2
  obtain ⟨t23, ht23, ht23_l⟩ := mm256_slli_epi32_23_spec t havx2
  obtain ⟨t23p, ht23p, ht23p_l⟩ := mm256_add_epi32_spec t23 t havx2
  obtain ⟨t13, ht13, ht13_l⟩ := mm256_slli_epi32_13_spec t havx2
  obtain ⟨tq, htq, htq_l⟩ := mm256_sub_epi32_spec t23p t13 havx2
  obtain ⟨r, hr, hr_l⟩ := mm256_sub_epi32_spec a tq havx2
  simp only [hsh, hc22, hs1, ht, ht23, ht23p, ht13, htq, hr, bind_ok]
  refine ⟨r, rfl, fun l => ?_⟩
  have hal := ha l
  have hs1_val : (vecLane s1 l).val = (vecLane a l).val + 4194304 := by
    change (vecLane s1 l).bv.toInt = _
    rw [hs1_l l, hc22_l l, BitVec.toInt_add]
    have hc : (4194304#i32).bv.toInt = 4194304 := by decide
    rw [hc]; exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)
  have ht_val : (vecLane t l).val = ((vecLane a l).val + 4194304) / 8388608 := by
    change (vecLane t l).bv.toInt = _
    rw [ht_l l, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
    change (vecLane s1 l).val / 2 ^ 23 = _
    rw [hs1_val]; norm_num
  have ht_bd : -240 ≤ (vecLane t l).val ∧ (vecLane t l).val ≤ 240 := by rw [ht_val]; omega
  have hsh_mul : ∀ (x : BitVec 32) (n : Nat), n ≤ 23 → -240 ≤ x.toInt → x.toInt ≤ 240 →
      (x <<< n).toInt = x.toInt * (2 ^ n : Int) := by
    intro x n hn hlo hhi
    have hmul_eq : x <<< n = x * BitVec.ofNat 32 (2 ^ n) := by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_mul, BitVec.toNat_ofNat]
      have h2n : 2 ^ n < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
      rw [Nat.mod_eq_of_lt h2n]
    have h2n_le : (2 ^ n : Int) ≤ 2 ^ 23 := by exact_mod_cast Nat.pow_le_pow_right (by decide) hn
    have h2n_pos : (0 : Int) < 2 ^ n := by positivity
    have h2n_toInt : (BitVec.ofNat 32 (2 ^ n)).toInt = (2 ^ n : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat]
      have h2n_lt : 2 ^ n < 2 ^ 31 := Nat.pow_lt_pow_right (by decide) (by omega)
      have hmod : 2 ^ n % 2 ^ 32 = 2 ^ n := Nat.mod_eq_of_lt (by omega)
      rw [hmod, if_pos (by omega)]; norm_cast
    rw [hmul_eq, BitVec.toInt_mul, h2n_toInt]
    have hlo' : -(2 ^ 31 : Int) ≤ x.toInt * (2 ^ n : Int) := by nlinarith
    have hhi' : x.toInt * (2 ^ n : Int) < 2 ^ 31 := by nlinarith
    exact Int.bmod_eq_of_le (by norm_num; linarith) (by norm_num; linarith)
  have ht23_val : (vecLane t23 l).val = (vecLane t l).val * 8388608 := by
    change (vecLane t23 l).bv.toInt = _; rw [ht23_l l]
    have h := hsh_mul (vecLane t l).bv 23 (by decide) ht_bd.1 ht_bd.2
    have h23 : (2 ^ 23 : Int) = 8388608 := by norm_num
    rw [h23] at h; exact h
  have ht23p_val : (vecLane t23p l).val = (vecLane t l).val * 8388609 := by
    change (vecLane t23p l).bv.toInt = _
    rw [ht23p_l l, BitVec.toInt_add]; change Int.bmod ((vecLane t23 l).val + (vecLane t l).val) _ = _
    rw [ht23_val, show (vecLane t l).val * 8388608 + (vecLane t l).val = (vecLane t l).val * 8388609 by ring]
    exact Int.bmod_eq_of_le (by norm_num; linarith [ht_bd.1]) (by norm_num; linarith [ht_bd.2])
  have ht13_val : (vecLane t13 l).val = (vecLane t l).val * 8192 := by
    change (vecLane t13 l).bv.toInt = _; rw [ht13_l l]
    have h := hsh_mul (vecLane t l).bv 13 (by decide) ht_bd.1 ht_bd.2
    have h13 : (2 ^ 13 : Int) = 8192 := by norm_num
    rw [h13] at h; exact h
  have htq_val : (vecLane tq l).val = (vecLane t l).val * Q_INT := by
    change (vecLane tq l).bv.toInt = _
    rw [htq_l l, BitVec.toInt_sub]; change Int.bmod ((vecLane t23p l).val - (vecLane t13 l).val) _ = _
    rw [ht23p_val, ht13_val]; unfold Q_INT
    rw [show (vecLane t l).val * 8388609 - (vecLane t l).val * 8192 = (vecLane t l).val * 8380417 by ring]
    exact Int.bmod_eq_of_le (by norm_num; linarith [ht_bd.1]) (by norm_num; linarith [ht_bd.2])
  have hdiff_bd : -Q_INT < (vecLane a l).val - (vecLane t l).val * Q_INT ∧
      (vecLane a l).val - (vecLane t l).val * Q_INT < Q_INT := by
    have hdiv_rem := Int.mul_ediv_add_emod ((vecLane a l).val + 4194304) 8388608
    have hrem_lo : 0 ≤ ((vecLane a l).val + 4194304) % 8388608 := Int.emod_nonneg _ (by decide)
    have hrem_hi : ((vecLane a l).val + 4194304) % 8388608 < 8388608 := Int.emod_lt_of_pos _ (by decide)
    unfold Q_INT; omega
  have hr_val : (vecLane r l).val = (vecLane a l).val - (vecLane t l).val * Q_INT := by
    change (vecLane r l).bv.toInt = _
    rw [hr_l l, BitVec.toInt_sub]; change Int.bmod ((vecLane a l).val - (vecLane tq l).val) _ = _
    rw [htq_val]; unfold Q_INT at *; exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)
  refine ⟨by omega, by omega, ?_⟩
  rw [hr_val, Int.cast_sub, Int.cast_mul, show (Q_INT : MLDSA.Coeff) = 0 from zmod_q_zero,
    mul_zero, sub_zero]

-- ============================================================================
-- Section 4: load, store, coefficients Specs
-- ============================================================================

theorem avx2_coefficients_spec (f : module_lattice.algebra.NttPolynomial) (i : Usize)
    (hi : i.val < 32) (hf : elemArrayCanonical f) :
    ∃ r : M256, ml_dsa.ntt.avx2.coefficients f i = ok r ∧
      ∀ l : Fin 8,
        0 ≤ (vecLane r l).val ∧ (vecLane r l).val < Q_INT ∧
        ((vecLane r l).val : MLDSA.Coeff) = elemArrayToCoeffs f ⟨8 * i.val + l.val, by omega⟩ := by
  unfold ml_dsa.ntt.avx2.coefficients Aeneas.Std.Mono.array_from_fn
  simp only [Aeneas.Std.Mono.MonoFromFn.from_fn, bind_ok]
  obtain ⟨r, hr, hr_l⟩ := bitcast_i32_8_to_m256_spec _
  rw [hr]
  refine ⟨r, rfl, fun l => ?_⟩
  rw [hr_l l]
  simp only [Array.from_val, List.getElem_map, List.getElem_range]
  have hlt : 8 * i.val + l.val < f.val.length := by rw [f.property]; exact show 8 * i.val + l.val < 256 by omega
  rw [List.getD_eq_getElem _ _ hlt]
  set x := f.val[8 * i.val + l.val]'hlt
  have hx : x.val < 8380417 := hf (8 * i.val + l.val) (by omega)
  have hval : (⟨x.bv⟩ : I32).val = (x.val : Int) := by
    change x.bv.toInt = (x.bv.toNat : Int)
    have hx' : x.bv.toNat < 8380417 := hx
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  refine ⟨by rw [hval]; omega, by rw [hval]; unfold Q_INT; omega, ?_⟩
  rw [hval]; unfold elemArrayToCoeffs; norm_cast

theorem avx2_load_spec (input : module_lattice.algebra.Polynomial) (hcan : elemArrayCanonical input) :
    ∃ v : Array M256 32#usize, ml_dsa.ntt.avx2.load input = ok v ∧
      ∀ (blk : Fin 32) (l : Fin 8),
        let x := vecLane (v.val[blk.val]'(by rw [v.property]; exact blk.isLt)) l;
        0 ≤ x.val ∧ x.val < Q_INT ∧
        ((x.val : Int) : MLDSA.Coeff) = elemArrayToCoeffs input ⟨8 * blk.val + l.val, by omega⟩ := by
  unfold ml_dsa.ntt.avx2.load Aeneas.Std.Mono.array_from_fn
  simp only [Aeneas.Std.Mono.MonoFromFn.from_fn, bind_ok]
  apply bitcast_extract
  intro v hbits blk l
  have hlane : vecLane (v.val[blk.val]'(by rw [v.property]; exact blk.isLt)) l =
      (Array.from (input.val.map (fun x => (⟨x.bv⟩ : I32))) (by simp [input.property]) : Array I32 256#usize).val[8 * blk.val + l.val]'(by simp [input.property]; exact show 8 * blk.val + l.val < 256 by omega) := by
    apply iscalar_eq_of_bv; apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    rw [← arrayToBits_getLsbD_m256 v blk l bit hbit, ← arrayToBits_getLsbD_i32 _ blk l bit hbit]
    exact congrArg (fun bv => bv.getLsbD (blk.val * 256 + l.val * 32 + bit)) hbits
  rw [hlane]
  simp only [Array.from_val, List.getElem_map]
  set x := input.val[8 * blk.val + l.val]'(by rw [input.property]; exact show 8 * blk.val + l.val < 256 by omega)
  have hx : x.val < 8380417 := hcan (8 * blk.val + l.val) (by omega)
  have hval : (⟨x.bv⟩ : I32).val = (x.val : Int) := by
    change x.bv.toInt = (x.bv.toNat : Int)
    have hx' : x.bv.toNat < 8380417 := hx
    rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  refine ⟨by rw [hval]; omega, by rw [hval]; unfold Q_INT; omega, ?_⟩
  rw [hval]; unfold elemArrayToCoeffs; norm_cast

private theorem avx2_store_loop_spec
    (qvec : M256) (hqvec : ∀ l : Fin 8, vecLane qvec l = 8380417#i32)
    (havx2 : target_feature_enabled "avx2" = true)
    (s0 : Slice M256) (hs0_len : s0.val.length = 32)
    (hs0_bd : ∀ (blk : Fin 32) (l : Fin 8),
      -Q_INT ≤ (vecLane (s0.val[blk.val]'(by omega)) l).val ∧
      (vecLane (s0.val[blk.val]'(by omega)) l).val < Q_INT) :
    ∀ (rem : Nat) (it : core.slice.iter.IterMut M256)
      (back : core.slice.iter.IterMut M256 → core.slice.iter.IterMut M256),
      it.slice = s0 → it.i + rem = 32 →
      ∃ res : Slice M256, ∃ (hres_len : res.val.length = 32),
        ml_dsa.ntt.avx2.store_loop it back qvec = ok (back { slice := res, i := 32 }) ∧
        (∀ (blk : Fin 32), blk.val < it.i →
          res.val[blk.val]'(by omega) = s0.val[blk.val]'(by omega)) ∧
        (∀ (blk : Fin 32) (l : Fin 8), it.i ≤ blk.val →
          let x := vecLane (s0.val[blk.val]'(by omega)) l;
          let y := vecLane (res.val[blk.val]'(by omega)) l;
          0 ≤ y.val ∧ y.val < Q_INT ∧ ((y.val : Int) : MLDSA.Coeff) = ((x.val : Int) : MLDSA.Coeff)) := by
  intro rem
  induction rem with
  | zero =>
    intro it back hslice hi
    have hit : it.i = 32 := by omega
    refine ⟨s0, hs0_len, ?_, fun _ _ => rfl, fun blk _ hge => by omega⟩
    unfold ml_dsa.ntt.avx2.store_loop
    apply loop_step_done; dsimp only; unfold ml_dsa.ntt.avx2.store_loop.body
    have hnone : core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIterator.next_1 it =
        ok (none, it, fun im _ => im) := by
      unfold core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIterator.next_1
        core.slice.iter.IteratorIterMut.next
      have hge : ¬(it.i < it.slice.val.length) := by rw [hslice, hs0_len]; omega
      simp [hge]
    rw [hnone, bind_ok]; dsimp only
    have heq : it = { slice := s0, i := 32 } := by cases it; simp_all
    rw [heq]; rfl
  | succ rem ih =>
    intro it back hslice hi
    have hlt : it.i < it.slice.val.length := by rw [hslice, hs0_len]; omega
    set x : M256 := it.slice.val[it.i]'hlt
    have hx_eq : x = s0.val[it.i]'(by omega) := by simp [x, hslice]
    have hnext : core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIterator.next_1 it =
        ok (some x, { it with i := it.i + 1 }, fun im o =>
          match o with
          | none => im
          | some v => { im with slice := Slice.setAtNat im.slice it.i v }) := by
      unfold core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIterator.next_1
        core.slice.iter.IteratorIterMut.next
      simp [hlt]; exact ⟨rfl, by funext im o; cases o <;> rfl⟩
    obtain ⟨m1, hm1, hm1_l⟩ := mm256_srai_epi32_31_spec x havx2
    obtain ⟨m2, hm2, hm2_l⟩ := mm256_and_si256_spec m1 qvec havx2
    obtain ⟨x1, hx1, hx1_l⟩ := mm256_add_epi32_spec x m2 havx2
    set back' : core.slice.iter.IterMut M256 → core.slice.iter.IterMut M256 :=
      fun im => back { im with slice := Slice.setAtNat im.slice it.i x1 }
    obtain ⟨res1, hres1_len, hloop1, hpre1, hpost1⟩ :=
      ih { it with i := it.i + 1 } back' hslice (by simp; omega)
    set res : Slice M256 := Slice.setAtNat res1 it.i x1
    have hres_len : res.val.length = 32 := by simp [res, Slice.setAtNat, hres1_len]
    refine ⟨res, hres_len, ?_, ?_, ?_⟩
    · unfold ml_dsa.ntt.avx2.store_loop
      apply loop_step_cont (a' := ({ it with i := it.i + 1 }, back'))
      · dsimp only; unfold ml_dsa.ntt.avx2.store_loop.body
        rw [hnext, bind_ok]
        change (do let mi ← core.core_arch.x86.avx2._mm256_srai_epi32 x
                   let mi1 ← CoreArch.core.core_arch.x86.avx2._mm256_and_si256 mi qvec
                   let x1 ← CoreArch.core.core_arch.x86.avx2._mm256_add_epi32 x mi1
                   ok (cont (({ slice := it.slice, i := it.i + 1 } : core.slice.iter.IterMut M256),
                     fun (im : core.slice.iter.IterMut M256) => back { slice := im.slice.setAtNat it.i x1, i := im.i }))) = _
        rw [hm1, bind_tc_ok, hm2, bind_tc_ok, hx1, bind_tc_ok]
      · exact hloop1
    · intro blk hblt
      have hne : it.i ≠ blk.val := by omega
      have hget : res.val[blk.val]'(by omega) = res1.val[blk.val]'(by omega) := by
        simp [res, Slice.setAtNat, List.getElem_set_ne hne]
      rw [hget]; exact hpre1 blk (by simp; omega)
    · intro blk l hge
      by_cases hbeq : blk.val = it.i
      · have hget : res.val[blk.val]'(by omega) = x1 := by
          simp [res, Slice.setAtNat, hbeq]
        dsimp only; rw [hget]
        have hx_blk : s0.val[blk.val]'(by omega) = x := by simp [hx_eq, hbeq]
        rw [hx_blk]
        have hbd := hs0_bd blk l; rw [hx_blk] at hbd
        have hlane_x1 : (vecLane x1 l).bv =
            (vecLane x l).bv + (BitVec.sshiftRight (vecLane x l).bv 31 &&& (show BitVec 32 from (8380417#i32).bv)) := by
          rw [hx1_l l, hm2_l l, hm1_l l, hqvec l]
        by_cases hneg : (vecLane x l).val < 0
        · have hmask : BitVec.sshiftRight (vecLane x l).bv 31 = BitVec.allOnes 32 := by
            apply BitVec.eq_of_toInt_eq
            rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow, BitVec.toInt_allOnes]
            have hxl := (bv32_toInt_bounds (vecLane x l).bv).1
            have hxl_neg : (vecLane x l).bv.toInt < 0 := hneg
            simp only [show 0 < 32 by decide, ↓reduceIte]; omega
          have hand : (BitVec.allOnes 32 &&& (show BitVec 32 from (8380417#i32).bv)) = (show BitVec 32 from (8380417#i32).bv) := BitVec.allOnes_and
          have hval : (vecLane x1 l).val = (vecLane x l).val + Q_INT := by
            change (vecLane x1 l).bv.toInt = _
            rw [hlane_x1, hmask, hand, BitVec.toInt_add]
            have hq : (show BitVec 32 from (8380417#i32).bv).toInt = Q_INT := by unfold Q_INT; rfl
            rw [hq]; unfold Q_INT at *; exact Int.bmod_eq_of_le (by norm_num; omega) (by norm_num; omega)
          refine ⟨by omega, by omega, ?_⟩
          rw [hval, Int.cast_add, show (Q_INT : MLDSA.Coeff) = 0 from zmod_q_zero, add_zero]
        · have hmask : BitVec.sshiftRight (vecLane x l).bv 31 = 0#32 := by
            apply BitVec.eq_of_toInt_eq
            rw [BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow]
            have hxl_hi := (bv32_toInt_bounds (vecLane x l).bv).2
            have hxl_lo : 0 ≤ (vecLane x l).bv.toInt := by
              change ¬(vecLane x l).bv.toInt < 0 at hneg; omega
            change (vecLane x l).bv.toInt / 2 ^ 31 = 0
            exact Int.ediv_eq_zero_of_lt hxl_lo hxl_hi
          have hval : (vecLane x1 l).val = (vecLane x l).val := by
            change (vecLane x1 l).bv.toInt = (vecLane x l).bv.toInt
            rw [hlane_x1, hmask, BitVec.zero_and, BitVec.add_zero]
          refine ⟨by omega, by omega, by rw [hval]⟩
      · have hget : res.val[blk.val]'(by omega) = res1.val[blk.val]'(by omega) := by
          simp [res, Slice.setAtNat, List.getElem_set_ne (Ne.symm hbeq)]
        dsimp only; rw [hget]; exact hpost1 blk l (by simp; omega)

theorem avx2_store_spec (v : Array M256 32#usize)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true)
    (hv : ∀ (blk : Fin 32) (l : Fin 8),
      -Q_INT ≤ (vecLane (v.val[blk.val]'(by rw [v.property]; exact blk.isLt)) l).val ∧
      (vecLane (v.val[blk.val]'(by rw [v.property]; exact blk.isLt)) l).val < Q_INT) :
    ∃ out : Array module_lattice.algebra.Elem 256#usize,
      ml_dsa.ntt.avx2.store v = ok out ∧
      elemArrayCanonical out ∧
      ∀ (blk : Fin 32) (l : Fin 8),
        elemArrayToCoeffs out ⟨8 * blk.val + l.val, by omega⟩ =
          ((vecLane (v.val[blk.val]'(by rw [v.property]; exact blk.isLt)) l).val : MLDSA.Coeff) := by
  unfold ml_dsa.ntt.avx2.store
  rw [avx2_q_spec, bind_ok]
  obtain ⟨qvec, hqvec, hqvec_l⟩ := mm256_set1_epi32_spec 8380417#i32 havx
  rw [hqvec, bind_ok]
  unfold MutArray__m256i32.Insts.CoreIterTraitsCollectIntoIterator.into_iter
  obtain ⟨res, hres_len, hloop, _, hpost⟩ :=
    avx2_store_loop_spec qvec hqvec_l havx2 (Array.to_slice v) (by simp [v.property])
      (fun blk l => by simpa [Array.to_slice] using hv blk l) 32 ⟨Array.to_slice v, 0⟩ (fun im => im) rfl (by simp)
  have hlen32 : res.val.length = (32#usize).val := hres_len
  set v1 : Array M256 32#usize := Array.from res.val hlen32
  rw [bind_ok_prod, hloop, bind_ok]; simp only [hlen32, ↓reduceDIte]
  apply bitcast_bind_extract
  intro f hbits
  have hf_l : ∀ (blk : Fin 32) (l : Fin 8),
      f.val[8 * blk.val + l.val]'(by rw [f.property]; exact show 8 * blk.val + l.val < 256 by omega) =
        vecLane (v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt)) l := by
    intro blk l; apply iscalar_eq_of_bv; apply BitVec.eq_of_getLsbD_eq; intro bit hbit
    rw [← arrayToBits_getLsbD_i32 f blk l bit hbit, ← arrayToBits_getLsbD_m256 v1 blk l bit hbit]
    exact congrArg (fun bv => bv.getLsbD (blk.val * 256 + l.val * 32 + bit)) hbits
  unfold hybrid_array.from_fn.Array_7ElemBaseFieldUInt_21UInt_22UInt_11UIntUInt_1UInt_2UInt_3UInt_4UInt_5UTermB1B0B0B0B0B0B0B0B0.from_fn
  refine ⟨_, rfl, ?_, ?_⟩
  · intro idx hidx
    set blk : Fin 32 := ⟨idx / 8, by omega⟩
    set l : Fin 8 := ⟨idx % 8, by omega⟩
    have hidx_eq : idx = 8 * blk.val + l.val := by simp [blk, l]; omega
    simp only [Array.from_val, List.getElem_map]
    have hfl : f.val[idx]'(by rw [f.property]; exact hidx) =
        vecLane (v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt)) l := by
      have := hf_l blk l; simpa [← hidx_eq] using this
    rw [hfl]
    have hp := hpost blk l (Nat.zero_le _)
    have hv1 : v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt) = res.val[blk.val]'(by omega) := by simp [v1]
    rw [hv1]
    have hnonneg : 0 ≤ (vecLane (res.val[blk.val]'(by omega)) l).val := hp.1
    have hltq : (vecLane (res.val[blk.val]'(by omega)) l).val < Q_INT := hp.2.1
    change (vecLane (res.val[blk.val]'(by omega)) l).bv.toNat < 8380417
    have hbv : (vecLane (res.val[blk.val]'(by omega)) l).bv.toInt = (vecLane (res.val[blk.val]'(by omega)) l).val := rfl
    rw [BitVec.toInt_eq_toNat_cond] at hbv
    unfold Q_INT at hltq; split at hbv <;> omega
  · intro blk l
    unfold elemArrayToCoeffs
    simp only [Array.from_val, List.getElem_map]
    rw [hf_l blk l]
    have hp := hpost blk l (Nat.zero_le _)
    have hv1 : v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt) = res.val[blk.val]'(by omega) := by simp [v1]
    rw [hv1]
    have hnonneg : 0 ≤ (vecLane (res.val[blk.val]'(by omega)) l).val := hp.1
    have hltq : (vecLane (res.val[blk.val]'(by omega)) l).val < Q_INT := hp.2.1
    have hnat : ((vecLane (res.val[blk.val]'(by omega)) l).bv.toNat : Int) =
        (vecLane (res.val[blk.val]'(by omega)) l).val := by
      have hbv : (vecLane (res.val[blk.val]'(by omega)) l).bv.toInt = (vecLane (res.val[blk.val]'(by omega)) l).val := rfl
      rw [BitVec.toInt_eq_toNat_cond] at hbv
      unfold Q_INT at hltq; split at hbv <;> omega
    have hcast : (((⟨(vecLane (res.val[blk.val]'(by omega)) l).bv⟩ : U32).val : Nat) : MLDSA.Coeff) =
        ((vecLane (res.val[blk.val]'(by omega)) l).val : MLDSA.Coeff) := by
      rw [← hnat]; norm_cast
    rw [hcast, hp.2.2]; simp [Array.to_slice]

-- ============================================================================
-- Section 5: ml_dsa.ntt.avx2.dot_minus & Top-Level ml_dsa.ntt.dot_minus
-- ============================================================================

private theorem avx2_dot_minus_inner_spec
    (a b : Slice module_lattice.algebra.NttPolynomial)
    (hlen : a.val.length = b.val.length) (hlt256 : a.val.length < 256)
    (ha : ∀ k (hk : k < a.val.length), elemArrayCanonical (a.val[k]'hk))
    (hb : ∀ k (hk : k < b.val.length), elemArrayCanonical (b.val[k]'hk))
    (blk : Usize) (hblk : blk.val < 32)
    (havx2 : target_feature_enabled "avx2" = true) :
    ∀ (rem : Nat) (k0 : Usize) (even0 odd0 : M256),
      k0.val + rem = a.val.length →
      (∀ lane : Fin 4,
        (vecLane64 even0 lane).val =
          ∑ idx ∈ Finset.range k0.val,
            if h : idx < a.val.length then
              (((a.val[idx]'h).val[8 * blk.val + 2 * lane.val]'(by rw [(a.val[idx]'h).property]; exact show 8 * blk.val + 2 * lane.val < 256 by omega)).val : Int) *
              (((b.val[idx]'(by omega)).val[8 * blk.val + 2 * lane.val]'(by rw [(b.val[idx]'(by omega)).property]; exact show 8 * blk.val + 2 * lane.val < 256 by omega)).val : Int)
            else 0) →
      (∀ lane : Fin 4,
        (vecLane64 odd0 lane).val =
          ∑ idx ∈ Finset.range k0.val,
            if h : idx < a.val.length then
              (((a.val[idx]'h).val[8 * blk.val + 2 * lane.val + 1]'(by rw [(a.val[idx]'h).property]; exact show 8 * blk.val + 2 * lane.val + 1 < 256 by omega)).val : Int) *
              (((b.val[idx]'(by omega)).val[8 * blk.val + 2 * lane.val + 1]'(by rw [(b.val[idx]'(by omega)).property]; exact show 8 * blk.val + 2 * lane.val + 1 < 256 by omega)).val : Int)
            else 0) →
      ∃ even1 odd1 : M256,
        ml_dsa.ntt.avx2.dot_minus_loop0_loop0 { start := k0, «end» := Slice.len a } a b blk even0 odd0 =
          ok (even1, odd1) ∧
        (∀ lane : Fin 4,
          (vecLane64 even1 lane).val =
            ∑ idx ∈ Finset.range a.val.length,
              if h : idx < a.val.length then
                (((a.val[idx]'h).val[8 * blk.val + 2 * lane.val]'(by rw [(a.val[idx]'h).property]; exact show 8 * blk.val + 2 * lane.val < 256 by omega)).val : Int) *
                (((b.val[idx]'(by omega)).val[8 * blk.val + 2 * lane.val]'(by rw [(b.val[idx]'(by omega)).property]; exact show 8 * blk.val + 2 * lane.val < 256 by omega)).val : Int)
              else 0) ∧
        (∀ lane : Fin 4,
          (vecLane64 odd1 lane).val =
            ∑ idx ∈ Finset.range a.val.length,
              if h : idx < a.val.length then
                (((a.val[idx]'h).val[8 * blk.val + 2 * lane.val + 1]'(by rw [(a.val[idx]'h).property]; exact show 8 * blk.val + 2 * lane.val + 1 < 256 by omega)).val : Int) *
                (((b.val[idx]'(by omega)).val[8 * blk.val + 2 * lane.val + 1]'(by rw [(b.val[idx]'(by omega)).property]; exact show 8 * blk.val + 2 * lane.val + 1 < 256 by omega)).val : Int)
              else 0) := by
  intro rem
  induction rem with
  | zero =>
    intro k0 even0 odd0 hk hev hod
    have hk_eq : k0.val = a.val.length := by omega
    refine ⟨even0, odd0, ?_, by simpa [hk_eq] using hev, by simpa [hk_eq] using hod⟩
    unfold ml_dsa.ntt.avx2.dot_minus_loop0_loop0
    apply loop_step_done; dsimp only; unfold ml_dsa.ntt.avx2.dot_minus_loop0_loop0.body
    unfold Aeneas.Std.Mono.range_next_usize
    have hnl : ¬(k0 < Slice.len a) := by scalar_tac
    simp [hnl]
  | succ rem ih =>
    intro k0 even0 odd0 hk hev hod
    have hk_lt : k0.val < a.val.length := by omega
    have hadd_k : k0 + 1#usize = ok ⟨BitVec.ofNat System.Platform.numBits (k0.val + 1)⟩ := by
      obtain ⟨k', hk', hk'_val⟩ := of_wp (e := k0 + 1#usize) (P := fun x => x.val = k0.val + 1) (by step; omega)
      have hlt_nb : k0.val + 1 < 2 ^ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
      rw [hk']; congr 1; apply UScalar.eq_of_val_eq
      change k'.val = (BitVec.ofNat System.Platform.numBits (k0.val + 1)).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_nb, hk'_val]
    have hnext : Aeneas.Std.Mono.range_next_usize { start := k0, «end» := Slice.len a } =
        ok (some k0, { start := ⟨BitVec.ofNat _ (k0.val + 1)⟩, «end» := Slice.len a }) := by
      unfold Aeneas.Std.Mono.range_next_usize
      have hlt : k0 < Slice.len a := by scalar_tac
      simp only [hlt, ↓reduceIte, hadd_k, bind_ok]; rfl
    set k1 : Usize := ⟨BitVec.ofNat _ (k0.val + 1)⟩
    have hk1_val : k1.val = k0.val + 1 := by
      have hlt : k0.val + 1 < 2 ^ System.Platform.numBits := by
        rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
      change (BitVec.ofNat System.Platform.numBits (k0.val + 1)).toNat = k0.val + 1
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
    have ha_idx : Slice.index_usize a k0 = ok (a.val[k0.val]'hk_lt) := by
      simp [Slice.index_usize, hk_lt]
    have hb_idx : Slice.index_usize b k0 = ok (b.val[k0.val]'(by omega)) := by
      simp [Slice.index_usize, hlen ▸ hk_lt]
    obtain ⟨ca, hca, hca_l⟩ := avx2_coefficients_spec (a.val[k0.val]'hk_lt) blk hblk (ha k0.val hk_lt)
    obtain ⟨cb, hcb, hcb_l⟩ := avx2_coefficients_spec (b.val[k0.val]'(by omega)) blk hblk (hb k0.val (by omega))
    obtain ⟨pe, po, hwm, hpe, hpo⟩ := avx2_widening_multiply_spec ca cb havx2
    obtain ⟨even1, heven1, heven1_l⟩ := mm256_add_epi64_spec even0 pe havx2
    obtain ⟨odd1, hodd1, hodd1_l⟩ := mm256_add_epi64_spec odd0 po havx2
    have hcoeff_val : ∀ (f : module_lattice.algebra.NttPolynomial) (hf : elemArrayCanonical f)
        (cf : M256) (hcf : ∀ l : Fin 8, 0 ≤ (vecLane cf l).val ∧ (vecLane cf l).val < Q_INT ∧
          ((vecLane cf l).val : MLDSA.Coeff) = elemArrayToCoeffs f ⟨8 * blk.val + l.val, by omega⟩)
        (l : Fin 8),
        (vecLane cf l).val = ((f.val[8 * blk.val + l.val]'(by rw [f.property]; exact show 8 * blk.val + l.val < 256 by omega)).val : Int) := by
      intro f hf cf hcf l
      have h1 := hcf l
      have hfx : (f.val[8 * blk.val + l.val]'(by rw [f.property]; exact show 8 * blk.val + l.val < 256 by omega)).val < 8380417 := hf _ (by omega)
      have hz := congrArg ZMod.val h1.2.2
      have hv_nat : (vecLane cf l).val.toNat < 8380417 := by unfold Q_INT at h1; omega
      have h1z : (((vecLane cf l).val : Int) : MLDSA.Coeff) = (((vecLane cf l).val.toNat : Nat) : MLDSA.Coeff) := by
        have : ((vecLane cf l).val.toNat : Int) = (vecLane cf l).val := Int.toNat_of_nonneg h1.1
        rw [← this]; norm_cast
      rw [h1z] at hz; unfold elemArrayToCoeffs at hz
      rw [ZMod.val_natCast, ZMod.val_natCast] at hz
      change (vecLane cf l).val.toNat % 8380417 = _ % 8380417 at hz
      rw [Nat.mod_eq_of_lt hv_nat, Nat.mod_eq_of_lt hfx] at hz
      omega
    have hsum_bd : ∀ (k : Nat) (l : Fin 8), k ≤ a.val.length →
        0 ≤ (∑ idx ∈ Finset.range k,
          if h : idx < a.val.length then
            (((a.val[idx]'h).val[8 * blk.val + l.val]'(by rw [(a.val[idx]'h).property]; exact show 8 * blk.val + l.val < 256 by omega)).val : Int) *
            (((b.val[idx]'(by omega)).val[8 * blk.val + l.val]'(by rw [(b.val[idx]'(by omega)).property]; exact show 8 * blk.val + l.val < 256 by omega)).val : Int)
          else 0) ∧
        (∑ idx ∈ Finset.range k,
          if h : idx < a.val.length then
            (((a.val[idx]'h).val[8 * blk.val + l.val]'(by rw [(a.val[idx]'h).property]; exact show 8 * blk.val + l.val < 256 by omega)).val : Int) *
            (((b.val[idx]'(by omega)).val[8 * blk.val + l.val]'(by rw [(b.val[idx]'(by omega)).property]; exact show 8 * blk.val + l.val < 256 by omega)).val : Int)
          else 0) ≤ (k : Int) * (Q_INT * Q_INT) := by
      intro k l hkle; constructor
      · apply Finset.sum_nonneg; intro idx _; split <;> positivity
      · calc _ ≤ ∑ _ ∈ Finset.range k, (Q_INT * Q_INT) := Finset.sum_le_sum fun idx _ => ?_
          _ = (k : Int) * (Q_INT * Q_INT) := by simp [Finset.sum_const, nsmul_eq_mul]
        split
        · rename_i hidx
          have ha1 := ha idx hidx (8 * blk.val + l.val) (by omega)
          have hb1 := hb idx (by omega) (8 * blk.val + l.val) (by omega)
          unfold Q_INT; nlinarith
        · unfold Q_INT; positivity
    have hev1 : ∀ lane : Fin 4,
        (vecLane64 even1 lane).val =
          ∑ idx ∈ Finset.range k1.val,
            if h : idx < a.val.length then
              (((a.val[idx]'h).val[8 * blk.val + 2 * lane.val]'(by rw [(a.val[idx]'h).property]; exact show 8 * blk.val + 2 * lane.val < 256 by omega)).val : Int) *
              (((b.val[idx]'(by omega)).val[8 * blk.val + 2 * lane.val]'(by rw [(b.val[idx]'(by omega)).property]; exact show 8 * blk.val + 2 * lane.val < 256 by omega)).val : Int)
            else 0 := by
      intro lane
      have hbd := hsum_bd k0.val ⟨2 * lane.val, by omega⟩ (by omega)
      have hpe_v : (vecLane64 pe lane).val =
          (((a.val[k0.val]'hk_lt).val[8 * blk.val + 2 * lane.val]'(by rw [(a.val[k0.val]'hk_lt).property]; exact show 8 * blk.val + 2 * lane.val < 256 by omega)).val : Int) *
          (((b.val[k0.val]'(by omega)).val[8 * blk.val + 2 * lane.val]'(by rw [(b.val[k0.val]'(by omega)).property]; exact show 8 * blk.val + 2 * lane.val < 256 by omega)).val : Int) := by
        rw [hpe lane, hcoeff_val _ (ha k0.val hk_lt) ca hca_l _, hcoeff_val _ (hb k0.val (by omega)) cb hcb_l _]
      have hpe_bd : 0 ≤ (vecLane64 pe lane).val ∧ (vecLane64 pe lane).val ≤ Q_INT * Q_INT := by
        rw [hpe_v]
        have ha1 := ha k0.val hk_lt (8 * blk.val + 2 * lane.val) (by omega)
        have hb1 := hb k0.val (by omega) (8 * blk.val + 2 * lane.val) (by omega)
        unfold Q_INT; constructor <;> nlinarith
      have hadd_v : (vecLane64 even1 lane).val = (vecLane64 even0 lane).val + (vecLane64 pe lane).val := by
        change (vecLane64 even1 lane).bv.toInt = _
        rw [heven1_l lane, BitVec.toInt_add]
        change Int.bmod ((vecLane64 even0 lane).val + (vecLane64 pe lane).val) _ = _
        rw [hev lane]
        have hq2 : (256 : Int) * (Q_INT * Q_INT) < 2 ^ 63 := by unfold Q_INT; norm_num
        exact Int.bmod_eq_of_le (by norm_num; nlinarith) (by norm_num; nlinarith)
      rw [hadd_v, hev lane, hpe_v, hk1_val, Finset.sum_range_succ, dif_pos hk_lt]
    have hod1 : ∀ lane : Fin 4,
        (vecLane64 odd1 lane).val =
          ∑ idx ∈ Finset.range k1.val,
            if h : idx < a.val.length then
              (((a.val[idx]'h).val[8 * blk.val + 2 * lane.val + 1]'(by rw [(a.val[idx]'h).property]; exact show 8 * blk.val + 2 * lane.val + 1 < 256 by omega)).val : Int) *
              (((b.val[idx]'(by omega)).val[8 * blk.val + 2 * lane.val + 1]'(by rw [(b.val[idx]'(by omega)).property]; exact show 8 * blk.val + 2 * lane.val + 1 < 256 by omega)).val : Int)
            else 0 := by
      intro lane
      have hbd := hsum_bd k0.val ⟨2 * lane.val + 1, by omega⟩ (by omega)
      simp only [← Nat.add_assoc] at hbd
      have hpo_v : (vecLane64 po lane).val =
          (((a.val[k0.val]'hk_lt).val[8 * blk.val + 2 * lane.val + 1]'(by rw [(a.val[k0.val]'hk_lt).property]; exact show 8 * blk.val + 2 * lane.val + 1 < 256 by omega)).val : Int) *
          (((b.val[k0.val]'(by omega)).val[8 * blk.val + 2 * lane.val + 1]'(by rw [(b.val[k0.val]'(by omega)).property]; exact show 8 * blk.val + 2 * lane.val + 1 < 256 by omega)).val : Int) := by
        rw [hpo lane, hcoeff_val _ (ha k0.val hk_lt) ca hca_l _, hcoeff_val _ (hb k0.val (by omega)) cb hcb_l _]
        simp only [← Nat.add_assoc]
      have hpo_bd : 0 ≤ (vecLane64 po lane).val ∧ (vecLane64 po lane).val ≤ Q_INT * Q_INT := by
        rw [hpo_v]
        have ha1 := ha k0.val hk_lt (8 * blk.val + 2 * lane.val + 1) (by omega)
        have hb1 := hb k0.val (by omega) (8 * blk.val + 2 * lane.val + 1) (by omega)
        unfold Q_INT; constructor <;> nlinarith
      have hadd_v : (vecLane64 odd1 lane).val = (vecLane64 odd0 lane).val + (vecLane64 po lane).val := by
        change (vecLane64 odd1 lane).bv.toInt = _
        rw [hodd1_l lane, BitVec.toInt_add]
        change Int.bmod ((vecLane64 odd0 lane).val + (vecLane64 po lane).val) _ = _
        rw [hod lane]
        have hq2 : (256 : Int) * (Q_INT * Q_INT) < 2 ^ 63 := by unfold Q_INT; norm_num
        exact Int.bmod_eq_of_le (by norm_num; nlinarith) (by norm_num; nlinarith)
      rw [hadd_v, hod lane, hpo_v, hk1_val, Finset.sum_range_succ, dif_pos hk_lt]
    obtain ⟨ef, of_, hloop, hef, hof⟩ := ih k1 even1 odd1 (by omega) hev1 hod1
    refine ⟨ef, of_, ?_, hef, hof⟩
    unfold ml_dsa.ntt.avx2.dot_minus_loop0_loop0
    apply loop_step_cont (a' := ({ start := k1, «end» := Slice.len a }, even1, odd1))
    · dsimp only; unfold ml_dsa.ntt.avx2.dot_minus_loop0_loop0.body
      rw [hnext, bind_ok]
      change (do let np ← a.index_usize k0
                 let mi ← ml_dsa.ntt.avx2.coefficients np blk
                 let np1 ← b.index_usize k0
                 let mi1 ← ml_dsa.ntt.avx2.coefficients np1 blk
                 let (mi2, mi3) ← ml_dsa.ntt.avx2.widening_multiply mi mi1
                 let even1 ← CoreArch.core.core_arch.x86.avx2._mm256_add_epi64 even0 mi2
                 let odd1 ← CoreArch.core.core_arch.x86.avx2._mm256_add_epi64 odd0 mi3
                 ok (cont (({ start := k1, «end» := a.len } : core.ops.range.Range Usize), even1, odd1))) = _
      rw [ha_idx, bind_tc_ok, hca, bind_tc_ok, hb_idx, bind_tc_ok, hcb, bind_tc_ok,
        hwm, bind_tc_ok]; dsimp only
      rw [heven1, bind_tc_ok, hodd1, bind_tc_ok]
    · exact hloop

theorem avx2_dot_minus_spec
    (a b : Slice module_lattice.algebra.NttPolynomial)
    (minus_c minus_d : Option module_lattice.algebra.NttPolynomial)
    (hlen : a.val.length = b.val.length)
    (hlt256 : a.val.length < 256)
    (ha_can : ∀ k (hk : k < a.val.length), elemArrayCanonical (a.val[k]'hk))
    (hb_can : ∀ k (hk : k < b.val.length), elemArrayCanonical (b.val[k]'hk))
    (hc_can : ∀ c, minus_c = some c → elemArrayCanonical c)
    (hd_can : ∀ d, minus_d = some d → elemArrayCanonical d)
    (havx : target_feature_enabled "avx" = true)
    (havx2 : target_feature_enabled "avx2" = true) :
    ∃ out : module_lattice.algebra.NttPolynomial,
      ml_dsa.ntt.avx2.dot_minus a b minus_c minus_d = ok out ∧
      elemArrayCanonical out ∧
      ∀ i : Fin 256,
        elemArrayToCoeffs out i =
          (∑ idx ∈ Finset.range a.val.length,
            if h : idx < a.val.length then
              elemArrayToCoeffs (a.val[idx]'h) i * elemArrayToCoeffs (b.val[idx]'(by omega)) i
            else 0) -
          (match minus_c, minus_d with
           | some c, some d => elemArrayToCoeffs c i * elemArrayToCoeffs d i
           | _, _ => 0) := by
  unfold ml_dsa.ntt.avx2.dot_minus
  obtain ⟨r2_i, hr2_i, hr2_lo, hr2_hi, hr2_eq⟩ := avx2_r2_spec
  obtain ⟨r2_f, hr2_f, hr2_fl⟩ := avx2_factor_splat_spec r2_i havx
  obtain ⟨z0, hz0, hz0_32, hz0_64⟩ := mm256_setzero_spec havx
  rw [hr2_i, bind_ok, hr2_f, bind_ok, hz0, bind_ok]
  unfold Aeneas.Std.Mono.range_into_iter; rw [bind_ok]
  have hr_ne : R_ZMOD ≠ 0 := by
    intro h0; have := r_zmod_eq; rw [h0] at this
    have hval := congrArg ZMod.val this; change 0 = 4193792 % 8380417 at hval; omega
  have hr2_f_spec : ∀ l : Fin 8,
      -4190208 ≤ (vecLane r2_f.zeta l).val ∧ (vecLane r2_f.zeta l).val ≤ 4190208 ∧
      (vecLane r2_f.zeta_qinv l).bv = (vecLane r2_f.zeta l).bv * QINV_I32.bv := fun l => by
    have h := hr2_fl l; rw [h.1]; exact ⟨hr2_lo, hr2_hi, h.2⟩
  have hloop0 : ∀ (rem : Nat) (blk0 : Usize) (v0 : Array M256 32#usize),
      blk0.val + rem = 32 →
      (∀ (blk : Fin 32) (l : Fin 8), blk.val < blk0.val →
        let x := vecLane (v0.val[blk.val]'(by rw [v0.property]; exact blk.isLt)) l;
        -Q_INT < x.val ∧ x.val < Q_INT ∧
        ((x.val : Int) : MLDSA.Coeff) =
          (∑ idx ∈ Finset.range a.val.length,
            if h : idx < a.val.length then
              elemArrayToCoeffs (a.val[idx]'h) ⟨8 * blk.val + l.val, by omega⟩ *
              elemArrayToCoeffs (b.val[idx]'(by omega)) ⟨8 * blk.val + l.val, by omega⟩
            else 0) -
          (match minus_c, minus_d with
           | some c, some d => elemArrayToCoeffs c ⟨8 * blk.val + l.val, by omega⟩ *
                               elemArrayToCoeffs d ⟨8 * blk.val + l.val, by omega⟩
           | _, _ => 0)) →
      ∃ v1 : Array M256 32#usize,
        ml_dsa.ntt.avx2.dot_minus_loop0 z0 { start := blk0, «end» := 32#usize } a b minus_c minus_d r2_f v0 = ok v1 ∧
        ∀ (blk : Fin 32) (l : Fin 8),
          let x := vecLane (v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt)) l;
          -Q_INT < x.val ∧ x.val < Q_INT ∧
          ((x.val : Int) : MLDSA.Coeff) =
            (∑ idx ∈ Finset.range a.val.length,
              if h : idx < a.val.length then
                elemArrayToCoeffs (a.val[idx]'h) ⟨8 * blk.val + l.val, by omega⟩ *
                elemArrayToCoeffs (b.val[idx]'(by omega)) ⟨8 * blk.val + l.val, by omega⟩
              else 0) -
            (match minus_c, minus_d with
             | some c, some d => elemArrayToCoeffs c ⟨8 * blk.val + l.val, by omega⟩ *
                                 elemArrayToCoeffs d ⟨8 * blk.val + l.val, by omega⟩
             | _, _ => 0) := by
    intro rem
    induction rem with
    | zero =>
      intro blk0 v0 hblk0 hpre
      refine ⟨v0, ?_, fun blk l => hpre blk l (by omega)⟩
      unfold ml_dsa.ntt.avx2.dot_minus_loop0
      apply loop_step_done; dsimp only; unfold ml_dsa.ntt.avx2.dot_minus_loop0.body
      unfold Aeneas.Std.Mono.range_next_usize
      have hnl : ¬(blk0 < 32#usize) := by scalar_tac
      simp [hnl]
    | succ rem ih =>
      intro blk0 v0 hblk0 hpre
      have hblk_lt : blk0.val < 32 := by omega
      have hadd_b : blk0 + 1#usize = ok ⟨BitVec.ofNat System.Platform.numBits (blk0.val + 1)⟩ := by
        obtain ⟨b', hb', hb'_val⟩ := of_wp (e := blk0 + 1#usize) (P := fun x => x.val = blk0.val + 1) (by step; omega)
        have hlt_nb : blk0.val + 1 < 2 ^ System.Platform.numBits := by
          rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
        rw [hb']; congr 1; apply UScalar.eq_of_val_eq
        change b'.val = (BitVec.ofNat System.Platform.numBits (blk0.val + 1)).toNat
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt_nb, hb'_val]
      have hnext : Aeneas.Std.Mono.range_next_usize { start := blk0, «end» := 32#usize } =
          ok (some blk0, { start := ⟨BitVec.ofNat _ (blk0.val + 1)⟩, «end» := 32#usize }) := by
        unfold Aeneas.Std.Mono.range_next_usize
        have hlt : blk0 < 32#usize := by scalar_tac
        simp only [hlt, ↓reduceIte, hadd_b, bind_ok]; rfl
      set blk1 : Usize := ⟨BitVec.ofNat _ (blk0.val + 1)⟩
      have hblk1_val : blk1.val = blk0.val + 1 := by
        have hlt : blk0.val + 1 < 2 ^ System.Platform.numBits := by
          rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
        change (BitVec.ofNat System.Platform.numBits (blk0.val + 1)).toNat = blk0.val + 1
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      obtain ⟨even0, odd0, hinner, hev0, hod0⟩ :=
        avx2_dot_minus_inner_spec a b hlen hlt256 ha_can hb_can blk0 hblk_lt havx2
          a.val.length 0#usize z0 z0 (by simp)
          (fun lane => by rw [hz0_64 lane]; simp)
          (fun lane => by rw [hz0_64 lane]; simp)
      have hsum_bd : ∀ (l : Fin 8),
          0 ≤ (∑ idx ∈ Finset.range a.val.length,
            if h : idx < a.val.length then
              (((a.val[idx]'h).val[8 * blk0.val + l.val]'(by rw [(a.val[idx]'h).property]; exact show 8 * blk0.val + l.val < 256 by omega)).val : Int) *
              (((b.val[idx]'(by omega)).val[8 * blk0.val + l.val]'(by rw [(b.val[idx]'(by omega)).property]; exact show 8 * blk0.val + l.val < 256 by omega)).val : Int)
            else 0) ∧
          (∑ idx ∈ Finset.range a.val.length,
            if h : idx < a.val.length then
              (((a.val[idx]'h).val[8 * blk0.val + l.val]'(by rw [(a.val[idx]'h).property]; exact show 8 * blk0.val + l.val < 256 by omega)).val : Int) *
              (((b.val[idx]'(by omega)).val[8 * blk0.val + l.val]'(by rw [(b.val[idx]'(by omega)).property]; exact show 8 * blk0.val + l.val < 256 by omega)).val : Int)
            else 0) ≤ (a.val.length : Int) * (Q_INT * Q_INT) := by
        intro l; constructor
        · apply Finset.sum_nonneg; intro idx _; split <;> positivity
        · calc _ ≤ ∑ _ ∈ Finset.range a.val.length, (Q_INT * Q_INT) := Finset.sum_le_sum fun idx _ => ?_
            _ = (a.val.length : Int) * (Q_INT * Q_INT) := by simp [Finset.sum_const, nsmul_eq_mul]
          split
          · rename_i hidx
            have ha1 := ha_can idx hidx (8 * blk0.val + l.val) (by omega)
            have hb1 := hb_can idx (by omega) (8 * blk0.val + l.val) (by omega)
            unfold Q_INT; nlinarith
          · unfold Q_INT; positivity
      have hsub_step : ∃ even1 odd1 : M256,
          (match minus_c with
           | none => ok (minus_d, even0, odd0)
           | some c => do
             let (mi1, mi2) ← match minus_d with
               | none => ok (even0, odd0)
               | some d => do
                 let mi3 ← ml_dsa.ntt.avx2.coefficients c blk0
                 let mi4 ← ml_dsa.ntt.avx2.coefficients d blk0
                 let (mi5, mi6) ← ml_dsa.ntt.avx2.widening_multiply mi3 mi4
                 let even2 ← core.core_arch.x86.avx2._mm256_sub_epi64 even0 mi5
                 let odd2 ← core.core_arch.x86.avx2._mm256_sub_epi64 odd0 mi6
                 ok (even2, odd2)
             ok (minus_d, mi1, mi2)) = ok (minus_d, even1, odd1) ∧
          (∀ lane : Fin 4,
            -(2 ^ 31 * Q_INT) < (vecLane64 even1 lane).val ∧ (vecLane64 even1 lane).val < 2 ^ 31 * Q_INT ∧
            ((vecLane64 even1 lane).val : MLDSA.Coeff) =
              (∑ idx ∈ Finset.range a.val.length,
                if h : idx < a.val.length then
                  elemArrayToCoeffs (a.val[idx]'h) ⟨8 * blk0.val + 2 * lane.val, by omega⟩ *
                  elemArrayToCoeffs (b.val[idx]'(by omega)) ⟨8 * blk0.val + 2 * lane.val, by omega⟩
                else 0) -
              (match minus_c, minus_d with
               | some c, some d => elemArrayToCoeffs c ⟨8 * blk0.val + 2 * lane.val, by omega⟩ *
                                   elemArrayToCoeffs d ⟨8 * blk0.val + 2 * lane.val, by omega⟩
               | _, _ => 0)) ∧
          (∀ lane : Fin 4,
            -(2 ^ 31 * Q_INT) < (vecLane64 odd1 lane).val ∧ (vecLane64 odd1 lane).val < 2 ^ 31 * Q_INT ∧
            ((vecLane64 odd1 lane).val : MLDSA.Coeff) =
              (∑ idx ∈ Finset.range a.val.length,
                if h : idx < a.val.length then
                  elemArrayToCoeffs (a.val[idx]'h) ⟨8 * blk0.val + 2 * lane.val + 1, by omega⟩ *
                  elemArrayToCoeffs (b.val[idx]'(by omega)) ⟨8 * blk0.val + 2 * lane.val + 1, by omega⟩
                else 0) -
              (match minus_c, minus_d with
               | some c, some d => elemArrayToCoeffs c ⟨8 * blk0.val + 2 * lane.val + 1, by omega⟩ *
                                   elemArrayToCoeffs d ⟨8 * blk0.val + 2 * lane.val + 1, by omega⟩
               | _, _ => 0)) := by
        have hsum_cast : ∀ (l : Fin 8),
            ((∑ idx ∈ Finset.range a.val.length,
              if h : idx < a.val.length then
                (((a.val[idx]'h).val[8 * blk0.val + l.val]'(by rw [(a.val[idx]'h).property]; exact show 8 * blk0.val + l.val < 256 by omega)).val : Int) *
                (((b.val[idx]'(by omega)).val[8 * blk0.val + l.val]'(by rw [(b.val[idx]'(by omega)).property]; exact show 8 * blk0.val + l.val < 256 by omega)).val : Int)
              else 0 : Int) : MLDSA.Coeff) =
            ∑ idx ∈ Finset.range a.val.length,
              if h : idx < a.val.length then
                elemArrayToCoeffs (a.val[idx]'h) ⟨8 * blk0.val + l.val, by omega⟩ *
                elemArrayToCoeffs (b.val[idx]'(by omega)) ⟨8 * blk0.val + l.val, by omega⟩
              else 0 := by
          intro l; push_cast; apply Finset.sum_congr rfl; intro idx _
          split <;> simp [elemArrayToCoeffs]
        have hbd_256 : (255 : Int) * Q_INT < 2 ^ 31 := by unfold Q_INT; norm_num
        cases minus_c with
        | none =>
          refine ⟨even0, odd0, rfl, ?_, ?_⟩
          · intro lane; have hbd := hsum_bd ⟨2 * lane.val, by omega⟩; rw [hev0 lane]
            refine ⟨by unfold Q_INT at *; nlinarith, by unfold Q_INT at *; nlinarith, ?_⟩
            rw [sub_zero]; exact hsum_cast ⟨2 * lane.val, by omega⟩
          · intro lane; have hbd := hsum_bd ⟨2 * lane.val + 1, by omega⟩; simp only [← Nat.add_assoc] at hbd; rw [hod0 lane]
            refine ⟨by unfold Q_INT at *; nlinarith, by unfold Q_INT at *; nlinarith, ?_⟩
            rw [sub_zero]; simpa only [← Nat.add_assoc] using hsum_cast ⟨2 * lane.val + 1, by omega⟩
        | some c =>
          cases minus_d with
          | none =>
            refine ⟨even0, odd0, by simp [bind_tc_ok], ?_, ?_⟩
            · intro lane; have hbd := hsum_bd ⟨2 * lane.val, by omega⟩; rw [hev0 lane]
              refine ⟨by unfold Q_INT at *; nlinarith, by unfold Q_INT at *; nlinarith, ?_⟩
              rw [sub_zero]; exact hsum_cast ⟨2 * lane.val, by omega⟩
            · intro lane; have hbd := hsum_bd ⟨2 * lane.val + 1, by omega⟩; simp only [← Nat.add_assoc] at hbd; rw [hod0 lane]
              refine ⟨by unfold Q_INT at *; nlinarith, by unfold Q_INT at *; nlinarith, ?_⟩
              rw [sub_zero]; simpa only [← Nat.add_assoc] using hsum_cast ⟨2 * lane.val + 1, by omega⟩
          | some d =>
            obtain ⟨cc, hcc, hcc_l⟩ := avx2_coefficients_spec c blk0 hblk_lt (hc_can c rfl)
            obtain ⟨cd, hcd, hcd_l⟩ := avx2_coefficients_spec d blk0 hblk_lt (hd_can d rfl)
            obtain ⟨pe, po, hwm, hpe, hpo⟩ := avx2_widening_multiply_spec cc cd havx2
            obtain ⟨even2, heven2, heven2_l⟩ := mm256_sub_epi64_spec even0 pe havx2
            obtain ⟨odd2, hodd2, hodd2_l⟩ := mm256_sub_epi64_spec odd0 po havx2
            refine ⟨even2, odd2, by simp [hcc, hcd, hwm, heven2, hodd2, bind_tc_ok], ?_, ?_⟩
            · intro lane
              have hbd := hsum_bd ⟨2 * lane.val, by omega⟩
              have hc1 := hcc_l ⟨2 * lane.val, by omega⟩
              have hd1 := hcd_l ⟨2 * lane.val, by omega⟩
              have hpe_v := hpe lane
              have hsub_v : (vecLane64 even2 lane).val = (vecLane64 even0 lane).val - (vecLane64 pe lane).val := by
                change (vecLane64 even2 lane).bv.toInt = _
                rw [heven2_l lane, BitVec.toInt_sub]
                change Int.bmod ((vecLane64 even0 lane).val - (vecLane64 pe lane).val) _ = _
                rw [hev0 lane, hpe_v]
                have hq2 : (256 : Int) * (Q_INT * Q_INT) < 2 ^ 63 := by unfold Q_INT; norm_num
                exact Int.bmod_eq_of_le (by norm_num; nlinarith) (by norm_num; nlinarith)
              rw [hsub_v, hev0 lane, hpe_v]
              refine ⟨by unfold Q_INT at *; nlinarith, by unfold Q_INT at *; nlinarith, ?_⟩
              rw [Int.cast_sub, Int.cast_mul, hsum_cast ⟨2 * lane.val, by omega⟩, hc1.2.2, hd1.2.2]
            · intro lane
              have hbd := hsum_bd ⟨2 * lane.val + 1, by omega⟩
              simp only [← Nat.add_assoc] at hbd
              have hc1 := hcc_l ⟨2 * lane.val + 1, by omega⟩
              have hd1 := hcd_l ⟨2 * lane.val + 1, by omega⟩
              have hpo_v := hpo lane
              have hsub_v : (vecLane64 odd2 lane).val = (vecLane64 odd0 lane).val - (vecLane64 po lane).val := by
                change (vecLane64 odd2 lane).bv.toInt = _
                rw [hodd2_l lane, BitVec.toInt_sub]
                change Int.bmod ((vecLane64 odd0 lane).val - (vecLane64 po lane).val) _ = _
                rw [hod0 lane, hpo_v]
                have hq2 : (256 : Int) * (Q_INT * Q_INT) < 2 ^ 63 := by unfold Q_INT; norm_num
                exact Int.bmod_eq_of_le (by norm_num; nlinarith) (by norm_num; nlinarith)
              rw [hsub_v, hod0 lane, hpo_v]
              refine ⟨by unfold Q_INT at *; nlinarith, by unfold Q_INT at *; nlinarith, ?_⟩
              have hsc := hsum_cast ⟨2 * lane.val + 1, by omega⟩
              simp only [← Nat.add_assoc] at hsc hc1 hd1
              rw [Int.cast_sub, Int.cast_mul, hsc, hc1.2.2, hd1.2.2]
      obtain ⟨even1, odd1, hsub_eq, heven1_spec, hodd1_spec⟩ := hsub_step
      obtain ⟨red, hred, hred_ev, hred_od⟩ := avx2_montgomery_reduce_spec even1 odd1 havx havx2
        (fun k => ⟨(heven1_spec k).1, (heven1_spec k).2.1⟩)
        (fun k => ⟨(hodd1_spec k).1, (hodd1_spec k).2.1⟩)
      obtain ⟨scaled, hscaled, hscaled_l⟩ := avx2_multiply_spec red r2_f havx havx2 hr2_f_spec
      obtain ⟨⟨_, v_back⟩, hv_idx, hv_back⟩ := of_wp (e := Array.index_mut_usize v0 blk0)
        (P := fun p => ∀ x, (p.2 x).val = v0.val.set blk0.val x) (by step as ⟨_, _, hb⟩; rw [hb]; simp)
      set v1 := v_back scaled
      have hpre1 : ∀ (blk : Fin 32) (l : Fin 8), blk.val < blk1.val →
          let x := vecLane (v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt)) l;
          -Q_INT < x.val ∧ x.val < Q_INT ∧
          ((x.val : Int) : MLDSA.Coeff) =
            (∑ idx ∈ Finset.range a.val.length,
              if h : idx < a.val.length then
                elemArrayToCoeffs (a.val[idx]'h) ⟨8 * blk.val + l.val, by omega⟩ *
                elemArrayToCoeffs (b.val[idx]'(by omega)) ⟨8 * blk.val + l.val, by omega⟩
              else 0) -
            (match minus_c, minus_d with
             | some c, some d => elemArrayToCoeffs c ⟨8 * blk.val + l.val, by omega⟩ *
                                 elemArrayToCoeffs d ⟨8 * blk.val + l.val, by omega⟩
             | _, _ => 0) := by
        intro blk l hbl
        by_cases hbeq : blk.val = blk0.val
        · have hv1_get : v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt) = scaled := by
            simp [v1, hv_back, hbeq]
          dsimp only; rw [hv1_get]
          have hs := hscaled_l l
          refine ⟨hs.1, hs.2.1, ?_⟩
          rw [hs.2.2, (hr2_fl l).1, hr2_eq]
          by_cases hev : l.val % 2 = 0
          · set k : Fin 4 := ⟨l.val / 2, by omega⟩
            have hl_eq : l = ⟨2 * k.val, by omega⟩ := by ext; simp [k]; omega
            rw [hl_eq, (hred_ev k).2.2, (heven1_spec k).2.2]
            have hidx : 8 * blk.val + 2 * k.val = 8 * blk0.val + 2 * k.val := by omega
            simp only [hidx]
            have hcancel : ∀ x : MLDSA.Coeff, x * R_ZMOD⁻¹ * (R_ZMOD * R_ZMOD) * R_ZMOD⁻¹ = x := fun x => by
              calc x * R_ZMOD⁻¹ * (R_ZMOD * R_ZMOD) * R_ZMOD⁻¹
                  = x * (R_ZMOD⁻¹ * R_ZMOD) * (R_ZMOD * R_ZMOD⁻¹) := by ring
                _ = x := by rw [inv_mul_cancel₀ hr_ne, mul_inv_cancel₀ hr_ne, mul_one, mul_one]
            exact hcancel _
          · set k : Fin 4 := ⟨l.val / 2, by omega⟩
            have hl_eq : l = ⟨2 * k.val + 1, by omega⟩ := by ext; simp [k]; omega
            rw [hl_eq, (hred_od k).2.2, (hodd1_spec k).2.2]
            have hidx : 8 * blk.val + (2 * k.val + 1) = 8 * blk0.val + 2 * k.val + 1 := by omega
            simp only [hidx]
            have hcancel : ∀ x : MLDSA.Coeff, x * R_ZMOD⁻¹ * (R_ZMOD * R_ZMOD) * R_ZMOD⁻¹ = x := fun x => by
              calc x * R_ZMOD⁻¹ * (R_ZMOD * R_ZMOD) * R_ZMOD⁻¹
                  = x * (R_ZMOD⁻¹ * R_ZMOD) * (R_ZMOD * R_ZMOD⁻¹) := by ring
                _ = x := by rw [inv_mul_cancel₀ hr_ne, mul_inv_cancel₀ hr_ne, mul_one, mul_one]
            exact hcancel _
        · have hv1_get : v1.val[blk.val]'(by rw [v1.property]; exact blk.isLt) =
              v0.val[blk.val]'(by rw [v0.property]; exact blk.isLt) := by
            simp [v1, hv_back, List.getElem_set_ne (Ne.symm hbeq)]
          dsimp only; rw [hv1_get]; exact hpre blk l (by omega)
      obtain ⟨vf, hvf, hvf_spec⟩ := ih blk1 v1 (by omega) hpre1
      refine ⟨vf, ?_, hvf_spec⟩
      unfold ml_dsa.ntt.avx2.dot_minus_loop0
      apply loop_step_cont (a' := ({ start := blk1, «end» := 32#usize }, minus_d, v1))
      · dsimp only; unfold ml_dsa.ntt.avx2.dot_minus_loop0.body
        rw [hnext, bind_ok_prod]; dsimp only
        unfold Aeneas.Std.Mono.range_into_iter; rw [bind_ok, hinner, bind_ok_prod]
        refine Eq.trans (congrArg (fun x => Std.bind x _) hsub_eq) ?_
        rw [bind_ok_triple, hred, bind_ok, hscaled, bind_ok, hv_idx, bind_ok_prod]
      · exact hvf
  obtain ⟨v1, hv1, hv1_spec⟩ := hloop0 32 0#usize (Array.repeat 32#usize z0) (by decide)
    (fun _ _ h => by have : (0#usize).val = 0 := rfl; omega)
  rw [hv1, bind_ok]
  obtain ⟨out, hout, hout_can, hout_eq⟩ := avx2_store_spec v1 havx havx2
    (fun blk l => ⟨le_of_lt (hv1_spec blk l).1, (hv1_spec blk l).2.1⟩)
  rw [hout, bind_ok]; unfold module_lattice.algebra.NttPolynomialBaseField.new
  refine ⟨out, rfl, hout_can, fun i => ?_⟩
  set blk : Fin 32 := ⟨i.val / 8, by omega⟩
  set l : Fin 8 := ⟨i.val % 8, by omega⟩
  have hi_eq : i = ⟨8 * blk.val + l.val, by omega⟩ := by ext; simp [blk, l]; omega
  rw [hi_eq, hout_eq blk l, (hv1_spec blk l).2.2]; cases minus_c <;> cases minus_d <;> rfl

theorem ml_dsa_dot_minus_spec
    (a b : Slice module_lattice.algebra.NttPolynomial)
    (minus_c minus_d : Option module_lattice.algebra.NttPolynomial)
    (hlen : a.val.length = b.val.length)
    (hlt256 : a.val.length < 256)
    (ha_can : ∀ k (hk : k < a.val.length), elemArrayCanonical (a.val[k]'hk))
    (hb_can : ∀ k (hk : k < b.val.length), elemArrayCanonical (b.val[k]'hk))
    (hc_can : ∀ c, minus_c = some c → elemArrayCanonical c)
    (hd_can : ∀ d, minus_d = some d → elemArrayCanonical d)
    (havx : target_feature_enabled "avx2" = true → target_feature_enabled "avx" = true) :
    ∃ out : module_lattice.algebra.NttPolynomial,
      ml_dsa.ntt.dot_minus a b minus_c minus_d = ok out ∧
      elemArrayCanonical out ∧
      ∀ i : Fin 256,
        elemArrayToCoeffs out i =
          (∑ idx ∈ Finset.range a.val.length,
            if h : idx < a.val.length then
              elemArrayToCoeffs (a.val[idx]'h) i * elemArrayToCoeffs (b.val[idx]'(by omega)) i
            else 0) -
          (match minus_c, minus_d with
           | some c, some d => elemArrayToCoeffs c i * elemArrayToCoeffs d i
           | _, _ => 0) := by
  unfold ml_dsa.ntt.dot_minus ml_dsa.ntt.avx2_cpuid.get
  rw [bind_ok]
  cases hcpuid : target_feature_enabled "avx2" with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact dot_minus_portable_spec a b minus_c minus_d hlen hlt256 ha_can hb_can hc_can hd_can
  | true =>
    simp only [↓reduceIte]
    have hlen_eq : Slice.len a = Slice.len b := by
      apply UScalar.eq_of_val_eq; simp [Slice.len, hlen]
    simp only [hlen_eq, ↓reduceIte, bind_ok]
    rw [pointwise_max_terms_spec, bind_ok]
    have hlt_u : Slice.len b < 256#usize := by scalar_tac
    simp only [hlt_u, massert, decide_true, ↓reduceIte, bind_ok]
    exact avx2_dot_minus_spec a b minus_c minus_d hlen hlt256 ha_can hb_can hc_can hd_can
      (havx hcpuid) hcpuid

end MlDsaExtracted.NttAvx2Spec
