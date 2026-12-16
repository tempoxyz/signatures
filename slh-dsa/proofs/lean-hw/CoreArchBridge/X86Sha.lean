module
public import CoreArchBridge.Helpers
public import Platform.FunsExternal
public import Avx2.FunsExternal
public import Shani.FunsExternal
public import Chainni.FunsExternal
public import Rcavx.FunsExternal
public import S8word.FunsExternal
public import S8table.FunsExternal

@[expose] public section

/-! # Machine-Checked Equivalence: x86-64 SHA-2 External Models ↔ `CoreArch`

Pure kernel-checked proofs (standard Lean axioms only)
verifying that EVERY x86-64 SHA-256 and SHA-512 `*FunsExternal.lean` model
(`Platform`, `Avx2`, `Shani`, `Chainni`, `Rcavx`, `S8word`, `S8table`)
agrees bit-for-bit with the hardware-cosimulated `Aeneas.Std.CoreArch.Raw.X86`
and `Aeneas.Std.CoreArch.Raw.Memory`.
-/

namespace CoreArchBridge.X86Sha

open Aeneas.Std
open Aeneas.Std.CoreArch.Raw
open Aeneas.Std.CoreArch.Raw.X86
open Aeneas.Std.CoreArch.Raw.Memory

/-! ## Shared Bitwise Helpers -/

theorem slhdsa_ternary_eq {w : Nat} (imm : BitVec 8) (a b c : BitVec w) :
    slhdsa.X86.ternary imm.toNat a b c = ternarylogic imm a b c := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [slhdsa.X86.ternary, slhdsa.X86.selectWord, ternarylogic,
             BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
             hi, decide_true, Bool.true_and]
  cases ha : a.getLsbD i <;> cases hb : b.getLsbD i <;> cases hc : c.getLsbD i <;>
    simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true,
               Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false] <;>
    simp [BitVec.getElem_eq_testBit_toNat, Nat.testBit_zero]

theorem getLane_ternarylogic {n w count : Nat} (h : n = count * w)
    (imm : BitVec 8) (a b c : BitVec n) (i : Fin count) :
    getLane (ternarylogic imm a b c) w i.val =
      ternarylogic imm (getLane a w i.val) (getLane b w i.val) (getLane c w i.val) := by
  have hle : i.val + 1 ≤ count := i.isLt
  have hbound : (i.val + 1) * w ≤ n := by have := Nat.mul_le_mul_right w hle; omega
  have hmul : (i.val + 1) * w = i.val * w + w := by rw [Nat.add_mul, Nat.one_mul]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have hlt : i.val * w + j < n := by omega
  simp only [ternarylogic, getLane, BitVec.getLsbD_extractLsb',
             BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
             hj, hlt, decide_true, Bool.true_and]
  cases a.getLsbD (i.val * w + j) <;> cases b.getLsbD (i.val * w + j) <;>
    cases c.getLsbD (i.val * w + j) <;>
    simp only [Bool.false_and, Bool.true_and, Bool.and_false, Bool.and_true,
               Bool.false_or, Bool.or_false, Bool.not_true, Bool.not_false]
  · cases imm.getLsbD 0 <;> simp [hj, hlt]
  · cases imm.getLsbD 1 <;> simp [hj, hlt]
  · cases imm.getLsbD 2 <;> simp [hj, hlt]
  · cases imm.getLsbD 3 <;> simp [hj, hlt]
  · cases imm.getLsbD 4 <;> simp [hj, hlt]
  · cases imm.getLsbD 5 <;> simp [hj, hlt]
  · cases imm.getLsbD 6 <;> simp [hj, hlt]
  · cases imm.getLsbD 7 <;> simp [hj, hlt]

theorem slhdsa_ternary_mod256 {w : Nat} (imm : BitVec 32) (a b c : BitVec w) :
    slhdsa.X86.ternary (imm.toNat % 256) a b c =
      slhdsa.X86.ternary (imm.extractLsb' 0 8).toNat a b c := by
  have hto : (imm.extractLsb' 0 8).toNat = imm.toNat % 256 := by
    simp [BitVec.extractLsb']
  rw [hto]

theorem word64_of_u32x16 (x : Fin 16 → BitVec 32) (j : Fin 8) :
    slhdsa.X86.word64 x j = getLane (u32x16ToBV x) 64 j.val := by
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  unfold slhdsa.X86.word64 getLane u32x16ToBV packLanes
  rw [BitVec.getLsbD_extractLsb', getLsbD_packLanesGo 512 32 _ (by decide)]
  simp only [BitVec.getLsbD_append, hb, decide_true, Bool.true_and]
  have hlt512 : j.val * 64 + b < 512 := by omega
  by_cases h32 : b < 32
  · have hdiv : (j.val * 64 + b) / 32 = 2 * j.val := by omega
    have hmod : (j.val * 64 + b) % 32 = b := by omega
    have hmod16 : (2 * j.val) % 16 = 2 * j.val := Nat.mod_eq_of_lt (by omega)
    simp [h32, hlt512, hdiv, hmod, hmod16]
  · have hdiv : (j.val * 64 + b) / 32 = 2 * j.val + 1 := by omega
    have hmod : (j.val * 64 + b) % 32 = b - 32 := by omega
    have hmod16 : (2 * j.val + 1) % 16 = 2 * j.val + 1 := Nat.mod_eq_of_lt (by omega)
    simp [h32, hlt512, hdiv, hmod, hmod16]

theorem ofWords64_toBV (f : Fin 8 → BitVec 64) :
    u32x16ToBV (slhdsa.X86.ofWords64 f) = u64x8ToBV f := by
  apply bv_eq_of_getLane (w := 64) (count := 8) rfl (by decide)
  intro j
  rw [← word64_of_u32x16, getLane_u64x8]
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  simp only [slhdsa.X86.word64, slhdsa.X86.ofWords64, BitVec.getLsbD_append]
  by_cases h32 : b < 32
  · have hdiv : (2 * j.val) / 2 = j.val := by omega
    have heven : (2 * j.val) % 2 = 0 := by omega
    simp [h32, hdiv, heven]
  · have hdiv : (2 * j.val + 1) / 2 = j.val := by omega
    have hodd : (2 * j.val + 1) % 2 = 1 := by omega
    have hsub : b - 32 < 32 := by omega
    have hadd : 32 + (b - 32) = b := by omega
    simp [h32, hdiv, hodd, hsub, hadd]

/-! ## 1. `Platform/FunsExternal` (AVX-512 SHA-256 & SHA-512) ↔ `CoreArch.Raw.X86` -/

theorem platform_mm512_set1_epi32_eq (x : I32) :
    ∃ r, _root_.core.core_arch.x86.avx512f._mm512_set1_epi32 x = .ok r ∧
      u32x16ToBV r = mm512_set1_epi32 x.bv := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
  intro i
  rw [getLane_u32x16, mm512_set1_epi32, getLane_packLanes _ i.val i.isLt (by omega)]

theorem platform_mm512_add_epi32_eq (a b : Fin 16 → BitVec 32) :
    ∃ r, _root_.core.core_arch.x86.avx512f._mm512_add_epi32 a b = .ok r ∧
      u32x16ToBV r = mm512_add_epi32 (u32x16ToBV a) (u32x16ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
  intro i
  rw [getLane_u32x16, mm512_add_epi32, getLane_packLanes _ i.val i.isLt (by omega),
      getLane_u32x16, getLane_u32x16]

theorem platform_mm512_srli_epi32_eq (imm : U32) (a : Fin 16 → BitVec 32)
    (h256 : imm.bv.toNat < 256) :
    ∃ r, _root_.core.core_arch.x86.avx512f._mm512_srli_epi32 imm a = .ok r ∧
      u32x16ToBV r = mm512_srli_epi32 imm.bv.toNat (u32x16ToBV a) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
  intro i
  rw [getLane_u32x16, mm512_srli_epi32, Nat.mod_eq_of_lt h256]
  by_cases h32 : imm.bv.toNat ≥ 32
  · simp only [h32, ↓reduceIte, getLane_zero_ofNat]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_ushiftRight]
    have hzero : (0 : BitVec 32).getLsbD j = false := by simp
    rw [hzero]
    exact BitVec.getLsbD_of_ge _ _ (by omega)
  · simp only [h32, ↓reduceIte]
    rw [getLane_packLanes _ i.val i.isLt (by omega), getLane_u32x16]

theorem platform_mm512_ror_epi32_eq (imm : I32) (a : Fin 16 → BitVec 32) :
    ∃ r, _root_.core.core_arch.x86.avx512f._mm512_ror_epi32 imm a = .ok r ∧
      u32x16ToBV r = mm512_ror_epi32 imm.bv.toNat (u32x16ToBV a) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
  intro i
  rw [getLane_u32x16, mm512_ror_epi32, getLane_packLanes _ i.val i.isLt (by omega),
      getLane_u32x16, rotr32]

theorem platform_mm512_ternarylogic_epi32_eq (imm : I32) (a b c : Fin 16 → BitVec 32) :
    ∃ r, _root_.core.core_arch.x86.avx512f._mm512_ternarylogic_epi32 imm a b c = .ok r ∧
      u32x16ToBV r = mm512_ternarylogic_epi32 (imm.bv.extractLsb' 0 8)
        (u32x16ToBV a) (u32x16ToBV b) (u32x16ToBV c) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
  intro i
  rw [getLane_u32x16, mm512_ternarylogic_epi32,
      getLane_ternarylogic (w := 32) (count := 16) rfl,
      getLane_u32x16, getLane_u32x16, getLane_u32x16, ← slhdsa_ternary_eq, ← slhdsa_ternary_mod256]

theorem platform_mm512_set1_epi64_eq (x : I64) :
    ∃ r, _root_.core.core_arch.x86.avx512f._mm512_set1_epi64 x = .ok r ∧
      u32x16ToBV r = mm512_set1_epi64 x.bv := by
  refine ⟨_, rfl, ?_⟩
  rw [ofWords64_toBV]
  apply bv_eq_of_getLane (w := 64) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u64x8, mm512_set1_epi64, getLane_packLanes _ i.val i.isLt (by omega)]

theorem platform_mm512_add_epi64_eq (a b : Fin 16 → BitVec 32) :
    ∃ r, _root_.core.core_arch.x86.avx512f._mm512_add_epi64 a b = .ok r ∧
      u32x16ToBV r = mm512_add_epi64 (u32x16ToBV a) (u32x16ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  rw [ofWords64_toBV]
  apply bv_eq_of_getLane (w := 64) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u64x8, mm512_add_epi64, getLane_packLanes _ i.val i.isLt (by omega),
      word64_of_u32x16, word64_of_u32x16]

theorem platform_mm512_srli_epi64_eq (imm : U32) (a : Fin 16 → BitVec 32)
    (h256 : imm.bv.toNat < 256) :
    ∃ r, _root_.core.core_arch.x86.avx512f._mm512_srli_epi64 imm a = .ok r ∧
      u32x16ToBV r = mm512_srli_epi64 imm.bv.toNat (u32x16ToBV a) := by
  refine ⟨_, rfl, ?_⟩
  rw [ofWords64_toBV]
  apply bv_eq_of_getLane (w := 64) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u64x8, mm512_srli_epi64, Nat.mod_eq_of_lt h256]
  by_cases h64 : imm.bv.toNat ≥ 64
  · simp only [h64, ↓reduceIte, getLane_zero_ofNat]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_ushiftRight]
    have hzero : (0 : BitVec 64).getLsbD j = false := by simp
    rw [hzero]
    exact BitVec.getLsbD_of_ge _ _ (by omega)
  · simp only [h64, ↓reduceIte]
    rw [getLane_packLanes _ i.val i.isLt (by omega), word64_of_u32x16]

theorem platform_mm512_ror_epi64_eq (imm : I32) (a : Fin 16 → BitVec 32) :
    ∃ r, _root_.core.core_arch.x86.avx512f._mm512_ror_epi64 imm a = .ok r ∧
      u32x16ToBV r = mm512_ror_epi64 imm.bv.toNat (u32x16ToBV a) := by
  refine ⟨_, rfl, ?_⟩
  rw [ofWords64_toBV]
  apply bv_eq_of_getLane (w := 64) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u64x8, mm512_ror_epi64, getLane_packLanes _ i.val i.isLt (by omega),
      word64_of_u32x16, rotr64]

theorem platform_mm512_ternarylogic_epi64_eq (imm : I32) (a b c : Fin 16 → BitVec 32) :
    ∃ r, _root_.core.core_arch.x86.avx512f._mm512_ternarylogic_epi64 imm a b c = .ok r ∧
      u32x16ToBV r = mm512_ternarylogic_epi64 (imm.bv.extractLsb' 0 8)
        (u32x16ToBV a) (u32x16ToBV b) (u32x16ToBV c) := by
  refine ⟨_, rfl, ?_⟩
  rw [ofWords64_toBV]
  apply bv_eq_of_getLane (w := 64) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u64x8, mm512_ternarylogic_epi64,
      getLane_ternarylogic (w := 64) (count := 8) rfl,
      word64_of_u32x16, word64_of_u32x16, word64_of_u32x16, ← slhdsa_ternary_eq, ← slhdsa_ternary_mod256]

/-! ## 2. `Avx2/FunsExternal` (AVX2 SHA-256) ↔ `CoreArch.Raw.X86` -/

theorem avx2_mm256_setzero_si256_eq :
    ∃ r, _root_.core.core_arch.x86.avx._mm256_setzero_si256 = .ok r ∧
      u32x8ToBV r = mm256_setzero_si256 := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u32x8, mm256_setzero_si256, getLane_zero_ofNat]

theorem avx2_mm256_set1_epi32_eq (x : I32) :
    ∃ r, _root_.core.core_arch.x86.avx._mm256_set1_epi32 x = .ok r ∧
      u32x8ToBV r = mm256_set1_epi32 x.bv := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u32x8, mm256_set1_epi32, getLane_ofU32x8]
  rcases i with ⟨i, hi⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem avx2_mm256_add_epi32_eq (a b : Fin 8 → BitVec 32) :
    ∃ r, _root_.core.core_arch.x86.avx2._mm256_add_epi32 a b = .ok r ∧
      u32x8ToBV r = mm256_add_epi32 (u32x8ToBV a) (u32x8ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u32x8, mm256_add_epi32, getLane_packLanes _ i.val i.isLt (by omega),
      getLane_u32x8, getLane_u32x8]

theorem avx2_mm256_and_si256_eq (a b : Fin 8 → BitVec 32) :
    ∃ r, _root_.core.core_arch.x86.avx2._mm256_and_si256 a b = .ok r ∧
      u32x8ToBV r = mm256_and_si256 (u32x8ToBV a) (u32x8ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u32x8, mm256_and_si256, getLane_and, getLane_u32x8, getLane_u32x8]

theorem avx2_mm256_andnot_si256_eq (a b : Fin 8 → BitVec 32) :
    ∃ r, _root_.core.core_arch.x86.avx2._mm256_andnot_si256 a b = .ok r ∧
      u32x8ToBV r = mm256_andnot_si256 (u32x8ToBV a) (u32x8ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u32x8, mm256_andnot_si256, getLane_and, getLane_not _ _ (by omega),
      getLane_u32x8, getLane_u32x8]

theorem avx2_mm256_or_si256_eq (a b : Fin 8 → BitVec 32) :
    ∃ r, _root_.core.core_arch.x86.avx2._mm256_or_si256 a b = .ok r ∧
      u32x8ToBV r = mm256_or_si256 (u32x8ToBV a) (u32x8ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u32x8, mm256_or_si256, getLane_or, getLane_u32x8, getLane_u32x8]

theorem avx2_mm256_xor_si256_eq (a b : Fin 8 → BitVec 32) :
    ∃ r, _root_.core.core_arch.x86.avx2._mm256_xor_si256 a b = .ok r ∧
      u32x8ToBV r = mm256_xor_si256 (u32x8ToBV a) (u32x8ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u32x8, mm256_xor_si256, getLane_xor, getLane_u32x8, getLane_u32x8]

private theorem i32_bv_toNat_eq (imm : I32) (h0 : 0 ≤ imm.val) (h256 : imm.val < 256) :
    imm.bv.toNat % 256 = imm.val.toNat := by
  have hv : imm.val = imm.bv.toInt := rfl
  have hlt : imm.bv.toNat < 2 ^ 32 := imm.bv.isLt
  have hbv : imm.bv.toNat = imm.val.toNat := by
    rw [hv, BitVec.toInt_eq_toNat_cond] at h0 ⊢
    split at h0
    · omega
    · omega
  rw [hbv]; omega

theorem avx2_mm256_slli_epi32_eq (imm : I32) (a : Fin 8 → BitVec 32)
    (h0 : 0 ≤ imm.val) (h256 : imm.val < 256) :
    ∃ r, _root_.core.core_arch.x86.avx2._mm256_slli_epi32 imm a = .ok r ∧
      u32x8ToBV r = mm256_slli_epi32 imm.val (u32x8ToBV a) := by
  refine ⟨_, rfl, ?_⟩
  have hnat := i32_bv_toNat_eq imm h0 h256
  apply bv_eq_of_getLane (w := 32) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u32x8]
  unfold mm256_slli_epi32
  by_cases h32 : imm.val ≥ 32
  · have hcond : (decide (imm.val < 0) || decide (imm.val ≥ 32)) = true := by simp [h32]
    simp only [hcond, ↓reduceIte, getLane_zero_ofNat, hnat]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hlt : ¬ (imm.val.toNat ≤ j) := by omega
    simp only [BitVec.getLsbD_shiftLeft, hj, decide_true, Bool.true_and]
    have hlt' : (j < imm.val.toNat) := by omega
    simp [hlt']
  · have hcond : (decide (imm.val < 0) || decide (imm.val ≥ 32)) = false := by simp; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [getLane_packLanes _ i.val i.isLt (by omega), getLane_u32x8, hnat]

theorem avx2_mm256_srli_epi32_eq (imm : I32) (a : Fin 8 → BitVec 32)
    (h0 : 0 ≤ imm.val) (h256 : imm.val < 256) :
    ∃ r, _root_.core.core_arch.x86.avx2._mm256_srli_epi32 imm a = .ok r ∧
      u32x8ToBV r = mm256_srli_epi32 imm.val (u32x8ToBV a) := by
  refine ⟨_, rfl, ?_⟩
  have hnat := i32_bv_toNat_eq imm h0 h256
  apply bv_eq_of_getLane (w := 32) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u32x8]
  unfold mm256_srli_epi32
  by_cases h32 : imm.val ≥ 32
  · have hcond : (decide (imm.val < 0) || decide (imm.val ≥ 32)) = true := by simp [h32]
    simp only [hcond, ↓reduceIte, getLane_zero_ofNat, hnat]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    rw [BitVec.getLsbD_ushiftRight]
    have hzero : (0 : BitVec 32).getLsbD j = false := by simp
    rw [hzero]
    exact BitVec.getLsbD_of_ge _ _ (by omega)
  · have hcond : (decide (imm.val < 0) || decide (imm.val ≥ 32)) = false := by simp; omega
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    rw [getLane_packLanes _ i.val i.isLt (by omega), getLane_u32x8, hnat]

/-! ## 3. `Shani/FunsExternal` & `Chainni/FunsExternal` (SSE / SHA-NI) ↔ `CoreArch.Raw.X86` -/

theorem shani_mm_set_epi32_eq (e3 e2 e1 e0 : I32) :
    ∃ r, _root_.core.core_arch.x86.sse2._mm_set_epi32 e3 e2 e1 e0 = .ok r ∧
      intelRegToBV r = mm_set_epi32 e3.bv e2.bv e1.bv e0.bv := by
  refine ⟨_, rfl, rfl⟩

theorem shani_mm_add_epi32_eq (a b : slhdsa.Intel.Xmm) :
    ∃ r, _root_.core.core_arch.x86.sse2._mm_add_epi32 a b = .ok r ∧
      intelRegToBV r = mm_add_epi32 (intelRegToBV a) (intelRegToBV b) := by
  refine ⟨_, rfl, ?_⟩
  simp [intelRegToBV, mm_add_epi32]

theorem shani_mm_shuffle_epi32_eq (imm : I32) (a : slhdsa.Intel.Xmm) :
    ∃ r, _root_.core.core_arch.x86.sse2._mm_shuffle_epi32 imm a = .ok r ∧
      intelRegToBV r = mm_shuffle_epi32 imm.bv.toNat (intelRegToBV a) := by
  refine ⟨_, rfl, ?_⟩
  have hget : ∀ k, slhdsa.Intel.get a (k % 4) = getLane (intelRegToBV a) 32 (k % 4) := by
    intro k
    have : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
    rcases this with h | h | h | h <;> simp [h, slhdsa.Intel.get, intelRegToBV]
  have hm : ∀ k, slhdsa.Intel.get a k = slhdsa.Intel.get a (k % 4) := by
    intro k; simp [slhdsa.Intel.get]
  unfold intelRegToBV mm_shuffle_epi32
  dsimp only
  rw [hm imm.bv.toNat, hm (imm.bv.toNat / 4), hm (imm.bv.toNat / 16), hm (imm.bv.toNat / 64)]
  rw [hget, hget, hget, hget]
  rfl

theorem shani_mm_extract_epi32_eq (imm : I32) (a : slhdsa.Intel.Xmm) :
    ∃ r, _root_.core.core_arch.x86.sse41._mm_extract_epi32 imm a = .ok r ∧
      r.bv = mm_extract_epi32 imm.bv.toNat (intelRegToBV a) := by
  refine ⟨_, rfl, ?_⟩
  have : imm.bv.toNat % 4 = 0 ∨ imm.bv.toNat % 4 = 1 ∨ imm.bv.toNat % 4 = 2 ∨ imm.bv.toNat % 4 = 3 := by omega
  rcases this with h | h | h | h <;>
    simp [slhdsa.Intel.get, mm_extract_epi32, intelRegToBV, h]

theorem shani_mm_sha256msg1_eq (a b : slhdsa.Intel.Xmm) :
    ∃ r, _root_.core.core_arch.x86.sha._mm_sha256msg1_epu32 a b = .ok r ∧
      intelRegToBV r = mm_sha256msg1_epu32 (intelRegToBV a) (intelRegToBV b) := by
  refine ⟨_, rfl, ?_⟩
  simp [intelRegToBV, mm_sha256msg1_epu32, X86.sha256SmallSigma0, rotr32, slhdsa.Intel.ssig0]

theorem shani_mm_sha256msg2_eq (a b : slhdsa.Intel.Xmm) :
    ∃ r, _root_.core.core_arch.x86.sha._mm_sha256msg2_epu32 a b = .ok r ∧
      intelRegToBV r = mm_sha256msg2_epu32 (intelRegToBV a) (intelRegToBV b) := by
  refine ⟨_, rfl, ?_⟩
  simp [intelRegToBV, mm_sha256msg2_epu32, X86.sha256SmallSigma1, rotr32, slhdsa.Intel.ssig1]

theorem shani_mm_sha256rnds2_eq (a b k : slhdsa.Intel.Xmm) :
    ∃ r, _root_.core.core_arch.x86.sha._mm_sha256rnds2_epu32 a b k = .ok r ∧
      intelRegToBV r = mm_sha256rnds2_epu32 (intelRegToBV a) (intelRegToBV b) (intelRegToBV k) := by
  refine ⟨_, rfl, ?_⟩
  have hch : ∀ x y z : BitVec 32, slhdsa.Intel.ch x y z = shaChoose32 x y z := by
    intro x y z
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [slhdsa.Intel.ch, shaChoose32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not,
               hi, decide_true, Bool.true_and]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl
  have hmaj : ∀ x y z : BitVec 32, slhdsa.Intel.maj x y z = shaMajority32 x y z := by
    intro x y z
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [slhdsa.Intel.maj, shaMajority32, BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_or]
    cases x.getLsbD i <;> cases y.getLsbD i <;> cases z.getLsbD i <;> rfl
  simp only [slhdsa.Intel.decode, slhdsa.Intel.intelRound, slhdsa.Intel.abef,
             slhdsa.Intel.bsig0, slhdsa.Intel.bsig1, hch, hmaj,
             intelRegToBV, mm_sha256rnds2_epu32, sha256BigSigma0, sha256BigSigma1, rotr32,
             getLane_ofU32x4_0, getLane_ofU32x4_1, getLane_ofU32x4_2, getLane_ofU32x4_3]


private theorem getLane16_ofU32x4 (w0 w1 w2 w3 : BitVec 32) (i : Nat) (hi : i < 8) :
    getLane (ofU32x4 w0 w1 w2 w3) 16 i =
      if i < 2 then getLane w0 16 i
      else if i < 4 then getLane w1 16 (i - 2)
      else if i < 6 then getLane w2 16 (i - 4)
      else getLane w3 16 (i - 6) := by
  unfold ofU32x4
  by_cases h2 : i < 2
  · rw [getLane_append_lo _ _ i (by omega)]; simp [h2]
  · rw [getLane_append_hi _ _ i 2 (by decide) (by omega)]
    by_cases h4 : i < 4
    · rw [getLane_append_lo _ _ (i - 2) (by omega)]; simp [h2, h4]
    · rw [getLane_append_hi _ _ (i - 2) 2 (by decide) (by omega)]
      by_cases h6 : i < 6
      · rw [getLane_append_lo _ _ (i - 2 - 2) (by omega)]; simp only [h2, h4, h6, ↓reduceIte]; congr 1
      · rw [getLane_append_hi _ _ (i - 2 - 2) 2 (by decide) (by omega)]; simp only [h2, h4, h6, ↓reduceIte]; congr 1

theorem chainni_mm_blend_epi16_eq (imm : I32) (a b : slhdsa.Intel.Xmm) :
    ∃ r, ChainNiRust.core.core_arch.x86.sse41._mm_blend_epi16 imm a b = .ok r ∧
      intelRegToBV r = mm_blend_epi16 imm.bv.toNat (intelRegToBV a) (intelRegToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 16) (count := 8) rfl (by decide)
  intro ⟨i, hi⟩
  rw [mm_blend_epi16, getLane_packLanes _ i hi (by omega)]
  have hmask : (BitVec.ofNat 8 imm.bv.toNat).getLsbD i = imm.bv.getLsbD i := by
    rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
    simp [hi]
  rw [hmask]
  have hall32 : ∀ (k : Nat) (hk : k < 32), (4294967295#32)[k] = true := by
    intro k hk
    rw [BitVec.getElem_eq_testBit_toNat]
    have : (4294967295#32).toNat = 2 ^ 32 - 1 := rfl
    rw [this, Nat.testBit_two_pow_sub_one]; simpa using hk
  have hlo16 : ∀ (j : Nat) (hj : j < 16), (65535#32)[j]'(by omega) = true := by
    intro j hj
    rw [BitVec.getElem_eq_testBit_toNat]
    have : (65535#32).toNat = 2 ^ 16 - 1 := rfl
    rw [this, Nat.testBit_two_pow_sub_one]; simpa using hj
  have hhi16_lo : ∀ (j : Nat) (hj : j < 16), (4294901760#32)[j]'(by omega) = false := by
    intro j hj
    rw [BitVec.getElem_eq_testBit_toNat]
    have : (4294901760#32).toNat = 2 ^ 16 * 65535 := rfl
    rw [this, Nat.testBit_two_pow_mul]; simp [hj]
  have hlo16_hi : ∀ (j : Nat) (hj : j < 16), (65535#32)[16 + j]'(by omega) = false := by
    intro j hj
    rw [BitVec.getElem_eq_testBit_toNat]
    have : (65535#32).toNat = 2 ^ 16 - 1 := rfl
    rw [this, Nat.testBit_two_pow_sub_one]; simp
  have hhi16_hi : ∀ (j : Nat) (hj : j < 16), (4294901760#32)[16 + j]'(by omega) = true := by
    intro j hj
    rw [BitVec.getElem_eq_testBit_toNat]
    have : (4294901760#32).toNat = 2 ^ 16 * (2 ^ 16 - 1) := rfl
    rw [this, Nat.testBit_two_pow_mul]
    have hge : 16 ≤ 16 + j := by omega
    have hsub : 16 + j - 16 = j := by omega
    rw [decide_eq_true hge, Bool.true_and, hsub, Nat.testBit_two_pow_sub_one]
    simpa using hj
  have hblend32 : ∀ (hiBit loBit : Bool) (x y : BitVec 32),
      let m : BitVec 32 := (if hiBit then 0xffff0000 else 0) ||| (if loBit then 0xffff else 0)
      getLane ((x &&& ~~~m) ||| (y &&& m)) 16 0 = (if loBit then getLane y 16 0 else getLane x 16 0) ∧
      getLane ((x &&& ~~~m) ||| (y &&& m)) 16 1 = (if hiBit then getLane y 16 1 else getLane x 16 1) := by
    intro hiBit loBit x y
    constructor
    · apply BitVec.eq_of_getLsbD_eq; intro j hj
      have hlt32 : j < 32 := by omega
      cases hiBit <;> cases loBit <;>
        simp [getLane, hj, hlt32, hall32 j hlt32, hlo16 j hj, hhi16_lo j hj]
    · apply BitVec.eq_of_getLsbD_eq; intro j hj
      have hlt32 : 16 + j < 32 := by omega
      cases hiBit <;> cases loBit <;>
        simp [getLane, hj, hlt32, hall32 (16 + j) hlt32, hlo16_hi j hj, hhi16_hi j hj]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp only [intelRegToBV, getLane16_ofU32x4 _ _ _ _ 0 (by decide), slhdsa.Intel.get]
    simpa using (hblend32 (imm.bv.getLsbD 1) (imm.bv.getLsbD 0) a.w0 b.w0).1
  · simp only [intelRegToBV, getLane16_ofU32x4 _ _ _ _ 1 (by decide), slhdsa.Intel.get]
    simpa using (hblend32 (imm.bv.getLsbD 1) (imm.bv.getLsbD 0) a.w0 b.w0).2
  · simp only [intelRegToBV, getLane16_ofU32x4 _ _ _ _ 2 (by decide), slhdsa.Intel.get]
    simpa using (hblend32 (imm.bv.getLsbD 3) (imm.bv.getLsbD 2) a.w1 b.w1).1
  · simp only [intelRegToBV, getLane16_ofU32x4 _ _ _ _ 3 (by decide), slhdsa.Intel.get]
    simpa using (hblend32 (imm.bv.getLsbD 3) (imm.bv.getLsbD 2) a.w1 b.w1).2
  · simp only [intelRegToBV, getLane16_ofU32x4 _ _ _ _ 4 (by decide), slhdsa.Intel.get]
    simpa using (hblend32 (imm.bv.getLsbD 5) (imm.bv.getLsbD 4) a.w2 b.w2).1
  · simp only [intelRegToBV, getLane16_ofU32x4 _ _ _ _ 5 (by decide), slhdsa.Intel.get]
    simpa using (hblend32 (imm.bv.getLsbD 5) (imm.bv.getLsbD 4) a.w2 b.w2).2
  · simp only [intelRegToBV, getLane16_ofU32x4 _ _ _ _ 6 (by decide), slhdsa.Intel.get]
    simpa using (hblend32 (imm.bv.getLsbD 7) (imm.bv.getLsbD 6) a.w3 b.w3).1
  · simp only [intelRegToBV, getLane16_ofU32x4 _ _ _ _ 7 (by decide), slhdsa.Intel.get]
    simpa using (hblend32 (imm.bv.getLsbD 7) (imm.bv.getLsbD 6) a.w3 b.w3).2

/-! ## 4. `Rcavx/FunsExternal` (RustCrypto AVX2 SHA-512) ↔ `CoreArch.Raw.X86` -/

private theorem getLane64_rcWide (a : RcAvxRust.Wide) :
    getLane (rcWideToBV a) 64 0 = a.1.1 ∧
    getLane (rcWideToBV a) 64 1 = a.1.2 ∧
    getLane (rcWideToBV a) 64 2 = a.2.1 ∧
    getLane (rcWideToBV a) 64 3 = a.2.2 := by
  unfold rcWideToBV rcLaneToBV
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [getLane_append_lo _ _ 0 (by decide), getLane_ofU64x2_0]
  · rw [getLane_append_lo _ _ 1 (by decide), getLane_ofU64x2_1]
  · rw [getLane_append_hi _ _ 2 2 (by decide) (by decide), getLane_ofU64x2_0]
  · rw [getLane_append_hi _ _ 3 2 (by decide) (by decide), getLane_ofU64x2_1]

theorem rcavx_mm_setzero_si128_eq :
    ∃ r, RcAvxRust.core.core_arch.x86.sse2._mm_setzero_si128 = .ok r ∧
      rcLaneToBV r = mm_setzero_si128 := by
  refine ⟨_, rfl, rfl⟩

theorem rcavx_mm_add_epi64_eq (a b : RcAvxRust.Lane) :
    ∃ r, RcAvxRust.core.core_arch.x86.sse2._mm_add_epi64 a b = .ok r ∧
      rcLaneToBV r = mm_add_epi64 (rcLaneToBV a) (rcLaneToBV b) := by
  refine ⟨_, rfl, ?_⟩
  simp [rcLaneToBV, RcAvxRust.zip, mm_add_epi64]

theorem rcavx_mm_xor_si128_eq (a b : RcAvxRust.Lane) :
    ∃ r, RcAvxRust.core.core_arch.x86.sse2._mm_xor_si128 a b = .ok r ∧
      rcLaneToBV r = mm_xor_si128 (rcLaneToBV a) (rcLaneToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 64) (count := 2) rfl (by decide)
  intro ⟨i, hi⟩
  have : i = 0 ∨ i = 1 := by omega
  rcases this with rfl | rfl <;>
    simp [rcLaneToBV, RcAvxRust.zip, mm_xor_si128, getLane_xor]

theorem rcavx_mm_slli_epi64_eq (imm : I32) (a : RcAvxRust.Lane) :
    ∃ r, RcAvxRust.core.core_arch.x86.sse2._mm_slli_epi64 imm a = .ok r ∧
      rcLaneToBV r = mm_slli_epi64 imm.bv.toNat (rcLaneToBV a) := by
  refine ⟨_, rfl, ?_⟩
  simp [rcLaneToBV, RcAvxRust.map, mm_slli_epi64]

theorem rcavx_mm_srli_epi64_eq (imm : I32) (a : RcAvxRust.Lane) :
    ∃ r, RcAvxRust.core.core_arch.x86.sse2._mm_srli_epi64 imm a = .ok r ∧
      rcLaneToBV r = mm_srli_epi64 imm.bv.toNat (rcLaneToBV a) := by
  refine ⟨_, rfl, ?_⟩
  simp [rcLaneToBV, RcAvxRust.map, mm_srli_epi64]

theorem rcavx_mm_alignr_epi8_eq (imm : I32) (a b : RcAvxRust.Lane) :
    ∃ r, RcAvxRust.core.core_arch.x86.ssse3._mm_alignr_epi8 imm a b = .ok r ∧
      rcLaneToBV r = mm_alignr_epi8 imm.bv.toNat (rcLaneToBV a) (rcLaneToBV b) := by
  refine ⟨_, rfl, ?_⟩
  unfold RcAvxRust.align rcLaneToBV ofU64x2 mm_alignr_epi8
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  by_cases h32 : imm.bv.toNat % 256 ≥ 32
  · simp only [h32, ↓reduceIte, BitVec.getLsbD_zero, BitVec.getLsbD_append]
    by_cases h64 : j < 64
    · simp [h64, BitVec.getLsbD_of_ge _ _ (show 256 ≤ 8 * (imm.bv.toNat % 256) + j by omega)]
    · have hsub : j - 64 < 64 := by omega
      simp [h64, hsub, BitVec.getLsbD_of_ge _ _ (show 256 ≤ 8 * (imm.bv.toNat % 256) + 64 + (j - 64) by omega)]
  · simp only [h32, ↓reduceIte, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
               BitVec.getLsbD_ushiftRight, hj, decide_true, Bool.true_and]
    by_cases h64 : j < 64
    · have hcomm : imm.bv.toNat % 256 * 8 + j = 8 * (imm.bv.toNat % 256) + j := by omega
      simp [h64, hcomm]
    · have hsub : j - 64 < 64 := by omega
      have hcomm : imm.bv.toNat % 256 * 8 + j = 8 * (imm.bv.toNat % 256) + 64 + (j - 64) := by omega
      simp [h64, hsub, hcomm]

theorem rcavx_mm256_setzero_si256_eq :
    ∃ r, RcAvxRust.core.core_arch.x86.avx._mm256_setzero_si256 = .ok r ∧
      rcWideToBV r = mm256_setzero_si256 := by
  refine ⟨_, rfl, rfl⟩

theorem rcavx_mm256_set_m128i_eq (hi lo : RcAvxRust.Lane) :
    ∃ r, RcAvxRust.core.core_arch.x86.avx._mm256_set_m128i hi lo = .ok r ∧
      rcWideToBV r = mm256_set_m128i (rcLaneToBV hi) (rcLaneToBV lo) := by
  refine ⟨_, rfl, rfl⟩

theorem rcavx_mm256_extracti128_eq (imm : I32) (a : RcAvxRust.Wide) :
    ∃ r, RcAvxRust.core.core_arch.x86.avx2._mm256_extracti128_si256 imm a = .ok r ∧
      rcLaneToBV r = mm256_extracti128_si256 imm.bv.toNat (rcWideToBV a) := by
  refine ⟨_, rfl, ?_⟩
  unfold mm256_extracti128_si256 rcWideToBV
  have hcase : imm.bv.toNat % 2 = 0 ∨ imm.bv.toNat % 2 = 1 := by omega
  rcases hcase with h0 | h1
  · simp [h0, (getLane128_append (rcLaneToBV a.2) (rcLaneToBV a.1)).1]
  · simp [h1, (getLane128_append (rcLaneToBV a.2) (rcLaneToBV a.1)).2]

theorem rcavx_mm256_add_epi64_eq (a b : RcAvxRust.Wide) :
    ∃ r, RcAvxRust.core.core_arch.x86.avx2._mm256_add_epi64 a b = .ok r ∧
      rcWideToBV r = mm256_add_epi64 (rcWideToBV a) (rcWideToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 64) (count := 4) rfl (by decide)
  intro ⟨i, hi⟩
  rw [mm256_add_epi64, getLane_packLanes _ i hi (by omega)]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    simp [RcAvxRust.zip, getLane64_rcWide]

theorem rcavx_mm256_xor_si256_eq (a b : RcAvxRust.Wide) :
    ∃ r, RcAvxRust.core.core_arch.x86.avx2._mm256_xor_si256 a b = .ok r ∧
      rcWideToBV r = mm256_xor_si256 (rcWideToBV a) (rcWideToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 64) (count := 4) rfl (by decide)
  intro ⟨i, hi⟩
  rw [mm256_xor_si256, getLane_xor]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    simp [RcAvxRust.zip, getLane64_rcWide]

theorem rcavx_mm256_slli_epi64_eq (imm : I32) (a : RcAvxRust.Wide) :
    ∃ r, RcAvxRust.core.core_arch.x86.avx2._mm256_slli_epi64 imm a = .ok r ∧
      rcWideToBV r = mm256_slli_epi64 imm.bv.toNat (rcWideToBV a) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 64) (count := 4) rfl (by decide)
  intro ⟨i, hi⟩
  rw [mm256_slli_epi64, getLane_packLanes _ i hi (by omega)]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    simp [RcAvxRust.map, getLane64_rcWide]

theorem rcavx_mm256_srli_epi64_eq (imm : I32) (a : RcAvxRust.Wide) :
    ∃ r, RcAvxRust.core.core_arch.x86.avx2._mm256_srli_epi64 imm a = .ok r ∧
      rcWideToBV r = mm256_srli_epi64 imm.bv.toNat (rcWideToBV a) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 64) (count := 4) rfl (by decide)
  intro ⟨i, hi⟩
  rw [mm256_srli_epi64, getLane_packLanes _ i hi (by omega)]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;>
    simp [RcAvxRust.map, getLane64_rcWide]

theorem rcavx_mm256_alignr_epi8_eq (imm : I32) (a b : RcAvxRust.Wide) :
    ∃ r, RcAvxRust.core.core_arch.x86.avx2._mm256_alignr_epi8 imm a b = .ok r ∧
      rcWideToBV r = mm256_alignr_epi8 imm.bv.toNat (rcWideToBV a) (rcWideToBV b) := by
  refine ⟨_, rfl, ?_⟩
  obtain ⟨_, h1, heq1⟩ := rcavx_mm_alignr_epi8_eq imm a.1 b.1
  obtain ⟨_, h2, heq2⟩ := rcavx_mm_alignr_epi8_eq imm a.2 b.2
  simp only [RcAvxRust.core.core_arch.x86.ssse3._mm_alignr_epi8, Result.ok.injEq] at h1 h2
  subst h1; subst h2
  unfold rcWideToBV mm256_alignr_epi8
  rw [(getLane128_append _ _).1, (getLane128_append _ _).2,
      (getLane128_append _ _).1, (getLane128_append _ _).2, ← heq1, ← heq2]

/-! ## 5. `S8word/FunsExternal` & `S8table/FunsExternal` (AVX-512VL 256-bit + Gather) ↔ `CoreArch` -/

theorem s8word_mm256_ror_epi32_eq (imm : I32) (a : Fin 8 → BitVec 32) :
    ∃ r, S8wordRust.core.core_arch.x86.avx512f._mm256_ror_epi32 imm a = .ok r ∧
      u32x8ToBV r = mm256_ror_epi32 imm.bv.toNat (u32x8ToBV a) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u32x8, mm256_ror_epi32, getLane_packLanes _ i.val i.isLt (by omega),
      getLane_u32x8, rotr32]

theorem s8word_mm256_ternarylogic_epi32_eq (imm : I32) (a b c : Fin 8 → BitVec 32) :
    ∃ r, S8wordRust.core.core_arch.x86.avx512f._mm256_ternarylogic_epi32 imm a b c = .ok r ∧
      u32x8ToBV r = mm256_ternarylogic_epi32 (imm.bv.extractLsb' 0 8)
        (u32x8ToBV a) (u32x8ToBV b) (u32x8ToBV c) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u32x8, mm256_ternarylogic_epi32,
      getLane_ternarylogic (w := 32) (count := 8) rfl,
      getLane_u32x8, getLane_u32x8, getLane_u32x8, ← slhdsa_ternary_eq, ← slhdsa_ternary_mod256]

theorem s8table_mm256_broadcastsi128_eq (x : slhdsa.Intel.Xmm) :
    ∃ r, S8tableRust.core.core_arch.x86.avx2._mm256_broadcastsi128_si256 x = .ok r ∧
      u32x8ToBV r = mm256_broadcastsi128_si256 (intelRegToBV x) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 8) rfl (by decide)
  intro ⟨i, hi⟩
  rw [getLane_u32x8, mm256_broadcastsi128_si256]
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [getLane_append_lo _ _ 0 (by decide)]; simp [slhdsa.Intel.get, intelRegToBV]
  · rw [getLane_append_lo _ _ 1 (by decide)]; simp [slhdsa.Intel.get, intelRegToBV]
  · rw [getLane_append_lo _ _ 2 (by decide)]; simp [slhdsa.Intel.get, intelRegToBV]
  · rw [getLane_append_lo _ _ 3 (by decide)]; simp [slhdsa.Intel.get, intelRegToBV]
  · rw [getLane_append_hi _ _ 4 4 (by decide) (by decide)]; simp [slhdsa.Intel.get, intelRegToBV]
  · rw [getLane_append_hi _ _ 5 4 (by decide) (by decide)]; simp [slhdsa.Intel.get, intelRegToBV]
  · rw [getLane_append_hi _ _ 6 4 (by decide) (by decide)]; simp [slhdsa.Intel.get, intelRegToBV]
  · rw [getLane_append_hi _ _ 7 4 (by decide) (by decide)]; simp [slhdsa.Intel.get, intelRegToBV]

theorem s8table_mm256_i32gather_epi32_eq (scale : I32) (p : GatherRust.ReadPtr I32)
    (v : Fin 8 → BitVec 32)
    (hscale : scale.val ∈ ([1, 2, 4, 8] : List Int))
    (hbounds : ∀ j : Fin 8, 0 ≤ S8tableRust.core.core_arch.x86.address p scale v j ∧
      S8tableRust.core.core_arch.x86.address p scale v j + 4 ≤ (p.allocation.length : Int)) :
    ∃ r, S8tableRust.core.core_arch.x86.avx2._mm256_i32gather_epi32 scale p v = .ok r ∧
      mm256_i32gather_epi32 scale.val (u8Bytes p.allocation) p.offset (u32x8ToBV v) =
        some (u32x8ToBV r) := by
  refine ⟨fun j => DigestRust.core.core_arch.x86.little p.allocation
      (S8tableRust.core.core_arch.x86.address p scale v j).toNat,
    by simp [S8tableRust.core.core_arch.x86.avx2._mm256_i32gather_epi32, hscale, hbounds], ?_⟩
  have hsc : validGatherScale scale.val = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hscale
    rcases hscale with h | h | h | h <;> simp [validGatherScale, h]
  have haddr : ∀ j : Fin 8,
      gatherAddr32 p.offset scale.val (getLane (u32x8ToBV v) 32 j.val) =
        S8tableRust.core.core_arch.x86.address p scale v j := by
    intro j
    rw [getLane_u32x8]; rfl
  have hall : ((List.finRange 8).all fun j =>
      let addr := gatherAddr32 p.offset scale.val (getLane (u32x8ToBV v) 32 j.val)
      decide (0 ≤ addr ∧ addr + 4 ≤ ((u8Bytes p.allocation).length : Int))) = true := by
    rw [List.all_eq_true]
    intro j _
    simp only [haddr j, u8Bytes, List.length_map, decide_eq_true_eq]
    exact hbounds j
  simp only [mm256_i32gather_epi32, hsc, hall, Bool.and_self, ↓reduceIte, Option.some.injEq]
  apply bv_eq_of_getLane (w := 32) (count := 8) rfl (by decide)
  intro j
  rw [getLane_packLanes _ j.val j.isLt (by omega), haddr j, getLane_u32x8]
  simp only [readLe32, DigestRust.core.core_arch.x86.little, u8Bytes_getElem!]

/-! ## 6. Additional x86-64 Models (`_mm256_set_epi32`, SHA-NI `_mm_alignr_epi8`, `_mm256_shuffle_epi8`) -/

theorem avx2_mm256_set_epi32_eq (a7 a6 a5 a4 a3 a2 a1 a0 : I32) :
    ∃ r, _root_.core.core_arch.x86.avx._mm256_set_epi32 a7 a6 a5 a4 a3 a2 a1 a0 = .ok r ∧
      u32x8ToBV r = mm256_set_epi32 a7.bv a6.bv a5.bv a4.bv a3.bv a2.bv a1.bv a0.bv := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u32x8, mm256_set_epi32, getLane_ofU32x8]

theorem shani_mm_alignr_epi8_eq (imm : I32) (hi lo : slhdsa.Intel.Xmm) :
    ∃ r, _root_.core.core_arch.x86.ssse3._mm_alignr_epi8 imm hi lo = .ok r ∧
      intelRegToBV r = mm_alignr_epi8 imm.bv.toNat (intelRegToBV hi) (intelRegToBV lo) := by
  refine ⟨_, rfl, ?_⟩
  set n := imm.bv.toNat % 256
  let word : Nat → BitVec 32 := fun i =>
    if i < 4 then slhdsa.Intel.get lo i else if i < 8 then slhdsa.Intel.get hi (i - 4) else 0
  have hword_lane : ∀ wIdx, wIdx < 8 →
      word wIdx = getLane (intelRegToBV hi ++ intelRegToBV lo) 32 wIdx := by
    intro wIdx hw8
    have : wIdx = 0 ∨ wIdx = 1 ∨ wIdx = 2 ∨ wIdx = 3 ∨
           wIdx = 4 ∨ wIdx = 5 ∨ wIdx = 6 ∨ wIdx = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [getLane_append_lo _ _ 0 (by decide)]; simp [word, slhdsa.Intel.get, intelRegToBV]
    · rw [getLane_append_lo _ _ 1 (by decide)]; simp [word, slhdsa.Intel.get, intelRegToBV]
    · rw [getLane_append_lo _ _ 2 (by decide)]; simp [word, slhdsa.Intel.get, intelRegToBV]
    · rw [getLane_append_lo _ _ 3 (by decide)]; simp [word, slhdsa.Intel.get, intelRegToBV]
    · rw [getLane_append_hi _ _ 4 4 (by decide) (by decide)]; simp [word, slhdsa.Intel.get, intelRegToBV]
    · rw [getLane_append_hi _ _ 5 4 (by decide) (by decide)]; simp [word, slhdsa.Intel.get, intelRegToBV]
    · rw [getLane_append_hi _ _ 6 4 (by decide) (by decide)]; simp [word, slhdsa.Intel.get, intelRegToBV]
    · rw [getLane_append_hi _ _ 7 4 (by decide) (by decide)]; simp [word, slhdsa.Intel.get, intelRegToBV]
  have hword_bit : ∀ (wIdx b : Nat), b < 32 →
      (word wIdx).getLsbD b =
        (if wIdx < 8 then (intelRegToBV hi ++ intelRegToBV lo).getLsbD (32 * wIdx + b) else false) := by
    intro wIdx b hb
    by_cases hw8 : wIdx < 8
    · simp only [hw8, ↓reduceIte]
      rw [hword_lane wIdx hw8]
      simp [getLane, hb, Nat.mul_comm]
    · simp only [hw8, ↓reduceIte]
      simp [word, show ¬ (wIdx < 4) by omega, hw8]
  apply bv_eq_of_getLane (w := 32) (count := 4) rfl (by decide)
  intro ⟨k, hk⟩
  have hlaneL : getLane (intelRegToBV ⟨(word (0 + n / 4) >>> (8 * (n % 4))) ||| (word (0 + n / 4 + 1) <<< (32 - 8 * (n % 4))),
      (word (1 + n / 4) >>> (8 * (n % 4))) ||| (word (1 + n / 4 + 1) <<< (32 - 8 * (n % 4))),
      (word (2 + n / 4) >>> (8 * (n % 4))) ||| (word (2 + n / 4 + 1) <<< (32 - 8 * (n % 4))),
      (word (3 + n / 4) >>> (8 * (n % 4))) ||| (word (3 + n / 4 + 1) <<< (32 - 8 * (n % 4)))⟩) 32 k =
      (word (k + n / 4) >>> (8 * (n % 4))) ||| (word (k + n / 4 + 1) <<< (32 - 8 * (n % 4))) := by
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [intelRegToBV]
  change getLane (intelRegToBV _) 32 k = _
  rw [hlaneL]
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
             mm_alignr_epi8, getLane, BitVec.getLsbD_extractLsb']
  change ((word (k + n / 4)).getLsbD (8 * (n % 4) + j) ||
    (decide (j < 32) && !decide (j < 32 - 8 * (n % 4)) &&
      (word (k + n / 4 + 1)).getLsbD (j - (32 - 8 * (n % 4))))) =
    (decide (j < 32) && (if n ≥ 32 then 0#128 else ((intelRegToBV hi ++ intelRegToBV lo) >>> (n * 8)).extractLsb' 0 128).getLsbD (k * 32 + j))
  by_cases hn32 : n ≥ 32
  · simp only [hn32, ↓reduceIte, BitVec.getLsbD_zero, Bool.and_false]
    have hw1 : ¬ (k + n / 4 < 8) := by omega
    have hw2 : ¬ (k + n / 4 + 1 < 8) := by omega
    have h1 : (word (k + n / 4)).getLsbD (8 * (n % 4) + j) = false := by
      simp [word, show ¬ (k + n / 4 < 4) by omega, hw1]
    have h2 : (word (k + n / 4 + 1)).getLsbD (j - (32 - 8 * (n % 4))) = false := by
      simp [word, show ¬ (k + n / 4 + 1 < 4) by omega, hw2]
    simp [h1, h2]
  · simp only [hn32, ↓reduceIte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight]
    have hklt : k * 32 + j < 128 := by omega
    simp only [hj, hklt, decide_true, Bool.true_and]
    by_cases hsplit : j < 32 - 8 * (n % 4)
    · have hsum : 8 * (n % 4) + j < 32 := by omega
      have hpos : 32 * (k + n / 4) + (8 * (n % 4) + j) = n * 8 + (k * 32 + j) := by omega
      simp only [hsplit, decide_true, Bool.not_true, Bool.false_and, Bool.or_false]
      rw [hword_bit (k + n / 4) (8 * (n % 4) + j) hsum, hpos]
      by_cases hw8 : k + n / 4 < 8
      · simp [hw8]
      · have hge256 : 256 ≤ n * 8 + (k * 32 + j) := by omega
        simp [hw8, BitVec.getLsbD_of_ge _ _ hge256]
    · have hge32 : 32 ≤ 8 * (n % 4) + j := by omega
      have hsub : j - (32 - 8 * (n % 4)) < 32 := by omega
      have hpos : 32 * (k + n / 4 + 1) + (j - (32 - 8 * (n % 4))) = n * 8 + (k * 32 + j) := by omega
      simp only [hsplit, decide_false, Bool.not_false, Bool.true_and,
                 BitVec.getLsbD_of_ge _ _ hge32, Bool.false_or]
      rw [hword_bit (k + n / 4 + 1) (j - (32 - 8 * (n % 4))) hsub, hpos]
      by_cases hw8 : k + n / 4 + 1 < 8
      · simp [hw8]
      · have hge256 : 256 ≤ n * 8 + (k * 32 + j) := by omega
        simp [hw8, BitVec.getLsbD_of_ge _ _ hge256]

private theorem getLane8_u32x8 (x : Fin 8 → BitVec 32) (i : Nat) (hi : i < 32) :
    getLane (u32x8ToBV x) 8 i = S8tableRust.core.core_arch.x86.byteAt x i := by
  have hdiv : i / 4 < 8 := by omega
  have hmod : i % 4 < 4 := Nat.mod_lt i (by decide)
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have hbit : 8 * (i % 4) + b < 32 := by omega
  have hpos : i * 8 + b = (i / 4) * 32 + (8 * (i % 4) + b) := by omega
  have hlane := congrArg (fun v => v.getLsbD (8 * (i % 4) + b)) (getLane_u32x8 x ⟨i / 4, hdiv⟩)
  simp only [getLane, BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and] at hlane
  simp only [getLane, S8tableRust.core.core_arch.x86.byteAt, BitVec.getLsbD_extractLsb',
             hb, decide_true, Bool.true_and, Nat.mod_eq_of_lt hdiv]
  rw [hpos, hlane]

private theorem getLane8_pack4 (b3 b2 b1 b0 : BitVec 8) (r : Nat) (hr : r < 4) :
    (b3 ++ b2 ++ b1 ++ b0).extractLsb' (8 * r) 8 = [b0, b1, b2, b3][r]! := by
  have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  · change getLane (b3 ++ b2 ++ b1 ++ b0) 8 0 = _
    rw [getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · change getLane (b3 ++ b2 ++ b1 ++ b0) 8 1 = _
    rw [getLane_append_hi _ _ 1 1 (by decide) (by decide), getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · change getLane (b3 ++ b2 ++ b1 ++ b0) 8 2 = _
    rw [getLane_append_hi _ _ 2 1 (by decide) (by decide), getLane_append_hi _ _ 1 1 (by decide) (by decide),
        getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
  · change getLane (b3 ++ b2 ++ b1 ++ b0) 8 3 = _
    rw [getLane_append_hi _ _ 3 1 (by decide) (by decide), getLane_append_hi _ _ 2 1 (by decide) (by decide),
        getLane_append_hi _ _ 1 1 (by decide) (by decide), getLane_self]; rfl

theorem s8table_mm256_shuffle_epi8_eq (a ctrl : Fin 8 → BitVec 32) :
    ∃ r, S8tableRust.core.core_arch.x86.avx2._mm256_shuffle_epi8 a ctrl = .ok r ∧
      u32x8ToBV r = mm256_shuffle_epi8 (u32x8ToBV a) (u32x8ToBV ctrl) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 8) (count := 32) rfl (by decide)
  intro ⟨i, hi⟩
  have hq : i / 4 < 8 := by omega
  have hr : i % 4 < 4 := Nat.mod_lt i (by decide)
  rw [getLane8_u32x8 _ i hi]
  unfold S8tableRust.core.core_arch.x86.byteAt
  simp only [Nat.mod_eq_of_lt hq]
  have hbyte :
      ∀ (f : Nat → BitVec 8),
        (f (4 * (i / 4) + 3) ++ f (4 * (i / 4) + 2) ++ f (4 * (i / 4) + 1) ++ f (4 * (i / 4))).extractLsb'
          (8 * (i % 4)) 8 = f i := by
    intro f
    rw [getLane8_pack4 _ _ _ _ (i % 4) hr]
    have hcases : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · rw [h0]; change f (4 * (i / 4)) = f i; congr 1; omega
    · rw [h1]; change f (4 * (i / 4) + 1) = f i; congr 1; omega
    · rw [h2]; change f (4 * (i / 4) + 2) = f i; congr 1; omega
    · rw [h3]; change f (4 * (i / 4) + 3) = f i; congr 1; omega
  let byte : Nat → BitVec 8 := fun k =>
    let sel := S8tableRust.core.core_arch.x86.byteAt ctrl k
    if sel.getLsbD 7 then 0#8
    else S8tableRust.core.core_arch.x86.byteAt a (16 * (k / 16) + sel.toNat % 16)
  change (byte (4 * (i / 4) + 3) ++ byte (4 * (i / 4) + 2) ++ byte (4 * (i / 4) + 1) ++ byte (4 * (i / 4))).extractLsb'
      (8 * (i % 4)) 8 = _
  rw [hbyte byte]
  dsimp only [byte]
  unfold mm256_shuffle_epi8
  by_cases h16 : i < 16
  · rw [getLane_append_lo _ _ i (by omega), pshufb128, getLane_packLanes _ i h16 (by omega)]
    have hgl : ∀ (v : BitVec 256) (k : Nat), k < 16 → getLane (getLane v 128 0) 8 k = getLane v 8 k := by
      intro v k hk; apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [getLane, hb, show k * 8 + b < 128 by omega]
    dsimp only
    rw [hgl _ i h16, getLane8_u32x8 ctrl i hi]
    split
    · rfl
    · next hsel =>
      have hm : (S8tableRust.core.core_arch.x86.byteAt ctrl i).toNat % 16 < 16 := Nat.mod_lt _ (by decide)
      rw [hgl _ _ hm, getLane8_u32x8 a _ (by omega)]
      have hdiv0 : i / 16 = 0 := Nat.div_eq_of_lt h16
      simp [hdiv0]
  · rw [getLane_append_hi _ _ i 16 (by decide) (by omega), pshufb128,
        getLane_packLanes _ (i - 16) (by omega) (by omega)]
    have hgl : ∀ (v : BitVec 256) (k : Nat), k < 16 → getLane (getLane v 128 1) 8 k = getLane v 8 (16 + k) := by
      intro v k hk; apply BitVec.eq_of_getLsbD_eq; intro b hb
      simp [getLane, hb, show k * 8 + b < 128 by omega, show 128 + (k * 8 + b) = (16 + k) * 8 + b by omega]
    dsimp only
    rw [hgl _ (i - 16) (by omega), show 16 + (i - 16) = i by omega, getLane8_u32x8 ctrl i hi]
    split
    · rfl
    · next hsel =>
      have hm : (S8tableRust.core.core_arch.x86.byteAt ctrl i).toNat % 16 < 16 := Nat.mod_lt _ (by decide)
      rw [hgl _ _ hm, getLane8_u32x8 a _ (by omega)]
      have hdiv1 : i / 16 = 1 := by omega
      simp [hdiv1]

end CoreArchBridge.X86Sha
