module
public import CoreArchBridge.Helpers
public import CoreArchBridge.X86Sha
public import Kavx.FunsExternal
public import Kdiag.FunsExternal
public import Kgridbulk.FunsExternal
public import Gather512.FunsExternal
public import Digest256.FunsExternal
public import Leaf256.FunsExternal
public import Store256.FunsExternal
public import Chainwide.FunsExternal
public import Chainvectors.FunsExternal
public import Wots.FunsExternal
public import Streamvector.FunsExternal
public import S512driver.FunsExternal

@[expose] public section

/-! # Machine-Checked Equivalence: x86-64 AVX-512 External Models ↔ `CoreArch`

Pure kernel-checked proofs (standard Lean axioms only)
verifying EVERY AVX-512 Keccak, gather, digest, leaf, store, chain, WOTS, and
stream `*FunsExternal.lean` model (`Kavx`, `Kdiag`, `Kgridbulk`, `Gather512`,
`Digest256`, `Leaf256`, `Store256`, `Chainwide`, `Chainvectors`, `Wots`,
`Streamvector`, `S512driver`) against the hardware-cosimulated `Aeneas.Std.CoreArch.Raw.X86`
and `Aeneas.Std.CoreArch.Raw.Memory`.
-/

namespace CoreArchBridge.X86Avx512

open Aeneas.Std
open Aeneas.Std.CoreArch.Raw
open Aeneas.Std.CoreArch.Raw.X86
open Aeneas.Std.CoreArch.Raw.Memory
open CoreArchBridge.X86Sha

/-! ## 1. `Kavx` & `Kdiag` (AVX-512 Keccak) ↔ `CoreArch.Raw.X86` -/

theorem kavx_mm512_set1_epi64_eq (x : I64) :
    ∃ r, KavxRust.core.core_arch.x86.avx512f._mm512_set1_epi64 x = .ok r ∧
      u64x8ToBV r = mm512_set1_epi64 x.bv := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 64) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u64x8, mm512_set1_epi64, getLane_packLanes _ i.val i.isLt (by omega)]

theorem kavx_mm512_xor_si512_eq (a b : Fin 8 → BitVec 64) :
    ∃ r, KavxRust.core.core_arch.x86.avx512f._mm512_xor_si512 a b = .ok r ∧
      u64x8ToBV r = mm512_xor_si512 (u64x8ToBV a) (u64x8ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 64) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u64x8, mm512_xor_si512, getLane_xor, getLane_u64x8, getLane_u64x8]

theorem kavx_mm512_rol_epi64_eq (imm : I32) (a : Fin 8 → BitVec 64) :
    ∃ r, KavxRust.core.core_arch.x86.avx512f._mm512_rol_epi64 imm a = .ok r ∧
      u64x8ToBV r = mm512_rol_epi64 imm.bv.toNat (u64x8ToBV a) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 64) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u64x8, mm512_rol_epi64, getLane_packLanes _ i.val i.isLt (by omega),
      getLane_u64x8, rotl64]

theorem kavx_mm512_ternarylogic_epi64_eq (imm : I32) (a b c : Fin 8 → BitVec 64) :
    ∃ r, KavxRust.core.core_arch.x86.avx512f._mm512_ternarylogic_epi64 imm a b c = .ok r ∧
      u64x8ToBV r = mm512_ternarylogic_epi64 (imm.bv.extractLsb' 0 8)
        (u64x8ToBV a) (u64x8ToBV b) (u64x8ToBV c) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 64) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u64x8, mm512_ternarylogic_epi64,
      getLane_ternarylogic (w := 64) (count := 8) rfl,
      getLane_u64x8, getLane_u64x8, getLane_u64x8, ← slhdsa_ternary_eq, ← slhdsa_ternary_mod256]

theorem kdiag_mm512_rolv_epi64_eq (a shifts : Fin 8 → BitVec 64) :
    ∃ r, KdiagRust.core.core_arch.x86.avx512f._mm512_rolv_epi64 a shifts = .ok r ∧
      u64x8ToBV r = mm512_rolv_epi64 (u64x8ToBV a) (u64x8ToBV shifts) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 64) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u64x8, mm512_rolv_epi64, getLane_packLanes _ i.val i.isLt (by omega),
      getLane_u64x8, getLane_u64x8, rotl64]
  simp

theorem kdiag_mm512_permutexvar_epi64_eq (idx a : Fin 8 → BitVec 64) :
    ∃ r, KdiagRust.core.core_arch.x86.avx512f._mm512_permutexvar_epi64 idx a = .ok r ∧
      u64x8ToBV r = mm512_permutexvar_epi64 (u64x8ToBV idx) (u64x8ToBV a) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 64) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u64x8, mm512_permutexvar_epi64, getLane_packLanes _ i.val i.isLt (by omega),
      getLane_u64x8]
  exact (getLane_u64x8 a ⟨(idx i).toNat % 8, Nat.mod_lt _ (by decide)⟩).symm

theorem kdiag_mm512_mask_blend_epi64_eq (mask : U8) (a b : Fin 8 → BitVec 64) :
    ∃ r, KdiagRust.core.core_arch.x86.avx512f._mm512_mask_blend_epi64 mask a b = .ok r ∧
      u64x8ToBV r = mm512_mask_blend_epi64 mask.bv (u64x8ToBV a) (u64x8ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 64) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u64x8, mm512_mask_blend_epi64, getLane_packLanes _ i.val i.isLt (by omega),
      getLane_u64x8, getLane_u64x8]

theorem kdiag_mm512_mask_xor_epi64_eq (src : Fin 8 → BitVec 64) (mask : U8)
    (a b : Fin 8 → BitVec 64) :
    ∃ r, KdiagRust.core.core_arch.x86.avx512f._mm512_mask_xor_epi64 src mask a b = .ok r ∧
      u64x8ToBV r = mm512_mask_xor_epi64 (u64x8ToBV src) mask.bv (u64x8ToBV a) (u64x8ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 64) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u64x8, mm512_mask_xor_epi64, getLane_packLanes _ i.val i.isLt (by omega),
      getLane_u64x8, getLane_u64x8, getLane_u64x8]

/-! ## 2. `Kgridbulk` (AVX-512 Masked Load & Masked Row Store) ↔ `CoreArch.Raw.Memory` -/

theorem kgridbulk_mm512_maskz_loadu_epi64_eq (mask : U8) (p : ChainWideRust.ConstRawPtr I64)
    (hbounds : ∀ j : Fin 8, mask.bv.getLsbD j.val = true →
      p.offset + 8 * j.val + 8 ≤ p.allocation.length) :
    ∃ r, KgridbulkRust.core.core_arch.x86.avx512f._mm512_maskz_loadu_epi64 mask p = .ok r ∧
      mm512_maskz_loadu_epi64 mask.bv (u8Bytes p.allocation) p.offset = some (u64x8ToBV r) := by
  refine ⟨fun j => if mask.bv.getLsbD j.val then
      GatherRust.core.core_arch.x86.littleWord p.allocation (p.offset + 8 * j.val) else 0,
    by unfold KgridbulkRust.core.core_arch.x86.avx512f._mm512_maskz_loadu_epi64
       simp only [ite_eq_left_iff]; intro h; exact absurd hbounds h, ?_⟩
  have hall : ((List.finRange 8).all fun j =>
      !mask.bv.getLsbD j.val || decide (p.offset + 8 * j.val + 8 ≤ (u8Bytes p.allocation).length)) = true := by
    rw [List.all_eq_true]
    intro j _
    cases hm : mask.bv.getLsbD j.val
    · rfl
    · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq, u8Bytes, List.length_map]
      exact hbounds j hm
  simp only [mm512_maskz_loadu_epi64, hall, ↓reduceIte, Option.some.injEq]
  apply bv_eq_of_getLane (w := 64) (count := 8) rfl (by decide)
  intro j
  rw [getLane_packLanes _ j.val j.isLt (by omega), getLane_u64x8]
  cases mask.bv.getLsbD j.val
  · rfl
  · simp only [↓reduceIte, readLe64, GatherRust.core.core_arch.x86.littleWord, u8Bytes_getElem!]

/-- `shake256.stream_x86.write_row` matches `_mm512_mask_storeu_epi64` with mask `0x1f`
over the 25-word Keccak state serialized in little-endian bytes. -/
theorem kgridbulk_write_row_eq (s : Array U64 25#usize) (y : Usize) (row : Fin 8 → BitVec 64)
    (hy : y.val < 5) :
    ∃ out, KgridbulkRust.shake256.stream_x86.write_row s y row = .ok out ∧
      let stateBytes (st : Array U64 25#usize) : List (BitVec 8) :=
        List.ofFn (n := 200) fun idx =>
          (st.val[idx.val / 8]!).bv.extractLsb' (8 * (idx.val % 8)) 8
      mm512_mask_storeu_epi64 0x1f#8 (stateBytes s) (40 * y.val) (u64x8ToBV row) =
        some (stateBytes out) := by
  let out : Array U64 25#usize :=
    Array.make 25#usize (List.ofFn (n := 25) fun i =>
      if i.val / 5 = y.val then ⟨row ⟨i.val % 5, by omega⟩⟩ else s.val[i.val]!)
  have hwr : KgridbulkRust.shake256.stream_x86.write_row s y row = .ok out := by
    simp only [KgridbulkRust.shake256.stream_x86.write_row, hy, ↓reduceIte, out]
  refine ⟨out, hwr, ?_⟩
  dsimp only
  have hout_get : ∀ k < 25,
      out.val[k]! = if k / 5 = y.val then ⟨row ⟨k % 5, by omega⟩⟩ else s.val[k]! := by
    intro k hk
    have hval : out.val = List.ofFn (n := 25) fun i =>
        if i.val / 5 = y.val then ⟨row ⟨i.val % 5, by omega⟩⟩ else s.val[i.val]! := by
      simp [out]
    rw [hval, List.getElem!_eq_getElem?_getD, List.getElem?_ofFn]
    simp only [hk, ↓reduceDIte, Option.getD_some]
  have hall : ((List.finRange 8).all fun j =>
      !(0x1f#8).getLsbD j.val || decide (40 * y.val + 8 * j.val + 8 ≤
        (List.ofFn (n := 200) fun idx =>
          (s.val[idx.val / 8]!).bv.extractLsb' (8 * (idx.val % 8)) 8).length)) = true := by
    rw [List.all_eq_true]
    intro ⟨j, hj⟩ _
    simp only [List.length_ofFn]
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have : 40 * y.val + 8 * 0 + 8 ≤ 200 := by omega
      simp [this]
    · have : 40 * y.val + 8 * 1 + 8 ≤ 200 := by omega
      simp [this]
    · have : 40 * y.val + 8 * 2 + 8 ≤ 200 := by omega
      simp [this]
    · have : 40 * y.val + 8 * 3 + 8 ≤ 200 := by omega
      simp [this]
    · have : 40 * y.val + 8 * 4 + 8 ≤ 200 := by omega
      simp [this]
    · rfl
    · rfl
    · rfl
  simp only [mm512_mask_storeu_epi64, hall, ↓reduceIte, Option.some.injEq]
  apply List.ext_getElem
  · rw [List.length_ofFn, List.length_ofFn, List.length_ofFn]
  · intro idx h1 h2
    have hidx : idx < 200 := by rwa [List.length_ofFn] at h2
    have hdiv : idx / 8 < 25 := by omega
    simp only [List.getElem_ofFn, hout_get (idx / 8) hdiv]
    have hsb_get : (List.ofFn (n := 200) fun idx : Fin 200 =>
        (s.val[idx.val / 8]!).bv.extractLsb' (8 * (idx.val % 8)) 8)[idx]! =
        (s.val[idx / 8]!).bv.extractLsb' (8 * (idx % 8)) 8 := by
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_ofFn]
      simp only [hidx, ↓reduceDIte, Option.getD_some]
    by_cases hwin : 40 * y.val ≤ idx ∧ idx < 40 * y.val + 64
    · simp only [hwin, and_self, ↓reduceIte]
      by_cases h5 : (idx - 40 * y.val) / 8 < 5
      · have hm : (0x1f#8).getLsbD ((idx - 40 * y.val) / 8) = true := by
          have : (idx - 40 * y.val) / 8 = 0 ∨ (idx - 40 * y.val) / 8 = 1 ∨
                 (idx - 40 * y.val) / 8 = 2 ∨ (idx - 40 * y.val) / 8 = 3 ∨
                 (idx - 40 * y.val) / 8 = 4 := by omega
          rcases this with h | h | h | h | h <;> rw [h] <;> rfl
        have hrowIn : idx / 8 / 5 = y.val := by omega
        have hlaneEq : (idx - 40 * y.val) / 8 = idx / 8 % 5 := by omega
        have hbyteEq : (idx - 40 * y.val) % 8 = idx % 8 := by omega
        simp only [hm, ↓reduceIte, hrowIn]
        rw [getLane_u64x8 row ⟨(idx - 40 * y.val) / 8, by omega⟩]
        simp only [hbyteEq, hlaneEq]
      · have hm : (0x1f#8).getLsbD ((idx - 40 * y.val) / 8) = false := by
          have : (idx - 40 * y.val) / 8 = 5 ∨ (idx - 40 * y.val) / 8 = 6 ∨
                 (idx - 40 * y.val) / 8 = 7 := by omega
          rcases this with h | h | h <;> rw [h] <;> rfl
        have hrowOut : ¬ (idx / 8 / 5 = y.val) := by omega
        simp only [hm, Bool.false_eq_true, ↓reduceIte, hrowOut, hsb_get]
    · have hrowOut : ¬ (idx / 8 / 5 = y.val) := by omega
      simp only [hwin, ↓reduceIte, hrowOut, hsb_get]

/-! ## 3. `Gather512`, `Digest256`, `Leaf256`, `Store256` ↔ `CoreArch` -/

theorem gather512_mm256_mullo_epi32_eq (a b : Fin 8 → BitVec 32) :
    ∃ r, GatherRust.core.core_arch.x86.avx2._mm256_mullo_epi32 a b = .ok r ∧
      u32x8ToBV r = mm256_mullo_epi32 (u32x8ToBV a) (u32x8ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 8) rfl (by decide)
  intro i
  rw [getLane_u32x8, mm256_mullo_epi32, getLane_packLanes _ i.val i.isLt (by omega),
      getLane_u32x8, getLane_u32x8]

theorem gather512_mm512_setzero_si512_eq :
    ∃ r, GatherRust.core.core_arch.x86.avx512f._mm512_setzero_si512 = .ok r ∧
      u32x16ToBV r = mm512_setzero_si512 := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
  intro i
  rw [getLane_u32x16, mm512_setzero_si512, getLane_zero_ofNat]

theorem gather512_mm512_broadcast_i32x4_eq (x : slhdsa.Intel.Xmm) :
    ∃ r, GatherRust.core.core_arch.x86.avx512f._mm512_broadcast_i32x4 x = .ok r ∧
      u32x16ToBV r = mm512_broadcast_i32x4 (intelRegToBV x) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
  intro ⟨i, hi⟩
  rw [getLane_u32x16, mm512_broadcast_i32x4]
  have h128 : ∀ (a : BitVec 128) (k : Nat), k < 16 →
      getLane ((a ++ a) ++ (a ++ a)) 32 k = getLane a 32 (k % 4) := by
    intro a k hk
    by_cases h8 : k < 8
    · rw [getLane_append_lo _ _ k (by omega)]
      by_cases h4 : k < 4
      · rw [getLane_append_lo _ _ k (by omega), Nat.mod_eq_of_lt h4]
      · rw [getLane_append_hi _ _ k 4 (by decide) (by omega)]
        congr 1; omega
    · rw [getLane_append_hi _ _ k 8 (by decide) (by omega)]
      by_cases h12 : k < 12
      · rw [getLane_append_lo _ _ (k - 8) (by omega)]
        congr 1; omega
      · rw [getLane_append_hi _ _ (k - 8) 4 (by decide) (by omega)]
        congr 1; omega
  rw [h128 _ i hi]
  have : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
  rcases this with h | h | h | h <;>
    simp [slhdsa.Intel.get, intelRegToBV, h]

theorem gather512_mm512_mask_i32gather_epi64_eq (scale : I32) (src : Fin 16 → BitVec 32)
    (mask : U8) (v : Fin 8 → BitVec 32) (p : GatherRust.ReadPtr I64)
    (hscale : scale.val ∈ ([1, 2, 4, 8] : List Int))
    (hbounds : ∀ j : Fin 8, mask.bv.getLsbD j.val = true →
      0 ≤ GatherRust.core.core_arch.x86.address p scale v j ∧
      GatherRust.core.core_arch.x86.address p scale v j + 8 ≤ (p.allocation.length : Int)) :
    ∃ r, GatherRust.core.core_arch.x86.avx512f._mm512_mask_i32gather_epi64 scale src mask v p = .ok r ∧
      mm512_mask_i32gather_epi64 scale.val (u32x16ToBV src) mask.bv (u32x8ToBV v)
        (u8Bytes p.allocation) p.offset = some (u32x16ToBV r) := by
  refine ⟨slhdsa.X86.ofWords64 fun j =>
      if mask.bv.getLsbD j.val then
        GatherRust.core.core_arch.x86.littleWord p.allocation
          (GatherRust.core.core_arch.x86.address p scale v j).toNat
      else slhdsa.X86.word64 src j,
    by unfold GatherRust.core.core_arch.x86.avx512f._mm512_mask_i32gather_epi64
       simp only [ite_eq_left_iff]; intro h; exact absurd ⟨hscale, hbounds⟩ h, ?_⟩
  have hsc : validGatherScale scale.val = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hscale
    rcases hscale with h | h | h | h <;> simp [validGatherScale, h]
  have haddr : ∀ j : Fin 8,
      gatherAddr32 p.offset scale.val (getLane (u32x8ToBV v) 32 j.val) =
        GatherRust.core.core_arch.x86.address p scale v j := by
    intro j; rw [getLane_u32x8]; rfl
  have hall : ((List.finRange 8).all fun j =>
      !mask.bv.getLsbD j.val ||
      let addr := gatherAddr32 p.offset scale.val (getLane (u32x8ToBV v) 32 j.val)
      decide (0 ≤ addr ∧ addr + 8 ≤ ((u8Bytes p.allocation).length : Int))) = true := by
    rw [List.all_eq_true]
    intro j _
    cases hm : mask.bv.getLsbD j.val
    · rfl
    · simp only [Bool.not_true, Bool.false_or, haddr j, u8Bytes, List.length_map, decide_eq_true_eq]
      exact hbounds j hm
  simp only [mm512_mask_i32gather_epi64, hsc, hall, Bool.and_self, ↓reduceIte, Option.some.injEq]
  rw [ofWords64_toBV]
  apply bv_eq_of_getLane (w := 64) (count := 8) rfl (by decide)
  intro j
  rw [getLane_packLanes _ j.val j.isLt (by omega), getLane_u64x8, haddr j, word64_of_u32x16]
  cases mask.bv.getLsbD j.val
  · rfl
  · simp only [↓reduceIte, readLe64, GatherRust.core.core_arch.x86.littleWord, u8Bytes_getElem!]

theorem digest256_mm512_mullo_epi32_eq (a b : Fin 16 → BitVec 32) :
    ∃ r, DigestRust.core.core_arch.x86.avx512f._mm512_mullo_epi32 a b = .ok r ∧
      u32x16ToBV r = mm512_mullo_epi32 (u32x16ToBV a) (u32x16ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
  intro i
  rw [getLane_u32x16, mm512_mullo_epi32, getLane_packLanes _ i.val i.isLt (by omega),
      getLane_u32x16, getLane_u32x16]

theorem digest256_mm512_mask_i32gather_epi32_eq (scale : I32) (src : Fin 16 → BitVec 32)
    (mask : U16) (v : Fin 16 → BitVec 32) (p : GatherRust.ReadPtr I32)
    (hscale : scale.val ∈ ([1, 2, 4, 8] : List Int))
    (hbounds : ∀ j : Fin 16, mask.bv.getLsbD j.val = true →
      0 ≤ DigestRust.core.core_arch.x86.address p scale v j ∧
      DigestRust.core.core_arch.x86.address p scale v j + 4 ≤ (p.allocation.length : Int)) :
    ∃ r, DigestRust.core.core_arch.x86.avx512f._mm512_mask_i32gather_epi32 scale src mask v p = .ok r ∧
      mm512_mask_i32gather_epi32 scale.val (u32x16ToBV src) mask.bv (u32x16ToBV v)
        (u8Bytes p.allocation) p.offset = some (u32x16ToBV r) := by
  refine ⟨fun j =>
      if mask.bv.getLsbD j.val then
        DigestRust.core.core_arch.x86.little p.allocation
          (DigestRust.core.core_arch.x86.address p scale v j).toNat
      else src j,
    by unfold DigestRust.core.core_arch.x86.avx512f._mm512_mask_i32gather_epi32
       simp only [ite_eq_left_iff]; intro h; exact absurd ⟨hscale, hbounds⟩ h, ?_⟩
  have hsc : validGatherScale scale.val = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hscale
    rcases hscale with h | h | h | h <;> simp [validGatherScale, h]
  have haddr : ∀ j : Fin 16,
      gatherAddr32 p.offset scale.val (getLane (u32x16ToBV v) 32 j.val) =
        DigestRust.core.core_arch.x86.address p scale v j := by
    intro j; rw [getLane_u32x16]; rfl
  have hall : ((List.finRange 16).all fun j =>
      !mask.bv.getLsbD j.val ||
      let addr := gatherAddr32 p.offset scale.val (getLane (u32x16ToBV v) 32 j.val)
      decide (0 ≤ addr ∧ addr + 4 ≤ ((u8Bytes p.allocation).length : Int))) = true := by
    rw [List.all_eq_true]
    intro j _
    cases hm : mask.bv.getLsbD j.val
    · rfl
    · simp only [Bool.not_true, Bool.false_or, haddr j, u8Bytes, List.length_map, decide_eq_true_eq]
      exact hbounds j hm
  simp only [mm512_mask_i32gather_epi32, hsc, hall, Bool.and_self, ↓reduceIte, Option.some.injEq]
  apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
  intro j
  rw [getLane_packLanes _ j.val j.isLt (by omega), haddr j, getLane_u32x16, getLane_u32x16]
  cases mask.bv.getLsbD j.val
  · rfl
  · simp only [↓reduceIte, readLe32, DigestRust.core.core_arch.x86.little, u8Bytes_getElem!]

theorem leaf256_mm512_slli_epi32_eq (imm : U32) (a : Fin 16 → BitVec 32)
    (h256 : imm.bv.toNat < 256) :
    ∃ r, LeafRust.core.core_arch.x86.avx512f._mm512_slli_epi32 imm a = .ok r ∧
      u32x16ToBV r = mm512_slli_epi32 imm.bv.toNat (u32x16ToBV a) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
  intro i
  rw [getLane_u32x16, mm512_slli_epi32, Nat.mod_eq_of_lt h256]
  by_cases h32 : imm.bv.toNat ≥ 32
  · simp only [h32, ↓reduceIte, getLane_zero_ofNat]
    apply BitVec.eq_of_getLsbD_eq; intro j hj
    have hval : imm.val = imm.bv.toNat := rfl
    simp [hj]; omega
  · simp only [h32, ↓reduceIte]
    rw [getLane_packLanes _ i.val i.isLt (by omega), getLane_u32x16]

theorem leaf256_mm512_and_si512_eq (a b : Fin 16 → BitVec 32) :
    ∃ r, LeafRust.core.core_arch.x86.avx512f._mm512_and_si512 a b = .ok r ∧
      u32x16ToBV r = mm512_and_si512 (u32x16ToBV a) (u32x16ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
  intro i
  rw [getLane_u32x16, mm512_and_si512, getLane_and, getLane_u32x16, getLane_u32x16]

theorem leaf256_mm512_or_si512_eq (a b : Fin 16 → BitVec 32) :
    ∃ r, LeafRust.core.core_arch.x86.avx512f._mm512_or_si512 a b = .ok r ∧
      u32x16ToBV r = mm512_or_si512 (u32x16ToBV a) (u32x16ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
  intro i
  rw [getLane_u32x16, mm512_or_si512, getLane_or, getLane_u32x16, getLane_u32x16]

theorem leaf256_mm512_xor_si512_eq (a b : Fin 16 → BitVec 32) :
    ∃ r, LeafRust.core.core_arch.x86.avx512f._mm512_xor_si512 a b = .ok r ∧
      u32x16ToBV r = mm512_xor_si512 (u32x16ToBV a) (u32x16ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
  intro i
  rw [getLane_u32x16, mm512_xor_si512, getLane_xor, getLane_u32x16, getLane_u32x16]

private theorem getLane32_of_getLane128 (x : BitVec 512) (l k : Nat) (hk : k < 4) :
    getLane (getLane x 128 l) 32 k = getLane x 32 (4 * l + k) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have h1 : k * 32 + j < 128 := by omega
  have h2 : l * 128 + (k * 32 + j) = (4 * l + k) * 32 + j := by omega
  simp [getLane, hj, h1, h2]

private theorem getLane32_packLanes128 (f : Nat → BitVec 128) (i : Fin 16) :
    getLane (packLanes 512 128 4 f) 32 i.val = getLane (f (i.val / 4)) 32 (i.val % 4) := by
  have h1 := getLane32_of_getLane128 (packLanes 512 128 4 f) (i.val / 4) (i.val % 4) (Nat.mod_lt _ (by decide))
  have heq : 4 * (i.val / 4) + i.val % 4 = i.val := by omega
  rw [heq, getLane_packLanes _ (i.val / 4) (by omega) (by omega)] at h1
  exact h1.symm

private theorem getLane_u32x16_nat (f : Fin 16 → BitVec 32) (k : Nat) (hk : k < 16) :
    getLane (u32x16ToBV f) 32 k = f ⟨k, hk⟩ := getLane_u32x16 f ⟨k, hk⟩

private theorem getLane64_u32x16_nat (f : Fin 16 → BitVec 32) (k : Nat) (hk : k < 8) :
    getLane (u32x16ToBV f) 64 k = f ⟨2 * k + 1, by omega⟩ ++ f ⟨2 * k, by omega⟩ :=
  (word64_of_u32x16 f ⟨k, hk⟩).symm

theorem store256_mm512_unpacklo_epi32_eq (a b : Fin 16 → BitVec 32) :
    ∃ r, StoreRust.core.core_arch.x86.avx512f._mm512_unpacklo_epi32 a b = .ok r ∧
      u32x16ToBV r = mm512_unpacklo_epi32 (u32x16ToBV a) (u32x16ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
  intro i
  rw [getLane_u32x16, mm512_unpacklo_epi32, getLane32_packLanes128]
  rcases i with ⟨i, hi⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
         i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [getLane32_of_getLane128, getLane_u32x16_nat]

theorem store256_mm512_unpackhi_epi32_eq (a b : Fin 16 → BitVec 32) :
    ∃ r, StoreRust.core.core_arch.x86.avx512f._mm512_unpackhi_epi32 a b = .ok r ∧
      u32x16ToBV r = mm512_unpackhi_epi32 (u32x16ToBV a) (u32x16ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
  intro i
  rw [getLane_u32x16, mm512_unpackhi_epi32, getLane32_packLanes128]
  rcases i with ⟨i, hi⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨
         i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
                   rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [getLane32_of_getLane128, getLane_u32x16_nat]

private theorem getLane64_of_getLane128 (x : BitVec 512) (l k : Nat) (hk : k < 2) :
    getLane (getLane x 128 l) 64 k = getLane x 64 (2 * l + k) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  have h1 : k * 64 + j < 128 := by omega
  have h2 : l * 128 + (k * 64 + j) = (2 * l + k) * 64 + j := by omega
  simp [getLane, hj, h1, h2]

private theorem getLane64_packLanes128 (f : Nat → BitVec 128) (i : Fin 8) :
    getLane (packLanes 512 128 4 f) 64 i.val = getLane (f (i.val / 2)) 64 (i.val % 2) := by
  have h1 := getLane64_of_getLane128 (packLanes 512 128 4 f) (i.val / 2) (i.val % 2) (Nat.mod_lt _ (by decide))
  have heq : 2 * (i.val / 2) + i.val % 2 = i.val := by omega
  rw [heq, getLane_packLanes _ (i.val / 2) (by omega) (by omega)] at h1
  exact h1.symm

theorem store256_mm512_unpacklo_epi64_eq (a b : Fin 16 → BitVec 32) :
    ∃ r, StoreRust.core.core_arch.x86.avx512f._mm512_unpacklo_epi64 a b = .ok r ∧
      u32x16ToBV r = mm512_unpacklo_epi64 (u32x16ToBV a) (u32x16ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 64) (count := 8) rfl (by decide)
  intro i
  rw [← word64_of_u32x16, mm512_unpacklo_epi64, getLane64_packLanes128]
  rcases i with ⟨i, hi⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [getLane64_of_getLane128, getLane64_u32x16_nat, slhdsa.X86.word64]

theorem store256_mm512_unpackhi_epi64_eq (a b : Fin 16 → BitVec 32) :
    ∃ r, StoreRust.core.core_arch.x86.avx512f._mm512_unpackhi_epi64 a b = .ok r ∧
      u32x16ToBV r = mm512_unpackhi_epi64 (u32x16ToBV a) (u32x16ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 64) (count := 8) rfl (by decide)
  intro i
  rw [← word64_of_u32x16, mm512_unpackhi_epi64, getLane64_packLanes128]
  rcases i with ⟨i, hi⟩
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [getLane64_of_getLane128, getLane64_u32x16_nat, slhdsa.X86.word64]

/-! ## 4. `Chainwide`, `Chainvectors`, `Wots`, `Streamvector` ↔ `CoreArch` -/

private theorem laneMask_eq_packMask16 (f : Fin 16 → Bool) (p : Nat → Bool)
    (hp : ∀ i : Fin 16, f i = p i.val) :
    (ChainWideRust.core.core_arch.x86.avx512f.laneMask f).bv = packMask16 p := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [getLsbD_packMask16 p i hi]
  change ((BitVec.ofBoolListLE (List.ofFn f)).cast (by simp)).getLsbD i = p i
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD,
             List.getElem?_ofFn, hi, ↓reduceDIte, Option.getD_some, hp ⟨i, hi⟩]

theorem chainwide_mm512_cmpeq_epi32_mask_eq (x y : Fin 16 → BitVec 32) :
    ∃ r, ChainWideRust.core.core_arch.x86.avx512f._mm512_cmpeq_epi32_mask x y = .ok r ∧
      r.bv = mm512_cmpeq_epi32_mask (u32x16ToBV x) (u32x16ToBV y) := by
  refine ⟨_, rfl, ?_⟩
  apply laneMask_eq_packMask16
  intro i; rw [getLane_u32x16, getLane_u32x16]

theorem chainwide_mm512_cmplt_epu32_mask_eq (x y : Fin 16 → BitVec 32) :
    ∃ r, ChainWideRust.core.core_arch.x86.avx512f._mm512_cmplt_epu32_mask x y = .ok r ∧
      r.bv = mm512_cmplt_epu32_mask (u32x16ToBV x) (u32x16ToBV y) := by
  refine ⟨_, rfl, ?_⟩
  apply laneMask_eq_packMask16
  intro i; rw [getLane_u32x16, getLane_u32x16, BitVec.ult]

theorem wots_mm512_cmpge_epi32_mask_eq (x y : Fin 16 → BitVec 32) :
    ∃ r, WotsRust.core.core_arch.x86.avx512f._mm512_cmpge_epi32_mask x y = .ok r ∧
      r.bv = mm512_cmpge_epi32_mask (u32x16ToBV x) (u32x16ToBV y) := by
  refine ⟨_, rfl, ?_⟩
  apply laneMask_eq_packMask16
  intro i; rw [getLane_u32x16, getLane_u32x16, BitVec.sle]

theorem chainwide_mm512_maskz_loadu_epi32_eq (mask : U16) (p : ChainWideRust.ConstRawPtr I32)
    (hbounds : ∀ j : Fin 16, mask.bv.getLsbD j.val = true →
      p.offset + 4 * j.val + 4 ≤ p.allocation.length) :
    ∃ r, ChainWideRust.core.core_arch.x86.avx512f._mm512_maskz_loadu_epi32 mask p = .ok r ∧
      mm512_maskz_loadu_epi32 mask.bv (u8Bytes p.allocation) p.offset = some (u32x16ToBV r) := by
  refine ⟨fun j => if mask.bv.getLsbD j.val then
      DigestRust.core.core_arch.x86.little p.allocation (p.offset + 4 * j.val) else 0,
    by unfold ChainWideRust.core.core_arch.x86.avx512f._mm512_maskz_loadu_epi32
       simp only [ite_eq_left_iff]; intro h; exact absurd hbounds h, ?_⟩
  have hall : ((List.finRange 16).all fun j =>
      !mask.bv.getLsbD j.val || decide (p.offset + 4 * j.val + 4 ≤ (u8Bytes p.allocation).length)) = true := by
    rw [List.all_eq_true]
    intro j _
    cases hm : mask.bv.getLsbD j.val
    · rfl
    · simp only [Bool.not_true, Bool.false_or, decide_eq_true_eq, u8Bytes, List.length_map]
      exact hbounds j hm
  simp only [mm512_maskz_loadu_epi32, hall, ↓reduceIte, Option.some.injEq]
  apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
  intro j
  rw [getLane_packLanes _ j.val j.isLt (by omega), getLane_u32x16]
  cases mask.bv.getLsbD j.val
  · rfl
  · simp only [↓reduceIte, readLe32, DigestRust.core.core_arch.x86.little, u8Bytes_getElem!]

theorem chainvectors_mm512_mask_mov_epi32_eq (src : Fin 16 → BitVec 32) (mask : U16)
    (v : Fin 16 → BitVec 32) :
    ∃ r, ChainVectorRust.core.core_arch.x86.avx512f._mm512_mask_mov_epi32 src mask v = .ok r ∧
      u32x16ToBV r = mm512_mask_mov_epi32 (u32x16ToBV src) mask.bv (u32x16ToBV v) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
  intro i
  rw [getLane_u32x16, mm512_mask_mov_epi32, getLane_packLanes _ i.val i.isLt (by omega),
      getLane_u32x16, getLane_u32x16]

theorem wots_mm512_loadu_si512_eq (p : ChainWideRust.ConstRawPtr (Fin 16 → BitVec 32))
    (hbounds : p.offset + 64 ≤ p.allocation.length) :
    ∃ r, WotsRust.core.core_arch.x86.avx512f._mm512_loadu_si512 p = .ok r ∧
      mm512_loadu_si512 (u8Bytes p.allocation) p.offset = some (u32x16ToBV r) := by
  refine ⟨fun j => DigestRust.core.core_arch.x86.little p.allocation (p.offset + 4 * j.val),
    by simp [WotsRust.core.core_arch.x86.avx512f._mm512_loadu_si512, hbounds], ?_⟩
  have hlen : p.offset + 64 ≤ (u8Bytes p.allocation).length := by simp [u8Bytes]; exact hbounds
  simp only [mm512_loadu_si512, hlen, ↓reduceIte, Option.some.injEq]
  apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
  intro j
  rw [readLe512, getLane_packLanes _ j.val j.isLt (by omega), getLane_u32x16]
  simp only [readLe32, DigestRust.core.core_arch.x86.little, u8Bytes_getElem!]

theorem wots_mm512_mask_add_epi32_eq (src : Fin 16 → BitVec 32) (mask : U16)
    (a b : Fin 16 → BitVec 32) :
    ∃ r, WotsRust.core.core_arch.x86.avx512f._mm512_mask_add_epi32 src mask a b = .ok r ∧
      u32x16ToBV r = mm512_mask_add_epi32 (u32x16ToBV src) mask.bv (u32x16ToBV a) (u32x16ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
  intro i
  rw [getLane_u32x16, mm512_mask_add_epi32, getLane_packLanes _ i.val i.isLt (by omega),
      getLane_u32x16, getLane_u32x16, getLane_u32x16]

theorem wots_mm512_mask_sub_epi32_eq (src : Fin 16 → BitVec 32) (mask : U16)
    (a b : Fin 16 → BitVec 32) :
    ∃ r, WotsRust.core.core_arch.x86.avx512f._mm512_mask_sub_epi32 src mask a b = .ok r ∧
      u32x16ToBV r = mm512_mask_sub_epi32 (u32x16ToBV src) mask.bv (u32x16ToBV a) (u32x16ToBV b) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
  intro i
  rw [getLane_u32x16, mm512_mask_sub_epi32, getLane_packLanes _ i.val i.isLt (by omega),
      getLane_u32x16, getLane_u32x16, getLane_u32x16]

theorem streamvector_mm512_i32gather_epi32_eq (scale : I32) (v : Fin 16 → BitVec 32)
    (p : GatherRust.ReadPtr I32)
    (hscale : scale.val ∈ ([1, 2, 4, 8] : List Int))
    (hbounds : ∀ j : Fin 16,
      0 ≤ DigestRust.core.core_arch.x86.address p scale v j ∧
      DigestRust.core.core_arch.x86.address p scale v j + 4 ≤ (p.allocation.length : Int)) :
    ∃ r, StreamVectorRust.core.core_arch.x86.avx512f._mm512_i32gather_epi32 scale v p = .ok r ∧
      mm512_i32gather_epi32 scale.val (u32x16ToBV v) (u8Bytes p.allocation) p.offset =
        some (u32x16ToBV r) := by
  have h := digest256_mm512_mask_i32gather_epi32_eq scale (fun _ => 0) 0xffff#u16 v p hscale
    (fun j _ => hbounds j)
  rcases h with ⟨r, hr, heq⟩
  refine ⟨r, hr, ?_⟩
  have hz : u32x16ToBV (fun _ => 0) = 0#512 := by
    apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
    intro i; rw [getLane_u32x16, getLane_zero_ofNat]
  rw [mm512_i32gather_epi32, ← hz]
  exact heq

theorem streamvector_mm512_i32gather_epi64_eq (scale : I32) (v : Fin 8 → BitVec 32)
    (p : GatherRust.ReadPtr I64)
    (hscale : scale.val ∈ ([1, 2, 4, 8] : List Int))
    (hbounds : ∀ j : Fin 8,
      0 ≤ GatherRust.core.core_arch.x86.address p scale v j ∧
      GatherRust.core.core_arch.x86.address p scale v j + 8 ≤ (p.allocation.length : Int)) :
    ∃ r, StreamVectorRust.core.core_arch.x86.avx512f._mm512_i32gather_epi64 scale v p = .ok r ∧
      mm512_i32gather_epi64 scale.val (u32x8ToBV v) (u8Bytes p.allocation) p.offset =
        some (u32x16ToBV r) := by
  have h := gather512_mm512_mask_i32gather_epi64_eq scale (fun _ => 0) 0xff#u8 v p hscale
    (fun j _ => hbounds j)
  rcases h with ⟨r, hr, heq⟩
  refine ⟨r, hr, ?_⟩
  have hz : u32x16ToBV (fun _ => 0) = 0#512 := by
    apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
    intro i; rw [getLane_u32x16, getLane_zero_ofNat]
  rw [mm512_i32gather_epi64, ← hz]
  exact heq

/-! ## Additional AVX-512 Models (`PSHUFB`, `_mm512_set_epi32`, `S512driver` Gathers) -/

private theorem getLane8_u32x16 (x : Fin 16 → BitVec 32) (i : Nat) (hi : i < 64) :
    getLane (u32x16ToBV x) 8 i = GatherRust.core.core_arch.x86.byteAt x i := by
  have hdiv : i / 4 < 16 := by omega
  have hmod : i % 4 < 4 := Nat.mod_lt i (by decide)
  apply BitVec.eq_of_getLsbD_eq; intro b hb
  have hbit : 8 * (i % 4) + b < 32 := by omega
  have hpos : i * 8 + b = (i / 4) * 32 + (8 * (i % 4) + b) := by omega
  have hlane := congrArg (fun v => v.getLsbD (8 * (i % 4) + b)) (getLane_u32x16 x ⟨i / 4, hdiv⟩)
  simp only [getLane, BitVec.getLsbD_extractLsb', hbit, decide_true, Bool.true_and] at hlane
  simp only [getLane, GatherRust.core.core_arch.x86.byteAt, BitVec.getLsbD_extractLsb',
             hb, decide_true, Bool.true_and, Nat.mod_eq_of_lt hdiv]
  rw [hpos, hlane]

theorem gather512_mm512_shuffle_epi8_eq (a ctrl : Fin 16 → BitVec 32) :
    ∃ r, GatherRust.core.core_arch.x86.avx512bw._mm512_shuffle_epi8 a ctrl = .ok r ∧
      u32x16ToBV r = mm512_shuffle_epi8 (u32x16ToBV a) (u32x16ToBV ctrl) := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 8) (count := 64) rfl (by decide)
  intro ⟨i, hi⟩
  have hq : i / 4 < 16 := by omega
  rw [getLane8_u32x16 _ i hi]
  unfold GatherRust.core.core_arch.x86.byteAt
  simp only [Nat.mod_eq_of_lt hq]
  have hr : i % 4 < 4 := Nat.mod_lt i (by decide)
  have hpack4 : ∀ (b3 b2 b1 b0 : BitVec 8) (r : Nat), r < 4 →
      (b3 ++ b2 ++ b1 ++ b0).extractLsb' (8 * r) 8 = [b0, b1, b2, b3][r]! := by
    intro b3 b2 b1 b0 r hr'
    have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · change getLane (b3 ++ b2 ++ b1 ++ b0) 8 0 = _; rw [getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
    · change getLane (b3 ++ b2 ++ b1 ++ b0) 8 1 = _
      rw [getLane_append_hi _ _ 1 1 (by decide) (by decide), getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
    · change getLane (b3 ++ b2 ++ b1 ++ b0) 8 2 = _
      rw [getLane_append_hi _ _ 2 1 (by decide) (by decide), getLane_append_hi _ _ 1 1 (by decide) (by decide),
          getLane_append_lo _ _ 0 (by decide), getLane_self]; rfl
    · change getLane (b3 ++ b2 ++ b1 ++ b0) 8 3 = _
      rw [getLane_append_hi _ _ 3 1 (by decide) (by decide), getLane_append_hi _ _ 2 1 (by decide) (by decide),
          getLane_append_hi _ _ 1 1 (by decide) (by decide), getLane_self]; rfl
  have hbyte :
      ∀ (f : Nat → BitVec 8),
        (f (4 * (i / 4) + 3) ++ f (4 * (i / 4) + 2) ++ f (4 * (i / 4) + 1) ++ f (4 * (i / 4))).extractLsb'
          (8 * (i % 4)) 8 = f i := by
    intro f
    rw [hpack4 _ _ _ _ (i % 4) hr]
    have hcases : i % 4 = 0 ∨ i % 4 = 1 ∨ i % 4 = 2 ∨ i % 4 = 3 := by omega
    rcases hcases with h0 | h1 | h2 | h3
    · rw [h0]; change f (4 * (i / 4)) = f i; congr 1; omega
    · rw [h1]; change f (4 * (i / 4) + 1) = f i; congr 1; omega
    · rw [h2]; change f (4 * (i / 4) + 2) = f i; congr 1; omega
    · rw [h3]; change f (4 * (i / 4) + 3) = f i; congr 1; omega
  let byte : Nat → BitVec 8 := fun k =>
    let sel := GatherRust.core.core_arch.x86.byteAt ctrl k
    if sel.getLsbD 7 then 0#8
    else GatherRust.core.core_arch.x86.byteAt a (16 * (k / 16) + sel.toNat % 16)
  change (byte (4 * (i / 4) + 3) ++ byte (4 * (i / 4) + 2) ++ byte (4 * (i / 4) + 1) ++ byte (4 * (i / 4))).extractLsb'
      (8 * (i % 4)) 8 = _
  rw [hbyte byte]
  dsimp only [byte]
  have hgl : ∀ (v : BitVec 512) (l k : Nat), l < 4 → k < 16 →
      getLane (getLane v 128 l) 8 k = getLane v 8 (16 * l + k) := by
    intro v l k hl hk; apply BitVec.eq_of_getLsbD_eq; intro b hb
    simp [getLane, hb, show k * 8 + b < 128 by omega,
          show l * 128 + (k * 8 + b) = (16 * l + k) * 8 + b by omega]
  unfold mm512_shuffle_epi8
  by_cases h32 : i < 32
  · rw [getLane_append_lo _ _ i (by omega)]
    by_cases h16 : i < 16
    · rw [getLane_append_lo _ _ i (by omega), pshufb128, getLane_packLanes _ i h16 (by omega)]
      dsimp only
      rw [hgl _ 0 i (by decide) h16, show 16 * 0 + i = i by omega, getLane8_u32x16 ctrl i hi]
      split
      · rfl
      · next hsel =>
        have hm : (GatherRust.core.core_arch.x86.byteAt ctrl i).toNat % 16 < 16 := Nat.mod_lt _ (by decide)
        rw [hgl _ 0 _ (by decide) hm, getLane8_u32x16 a _ (by omega)]
        have hdiv0 : i / 16 = 0 := Nat.div_eq_of_lt h16
        simp [hdiv0]
    · rw [getLane_append_hi _ _ i 16 (by decide) (by omega), pshufb128,
          getLane_packLanes _ (i - 16) (by omega) (by omega)]
      dsimp only
      rw [hgl _ 1 (i - 16) (by decide) (by omega), show 16 * 1 + (i - 16) = i by omega,
          getLane8_u32x16 ctrl i hi]
      split
      · rfl
      · next hsel =>
        have hm : (GatherRust.core.core_arch.x86.byteAt ctrl i).toNat % 16 < 16 := Nat.mod_lt _ (by decide)
        rw [hgl _ 1 _ (by decide) hm, getLane8_u32x16 a _ (by omega)]
        have hdiv1 : i / 16 = 1 := by omega
        simp [hdiv1]
  · rw [getLane_append_hi _ _ i 32 (by decide) (by omega)]
    by_cases h48 : i < 48
    · rw [getLane_append_lo _ _ (i - 32) (by omega), pshufb128,
          getLane_packLanes _ (i - 32) (by omega) (by omega)]
      dsimp only
      rw [hgl _ 2 (i - 32) (by decide) (by omega), show 16 * 2 + (i - 32) = i by omega,
          getLane8_u32x16 ctrl i hi]
      split
      · rfl
      · next hsel =>
        have hm : (GatherRust.core.core_arch.x86.byteAt ctrl i).toNat % 16 < 16 := Nat.mod_lt _ (by decide)
        rw [hgl _ 2 _ (by decide) hm, getLane8_u32x16 a _ (by omega)]
        have hdiv2 : i / 16 = 2 := by omega
        simp [hdiv2]
    · rw [getLane_append_hi _ _ (i - 32) 16 (by decide) (by omega), pshufb128,
          getLane_packLanes _ (i - 32 - 16) (by omega) (by omega)]
      dsimp only
      rw [hgl _ 3 (i - 32 - 16) (by decide) (by omega), show 16 * 3 + (i - 32 - 16) = i by omega,
          getLane8_u32x16 ctrl i hi]
      split
      · rfl
      · next hsel =>
        have hm : (GatherRust.core.core_arch.x86.byteAt ctrl i).toNat % 16 < 16 := Nat.mod_lt _ (by decide)
        rw [hgl _ 3 _ (by decide) hm, getLane8_u32x16 a _ (by omega)]
        have hdiv3 : i / 16 = 3 := by omega
        simp [hdiv3]

theorem digest256_mm512_set_epi32_eq (p o n m l k j i h g f e d c b a : I32) :
    ∃ r, DigestRust.core.core_arch.x86.avx512f._mm512_set_epi32 p o n m l k j i h g f e d c b a = .ok r ∧
      u32x16ToBV r = mm512_set_epi32 p.bv o.bv n.bv m.bv l.bv k.bv j.bv i.bv h.bv g.bv f.bv e.bv d.bv c.bv b.bv a.bv := by
  refine ⟨_, rfl, ?_⟩
  apply bv_eq_of_getLane (w := 32) (count := 16) rfl (by decide)
  intro ⟨idx, hidx⟩
  rw [getLane_u32x16, mm512_set_epi32, ofU32x16]
  by_cases h8 : idx < 8
  · rw [getLane_append_lo _ _ idx (by omega), getLane_ofU32x8 (i := ⟨idx, h8⟩)]
    have : idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 ∨ idx = 7 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [getLane_append_hi _ _ idx 8 (by decide) (by omega),
        getLane_ofU32x8 (i := ⟨idx - 8, by omega⟩)]
    have : idx = 8 ∨ idx = 9 ∨ idx = 10 ∨ idx = 11 ∨ idx = 12 ∨ idx = 13 ∨ idx = 14 ∨ idx = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem s512driver_mm512_i32gather_epi32_eq (scale : I32) (v : Fin 16 → BitVec 32)
    (p : GatherRust.ReadPtr I32)
    (hscale : scale.val ∈ ([1, 2, 4, 8] : List Int))
    (hbounds : ∀ j : Fin 16,
      0 ≤ DigestRust.core.core_arch.x86.address p scale v j ∧
      DigestRust.core.core_arch.x86.address p scale v j + 4 ≤ (p.allocation.length : Int)) :
    ∃ r, S512driverRust.core.core_arch.x86.avx512f._mm512_i32gather_epi32 scale v p = .ok r ∧
      mm512_i32gather_epi32 scale.val (u32x16ToBV v) (u8Bytes p.allocation) p.offset =
        some (u32x16ToBV r) :=
  streamvector_mm512_i32gather_epi32_eq scale v p hscale hbounds

theorem s512driver_mm512_i32gather_epi64_eq (scale : I32) (v : Fin 8 → BitVec 32)
    (p : GatherRust.ReadPtr I64)
    (hscale : scale.val ∈ ([1, 2, 4, 8] : List Int))
    (hbounds : ∀ j : Fin 8,
      0 ≤ GatherRust.core.core_arch.x86.address p scale v j ∧
      GatherRust.core.core_arch.x86.address p scale v j + 8 ≤ (p.allocation.length : Int)) :
    ∃ r, S512driverRust.core.core_arch.x86.avx512f._mm512_i32gather_epi64 scale v p = .ok r ∧
      mm512_i32gather_epi64 scale.val (u32x8ToBV v) (u8Bytes p.allocation) p.offset =
        some (u32x16ToBV r) :=
  streamvector_mm512_i32gather_epi64_eq scale v p hscale hbounds

end CoreArchBridge.X86Avx512
