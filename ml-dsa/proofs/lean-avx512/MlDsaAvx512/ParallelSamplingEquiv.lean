/-
Live Aeneas-extracted MIR equivalence proofs for ML-DSA parallel sampling
(`ml-dsa/src/sampling/parallel.rs`):
  1. `transpose_8x8_regs_equiv_serial`: AVX-512F 8×8 `u64` lane-slice transpose
     extracts the exact same 64-bit Keccak words as serial per-lane extraction.
  2. `shake128_init_8_lanes_equiv_serial`: 8-way lane-sliced SHAKE128 absorb of
     `rho || nonces[l]` matches 8 independent serial SHAKE128 absorbs word-for-word.
  3. `parallel_expand_a_8_equiv_serial`: full composition of live extracted
     8-way absorb + lane-independent 8-way Keccak permutation + live extracted
     AVX-512F 8×8 transpose equals 8 independent serial SHAKE128 squeezes.
-/
module
public import MlDsaAvx512.Specs

@[expose] public section

open Aeneas Aeneas.Std Aeneas.Std.Result Aeneas.Std.CoreArch Aeneas.Std.CoreArch.Raw
open Aeneas.Std.CoreArch.core.core_arch.x86
open ml_dsa_extract_avx512

namespace MlDsaAvx512

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.internalConstructors false



/-! ## Generic 128-bit / 64-bit / 32-bit lane extraction helpers -/

theorem getLane64_getLane128 (x : BitVec 512) (l : Nat) (k : Nat) (hk : k < 2) :
    getLane (getLane x 128 l) 64 k = getLane x 64 (2 * l + k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLane, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  have hlt : k * 64 + i < 128 := by omega
  simp only [hlt, decide_true, Bool.true_and]
  congr 1; omega

theorem getLane32_getLane128 (x : BitVec 512) (l : Nat) (k : Nat) (hk : k < 4) :
    getLane (getLane x 128 l) 32 k = getLane x 32 (4 * l + k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [getLane, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
  have hlt : k * 32 + i < 128 := by omega
  simp only [hlt, decide_true, Bool.true_and]
  congr 1; omega

theorem getLane128_packLanes (f : Nat → BitVec 128) {l : Nat} (hl : l < 4) :
    getLane (packLanes 512 128 4 f) 128 l = f l :=
  getLane_packLanes f l hl (by omega)

theorem getLane64_ofU64x2 (x0 x1 : BitVec 64) {k : Nat} (hk : k < 2) :
    getLane (ofU64x2 x0 x1) 64 k = if k = 0 then x0 else x1 := by
  unfold ofU64x2
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h01 : k = 0 ∨ k = 1 := by omega
  rcases h01 with rfl | rfl
  · simp only [getLane, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_mul, Nat.zero_add, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp [hi]
  · simp only [getLane, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.one_mul, show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp [show ¬(64 + i < 64) by omega]

theorem getLane32_ofU32x4 (x0 x1 x2 x3 : BitVec 32) {k : Nat} (hk : k < 4) :
    getLane (ofU32x4 x0 x1 x2 x3) 32 k =
      match k with | 0 => x0 | 1 => x1 | 2 => x2 | _ => x3 := by
  unfold ofU32x4
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk4 with rfl | rfl | rfl | rfl
  · simp only [getLane, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.zero_mul, Nat.zero_add]
    rw [BitVec.getLsbD_append]; simp [hi]
  · simp only [getLane, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, Nat.one_mul]
    rw [BitVec.getLsbD_append, BitVec.getLsbD_append]; simp [hi, show ¬(32 + i < 32) by omega]
  · simp only [getLane, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
    simp [hi, show ¬(64 + i < 32) by omega, show ¬(64 + i - 32 < 32) by omega, show 64 + i - 32 - 32 = i by omega]
  · simp only [getLane, BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and]
    rw [BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
    simp [hi, show ¬(96 + i < 32) by omega, show ¬(96 + i - 32 < 32) by omega,
          show ¬(96 + i - 32 - 32 < 32) by omega, show 96 + i - 32 - 32 - 32 = i by omega]

theorem getLane64_unpacklo_epi64 (a b : BitVec 512) {k : Nat} (hk : k < 8) :
    getLane (X86.mm512_unpacklo_epi64 a b) 64 k =
      if k % 2 = 0 then getLane a 64 (2 * (k / 2)) else getLane b 64 (2 * (k / 2)) := by
  have hk2 : k = 2 * (k / 2) + k % 2 := by omega
  rw [hk2, ← getLane64_getLane128 _ (k / 2) (k % 2) (by omega)]
  unfold X86.mm512_unpacklo_epi64
  rw [getLane128_packLanes _ (by omega), getLane64_ofU64x2 _ _ (by omega),
      getLane64_getLane128 _ _ 0 (by omega), getLane64_getLane128 _ _ 0 (by omega)]
  simp [show (2 * (k / 2) + k % 2) % 2 = k % 2 by omega,
        show (2 * (k / 2) + k % 2) / 2 = k / 2 by omega]

theorem getLane64_unpackhi_epi64 (a b : BitVec 512) {k : Nat} (hk : k < 8) :
    getLane (X86.mm512_unpackhi_epi64 a b) 64 k =
      if k % 2 = 0 then getLane a 64 (2 * (k / 2) + 1) else getLane b 64 (2 * (k / 2) + 1) := by
  have hk2 : k = 2 * (k / 2) + k % 2 := by omega
  rw [hk2, ← getLane64_getLane128 _ (k / 2) (k % 2) (by omega)]
  unfold X86.mm512_unpackhi_epi64
  rw [getLane128_packLanes _ (by omega), getLane64_ofU64x2 _ _ (by omega),
      getLane64_getLane128 _ _ 1 (by omega), getLane64_getLane128 _ _ 1 (by omega)]
  simp [show (2 * (k / 2) + k % 2) % 2 = k % 2 by omega,
        show (2 * (k / 2) + k % 2) / 2 = k / 2 by omega]

theorem getLane64_shuffle_i32x4 (imm : Nat) (a b : BitVec 512) {k : Nat} (hk : k < 8) :
    getLane (X86.mm512_shuffle_i32x4 imm a b) 64 k =
      let j := k / 2
      let sel := (imm / (4 ^ j)) % 4
      if j < 2 then getLane a 64 (2 * sel + k % 2) else getLane b 64 (2 * sel + k % 2) := by
  have hk2 : k = 2 * (k / 2) + k % 2 := by omega
  rw [hk2, ← getLane64_getLane128 _ (k / 2) (k % 2) (by omega)]
  unfold X86.mm512_shuffle_i32x4
  rw [getLane128_packLanes _ (by omega)]
  simp only [show (2 * (k / 2) + k % 2) / 2 = k / 2 by omega,
             show (2 * (k / 2) + k % 2) % 2 = k % 2 by omega]
  split <;> rw [getLane64_getLane128 _ _ _ (by omega)]

/-! ## 1. Live extracted AVX-512F 8×8 `u64` lane-slice transpose -/

/-- **Live MIR equivalence of `ml_dsa::sampling::parallel::transpose_8x8_regs`:**
    for every lane `l < 8` and word index `w < 8`, word `w` of output vector `out[l]`
    equals lane `l` of input row `rows[w]`. -/
theorem transpose_8x8_regs_equiv_serial
    (rows : Aeneas.Std.Array __m512i 8#usize)
    (hfeat : target_feature_enabled "avx512f" = true) :
    ml_dsa_avx512_transpose_8x8 rows ⦃ out =>
      ∀ (lane w : Fin 8),
        getLane (out.val[lane.val]'(by rw [out.property]; exact lane.isLt)).bits 64 w.val =
        getLane (rows.val[w.val]'(by rw [rows.property]; exact w.isLt)).bits 64 lane.val ⦄ := by
  unfold ml_dsa_avx512_transpose_8x8 ml_dsa.proof_harness.avx512_transpose_8x8_regs
    ml_dsa.sampling.parallel.transpose_8x8_regs
  simp only [avx512f._mm512_unpacklo_epi64, avx512f._mm512_unpackhi_epi64,
    avx512f._mm512_shuffle_i64x2, avx512f.need512f, TargetFeature.require,
    TargetFeature.hasAllNames, List.all_cons, List.all_nil, Bool.and_true, hfeat, ↓reduceIte,
    massert, bind_tc_ok]
  have hlen : rows.val.length = 8 := rows.property
  step*
  intro lane w
  have h68 : (I32.bv 68#i32).toNat = 68 := by decide
  have h238 : (I32.bv 238#i32).toNat = 238 := by decide
  have h136 : (I32.bv 136#i32).toNat = 136 := by decide
  have h221 : (I32.bv 221#i32).toNat = 221 := by decide
  fin_cases lane <;> fin_cases w <;>
    simp [Array.make, getLane64_shuffle_i32x4, getLane64_unpacklo_epi64, getLane64_unpackhi_epi64,
      h68, h238, h136, h221, *]

/-! ## 2. Live extracted 8-way parallel vs serial SHAKE128 absorb -/

/-- Exact byte `k < 168` of the padded SHAKE128 block `rho || nonce || 0x1f || 0.. || 0x80`. -/
def shake128BlockByte (rho : Aeneas.Std.Array U8 32#usize) (nonce0 nonce1 : U8) (k : Nat) : U8 :=
  if hk : k < 32 then rho.val[k]'(by rw [rho.property]; exact hk)
  else if k = 32 then nonce0
  else if k = 33 then nonce1
  else if k = 34 then 31#u8
  else if k = 167 then 128#u8
  else 0#u8

/-- Exact 64-bit word `w < 25` of the absorbed SHAKE128 state for `rho || nonce`. -/
def shake128StateWord (rho : Aeneas.Std.Array U8 32#usize) (nonce0 nonce1 : U8) (w : Nat) : U64 :=
  if w < 21 then
    let b := shake128BlockByte rho nonce0 nonce1
    core.num.U64.from_le_bytes (Array.make 8#usize [
      b (8 * w), b (8 * w + 1), b (8 * w + 2), b (8 * w + 3),
      b (8 * w + 4), b (8 * w + 5), b (8 * w + 6), b (8 * w + 7)
    ])
  else 0#u64

private theorem getLane64_packLanes (f : Nat → BitVec 64) {k : Nat} (hk : k < 8) :
    getLane (packLanes 512 64 8 f) 64 k = f k :=
  getLane_packLanes f k hk (by omega)

private theorem u64_ext {a b : U64} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; congr

private theorem u8_ext {a b : U8} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; congr

private theorem array_repeat_getElem {α : Type _} {n : Usize} (x : α) (k : Nat) (hk : k < n.val) :
    (Array.repeat n x).val[k]'(by rw [(Array.repeat n x).property]; exact hk) = x := by
  simp [Array.repeat, List.getElem_replicate]

private theorem u64_from_le_bytes_word4_xor (n0 n1 : U8) :
    let w0 := core.num.U64.from_le_bytes (Array.make 8#usize [0#u8, 0#u8, 31#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8])
    let n0_64 := core.convert.num.FromU64U8.from n0
    let n1_64 := core.convert.num.FromU64U8.from n1
    (w0 ^^^ n0_64) ^^^ (⟨n1_64.bv <<< 8⟩ : U64) =
      core.num.U64.from_le_bytes (Array.make 8#usize [n0, n1, 31#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]) := by
  dsimp only
  apply u64_ext
  change (((core.num.U64.from_le_bytes (Array.make 8#usize [0#u8, 0#u8, 31#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8])).bv ^^^
    (core.convert.num.FromU64U8.from n0).bv) ^^^ ((core.convert.num.FromU64U8.from n1).bv <<< 8)) =
    (core.num.U64.from_le_bytes (Array.make 8#usize [n0, n1, 31#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8])).bv
  have hw0 : (core.num.U64.from_le_bytes (Array.make 8#usize [0#u8, 0#u8, 31#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8])).bv =
      (31#64 <<< 16) := by decide
  rw [hw0]
  have h16 : ∀ j < 16, (2031616#64).getLsbD j = false := by decide
  have hn0_ge : ∀ j, 8 ≤ j → n0.bv.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge _ _ hj
  have hn1_ge : ∀ j, 8 ≤ j → n1.bv.getLsbD j = false := fun j hj => BitVec.getLsbD_of_ge _ _ hj
  have hle : (core.num.U64.from_le_bytes (Array.make 8#usize [n0, n1, 31#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8])).bv =
      n0.bv.setWidth 64 ||| (n1.bv.setWidth 64 <<< 8) ||| (31#64 <<< 16) := by
    have hval : (Array.make 8#usize [n0, n1, 31#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]).val =
        [n0, n1, 31#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8] := rfl
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    change i < 64 at hi
    simp only [core.num.U64.from_le_bytes, U64.bv, BitVec.getLsbD_cast, BitVec.getLsbD_or,
               BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and,
               hval, List.map]
    have hbyte : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 64) := by omega
    rcases hbyte with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [BitVec.getLsbD_eq_getElem (by simp [hval]; omega)]
      simp [hval, h, show i / 8 = 0 by omega, show i % 8 = i by omega, Byte.testBit,
            show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, show i < 16 by omega]
      rw [BitVec.getElem_eq_testBit_toNat, UScalar.bv_toNat]
    · rw [BitVec.getLsbD_eq_getElem (by simp [hval]; omega)]
      simp [hval, h1, h2, show i / 8 = 1 by omega, show i % 8 = i - 8 by omega, Byte.testBit,
            show ¬(i < 8) by omega, show i - 8 < 8 by omega, show ¬(16 ≤ i) by omega,
            show i < 16 by omega, show i - 8 < 64 by omega]
      rw [BitVec.getElem_eq_testBit_toNat, UScalar.bv_toNat]
    · have h31 : ∀ k < 8, Nat.testBit 31 k = (31#64).getLsbD k := by decide
      rw [BitVec.getLsbD_eq_getElem (by simp [hval]; omega)]
      simp [hval, h1, h2, show i / 8 = 2 by omega, show i % 8 = i - 16 by omega, Byte.testBit,
            show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega,
            h31 (i - 16) (by omega), show ¬(i < 16) by omega,
            hn0_ge i (by omega), hn1_ge (i - 8) (by omega)]
    · have hhi : ∀ k < 48, 8 ≤ k → (31#64).getLsbD k = false := by decide
      have hd : i / 8 = 3 ∨ i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
      rcases hd with hd | hd | hd | hd | hd <;>
        simp [hval, hd, h1, h2, Byte.testBit, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega,
              show ¬(i < 16) by omega, hhi (i - 16) (by omega) (by omega),
              hn0_ge i (by omega), hn1_ge (i - 8) (by omega)]
  rw [hle]
  have hf0 : (core.convert.num.FromU64U8.from n0).bv = n0.bv.setWidth 64 := rfl
  have hf1 : (core.convert.num.FromU64U8.from n1).bv = n1.bv.setWidth 64 := rfl
  rw [hf0, hf1]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  change i < 64 at hi
  have hbyte : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 64) := by omega
  rcases hbyte with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h0 : (2031616#64)[i] = false := h16 i (by omega)
    simp [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_setWidth, hi, h, show ¬(8 ≤ i) by omega, show ¬(16 ≤ i) by omega, h0]
  · have h0 : (2031616#64)[i] = false := h16 i (by omega)
    simp [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_setWidth, hi, h1, h2, show ¬(i < 8) by omega, show i - 8 < 8 by omega,
          show ¬(16 ≤ i) by omega, h0]
  · simp [BitVec.getLsbD_xor, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
          BitVec.getLsbD_setWidth, hi, h1, h2, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega,
          hn0_ge i (by omega), hn1_ge (i - 8) (by omega)]

private theorem loop0_copy_rho_spec (rho : Aeneas.Std.Array U8 32#usize) :
    ∀ (rem : Nat) (i : Usize) (blk : Aeneas.Std.Array U8 168#usize),
      (hi : i.val + rem = 32) →
      (∀ k (hk : k < 168), blk.val[k]'(by rw [blk.property]; exact hk) =
        if hk' : k < i.val then rho.val[k]'(by rw [rho.property]; scalar_tac) else 0#u8) →
      ml_dsa.sampling.parallel.shake128_init_8_lanes_loop0 rho blk i ⦃ out =>
        ∀ k (hk : k < 168), out.val[k]'(by rw [out.property]; exact hk) =
          if hk' : k < 32 then rho.val[k]'(by rw [rho.property]; exact hk') else 0#u8 ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro i blk hi hinv
    unfold ml_dsa.sampling.parallel.shake128_init_8_lanes_loop0 loop
      ml_dsa.sampling.parallel.shake128_init_8_lanes_loop0.body
    have hge : ¬(i < 32#usize) := by scalar_tac
    simp only [hge, ↓reduceIte]
    step*
    intro k hk; simpa [show i.val = 32 by omega] using hinv k hk
  | succ rem ih =>
    intro i blk hi hinv
    unfold ml_dsa.sampling.parallel.shake128_init_8_lanes_loop0 loop
    have hbody : ml_dsa.sampling.parallel.shake128_init_8_lanes_loop0.body rho blk i ⦃ r =>
        ∃ blk1 i1, r = .cont (blk1, i1) ∧ ∃ (hi1 : i1.val = i.val + 1),
          ∀ k (hk : k < 168), blk1.val[k]'(by rw [blk1.property]; exact hk) =
            if hk' : k < i1.val then rho.val[k]'(by rw [rho.property]; scalar_tac) else 0#u8 ⦄ := by
      unfold ml_dsa.sampling.parallel.shake128_init_8_lanes_loop0.body
      have hlt : i < 32#usize := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step*
      refine ⟨a, i2, rfl, by scalar_tac, fun k hk => ?_⟩
      by_cases hki : k = i.val
      · subst hki
        have hlt1 : i.val < i2.val := by scalar_tac
        simp [a_post, Array.set_val_eq, i1_post, hlt1]
      · have h1 := hinv k hk
        have hiff : k < i2.val ↔ k < i.val := by scalar_tac
        simp [a_post, Array.set_val_eq, List.getElem_set_ne (Ne.symm hki), h1, hiff]
    apply WP.spec_bind hbody
    intro r ⟨blk1, i1, hr, hi1, hinv1⟩
    rw [hr]
    exact ih i1 blk1 (by omega) hinv1

private theorem loop0_serial_copy_rho_spec (rho : Aeneas.Std.Array U8 32#usize) :
    ∀ (rem : Nat) (i : Usize) (blk : Aeneas.Std.Array U8 168#usize),
      (hi : i.val + rem = 32) →
      (∀ k (hk : k < 168), blk.val[k]'(by rw [blk.property]; exact hk) =
        if hk' : k < i.val then rho.val[k]'(by rw [rho.property]; scalar_tac) else 0#u8) →
      ml_dsa.sampling.parallel.shake128_init_1_serial_loop0 rho blk i ⦃ out =>
        ∀ k (hk : k < 168), out.val[k]'(by rw [out.property]; exact hk) =
          if hk' : k < 32 then rho.val[k]'(by rw [rho.property]; exact hk') else 0#u8 ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro i blk hi hinv
    unfold ml_dsa.sampling.parallel.shake128_init_1_serial_loop0 loop
      ml_dsa.sampling.parallel.shake128_init_1_serial_loop0.body
    have hge : ¬(i < 32#usize) := by scalar_tac
    simp only [hge, ↓reduceIte]
    step*
    intro k hk; simpa [show i.val = 32 by omega] using hinv k hk
  | succ rem ih =>
    intro i blk hi hinv
    unfold ml_dsa.sampling.parallel.shake128_init_1_serial_loop0 loop
    have hbody : ml_dsa.sampling.parallel.shake128_init_1_serial_loop0.body rho blk i ⦃ r =>
        ∃ blk1 i1, r = .cont (blk1, i1) ∧ ∃ (hi1 : i1.val = i.val + 1),
          ∀ k (hk : k < 168), blk1.val[k]'(by rw [blk1.property]; exact hk) =
            if hk' : k < i1.val then rho.val[k]'(by rw [rho.property]; scalar_tac) else 0#u8 ⦄ := by
      unfold ml_dsa.sampling.parallel.shake128_init_1_serial_loop0.body
      have hlt : i < 32#usize := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step*
      refine ⟨a, i2, rfl, by scalar_tac, fun k hk => ?_⟩
      by_cases hki : k = i.val
      · subst hki
        have hlt1 : i.val < i2.val := by scalar_tac
        simp [a_post, Array.set_val_eq, i1_post, hlt1]
      · have h1 := hinv k hk
        have hiff : k < i2.val ↔ k < i.val := by scalar_tac
        simp [a_post, Array.set_val_eq, List.getElem_set_ne (Ne.symm hki), h1, hiff]
    apply WP.spec_bind hbody
    intro r ⟨blk1, i1, hr, hi1, hinv1⟩
    rw [hr]
    exact ih i1 blk1 (by omega) hinv1

private theorem loop1_fill_lanes_spec (word : U64) (w : Usize) (hw : w.val < 25) :
    ∀ (rem : Nat) (lane : Usize) (lanes : Aeneas.Std.Array (Aeneas.Std.Array U64 8#usize) 25#usize),
      lane.val + rem = 8 →
      ml_dsa.sampling.parallel.shake128_init_8_lanes_loop1_loop0 lanes w word lane ⦃ out =>
        (∀ w' (hw' : w' < 25), w' ≠ w.val →
          out.val[w']'(by rw [out.property]; exact hw') = lanes.val[w']'(by rw [lanes.property]; exact hw')) ∧
        (∀ l (hl : l < 8),
          (out.val[w.val]'(by rw [out.property]; exact hw)).val[l]'(by rw [(out.val[w.val]'(by rw [out.property]; exact hw)).property]; exact hl) =
            if lane.val ≤ l then word
            else (lanes.val[w.val]'(by rw [lanes.property]; exact hw)).val[l]'(by rw [(lanes.val[w.val]'(by rw [lanes.property]; exact hw)).property]; exact hl)) ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro lane lanes hlane
    unfold ml_dsa.sampling.parallel.shake128_init_8_lanes_loop1_loop0 loop
      ml_dsa.sampling.parallel.shake128_init_8_lanes_loop1_loop0.body
    have hge : ¬(lane < 8#usize) := by scalar_tac
    simp only [hge, ↓reduceIte]
    step*
  | succ rem ih =>
    intro lane lanes hlane
    unfold ml_dsa.sampling.parallel.shake128_init_8_lanes_loop1_loop0 loop
    have hbody : ml_dsa.sampling.parallel.shake128_init_8_lanes_loop1_loop0.body w word lanes lane ⦃ r =>
        ∃ lanes1 lane1, r = .cont (lanes1, lane1) ∧ lane1.val = lane.val + 1 ∧
          (∀ w' (hw' : w' < 25), w' ≠ w.val →
            lanes1.val[w']'(by rw [lanes1.property]; exact hw') = lanes.val[w']'(by rw [lanes.property]; exact hw')) ∧
          (∀ l (hl : l < 8),
            (lanes1.val[w.val]'(by rw [lanes1.property]; exact hw)).val[l]'(by rw [(lanes1.val[w.val]'(by rw [lanes1.property]; exact hw)).property]; exact hl) =
              if l = lane.val then word
              else (lanes.val[w.val]'(by rw [lanes.property]; exact hw)).val[l]'(by rw [(lanes.val[w.val]'(by rw [lanes.property]; exact hw)).property]; exact hl)) ⦄ := by
      unfold ml_dsa.sampling.parallel.shake128_init_8_lanes_loop1_loop0.body
      have hlt : lane < 8#usize := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step*
      refine ⟨_, lane1, rfl, by scalar_tac, fun w' hw' hww' => ?_, fun l hl => ?_⟩
      · simp_all [Array.set_val_eq, List.getElem_set_ne (Ne.symm hww')]
      · by_cases hll : l = lane.val
        · subst hll; simp_all [Array.set_val_eq]
        · simp_all [Array.set_val_eq, List.getElem_set_ne (Ne.symm hll)]
    apply WP.spec_bind hbody
    intro r ⟨lanes1, lane1, hr, hlane1, hne1, heq1⟩
    rw [hr]
    change ml_dsa.sampling.parallel.shake128_init_8_lanes_loop1_loop0 lanes1 w word lane1 ⦃ _ ⦄
    step with ih lane1 lanes1 (by omega) as ⟨out, hne, heq⟩
    refine ⟨fun w' hw' hww' => (hne w' hw' hww').trans (hne1 w' hw' hww'), fun l hl => ?_⟩
    rw [heq l hl]
    by_cases hll : l = lane.val
    · subst hll; simp only [show ¬(lane1.val ≤ lane.val) by omega, show lane.val ≤ lane.val by omega, ↓reduceIte]; simpa using heq1 lane.val hl
    · by_cases hltl : lane.val < l
      · simp [show lane1.val ≤ l by omega, show lane.val ≤ l by omega]
      · simp [show ¬(lane1.val ≤ l) by omega, show ¬(lane.val ≤ l) by omega, heq1 l hl, hll]

private theorem loop1_words_spec (rho : Aeneas.Std.Array U8 32#usize)
    (blk : Aeneas.Std.Array U8 168#usize)
    (hblk : ∀ k (hk : k < 168), blk.val[k]'(by rw [blk.property]; exact hk) = shake128BlockByte rho 0#u8 0#u8 k) :
    ∀ (rem : Nat) (w : Usize) (lanes : Aeneas.Std.Array (Aeneas.Std.Array U64 8#usize) 25#usize),
      w.val + rem = 21 →
      (∀ w' (hw' : w' < 25) (l : Nat) (hl : l < 8),
        (lanes.val[w']'(by rw [lanes.property]; exact hw')).val[l]'(by rw [(lanes.val[w']'(by rw [lanes.property]; exact hw')).property]; exact hl) =
          if w' < w.val then shake128StateWord rho 0#u8 0#u8 w' else 0#u64) →
      ml_dsa.sampling.parallel.shake128_init_8_lanes_loop1 blk lanes w ⦃ out =>
        ∀ w' (hw' : w' < 25) (l : Nat) (hl : l < 8),
          (out.val[w']'(by rw [out.property]; exact hw')).val[l]'(by rw [(out.val[w']'(by rw [out.property]; exact hw')).property]; exact hl) =
            shake128StateWord rho 0#u8 0#u8 w' ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro w lanes hw hinv
    unfold ml_dsa.sampling.parallel.shake128_init_8_lanes_loop1 loop
      ml_dsa.sampling.parallel.shake128_init_8_lanes_loop1.body
    have hge : ¬(w < 21#usize) := by scalar_tac
    simp only [hge, ↓reduceIte]
    step*
    intro w' hw' l hl
    rw [hinv w' hw' l hl]; unfold shake128StateWord
    by_cases hlt : w' < 21 <;> simp [hlt, show w.val = 21 by omega]
  | succ rem ih =>
    intro w lanes hw hinv
    unfold ml_dsa.sampling.parallel.shake128_init_8_lanes_loop1 loop
    have hbody : ml_dsa.sampling.parallel.shake128_init_8_lanes_loop1.body blk lanes w ⦃ r =>
        ∃ lanes1 w1, r = .cont (lanes1, w1) ∧ w1.val = w.val + 1 ∧
          ∀ w' (hw' : w' < 25) (l : Nat) (hl : l < 8),
            (lanes1.val[w']'(by rw [lanes1.property]; exact hw')).val[l]'(by rw [(lanes1.val[w']'(by rw [lanes1.property]; exact hw')).property]; exact hl) =
              if w' < w1.val then shake128StateWord rho 0#u8 0#u8 w' else 0#u64 ⦄ := by
      unfold ml_dsa.sampling.parallel.shake128_init_8_lanes_loop1.body
      have hlt : w < 21#usize := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step*
      have hfill := loop1_fill_lanes_spec word w (by scalar_tac) 8 0#usize lanes (by decide)
      step with hfill as ⟨lanes1, hne1, heq1⟩
      step*
      refine ⟨lanes1, w1, rfl, by scalar_tac, fun w' hw' l hl => ?_⟩
      by_cases hww' : w' = w.val
      · subst hww'
        rw [heq1 l hl]
        simp only [Nat.zero_le, ↓reduceIte, show w.val < w1.val by scalar_tac]
        unfold shake128StateWord
        simp only [show w.val < 21 by omega, ↓reduceIte]
        have hb0 := hblk (8 * w.val) (by omega)
        have hb1 := hblk (8 * w.val + 1) (by omega)
        have hb2 := hblk (8 * w.val + 2) (by omega)
        have hb3 := hblk (8 * w.val + 3) (by omega)
        have hb4 := hblk (8 * w.val + 4) (by omega)
        have hb5 := hblk (8 * w.val + 5) (by omega)
        have hb6 := hblk (8 * w.val + 6) (by omega)
        have hb7 := hblk (8 * w.val + 7) (by omega)
        apply u64_ext
        rw [word_post]
        simp only [core.num.U64.from_le_bytes]
        congr 1; congr 1; congr 1
        simp [Array.make, i1_post, i3_post, i5_post, i7_post, i9_post, i11_post, i13_post, i15_post,
              i_post, i2_post, i4_post, i6_post, i8_post, i10_post, i12_post, i14_post,
              hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
      · rw [hne1 w' hw' hww', hinv w' hw' l hl]
        by_cases h1 : w' < w.val <;> simp [h1, show w' < w1.val ↔ w' < w.val by scalar_tac]
    apply WP.spec_bind hbody
    intro r ⟨lanes1, w1, hr, hw1, hinv1⟩
    rw [hr]
    exact ih w1 lanes1 (by omega) hinv1

private theorem loop1_serial_words_spec (rho : Aeneas.Std.Array U8 32#usize) (n0 n1 : U8)
    (blk : Aeneas.Std.Array U8 168#usize)
    (hblk : ∀ k (hk : k < 168), blk.val[k]'(by rw [blk.property]; exact hk) = shake128BlockByte rho n0 n1 k) :
    ∀ (rem : Nat) (w : Usize) (st : Aeneas.Std.Array U64 25#usize),
      w.val + rem = 21 →
      (∀ w' (hw' : w' < 25),
        st.val[w']'(by rw [st.property]; exact hw') =
          if w' < w.val then shake128StateWord rho n0 n1 w' else 0#u64) →
      ml_dsa.sampling.parallel.shake128_init_1_serial_loop1 blk st w ⦃ out =>
        ∀ w' (hw' : w' < 25),
          out.val[w']'(by rw [out.property]; exact hw') = shake128StateWord rho n0 n1 w' ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro w st hw hinv
    unfold ml_dsa.sampling.parallel.shake128_init_1_serial_loop1 loop
      ml_dsa.sampling.parallel.shake128_init_1_serial_loop1.body
    have hge : ¬(w < 21#usize) := by scalar_tac
    simp only [hge, ↓reduceIte]
    step*
    intro w' hw'
    rw [hinv w' hw']; unfold shake128StateWord
    by_cases hlt : w' < 21 <;> simp [hlt, show w.val = 21 by omega]
  | succ rem ih =>
    intro w st hw hinv
    unfold ml_dsa.sampling.parallel.shake128_init_1_serial_loop1 loop
    have hbody : ml_dsa.sampling.parallel.shake128_init_1_serial_loop1.body blk st w ⦃ r =>
        ∃ st1 w1, r = .cont (st1, w1) ∧ w1.val = w.val + 1 ∧
          ∀ w' (hw' : w' < 25),
            st1.val[w']'(by rw [st1.property]; exact hw') =
              if w' < w1.val then shake128StateWord rho n0 n1 w' else 0#u64 ⦄ := by
      unfold ml_dsa.sampling.parallel.shake128_init_1_serial_loop1.body
      have hlt : w < 21#usize := by scalar_tac
      simp only [hlt, ↓reduceIte]
      step*
      refine ⟨a, w1, rfl, by scalar_tac, fun w' hw' => ?_⟩
      by_cases hww' : w' = w.val
      · subst hww'
        simp only [show w.val < w1.val by scalar_tac, ↓reduceIte, a_post, Array.set_val_eq, List.getElem_set_self]
        unfold shake128StateWord
        simp only [show w.val < 21 by omega, ↓reduceIte]
        have hb0 := hblk (8 * w.val) (by omega)
        have hb1 := hblk (8 * w.val + 1) (by omega)
        have hb2 := hblk (8 * w.val + 2) (by omega)
        have hb3 := hblk (8 * w.val + 3) (by omega)
        have hb4 := hblk (8 * w.val + 4) (by omega)
        have hb5 := hblk (8 * w.val + 5) (by omega)
        have hb6 := hblk (8 * w.val + 6) (by omega)
        have hb7 := hblk (8 * w.val + 7) (by omega)
        apply u64_ext
        rw [i16_post]
        simp only [core.num.U64.from_le_bytes]
        congr 1; congr 1; congr 1
        simp [Array.make, i1_post, i3_post, i5_post, i7_post, i9_post, i11_post, i13_post, i15_post,
              i_post, i2_post, i4_post, i6_post, i8_post, i10_post, i12_post, i14_post,
              hb0, hb1, hb2, hb3, hb4, hb5, hb6, hb7]
      · have hprev := hinv w' hw'
        have hiff : w' < w1.val ↔ w' < w.val := by scalar_tac
        simp [a_post, Array.set_val_eq, List.getElem_set_ne (Ne.symm hww'), hprev, hiff]
    apply WP.spec_bind hbody
    intro r ⟨st1, w1, hr, hw1, hinv1⟩
    rw [hr]
    exact ih w1 st1 (by omega) hinv1

private theorem loop2_xor_nonces_spec
    (rho : Aeneas.Std.Array U8 32#usize)
    (nonces : Aeneas.Std.Array (Aeneas.Std.Array U8 2#usize) 8#usize) :
    ∀ (rem : Nat) (lane : Usize) (lanes : Aeneas.Std.Array (Aeneas.Std.Array U64 8#usize) 25#usize),
      lane.val + rem = 8 →
      (∀ w' (hw' : w' < 25) (l : Nat) (hl : l < 8),
        let nc := nonces.val[l]'(by rw [nonces.property]; exact hl)
        let n0 := nc.val[0]'(by rw [nc.property]; decide)
        let n1 := nc.val[1]'(by rw [nc.property]; decide)
        (lanes.val[w']'(by rw [lanes.property]; exact hw')).val[l]'(by rw [(lanes.val[w']'(by rw [lanes.property]; exact hw')).property]; exact hl) =
        if l < lane.val then shake128StateWord rho n0 n1 w'
        else shake128StateWord rho 0#u8 0#u8 w') →
      ml_dsa.sampling.parallel.shake128_init_8_lanes_loop2 nonces lanes lane ⦃ out =>
        ∀ w' (hw' : w' < 25) (l : Nat) (hl : l < 8),
        let nc := nonces.val[l]'(by rw [nonces.property]; exact hl)
        let n0 := nc.val[0]'(by rw [nc.property]; decide)
        let n1 := nc.val[1]'(by rw [nc.property]; decide)
        (out.val[w']'(by rw [out.property]; exact hw')).val[l]'(by rw [(out.val[w']'(by rw [out.property]; exact hw')).property]; exact hl) =
          shake128StateWord rho n0 n1 w' ⦄ := by
  intro rem
  induction rem with
  | zero =>
    intro lane lanes hlane hinv
    unfold ml_dsa.sampling.parallel.shake128_init_8_lanes_loop2 loop
      ml_dsa.sampling.parallel.shake128_init_8_lanes_loop2.body
    have hge : ¬(lane < 8#usize) := by scalar_tac
    simp only [hge, ↓reduceIte]
    step*
  | succ rem ih =>
    intro lane lanes hlane hinv
    unfold ml_dsa.sampling.parallel.shake128_init_8_lanes_loop2 loop
    have hbody : ml_dsa.sampling.parallel.shake128_init_8_lanes_loop2.body nonces lanes lane ⦃ r =>
        ∃ lanes1 lane1, r = .cont (lanes1, lane1) ∧ lane1.val = lane.val + 1 ∧
        ∀ w' (hw' : w' < 25) (l : Nat) (hl : l < 8),
          let nc := nonces.val[l]'(by rw [nonces.property]; exact hl)
          let n0 := nc.val[0]'(by rw [nc.property]; decide)
          let n1 := nc.val[1]'(by rw [nc.property]; decide)
          (lanes1.val[w']'(by rw [lanes1.property]; exact hw')).val[l]'(by rw [(lanes1.val[w']'(by rw [lanes1.property]; exact hw')).property]; exact hl) =
            if l < lane1.val then shake128StateWord rho n0 n1 w'
            else shake128StateWord rho 0#u8 0#u8 w' ⦄ := by
      unfold ml_dsa.sampling.parallel.shake128_init_8_lanes_loop2.body
      have hlt : lane < 8#usize := by scalar_tac
      simp only [hlt, ↓reduceIte]
      simp only [lift, bind_tc_ok]
      step*
      refine ⟨_, lane1, rfl, by scalar_tac, fun w' hw' l hl => ?_⟩
      by_cases hw4 : w' = 4
      · subst hw4
        by_cases hll : l = lane.val
        · subst hll
          simp only [show lane.val < lane1.val by scalar_tac, ↓reduceIte]
          have hbase := hinv 4 (by decide) lane.val (by omega)
          simp only [show ¬(lane.val < lane.val) by omega, ↓reduceIte] at hbase
          have hbase4 : shake128StateWord rho 0#u8 0#u8 4 =
              core.num.U64.from_le_bytes (Array.make 8#usize [0#u8, 0#u8, 31#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]) := by
            unfold shake128StateWord shake128BlockByte; simp
          have htarget4 :
              let nc := nonces.val[lane.val]'(by rw [nonces.property]; omega)
              shake128StateWord rho (nc.val[0]'(by rw [nc.property]; decide)) (nc.val[1]'(by rw [nc.property]; decide)) 4 =
              core.num.U64.from_le_bytes (Array.make 8#usize [nc.val[0]'(by rw [nc.property]; decide), nc.val[1]'(by rw [nc.property]; decide), 31#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8]) := by
            dsimp only; unfold shake128StateWord shake128BlockByte; simp
          rw [htarget4, ← u64_from_le_bytes_word4_xor]
          apply u64_ext
          simp_all [Array.set_val_eq]
        · have hprev := hinv 4 (by decide) l hl
          have hiff : l < lane1.val ↔ l < lane.val := by scalar_tac
          simp_all [Array.set_val_eq, List.getElem_set_ne (Ne.symm hll)]
      · have hprev := hinv w' hw' l hl
        have hsame : shake128StateWord rho
            ((nonces.val[l]'(by rw [nonces.property]; exact hl)).val[0]'(by rw [(nonces.val[l]'(by rw [nonces.property]; exact hl)).property]; decide))
            ((nonces.val[l]'(by rw [nonces.property]; exact hl)).val[1]'(by rw [(nonces.val[l]'(by rw [nonces.property]; exact hl)).property]; decide))
            w' = shake128StateWord rho 0#u8 0#u8 w' := by
          by_cases hw21 : w' < 21
          · simp only [shake128StateWord, hw21, ↓reduceIte]
            have hb : ∀ d, d < 8 → shake128BlockByte rho
                ((nonces.val[l]'(by rw [nonces.property]; exact hl)).val[0]'(by rw [(nonces.val[l]'(by rw [nonces.property]; exact hl)).property]; decide))
                ((nonces.val[l]'(by rw [nonces.property]; exact hl)).val[1]'(by rw [(nonces.val[l]'(by rw [nonces.property]; exact hl)).property]; decide))
                (8 * w' + d) = shake128BlockByte rho 0#u8 0#u8 (8 * w' + d) := by
              intro d hd; unfold shake128BlockByte
              split_ifs <;> first | rfl | omega
            have h0 := hb 0 (by decide); simp only [Nat.add_zero] at h0
            rw [h0, hb 1 (by decide), hb 2 (by decide), hb 3 (by decide),
                hb 4 (by decide), hb 5 (by decide), hb 6 (by decide), hb 7 (by decide)]
          · simp [shake128StateWord, hw21]
        simp_all [Array.set_val_eq, List.getElem_set_ne (Ne.symm hw4)]
    apply WP.spec_bind hbody
    intro r ⟨lanes1, lane1, hr, hlane1, hinv1⟩
    rw [hr]
    exact ih lane1 lanes1 (by omega) hinv1

/-- **Live MIR spec of 8-way parallel SHAKE128 absorb:**
    for any 32-byte seed `rho` and 8 nonces `nonces`, `ml_dsa_parallel_shake128_init_8`
    populates every `lanes[w][l]` with `shake128StateWord rho n0 n1 w`. -/
theorem shake128_init_8_lanes_spec
    (rho : Aeneas.Std.Array U8 32#usize)
    (nonces : Aeneas.Std.Array (Aeneas.Std.Array U8 2#usize) 8#usize) :
    ml_dsa_parallel_shake128_init_8 rho nonces ⦃ lanes =>
      ∀ (w : Fin 25) (l : Fin 8),
        let nc := nonces.val[l.val]'(by rw [nonces.property]; exact l.isLt)
        let n0 := nc.val[0]'(by rw [nc.property]; decide)
        let n1 := nc.val[1]'(by rw [nc.property]; decide)
        (lanes.val[w.val]'(by rw [lanes.property]; exact w.isLt)).val[l.val]'(by rw [(lanes.val[w.val]'(by rw [lanes.property]; exact w.isLt)).property]; exact l.isLt) =
          shake128StateWord rho n0 n1 w.val ⦄ := by
  unfold ml_dsa_parallel_shake128_init_8 ml_dsa.proof_harness.parallel_shake128_init_8_lanes
    ml_dsa.sampling.parallel.shake128_init_8_lanes
  have hl0 := loop0_copy_rho_spec rho 32 0#usize (Array.repeat 168#usize 0#u8) (by decide)
    (fun k hk => by simp only [show ¬(k < (0#usize).val) by scalar_tac, ↓reduceIte]; exact array_repeat_getElem (n := 168#usize) 0#u8 k (by scalar_tac))
  step with hl0 as ⟨sb1, hsb1⟩
  step*
  have ha_spec : ∀ k (hk : k < 168), a.val[k]'(by rw [a.property]; exact hk) = shake128BlockByte rho 0#u8 0#u8 k := by
    intro k hk
    unfold shake128BlockByte
    by_cases h167 : k = 167
    · subst h167
      have h0 := hsb1 167 (by decide); simp at h0
      have hi_val : i = 0#u8 := by
        simp [i_post, seed_block2_post, Array.set_val_eq, h0]
      have hi1_val : i1 = 128#u8 := by
        apply u8_ext; simp only [i1_post1, hi_val]; decide
      simp [a_post, Array.set_val_eq, hi1_val]
    · by_cases h34 : k = 34
      · subst h34; simp [a_post, seed_block2_post, Array.set_val_eq]
      · have h0 := hsb1 k hk
        simp only [a_post, seed_block2_post, Array.set_val_eq,
                   List.getElem_set_ne (show (167#usize).val ≠ k by simp; omega),
                   List.getElem_set_ne (show (34#usize).val ≠ k by simp; omega), h0]
        by_cases h32 : k < 32
        · simp [h32]
        · by_cases h32e : k = 32
          · subst h32e; simp
          · by_cases h33e : k = 33
            · subst h33e; simp
            · simp [h32, h32e, h33e, h34, h167]
  have hl1 := loop1_words_spec rho a ha_spec 21 0#usize (Array.repeat 25#usize (Array.repeat 8#usize 0#u64)) (by decide)
    (fun w' hw' l hl => by
      simp only [show ¬(w' < (0#usize).val) by scalar_tac, ↓reduceIte]
      have h1 : (Array.repeat 25#usize (Array.repeat 8#usize 0#u64)).val[w']'(by rw [(Array.repeat 25#usize (Array.repeat 8#usize 0#u64)).property]; exact hw') = Array.repeat 8#usize 0#u64 :=
        array_repeat_getElem (n := 25#usize) (Array.repeat 8#usize 0#u64) w' (by scalar_tac)
      simp only [h1]
      exact array_repeat_getElem (n := 8#usize) 0#u64 l (by scalar_tac))
  step with hl1 as ⟨lanes1, hlanes1⟩
  have hl2 := loop2_xor_nonces_spec rho nonces 8 0#usize lanes1 (by decide)
    (fun w' hw' l hl => by simpa using hlanes1 w' hw' l hl)
  step with hl2 as ⟨out, hout⟩
  exact hout _ (Fin.isLt _) _ (Fin.isLt _)

/-- **Live MIR spec of serial SHAKE128 absorb:**
    for any 32-byte seed `rho` and 2-byte nonce `nc`, `ml_dsa_parallel_shake128_init_1`
    populates every `serial[w]` with `shake128StateWord rho nc[0] nc[1] w`. -/
theorem shake128_init_1_serial_spec
    (rho : Aeneas.Std.Array U8 32#usize)
    (nc : Aeneas.Std.Array U8 2#usize) :
    ml_dsa_parallel_shake128_init_1 rho nc ⦃ serial =>
      ∀ (w : Fin 25),
        serial.val[w.val]'(by rw [serial.property]; exact w.isLt) =
          shake128StateWord rho
            (nc.val[0]'(by rw [nc.property]; decide))
            (nc.val[1]'(by rw [nc.property]; decide)) w.val ⦄ := by
  unfold ml_dsa_parallel_shake128_init_1 ml_dsa.proof_harness.parallel_shake128_init_1_serial
    ml_dsa.sampling.parallel.shake128_init_1_serial
  have hl0 := loop0_serial_copy_rho_spec rho 32 0#usize (Array.repeat 168#usize 0#u8) (by decide)
    (fun k hk => by simp only [show ¬(k < (0#usize).val) by scalar_tac, ↓reduceIte]; exact array_repeat_getElem (n := 168#usize) 0#u8 k (by scalar_tac))
  step with hl0 as ⟨b1, hb1⟩
  step*
  set n0 := nc.val[0]'(by rw [nc.property]; decide)
  set n1 := nc.val[1]'(by rw [nc.property]; decide)
  have ha_spec : ∀ k (hk : k < 168), a.val[k]'(by rw [a.property]; exact hk) = shake128BlockByte rho n0 n1 k := by
    intro k hk
    unfold shake128BlockByte
    by_cases h167 : k = 167
    · subst h167
      have h0 := hb1 167 (by decide); simp at h0
      have hi2_val : i2 = 0#u8 := by
        simp [i2_post, block4_post, block3_post, block2_post, Array.set_val_eq, h0]
      have hi3_val : i3 = 128#u8 := by
        apply u8_ext; simp only [i3_post1, hi2_val]; decide
      simp [a_post, Array.set_val_eq, hi3_val]
    · by_cases h34 : k = 34
      · subst h34; simp [a_post, block4_post, Array.set_val_eq]
      · by_cases h33 : k = 33
        · subst h33; simp [a_post, block4_post, block3_post, i1_post, n1, Array.set_val_eq]
        · by_cases h32 : k = 32
          · subst h32; simp [a_post, block4_post, block3_post, block2_post, i_post, n0, Array.set_val_eq]
          · have h0 := hb1 k hk
            simp only [a_post, block4_post, block3_post, block2_post, Array.set_val_eq,
                       List.getElem_set_ne (show (167#usize).val ≠ k by simp; omega),
                       List.getElem_set_ne (show (34#usize).val ≠ k by simp; omega),
                       List.getElem_set_ne (show (33#usize).val ≠ k by simp; omega),
                       List.getElem_set_ne (show (32#usize).val ≠ k by simp; omega), h0]
            by_cases hlt32 : k < 32 <;> simp [hlt32, h32, h33, h34, h167]
  have hl1 := loop1_serial_words_spec rho n0 n1 a ha_spec 21 0#usize (Array.repeat 25#usize 0#u64) (by decide)
    (fun w' hw' => by simp only [show ¬(w' < (0#usize).val) by scalar_tac, ↓reduceIte]; exact array_repeat_getElem (n := 25#usize) 0#u64 w' (by scalar_tac))
  step with hl1 as ⟨out, hout⟩
  exact hout _ (Fin.isLt _)

/-- One 8-lane row of a lane-independent 8-way Keccak permutation `f1600` at word `wordBase + w`. -/
def parShakeRow
    (lanes : Aeneas.Std.Array (Aeneas.Std.Array U64 8#usize) 25#usize)
    (f1600 : (Fin 25 → U64) → (Fin 25 → U64))
    (wordBase w : Nat) (hw : wordBase + w < 25) : __m512i :=
  ⟨packLanes 512 64 8 fun j =>
    if hj : j < 8 then
      (f1600 (fun idx =>
        (lanes.val[idx.val]'(by rw [lanes.property]; exact idx.isLt)).val[j]'(by
          rw [(lanes.val[idx.val]'(by rw [lanes.property]; exact idx.isLt)).property]; exact hj))
        ⟨wordBase + w, hw⟩).bv
    else 0#64⟩

/-- **Live MIR equivalence of 8-way parallel vs serial SHAKE128 absorb + AVX-512F 8×8 transpose:**
    running the live extracted `ml_dsa_parallel_shake128_init_8`, applying any lane-independent
    Keccak permutation `f1600`, and transposing with live extracted `ml_dsa_avx512_transpose_8x8`
    produces the exact same 64-byte squeezed word block for every lane `l < 8` as running the
    live extracted serial `ml_dsa_parallel_shake128_init_1` + `f1600` on `nonces[l]`. -/
theorem parallel_expand_a_8_equiv_serial
    (rho : Aeneas.Std.Array U8 32#usize)
    (nonces : Aeneas.Std.Array (Aeneas.Std.Array U8 2#usize) 8#usize)
    (f1600 : (Fin 25 → U64) → (Fin 25 → U64))
    (wordBase : Nat) (hwb : wordBase + 8 ≤ 25)
    (hfeat : target_feature_enabled "avx512f" = true)
    (l : Fin 8) :
    (do
      let lanes ← ml_dsa_parallel_shake128_init_8 rho nonces
      let parRows := Array.make 8#usize [
        parShakeRow lanes f1600 wordBase 0 (by omega),
        parShakeRow lanes f1600 wordBase 1 (by omega),
        parShakeRow lanes f1600 wordBase 2 (by omega),
        parShakeRow lanes f1600 wordBase 3 (by omega),
        parShakeRow lanes f1600 wordBase 4 (by omega),
        parShakeRow lanes f1600 wordBase 5 (by omega),
        parShakeRow lanes f1600 wordBase 6 (by omega),
        parShakeRow lanes f1600 wordBase 7 (by omega)
      ]
      let out ← ml_dsa_avx512_transpose_8x8 parRows
      let serial ← ml_dsa_parallel_shake128_init_1 rho (nonces.val[l.val]'(by rw [nonces.property]; exact l.isLt))
      ok (out, serial))
    ⦃ res =>
      ∀ (w : Fin 8),
        getLane (res.1.val[l.val]'(by rw [res.1.property]; exact l.isLt)).bits 64 w.val =
        (f1600 (fun idx => res.2.val[idx.val]'(by rw [res.2.property]; exact idx.isLt))
          ⟨wordBase + w.val, by omega⟩).bv ⦄ := by
  step with shake128_init_8_lanes_spec rho nonces as ⟨lanes, hlanes⟩
  step with transpose_8x8_regs_equiv_serial _ hfeat as ⟨out, hout⟩
  step with shake128_init_1_serial_spec rho (nonces.val[l.val]'(by rw [nonces.property]; exact l.isLt)) as ⟨serial, hserial⟩
  intro w
  rw [hout l w]
  have hrow :
      getLane ((Array.make 8#usize [
        parShakeRow lanes f1600 wordBase 0 (by omega),
        parShakeRow lanes f1600 wordBase 1 (by omega),
        parShakeRow lanes f1600 wordBase 2 (by omega),
        parShakeRow lanes f1600 wordBase 3 (by omega),
        parShakeRow lanes f1600 wordBase 4 (by omega),
        parShakeRow lanes f1600 wordBase 5 (by omega),
        parShakeRow lanes f1600 wordBase 6 (by omega),
        parShakeRow lanes f1600 wordBase 7 (by omega)
      ]).val[w.val]'(by simp [Array.make])).bits 64 l.val =
      (f1600 (fun idx =>
        (lanes.val[idx.val]'(by rw [lanes.property]; exact idx.isLt)).val[l.val]'(by
          rw [(lanes.val[idx.val]'(by rw [lanes.property]; exact idx.isLt)).property]; exact l.isLt))
        ⟨wordBase + w.val, by omega⟩).bv := by
    fin_cases w <;> simp [Array.make, parShakeRow, getLane64_packLanes _ l.isLt, l.isLt]
  rw [hrow]
  congr 1; congr 1
  funext idx
  simp [hlanes idx l, hserial idx]

end MlDsaAvx512
