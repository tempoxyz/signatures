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

/-! ## 3. Concrete FIPS 202 Keccak-f[1600] permutation (24 rounds of θ, ρ, π, χ, ι) -/

/-- Lane index `x + 5 * y` in the 5×5 Keccak-f[1600] state array (FIPS 202 §3.1.2). -/
def keccakIdx (x y : Nat) : Fin 25 :=
  ⟨(x % 5) + 5 * (y % 5), by omega⟩

/-- FIPS 202 Table 2 ρ rotation offsets indexed by `x + 5 * y`. -/
def keccakRhoOffset (i : Fin 25) : Nat :=
  match i.val with
  | 0  => 0  | 1  => 1  | 2  => 62 | 3  => 28 | 4  => 27
  | 5  => 36 | 6  => 44 | 7  => 6  | 8  => 55 | 9  => 20
  | 10 => 3  | 11 => 10 | 12 => 43 | 13 => 25 | 14 => 39
  | 15 => 41 | 16 => 45 | 17 => 15 | 18 => 21 | 19 => 8
  | 20 => 18 | 21 => 2  | 22 => 61 | 23 => 56 | _  => 14

/-- FIPS 202 §3.2.5 Keccak-f[1600] 24 round constants `RC[0..23]`. -/
def keccakRC (r : Fin 24) : BitVec 64 :=
  match r.val with
  | 0  => 0x0000000000000001#64 | 1  => 0x0000000000008082#64
  | 2  => 0x800000000000808A#64 | 3  => 0x8000000080008000#64
  | 4  => 0x000000000000808B#64 | 5  => 0x0000000080000001#64
  | 6  => 0x8000000080008081#64 | 7  => 0x8000000000008009#64
  | 8  => 0x000000000000008A#64 | 9  => 0x0000000000000088#64
  | 10 => 0x0000000080008009#64 | 11 => 0x000000008000000A#64
  | 12 => 0x000000008000808B#64 | 13 => 0x800000000000008B#64
  | 14 => 0x8000000000008089#64 | 15 => 0x8000000000008003#64
  | 16 => 0x8000000000008002#64 | 17 => 0x8000000000000080#64
  | 18 => 0x000000000000800A#64 | 19 => 0x800000008000000A#64
  | 20 => 0x8000000080008081#64 | 21 => 0x8000000000008080#64
  | 22 => 0x0000000080000001#64 | _  => 0x8000000080008008#64

/-- Unboxed 25-lane Keccak-f[1600] state over an arbitrary lane type `α` (O(1) kernel reduction). -/
structure KeccakVec (α : Type) where
  (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 : α)
  deriving DecidableEq

/-- Look up lane `i : Fin 25` in a `KeccakVec`. -/
def KeccakVec.get {α : Type} (s : KeccakVec α) (i : Fin 25) : α :=
  match i.val with
  | 0 => s.a0 | 1 => s.a1 | 2 => s.a2 | 3 => s.a3 | 4 => s.a4
  | 5 => s.a5 | 6 => s.a6 | 7 => s.a7 | 8 => s.a8 | 9 => s.a9
  | 10 => s.a10 | 11 => s.a11 | 12 => s.a12 | 13 => s.a13 | 14 => s.a14
  | 15 => s.a15 | 16 => s.a16 | 17 => s.a17 | 18 => s.a18 | 19 => s.a19
  | 20 => s.a20 | 21 => s.a21 | 22 => s.a22 | 23 => s.a23 | _ => s.a24

/-- Build a `KeccakVec` from a lane function `Fin 25 → α`. -/
def KeccakVec.ofFn {α : Type} (f : Fin 25 → α) : KeccakVec α :=
  ⟨f ⟨0, by omega⟩, f ⟨1, by omega⟩, f ⟨2, by omega⟩, f ⟨3, by omega⟩, f ⟨4, by omega⟩,
   f ⟨5, by omega⟩, f ⟨6, by omega⟩, f ⟨7, by omega⟩, f ⟨8, by omega⟩, f ⟨9, by omega⟩,
   f ⟨10, by omega⟩, f ⟨11, by omega⟩, f ⟨12, by omega⟩, f ⟨13, by omega⟩, f ⟨14, by omega⟩,
   f ⟨15, by omega⟩, f ⟨16, by omega⟩, f ⟨17, by omega⟩, f ⟨18, by omega⟩, f ⟨19, by omega⟩,
   f ⟨20, by omega⟩, f ⟨21, by omega⟩, f ⟨22, by omega⟩, f ⟨23, by omega⟩, f ⟨24, by omega⟩⟩

private theorem KeccakVec.get_ofFn {α : Type} (f : Fin 25 → α) (i : Fin 25) :
    (KeccakVec.ofFn f).get i = f i := by
  fin_cases i <;> rfl

/-- FIPS 202 §3.2.1 θ step on a 25-lane `BitVec 64` state. -/
def keccakTheta (A : KeccakVec (BitVec 64)) : KeccakVec (BitVec 64) :=
  let c0 := A.get (keccakIdx 0 0) ^^^ A.get (keccakIdx 0 1) ^^^ A.get (keccakIdx 0 2) ^^^ A.get (keccakIdx 0 3) ^^^ A.get (keccakIdx 0 4)
  let c1 := A.get (keccakIdx 1 0) ^^^ A.get (keccakIdx 1 1) ^^^ A.get (keccakIdx 1 2) ^^^ A.get (keccakIdx 1 3) ^^^ A.get (keccakIdx 1 4)
  let c2 := A.get (keccakIdx 2 0) ^^^ A.get (keccakIdx 2 1) ^^^ A.get (keccakIdx 2 2) ^^^ A.get (keccakIdx 2 3) ^^^ A.get (keccakIdx 2 4)
  let c3 := A.get (keccakIdx 3 0) ^^^ A.get (keccakIdx 3 1) ^^^ A.get (keccakIdx 3 2) ^^^ A.get (keccakIdx 3 3) ^^^ A.get (keccakIdx 3 4)
  let c4 := A.get (keccakIdx 4 0) ^^^ A.get (keccakIdx 4 1) ^^^ A.get (keccakIdx 4 2) ^^^ A.get (keccakIdx 4 3) ^^^ A.get (keccakIdx 4 4)
  let d0 := c4 ^^^ c1.rotateLeft 1
  let d1 := c0 ^^^ c2.rotateLeft 1
  let d2 := c1 ^^^ c3.rotateLeft 1
  let d3 := c2 ^^^ c4.rotateLeft 1
  let d4 := c3 ^^^ c0.rotateLeft 1
  KeccakVec.ofFn fun i =>
    let d := match i.val % 5 with | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3 | _ => d4
    A.get i ^^^ d

/-- FIPS 202 §3.2.2 ρ step on a 25-lane `BitVec 64` state. -/
def keccakRho (A : KeccakVec (BitVec 64)) : KeccakVec (BitVec 64) :=
  KeccakVec.ofFn fun i => (A.get i).rotateLeft (keccakRhoOffset i)

/-- FIPS 202 §3.2.3 π step on a 25-lane `BitVec 64` state: `A'[x, y] = A[(x + 3y) mod 5, x]`. -/
def keccakPi (A : KeccakVec (BitVec 64)) : KeccakVec (BitVec 64) :=
  KeccakVec.ofFn fun i =>
    let x := i.val % 5
    let y := i.val / 5
    A.get (keccakIdx ((x + 3 * y) % 5) x)

/-- FIPS 202 §3.2.4 χ step on a 25-lane `BitVec 64` state. -/
def keccakChi (A : KeccakVec (BitVec 64)) : KeccakVec (BitVec 64) :=
  KeccakVec.ofFn fun i =>
    let x := i.val % 5
    let y := i.val / 5
    A.get i ^^^ (~~~(A.get (keccakIdx ((x + 1) % 5) y)) &&& A.get (keccakIdx ((x + 2) % 5) y))

/-- FIPS 202 §3.2.5 ι step on a 25-lane `BitVec 64` state. -/
def keccakIota (r : Fin 24) (A : KeccakVec (BitVec 64)) : KeccakVec (BitVec 64) :=
  KeccakVec.ofFn fun i => if i.val = 0 then A.get i ^^^ keccakRC r else A.get i

/-- One full FIPS 202 Keccak-f[1600] round `ι_r ∘ χ ∘ π ∘ ρ ∘ θ`. -/
def keccakRound (r : Fin 24) (A : KeccakVec (BitVec 64)) : KeccakVec (BitVec 64) :=
  keccakIota r (keccakChi (keccakPi (keccakRho (keccakTheta A))))

/-- Iterate rounds `0 .. n - 1` of Keccak-f[1600]. -/
def keccakF1600Rounds (A : KeccakVec (BitVec 64)) : (n : Nat) → n ≤ 24 → KeccakVec (BitVec 64)
  | 0, _ => A
  | n + 1, hn => keccakRound ⟨n, by omega⟩ (keccakF1600Rounds A n (by omega))

/-- **Concrete FIPS 202 Keccak-f[1600] permutation** (24 rounds of θ, ρ, π, χ, ι on
    `Fin 25 → BitVec 64`). -/
def keccakF1600 (A : Fin 25 → BitVec 64) : Fin 25 → BitVec 64 :=
  let out := keccakF1600Rounds (KeccakVec.ofFn A) 24 (Nat.le_refl 24)
  fun i => out.get i

/-- Concrete FIPS 202 Keccak-f[1600] lifted to Aeneas `U64` words. -/
def keccakF1600U64 (A : Fin 25 → U64) : Fin 25 → U64 :=
  fun i => ⟨keccakF1600 (fun j => (A j).bv) i⟩

/-- NIST FIPS 202 Known-Answer Test (KAT): all 24 rounds of `keccakF1600` on the padded
    empty SHAKE128 block (`0x1f || 0... || 0x80`) produce the exact FIPS 202 SHAKE128("") digest
    (`7f9c2ba4e88f827d616045507605853ed73b8093f6efbc88eb1a6eacfa66ef26`), verified purely in the
    Lean kernel without `native_decide`. -/
theorem keccakF1600_fips202_kat :
    let shake128Empty : Fin 25 → BitVec 64 := fun i =>
      if i.val = 0 then 0x000000000000001f#64
      else if i.val = 20 then 0x8000000000000000#64
      else 0#64
    keccakF1600 shake128Empty ⟨0, by decide⟩ = 0x7d828fe8a42b9c7f#64 ∧
    keccakF1600 shake128Empty ⟨1, by decide⟩ = 0x3e85057650456061#64 ∧
    keccakF1600 shake128Empty ⟨2, by decide⟩ = 0x88bceff693803bd7#64 ∧
    keccakF1600 shake128Empty ⟨3, by decide⟩ = 0x26ef66faac6e1aeb#64 := by
  intro shake128Empty
  have h0 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 1 (by decide) = ⟨0x000000000000001e#64, 0x0001f80000000000#64, 0x00000000000fc000#64, 0x000000000000001f#64, 0x0001f800000fc000#64, 0x0000000000000000#64, 0x0003f00003f00000#64, 0x0000000000000000#64, 0x0003f00000000000#64, 0x0000000003f00000#64, 0x000000000000003f#64, 0x0000000000003f00#64, 0x0000000000020000#64, 0x0000000000003f3f#64, 0x0000000000020000#64, 0x00000001f8007e00#64, 0x0000000000000000#64, 0x0000000000007e00#64, 0x00000001f8000000#64, 0x0000000000000000#64, 0x00001f8000000000#64, 0x0000000000000000#64, 0x00001f800000007e#64, 0x0000000000000000#64, 0x000000000000007e#64⟩ := by decide
  have h1 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 2 (by decide) = ⟨0x0207e800065d3ee3#64, 0xd0182ec7ed081fde#64, 0x91ca00000fc71f9f#64, 0xf03a96c7d458be1d#64, 0x43e8920009c7019e#64, 0x007023e9d0cdccf8#64, 0x90701f0c32300d3f#64, 0x802f5ef05a83f22c#64, 0x6024e109841009db#64, 0x300022f4585e0823#64, 0x00065d00f2360265#64, 0x02ba02f4fcd33000#64, 0xdc0ffc75833807c8#64, 0x03cca30900c567a8#64, 0xdf78108af5f85017#64, 0x1040781b7ca165b8#64, 0xb5da1ff8135e8002#64, 0x028205e7ecf0823c#64, 0xe44181e80fa00182#64, 0xc39b840f8059763e#64, 0x0060cb00fd1be050#64, 0x7b804c0fca13f9e7#64, 0x0161b307e1cb8900#64, 0x3b8184001743e3f8#64, 0x41008208e06c107b#64⟩ := by rw [keccakF1600Rounds, h0]; decide
  have h2 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 3 (by decide) = ⟨0xb55989ec37913acf#64, 0x15aae851d32b92ab#64, 0x11f7164901e71f4e#64, 0x1ec78e93e66bfefa#64, 0x0c92d88db2728a76#64, 0x2073254a4e6218f5#64, 0x85e780bc33bdab0b#64, 0xb8f15f4608524add#64, 0xbea1177b64586839#64, 0x013d0eb720e3b5cf#64, 0xa2b6038fbc37f45c#64, 0x21bf998c32ff422d#64, 0xae0765ffc3737cb3#64, 0x270a8272568806ab#64, 0xb3a2280da498ddcf#64, 0xb077a8d93152e667#64, 0x1ed491a32a34491a#64, 0xe43e2b258258c25b#64, 0xf3ecc3447f924b15#64, 0x6ca9cefed0e0ac65#64, 0xb75d7226b96b481c#64, 0x81e13558ddd1394b#64, 0x5341974aa445391b#64, 0x53884c6a2f51a69f#64, 0xd72d098320818c38#64⟩ := by rw [keccakF1600Rounds, h1]; decide
  have h3 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 4 (by decide) = ⟨0x655e19b63a694a5c#64, 0x76ffdc5be9644a7b#64, 0x284152b6c8d84322#64, 0x899be3119ee8db08#64, 0x4f87ab88857c3471#64, 0x5d6a1304c053bca1#64, 0x18c3b641f1f42417#64, 0xf1cebbad8b3f265f#64, 0x4abccb5b32f1d106#64, 0x64e3196430037836#64, 0x7be679d0bed2d06e#64, 0x04580f070baf805c#64, 0xf02d14812f26cc81#64, 0xc732cfdfeae1bdae#64, 0x8168546737139c7b#64, 0x6f7e80a5226731bf#64, 0x19e697678e4b717c#64, 0x533536b6b635dc47#64, 0x2fec57830b316678#64, 0xb9e8b2ece54719b0#64, 0x146053aec80f7915#64, 0x47c506fab8d66c3f#64, 0x8fa00dffe5211ada#64, 0xdc27b1fa697526f8#64, 0x452b229516ef9655#64⟩ := by rw [keccakF1600Rounds, h2]; decide
  have h4 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 5 (by decide) = ⟨0x5d9f871cb6ee7bfa#64, 0xf95cb82649d8c2ad#64, 0xe6ed8b1e9d1fda4f#64, 0xd58ee996d5c6eb8f#64, 0xb8aac376e651f0d7#64, 0x4c2870bdbd826c08#64, 0x95b4539da30a2b21#64, 0x2fbc170062b10a9b#64, 0x5c10d9c1bb5527ee#64, 0x8b1ff414f37342b8#64, 0x1895a3aa72acd182#64, 0xa2c1be7df90e1b7c#64, 0xc06d70f9fbb73f49#64, 0xe77bf29c8b27b73f#64, 0xb431d66a89aaa2cb#64, 0xff6d22f11a0c1745#64, 0xad5415f352908b4b#64, 0xe78ba1e299c7b3cb#64, 0xf4956d1672f0c366#64, 0x2b84d79ced15e0dc#64, 0x29bc3d7828887fa3#64, 0x62890ad05e435410#64, 0x475338d6144bfd21#64, 0xe5770188743e2ab1#64, 0x9799ae55b1847316#64⟩ := by rw [keccakF1600Rounds, h3]; decide
  have h5 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 6 (by decide) = ⟨0x44648a73c8ed93c3#64, 0x5c35eb98f7bbcff3#64, 0x6cbf90edd53d2c88#64, 0x68e1e0ce99646a45#64, 0x3dd03095583e99ea#64, 0x6ee311c664addacd#64, 0x3c9a682943663fe2#64, 0x143474de6c5c7371#64, 0x8424442db6bb4113#64, 0x870d6ddb88f61b93#64, 0x62cb30070b5d0ce1#64, 0x752a9e3614cca836#64, 0x1904100730335e79#64, 0x4feeed98c72d6063#64, 0xd0cf19964eecc720#64, 0xfcbd317b198a5b4a#64, 0x2bdd431d1db6d364#64, 0xe850e2c48798843e#64, 0x7f5231a4de3b4b68#64, 0x1a79e2419c6818a9#64, 0x8a733364311ff083#64, 0x31c92bcad8d119c0#64, 0x84f6b7ea68d79dd9#64, 0x139bff8e3956e1d0#64, 0x9a4aeb5ed072e8e7#64⟩ := by rw [keccakF1600Rounds, h4]; decide
  have h6 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 7 (by decide) = ⟨0xa108215e537a2901#64, 0x681022a19c3b452d#64, 0xd9ab3c529216a259#64, 0xd6018667e422c6f1#64, 0x01c5b0bf1d488a26#64, 0x97f47980434c0ca1#64, 0x9ca88763642356eb#64, 0x9c40e3029e37b78c#64, 0x149181e14c18afe5#64, 0x2a9ddf8126708b82#64, 0xf3c010233a3723b8#64, 0x9c378a8d2548da61#64, 0x5a023e1557659eec#64, 0x3ff64b8e8e376a9c#64, 0x580f6c3507016583#64, 0xd25795351da9ae64#64, 0xc7edef69bc0b6e17#64, 0x7d963d58e8f37bd6#64, 0x2e9e7bc8aed3b526#64, 0x9d6ad80db9f97680#64, 0x2f6baac7eb999d62#64, 0x2f2c21bd35325d99#64, 0x751c71fd14e5ca8f#64, 0x988e4c92ff7c3b46#64, 0xd4e7047679ad7c39#64⟩ := by rw [keccakF1600Rounds, h5]; decide
  have h7 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 8 (by decide) = ⟨0x11c79f59068533c5#64, 0x717559acb4ba5766#64, 0x2fb86ef421fb2582#64, 0x823f3b6a4e4d0905#64, 0x047ead3d9ec137c7#64, 0x2b8ac233eb41b85c#64, 0x2d0f8302cd513ae5#64, 0x443ea7f371c4cb82#64, 0xe6711827d270bdc3#64, 0x4833d5dc51d923ce#64, 0xfaac6ccc9d764977#64, 0xb8f10f2d7fd48964#64, 0xdda1c393869640a1#64, 0x39e5403438d15de2#64, 0xda17ff9d5c3dc0b2#64, 0x16044b7ab59d3b25#64, 0x6a0bc7ea52275df1#64, 0xc8515ecf64cebe6f#64, 0x9137aacfcd42bcb9#64, 0x73d37cdfd982b09c#64, 0x138242ebc6baa4a8#64, 0x52937389710b8ab6#64, 0xa1450fbf2270ad68#64, 0x3e2b19c161506672#64, 0xab9514ceae9d3918#64⟩ := by rw [keccakF1600Rounds, h6]; decide
  have h8 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 9 (by decide) = ⟨0xafdff1f2a0892820#64, 0x87dcb571e4e5ccca#64, 0xc983bf66e810ddc9#64, 0x3cdab793ecab4ea5#64, 0x3d35ec522c4af2bf#64, 0x71c0e3eccd03c3ad#64, 0xd71c00faee630294#64, 0x34b61adfb982e948#64, 0xaf1b220895028ef6#64, 0xff1239c400b3fb20#64, 0x12a9ec011a10e210#64, 0xf8853d1348efdf5e#64, 0x07c044bc5db7dd6a#64, 0xae3ccaf35239d41b#64, 0xf909b1ca3bbc8bae#64, 0xa68be0a75b513a62#64, 0x5838822d9e0eb974#64, 0xe21e4cfdb08c286e#64, 0xcb602473f4c8709e#64, 0xfb2d23947e37f2e5#64, 0xb5956befb66fde5f#64, 0x0fd08f4ec48525cb#64, 0x50ed8d4c352fd269#64, 0x43b2bde2f9cea228#64, 0xae0965dd42c6b3e0#64⟩ := by rw [keccakF1600Rounds, h7]; decide
  have h9 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 10 (by decide) = ⟨0x7cefdc01aad958e0#64, 0xa58ac9e7a2460074#64, 0x44abd493daf1a956#64, 0x31294ced3323fe2a#64, 0x1262d5cc6a93ef09#64, 0xd5e244a2188c0d3c#64, 0x9900b62dfd3d76f1#64, 0x2f445f182b15cadd#64, 0x4d658fe18442e7c4#64, 0x70a2c2e4cd6f4884#64, 0x1ae80a9ef69e1031#64, 0x5102f7d7d3f14009#64, 0xd3299c932e64dc5c#64, 0xc2cec0eb2a655695#64, 0x493605591930d199#64, 0xa1f8ae7915fa4c00#64, 0x557bfece891e81df#64, 0x08a1375d74759add#64, 0x23527d81958e6df6#64, 0xfad6b0df742381ca#64, 0xd7de65835f3dff72#64, 0xf919d6a54fb5f60f#64, 0x31d9a579bb6bf859#64, 0x97c852757ed2c9a0#64, 0x29d36de134b7be40#64⟩ := by rw [keccakF1600Rounds, h8]; decide
  have h10 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 11 (by decide) = ⟨0x279b13a651e50389#64, 0x87a9b1fb8e514c08#64, 0x9acad38e17329654#64, 0xc70f740633c970a8#64, 0xbcbb93e4800c8633#64, 0xe594d20c4017cd46#64, 0x2612a0f4f8e73781#64, 0x0a742069e6379199#64, 0xf8cc6278f1ae34d1#64, 0xee8a4b458ad77f6a#64, 0xd66d30a18cce9198#64, 0xef8a922d61d5a6b7#64, 0x310c02b166350c36#64, 0x0e46623f682fd063#64, 0x8900169eb047d585#64, 0x5a971509dcafa41a#64, 0x2c6a29ba6a8198b6#64, 0xfaf0b3fa5022d65c#64, 0xe786ef728ee0eced#64, 0xef8ff1fbf6d2ec82#64, 0x0cbd0a948b510fbd#64, 0x941a945b8936a292#64, 0x867bd5ac565d2a39#64, 0xc14e04a5e14bb3ff#64, 0x2f9c8023a236d89c#64⟩ := by rw [keccakF1600Rounds, h9]; decide
  have h11 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 12 (by decide) = ⟨0xc112f3caf62c1db4#64, 0x66d4c543d8e7360b#64, 0x33eff35e9006d8d9#64, 0x37a1aaa71ec14f2e#64, 0x126230b4be9f0f11#64, 0x97e57f63221f13d5#64, 0x0fedc397fd225562#64, 0x65ff960c18f2705d#64, 0x044c3be91fe380d3#64, 0x63dcba9c9d090f46#64, 0xbf67e2d07edafe8b#64, 0xb83821644d3c2e9c#64, 0xc00b122db2ebf116#64, 0x8f97807e3cde69f4#64, 0x235a3325640bec03#64, 0x7f891500d9cfd690#64, 0x6461ae89f24b17c5#64, 0x616aca420af10c3e#64, 0x438b529a42f81b9f#64, 0xe54a98fd48acf431#64, 0x80f612103e286bd7#64, 0x898d91175a5ac9ff#64, 0x10fbb6acee2a36b9#64, 0xfce5ffd275aecb34#64, 0xd58c9b74c478e555#64⟩ := by rw [keccakF1600Rounds, h10]; decide
  have h12 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 13 (by decide) = ⟨0x6afadb852cb64cb1#64, 0x4def5d416f95d05f#64, 0x814a6fd5f9b4ed6a#64, 0xc2c93df061d8898f#64, 0xb8739153c1626e11#64, 0xd1f26d643157cd43#64, 0xd060ec4c73ec913d#64, 0x60bcc805a773a82b#64, 0x03a07292ea1c4418#64, 0x474768544dd2d92a#64, 0x7e5f7552509b7b73#64, 0xceebf0ab4b82fd95#64, 0xafe893e3c6be95cd#64, 0x9cac73c80a18daca#64, 0xe3855263c6e6e8be#64, 0xf471675163e562f1#64, 0xd87ed2b8d095dff6#64, 0x0dedbaf7a8b13987#64, 0xe56e2ab0b89aaf77#64, 0x49d3ba29ca27e054#64, 0x8ecad8e4516aac66#64, 0x730bc1ea9bbaea08#64, 0x1f437cb0c06ecf3b#64, 0x2c183c48f3311336#64, 0x10cabc7403f05bed#64⟩ := by rw [keccakF1600Rounds, h11]; decide
  have h13 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 14 (by decide) = ⟨0x7f3391c4be3b3a35#64, 0x0a3cb966d4087f55#64, 0x2355e3e7bcbcbc7c#64, 0xd299b5acb76ed1e6#64, 0x5b0ea1b127773aa9#64, 0x276fbe722556a17b#64, 0x20f7973189f843ca#64, 0x37ad681f559c68e6#64, 0x94d14bfe391ae09b#64, 0xf9468fdda9a2e081#64, 0x1bcde13de6db4941#64, 0x52f3909d683ca2ec#64, 0xdf6cf269459213b6#64, 0x2e6875ab387a75f2#64, 0x20e5b90b79206baf#64, 0x67a7fc79aa894639#64, 0xf1a1b6c756ce3b14#64, 0xb909fac4e2139f91#64, 0x5f57142c73c3ac4d#64, 0xeeabfb120a028dbd#64, 0x019a9d612923cebe#64, 0x2a4218eeca11ddd7#64, 0xf9858790774056b1#64, 0x9b2fa6e2febe85b5#64, 0xfe794498568259b8#64⟩ := by rw [keccakF1600Rounds, h12]; decide
  have h14 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 15 (by decide) = ⟨0x3770d0ee4bed0ace#64, 0x6215213bb30a926a#64, 0x352f6d527ce6e485#64, 0x841b01812f963ea8#64, 0x48a70562d065c65e#64, 0x4da7516687d1f70b#64, 0x934656d48c78f61e#64, 0xb06a0418e942c98b#64, 0x2232b90be0da9b60#64, 0x500d7232bd36bee9#64, 0x396c7dbfd6ad6388#64, 0xb193a42e92266c7b#64, 0x3b8ca261d7211d07#64, 0x88dd3cf3dbddf889#64, 0x51adc1c16125dd3d#64, 0x3389e506f470fe3d#64, 0x8077d5ef3e0d75bd#64, 0x0cca52976b8161c5#64, 0x4f25b8f71f876b0c#64, 0x7c66d17af69ab4c0#64, 0xc2cfc43a1a96c2c5#64, 0x49398a8b7dab2ab2#64, 0x7783aefaf07bc4c7#64, 0x25a0b5665d2aa427#64, 0x6e6ae0587f17650a#64⟩ := by rw [keccakF1600Rounds, h13]; decide
  have h15 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 16 (by decide) = ⟨0xaf725f42125ad08c#64, 0x0f62eaab6e523eff#64, 0x7756c9e625e8e505#64, 0x51dfafc4c3979657#64, 0x346070d88087ffd8#64, 0x8cd6f41a5e680591#64, 0x28f0db5796cf3964#64, 0xcb8b1a3cc787dea9#64, 0xbea3c73345edee08#64, 0x7eddcc7576d90e86#64, 0x13c1057bee943591#64, 0x0906df2aba6fd6b8#64, 0xa71ba32e27e6be29#64, 0x7832a013c067d5cd#64, 0x2b2fd0247278a909#64, 0xeb6993d85bca6fb4#64, 0xba43c0255b14793f#64, 0xb058805afd144729#64, 0xa5d09487b148cef7#64, 0xb8d473ad479b3390#64, 0xc715b0b1cd7b73d8#64, 0x71e03207b91fc9e3#64, 0xfa151a38d3f11f6e#64, 0xd248e07e3de698cc#64, 0xf3b8a674fc8e8062#64⟩ := by rw [keccakF1600Rounds, h14]; decide
  have h16 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 17 (by decide) = ⟨0x0fe6fbfb6a977047#64, 0x01c0891f69f33300#64, 0x815f7b982e3dc285#64, 0x99e40003c3ed04c1#64, 0x503f578020a2cdd7#64, 0x3569e3c9f55a1f26#64, 0xea8e04f9fffa72a6#64, 0x829ca142ce6d4e5f#64, 0x63e360a8b21a557c#64, 0xd155ebcef66d91b8#64, 0x6a79249b11907b37#64, 0xf50a98bd8353707b#64, 0x8a8813b6e2f08e64#64, 0x110c05f516019843#64, 0x4424568de84a9e5c#64, 0xa91dfead8d641e7a#64, 0x5ad01cb3ace7c213#64, 0x26892f5a866f574a#64, 0xfb4a25c0ef86c841#64, 0x46543e6a08abad92#64, 0x66f3bb1a210e9862#64, 0x44d726a990ecf370#64, 0x5b6591f9e87b6efd#64, 0x52cdde5df23f46aa#64, 0x3bb5e924eda6590f#64⟩ := by rw [keccakF1600Rounds, h15]; decide
  have h17 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 18 (by decide) = ⟨0x97cf98c6f3b54ea4#64, 0x5befbdcccb83c64e#64, 0xb977f0de9c0b887b#64, 0xb40f8c47a3b3d070#64, 0x2956d5e886a34188#64, 0xf106ad099511f1eb#64, 0x775545cf330ed649#64, 0xa9840cc3c362f326#64, 0x44c9c098c0072a37#64, 0x39dff0b1e4bc921d#64, 0xed3f35a7225066a8#64, 0x59ec7566687622e9#64, 0x439f6b1c1b288b53#64, 0x677a8a1b8ad69eaa#64, 0x70d660d276636b2a#64, 0xc8cc65d2db348bd3#64, 0x49c4875898a74d87#64, 0x1029e5e2b350101d#64, 0x9eeeacf01cab5122#64, 0xf9d5beda8d219f34#64, 0x600db85fbcf5b36e#64, 0x1c721d141f169b01#64, 0x777a6a99cad921df#64, 0x9d524a70390bc708#64, 0x5e74c585accc10b5#64⟩ := by rw [keccakF1600Rounds, h16]; decide
  have h18 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 19 (by decide) = ⟨0x05e4885ad9d13145#64, 0xab40fbe5c88de7aa#64, 0xefd723dbf1f4e6a9#64, 0x2438487f72e4b5f1#64, 0x7d8afa184a3de5b6#64, 0x175c9ffdd8fc8ea8#64, 0x9616610a03a78b06#64, 0x521a6eafca260e34#64, 0x35ec3009bd353298#64, 0xaf5127a50e80f501#64, 0xa3e4819b32ce0a8f#64, 0x7113dcd6e37ab448#64, 0x92faf3a205b9eb1b#64, 0xba2d743d8ce3063b#64, 0xfb74c7857b3328ae#64, 0x26414f0fd7d9ee71#64, 0xa850e25bf376d8dc#64, 0xb6675de36b024d42#64, 0xd9615c4fd56d0677#64, 0x7836317f826df1e0#64, 0x0865c15edc05aa5b#64, 0xc3bfd75e05497742#64, 0x792a2cd146fce873#64, 0x40e8535764daa9e2#64, 0x9ff5c4153f81b38d#64⟩ := by rw [keccakF1600Rounds, h17]; decide
  have h19 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 20 (by decide) = ⟨0xc0d1e375677cadfb#64, 0x32a21d9bbf6ec1c2#64, 0xba2856d9def38d62#64, 0x21c0c7aba53db949#64, 0x4ec533d6c7f4b4d7#64, 0xf27f5e7a970d75fb#64, 0x0ad3fdd819513095#64, 0xb5a444802094d029#64, 0x4c8c2aa91cb7580f#64, 0xe7cc8aa84fc13050#64, 0x40abd8012436bbd1#64, 0x52065f3c44f99230#64, 0xf8e26c4ca3cf1dc9#64, 0x7e0a8601932d247c#64, 0x35d38fd8aba72573#64, 0x972a743f9ba8c6dc#64, 0xe011828b65932f6a#64, 0x516d8cb1bc013dd3#64, 0x967e183eb2532e92#64, 0xdc3dc9c27232a2d9#64, 0xeff50dfb688e775b#64, 0x69212494a4d17bb2#64, 0xd4fa7cdbf3092278#64, 0xc1d3f75ee00c1bd3#64, 0x70c9e1eced262db6#64⟩ := by rw [keccakF1600Rounds, h18]; decide
  have h20 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 21 (by decide) = ⟨0x6465cfbd0cd37e96#64, 0x2dc2253bafce49c7#64, 0x4350c491dda7138d#64, 0x4a6a36dd11123f6f#64, 0x968ee6857d5449c5#64, 0xdce13bfdd6b2c7c0#64, 0x3dd7de07486b4561#64, 0x87dfae4659efc3ad#64, 0x004dd3f75347adbe#64, 0x16dbc9adac66b695#64, 0xa9f6391f3c075dc5#64, 0xed117cbcb167d8b2#64, 0x5b7b4a4c14d13f3a#64, 0x5b64061b29f51404#64, 0xc2cf0ca05abce566#64, 0x3ac25f0b22f404a1#64, 0x8ab0d7d059f22e2c#64, 0xbd2c615f637a72f5#64, 0xcd87be3a7539499e#64, 0x0ce276b47d88831f#64, 0x323ed3edc72184c8#64, 0x0929340df31b65ad#64, 0xde185032cd5907d4#64, 0xa900719e54916ec0#64, 0x10219682bb5a57ff#64⟩ := by rw [keccakF1600Rounds, h19]; decide
  have h21 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 22 (by decide) = ⟨0x4907c69ad9e0d76f#64, 0xd15cecd51bc5076a#64, 0x175c96f77d79dadd#64, 0x971ca779712934c5#64, 0x5e0174c80de535be#64, 0x6b5093df80e1fbcd#64, 0xeffa3d8e78358410#64, 0x3488107c68693ac0#64, 0x9dc43f50d6b124e3#64, 0xedcfada8daa87b58#64, 0x9a83aefea02016b4#64, 0xaa64df5cb58e8bce#64, 0x623b64ae36262a14#64, 0xa2c15564c4eb52ca#64, 0x438588a981958c77#64, 0x55e95535d082427b#64, 0xb9976347a9380f8e#64, 0x2d92d57986e07e55#64, 0xae1485a89539341e#64, 0x7dfb51253cd19fed#64, 0x5cd7feb9ac677249#64, 0x02082c13fed3be71#64, 0xe953cc823e85630b#64, 0xeeea9d2acaab3e6f#64, 0xa4bd586025ec5497#64⟩ := by rw [keccakF1600Rounds, h20]; decide
  have h22 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 23 (by decide) = ⟨0xb6a21c10117dbe51#64, 0x07c9a55eca2c6cbd#64, 0x8a3324440c63d591#64, 0xd9522c0e86c10009#64, 0xcb79a5e50a908b46#64, 0x9e7a2da943338ed9#64, 0x94cedc52604eeecd#64, 0x6b3ba2268731266b#64, 0xe063ab401c9925db#64, 0x627cf4dbc01e286b#64, 0x94d6d7b7c12605cf#64, 0x0e9aac672784bdf2#64, 0x57cbe78892fb6e3f#64, 0x8db09110e9ce7bb4#64, 0x9063aae42a5005b0#64, 0x4cd7335166209008#64, 0xd0e02c41c57676cc#64, 0xadc2989ff071063d#64, 0x1e1e1e53b9336981#64, 0x6c11d6d7649a3dbe#64, 0x343b9ecab15d3c20#64, 0xb137743a6f692d50#64, 0x18e473c559bec619#64, 0x80739d4e3c15a939#64, 0xe7fa4e557ce06bba#64⟩ := by rw [keccakF1600Rounds, h21]; decide
  have h23 : keccakF1600Rounds (KeccakVec.ofFn shake128Empty) 24 (by decide) = ⟨0x7d828fe8a42b9c7f#64, 0x3e85057650456061#64, 0x88bceff693803bd7#64, 0x26ef66faac6e1aeb#64, 0x934b0088a9eeb13c#64, 0x682afdee0afb3c10#64, 0x63a3e8584afa016e#64, 0xe257aef9e3a1a89c#64, 0x62dc233c87ccb835#64, 0x752ffa9a1660d2b8#64, 0x889174d9586a91ab#64, 0xb28550436a5ed235#64, 0xa559c3aadfd6dfba#64, 0x38d5594bcc7bbbef#64, 0xbcc8102e30049adf#64, 0xea20513a0b1abf1c#64, 0x565f76adcfa7cd17#64, 0xafa8cc8c364d4723#64, 0x9f844c5e9fcd0700#64, 0xefbdaa140b587a16#64, 0xa9fcb07cf4eee7ae#64, 0x0cc24e77baaeca4c#64, 0x65fc7ba985946aff#64, 0xedd158c94faa93aa#64, 0xcc7be53a2ec027b5#64⟩ := by rw [keccakF1600Rounds, h22]; decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [keccakF1600, h23, KeccakVec.get]

/-! ### 8-way AVX-512 lane-sliced Keccak-f[1600] (`BitVec 512` per state word) -/

/-- 8-way 64-bit left rotation across all 8 lanes of a 512-bit AVX-512 register (`vprolq`). -/
def rol64_8x (v : BitVec 512) (n : Nat) : BitVec 512 :=
  packLanes 512 64 8 fun l => (getLane v 64 l).rotateLeft n

private theorem getLane64_xor (a b : BitVec 512) {l : Nat} (hl : l < 8) :
    getLane (a ^^^ b) 64 l = getLane a 64 l ^^^ getLane b 64 l := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [getLane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_xor, hi]

private theorem getLane64_and (a b : BitVec 512) {l : Nat} (hl : l < 8) :
    getLane (a &&& b) 64 l = getLane a 64 l &&& getLane b 64 l := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [getLane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_and, hi]

private theorem getLane64_not (a : BitVec 512) {l : Nat} (hl : l < 8) :
    getLane (~~~a) 64 l = ~~~(getLane a 64 l) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hlt : l * 64 + i < 512 := by omega
  simp [getLane, BitVec.getLsbD_extractLsb', BitVec.getLsbD_not, hi, hlt]

private theorem getLane64_rol64_8x (v : BitVec 512) (n : Nat) {l : Nat} (hl : l < 8) :
    getLane (rol64_8x v n) 64 l = (getLane v 64 l).rotateLeft n :=
  getLane64_packLanes _ hl

private theorem getLane64_set1_epi64 (c : BitVec 64) {l : Nat} (hl : l < 8) :
    getLane (X86.mm512_set1_epi64 c) 64 l = c :=
  getLane64_packLanes _ hl

/-- 8-way AVX-512 θ step on 25 `BitVec 512` registers. -/
def keccakTheta8x (A : KeccakVec (BitVec 512)) : KeccakVec (BitVec 512) :=
  let c0 := A.get (keccakIdx 0 0) ^^^ A.get (keccakIdx 0 1) ^^^ A.get (keccakIdx 0 2) ^^^ A.get (keccakIdx 0 3) ^^^ A.get (keccakIdx 0 4)
  let c1 := A.get (keccakIdx 1 0) ^^^ A.get (keccakIdx 1 1) ^^^ A.get (keccakIdx 1 2) ^^^ A.get (keccakIdx 1 3) ^^^ A.get (keccakIdx 1 4)
  let c2 := A.get (keccakIdx 2 0) ^^^ A.get (keccakIdx 2 1) ^^^ A.get (keccakIdx 2 2) ^^^ A.get (keccakIdx 2 3) ^^^ A.get (keccakIdx 2 4)
  let c3 := A.get (keccakIdx 3 0) ^^^ A.get (keccakIdx 3 1) ^^^ A.get (keccakIdx 3 2) ^^^ A.get (keccakIdx 3 3) ^^^ A.get (keccakIdx 3 4)
  let c4 := A.get (keccakIdx 4 0) ^^^ A.get (keccakIdx 4 1) ^^^ A.get (keccakIdx 4 2) ^^^ A.get (keccakIdx 4 3) ^^^ A.get (keccakIdx 4 4)
  let d0 := c4 ^^^ rol64_8x c1 1
  let d1 := c0 ^^^ rol64_8x c2 1
  let d2 := c1 ^^^ rol64_8x c3 1
  let d3 := c2 ^^^ rol64_8x c4 1
  let d4 := c3 ^^^ rol64_8x c0 1
  KeccakVec.ofFn fun i =>
    let d := match i.val % 5 with | 0 => d0 | 1 => d1 | 2 => d2 | 3 => d3 | _ => d4
    A.get i ^^^ d

/-- 8-way AVX-512 ρ step on 25 `BitVec 512` registers. -/
def keccakRho8x (A : KeccakVec (BitVec 512)) : KeccakVec (BitVec 512) :=
  KeccakVec.ofFn fun i => rol64_8x (A.get i) (keccakRhoOffset i)

/-- 8-way AVX-512 π step on 25 `BitVec 512` registers. -/
def keccakPi8x (A : KeccakVec (BitVec 512)) : KeccakVec (BitVec 512) :=
  KeccakVec.ofFn fun i =>
    let x := i.val % 5
    let y := i.val / 5
    A.get (keccakIdx ((x + 3 * y) % 5) x)

/-- 8-way AVX-512 χ step on 25 `BitVec 512` registers. -/
def keccakChi8x (A : KeccakVec (BitVec 512)) : KeccakVec (BitVec 512) :=
  KeccakVec.ofFn fun i =>
    let x := i.val % 5
    let y := i.val / 5
    A.get i ^^^ (~~~(A.get (keccakIdx ((x + 1) % 5) y)) &&& A.get (keccakIdx ((x + 2) % 5) y))

/-- 8-way AVX-512 ι step on 25 `BitVec 512` registers (broadcasting `RC[r]` to all 8 lanes). -/
def keccakIota8x (r : Fin 24) (A : KeccakVec (BitVec 512)) : KeccakVec (BitVec 512) :=
  KeccakVec.ofFn fun i => if i.val = 0 then A.get i ^^^ X86.mm512_set1_epi64 (keccakRC r) else A.get i

/-- One 8-way AVX-512 Keccak-f[1600] round. -/
def keccakRound8x (r : Fin 24) (A : KeccakVec (BitVec 512)) : KeccakVec (BitVec 512) :=
  keccakIota8x r (keccakChi8x (keccakPi8x (keccakRho8x (keccakTheta8x A))))

/-- Iterate rounds `0 .. n - 1` of 8-way AVX-512 Keccak-f[1600]. -/
def keccakF1600Rounds8x (A : KeccakVec (BitVec 512)) : (n : Nat) → n ≤ 24 → KeccakVec (BitVec 512)
  | 0, _ => A
  | n + 1, hn => keccakRound8x ⟨n, by omega⟩ (keccakF1600Rounds8x A n (by omega))

/-- Full 24-round 8-way AVX-512 lane-sliced Keccak-f[1600] on 25 `BitVec 512` registers. -/
def keccakF1600_8x (S : Fin 25 → BitVec 512) : Fin 25 → BitVec 512 :=
  let out := keccakF1600Rounds8x (KeccakVec.ofFn S) 24 (Nat.le_refl 24)
  fun i => out.get i

private theorem keccakVec_ext {α : Type} {a b : KeccakVec α} (h : ∀ i : Fin 25, a.get i = b.get i) : a = b := by
  rcases a with ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24⟩
  rcases b with ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24⟩
  have h0 := h ⟨0, by decide⟩; have h1 := h ⟨1, by decide⟩; have h2 := h ⟨2, by decide⟩
  have h3 := h ⟨3, by decide⟩; have h4 := h ⟨4, by decide⟩; have h5 := h ⟨5, by decide⟩
  have h6 := h ⟨6, by decide⟩; have h7 := h ⟨7, by decide⟩; have h8 := h ⟨8, by decide⟩
  have h9 := h ⟨9, by decide⟩; have h10 := h ⟨10, by decide⟩; have h11 := h ⟨11, by decide⟩
  have h12 := h ⟨12, by decide⟩; have h13 := h ⟨13, by decide⟩; have h14 := h ⟨14, by decide⟩
  have h15 := h ⟨15, by decide⟩; have h16 := h ⟨16, by decide⟩; have h17 := h ⟨17, by decide⟩
  have h18 := h ⟨18, by decide⟩; have h19 := h ⟨19, by decide⟩; have h20 := h ⟨20, by decide⟩
  have h21 := h ⟨21, by decide⟩; have h22 := h ⟨22, by decide⟩; have h23 := h ⟨23, by decide⟩
  have h24 := h ⟨24, by decide⟩
  dsimp [KeccakVec.get] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16 h17 h18 h19 h20 h21 h22 h23 h24
  subst_vars; rfl

private def extractLaneState (S : KeccakVec (BitVec 512)) (l : Fin 8) : KeccakVec (BitVec 64) :=
  KeccakVec.ofFn fun i => getLane (S.get i) 64 l.val

private theorem keccakRound8x_extractLane (r : Fin 24) (S : KeccakVec (BitVec 512)) (l : Fin 8) :
    extractLaneState (keccakRound8x r S) l = keccakRound r (extractLaneState S l) := by
  have hTheta : extractLaneState (keccakTheta8x S) l = keccakTheta (extractLaneState S l) := by
    apply keccakVec_ext; intro i
    simp only [extractLaneState, keccakTheta8x, keccakTheta, KeccakVec.get_ofFn]
    have hrem : i.val % 5 = 0 ∨ i.val % 5 = 1 ∨ i.val % 5 = 2 ∨ i.val % 5 = 3 ∨ i.val % 5 = 4 := by omega
    rcases hrem with h | h | h | h | h <;>
      simp [h, getLane64_xor _ _ l.isLt, getLane64_rol64_8x _ _ l.isLt]
  have hRho : ∀ T : KeccakVec (BitVec 512), extractLaneState (keccakRho8x T) l = keccakRho (extractLaneState T l) := by
    intro T; apply keccakVec_ext; intro i
    simp [extractLaneState, keccakRho8x, keccakRho, KeccakVec.get_ofFn, getLane64_rol64_8x _ _ l.isLt]
  have hPi : ∀ T : KeccakVec (BitVec 512), extractLaneState (keccakPi8x T) l = keccakPi (extractLaneState T l) := by
    intro T; apply keccakVec_ext; intro i
    simp [extractLaneState, keccakPi8x, keccakPi, KeccakVec.get_ofFn]
  have hChi : ∀ T : KeccakVec (BitVec 512), extractLaneState (keccakChi8x T) l = keccakChi (extractLaneState T l) := by
    intro T; apply keccakVec_ext; intro i
    simp [extractLaneState, keccakChi8x, keccakChi, KeccakVec.get_ofFn,
          getLane64_xor _ _ l.isLt, getLane64_and _ _ l.isLt, getLane64_not _ l.isLt]
  have hIota : ∀ T : KeccakVec (BitVec 512), extractLaneState (keccakIota8x r T) l = keccakIota r (extractLaneState T l) := by
    intro T; apply keccakVec_ext; intro i
    simp only [extractLaneState, keccakIota8x, keccakIota, KeccakVec.get_ofFn]
    split <;> simp [getLane64_xor _ _ l.isLt, getLane64_set1_epi64 _ l.isLt]
  unfold keccakRound8x keccakRound
  rw [hIota, hChi, hPi, hRho, hTheta]

/-- **Lane-level correctness of 8-way AVX-512 Keccak-f[1600]:**
    each 64-bit lane `l < 8` of `keccakF1600_8x S` equals the concrete 24-round
    FIPS 202 `keccakF1600` applied independently to lane `l` of `S`. -/
theorem keccakF1600_8x_lane_spec (S : Fin 25 → BitVec 512) (l : Fin 8) (i : Fin 25) :
    getLane (keccakF1600_8x S i) 64 l.val =
      keccakF1600 (fun j => getLane (S j) 64 l.val) i := by
  have hrounds : ∀ (n : Nat) (hn : n ≤ 24),
      extractLaneState (keccakF1600Rounds8x (KeccakVec.ofFn S) n hn) l =
        keccakF1600Rounds (KeccakVec.ofFn (fun j => getLane (S j) 64 l.val)) n hn := by
    intro n
    induction n with
    | zero =>
      intro _
      apply keccakVec_ext; intro j
      simp [extractLaneState, keccakF1600Rounds8x, keccakF1600Rounds, KeccakVec.get_ofFn]
    | succ n ih =>
      intro hn
      simp only [keccakF1600Rounds8x, keccakF1600Rounds]
      rw [keccakRound8x_extractLane, ih (by omega)]
  have h := congrArg (fun v => v.get i) (hrounds 24 (Nat.le_refl 24))
  simpa [keccakF1600_8x, keccakF1600, extractLaneState, KeccakVec.get_ofFn] using h

/-- Pack 25 lane-sliced 8-lane `U64` arrays into 25 512-bit AVX-512 registers. -/
def packLanes8x (lanes : Aeneas.Std.Array (Aeneas.Std.Array U64 8#usize) 25#usize) : Fin 25 → BitVec 512 :=
  fun idx => packLanes 512 64 8 fun j =>
    if hj : j < 8 then
      ((lanes.val[idx.val]'(by rw [lanes.property]; exact idx.isLt)).val[j]'(by
        rw [(lanes.val[idx.val]'(by rw [lanes.property]; exact idx.isLt)).property]; exact hj)).bv
    else 0#64

/-- **Concrete FIPS 202 Keccak-f[1600] instantiation of `parallel_expand_a_8_equiv_serial`:**
    running live extracted `ml_dsa_parallel_shake128_init_8`, permuting all 8 states with the
    concrete 24-round FIPS 202 `keccakF1600` (`keccakF1600U64`), and transposing with live
    extracted `ml_dsa_avx512_transpose_8x8` produces the exact same 64-byte squeezed word block
    for every lane `l < 8` as running live extracted serial `ml_dsa_parallel_shake128_init_1`
    followed by concrete FIPS 202 `keccakF1600` on `nonces[l]`. -/
theorem parallel_expand_a_8_keccak_equiv_serial
    (rho : Aeneas.Std.Array U8 32#usize)
    (nonces : Aeneas.Std.Array (Aeneas.Std.Array U8 2#usize) 8#usize)
    (wordBase : Nat) (hwb : wordBase + 8 ≤ 25)
    (hfeat : target_feature_enabled "avx512f" = true)
    (l : Fin 8) :
    (do
      let lanes ← ml_dsa_parallel_shake128_init_8 rho nonces
      let parRows := Array.make 8#usize [
        parShakeRow lanes keccakF1600U64 wordBase 0 (by omega),
        parShakeRow lanes keccakF1600U64 wordBase 1 (by omega),
        parShakeRow lanes keccakF1600U64 wordBase 2 (by omega),
        parShakeRow lanes keccakF1600U64 wordBase 3 (by omega),
        parShakeRow lanes keccakF1600U64 wordBase 4 (by omega),
        parShakeRow lanes keccakF1600U64 wordBase 5 (by omega),
        parShakeRow lanes keccakF1600U64 wordBase 6 (by omega),
        parShakeRow lanes keccakF1600U64 wordBase 7 (by omega)
      ]
      let out ← ml_dsa_avx512_transpose_8x8 parRows
      let serial ← ml_dsa_parallel_shake128_init_1 rho (nonces.val[l.val]'(by rw [nonces.property]; exact l.isLt))
      ok (out, serial))
    ⦃ res =>
      ∀ (w : Fin 8),
        getLane (res.1.val[l.val]'(by rw [res.1.property]; exact l.isLt)).bits 64 w.val =
        keccakF1600 (fun idx => (res.2.val[idx.val]'(by rw [res.2.property]; exact idx.isLt)).bv)
          ⟨wordBase + w.val, by omega⟩ ⦄ :=
  parallel_expand_a_8_equiv_serial rho nonces keccakF1600U64 wordBase hwb hfeat l

/-- **End-to-end 8-way AVX-512 `keccakF1600_8x` parallel vs serial SHAKE128 squeeze equivalence:**
    composes live extracted `ml_dsa_parallel_shake128_init_8`, the concrete 24-round 8-way
    512-bit SIMD `keccakF1600_8x`, and live extracted `ml_dsa_avx512_transpose_8x8`, and proves
    every squeezed 64-bit word for every lane `l < 8` matches live extracted serial
    `ml_dsa_parallel_shake128_init_1` followed by concrete 24-round FIPS 202 `keccakF1600`. -/
theorem parallel_expand_a_8_keccak8x_equiv_serial
    (rho : Aeneas.Std.Array U8 32#usize)
    (nonces : Aeneas.Std.Array (Aeneas.Std.Array U8 2#usize) 8#usize)
    (wordBase : Nat) (hwb : wordBase + 8 ≤ 25)
    (hfeat : target_feature_enabled "avx512f" = true)
    (l : Fin 8) :
    (do
      let lanes ← ml_dsa_parallel_shake128_init_8 rho nonces
      let st8x := keccakF1600_8x (packLanes8x lanes)
      let parRows := Array.make 8#usize [
        ⟨st8x ⟨wordBase + 0, by omega⟩⟩,
        ⟨st8x ⟨wordBase + 1, by omega⟩⟩,
        ⟨st8x ⟨wordBase + 2, by omega⟩⟩,
        ⟨st8x ⟨wordBase + 3, by omega⟩⟩,
        ⟨st8x ⟨wordBase + 4, by omega⟩⟩,
        ⟨st8x ⟨wordBase + 5, by omega⟩⟩,
        ⟨st8x ⟨wordBase + 6, by omega⟩⟩,
        ⟨st8x ⟨wordBase + 7, by omega⟩⟩
      ]
      let out ← ml_dsa_avx512_transpose_8x8 parRows
      let serial ← ml_dsa_parallel_shake128_init_1 rho (nonces.val[l.val]'(by rw [nonces.property]; exact l.isLt))
      ok (out, serial))
    ⦃ res =>
      ∀ (w : Fin 8),
        getLane (res.1.val[l.val]'(by rw [res.1.property]; exact l.isLt)).bits 64 w.val =
        keccakF1600 (fun idx => (res.2.val[idx.val]'(by rw [res.2.property]; exact idx.isLt)).bv)
          ⟨wordBase + w.val, by omega⟩ ⦄ := by
  step with shake128_init_8_lanes_spec rho nonces as ⟨lanes, hlanes⟩
  step with transpose_8x8_regs_equiv_serial _ hfeat as ⟨out, hout⟩
  step with shake128_init_1_serial_spec rho (nonces.val[l.val]'(by rw [nonces.property]; exact l.isLt)) as ⟨serial, hserial⟩
  intro w
  rw [hout l w]
  have hrow :
      getLane ((Array.make 8#usize [
        (⟨keccakF1600_8x (packLanes8x lanes) ⟨wordBase + 0, by omega⟩⟩ : __m512i),
        ⟨keccakF1600_8x (packLanes8x lanes) ⟨wordBase + 1, by omega⟩⟩,
        ⟨keccakF1600_8x (packLanes8x lanes) ⟨wordBase + 2, by omega⟩⟩,
        ⟨keccakF1600_8x (packLanes8x lanes) ⟨wordBase + 3, by omega⟩⟩,
        ⟨keccakF1600_8x (packLanes8x lanes) ⟨wordBase + 4, by omega⟩⟩,
        ⟨keccakF1600_8x (packLanes8x lanes) ⟨wordBase + 5, by omega⟩⟩,
        ⟨keccakF1600_8x (packLanes8x lanes) ⟨wordBase + 6, by omega⟩⟩,
        ⟨keccakF1600_8x (packLanes8x lanes) ⟨wordBase + 7, by omega⟩⟩
      ]).val[w.val]'(by simp [Array.make])).bits 64 l.val =
      getLane (keccakF1600_8x (packLanes8x lanes) ⟨wordBase + w.val, by omega⟩) 64 l.val := by
    fin_cases w <;> rfl
  rw [hrow, keccakF1600_8x_lane_spec]
  congr 1
  funext idx
  simp [packLanes8x, getLane64_packLanes _ l.isLt, l.isLt, hlanes idx l, hserial idx]

end MlDsaAvx512
