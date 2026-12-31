import MlDsaExtracted.Funs
import MlDsaExtracted.ShakeSpec
import MlDsaExtracted.VcvioSamplingBridge

/-!
# ML-DSA-65 Sampling Refinement Proofs (`sampling.rs`)

Proves over the Aeneas-extracted definitions from `ml-dsa/src/sampling.rs`:
1. `bit_set_spec`: bit indexing into an 8-byte sign slice.
2. `coeff_from_three_bytes_spec`: 23-bit little-endian candidate extraction & `< q` check.
3. `sample_in_ball_refines_vcvio`: `ml_dsa.sampling.sample_in_ball` refines
   `MLDSA.Concrete.pureShake.sampleInBall MLDSA.mldsa65` (with canonical `< q` coefficients)
   whenever the 4096-byte SHAKE256 prefix in VCVio's fuel-bounded spec suffices
   (`sampleInBallWithin4096`).
4. `expand_a_refines_vcvio`: `ml_dsa.sampling.expand_a` refines
   `MLDSA.Concrete.pureShake.expandA _ MLDSA.mldsa65` (with canonical `< q` coefficients)
   whenever VCVio's 4096-byte SHAKE128 prefix produces 256 accepted coefficients for every
   `(row, col) ∈ Fin 6 × Fin 5` (`expandAWithin4096`).

Note on VCVio's 4096-byte prefix truncation:
VCVio's `Sampling.lean` truncates the SHAKE streams for `sampleInBall` and `rejNTTPoly`
to 4096 bytes (returning `0` on overflow in `sampleInBall`, or calling `panic!` in
`rejNTTPoly`), whereas FIPS 204 and the Rust crate squeeze the unbounded XOF stream until
termination. The explicit hypotheses `sampleInBallWithin4096` and `expandAWithin4096`
characterize the exact domain on which VCVio's truncated spec agrees with FIPS 204 / Rust.
-/

namespace MlDsaExtracted.SamplingSpec

open Aeneas Aeneas.Std Result ControlFlow
open ml_dsa_extract_harness
open MlDsaExtracted.DecodeSpec
open MlDsaExtracted.ShakeSpec
open MlDsaExtracted.VcvioSamplingBridge
open MLDSA MLDSA.Concrete

/-! ## Basic helpers -/

private theorem loop_step_done {α β : Type} {body : α → Result (ControlFlow α β)}
    {a : α} {b : β} (h : body a = ok (done b)) :
    loop body a = ok b := by
  rw [loop.eq_1, h, bind_ok]

private theorem loop_step_cont {α β : Type} {body : α → Result (ControlFlow α β)}
    {a a' : α} {b : β} (h1 : body a = ok (cont a')) (h2 : loop body a' = ok b) :
    loop body a = ok b := by
  rw [loop.eq_1, h1, bind_ok]; exact h2

private theorem slice_index_ok {α : Type} (s : Slice α) (i : Std.Usize) (hi : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val[i.val]'hi) := by
  unfold Slice.index_usize
  change (match s.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) = ok _
  rw [List.getElem?_eq_getElem hi]

private theorem array_index_ok {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize)
    (hi : i.val < n.val) :
    Array.index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  unfold Array.index_usize
  have hi' : i.val < a.val.length := by rw [a.property]; exact hi
  change (match a.val[i.val]? with | none => fail Error.arrayOutOfBounds | some x => ok x) = ok _
  rw [List.getElem?_eq_getElem hi']

private theorem ha_index_ok {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize)
    (hi : i.val < n.val) :
    Aeneas.Std.Mono.ha_index_usize a i = ok (a.val[i.val]'(by rw [a.property]; exact hi)) := by
  unfold Aeneas.Std.Mono.ha_index_usize
  exact array_index_ok a i hi

private theorem ha_index_mut_ok {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize)
    (hi : i.val < n.val) :
    Aeneas.Std.Mono.ha_index_mut_usize a i =
      ok (a.val[i.val]'(by rw [a.property]; exact hi), fun x => Std.Array.set a i x) := by
  unfold Aeneas.Std.Mono.ha_index_mut_usize Array.index_mut_usize
  apply bind_step (array_index_ok a i hi); rfl

private theorem usize_sub_ok (x y : Std.Usize) (h : y.val ≤ x.val) :
    ∃ z : Std.Usize, (x - y : Result Std.Usize) = ok z ∧ z.val = x.val - y.val := by
  refine ⟨⟨BitVec.ofNat UScalarTy.Usize.numBits (x.val - y.val)⟩, ?_, ?_⟩
  · change UScalar.sub x y = _
    unfold UScalar.sub
    rw [ite_eq_right (by omega)]
  · change (BitVec.ofNat UScalarTy.Usize.numBits (x.val - y.val)).toNat = x.val - y.val
    rw [BitVec.toNat_ofNat]
    have hlt : x.val - y.val < 2 ^ UScalarTy.Usize.numBits := lt_of_le_of_lt (Nat.sub_le _ _) x.bv.isLt
    exact Nat.mod_eq_of_lt hlt

private theorem from_usize_u8_val (b : Std.U8) :
    (core.convert.num.FromUsizeU8.from b).val = b.val := by
  unfold core.convert.num.FromUsizeU8.from
  change (BitVec.setWidth UScalarTy.Usize.numBits b.bv).toNat = b.bv.toNat
  rw [BitVec.toNat_setWidth]
  have hlt : b.bv.toNat < 2 ^ UScalarTy.Usize.numBits := by
    have hb : b.bv.toNat < 256 := b.bv.isLt
    have hge : 256 ≤ 2 ^ UScalarTy.Usize.numBits := by
      have h255 : (255#usize).bv.toNat < 2 ^ UScalarTy.Usize.numBits := (255#usize).bv.isLt
      have hv : (255#usize).bv.toNat = 255 := rfl
      omega
    omega
  exact Nat.mod_eq_of_lt hlt

private theorem truncate_usize_u8_ok (x : Std.Usize) (hx : x.val < 256) :
    ∃ b : Std.U8,
      U8.Insts.Module_latticeTruncateTruncateUsize.truncate x = ok b ∧
      b.val = x.val := by
  unfold U8.Insts.Module_latticeTruncateTruncateUsize.truncate
  simp only [lift, bind_ok]
  refine ⟨UScalar.cast .U8 (x &&& core.convert.num.FromUsizeU8.from core.num.U8.MAX), rfl, ?_⟩
  change (BitVec.setWidth 8 (x.bv &&& (core.convert.num.FromUsizeU8.from core.num.U8.MAX).bv)).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  have hmax : (core.convert.num.FromUsizeU8.from core.num.U8.MAX).val = 255 := by
    rw [from_usize_u8_val]; rfl
  have hand : (x.bv &&& (core.convert.num.FromUsizeU8.from core.num.U8.MAX).bv).toNat = x.bv.toNat := by
    rw [BitVec.toNat_and]
    change x.val &&& (core.convert.num.FromUsizeU8.from core.num.U8.MAX).val = x.val
    rw [hmax]
    have h255 : (255 : ℕ) = 2 ^ 8 - 1 := by decide
    rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]
  rw [hand]; exact Nat.mod_eq_of_lt (show x.bv.toNat < 2 ^ 8 by exact hx)

private theorem u8ToVcvio_val (b : Std.U8) : (u8ToVcvio b).toNat = b.val := rfl

private theorem getByteD_pos (ba : ByteArray) (k : ℕ) (hk : k < ba.size) :
    getByteD ba k = ba[k]'hk := by
  unfold getByteD
  rw [getElem?_pos ba k hk]; rfl

private theorem getByteD_neg (ba : ByteArray) (k : ℕ) (hk : ¬ k < ba.size) :
    getByteD ba k = 0 := by
  unfold getByteD
  rw [getElem?_neg ba k hk]; rfl

private theorem getByteD_listU8ToByteArray (l : List Std.U8) (k : ℕ) (hk : k < l.length) :
    getByteD (listU8ToByteArray l) k = u8ToVcvio (l[k]'hk) := by
  rw [getByteD_pos _ k (by simp [listU8ToByteArray_size, hk])]
  change (l.map u8ToVcvio).toArray[k]'(by simp [hk]) = u8ToVcvio (l[k]'hk)
  simp

private theorem getByteD_shake256_eq_xofByte (input : ByteArray) (n k : ℕ) (hk : k < n) :
    getByteD (VCVio.Algorithms.Keccak.shake256 input n) k =
      xofByte (VCVio.Algorithms.Keccak.absorb input 136 0x1f) 136 k := by
  unfold VCVio.Algorithms.Keccak.shake256
  have hsz : k < (VCVio.Algorithms.Keccak.squeezeXof (VCVio.Algorithms.Keccak.absorb input 136 0x1f) 136 n).size := by
    rw [VCVio.Algorithms.Keccak.squeezeXof_size _ 136 n (by decide)]; exact hk
  rw [getByteD_pos _ k hsz]
  exact squeezeXof_getElem _ 136 n k (by decide) hk

private theorem getByteD_shake128_eq_xofByte (input : ByteArray) (n k : ℕ) (hk : k < n) :
    getByteD (VCVio.Algorithms.Keccak.shake128 input n) k =
      xofByte (VCVio.Algorithms.Keccak.absorb input 168 0x1f) 168 k := by
  unfold VCVio.Algorithms.Keccak.shake128
  have hsz : k < (VCVio.Algorithms.Keccak.squeezeXof (VCVio.Algorithms.Keccak.absorb input 168 0x1f) 168 n).size := by
    rw [VCVio.Algorithms.Keccak.squeezeXof_size _ 168 n (by decide)]; exact hk
  rw [getByteD_pos _ k hsz]
  exact squeezeXof_getElem _ 168 n k (by decide) hk

private theorem listU8ToByteArray_eq_vectorToByteArray {n : ℕ} (l : List Std.U8) (hl : l.length = n) :
    listU8ToByteArray l =
      vectorToByteArray (Vector.ofFn fun i : Fin n => u8ToVcvio (l[i.val]'(by omega))) := by
  apply ByteArray.ext
  apply _root_.Array.ext
  · simp [listU8ToByteArray, vectorToByteArray, hl]
  · intro i hi1 hi2
    have hilt : i < n := by simp [listU8ToByteArray, hl] at hi1; exact hi1
    simp only [listU8ToByteArray, vectorToByteArray]
    change (l.map u8ToVcvio).toArray[i]'(by simp [hl, hilt]) =
      (Vector.ofFn fun j : Fin n => u8ToVcvio (l[j.val]'(by omega))).toArray[i]'(by simp [hilt])
    simp

/-! ## Part 1: `bit_set` specification -/

/-- Exact specification of `ml_dsa.sampling.bit_set`. -/
theorem bit_set_spec (z : Slice Std.U8) (i : Std.Usize) (hi : i.val / 8 < z.val.length) :
    ml_dsa.sampling.bit_set z i =
      ok (decide (((z.val[i.val / 8]'hi).val / 2 ^ (i.val % 8)) % 2 ≠ 0)) := by
  unfold ml_dsa.sampling.bit_set
  set bit_index := i &&& 7#usize
  have hbit_val : bit_index.val = i.val % 8 := by
    have hand : bit_index.val = i.val &&& (7#usize).val := BitVec.toNat_and i.bv (7#usize).bv
    rw [hand]
    have h7 : (7#usize).val = 2 ^ 3 - 1 := rfl
    rw [h7, Nat.and_two_pow_sub_one_eq_mod]
  have hlt3 : 3 < UScalarTy.Usize.numBits := by
    have h255 : (255#usize).bv.toNat < 2 ^ UScalarTy.Usize.numBits := (255#usize).bv.isLt
    have hv : (255#usize).bv.toNat = 255 := rfl
    by_contra hle
    have h1 : UScalarTy.Usize.numBits ≤ 3 := by omega
    have h2 : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) h1
    omega
  have hshr : (i >>> 3#i32 : Result Std.Usize) = ok ⟨i.bv >>> 3⟩ := by
    change UScalar.shiftRight_IScalar i 3#i32 = _
    unfold UScalar.shiftRight_IScalar
    rw [ite_eq_left (by decide)]
    unfold UScalar.shiftRight
    rw [ite_eq_left (by simpa using hlt3)]; rfl
  set byte_index : Std.Usize := ⟨i.bv >>> 3⟩
  have hbyte_val : byte_index.val = i.val / 8 := by
    change (i.bv >>> 3).toNat = i.bv.toNat / 8
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hidx := slice_index_ok z byte_index (by rw [hbyte_val]; exact hi)
  have hshl : (1#u8 <<< bit_index : Result Std.U8) = ok ⟨(1#u8).bv <<< bit_index.val⟩ := by
    change UScalar.shiftLeft 1#u8 bit_index = _
    unfold UScalar.shiftLeft
    rw [ite_eq_left (by simp [hbit_val]; omega)]; rfl
  apply bind_step (rfl : lift (i &&& 7#usize) = ok bit_index)
  apply bind_step hshr
  apply bind_step hidx
  apply bind_step hshl
  apply bind_step (rfl : lift _ = ok _)
  congr 1
  set b := z.val[byte_index.val]'(by rw [hbyte_val]; exact hi)
  have hb_eq : b = z.val[i.val / 8]'hi := by simp only [b, hbyte_val]
  rw [← hb_eq]
  have hm : bit_index.val < 8 := by rw [hbit_val]; exact Nat.mod_lt _ (by decide)
  have hpow_lt : 2 ^ bit_index.val < 256 := by
    have : 2 ^ bit_index.val ≤ 2 ^ 7 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  set maskU8 : Std.U8 := ⟨(1#u8).bv <<< bit_index.val⟩
  have hmask : maskU8.val = 2 ^ bit_index.val := by
    change ((1#u8).bv <<< bit_index.val).toNat = 2 ^ bit_index.val
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h1 : (1#u8).bv.toNat = 1 := rfl
    rw [h1, Nat.one_mul]
    change 2 ^ bit_index.val % 256 = 2 ^ bit_index.val
    exact Nat.mod_eq_of_lt hpow_lt
  have hand_val : (b &&& maskU8).val =
      if (b.val / 2 ^ bit_index.val) % 2 ≠ 0 then 2 ^ bit_index.val else 0 := by
    have hand2 : (b &&& maskU8).val = b.val &&& maskU8.val := BitVec.toNat_and b.bv maskU8.bv
    rw [hand2, hmask]
    have htest : (b.val &&& 2 ^ bit_index.val) =
        if b.val.testBit bit_index.val then 2 ^ bit_index.val else 0 := by
      rw [Nat.and_two_pow]
      cases b.val.testBit bit_index.val <;> simp
    rw [htest, Nat.testBit_eq_decide_div_mod_eq]
    by_cases h0 : b.val / 2 ^ bit_index.val % 2 = 1
    · simp [h0]
    · have hlt2 : b.val / 2 ^ bit_index.val % 2 < 2 := Nat.mod_lt _ (by decide)
      have hz : b.val / 2 ^ bit_index.val % 2 = 0 := by omega
      simp [hz]
  have hne_iff : ((b &&& maskU8) != 0#u8) =
      decide ((b.val / 2 ^ (i.val % 8)) % 2 ≠ 0) := by
    rw [← hbit_val]
    by_cases h0 : (b.val / 2 ^ bit_index.val) % 2 ≠ 0
    · rw [decide_eq_true h0]
      have hpos : (b &&& maskU8).val ≠ 0 := by
        rw [hand_val, ite_eq_left h0]; exact Nat.pos_iff_ne_zero.mp (Nat.two_pow_pos _)
      have hne : (b &&& maskU8) ≠ 0#u8 := fun heq => hpos (by rw [heq]; rfl)
      rw [bne_iff_ne]; exact hne
    · rw [decide_eq_false h0]
      have hz : (b &&& maskU8).val = 0 := by rw [hand_val, ite_eq_right h0]
      have heq : (b &&& maskU8) = 0#u8 := UScalar.eq_of_val_eq hz
      rw [heq]; rfl
  exact hne_iff

/-! ## Part 2: `coeff_from_three_bytes` specification -/

/-- Exact specification of `ml_dsa.sampling.coeff_from_three_bytes`. -/
theorem coeff_from_three_bytes_spec (b : Array Std.U8 3#usize) :
    let b0 := (b.val[0]'(by rw [b.property]; decide)).val
    let b1 := (b.val[1]'(by rw [b.property]; decide)).val
    let b2 := (b.val[2]'(by rw [b.property]; decide)).val
    let t := (b0 + Nat.shiftLeft b1 8 + Nat.shiftLeft b2 16) &&& 0x7FFFFF
    ml_dsa.sampling.coeff_from_three_bytes b =
      ok (⟨BitVec.ofNat 32 t⟩, decide (t < MLDSA.modulus)) := by
  intro b0 b1 b2 t
  unfold ml_dsa.sampling.coeff_from_three_bytes
  rw [array_index_ok b 0#usize (by decide), bind_ok,
      array_index_ok b 1#usize (by decide), bind_ok,
      array_index_ok b 2#usize (by decide), bind_ok]
  simp only [lift, bind_ok]
  have hor_shift : ∀ (x y : ℕ), y < 256 → (x <<< 8 ||| y) = x * 256 + y := by
    have hpow_or : ∀ (k x y : ℕ), y < 2 ^ k → (x * 2 ^ k ||| y) = x * 2 ^ k + y := by
      intro k
      induction k with
      | zero =>
        intro x y hy
        have hy0 : y = 0 := by omega
        subst hy0; simp
      | succ m ih =>
        intro x y hy
        have h1 : x * 2 ^ (m + 1) = 2 * (x * 2 ^ m) := by rw [Nat.pow_succ]; ring
        have h2 : y = 2 * (y / 2) + y % 2 := (Nat.div_add_mod y 2).symm
        have hbit : (2 * (x * 2 ^ m) ||| (2 * (y / 2) + y % 2)) =
            2 * (x * 2 ^ m ||| y / 2) + y % 2 := by
          apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_or]
          have hmod : y % 2 = 0 ∨ y % 2 = 1 := by omega
          cases k with
          | zero =>
            rcases hmod with h0 | h1'
            · simp [h0, Nat.testBit_zero]
            · simp [h1', Nat.testBit_zero]
          | succ k' =>
            rcases hmod with h0 | h1'
            · simp [h0, Nat.testBit_succ, Nat.testBit_or]
            · simp [h1', Nat.testBit_succ, Nat.testBit_or, show (2 * (y / 2) + 1) / 2 = y / 2 by omega,
                show (2 * (x * 2 ^ m ||| y / 2) + 1) / 2 = (x * 2 ^ m ||| y / 2) by omega]
        calc (x * 2 ^ (m + 1) ||| y)
            = (2 * (x * 2 ^ m) ||| (2 * (y / 2) + y % 2)) := by rw [h1, ← h2]
          _ = 2 * (x * 2 ^ m ||| y / 2) + y % 2 := hbit
          _ = 2 * (x * 2 ^ m + y / 2) + y % 2 := by rw [ih x (y / 2) (by rw [Nat.pow_succ] at hy; omega)]
          _ = x * 2 ^ (m + 1) + y := by omega
    intro x y hy
    rw [Nat.shiftLeft_eq]
    exact hpow_or 8 x y hy
  have hle : (core.num.U32.from_le_bytes (Array.make 4#usize
      [b.val[0]'(by rw [b.property]; decide),
       b.val[1]'(by rw [b.property]; decide),
       b.val[2]'(by rw [b.property]; decide), 0#u8])).val =
      b0 + Nat.shiftLeft b1 8 + Nat.shiftLeft b2 16 := by
    have h4 : ∀ (a0 a1 a2 a3 : Std.U8),
        (core.num.U32.from_le_bytes (Array.make 4#usize [a0, a1, a2, a3])).val =
          a0.val + a1.val * 256 + a2.val * 65536 + a3.val * 16777216 := by
      intro a0 a1 a2 a3
      unfold core.num.U32.from_le_bytes
      change (BitVec.cast rfl (BitVec.fromLEBytes [a0.bv, a1.bv, a2.bv, a3.bv])).toNat = _
      rw [BitVec.toNat_cast]
      simp only [BitVec.fromLEBytes, List.length_cons, List.length_nil,
        BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      have h0_lt : a0.val < 256 := a0.bv.isLt
      have h1_lt : a1.val < 256 := a1.bv.isLt
      have h2_lt : a2.val < 256 := a2.bv.isLt
      have h3_lt : a3.val < 256 := a3.bv.isLt
      have hcomm : ∀ x y : ℕ, x ||| y = y ||| x := Nat.lor_comm
      change (a0.val % 2 ^ 32 ||| (((a1.val % 2 ^ 24 ||| (((a2.val % 2 ^ 16 ||| (((a3.val % 2 ^ 8 ||| ((0 % 2 ^ 0 % 2 ^ 8) <<< 8) % 2 ^ 8) % 2 ^ 16) <<< 8) % 2 ^ 16) % 2 ^ 24) <<< 8) % 2 ^ 24) % 2 ^ 32) <<< 8) % 2 ^ 32) = _
      have h0_32 : a0.val < 2 ^ 32 := lt_trans h0_lt (by decide)
      have h1_24 : a1.val < 2 ^ 24 := lt_trans h1_lt (by decide)
      have h2_16 : a2.val < 2 ^ 16 := lt_trans h2_lt (by decide)
      have h3_8 : a3.val < 2 ^ 8 := h3_lt
      have h3_16 : a3.val < 2 ^ 16 := lt_trans h3_lt (by decide)
      simp only [Nat.zero_mod, Nat.zero_shiftLeft, Nat.or_zero,
        Nat.mod_eq_of_lt h0_32, Nat.mod_eq_of_lt h1_24, Nat.mod_eq_of_lt h2_16,
        Nat.mod_eq_of_lt h3_8, Nat.mod_eq_of_lt h3_16]
      have h3_sh : a3.val <<< 8 < 2 ^ 16 := by rw [Nat.shiftLeft_eq]; change a3.val * 256 < 65536; linarith
      rw [Nat.mod_eq_of_lt h3_sh, hcomm a2.val _, hor_shift _ _ h2_lt]
      have h23_lt : a3.val * 256 + a2.val < 2 ^ 24 := by
        calc a3.val * 256 + a2.val < 256 * 256 + 256 := by linarith
          _ < 2 ^ 24 := by decide
      have h23_sh : (a3.val * 256 + a2.val) <<< 8 < 2 ^ 24 := by
        rw [Nat.shiftLeft_eq]
        calc (a3.val * 256 + a2.val) * 2 ^ 8 ≤ (255 * 256 + 255) * 256 := by nlinarith
          _ < 2 ^ 24 := by decide
      rw [Nat.mod_eq_of_lt h23_lt, Nat.mod_eq_of_lt h23_sh, hcomm a1.val _, hor_shift _ _ h1_lt]
      have h123_lt : (a3.val * 256 + a2.val) * 256 + a1.val < 2 ^ 32 := by
        calc (a3.val * 256 + a2.val) * 256 + a1.val ≤ (255 * 256 + 255) * 256 + 255 := by nlinarith
          _ < 2 ^ 32 := by decide
      have h123_sh : ((a3.val * 256 + a2.val) * 256 + a1.val) <<< 8 < 2 ^ 32 := by
        rw [Nat.shiftLeft_eq]
        calc ((a3.val * 256 + a2.val) * 256 + a1.val) * 2 ^ 8 ≤ ((255 * 256 + 255) * 256 + 255) * 256 := by nlinarith
          _ < 2 ^ 32 := by decide
      rw [Nat.mod_eq_of_lt h123_lt, Nat.mod_eq_of_lt h123_sh, hcomm a0.val _, hor_shift _ _ h0_lt]
      ring
    rw [h4]
    have h0 : (0#u8).val = 0 := rfl
    have hsl : ∀ a n, Nat.shiftLeft a n = a * 2 ^ n := Nat.shiftLeft_eq
    rw [h0, hsl b1 8, hsl b2 16]
    change b0 + b1 * 256 + b2 * 65536 + 0 * 16777216 = b0 + b1 * 2 ^ 8 + b2 * 2 ^ 16
    ring
  set i3 := core.num.U32.from_le_bytes (Array.make 4#usize
      [b.val[0]'(by rw [b.property]; decide),
       b.val[1]'(by rw [b.property]; decide),
       b.val[2]'(by rw [b.property]; decide), 0#u8])
  have hz_eq : (i3 &&& 8388607#u32) = (⟨BitVec.ofNat 32 t⟩ : Std.U32) := by
    apply UScalar.eq_of_val_eq
    have ht_lt : t < 2 ^ 32 := by
      have : t < 2 ^ 23 := by
        dsimp only [t]
        have hmask : (0x7FFFFF : ℕ) = 2 ^ 23 - 1 := by decide
        rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt _ (by decide)
      omega
    have hand : (i3 &&& 8388607#u32).val = i3.val &&& (8388607#u32).val := BitVec.toNat_and i3.bv (8388607#u32).bv
    rw [hand, hle]
    change t = (BitVec.ofNat 32 t).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht_lt]
  have hz_val : (i3 &&& 8388607#u32).val = t := by
    rw [hz_eq]
    have ht_lt : t < 2 ^ 32 := by
      have : t < 2 ^ 23 := by
        dsimp only [t]
        have hmask : (0x7FFFFF : ℕ) = 2 ^ 23 - 1 := by decide
        rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt _ (by decide)
      omega
    change (BitVec.ofNat 32 t).toNat = t
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht_lt]
  unfold module_lattice.algebra.ElemBaseField.new
  simp only [bind_ok]
  congr 1; apply Prod.ext
  · exact hz_eq
  · have hq : ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q.val = MLDSA.modulus := by
      unfold ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q MLDSA.modulus; rfl
    change decide ((i3 &&& 8388607#u32).val < ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q.val) =
      decide (t < MLDSA.modulus)
    rw [hz_val, hq]

/-! ## Part 3: `sample_in_ball` refinement -/

private theorem minus_one_spec :
    ml_dsa.sampling.sample_in_ball.MINUS_ONE = ok 8380416#u32 := by
  unfold ml_dsa.sampling.sample_in_ball.MINUS_ONE
    ml_dsa.algebra.BaseField.Insts.Module_latticeAlgebraField.Q
    module_lattice.algebra.ElemBaseField.new
  have hsub : (8380417#u32 - 1#u32 : Result Std.U32) = ok 8380416#u32 := by
    change UScalar.sub 8380417#u32 1#u32 = ok 8380416#u32
    unfold UScalar.sub; rw [ite_eq_right (by decide)]; rfl
  apply bind_step hsub; rfl

private theorem one_spec :
    ml_dsa.sampling.sample_in_ball.ONE = ok 1#u32 := by
  unfold ml_dsa.sampling.sample_in_ball.ONE
    module_lattice.algebra.ElemBaseField.new
  rfl

private theorem findChosen_pos_ge (stream : ByteArray) (i fuel pos : ℕ) :
    pos ≤ (vcvioFindChosen stream i fuel pos).2 := by
  induction fuel generalizing pos with
  | zero => exact Nat.le_refl pos
  | succ f ih =>
    unfold vcvioFindChosen
    dsimp only
    split
    · omega
    · exact Nat.le_trans (by omega) (ih (pos + 1))

private theorem vcvioFindChosen_succ (stream : ByteArray) (i f pos : ℕ) :
    vcvioFindChosen stream i (f + 1) pos =
      if (getByteD stream pos).toNat ≤ i then ((getByteD stream pos).toNat, pos + 1)
      else vcvioFindChosen stream i f (pos + 1) := rfl

private theorem findChosen_fuel_indep (stream : ByteArray) (i pos : ℕ)
    (f1 f2 : ℕ) (h1 : (vcvioFindChosen stream i f1 pos).2 - pos < f1)
    (h2 : (vcvioFindChosen stream i f1 pos).2 - pos ≤ f2) :
    vcvioFindChosen stream i f2 pos = vcvioFindChosen stream i f1 pos := by
  induction f1 generalizing pos f2 with
  | zero => omega
  | succ f1' ih =>
    rw [vcvioFindChosen_succ] at h1 h2 ⊢
    by_cases hle : (getByteD stream pos).toNat ≤ i
    · rw [ite_eq_left hle] at h1 h2 ⊢
      cases f2 with
      | zero => omega
      | succ f2' => rw [vcvioFindChosen_succ, ite_eq_left hle]
    · rw [ite_eq_right hle] at h1 h2 ⊢
      have hge := findChosen_pos_ge stream i f1' (pos + 1)
      cases f2 with
      | zero => omega
      | succ f2' =>
        rw [vcvioFindChosen_succ, ite_eq_right hle]
        exact ih (pos + 1) f2' (by omega) (by omega)

/-- Inner rejection loop of `sample_in_ball` refines `vcvioFindChosen` when `finalPos ≤ 4096`. -/
private theorem sample_in_ball_inner_spec (input : ByteArray) (stream : ByteArray)
    (hstream_eq : stream = VCVio.Algorithms.Keccak.shake256 input 4096)
    (i : Std.Usize)
    (pos : ℕ) (hpos_pos : 1 ≤ pos) (ctx : ml_dsa.crypto.ShakeState) (j : Array Std.U8 1#usize)
    (hinv : Shake256SqueezingInv input (pos + 1) ctx)
    (hj : u8ToVcvio (j.val[0]'(by rw [j.property]; decide)) =
      xofByte (VCVio.Algorithms.Keccak.absorb input 136 0x1f) 136 pos)
    (hbound : (vcvioFindChosen stream i.val stream.size pos).2 ≤ 4096) :
    let (chosen, nextPos) := vcvioFindChosen stream i.val stream.size pos
    ∃ (ctx' : ml_dsa.crypto.ShakeState) (j' : Array Std.U8 1#usize),
      ml_dsa.sampling.sample_in_ball_loop0_loop0 ctx j i = ok (ctx', j') ∧
      Shake256SqueezingInv input nextPos ctx' ∧
      (j'.val[0]'(by rw [j'.property]; decide)).val = chosen ∧
      chosen ≤ i.val := by
  have hstream_sz : stream.size = 4096 := by
    rw [hstream_eq]; unfold VCVio.Algorithms.Keccak.shake256
    exact VCVio.Algorithms.Keccak.squeezeXof_size _ 136 4096 (by decide)
  have hstream_get : ∀ p, p < 4096 →
      getByteD stream p = xofByte (VCVio.Algorithms.Keccak.absorb input 136 0x1f) 136 p := by
    intro p hp; rw [hstream_eq]; exact getByteD_shake256_eq_xofByte input 4096 p hp
  set m : ℕ := stream.size - 1
  have hm_eq : stream.size = m + 1 := by omega
  have hm_val : m = 4095 := by omega
  have hrec : ∀ (steps : ℕ) (pos : ℕ) (ctx : ml_dsa.crypto.ShakeState) (j : Array Std.U8 1#usize),
      steps = (vcvioFindChosen stream i.val stream.size pos).2 - pos →
      1 ≤ pos → pos < 4096 →
      (vcvioFindChosen stream i.val stream.size pos).2 ≤ 4096 →
      Shake256SqueezingInv input (pos + 1) ctx →
      u8ToVcvio (j.val[0]'(by rw [j.property]; decide)) =
        xofByte (VCVio.Algorithms.Keccak.absorb input 136 0x1f) 136 pos →
      ∃ (ctx' : ml_dsa.crypto.ShakeState) (j' : Array Std.U8 1#usize),
        ml_dsa.sampling.sample_in_ball_loop0_loop0 ctx j i = ok (ctx', j') ∧
        Shake256SqueezingInv input (vcvioFindChosen stream i.val stream.size pos).2 ctx' ∧
        (j'.val[0]'(by rw [j'.property]; decide)).val = (vcvioFindChosen stream i.val stream.size pos).1 ∧
        (vcvioFindChosen stream i.val stream.size pos).1 ≤ i.val := by
    intro steps
    induction steps with
    | zero =>
      intro pos ctx j hsteps hpos1 hpos_lt hbound' hinv' hj'
      have hgt0 : pos + 1 ≤ (vcvioFindChosen stream i.val stream.size pos).2 := by
        rw [hm_eq, vcvioFindChosen_succ]
        split
        · omega
        · exact Nat.le_trans (by omega) (findChosen_pos_ge stream i.val m (pos + 1))
      omega
    | succ s ih =>
      intro pos ctx j hsteps hpos1 hpos_lt hbound' hinv' hj'
      have hb_eq : (getByteD stream pos).toNat = (j.val[0]'(by rw [j.property]; decide)).val := by
        rw [hstream_get pos hpos_lt, ← hj', u8ToVcvio_val]
      have hidx := array_index_ok j 0#usize (by decide)
      by_cases hle : (getByteD stream pos).toNat ≤ i.val
      · have hfc : vcvioFindChosen stream i.val stream.size pos = ((getByteD stream pos).toNat, pos + 1) := by
          rw [hm_eq, vcvioFindChosen_succ, ite_eq_left hle]
        rw [hfc]
        refine ⟨ctx, j, ?_, hinv', hb_eq.symm, hle⟩
        unfold ml_dsa.sampling.sample_in_ball_loop0_loop0
        apply loop_step_done
        dsimp only; unfold ml_dsa.sampling.sample_in_ball_loop0_loop0.body
        apply bind_step hidx
        apply bind_step (rfl : lift _ = ok _)
        have hnotgt : ¬ (core.convert.num.FromUsizeU8.from (j.val[(0#usize).val]'(by rw [j.property]; decide)) > i) := by
          change ¬ ((core.convert.num.FromUsizeU8.from _).val > i.val)
          rw [from_usize_u8_val]
          have : (j.val[(0#usize).val]'(by rw [j.property]; decide)).val = (getByteD stream pos).toNat := hb_eq.symm
          omega
        rw [ite_eq_right hnotgt]
      · have hfc_step : vcvioFindChosen stream i.val stream.size pos =
            vcvioFindChosen stream i.val m (pos + 1) := by
          rw [hm_eq, vcvioFindChosen_succ, ite_eq_right hle]
        have hpos1_le : pos + 1 ≤ (vcvioFindChosen stream i.val m (pos + 1)).2 :=
          findChosen_pos_ge stream i.val m (pos + 1)
        have hlt_fuel : (vcvioFindChosen stream i.val m (pos + 1)).2 - (pos + 1) < m := by
          rw [hfc_step] at hbound'; omega
        have hfc_eq : vcvioFindChosen stream i.val stream.size (pos + 1) =
            vcvioFindChosen stream i.val m (pos + 1) :=
          findChosen_fuel_indep stream i.val (pos + 1) m stream.size hlt_fuel (by omega)
        have hfc_next : vcvioFindChosen stream i.val stream.size pos =
            vcvioFindChosen stream i.val stream.size (pos + 1) := by
          rw [hfc_step, hfc_eq]
        have hpos1_lt : pos + 1 < 4096 := by
          by_contra hge
          have heq4096 : pos + 1 = 4096 := by omega
          have h0 : (getByteD stream 4096).toNat = 0 := by
            rw [getByteD_neg stream 4096 (by rw [hstream_sz]; omega)]; rfl
          have hfc4096 : vcvioFindChosen stream i.val stream.size (pos + 1) = (0, 4097) := by
            rw [heq4096, hm_eq, vcvioFindChosen_succ, h0, ite_eq_left (by omega)]
          rw [hfc_next, hfc4096] at hbound'; omega
        obtain ⟨ctx1, out1, hsq, hinv1, hlen1, hbytes1⟩ :=
          shake256_squeeze_from_squeezing_spec hinv' (Array.to_slice j)
        have hlen_j : (Array.to_slice j).val.length = 1 := by
          simp [Array.to_slice, Slice.from_val, j.property]
        have hout1_len : out1.val.length = 1 := by rw [hlen1, hlen_j]
        let j1 := j.from_slice out1
        have hj1_val : j1.val = out1.val := by
          unfold j1 Array.from_slice
          rw [dite_eq_left (by simpa using hout1_len)]; simp [Array.from_val]
        have hj1_byte : u8ToVcvio (j1.val[0]'(by rw [j1.property]; decide)) =
            xofByte (VCVio.Algorithms.Keccak.absorb input 136 0x1f) 136 (pos + 1) := by
          have hb0 := hbytes1 0 (by rw [hlen_j]; decide)
          simpa [hj1_val] using hb0
        have hinv1' : Shake256SqueezingInv input ((pos + 1) + 1) ctx1 := by
          simpa [hlen_j] using hinv1
        obtain ⟨ctx', j', hloop', hinv_end, hj'_val, hchosen_le⟩ :=
          ih (pos + 1) ctx1 j1 (by rw [← hfc_next]; omega) (by omega) hpos1_lt
            (by rw [← hfc_next]; exact hbound') hinv1' hj1_byte
        rw [hfc_next]
        refine ⟨ctx', j', ?_, hinv_end, hj'_val, hchosen_le⟩
        unfold ml_dsa.sampling.sample_in_ball_loop0_loop0
        apply loop_step_cont (a' := (ctx1, j1))
        · dsimp only; unfold ml_dsa.sampling.sample_in_ball_loop0_loop0.body
          apply bind_step hidx
          apply bind_step (rfl : lift _ = ok _)
          have hgt : core.convert.num.FromUsizeU8.from (j.val[(0#usize).val]'(by rw [j.property]; decide)) > i := by
            change (core.convert.num.FromUsizeU8.from _).val > i.val
            rw [from_usize_u8_val]
            have : (j.val[(0#usize).val]'(by rw [j.property]; decide)).val = (getByteD stream pos).toNat := hb_eq.symm
            omega
          rw [ite_eq_left hgt]
          unfold Array.to_slice_mut
          apply bind_step (rfl : lift _ = ok _)
          apply bind_step hsq
          rfl
        · exact hloop'
  have hpos_lt : pos < 4096 := by
    by_contra hge
    have h0 : (getByteD stream pos).toNat = 0 := by
      rw [getByteD_neg stream pos (by rw [hstream_sz]; omega)]; rfl
    have hfc : vcvioFindChosen stream i.val stream.size pos = (0, pos + 1) := by
      rw [hm_eq, vcvioFindChosen_succ, h0, ite_eq_left (by omega)]
    rw [hfc] at hbound; omega
  exact hrec ((vcvioFindChosen stream i.val stream.size pos).2 - pos) pos ctx j rfl hpos_pos hpos_lt hbound hinv hj

private theorem sampleInBallTrace_pos_mono (stream : ByteArray) (signs hi fuel i : ℕ)
    (out : _root_.Array Coeff) (pos signIdx : ℕ) :
    pos ≤ (vcvioSampleInBallTrace stream signs hi fuel i out pos signIdx).2 := by
  induction fuel generalizing i out pos signIdx with
  | zero => exact Nat.le_refl pos
  | succ f ih =>
    unfold vcvioSampleInBallTrace
    split
    · unfold vcvioSampleInBallStep
      dsimp only
      exact Nat.le_trans (findChosen_pos_ge stream i stream.size pos) (ih _ _ _ _)
    · exact Nat.le_refl pos

private theorem sampleInBallStep_size (stream : ByteArray) (signs i : ℕ)
    (out : _root_.Array Coeff) (pos signIdx : ℕ) :
    (vcvioSampleInBallStep stream signs i out pos signIdx).1.size = out.size := by
  unfold vcvioSampleInBallStep
  simp [_root_.Array.set!]

/-- Convert a 48-byte Aeneas array into VCVio's ML-DSA-65 commitment hash `CommitHashBytes mldsa65`. -/
def array48ToCommitHash (rho : Array Std.U8 48#usize) : MLDSA.CommitHashBytes MLDSA.mldsa65 :=
  Vector.ofFn fun i => u8ToVcvio (rho.val[i.val]'(by rw [rho.property]; exact i.isLt))

private theorem sample_in_ball_outer_spec (input stream : ByteArray)
    (hstream_eq : stream = VCVio.Algorithms.Keccak.shake256 input 4096)
    (signs : ℕ) (hsigns_eq : signs = vcvioSampleInBallSigns stream)
    (s3 : Array Std.U8 8#usize)
    (hs3_bytes : ∀ k (hk : k < 8),
      (s3.val[k]'(by rw [s3.property]; simp; omega)).val = (getByteD stream k).toNat) :
    ∀ (rem : ℕ) (start : Std.Usize),
      rem = 256 - start.val → 207 ≤ start.val → start.val ≤ 256 →
      ∀ (c : module_lattice.algebra.Polynomial) (out : _root_.Array Coeff)
        (ctx : ml_dsa.crypto.ShakeState) (j : Array Std.U8 1#usize) (pos : ℕ),
      out.size = 256 →
      (∀ idx : Fin 256,
        (c.val[idx.val]'(by rw [c.property]; exact idx.isLt)).val < MLDSA.modulus ∧
        ((c.val[idx.val]'(by rw [c.property]; exact idx.isLt)).val : MLDSA.Coeff) = out.getD idx.val 0) →
      1 ≤ pos →
      Shake256SqueezingInv input pos ctx →
      (vcvioSampleInBallTrace stream signs 256 rem start.val out pos (start.val - 207)).2 ≤ 4096 →
      ∃ c' : module_lattice.algebra.Polynomial,
        ml_dsa.sampling.sample_in_ball_loop0 { start := start, «end» := 256#usize } 49#usize c ctx s3 j = ok c' ∧
        ∀ idx : Fin 256,
          (c'.val[idx.val]'(by rw [c'.property]; exact idx.isLt)).val < MLDSA.modulus ∧
          ((c'.val[idx.val]'(by rw [c'.property]; exact idx.isLt)).val : MLDSA.Coeff) =
            (vcvioSampleInBallTrace stream signs 256 rem start.val out pos (start.val - 207)).1.getD idx.val 0 := by
  intro rem
  induction rem with
  | zero =>
    intro start hrem hge hle c out ctx j pos hout_sz hc_inv _hpos1 hctx_inv hbound
    refine ⟨c, ?_, hc_inv⟩
    unfold ml_dsa.sampling.sample_in_ball_loop0
    apply loop_step_done
    dsimp only; unfold ml_dsa.sampling.sample_in_ball_loop0.body
    rw [range_next_ge start 256#usize (by simp; omega), bind_ok]; rfl
  | succ r ih =>
    intro start hrem hge hle c out ctx j pos hout_sz hc_inv hpos1 hctx_inv hbound
    have hlt : start.val < 256 := by omega
    obtain ⟨start1, hnext, hs1_val⟩ := range_next_lt start 256#usize (by simp; omega)
    have htrace_step :
        vcvioSampleInBallTrace stream signs 256 (r + 1) start.val out pos (start.val - 207) =
        let (out1, pos1, signIdx1) := vcvioSampleInBallStep stream signs start.val out pos (start.val - 207)
        vcvioSampleInBallTrace stream signs 256 r (start.val + 1) out1 pos1 signIdx1 := by
      change (if start.val < 256 then _ else _) = _
      rw [ite_eq_left hlt]
    rw [htrace_step] at hbound ⊢
    dsimp only at hbound ⊢
    set fc := vcvioFindChosen stream start.val stream.size pos
    have hfc_eq : vcvioFindChosen stream start.val stream.size pos = fc := rfl
    have hpos1_step : (vcvioSampleInBallStep stream signs start.val out pos (start.val - 207)).2.1 = fc.2 := by
      unfold vcvioSampleInBallStep; rfl
    have hfc_bound : fc.2 ≤ 4096 := by
      have hmono := sampleInBallTrace_pos_mono stream signs 256 r (start.val + 1)
        (vcvioSampleInBallStep stream signs start.val out pos (start.val - 207)).1
        fc.2
        (vcvioSampleInBallStep stream signs start.val out pos (start.val - 207)).2.2
      rw [hpos1_step] at hbound
      exact Nat.le_trans hmono hbound
    obtain ⟨ctx1, outJ, hsqJ, hinvJ, hlenJ, hbytesJ⟩ :=
      shake256_squeeze_from_squeezing_spec hctx_inv (Array.to_slice j)
    have hj_len : (Array.to_slice j).val.length = 1 := by simp [Array.to_slice, Slice.from_val, j.property]
    have houtJ_len : outJ.val.length = 1 := by rw [hlenJ, hj_len]
    let j1 := j.from_slice outJ
    have hj1_val : j1.val = outJ.val := by
      unfold j1 Array.from_slice
      rw [dite_eq_left (by simpa using houtJ_len)]; simp [Array.from_val]
    have hj1_byte : u8ToVcvio (j1.val[0]'(by rw [j1.property]; decide)) =
        xofByte (VCVio.Algorithms.Keccak.absorb input 136 0x1f) 136 pos := by
      have hb0 := hbytesJ 0 (by rw [hj_len]; decide)
      simpa [hj1_val] using hb0
    have hinvJ' : Shake256SqueezingInv input (pos + 1) ctx1 := by simpa [hj_len] using hinvJ
    obtain ⟨ctx2, j2, hinner, hinv2, hj2_val, hchosen_le⟩ :=
      sample_in_ball_inner_spec input stream hstream_eq start pos hpos1 ctx1 j1 hinvJ' hj1_byte hfc_bound
    have hj2_idx := array_index_ok j2 0#usize (by decide)
    set j3 := core.convert.num.FromUsizeU8.from (j2.val[0]'(by rw [j2.property]; decide))
    have hj3_val : j3.val = fc.1 := by rw [from_usize_u8_val, hj2_val]
    have hchosen_le' : fc.1 ≤ start.val := hchosen_le
    have hj3_lt : j3.val < 256 := by rw [hj3_val]; omega
    have he_ok := ha_index_ok c j3 (by simpa using hj3_lt)
    have hmut_i := ha_index_mut_ok c start (by simp; omega)
    obtain ⟨i2, hi2_eq, hi2_val⟩ := usize_add_ok start 49#usize (by have := start.hBounds; scalar_tac)
    have hi2_val' : i2.val = start.val + 49 := by simpa using hi2_val
    obtain ⟨i3, hi3_eq, hi3_val⟩ := usize_sub_ok i2 256#usize (by simp [hi2_val']; omega)
    have hi3_val' : i3.val = start.val - 207 := by simp [hi2_val'] at hi3_val; omega
    have hi3_lt64 : i3.val < 64 := by omega
    have hbit_ok := bit_set_spec (Array.to_slice s3) i3 (by simp [Array.to_slice, Slice.from_val, s3.property]; omega)
    have hbit_val :
        decide (((((Array.to_slice s3).val[i3.val / 8]'(by simp [Array.to_slice, Slice.from_val, s3.property]; omega)).val /
          2 ^ (i3.val % 8)) % 2 ≠ 0)) =
        decide (((signs / 2 ^ (start.val - 207)) % 2) ≠ 0) := by
      rw [← hi3_val']
      have hsbit := vcvioSampleInBallSigns_bit stream i3.val hi3_lt64
      rw [hsigns_eq, hsbit, ← hs3_bytes (i3.val / 8) (by omega)]
      simp [Array.to_slice, Slice.from_val]
    set bsign := decide (((signs / 2 ^ (start.val - 207)) % 2) ≠ 0)
    set e := c.val[j3.val]'(by rw [c.property]; exact hj3_lt)
    set a := Std.Array.set c start e
    set signElem : module_lattice.algebra.Elem := if bsign then 8380416#u32 else 1#u32
    have hmut_j3 := ha_index_mut_ok a j3 (by simpa using hj3_lt)
    set a1 := Std.Array.set a j3 signElem
    set out1 := (vcvioSampleInBallStep stream signs start.val out pos (start.val - 207)).1
    have hout1_sz : out1.size = 256 := by rw [sampleInBallStep_size, hout_sz]
    have ha1_inv : ∀ idx : Fin 256,
        (a1.val[idx.val]'(by rw [a1.property]; exact idx.isLt)).val < MLDSA.modulus ∧
        ((a1.val[idx.val]'(by rw [a1.property]; exact idx.isLt)).val : MLDSA.Coeff) = out1.getD idx.val 0 := by
      intro idx
      have hout1_def : out1 = (out.set! start.val (out.getD fc.1 0)).set! fc.1
          (if ((signs / 2 ^ (start.val - 207)) % 2) = 0 then (1 : Coeff) else (-1 : Coeff)) := by
        unfold out1 vcvioSampleInBallStep; rw [hfc_eq]
      rw [hout1_def]
      by_cases h1 : idx.val = fc.1
      · have hset1 : (a1.val[idx.val]'(by rw [a1.property]; exact idx.isLt)) = signElem := by
          have hidx_eq : idx.val = j3.val := by rw [h1, hj3_val]
          simp only [a1, Std.Array.set, Array.from_val, hidx_eq]
          exact List.getElem_set_self _
        rw [hset1]
        have hget1 : ((out.set! start.val (out.getD fc.1 0)).set! fc.1
            (if ((signs / 2 ^ (start.val - 207)) % 2) = 0 then (1 : Coeff) else (-1 : Coeff))).getD idx.val 0 =
            (if ((signs / 2 ^ (start.val - 207)) % 2) = 0 then (1 : Coeff) else (-1 : Coeff)) := by
          rw [h1, _root_.Array.getD_eq_getD_getElem?, _root_.Array.set!, _root_.Array.getElem?_setIfInBounds]
          have hlt_sz : fc.1 < out.size := by omega
          simp [hlt_sz]
        rw [hget1]
        by_cases hbit0 : (signs / 2 ^ (start.val - 207)) % 2 = 0
        · have hbs : bsign = false := by simp [bsign, hbit0]
          simp [signElem, hbs, hbit0, MLDSA.modulus]
        · have hbs : bsign = true := by simp [bsign, hbit0]
          simp only [signElem, hbs, ↓reduceIte, hbit0]
          constructor
          · have hval : (8380416#u32).val = 8380416 := rfl
            rw [hval]; unfold MLDSA.modulus; omega
          · have hval : (8380416#u32).val = 8380416 := rfl
            rw [hval]
            have hadd : ((8380416 : ℕ) : MLDSA.Coeff) + 1 = 0 := by
              rw [← Nat.cast_one, ← Nat.cast_add, show 8380416 + 1 = 8380417 from rfl]
              exact ZMod.natCast_self 8380417
            exact eq_neg_of_add_eq_zero_left hadd
      · have hset1 : (a1.val[idx.val]'(by rw [a1.property]; exact idx.isLt)) =
            (a.val[idx.val]'(by rw [a.property]; exact idx.isLt)) := by
          simp only [a1, Std.Array.set, Array.from_val]
          rw [List.getElem_set_ne (by rw [hj3_val]; exact Ne.symm h1)]
        rw [hset1]
        have hget1 : ((out.set! start.val (out.getD fc.1 0)).set! fc.1
            (if ((signs / 2 ^ (start.val - 207)) % 2) = 0 then (1 : Coeff) else (-1 : Coeff))).getD idx.val 0 =
            (out.set! start.val (out.getD fc.1 0)).getD idx.val 0 := by
          rw [_root_.Array.getD_eq_getD_getElem?, _root_.Array.getD_eq_getD_getElem?,
              _root_.Array.set!, _root_.Array.getElem?_setIfInBounds]
          simp [Ne.symm h1]
        rw [hget1]
        by_cases h2 : idx.val = start.val
        · have hset2 : (a.val[idx.val]'(by rw [a.property]; exact idx.isLt)) = e := by
            simp only [a, Std.Array.set, Array.from_val, h2]
            exact List.getElem_set_self _
          rw [hset2]
          have hget2 : (out.set! start.val (out.getD fc.1 0)).getD idx.val 0 = out.getD fc.1 0 := by
            rw [h2, _root_.Array.getD_eq_getD_getElem?, _root_.Array.set!, _root_.Array.getElem?_setIfInBounds]
            have hlt_sz : start.val < out.size := by omega
            simp [hlt_sz]
          rw [hget2]
          simpa [e, hj3_val] using hc_inv ⟨fc.1, by omega⟩
        · have hset2 : (a.val[idx.val]'(by rw [a.property]; exact idx.isLt)) =
              (c.val[idx.val]'(by rw [c.property]; exact idx.isLt)) := by
            simp only [a, Std.Array.set, Array.from_val]
            rw [List.getElem_set_ne (Ne.symm h2)]
          rw [hset2]
          have hget2 : (out.set! start.val (out.getD fc.1 0)).getD idx.val 0 = out.getD idx.val 0 := by
            rw [_root_.Array.getD_eq_getD_getElem?, _root_.Array.getD_eq_getD_getElem?,
                _root_.Array.set!, _root_.Array.getElem?_setIfInBounds]
            simp [Ne.symm h2]
          rw [hget2]
          exact hc_inv idx
    have hpos1_eq : (vcvioSampleInBallStep stream signs start.val out pos (start.val - 207)).2.1 = fc.2 := by
      unfold vcvioSampleInBallStep; rfl
    have hsi1_eq : (vcvioSampleInBallStep stream signs start.val out pos (start.val - 207)).2.2 = start1.val - 207 := by
      unfold vcvioSampleInBallStep; dsimp only; omega
    have hstart1_eq : start.val + 1 = start1.val := hs1_val.symm
    rw [hpos1_eq, hsi1_eq, hstart1_eq] at hbound ⊢
    have hfc_pos : 1 ≤ fc.2 := Nat.le_trans hpos1 (findChosen_pos_ge stream start.val stream.size pos)
    obtain ⟨c', hloop', hc'_inv⟩ := ih start1 (by omega) (by omega) (by omega) a1 out1 ctx2 j2 fc.2
      hout1_sz ha1_inv hfc_pos hinv2 hbound
    refine ⟨c', ?_, hc'_inv⟩
    unfold ml_dsa.sampling.sample_in_ball_loop0
    apply loop_step_cont (a' := ({ start := start1, «end» := 256#usize }, a1, ctx2, j2))
    · dsimp only; unfold ml_dsa.sampling.sample_in_ball_loop0.body
      apply bind_step hnext
      unfold Array.to_slice_mut
      apply bind_step (rfl : lift _ = ok _)
      apply bind_step hsqJ
      apply bind_step hinner
      apply bind_step hj2_idx
      apply bind_step (rfl : lift _ = ok _)
      apply bind_step he_ok
      apply bind_step hmut_i
      dsimp only
      apply bind_step (rfl : lift _ = ok _)
      apply bind_step hi2_eq
      apply bind_step hi3_eq
      apply bind_step hbit_ok
      rw [hbit_val]
      have hbranch : (if bsign = true then (do
          let e2 ← ml_dsa.sampling.sample_in_ball.MINUS_ONE
          ok (a, e2))
        else (do
          let e2 ← ml_dsa.sampling.sample_in_ball.ONE
          ok (a, e2))) = ok (a, signElem) := by
        by_cases hbs : bsign = true
        · rw [ite_eq_left hbs]; apply bind_step minus_one_spec; simp [signElem, hbs]
        · rw [ite_eq_right hbs]; apply bind_step one_spec; simp [signElem, hbs]
      apply bind_step hbranch
      apply bind_step hmut_j3
      rfl
    · exact hloop'

/-- End-to-end refinement of `ml_dsa.sampling.sample_in_ball` for ML-DSA-65 (`tau = 49`)
    against `MLDSA.Concrete.pureShake.sampleInBall MLDSA.mldsa65`. -/
theorem sample_in_ball_refines_vcvio (rho : Array Std.U8 48#usize)
    (hsuff : sampleInBallWithin4096 (array48ToCommitHash rho)) :
    ∃ c : module_lattice.algebra.Polynomial,
      ml_dsa.sampling.sample_in_ball (Array.to_slice rho) 49#usize = ok c ∧
      ∀ idx : Fin 256,
        (c.val[idx.val]'(by rw [c.property]; exact idx.isLt)).val < MLDSA.modulus ∧
        ((c.val[idx.val]'(by rw [c.property]; exact idx.isLt)).val : MLDSA.Coeff) =
          (MLDSA.Concrete.pureShake.sampleInBall MLDSA.mldsa65 (array48ToCommitHash rho)).get idx := by
  set seed : MLDSA.CommitHashBytes MLDSA.mldsa65 := array48ToCommitHash rho
  set input : ByteArray := vectorToByteArray seed
  have hrho_ba : listU8ToByteArray (Array.to_slice rho).val = input := by
    apply ByteArray.ext; apply _root_.Array.ext
    · simp [listU8ToByteArray, input, seed, array48ToCommitHash, vectorToByteArray, Array.to_slice, Slice.from_val, rho.property, MLDSA.mldsa65]; rfl
    · intro i hi1 hi2
      have hilt : i < 48 := by simp [listU8ToByteArray, Array.to_slice, Slice.from_val, rho.property] at hi1; exact hi1
      simp only [listU8ToByteArray, input, seed, array48ToCommitHash, vectorToByteArray, Array.to_slice, Slice.from_val]
      change (rho.val.map u8ToVcvio).toArray[i]'(by simp [rho.property, hilt]) =
        (Vector.ofFn fun j : Fin 48 => u8ToVcvio (rho.val[j.val]'(by rw [rho.property]; exact j.isLt))).toArray[i]'(by simp [hilt])
      simp
  generalize hstream_eq : VCVio.Algorithms.Keccak.shake256 input 4096 = stream
  have hstream_sz : stream.size = 4096 := by
    rw [← hstream_eq]; unfold VCVio.Algorithms.Keccak.shake256
    exact VCVio.Algorithms.Keccak.squeezeXof_size _ 136 4096 (by decide)
  generalize hsigns_eq : vcvioSampleInBallSigns stream = signs
  -- Initial polynomial c0 = all zeros
  have hc0_ok : module_lattice.algebra.Polynomial.Insts.CoreDefaultDefault.default =
      ok (Array.repeat 256#usize 0#u32) := by
    unfold module_lattice.algebra.Polynomial.Insts.CoreDefaultDefault.default
      Aeneas.Std.Mono.ha_default Aeneas.Std.Mono.MonoDefault.default
      Aeneas.Std.Mono.instMonoDefaultArray
    simp [Aeneas.Std.Mono.MonoDefault.default]
  -- Initial SHAKE256 default + absorb rho + squeeze 8 sign bytes
  obtain ⟨ss0, hss0, hinv0⟩ := shake256_default_spec
  obtain ⟨ctx0, habs0, hinv_abs⟩ := shake256_absorb_spec hinv0 (Array.to_slice rho)
  have hinv_abs' : Shake256AbsorbingInv input ctx0 := by
    rw [ByteArray.empty_append, hrho_ba] at hinv_abs; exact hinv_abs
  let s0 : Array Std.U8 8#usize := Array.repeat 8#usize 0#u8
  obtain ⟨ctx1, s2, hsq0, hinv1, hs2_ba⟩ :=
    shake256_squeeze_from_absorbing_spec hinv_abs' (Array.to_slice s0)
  have hs0_len : (Array.to_slice s0).val.length = 8 := by
    simp [s0, Array.to_slice, Slice.from_val]
  have hs2_len : s2.val.length = 8 := by
    have := congrArg ByteArray.size hs2_ba
    simp [listU8ToByteArray_size] at this; exact this
  let s3 : Array Std.U8 8#usize := s0.from_slice s2
  have hs3_val : s3.val = s2.val := by
    unfold s3 Array.from_slice
    rw [dite_eq_left (by simpa using hs2_len)]; simp [Array.from_val]
  have hs3_bytes : ∀ k (hk : k < 8),
      (s3.val[k]'(by rw [s3.property]; simp; omega)).val = (getByteD stream k).toNat := by
    intro k hk
    have h1 := congrArg (fun ba => getByteD ba k) hs2_ba
    have h2 : getByteD (listU8ToByteArray s2.val) k = u8ToVcvio (s2.val[k]'(by omega)) :=
      getByteD_listU8ToByteArray s2.val k (by omega)
    have h3 : getByteD (VCVio.Algorithms.Keccak.shake256 input (Array.to_slice s0).val.length) k =
        getByteD stream k := by
      rw [← hstream_eq, hs0_len, getByteD_shake256_eq_xofByte input 8 k hk,
          getByteD_shake256_eq_xofByte input 4096 k (by omega)]
    rw [h2, h3] at h1
    rw [← h1, u8ToVcvio_val]
    simp [hs3_val]
  have hinv1' : Shake256SqueezingInv input 8 ctx1 := by simpa [hs0_len] using hinv1
  have hinit_inv : ∀ idx : Fin 256,
      ((Array.repeat 256#usize 0#u32).val[idx.val]'(by rw [(Array.repeat 256#usize 0#u32).property]; exact idx.isLt)).val < MLDSA.modulus ∧
      (((Array.repeat 256#usize 0#u32).val[idx.val]'(by rw [(Array.repeat 256#usize 0#u32).property]; exact idx.isLt)).val : MLDSA.Coeff) =
        (_root_.Array.replicate 256 (0 : Coeff)).getD idx.val 0 := by
    intro idx
    have hrep : (Array.repeat 256#usize 0#u32).val[idx.val]'(by rw [(Array.repeat 256#usize 0#u32).property]; exact idx.isLt) = 0#u32 := by
      have h1 : ∀ (n : Std.Usize) (v : Std.U32) (k : ℕ) (hk : k < n.val),
          (Array.repeat n v).val[k]'(by rw [(Array.repeat n v).property]; exact hk) = v := by
        intro n v k hk; unfold Array.repeat; simp only [Array.from_val]; exact List.getElem_replicate _
      exact h1 256#usize 0#u32 idx.val idx.isLt
    rw [hrep]
    constructor
    · unfold MLDSA.modulus; change 0 < 8380417; omega
    · rw [_root_.Array.getD_eq_getD_getElem?, _root_.Array.getElem?_replicate, ite_eq_left idx.isLt]
      rfl
  have hrd : ringDegree = 256 := rfl
  have htau : mldsa65.tau = 49 := rfl
  have hsub207 : 256 - 49 = 207 := rfl
  have h207 : (207#usize).val = 207 := rfl
  have hsuff' : (vcvioSampleInBallTrace stream signs 256 49 207 (_root_.Array.replicate 256 0) 8 0).2 ≤ 4096 := by
    unfold sampleInBallWithin4096 at hsuff
    dsimp only at hsuff
    rw [show vectorToByteArray (array48ToCommitHash rho) = input from rfl, hstream_eq, hsigns_eq, hrd, htau, hsub207] at hsuff
    exact hsuff
  have hsuff'' : (vcvioSampleInBallTrace stream signs 256 49 (207#usize).val
      (_root_.Array.replicate 256 0) 8 ((207#usize).val - 207)).2 ≤ 4096 := by
    rw [h207, Nat.sub_self]; exact hsuff'
  obtain ⟨c', hloop, hc'_inv⟩ := sample_in_ball_outer_spec input stream hstream_eq.symm signs hsigns_eq.symm s3 hs3_bytes 49 207#usize (by decide) (by decide) (by decide)
    (Array.repeat 256#usize 0#u32) (_root_.Array.replicate 256 0) ctx1 (Array.make 1#usize [0#u8]) 8
    _root_.Array.size_replicate hinit_inv (by decide) hinv1' hsuff''
  refine ⟨c', ?_, fun idx => ?_⟩
  · unfold ml_dsa.sampling.sample_in_ball Aeneas.Std.Mono.range_into_iter
    apply bind_step hc0_ok
    apply bind_step hss0
    apply bind_step habs0
    unfold Array.to_slice_mut
    apply bind_step (rfl : lift _ = ok _)
    apply bind_step hsq0
    have hsub : (256#usize - 49#usize : Result Std.Usize) = ok 207#usize := by
      obtain ⟨z, hz_eq, hz_val⟩ := usize_sub_ok 256#usize 49#usize (by decide)
      have : z = 207#usize := UScalar.eq_of_val_eq (by simpa using hz_val)
      rw [hz_eq, this]
    apply bind_step hsub
    apply bind_step (rfl : ok ({ start := 207#usize, «end» := 256#usize } : core.ops.range.Range Std.Usize) = ok _)
    exact hloop
  · rw [sampleInBall_eq_trace (array48ToCommitHash rho)]
    have hget : ∀ (f : Fin ringDegree → Coeff), (LatticeCrypto.Poly.ofPi f).get idx = f idx :=
      fun f => LatticeCrypto.Poly.get_ofPi f idx
    rw [hget]
    dsimp only
    rw [h207, Nat.sub_self] at hc'_inv
    rw [show vectorToByteArray (array48ToCommitHash rho) = input from rfl, hstream_eq, hsigns_eq]
    have htr : vcvioSampleInBallTrace stream signs ringDegree mldsa65.tau (ringDegree - mldsa65.tau)
        (_root_.Array.replicate ringDegree 0) 8 0 =
        vcvioSampleInBallTrace stream signs 256 49 207 (_root_.Array.replicate 256 0) 8 0 := by
      rw [hrd, htau, hsub207]
    rw [htr]
    exact hc'_inv idx

/-! ## Part 4: `expand_a` refinement -/

private theorem expand_a_inner_loop_spec (input : ByteArray) (r s : Std.Usize)
    (hr : r.val < 6) (hs : s.val < 5)
    (matrix : ml_dsa.algebra.NttMatrix_1)
    (hfull : (vcvioRejUniform (VCVio.Algorithms.Keccak.shake128 input 4096)).size = 256)
    (ctx : ml_dsa.crypto.ShakeState_1)
    (hinv : Shake128AbsorbingInv input ctx) :
    let coeffs := vcvioRejUniform (VCVio.Algorithms.Keccak.shake128 input 4096)
    ∃ matrix' : ml_dsa.algebra.NttMatrix_1,
      ml_dsa.sampling.expand_a_loop0_loop0_loop0 matrix r s ctx 0#usize (Array.repeat 3#usize 0#u8) =
        ok matrix' ∧
      (∀ (r' : Fin 6) (s' : Fin 5) (j : Fin 256),
        if r'.val = r.val ∧ s'.val = s.val then
          let e := (((matrix'.val[r'.val]'(by rw [matrix'.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(matrix'.val[r'.val]'(by rw [matrix'.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).val[j.val]'(by rw [((matrix'.val[r'.val]'(by rw [matrix'.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(matrix'.val[r'.val]'(by rw [matrix'.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).property]; exact j.isLt))
          e.val < MLDSA.modulus ∧ (e.val : MLDSA.Coeff) = coeffs.getD j.val 0
        else
          (((matrix'.val[r'.val]'(by rw [matrix'.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(matrix'.val[r'.val]'(by rw [matrix'.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).val[j.val]'(by rw [((matrix'.val[r'.val]'(by rw [matrix'.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(matrix'.val[r'.val]'(by rw [matrix'.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).property]; exact j.isLt)) =
          (((matrix.val[r'.val]'(by rw [matrix.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(matrix.val[r'.val]'(by rw [matrix.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).val[j.val]'(by rw [((matrix.val[r'.val]'(by rw [matrix.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(matrix.val[r'.val]'(by rw [matrix.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).property]; exact j.isLt))) := by
  set stream := VCVio.Algorithms.Keccak.shake128 input 4096
  have hstream_sz : stream.size = 4096 := by
    unfold stream VCVio.Algorithms.Keccak.shake128
    exact VCVio.Algorithms.Keccak.squeezeXof_size _ 168 4096 (by decide)
  have hrd : ringDegree = 256 := rfl
  -- Helper: squeeze 3 bytes from either Absorbing (pos = 0) or Squeezing (pos > 0)
  have hsqueeze3 : ∀ (pos : ℕ) (ctx : ml_dsa.crypto.ShakeState_1) (buf : Array Std.U8 3#usize),
      (pos = 0 ∧ Shake128AbsorbingInv input ctx ∨ Shake128SqueezingInv input pos ctx) →
      pos + 3 ≤ 4096 →
      ∃ (ctx1 : ml_dsa.crypto.ShakeState_1) (out3 : Slice Std.U8),
        ml_dsa.crypto.ShakeState_1Shake_1168.squeeze ctx (Array.to_slice buf) = ok (ctx1, fun x => x, out3) ∧
        Shake128SqueezingInv input (pos + 3) ctx1 ∧
        ∃ (hlen : out3.val.length = 3),
          ∀ k (hk : k < 3), (out3.val[k]'(by rw [hlen]; exact hk)).val = (getByteD stream (pos + k)).toNat := by
    intro pos ctx buf hst hle
    have hbuf_len : (Array.to_slice buf).val.length = 3 := by simp [Array.to_slice, Slice.from_val, buf.property]
    rcases hst with ⟨rfl, habs⟩ | hsq_inv
    · obtain ⟨ctx1, out3, hsq, hinv1, hba⟩ := shake128_squeeze_from_absorbing_spec habs (Array.to_slice buf)
      have hout_len : out3.val.length = 3 := by
        have := congrArg ByteArray.size hba
        simp [listU8ToByteArray_size] at this; exact this
      refine ⟨ctx1, out3, hsq, by simpa [hbuf_len] using hinv1, hout_len, fun k hk => ?_⟩
      have h1 := congrArg (fun ba => getByteD ba k) hba
      have h2 : getByteD (listU8ToByteArray out3.val) k = u8ToVcvio (out3.val[k]'(by omega)) :=
        getByteD_listU8ToByteArray out3.val k (by omega)
      have h3 : getByteD (VCVio.Algorithms.Keccak.shake128 input (Array.to_slice buf).val.length) k =
          getByteD stream (0 + k) := by
        rw [hbuf_len, Nat.zero_add, getByteD_shake128_eq_xofByte input 3 k hk,
            getByteD_shake128_eq_xofByte input 4096 k (by omega)]
      rw [h2, h3] at h1
      rw [← h1, u8ToVcvio_val]
    · obtain ⟨ctx1, out3, hsq, hinv1, hlen1, hbytes1⟩ :=
        shake128_squeeze_from_squeezing_spec hsq_inv (Array.to_slice buf)
      have hout_len : out3.val.length = 3 := by rw [hlen1, hbuf_len]
      refine ⟨ctx1, out3, hsq, by simpa [hbuf_len] using hinv1, hout_len, fun k hk => ?_⟩
      have hb := hbytes1 k (by rw [hbuf_len]; exact hk)
      rw [← u8ToVcvio_val, hb, getByteD_shake128_eq_xofByte input 4096 (pos + k) (by omega)]
  -- Induction on fuel matching vcvioRejUniformAux
  have hrec : ∀ (fuel : ℕ) (acc : _root_.Array Coeff) (pos : ℕ)
      (mat : ml_dsa.algebra.NttMatrix_1) (ctx : ml_dsa.crypto.ShakeState_1)
      (j : Std.Usize) (buf : Array Std.U8 3#usize),
      j.val = acc.size →
      (hle : acc.size ≤ 256) →
      (vcvioRejUniformAux stream fuel acc pos).size = 256 →
      (pos = 0 ∧ Shake128AbsorbingInv input ctx ∨ Shake128SqueezingInv input pos ctx) →
      (∀ k (hk : k < acc.size),
        let e := (((mat.val[r.val]'(by rw [mat.property]; exact hr)).inner.val[s.val]'(by rw [(mat.val[r.val]'(by rw [mat.property]; exact hr)).inner.property]; exact hs)).val[k]'(by rw [((mat.val[r.val]'(by rw [mat.property]; exact hr)).inner.val[s.val]'(by rw [(mat.val[r.val]'(by rw [mat.property]; exact hr)).inner.property]; exact hs)).property]; change k < 256; omega))
        e.val < MLDSA.modulus ∧ (e.val : MLDSA.Coeff) = acc.getD k 0) →
      (∀ (r' : Fin 6) (s' : Fin 5) (k : Fin 256), ¬ (r'.val = r.val ∧ s'.val = s.val) →
        (((mat.val[r'.val]'(by rw [mat.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(mat.val[r'.val]'(by rw [mat.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).val[k.val]'(by rw [((mat.val[r'.val]'(by rw [mat.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(mat.val[r'.val]'(by rw [mat.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).property]; exact k.isLt)) =
        (((matrix.val[r'.val]'(by rw [matrix.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(matrix.val[r'.val]'(by rw [matrix.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).val[k.val]'(by rw [((matrix.val[r'.val]'(by rw [matrix.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(matrix.val[r'.val]'(by rw [matrix.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).property]; exact k.isLt))) →
      ∃ mat' : ml_dsa.algebra.NttMatrix_1,
        ml_dsa.sampling.expand_a_loop0_loop0_loop0 mat r s ctx j buf = ok mat' ∧
        (∀ (r' : Fin 6) (s' : Fin 5) (k : Fin 256),
          if r'.val = r.val ∧ s'.val = s.val then
            let e := (((mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).val[k.val]'(by rw [((mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).property]; exact k.isLt))
            e.val < MLDSA.modulus ∧ (e.val : MLDSA.Coeff) = (vcvioRejUniformAux stream fuel acc pos).getD k.val 0
          else
            (((mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).val[k.val]'(by rw [((mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).property]; exact k.isLt)) =
            (((matrix.val[r'.val]'(by rw [matrix.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(matrix.val[r'.val]'(by rw [matrix.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).val[k.val]'(by rw [((matrix.val[r'.val]'(by rw [matrix.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(matrix.val[r'.val]'(by rw [matrix.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).property]; exact k.isLt))) := by
    intro fuel
    induction fuel with
    | zero =>
      intro acc pos mat ctx j buf hj hle hsz hst hcur hoth
      unfold vcvioRejUniformAux at hsz ⊢
      have hj256 : ¬ (j < 256#usize) := by change ¬ (j.val < 256); omega
      refine ⟨mat, ?_, fun r' s' k => ?_⟩
      · unfold ml_dsa.sampling.expand_a_loop0_loop0_loop0
        apply loop_step_done
        dsimp only; unfold ml_dsa.sampling.expand_a_loop0_loop0_loop0.body
        rw [ite_eq_right hj256]
      · by_cases hmatch : r'.val = r.val ∧ s'.val = s.val
        · rw [ite_eq_left hmatch]
          rcases hmatch with ⟨hr', hs'⟩
          simpa [hr', hs'] using hcur k.val (by omega)
        · rw [ite_eq_right hmatch]; exact hoth r' s' k hmatch
    | succ f ih =>
      intro acc pos mat ctx j buf hj hle hsz hst hcur hoth
      by_cases hlt : acc.size < 256
      · -- Must have pos + 3 ≤ stream.size, otherwise vcvioRejUniformAux returns acc of size < 256
        have hpos3 : pos + 3 ≤ 4096 := by
          by_contra hgt
          have hcond : ¬ (acc.size < ringDegree ∧ pos + 3 ≤ stream.size) := by
            rw [hstream_sz]; omega
          unfold vcvioRejUniformAux at hsz
          rw [ite_eq_right hcond] at hsz; omega
        have hcond : acc.size < ringDegree ∧ pos + 3 ≤ stream.size := by
          rw [hstream_sz]; exact ⟨hlt, hpos3⟩
        have haux_step : vcvioRejUniformAux stream (f + 1) acc pos =
            let b0 := (getByteD stream pos).toNat
            let b1 := (getByteD stream (pos + 1)).toNat
            let b2 := (getByteD stream (pos + 2)).toNat
            let t := (b0 + Nat.shiftLeft b1 8 + Nat.shiftLeft b2 16) &&& 0x7FFFFF
            let acc1 := if t < MLDSA.modulus then acc.push (t : Coeff) else acc
            vcvioRejUniformAux stream f acc1 (pos + 3) := by
          change (if acc.size < ringDegree ∧ pos + 3 ≤ stream.size then _ else acc) = _
          rw [ite_eq_left hcond]
        rw [haux_step] at hsz ⊢
        dsimp only at hsz ⊢
        -- Squeeze 3 bytes
        obtain ⟨ctx1, out3, hsq3, hinv3, hout3_len, hbytes3⟩ := hsqueeze3 pos ctx buf hst hpos3
        let buf1 := buf.from_slice out3
        have hbuf1_val : buf1.val = out3.val := by
          unfold buf1 Array.from_slice
          rw [dite_eq_left (by simpa using hout3_len)]; simp [Array.from_val]
        have hb0 : (buf1.val[0]'(by rw [buf1.property]; decide)).val = (getByteD stream pos).toNat := by
          simpa [hbuf1_val] using hbytes3 0 (by decide)
        have hb1 : (buf1.val[1]'(by rw [buf1.property]; decide)).val = (getByteD stream (pos + 1)).toNat := by
          simpa [hbuf1_val] using hbytes3 1 (by decide)
        have hb2 : (buf1.val[2]'(by rw [buf1.property]; decide)).val = (getByteD stream (pos + 2)).toNat := by
          simpa [hbuf1_val] using hbytes3 2 (by decide)
        have hcoeff := coeff_from_three_bytes_spec buf1
        dsimp only at hcoeff
        rw [hb0, hb1, hb2] at hcoeff
        set t := ((getByteD stream pos).toNat + Nat.shiftLeft (getByteD stream (pos + 1)).toNat 8 +
          Nat.shiftLeft (getByteD stream (pos + 2)).toNat 16) &&& 0x7FFFFF
        have hj_lt : j < 256#usize := by change j.val < 256; omega
        by_cases hacc : t < MLDSA.modulus
        · -- Accepted: write elem into mat[r][s][j], increment j
          rw [ite_eq_left hacc] at hsz ⊢
          have hdec : decide (t < MLDSA.modulus) = true := decide_eq_true hacc
          rw [hdec] at hcoeff
          have hmut_r := ha_index_mut_ok mat r (by simpa using hr)
          set mb := mat.val[r.val]'(by rw [mat.property]; exact hr)
          have hmut_s := ha_index_mut_ok mb.inner s (by simpa using hs)
          set np := mb.inner.val[s.val]'(by rw [mb.inner.property]; exact hs)
          have hmut_j := ha_index_mut_ok np j (by simp; omega)
          obtain ⟨j1, hj1_eq, hj1_val⟩ := usize_add_ok j 1#usize (by have := j.hBounds; scalar_tac)
          have hj1_val' : j1.val = acc.size + 1 := by simp [hj] at hj1_val; exact hj1_val
          set elem : module_lattice.algebra.Elem := ⟨BitVec.ofNat 32 t⟩
          have helem_val : elem.val = t := by
            have ht_lt : t < 2 ^ 32 := lt_trans hacc (by decide)
            change (BitVec.ofNat 32 t).toNat = t
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht_lt]
          set np1 := Std.Array.set np j elem
          set nv1 := Std.Array.set mb.inner s np1
          set mb1 : module_lattice.maybe_box.MaybeBox_6 := { inner := nv1 }
          set mat1 := Std.Array.set mat r mb1
          have hcur1 : ∀ k (hk : k < (acc.push (t : Coeff)).size),
              let e := (((mat1.val[r.val]'(by rw [mat1.property]; exact hr)).inner.val[s.val]'(by rw [(mat1.val[r.val]'(by rw [mat1.property]; exact hr)).inner.property]; exact hs)).val[k]'(by rw [((mat1.val[r.val]'(by rw [mat1.property]; exact hr)).inner.val[s.val]'(by rw [(mat1.val[r.val]'(by rw [mat1.property]; exact hr)).inner.property]; exact hs)).property]; change k < 256; simp at hk; omega))
              e.val < MLDSA.modulus ∧ (e.val : MLDSA.Coeff) = (acc.push (t : Coeff)).getD k 0 := by
            intro k hk
            have hk_le : k < acc.size + 1 := by simpa using hk
            have hmat1_rs : ((mat1.val[r.val]'(by rw [mat1.property]; exact hr)).inner.val[s.val]'(by rw [(mat1.val[r.val]'(by rw [mat1.property]; exact hr)).inner.property]; exact hs)) = np1 := by
              simp only [mat1, mb1, nv1, Std.Array.set, Array.from_val]
              simp [List.getElem_set_self]
            by_cases hkj : k = acc.size
            · have he_eq : (((mat1.val[r.val]'(by rw [mat1.property]; exact hr)).inner.val[s.val]'(by rw [(mat1.val[r.val]'(by rw [mat1.property]; exact hr)).inner.property]; exact hs)).val[k]'(by rw [((mat1.val[r.val]'(by rw [mat1.property]; exact hr)).inner.val[s.val]'(by rw [(mat1.val[r.val]'(by rw [mat1.property]; exact hr)).inner.property]; exact hs)).property]; simp; omega)) = elem := by
                simp only [hmat1_rs, np1, Std.Array.set, Array.from_val]
                have : j.val = k := by rw [hj, hkj]
                subst this; exact List.getElem_set_self _
              dsimp only
              rw [he_eq, helem_val]
              refine ⟨hacc, ?_⟩
              rw [_root_.Array.getD_eq_getD_getElem?, _root_.Array.getElem?_push, hkj]
              simp
            · have hk_lt : k < acc.size := by omega
              have he_eq : (((mat1.val[r.val]'(by rw [mat1.property]; exact hr)).inner.val[s.val]'(by rw [(mat1.val[r.val]'(by rw [mat1.property]; exact hr)).inner.property]; exact hs)).val[k]'(by rw [((mat1.val[r.val]'(by rw [mat1.property]; exact hr)).inner.val[s.val]'(by rw [(mat1.val[r.val]'(by rw [mat1.property]; exact hr)).inner.property]; exact hs)).property]; change k < 256; omega)) =
                  (np.val[k]'(by rw [np.property]; simp; omega)) := by
                simp only [hmat1_rs, np1, Std.Array.set, Array.from_val]
                rw [List.getElem_set_ne (by omega)]
              dsimp only
              rw [he_eq]
              have hget_push : (acc.push (t : Coeff)).getD k 0 = acc.getD k 0 := by
                rw [_root_.Array.getD_eq_getD_getElem?, _root_.Array.getD_eq_getD_getElem?,
                    _root_.Array.getElem?_push, ite_eq_right hkj]
              rw [hget_push]
              exact hcur k hk_lt
          have hoth1 : ∀ (r' : Fin 6) (s' : Fin 5) (k : Fin 256), ¬ (r'.val = r.val ∧ s'.val = s.val) →
              (((mat1.val[r'.val]'(by rw [mat1.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(mat1.val[r'.val]'(by rw [mat1.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).val[k.val]'(by rw [((mat1.val[r'.val]'(by rw [mat1.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(mat1.val[r'.val]'(by rw [mat1.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).property]; exact k.isLt)) =
              (((matrix.val[r'.val]'(by rw [matrix.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(matrix.val[r'.val]'(by rw [matrix.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).val[k.val]'(by rw [((matrix.val[r'.val]'(by rw [matrix.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(matrix.val[r'.val]'(by rw [matrix.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).property]; exact k.isLt)) := by
            intro r' s' k hne
            have hsame : ((mat1.val[r'.val]'(by rw [mat1.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(mat1.val[r'.val]'(by rw [mat1.property]; exact r'.isLt)).inner.property]; exact s'.isLt)) =
                ((mat.val[r'.val]'(by rw [mat.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(mat.val[r'.val]'(by rw [mat.property]; exact r'.isLt)).inner.property]; exact s'.isLt)) := by
              by_cases hr' : r'.val = r.val
              · have hs' : s'.val ≠ s.val := fun h => hne ⟨hr', h⟩
                have h1 : mat1.val[r'.val]'(by rw [mat1.property]; exact r'.isLt) = mb1 := by
                  simp only [mat1, Std.Array.set, Array.from_val, hr']
                  exact List.getElem_set_self _
                have h2 : mat.val[r'.val]'(by rw [mat.property]; exact r'.isLt) = mb := by
                  simp only [mb, hr']
                simp only [h1, h2, mb1, nv1, Std.Array.set, Array.from_val]
                rw [List.getElem_set_ne (Ne.symm hs')]
              · have h1 : mat1.val[r'.val]'(by rw [mat1.property]; exact r'.isLt) =
                    mat.val[r'.val]'(by rw [mat.property]; exact r'.isLt) := by
                  simp only [mat1, Std.Array.set, Array.from_val]
                  rw [List.getElem_set_ne (Ne.symm hr')]
                simp only [h1]
            rw [← hoth r' s' k hne]
            simp only [hsame]
          obtain ⟨mat', hloop', hspec'⟩ := ih (acc.push (t : Coeff)) (pos + 3) mat1 ctx1 j1 buf1
            (by simp [hj1_val']) (by simp; omega) hsz (Or.inr hinv3) hcur1 hoth1
          refine ⟨mat', ?_, hspec'⟩
          unfold ml_dsa.sampling.expand_a_loop0_loop0_loop0
          apply loop_step_cont (a' := (mat1, ctx1, j1, buf1))
          · dsimp only; unfold ml_dsa.sampling.expand_a_loop0_loop0_loop0.body
            rw [ite_eq_left hj_lt]
            unfold Array.to_slice_mut
            simp only [lift, bind_ok]
            apply bind_step hsq3
            apply bind_step hcoeff
            dsimp only
            apply bind_step hmut_r
            unfold module_lattice.maybe_box.MaybeBox_6.Insts.CoreOpsDerefDerefMut.deref_mut
            simp only [bind_ok]
            apply bind_step hmut_s
            apply bind_step hmut_j
            apply bind_step hj1_eq
            rfl
          · exact hloop'
        · -- Rejected: matrix and j unchanged
          rw [ite_eq_right hacc] at hsz ⊢
          have hdec : decide (t < MLDSA.modulus) = false := decide_eq_false hacc
          rw [hdec] at hcoeff
          obtain ⟨mat', hloop', hspec'⟩ := ih acc (pos + 3) mat ctx1 j buf1
            hj hle hsz (Or.inr hinv3) hcur hoth
          refine ⟨mat', ?_, hspec'⟩
          unfold ml_dsa.sampling.expand_a_loop0_loop0_loop0
          apply loop_step_cont (a' := (mat, ctx1, j, buf1))
          · dsimp only; unfold ml_dsa.sampling.expand_a_loop0_loop0_loop0.body
            rw [ite_eq_left hj_lt]
            unfold Array.to_slice_mut
            simp only [lift, bind_ok]
            apply bind_step hsq3
            apply bind_step hcoeff
            rfl
          · exact hloop'
      · -- acc.size = 256: both sides terminate immediately!
        have hcond : ¬ (acc.size < ringDegree ∧ pos + 3 ≤ stream.size) := by rw [hrd]; omega
        unfold vcvioRejUniformAux at hsz ⊢
        rw [ite_eq_right hcond] at hsz ⊢
        have hj256 : ¬ (j < 256#usize) := by change ¬ (j.val < 256); omega
        refine ⟨mat, ?_, fun r' s' k => ?_⟩
        · unfold ml_dsa.sampling.expand_a_loop0_loop0_loop0
          apply loop_step_done
          dsimp only; unfold ml_dsa.sampling.expand_a_loop0_loop0_loop0.body
          rw [ite_eq_right hj256]
        · by_cases hmatch : r'.val = r.val ∧ s'.val = s.val
          · rw [ite_eq_left hmatch]
            rcases hmatch with ⟨hr', hs'⟩
            simpa [hr', hs'] using hcur k.val (by omega)
          · rw [ite_eq_right hmatch]; exact hoth r' s' k hmatch
  exact hrec stream.size (_root_.Array.mkEmpty ringDegree) 0 matrix ctx 0#usize (Array.repeat 3#usize 0#u8)
    (by simp) (by simp) hfull (Or.inl ⟨rfl, hinv⟩) (fun _ hk => by simp at hk) (fun _ _ _ _ => rfl)

/-- End-to-end refinement of `ml_dsa.sampling.expand_a` for ML-DSA-65 (`6 × 5` matrix)
    against `MLDSA.Concrete.pureShake.expandA _ MLDSA.mldsa65`. -/
theorem expand_a_refines_vcvio (rho : Array Std.U8 32#usize)
    (hsuff : expandAWithin4096
      (Vector.ofFn fun i : Fin 32 => u8ToVcvio (rho.val[i.val]'(by rw [rho.property]; exact i.isLt)))) :
    let rhoVec : MLDSA.Bytes 32 :=
      Vector.ofFn fun i : Fin 32 => u8ToVcvio (rho.val[i.val]'(by rw [rho.property]; exact i.isLt))
    ∃ A : ml_dsa.algebra.NttMatrix_1,
      ml_dsa.sampling.expand_a (Array.to_slice rho) = ok A ∧
      ∀ (r : Fin 6) (s : Fin 5) (j : Fin 256),
        let e := (((A.val[r.val]'(by rw [A.property]; exact r.isLt)).inner.val[s.val]'(by rw [(A.val[r.val]'(by rw [A.property]; exact r.isLt)).inner.property]; exact s.isLt)).val[j.val]'(by rw [((A.val[r.val]'(by rw [A.property]; exact r.isLt)).inner.val[s.val]'(by rw [(A.val[r.val]'(by rw [A.property]; exact r.isLt)).inner.property]; exact s.isLt)).property]; exact j.isLt))
        e.val < MLDSA.modulus ∧
        (e.val : MLDSA.Coeff) =
          (((MLDSA.Concrete.pureShake.expandA rhoVec MLDSA.mldsa65).get r).get s).coeffs.get j := by
  intro rhoVec
  have hrho_ba : listU8ToByteArray (Array.to_slice rho).val = vectorToByteArray rhoVec := by
    simpa [rhoVec, Array.to_slice, Slice.from_val] using
      listU8ToByteArray_eq_vectorToByteArray rho.val (by simp [rho.property])
  have hUInt9 : typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE = 6#usize := by
    unfold typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  have hUInt23 : typenum.uint.UInt_23.Insts.TypenumMarker_traitsUnsigned.USIZE = 5#usize := by
    unfold typenum.uint.UInt_23.Insts.TypenumMarker_traitsUnsigned.USIZE; rfl
  -- Middle loop over s ∈ [startS, 5) for fixed row r
  have hmid : ∀ (remS : ℕ) (startS : Std.Usize),
      remS = 5 - startS.val → startS.val ≤ 5 →
      ∀ (r : Std.Usize) (hr : r.val < 6) (mat : ml_dsa.algebra.NttMatrix_1),
      ∃ mat' : ml_dsa.algebra.NttMatrix_1,
        ml_dsa.sampling.expand_a_loop0_loop0 { start := startS, «end» := 5#usize } (Array.to_slice rho) mat r = ok mat' ∧
        ∀ (r' : Fin 6) (s' : Fin 5) (j : Fin 256),
          if r'.val = r.val ∧ startS.val ≤ s'.val then
            let e := (((mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).val[j.val]'(by rw [((mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).property]; exact j.isLt))
            e.val < MLDSA.modulus ∧
            (e.val : MLDSA.Coeff) =
              (((MLDSA.Concrete.pureShake.expandA rhoVec MLDSA.mldsa65).get r').get s').coeffs.get j
          else
            (((mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).val[j.val]'(by rw [((mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).property]; exact j.isLt)) =
            (((mat.val[r'.val]'(by rw [mat.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(mat.val[r'.val]'(by rw [mat.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).val[j.val]'(by rw [((mat.val[r'.val]'(by rw [mat.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(mat.val[r'.val]'(by rw [mat.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).property]; exact j.isLt)) := by
    intro remS
    induction remS with
    | zero =>
      intro startS hrem hle r hr mat
      refine ⟨mat, ?_, fun r' s' j => by rw [ite_eq_right (by omega)]⟩
      unfold ml_dsa.sampling.expand_a_loop0_loop0
      apply loop_step_done
      dsimp only; unfold ml_dsa.sampling.expand_a_loop0_loop0.body
      rw [range_next_ge startS 5#usize (by simp; omega), bind_ok]; rfl
    | succ rs ih =>
      intro startS hrem hle r hr mat
      have hs_lt : startS.val < 5 := by omega
      obtain ⟨startS1, hnext, hs1_val⟩ := range_next_lt startS 5#usize (by simp; omega)
      obtain ⟨ss0, hss0, hinv0⟩ := shake128_default_spec
      obtain ⟨ss1, habs1, hinv1⟩ := shake128_absorb_spec hinv0 (Array.to_slice rho)
      obtain ⟨bs, hbs_eq, hbs_val⟩ := truncate_usize_u8_ok startS (by omega)
      obtain ⟨br, hbr_eq, hbr_val⟩ := truncate_usize_u8_ok r (by omega)
      let pairArr := Array.make 2#usize [bs, br]
      obtain ⟨ctx, habs2, hinv2⟩ := shake128_absorb_spec hinv1 (Array.to_slice pairArr)
      have hpair_ba : listU8ToByteArray (Array.to_slice pairArr).val =
          ByteArray.mk #[startS.val.toUInt8, r.val.toUInt8] := by
        apply ByteArray.ext; apply _root_.Array.ext
        · simp [listU8ToByteArray, pairArr, Array.to_slice, Slice.from_val, Array.make, Array.from_val]
        · intro idx hi1 hi2
          have hlt2 : idx < 2 := by
            simp [listU8ToByteArray, pairArr, Array.to_slice, Slice.from_val, Array.make, Array.from_val] at hi1; omega
          rcases idx with _ | _ | _
          · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            change (u8ToVcvio bs).toNat = startS.val.toUInt8.toNat
            rw [u8ToVcvio_val, hbs_val]; simp [Nat.toUInt8, Nat.mod_eq_of_lt (by omega : startS.val < 256)]
          · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
            change (u8ToVcvio br).toNat = r.val.toUInt8.toNat
            rw [u8ToVcvio_val, hbr_val]; simp [Nat.toUInt8, Nat.mod_eq_of_lt (by omega : r.val < 256)]
          · omega
      set cellInput := vectorToByteArray rhoVec ++ ByteArray.mk #[startS.val.toUInt8, r.val.toUInt8]
      have hinv2' : Shake128AbsorbingInv cellInput ctx := by
        rw [ByteArray.empty_append, hrho_ba, hpair_ba] at hinv2; exact hinv2
      have hfull_rs := hsuff ⟨r.val, hr⟩ ⟨startS.val, hs_lt⟩
      obtain ⟨mat1, hinner, hmat1_spec⟩ :=
        expand_a_inner_loop_spec cellInput r startS hr hs_lt mat hfull_rs ctx hinv2'
      obtain ⟨mat', hloop', hmat'_spec⟩ := ih startS1 (by omega) (by omega) r hr mat1
      refine ⟨mat', ?_, fun r' s' j => ?_⟩
      · unfold ml_dsa.sampling.expand_a_loop0_loop0
        apply loop_step_cont (a' := ({ start := startS1, «end» := 5#usize }, mat1))
        · dsimp only; unfold ml_dsa.sampling.expand_a_loop0_loop0.body
          apply bind_step hnext
          apply bind_step hss0
          apply bind_step habs1
          apply bind_step hbs_eq
          apply bind_step hbr_eq
          simp only [lift, bind_ok]
          apply bind_step habs2
          apply bind_step hinner
          rfl
        · exact hloop'
      · have h1 := hmat'_spec r' s' j
        by_cases hcond : r'.val = r.val ∧ startS.val ≤ s'.val
        · rw [ite_eq_left hcond]
          by_cases hgt : r'.val = r.val ∧ startS1.val ≤ s'.val
          · rw [ite_eq_left hgt] at h1; exact h1
          · rw [ite_eq_right hgt] at h1
            have hmatch : r'.val = r.val ∧ s'.val = startS.val := by omega
            have h2 := hmat1_spec r' s' j
            rw [ite_eq_left hmatch] at h2
            have hexp := expandA_get_eq rhoVec r' s' (hsuff r' s')
            have hcell_eq : vectorToByteArray rhoVec ++ ByteArray.mk #[s'.val.toUInt8, r'.val.toUInt8] = cellInput := by
              simp [cellInput, hmatch.1, hmatch.2]
            rw [h1]
            refine ⟨h2.1, ?_⟩
            rw [h2.2, hexp]; dsimp only
            have hget : ∀ (f : Fin ringDegree → Coeff), (Vector.ofFn f).get j = f j := fun f => Vector.get_ofFn f j
            rw [hget, hcell_eq]
        · rw [ite_eq_right hcond]
          rw [ite_eq_right (by omega)] at h1
          have h2 := hmat1_spec r' s' j
          rw [ite_eq_right (by omega)] at h2
          rw [h1, h2]
  -- Outer loop over r ∈ [startR, 6)
  have houter : ∀ (remR : ℕ) (startR : Std.Usize),
      remR = 6 - startR.val → startR.val ≤ 6 →
      ∀ (mat : ml_dsa.algebra.NttMatrix_1),
      ∃ mat' : ml_dsa.algebra.NttMatrix_1,
        ml_dsa.sampling.expand_a_loop0 { start := startR, «end» := 6#usize } (Array.to_slice rho) mat = ok mat' ∧
        ∀ (r' : Fin 6) (s' : Fin 5) (j : Fin 256),
          if startR.val ≤ r'.val then
            let e := (((mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).val[j.val]'(by rw [((mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).property]; exact j.isLt))
            e.val < MLDSA.modulus ∧
            (e.val : MLDSA.Coeff) =
              (((MLDSA.Concrete.pureShake.expandA rhoVec MLDSA.mldsa65).get r').get s').coeffs.get j
          else
            (((mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).val[j.val]'(by rw [((mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(mat'.val[r'.val]'(by rw [mat'.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).property]; exact j.isLt)) =
            (((mat.val[r'.val]'(by rw [mat.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(mat.val[r'.val]'(by rw [mat.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).val[j.val]'(by rw [((mat.val[r'.val]'(by rw [mat.property]; exact r'.isLt)).inner.val[s'.val]'(by rw [(mat.val[r'.val]'(by rw [mat.property]; exact r'.isLt)).inner.property]; exact s'.isLt)).property]; exact j.isLt)) := by
    intro remR
    induction remR with
    | zero =>
      intro startR hrem hle mat
      refine ⟨mat, ?_, fun r' s' j => by rw [ite_eq_right (by omega)]⟩
      unfold ml_dsa.sampling.expand_a_loop0
      apply loop_step_done
      dsimp only; unfold ml_dsa.sampling.expand_a_loop0.body
      rw [range_next_ge startR 6#usize (by simp; omega), bind_ok]; rfl
    | succ rr ih =>
      intro startR hrem hle mat
      have hr_lt : startR.val < 6 := by omega
      obtain ⟨startR1, hnext, hr1_val⟩ := range_next_lt startR 6#usize (by simp; omega)
      obtain ⟨mat1, hmid_ok, hmat1_spec⟩ := hmid 5 0#usize (by decide) (by decide) startR hr_lt mat
      obtain ⟨mat', hloop', hmat'_spec⟩ := ih startR1 (by omega) (by omega) mat1
      refine ⟨mat', ?_, fun r' s' j => ?_⟩
      · unfold ml_dsa.sampling.expand_a_loop0
        apply loop_step_cont (a' := ({ start := startR1, «end» := 6#usize }, mat1))
        · dsimp only; unfold ml_dsa.sampling.expand_a_loop0.body
          apply bind_step hnext
          unfold Aeneas.Std.Mono.range_into_iter
          rw [hUInt23]; simp only [bind_ok]
          apply bind_step hmid_ok
          rfl
        · exact hloop'
      · have h1 := hmat'_spec r' s' j
        by_cases hcond : startR.val ≤ r'.val
        · rw [ite_eq_left hcond]
          by_cases hgt : startR1.val ≤ r'.val
          · rw [ite_eq_left hgt] at h1; exact h1
          · rw [ite_eq_right hgt] at h1
            have h2 := hmat1_spec r' s' j
            rw [ite_eq_left (by simp; omega)] at h2
            rw [h1]; exact h2
        · rw [ite_eq_right hcond]
          rw [ite_eq_right (by omega)] at h1
          have h2 := hmat1_spec r' s' j
          rw [ite_eq_right (by omega)] at h2
          rw [h1, h2]
  have hex_mat0 : ∃ mat0 : ml_dsa.algebra.NttMatrix_1,
      ml_dsa.algebra.NttMatrix_1UInt_9UInt_10UInt_5UTermB1B1B0UInt_23UInt_4UInt_5UTermB1B0B1.from_fn () = ok mat0 := by
    refine ⟨Array.repeat 6#usize ⟨Array.repeat 5#usize (Array.repeat 256#usize 0#u32)⟩, ?_⟩
    unfold ml_dsa.algebra.NttMatrix_1UInt_9UInt_10UInt_5UTermB1B1B0UInt_23UInt_4UInt_5UTermB1B0B1.from_fn
      hybrid_array.from_fn.Array_16MaybeBox_6NttVector_1BaseFieldUInt_23UInt_4UInt_5UTermB1B0B1UInt_9UInt_10UInt_5UTermB1B1B0.from_fn
    rw [bind_ok]; rfl
  obtain ⟨mat0, hfn⟩ := hex_mat0
  obtain ⟨A, hloop, hA_spec⟩ := houter 6 0#usize (by decide) (by decide) mat0
  refine ⟨A, ?_, fun r s j => ?_⟩
  swap
  · have h := hA_spec r s j
    rw [ite_eq_left (by simp : (0#usize).val ≤ r.val)] at h
    exact h
  unfold ml_dsa.sampling.expand_a
  apply bind_step hfn
  have hiter : Aeneas.Std.Mono.range_into_iter
      { start := 0#usize, «end» := typenum.uint.UInt_9.Insts.TypenumMarker_traitsUnsigned.USIZE } =
      ok { start := 0#usize, «end» := 6#usize } := by
    unfold Aeneas.Std.Mono.range_into_iter; rw [hUInt9]
  apply bind_step hiter
  exact hloop

end MlDsaExtracted.SamplingSpec
