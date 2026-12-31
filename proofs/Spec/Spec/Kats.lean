import Spec.Keccak
import Spec.Ntt
import Spec.Rounding
import Spec.Fips204
import Spec.Fips205

/-!
# Tier-1 Kernel-Checked KATs and Parameter Invariants

All theorems in this module are verified strictly inside the Lean 4 kernel using
`decide` (never `native_decide`), depending exclusively on standard Lean axioms.
-/

namespace Spec.Kats

open Spec.Keccak Spec.Ntt Spec.Rounding

/-! ## 1. ML-DSA-44 / ML-DSA-65 / ML-DSA-87 Parameter Table Invariants -/

theorem mldsa44_params_valid :
    Fips204.mlDsa44.pkBytes = 1312 ∧
    Fips204.mlDsa44.skBytes = 2560 ∧
    Fips204.mlDsa44.sigBytes = 2420 ∧
    Fips204.mlDsa44.lambdaBytes = 32 ∧
    Fips204.mlDsa44.beta = 78 ∧
    Fips204.mlDsa44.highBitsBuckets = 44 ∧
    (Ntt.q - 1) % (2 * Fips204.mlDsa44.gamma2) = 0 ∧
    Fips204.mlDsa44.beta < Fips204.mlDsa44.gamma2 ∧
    Fips204.mlDsa44.beta < Fips204.mlDsa44.gamma1 := by
  decide

theorem mldsa65_params_valid :
    Fips204.mlDsa65.pkBytes = 1952 ∧
    Fips204.mlDsa65.skBytes = 4032 ∧
    Fips204.mlDsa65.sigBytes = 3309 ∧
    Fips204.mlDsa65.lambdaBytes = 48 ∧
    Fips204.mlDsa65.beta = 196 ∧
    Fips204.mlDsa65.highBitsBuckets = 16 ∧
    (Ntt.q - 1) % (2 * Fips204.mlDsa65.gamma2) = 0 ∧
    Fips204.mlDsa65.beta < Fips204.mlDsa65.gamma2 ∧
    Fips204.mlDsa65.beta < Fips204.mlDsa65.gamma1 := by
  decide

theorem mldsa87_params_valid :
    Fips204.mlDsa87.pkBytes = 2592 ∧
    Fips204.mlDsa87.skBytes = 4896 ∧
    Fips204.mlDsa87.sigBytes = 4627 ∧
    Fips204.mlDsa87.lambdaBytes = 64 ∧
    Fips204.mlDsa87.beta = 120 ∧
    Fips204.mlDsa87.highBitsBuckets = 16 ∧
    (Ntt.q - 1) % (2 * Fips204.mlDsa87.gamma2) = 0 ∧
    Fips204.mlDsa87.beta < Fips204.mlDsa87.gamma2 ∧
    Fips204.mlDsa87.beta < Fips204.mlDsa87.gamma1 := by
  decide

/-! ## 2. SLH-DSA All 12 Shipped Parameter Set Invariants -/

/-- Check FIPS 205 Table 2 algebraic and machine-bound invariants for one parameter set. -/
def slhParamsCheck (p : Fips205.Params) (expectedPk expectedSk expectedSig : Nat) : Bool :=
  (p.n == 16 || p.n == 24 || p.n == 32) &&
  p.lgw == 4 &&
  p.w == 16 &&
  p.len1 == 2 * p.n &&
  p.len2 == 3 &&
  p.len == 2 * p.n + 3 &&
  p.h == p.d * p.hp &&
  p.h - p.hp ≤ 64 &&
  p.m == p.mdBytes + p.treeBytes + p.leafBytes &&
  p.pkBytes == expectedPk &&
  p.skBytes == expectedSk &&
  p.sigBytes == expectedSig

theorem slhdsa_all12_params_valid :
    Fips205.allParams.length = 12 ∧
    slhParamsCheck Fips205.sha2_128s  32  64  7856 = true ∧
    slhParamsCheck Fips205.sha2_128f  32  64 17088 = true ∧
    slhParamsCheck Fips205.sha2_192s  48  96 16224 = true ∧
    slhParamsCheck Fips205.sha2_192f  48  96 35664 = true ∧
    slhParamsCheck Fips205.sha2_256s  64 128 29792 = true ∧
    slhParamsCheck Fips205.sha2_256f  64 128 49856 = true ∧
    slhParamsCheck Fips205.shake_128s 32  64  7856 = true ∧
    slhParamsCheck Fips205.shake_128f 32  64 17088 = true ∧
    slhParamsCheck Fips205.shake_192s 48  96 16224 = true ∧
    slhParamsCheck Fips205.shake_192f 48  96 35664 = true ∧
    slhParamsCheck Fips205.shake_256s 64 128 29792 = true ∧
    slhParamsCheck Fips205.shake_256f 64 128 49856 = true := by
  decide

/-! ## 3. Power2Round, Decompose, MakeHint, UseHint Edge-Case KATs -/

theorem power2Round_edge_cases :
    Rounding.power2Round 0 = (0, 0) ∧
    Rounding.power2Round 4096 = (0, 4096) ∧
    Rounding.power2Round 4097 = (1, -4095) ∧
    Rounding.power2Round 8192 = (1, 0) ∧
    Rounding.power2Round (Ntt.q - 2) = (1023, -1) ∧
    Rounding.power2Round (Ntt.q - 1) = (1023, 0) := by
  decide

theorem decompose_edge_cases_44 :
    Rounding.decompose 0 95232 = (0, 0) ∧
    Rounding.decompose 95232 95232 = (0, 95232) ∧
    Rounding.decompose 95233 95232 = (1, -95231) ∧
    Rounding.decompose 190464 95232 = (1, 0) ∧
    Rounding.decompose (Ntt.q - 1 - 95232) 95232 = (43, 95232) ∧
    Rounding.decompose (Ntt.q - 95232) 95232 = (0, -95232) ∧
    Rounding.decompose (Ntt.q - 1) 95232 = (0, -1) := by
  decide

theorem decompose_edge_cases_65_87 :
    Rounding.decompose 0 261888 = (0, 0) ∧
    Rounding.decompose 261888 261888 = (0, 261888) ∧
    Rounding.decompose 261889 261888 = (1, -261887) ∧
    Rounding.decompose 523776 261888 = (1, 0) ∧
    Rounding.decompose (Ntt.q - 1 - 261888) 261888 = (15, 261888) ∧
    Rounding.decompose (Ntt.q - 261888) 261888 = (0, -261888) ∧
    Rounding.decompose (Ntt.q - 1) 261888 = (0, -1) := by
  decide

/-- MakeHint and UseHint boundary KATs covering `r₀ = 0`, wraparound modulo `m`,
    and the `q - 1` boundary for both `γ₂ = 95232` (`m = 44`) and `γ₂ = 261888` (`m = 16`). -/
theorem makeHint_useHint_edge_cases :
    -- r0 = 0 (at r = 0): h = false -> 0; h = true decrements 0 -> m - 1 (wraparound!)
    Rounding.useHint false 0 95232 = 0 ∧
    Rounding.useHint true 0 95232 = 43 ∧
    Rounding.useHint false 0 261888 = 0 ∧
    Rounding.useHint true 0 261888 = 15 ∧
    -- r0 > 0 at r1 = m - 1: h = true wraps m - 1 -> 0!
    Rounding.useHint true (Ntt.q - 1 - 95232) 95232 = 0 ∧
    Rounding.useHint true (Ntt.q - 1 - 261888) 261888 = 0 ∧
    -- Boundary q - 1 (r1 = 0, r0 = -1): h = false -> 0, h = true -> m - 1
    Rounding.useHint false (Ntt.q - 1) 95232 = 0 ∧
    Rounding.useHint true (Ntt.q - 1) 95232 = 43 ∧
    Rounding.useHint false (Ntt.q - 1) 261888 = 0 ∧
    Rounding.useHint true (Ntt.q - 1) 261888 = 15 ∧
    -- MakeHint + UseHint recovery on boundary inputs
    Rounding.makeHint 1 95232 95232 = true ∧
    Rounding.useHint (Rounding.makeHint 1 95232 95232) 95232 95232 = Rounding.highBits 95233 95232 ∧
    Rounding.makeHint 1 (Ntt.q - 1 - 95232) 95232 = true ∧
    Rounding.useHint (Rounding.makeHint 1 (Ntt.q - 1 - 95232) 95232) (Ntt.q - 1 - 95232) 95232 =
      Rounding.highBits (Ntt.q - 95232) 95232 ∧
    Rounding.makeHint (Ntt.q - 1) 0 261888 = false ∧
    Rounding.makeHint 1 261888 261888 = true ∧
    Rounding.useHint (Rounding.makeHint 1 261888 261888) 261888 261888 = Rounding.highBits 261889 261888 := by
  decide

/-! ## 4. Single NTT & Zetas Table Kernel-Checked KATs -/

set_option maxRecDepth 4000 in
theorem ntt_constants_valid :
    Ntt.q = 8380417 ∧
    Ntt.n = 256 ∧
    Ntt.zeta = 1753 ∧
    Ntt.powModQ Ntt.zeta 256 = Ntt.q - 1 ∧
    Ntt.powModQ Ntt.zeta 512 = 1 ∧
    (256 * Ntt.nInv) % Ntt.q = 1 ∧
    Ntt.zetas.size = 256 := by
  decide

set_option maxRecDepth 4000 in
/-- Every entry of the 256-entry `zetas` table equals `1753^(BitRev_8(k)) mod q`. -/
theorem zetas_table_exact :
    ∀ k : Fin 256, Ntt.zetas[k.val]! = Ntt.powModQ Ntt.zeta (Ntt.bitRev8 k.val) := by
  decide

/-- Sparse test polynomial `f(X) = 1 + 2X + 3X^128 + (q - 1)X^255`. -/
def nttTestPoly : Poly :=
  ((Ntt.zeroPoly.set! 0 1).set! 1 2).set! 128 3 |>.set! 255 (Ntt.q - 1)

set_option maxRecDepth 4000 in
/-- Single forward NTT evaluation on `X` (`ζ = 1753`, `-ζ = 8378664`) + full `invNtt (ntt f) = f` round-trip KAT. -/
theorem ntt_single_kat :
    (let e1Hat := Ntt.ntt (Ntt.zeroPoly.set! 1 1)
     e1Hat[0]! = 1753 ∧ e1Hat[1]! = 8378664) ∧
    Ntt.invNtt (Ntt.ntt nttTestPoly) = nttTestPoly := by
  decide

/-! ## 5. Keccak-f[1600] Zero-State & SHAKE Official FIPS 202 KATs -/

/-- Official FIPS 202 Keccak-f[1600] output on the all-zero 1600-bit state (25 × 64-bit lanes). -/
def keccakZeroExpected : Keccak.State :=
  ⟨ 0xf1258f7940e1dde7#64, 0x84d5ccf933c0478a#64, 0xd598261ea65aa9ee#64, 0xbd1547306f80494d#64, 0x8b284e056253d057#64,
    0xff97a42d7f8e6fd4#64, 0x90fee5a0a44647c4#64, 0x8c5bda0cd6192e76#64, 0xad30a6f71b19059c#64, 0x30935ab7d08ffc64#64,
    0xeb5aa93f2317d635#64, 0xa9a6e6260d712103#64, 0x81a57c16dbcf555f#64, 0x43b831cd0347c826#64, 0x01f22f1a11a5569f#64,
    0x05e5635a21d9ae61#64, 0x64befef28cc970f2#64, 0x613670957bc46611#64, 0xb87c5a554fd00ecb#64, 0x8c3ee88a1ccf32c8#64,
    0x940c7922ae3a2614#64, 0x1841f924a2c509e4#64, 0x16f53526e70465c2#64, 0x75f644e97f30a13b#64, 0xeaf1ff7b5ceca249#64 ⟩

/-- Tier-1 kernel-checked FIPS 202 Keccak-f[1600] zero-state KAT (all 25 lanes). -/
theorem keccakF1600_zero_state_kat :
    Keccak.keccakF1600 Keccak.State.zero = keccakZeroExpected := by
  decide

/-- Official FIPS 202 SHAKE128 empty-message 32-byte KAT. -/
theorem shake128_empty_kat :
    Keccak.shake128 [] 32 =
      [ 0x7f, 0x9c, 0x2b, 0xa4, 0xe8, 0x8f, 0x82, 0x7d,
        0x61, 0x60, 0x45, 0x50, 0x76, 0x05, 0x85, 0x3e,
        0xd7, 0x3b, 0x80, 0x93, 0xf6, 0xef, 0xbc, 0x88,
        0xeb, 0x1a, 0x6e, 0xac, 0xfa, 0x66, 0xef, 0x26 ] := by
  decide

/-- Official FIPS 202 SHAKE256 empty-message 32-byte KAT. -/
theorem shake256_empty_kat :
    Keccak.shake256 [] 32 =
      [ 0x46, 0xb9, 0xdd, 0x2b, 0x0b, 0xa8, 0x8d, 0x13,
        0x23, 0x3b, 0x3f, 0xeb, 0x74, 0x3e, 0xeb, 0x24,
        0x3f, 0xcd, 0x52, 0xea, 0x62, 0xb8, 0x1b, 0x82,
        0xb5, 0x0c, 0x27, 0x64, 0x6e, 0xd5, 0x76, 0x2f ] := by
  decide

/-- Two-block test message `[0x00, 0x01, ..., 0xc7]` (200 bytes): exceeds both the
    SHAKE128 rate (168 bytes) and the SHAKE256 rate (136 bytes), so absorption runs one
    full-block permutation before the padded final block. -/
def twoBlockMsg : List UInt8 := (List.range 200).map UInt8.ofNat

set_option maxRecDepth 100000 in
/-- FIPS 202 SHAKE128 two-block (200-byte) 32-byte KAT (cross-checked against Python `hashlib.shake_128`). -/
theorem shake128_two_block_kat :
    Keccak.shake128 twoBlockMsg 32 =
      [ 0x0c, 0x42, 0x34, 0xca, 0x1e, 0x31, 0x80, 0x1a,
        0xe6, 0x06, 0xf8, 0xb8, 0xd8, 0xe0, 0x66, 0x5c,
        0x66, 0xf4, 0x2a, 0x21, 0xd6, 0x01, 0xc2, 0x68,
        0x18, 0x58, 0xa9, 0x2c, 0x79, 0xad, 0x5d, 0x69 ] := by
  decide

set_option maxRecDepth 100000 in
/-- FIPS 202 SHAKE256 two-block (200-byte) 32-byte KAT (cross-checked against Python `hashlib.shake_256`). -/
theorem shake256_two_block_kat :
    Keccak.shake256 twoBlockMsg 32 =
      [ 0x4e, 0xe1, 0xca, 0x03, 0x27, 0x2b, 0x05, 0xd3,
        0xbf, 0xb1, 0xe1, 0xc7, 0x9a, 0x96, 0x7f, 0x82,
        0x3b, 0x9f, 0xc5, 0xe4, 0xbb, 0x39, 0x87, 0xb1,
        0xba, 0x9e, 0x9c, 0xb5, 0xaf, 0xb0, 0x7a, 0x5e ] := by
  decide

/-! ## 6. SHA-256 / SHA-512 Official FIPS 180-4 KATs -/

set_option maxRecDepth 100000 in
/-- FIPS 180-4 / NIST CSRC example `SHA-256("abc")` (cross-checked against Python `hashlib.sha256`). -/
theorem sha256_abc_kat :
    Fips205.sha256 [0x61, 0x62, 0x63] =
      [ 0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea,
        0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
        0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c,
        0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad ] := by
  decide

set_option maxRecDepth 100000 in
/-- FIPS 180-4 / NIST CSRC example `SHA-512("abc")` (cross-checked against Python `hashlib.sha512`). -/
theorem sha512_abc_kat :
    Fips205.sha512 [0x61, 0x62, 0x63] =
      [ 0xdd, 0xaf, 0x35, 0xa1, 0x93, 0x61, 0x7a, 0xba,
        0xcc, 0x41, 0x73, 0x49, 0xae, 0x20, 0x41, 0x31,
        0x12, 0xe6, 0xfa, 0x4e, 0x89, 0xa9, 0x7e, 0xa2,
        0x0a, 0x9e, 0xee, 0xe6, 0x4b, 0x55, 0xd3, 0x9a,
        0x21, 0x92, 0x99, 0x2a, 0x27, 0x4f, 0xc1, 0xa8,
        0x36, 0xba, 0x3c, 0x23, 0xa3, 0xfe, 0xeb, 0xbd,
        0x45, 0x4d, 0x44, 0x23, 0x64, 0x3c, 0xe8, 0x0e,
        0x2a, 0x9a, 0xc9, 0x4f, 0xa5, 0x4c, 0xa4, 0x9f ] := by
  decide

/-! ## 7. Strict Canonical Decoder Rejection KATs -/

/-- Strict `HintBitUnpack` rejects wrong length, non-zero trailing padding,
    non-increasing hint indices, and total count `> ω`, while accepting canonical encodings. -/
theorem mldsa44_hint_decode_strict_kat :
    -- Wrong length rejected
    Fips204.hintBitUnpack Fips204.mlDsa44 (List.replicate 83 0) = none ∧
    -- Canonical empty hint accepted
    (Fips204.hintBitUnpack Fips204.mlDsa44 (List.replicate 84 0)).isSome = true ∧
    -- Non-zero trailing padding byte at index 0 when cuts = [0, 0, 0, 0] rejected
    Fips204.hintBitUnpack Fips204.mlDsa44 (0x01 :: List.replicate 83 0) = none ∧
    -- Duplicate (non-strictly-increasing) hint indices [5, 5] in poly 0 rejected
    Fips204.hintBitUnpack Fips204.mlDsa44 ([5, 5] ++ List.replicate 78 0 ++ [2, 2, 2, 2]) = none ∧
    -- Out-of-order hint indices [10, 5] in poly 0 rejected
    Fips204.hintBitUnpack Fips204.mlDsa44 ([10, 5] ++ List.replicate 78 0 ++ [2, 2, 2, 2]) = none ∧
    -- Strictly increasing hint indices [5, 10] in poly 0 with zero padding accepted
    (Fips204.hintBitUnpack Fips204.mlDsa44 ([5, 10] ++ List.replicate 78 0 ++ [2, 2, 2, 2])).isSome = true ∧
    -- Total hint count 81 > omega = 80 rejected
    Fips204.hintBitUnpack Fips204.mlDsa44 (List.replicate 80 0 ++ [81, 81, 81, 81]) = none ∧
    -- Non-monotonic cuts [2, 1, 2, 2] rejected
    Fips204.hintBitUnpack Fips204.mlDsa44 ([5, 10] ++ List.replicate 78 0 ++ [2, 1, 2, 2]) = none := by
  decide

set_option maxRecDepth 4000 in
/-- Strict ML-DSA and SLH-DSA decoders reject wrong lengths and oversized contexts (> 255 bytes). -/
theorem decode_and_context_strict_kat :
    Fips204.decodePk Fips204.mlDsa44 [] = none ∧
    Fips204.decodeSig Fips204.mlDsa44 [] = none ∧
    Fips204.verify Fips204.mlDsa44 [] [] (List.replicate 256 0) [] = false ∧
    Fips205.decodePk Fips205.shake_128s [] = none ∧
    Fips205.decodeSig Fips205.shake_128s [] = none ∧
    (Fips205.decodePk Fips205.shake_128s (List.replicate 32 0)).isSome = true ∧
    Fips205.verify Fips205.shake_128s [] [] (List.replicate 256 0) [] = false := by
  decide

end Spec.Kats
