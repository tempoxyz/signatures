/-
FIPS 204 ML-DSA bitvector specifications for all 6 verified x86-64 ELF kernels:
1. mldsa_butterfly (Montgomery reduction + Cooley-Tukey butterfly + 32-bit reduction)
2. mldsa_high_bits_44 (ML-DSA-44 HighBits, 2*gamma2 = 190464)
3. mldsa_high_bits_6587 (ML-DSA-65/87 HighBits, 2*gamma2 = 523776)
4. mldsa_use_hint_44 (ML-DSA-44 UseHint verifier kernel)
5. mldsa_use_hint_6587 (ML-DSA-65/87 UseHint verifier kernel)
6. mldsa_mod_plus_minus (centered reduction mod+- 2^13 in Z_q)
-/

namespace MldsaX86

/-- ML-DSA modulus `q = 8380417 = 2^23 - 2^13 + 1`. -/
def q : Nat := 8380417

/-- `-q mod 2^64 = 0xffffffffff801fff`. -/
def negQ64 : BitVec 64 := BitVec.ofNat 64 0xffffffffff801fff

/-- `-q mod 2^32 = 0xff801fff`. -/
def negQ32 : BitVec 32 := BitVec.ofNat 32 0xff801fff

/-- `qinv * 2^32 mod 2^64 = 0x0380200100000000`, where `qinv = 58728449 = q⁻¹ mod 2^32`. -/
def qinvShl32 : BitVec 64 := BitVec.ofNat 64 0x0380200100000000

/-- Exact bitvector specification of `module_lattice::montgomery::montgomery_reduce::<BaseField>`. -/
def montgomeryReduceSpec (prod : BitVec 64) : BitVec 32 :=
  let t := BitVec.sshiftRight (qinvShl32 * prod) 32
  ((t * negQ64 + prod) >>> 32).truncate 32

/-- Exact bitvector specification of `BaseField::reduce(a)` from `ml-dsa/src/ntt.rs`. -/
def reduce32Spec (a : BitVec 32) : BitVec 32 :=
  let t := BitVec.sshiftRight (a + BitVec.ofNat 32 0x400000) 23
  t * negQ32 + a

/-- 1. Full specification of `mldsa_butterfly(u, v, zeta, out)`. -/
def butterflySpec (u v zeta : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 :=
  let prod := BitVec.signExtend 64 v * BitVec.signExtend 64 zeta
  let t := montgomeryReduceSpec prod
  let hi := u + t
  let lo := u - t
  (hi, lo, reduce32Spec hi)

/-- 2. Exact specification of `mldsa_high_bits_44(x)` (`ml-dsa/src/algebra.rs`, `2*gamma2 = 190464`). -/
def highBits44Spec (x : BitVec 32) : BitVec 32 :=
  let a1 := (x + BitVec.ofNat 32 127) >>> 7
  let c := a1 * BitVec.ofNat 32 11275 + BitVec.ofNat 32 0x800000
  if c.toNat < 0x2c000000 then c >>> 24 else 0#32

/-- 3. Exact specification of `mldsa_high_bits_6587(x)` (`ml-dsa/src/algebra.rs`, `2*gamma2 = 523776`). -/
def highBits6587Spec (x : BitVec 32) : BitVec 32 :=
  let a1 := (x + BitVec.ofNat 32 127) >>> 7
  ((a1 * BitVec.ofNat 32 1025 + BitVec.ofNat 32 0x200000) >>> 22) &&& BitVec.ofNat 32 15

/-- 4. Exact specification of `mldsa_use_hint_44(h, r)` (`ml-dsa/src/hint.rs`). -/
def useHint44Spec (h r : BitVec 32) : BitVec 32 :=
  let r1 := highBits44Spec r
  let r0 := r - r1 * BitVec.ofNat 32 190464
  let r0c := r0 + (BitVec.sshiftRight r0 31 &&& BitVec.ofNat 32 q)
  let delta := if (r0c - 1#32).toNat < 95232 then 1#32 else 43#32
  let step := if (h &&& 1#32) = 0#32 then 0#32 else delta
  let moved := r1 + step
  if moved.toNat < 44 then moved else moved - 44#32

/-- 5. Exact specification of `mldsa_use_hint_6587(h, r)` (`ml-dsa/src/hint.rs`). -/
def useHint6587Spec (h r : BitVec 32) : BitVec 32 :=
  let r1 := highBits6587Spec r
  let r0 := r - r1 * BitVec.ofNat 32 523776
  let r0c := r0 + (BitVec.sshiftRight r0 31 &&& BitVec.ofNat 32 q)
  let delta := if (r0c - 1#32).toNat < 261888 then 1#32 else 15#32
  let step := if (h &&& 1#32) = 0#32 then 0#32 else delta
  (r1 + step) &&& 15#32

/-- 6. Exact specification of `mldsa_mod_plus_minus(x)` (`ml-dsa/src/algebra.rs`, `M = 2^13`). -/
def modPlusMinusSpec (x : BitVec 32) : BitVec 32 :=
  let raw := x &&& BitVec.ofNat 32 8191
  if raw.toNat < 4097 then raw else raw + BitVec.ofNat 32 (q - 8192)

/-- 7. Exact specification of `mldsa_power2round(x)` (`ml-dsa/src/algebra.rs`, `D = 13`). -/
def power2RoundSpec (x : BitVec 32) : BitVec 64 :=
  let r1 := (x + BitVec.ofNat 32 4095) >>> 13
  let r0 := x - (r1 <<< 13)
  let r0c := r0 + (BitVec.sshiftRight r0 31 &&& BitVec.ofNat 32 q)
  (r0c.setWidth 64 <<< 32) ||| r1.setWidth 64

/-- 8. Exact specification of `mldsa_norm_reaches(x, bound)` (`ml-dsa/src/algebra.rs`). -/
def normReachesSpec (x bound : BitVec 32) : BitVec 32 :=
  let upper := BitVec.ofNat 32 q - bound + 1#32
  (bound - 1#32 - x) &&& (x - upper)

/-- 9. Exact specification of `mldsa_elem_infinity_norm(x)` (`ml_dsa::proof_harness::elem_infinity_norm`).
Matches centered infinity norm `min(x, q - x)` for all canonical `x < q`. -/
def elemInfinityNormSpec (x : BitVec 32) : BitVec 32 :=
  if x.toNat < 4190209 then x else BitVec.ofNat 32 q - x

/-- Exact FIPS 204 Algorithm 36 `Decompose` specification for canonical `r < q` and `alpha = 2 * gamma2`.
Returns `(r0.setWidth 64 <<< 32) ||| r1.setWidth 64`, where `r1 = high_bits` and `r0 = low_bits ∈ [0, q)`. -/
def fips204DecomposeSpec (twoGamma2 : Nat) (x : BitVec 32) : BitVec 64 :=
  let r := x.toNat
  let gamma2 := twoGamma2 / 2
  let rem := r % twoGamma2
  let r0 : Nat := if rem ≤ gamma2 then rem else rem + q - twoGamma2
  let r1Num : Nat := if r ≥ r0 then r - r0 else r + q - r0
  let r1 : Nat := if r1Num = q - 1 then 0 else r1Num / twoGamma2
  let r0Final : Nat := if r1Num = q - 1 then (if r0 = 0 then q - 1 else r0 - 1) else r0
  ((BitVec.ofNat 32 r0Final).setWidth 64 <<< 32) ||| (BitVec.ofNat 32 r1).setWidth 64

/-- 10. Exact FIPS 204 Algorithm 36 `Decompose` spec for ML-DSA-44 (`2 * gamma2 = 190464`). -/
def elemDecompose44Spec (x : BitVec 32) : BitVec 64 :=
  fips204DecomposeSpec 190464 x

/-- 11. Exact FIPS 204 Algorithm 36 `Decompose` spec for ML-DSA-65/87 (`2 * gamma2 = 523776`). -/
def elemDecompose6587Spec (x : BitVec 32) : BitVec 64 :=
  fips204DecomposeSpec 523776 x

/-- Modular congruence check: `q * 58728449 ≡ 1 (mod 2^32)`. -/
theorem q_mul_qinv_mod : (q * 58728449) % (2 ^ 32) = 1 := by decide

/-- `reduce32Spec` agrees with `a - ((a + 2^22) >>s 23) * q` modulo `2^32`. -/
theorem reduce32Spec_eq_sub (a : BitVec 32) :
    reduce32Spec a = a - BitVec.sshiftRight (a + BitVec.ofNat 32 0x400000) 23 * BitVec.ofNat 32 q := by
  unfold reduce32Spec negQ32 q
  dsimp only
  have hneg : (BitVec.ofNat 32 0xff801fff : BitVec 32) = -BitVec.ofNat 32 8380417 := by decide
  rw [hneg, BitVec.mul_neg, BitVec.add_comm, BitVec.sub_eq_add_neg]

/-- Shift-add identity used by LLVM for `a1 * 1025` in `mldsa_high_bits_6587` and `mldsa_use_hint_6587`. -/
theorem mul_1025_eq_add_shl10 (a : BitVec 32) :
    a + (a <<< 10) = a * BitVec.ofNat 32 1025 := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_mul]
  omega

/-- Negative-multiplier identity for `-190464 mod 2^32 = 0xfffd1800`. -/
theorem neg_two_gamma2_44 (r1 r : BitVec 32) :
    r1 * BitVec.ofNat 32 0xfffd1800 + r = r - r1 * BitVec.ofNat 32 190464 := by
  have hneg : (BitVec.ofNat 32 0xfffd1800 : BitVec 32) = -BitVec.ofNat 32 190464 := by decide
  rw [hneg, BitVec.mul_neg, BitVec.add_comm, BitVec.sub_eq_add_neg]

/-- Negative-multiplier identity for `-523776 mod 2^32 = 0xfff80200`. -/
theorem neg_two_gamma2_6587 (r1 r : BitVec 32) :
    r1 * BitVec.ofNat 32 0xfff80200 + r = r - r1 * BitVec.ofNat 32 523776 := by
  have hneg : (BitVec.ofNat 32 0xfff80200 : BitVec 32) = -BitVec.ofNat 32 523776 := by decide
  rw [hneg, BitVec.mul_neg, BitVec.add_comm, BitVec.sub_eq_add_neg]

/-- Mask-addition identity for mod-16 arithmetic in `mldsa_use_hint_6587`. -/
theorem add_and_15_left (a b : BitVec 32) :
    (b + a) &&& BitVec.ofNat 32 15 = ((a &&& BitVec.ofNat 32 15) + b) &&& BitVec.ofNat 32 15 := by
  apply BitVec.eq_of_toNat_eq
  have h15 : (BitVec.ofNat 32 15).toNat = 15 := rfl
  have hand : ∀ x : BitVec 32, (x &&& BitVec.ofNat 32 15).toNat = x.toNat % 16 := fun x => by
    have := BitVec.toNat_and x (BitVec.ofNat 32 15)
    rw [this, h15, Nat.and_two_pow_sub_one_eq_mod x.toNat 4]
  rw [hand, hand, BitVec.toNat_add, BitVec.toNat_add, hand]
  have hlt1 : (b.toNat + a.toNat) % 2^32 % 16 = (b.toNat + a.toNat) % 16 := by omega
  have hlt2 : (a.toNat % 16 + b.toNat) % 2^32 % 16 = (a.toNat % 16 + b.toNat) % 16 := by omega
  rw [hlt1, hlt2]
  omega

end MldsaX86
