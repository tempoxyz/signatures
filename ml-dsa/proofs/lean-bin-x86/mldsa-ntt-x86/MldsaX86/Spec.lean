/-
FIPS 204 ML-DSA Montgomery reduction, Cooley-Tukey butterfly, and Barrett-style
32-bit reduction specification for the x86-64 binary proof.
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

/-- Exact bitvector specification of `module_lattice::montgomery::montgomery_reduce::<BaseField>`
for ML-DSA (`q = 8380417`, `qinv = 58728449`), matching the x86-64 signed arithmetic:
`t = ((prod * (qinv << 32)) >>s 32) * (-q)`, result `((prod + t) >>u 32).truncate 32`. -/
def montgomeryReduceSpec (prod : BitVec 64) : BitVec 32 :=
  let t := BitVec.sshiftRight (qinvShl32 * prod) 32
  ((t * negQ64 + prod) >>> 32).truncate 32

/-- Exact bitvector specification of `BaseField::reduce(a)` from `ml-dsa/src/ntt.rs`:
`t = (a + 2^22) >>s 23`, result `a + t * (-q)`. -/
def reduce32Spec (a : BitVec 32) : BitVec 32 :=
  let t := BitVec.sshiftRight (a + BitVec.ofNat 32 0x400000) 23
  t * negQ32 + a

/-- Full specification of `mldsa_ntt_butterfly(u, v, zeta, out)`:
returns `(hi, lo, reduce32Spec hi)` where `t = montgomeryReduceSpec (sext zeta * sext v)`,
`hi = u + t`, `lo = u - t`. -/
def butterflySpec (u v zeta : BitVec 32) : BitVec 32 × BitVec 32 × BitVec 32 :=
  let prod := BitVec.signExtend 64 v * BitVec.signExtend 64 zeta
  let t := montgomeryReduceSpec prod
  let hi := u + t
  let lo := u - t
  (hi, lo, reduce32Spec hi)

/-- Modular congruence check: `q * 58728449 ≡ 1 (mod 2^32)`. -/
theorem q_mul_qinv_mod : (q * 58728449) % (2 ^ 32) = 1 := by decide

/-- `reduce32Spec` agrees with `a - ((a + 2^22) >>s 23) * q` modulo `2^32`. -/
theorem reduce32Spec_eq_sub (a : BitVec 32) :
    reduce32Spec a = a - BitVec.sshiftRight (a + BitVec.ofNat 32 0x400000) 23 * BitVec.ofNat 32 q := by
  unfold reduce32Spec negQ32 q
  dsimp only
  have hneg : (BitVec.ofNat 32 0xff801fff : BitVec 32) = -BitVec.ofNat 32 8380417 := by decide
  rw [hneg, BitVec.mul_neg, BitVec.add_comm, BitVec.sub_eq_add_neg]

end MldsaX86
