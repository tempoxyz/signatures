/-
Lemmas shared by the `slh_verify_internal::<N>` proofs for `N = 16, 24, 32`: the size
arithmetic of the length check, the arena after any number of allocations, and splitting the
public key and the signature.
-/
import Harness.Shake.Vfy16Ok
open Arm64 ProofLib Harness.Alloc

namespace Harness.Shake.VfyGen

open Harness.Shake.Vfy16 (z32 mulN addN)

theorem kaW (k a : Nat) (ha : a < 2 ^ 32) (h : k * (a + 1) < 2 ^ 32) :
    BitVec.setWidth 64 (BitVec.ofNat 32 k + BitVec.ofNat 32 k * BitVec.ofNat 32 a) =
      BitVec.ofNat 64 (k * (a + 1)) := by
  rw [Nat.mul_succ] at h ⊢
  have hk : k < 2 ^ 32 := by omega
  have hka : k * a < 2 ^ 32 := by omega
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hka]
  omega

/-- `n · k(a + 1)`, the FORS signature size, as the length check computes it. -/
theorem forsBn (n k a : Nat) (ha : a < 2 ^ 32) (h : k * (a + 1) < 2 ^ 32) (hn : n < 2 ^ 32) :
    BitVec.ofNat 64 n * BitVec.setWidth 64 (BitVec.ofNat 32 k + BitVec.ofNat 32 k * BitVec.ofNat 32 a) =
      BitVec.ofNat 64 (n * (k * (a + 1))) := by
  rw [kaW k a ha h, mulN _ _ (by
    have : n * (k * (a + 1)) < 2 ^ 32 * 2 ^ 32 := Nat.mul_lt_mul'' hn h
    omega)]

/-- `(h' + c) · n`, the XMSS signature size. -/
theorem xBn (hp c n : Nat) (hhp : hp < 2 ^ 20) (hc : c < 2 ^ 20) (hn : n < 2 ^ 20) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 hp) + BitVec.ofNat 64 c) * BitVec.ofNat 64 n =
      BitVec.ofNat 64 ((hp + c) * n) := by
  rw [z32 hp (by omega), addN, mulN _ _ (by
    have : (hp + c) * n < 2 ^ 21 * 2 ^ 20 := Nat.mul_lt_mul'' (by omega) hn
    omega)]

/-- The whole signature size: `n + n·k(a + 1) + d · X`. -/
theorem sumN (n F X d : Nat) (hD : X * d < 2 ^ 64) :
    BitVec.ofNat 64 F + BitVec.ofNat 64 n + BitVec.ofNat 64 X * BitVec.ofNat 64 d =
      BitVec.ofNat 64 (n + F + d * X) := by
  rw [mulN _ _ hD]; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; rw [Nat.mul_comm d]; omega

/-- A public key of `2n` bytes: `PK.seed`, then `PK.root`. -/
theorem pk_split (base : BitVec 64) (n : Nat) (pk : List (BitVec 8)) (hpk : pk.length = 2 * n) :
    (base ↦ₛ pk) = ((base ↦ₛ pk.take n) ∗ ((base + BitVec.ofNat 64 n) ↦ₛ (pk.drop n).take n)) := by
  rw [pointsToBytes_partition base pk n (by omega),
    List.take_of_length_le (l := pk.drop n) (by simp [hpk]; omega)]

/-- A signature: `R`, `SIG_FORS` of `fs` bytes, `SIG_HT`. -/
theorem sig_split (base : BitVec 64) (n fs : Nat) (sig : List (BitVec 8)) (h : n + fs ≤ sig.length) :
    (base ↦ₛ sig) = ((base ↦ₛ sig.take n) ∗
      ((base + BitVec.ofNat 64 n) ↦ₛ (sig.drop n).take fs) ∗
      ((base + BitVec.ofNat 64 n + BitVec.ofNat 64 fs) ↦ₛ sig.drop (n + fs))) := by
  rw [pointsToBytes_partition base sig n (by omega),
    pointsToBytes_partition (base + BitVec.ofNat 64 n) (sig.drop n) fs (by simp; omega),
    List.drop_drop]
  try rw [Nat.add_comm fs n]

end Harness.Shake.VfyGen
