/-
`forsH` is FIPS 205's `fors_node` (Algorithm 15) for the SHAKE parameter sets with `n = 16`, `24`
and `32`: `forsH_eq_spec`. Together with `fors16_ok`/`fors24_ok`/`fors32_ok` this says
`fors_node::<n>` computes `Spec.forsNode`.
-/
import Harness.Shake.Fors16Node
import Harness.Shake.Fors24Node
import Harness.Shake.Fors32Node
import Harness.Shake.Xmss16Spec
open Arm64 ProofLib Harness.Adrs
open Harness.Shake.Xmss16 (ofNat_toNat32 shl_toNat shl_or_toNat)

namespace Harness.Shake.Fors16

/-- `forsH` is `fors_node` (Algorithm 15) under any address whose layer, tree, type and key pair
are the four words `fors_node::<16>` reads, for a node whose leaves have 32-bit indices. -/
theorem forsH_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 16)
    (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (ty kp : BitVec 32)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat)
    (hty : adrs.typ = ty.toNat) (hkp : adrs.keypair = kp.toNat) :
    ∀ (z : Nat) (i : BitVec 32), (i.toNat + 1) * 2 ^ z ≤ 2 ^ 32 →
      forsH seed sk layer tree ty kp z i = Spec.forsNode p sk i.toNat z seed adrs := by
  intro z
  induction z with
  | zero =>
    intro i _
    simp only [forsH, Spec.forsNode, Spec.F, Spec.forsSkGen, Spec.PRF, hf, hn]
    rw [show toSpec layer tree 6#32 kp 0#32 i =
        { adrs.setTypeAndClear Spec.FORS_PRF with keypair := adrs.keypair, word3 := i.toNat } from by
      simp [toSpec, Spec.Adrs.setTypeAndClear, Spec.FORS_PRF, hla, htr, hkp]]
    refine congrArg (fun a : Spec.Adrs => Spec.shake256 (seed ++ a.bytes ++ _) 16) ?_
    simp [toSpec, hla, htr, hty, hkp]
  | succ z ih =>
    intro i hi
    have hP : 2 ^ (z + 1) = 2 * 2 ^ z := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ z := Nat.one_le_two_pow
    have hdbl : (2 * i.toNat + 2) * 2 ^ z = (i.toNat + 1) * 2 ^ (z + 1) := by
      rw [show 2 * i.toNat + 2 = 2 * (i.toNat + 1) by omega, Nat.mul_assoc, Nat.mul_left_comm, hP]
    have h2 : 2 * i.toNat < 2 ^ 32 := by
      have : 2 * i.toNat + 2 ≤ (2 * i.toNat + 2) * 2 ^ z := Nat.le_mul_of_pos_right _ hpos
      omega
    have hz : z + 1 < 2 ^ 32 := by
      have h1 : z + 1 < 2 ^ (z + 1) := Nat.lt_two_pow_self
      have h3 : 2 ^ (z + 1) ≤ (i.toNat + 1) * 2 ^ (z + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hl' : ((i <<< 1).toNat + 1) * 2 ^ z ≤ 2 ^ 32 := by
      rw [shl_toNat i h2]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (hdbl ▸ hi)
    have hr' : (((i <<< 1) ||| 1#32).toNat + 1) * 2 ^ z ≤ 2 ^ 32 := by
      rw [shl_or_toNat i h2, show 2 * i.toNat + 1 + 1 = 2 * i.toNat + 2 by omega, hdbl]
      exact hi
    simp only [forsH, Spec.forsNode, Spec.H, hf, hn]
    rw [ih _ hl', ih _ hr', shl_toNat i h2, shl_or_toNat i h2]
    simp only [List.append_assoc]
    refine congrArg (fun a : Spec.Adrs => Spec.shake256 (seed ++ (a.bytes ++ _)) 16) ?_
    simp [toSpec, hla, htr, hty, hkp, ofNat_toNat32 (z + 1) hz]

/-- `fors_node::<16>` computes FIPS 205's `fors_node`: `fors16_ok`'s output, by `forsH_eq_spec`,
for the SHAKE parameter sets with `n = 16`. -/
theorem fors16_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 16)
    (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (z : Nat)
    (i : BitVec 32) (hi : (i.toNat + 1) * 2 ^ z ≤ 2 ^ 32) :
    forsH seed sk layer tree 3#32 kp z i =
      Spec.forsNode p sk i.toNat z seed
        ⟨layer.toNat, tree.toNat, Spec.FORS_TREE, kp.toNat, 0, 0⟩ :=
  forsH_eq_spec p hf hn seed sk layer tree 3#32 kp _ rfl rfl rfl rfl z i hi

end Harness.Shake.Fors16

namespace Harness.Shake.Fors24

/-- `forsH` is `fors_node` (Algorithm 15) under any address whose layer, tree, type and key pair
are the four words `fors_node::<24>` reads, for a node whose leaves have 32-bit indices. -/
theorem forsH_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 24)
    (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (ty kp : BitVec 32)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat)
    (hty : adrs.typ = ty.toNat) (hkp : adrs.keypair = kp.toNat) :
    ∀ (z : Nat) (i : BitVec 32), (i.toNat + 1) * 2 ^ z ≤ 2 ^ 32 →
      forsH seed sk layer tree ty kp z i = Spec.forsNode p sk i.toNat z seed adrs := by
  intro z
  induction z with
  | zero =>
    intro i _
    simp only [forsH, Spec.forsNode, Spec.F, Spec.forsSkGen, Spec.PRF, hf, hn]
    rw [show toSpec layer tree 6#32 kp 0#32 i =
        { adrs.setTypeAndClear Spec.FORS_PRF with keypair := adrs.keypair, word3 := i.toNat } from by
      simp [toSpec, Spec.Adrs.setTypeAndClear, Spec.FORS_PRF, hla, htr, hkp]]
    refine congrArg (fun a : Spec.Adrs => Spec.shake256 (seed ++ a.bytes ++ _) 24) ?_
    simp [toSpec, hla, htr, hty, hkp]
  | succ z ih =>
    intro i hi
    have hP : 2 ^ (z + 1) = 2 * 2 ^ z := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ z := Nat.one_le_two_pow
    have hdbl : (2 * i.toNat + 2) * 2 ^ z = (i.toNat + 1) * 2 ^ (z + 1) := by
      rw [show 2 * i.toNat + 2 = 2 * (i.toNat + 1) by omega, Nat.mul_assoc, Nat.mul_left_comm, hP]
    have h2 : 2 * i.toNat < 2 ^ 32 := by
      have : 2 * i.toNat + 2 ≤ (2 * i.toNat + 2) * 2 ^ z := Nat.le_mul_of_pos_right _ hpos
      omega
    have hz : z + 1 < 2 ^ 32 := by
      have h1 : z + 1 < 2 ^ (z + 1) := Nat.lt_two_pow_self
      have h3 : 2 ^ (z + 1) ≤ (i.toNat + 1) * 2 ^ (z + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hl' : ((i <<< 1).toNat + 1) * 2 ^ z ≤ 2 ^ 32 := by
      rw [shl_toNat i h2]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (hdbl ▸ hi)
    have hr' : (((i <<< 1) ||| 1#32).toNat + 1) * 2 ^ z ≤ 2 ^ 32 := by
      rw [shl_or_toNat i h2, show 2 * i.toNat + 1 + 1 = 2 * i.toNat + 2 by omega, hdbl]
      exact hi
    simp only [forsH, Spec.forsNode, Spec.H, hf, hn]
    rw [ih _ hl', ih _ hr', shl_toNat i h2, shl_or_toNat i h2]
    simp only [List.append_assoc]
    refine congrArg (fun a : Spec.Adrs => Spec.shake256 (seed ++ (a.bytes ++ _)) 24) ?_
    simp [toSpec, hla, htr, hty, hkp, ofNat_toNat32 (z + 1) hz]

/-- `fors_node::<24>` computes FIPS 205's `fors_node`: `fors24_ok`'s output, by `forsH_eq_spec`,
for the SHAKE parameter sets with `n = 24`. -/
theorem fors24_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 24)
    (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (z : Nat)
    (i : BitVec 32) (hi : (i.toNat + 1) * 2 ^ z ≤ 2 ^ 32) :
    forsH seed sk layer tree 3#32 kp z i =
      Spec.forsNode p sk i.toNat z seed
        ⟨layer.toNat, tree.toNat, Spec.FORS_TREE, kp.toNat, 0, 0⟩ :=
  forsH_eq_spec p hf hn seed sk layer tree 3#32 kp _ rfl rfl rfl rfl z i hi

end Harness.Shake.Fors24

namespace Harness.Shake.Fors32

/-- `forsH` is `fors_node` (Algorithm 15) under any address whose layer, tree, type and key pair
are the four words `fors_node::<32>` reads, for a node whose leaves have 32-bit indices. -/
theorem forsH_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 32)
    (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (ty kp : BitVec 32)
    (adrs : Spec.Adrs) (hla : adrs.layer = layer.toNat) (htr : adrs.tree = tree.toNat)
    (hty : adrs.typ = ty.toNat) (hkp : adrs.keypair = kp.toNat) :
    ∀ (z : Nat) (i : BitVec 32), (i.toNat + 1) * 2 ^ z ≤ 2 ^ 32 →
      forsH seed sk layer tree ty kp z i = Spec.forsNode p sk i.toNat z seed adrs := by
  intro z
  induction z with
  | zero =>
    intro i _
    simp only [forsH, Spec.forsNode, Spec.F, Spec.forsSkGen, Spec.PRF, hf, hn]
    rw [show toSpec layer tree 6#32 kp 0#32 i =
        { adrs.setTypeAndClear Spec.FORS_PRF with keypair := adrs.keypair, word3 := i.toNat } from by
      simp [toSpec, Spec.Adrs.setTypeAndClear, Spec.FORS_PRF, hla, htr, hkp]]
    refine congrArg (fun a : Spec.Adrs => Spec.shake256 (seed ++ a.bytes ++ _) 32) ?_
    simp [toSpec, hla, htr, hty, hkp]
  | succ z ih =>
    intro i hi
    have hP : 2 ^ (z + 1) = 2 * 2 ^ z := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpos : 1 ≤ 2 ^ z := Nat.one_le_two_pow
    have hdbl : (2 * i.toNat + 2) * 2 ^ z = (i.toNat + 1) * 2 ^ (z + 1) := by
      rw [show 2 * i.toNat + 2 = 2 * (i.toNat + 1) by omega, Nat.mul_assoc, Nat.mul_left_comm, hP]
    have h2 : 2 * i.toNat < 2 ^ 32 := by
      have : 2 * i.toNat + 2 ≤ (2 * i.toNat + 2) * 2 ^ z := Nat.le_mul_of_pos_right _ hpos
      omega
    have hz : z + 1 < 2 ^ 32 := by
      have h1 : z + 1 < 2 ^ (z + 1) := Nat.lt_two_pow_self
      have h3 : 2 ^ (z + 1) ≤ (i.toNat + 1) * 2 ^ (z + 1) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    have hl' : ((i <<< 1).toNat + 1) * 2 ^ z ≤ 2 ^ 32 := by
      rw [shl_toNat i h2]
      exact Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) (hdbl ▸ hi)
    have hr' : (((i <<< 1) ||| 1#32).toNat + 1) * 2 ^ z ≤ 2 ^ 32 := by
      rw [shl_or_toNat i h2, show 2 * i.toNat + 1 + 1 = 2 * i.toNat + 2 by omega, hdbl]
      exact hi
    simp only [forsH, Spec.forsNode, Spec.H, hf, hn]
    rw [ih _ hl', ih _ hr', shl_toNat i h2, shl_or_toNat i h2]
    simp only [List.append_assoc]
    refine congrArg (fun a : Spec.Adrs => Spec.shake256 (seed ++ (a.bytes ++ _)) 32) ?_
    simp [toSpec, hla, htr, hty, hkp, ofNat_toNat32 (z + 1) hz]

/-- `fors_node::<32>` computes FIPS 205's `fors_node`: `fors32_ok`'s output, by `forsH_eq_spec`,
for the SHAKE parameter sets with `n = 32`. -/
theorem fors32_eq_spec (p : Spec.Params) (hf : p.family = .shake) (hn : p.n = 32)
    (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (z : Nat)
    (i : BitVec 32) (hi : (i.toNat + 1) * 2 ^ z ≤ 2 ^ 32) :
    forsH seed sk layer tree 3#32 kp z i =
      Spec.forsNode p sk i.toNat z seed
        ⟨layer.toNat, tree.toNat, Spec.FORS_TREE, kp.toNat, 0, 0⟩ :=
  forsH_eq_spec p hf hn seed sk layer tree 3#32 kp _ rfl rfl rfl rfl z i hi

end Harness.Shake.Fors32
