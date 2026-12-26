/-
Address-free description of the FORS signature `slh_sign_internal::<16>` builds: per tree `i`
with leaf `d`, the secret key `skB` and the authentication path `authB j` for `j < a`.
No registers, addresses or step counts here.
-/
import Harness.Shake.Fors16Node
open Harness.Adrs

namespace Harness.Shake.Sig16

/-- The FORS secret key of leaf `d` of tree `i` (`PRF`, address type `FORS_PRF`). -/
def skB (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (i d a : Nat) : List (BitVec 8) :=
  Spec.shake256 (seed ++ (toSpec layer tree 6#32 kp 0#32
    (BitVec.ofNat 32 (i * 2 ^ a + d))).bytes ++ sk) 16

/-- The sibling of the path from leaf `d` of tree `i` at height `j`. -/
def authB (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (i d a j : Nat) : List (BitVec 8) :=
  Fors16.forsH seed sk layer tree 3#32 kp j (BitVec.ofNat 32 (i * 2 ^ (a - j) + (d / 2 ^ j ^^^ 1)))

/-- Tree `i`'s part of the signature. -/
def treeSig (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (a i d : Nat) : List (BitVec 8) :=
  skB seed sk layer tree kp i d a ++ (List.range' 0 a).flatMap (authB seed sk layer tree kp i d a)

/-- The first `n` trees' parts, with leaves `ds`. -/
def forsSigL (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32)
    (a : Nat) (ds : List Nat) (n : Nat) : List (BitVec 8) :=
  (List.range n).flatMap fun i => treeSig seed sk layer tree kp a i (ds.getD i 0)

theorem forsH_length (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (ty kp : BitVec 32) (z : Nat) (i : BitVec 32) :
    (Fors16.forsH seed sk layer tree ty kp z i).length = 16 := by
  cases z <;> simp [Fors16.forsH, Spec.shake256_length]

theorem skB_length (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (i d a : Nat) : (skB seed sk layer tree kp i d a).length = 16 := by
  simp [skB, Spec.shake256_length]

theorem auth_length (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (i d a : Nat) :
    ∀ j n, ((List.range' j n).flatMap (authB seed sk layer tree kp i d a)).length = 16 * n := by
  intro j n
  induction n generalizing j with
  | zero => simp
  | succ n ih =>
    rw [List.range'_succ, List.flatMap_cons, List.length_append, ih, authB, forsH_length]
    omega

theorem treeSig_length (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (a i d : Nat) : (treeSig seed sk layer tree kp a i d).length = 16 * (a + 1) := by
  rw [treeSig, List.length_append, skB_length, auth_length]; omega

theorem forsSigL_succ (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (a : Nat) (ds : List Nat) (n : Nat) (h : n < ds.length) :
    forsSigL seed sk layer tree kp a ds (n + 1) =
      forsSigL seed sk layer tree kp a ds n ++ treeSig seed sk layer tree kp a n ds[n] := by
  simp [forsSigL, List.range_succ, List.flatMap_append, List.getD_eq_getElem?_getD, h]

theorem forsSigL_length (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (a : Nat) (ds : List Nat) :
    ∀ n, (forsSigL seed sk layer tree kp a ds n).length = 16 * (a + 1) * n := by
  intro n
  induction n with
  | zero => simp [forsSigL]
  | succ n ih =>
    simp only [forsSigL, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.length_append, treeSig_length] at ih ⊢
    rw [ih, Nat.mul_succ]
    try (rw [Nat.mul_add, Nat.mul_one])

theorem forsSigL_zero (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (a : Nat) (ds : List Nat) : forsSigL seed sk layer tree kp a ds 0 = [] := by
  simp [forsSigL]

end Harness.Shake.Sig16
