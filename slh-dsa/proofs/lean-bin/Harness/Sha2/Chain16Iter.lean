/-
Spec math for the inner loop of `chain_blocks_portable::<16>`: a block's chain steps only touch
bytes 18..38, so `citer` from a block is the block's fixed bytes around the last counter and the
iterated 16-byte value.
-/
import Harness.Sha2.Kg16Math
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Chain16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

/-- The block `P` with counter `t` (bytes 18..22) and value `q` (bytes 22..38). -/
def blkOf (P : List (BitVec 8)) (t : Nat) (q : List (BitVec 8)) : List (BitVec 8) :=
  P.take 18 ++ Spec.toByte t 4 ++ q ++ P.drop 38

/-- One hash of the inner loop. -/
def hstep (st : List (BitVec 32)) (P : List (BitVec 8)) (t : Nat) (q : List (BitVec 8)) :
    List (BitVec 8) :=
  trunc16 (Spec.SHA256.compress st (blkOf P t q))

/-- `r` hashes from counter `t`. -/
def G (st : List (BitVec 32)) (P : List (BitVec 8)) : List (BitVec 8) → Nat → Nat → List (BitVec 8)
  | q, _, 0 => q
  | q, t, r + 1 => G st P (hstep st P t q) (t + 1) r

theorem G_succ (st : List (BitVec 32)) (P q : List (BitVec 8)) (t r : Nat) :
    G st P q t (r + 1) = G st P (hstep st P t q) (t + 1) r := rfl

theorem G_zero (st : List (BitVec 32)) (P q : List (BitVec 8)) (t : Nat) :
    G st P q t 0 = q := rfl

/-- The last hash peeled off the end. -/
theorem G_succ_last (st : List (BitVec 32)) (P : List (BitVec 8)) :
    ∀ r q t, G st P q t (r + 1) = hstep st P (t + r) (G st P q t r) := by
  intro r
  induction r with
  | zero => intro q t; rfl
  | succ r ih =>
    intro q t
    rw [G_succ, ih, G_succ]
    congr 1
    omega

theorem hstep_length (st : List (BitVec 32)) (P : List (BitVec 8)) (t : Nat) (q : List (BitVec 8)) :
    (hstep st P t q).length = 16 :=
  trunc16_length _ (Kg16.compress_length _ _)

section blk
variable (P : List (BitVec 8)) (hP : P.length = 64) (t : Nat) (q : List (BitVec 8))
  (hq : q.length = 16)
include hP hq

theorem blkOf_length : (blkOf P t q).length = 64 := by
  simp [blkOf, hP, hq, toByte_length]

theorem blkOf_take18 : (blkOf P t q).take 18 = P.take 18 := by
  simp [blkOf, List.take_append, hP, toByte_length, List.take_take]

theorem blkOf_take22 : (blkOf P t q).take 22 = P.take 18 ++ Spec.toByte t 4 := by
  simp [blkOf, List.take_append, hP, toByte_length, List.take_take]

theorem blkOf_drop38 : (blkOf P t q).drop 38 = P.drop 38 := by
  have h1 : (P.take 18).drop 38 = [] := List.drop_eq_nil_of_le (by simp [hP])
  have h2 : (Spec.toByte t 4).drop 20 = [] := List.drop_eq_nil_of_le (by simp [toByte_length])
  simp [blkOf, List.drop_append, hP, hq, toByte_length, h1, h2]

theorem blkOf_q : ((blkOf P t q).drop 22).take 16 = q := by
  simp [blkOf, List.drop_append, List.take_append, hP, hq, toByte_length]

end blk

theorem cstep_eq (st : List (BitVec 32)) (P B : List (BitVec 8)) (t : Nat) (hP : P.length = 64)
    (hB : B.length = 64) (h18 : B.take 18 = P.take 18) (h38 : B.drop 38 = P.drop 38) :
    cstep st B t = blkOf P t (hstep st P t ((B.drop 22).take 16)) := by
  have hql : ((B.drop 22).take 16).length = 16 := by simp [hB]
  have hb : B.take 18 ++ Spec.toByte t 4 ++ B.drop 22 = blkOf P t ((B.drop 22).take 16) := by
    have e : B.drop 22 = (B.drop 22).take 16 ++ P.drop 38 := by
      rw [← h38, show B.drop 38 = (B.drop 22).drop 16 by rw [List.drop_drop]]
      exact (List.take_append_drop 16 _).symm
    conv => lhs; rw [e]
    rw [h18]; simp [blkOf]
  unfold cstep
  simp only
  rw [hb, hstep, blkOf_take22 P hP t _ hql, blkOf_drop38 P hP t _ hql]
  simp [blkOf]

theorem citer_empty (st : List (BitVec 32)) (B : List (BitVec 8)) (s e : Nat) (h : e ≤ s) :
    citer st B s e = B := by
  simp [citer, Nat.sub_eq_zero_of_le h]

theorem citer_succ (st : List (BitVec 32)) (B : List (BitVec 8)) (s e : Nat) (h : s < e) :
    citer st B s e = citer st (cstep st B s) (s + 1) e := by
  unfold citer
  obtain ⟨k, hk⟩ : ∃ k, e - s = k + 1 := ⟨e - s - 1, by omega⟩
  have hk' : e - (s + 1) = k := by omega
  rw [hk, hk', List.range_succ_eq_map, List.foldl_cons, List.foldl_map]
  congr 1
  funext b j
  congr 1
  omega

theorem citer_eq (st : List (BitVec 32)) (P : List (BitVec 8)) (hP : P.length = 64) :
    ∀ r s B, B.length = 64 → B.take 18 = P.take 18 → B.drop 38 = P.drop 38 →
      citer st B s (s + r + 1) = blkOf P (s + r) (G st P ((B.drop 22).take 16) s (r + 1)) := by
  intro r
  induction r with
  | zero =>
    intro s B hB h18 h38
    rw [citer_succ st B s _ (by omega), citer_empty st _ _ _ (by omega), cstep_eq st P B s hP hB h18 h38]
    rfl
  | succ r ih =>
    intro s B hB h18 h38
    rw [citer_succ st B s _ (by omega), cstep_eq st P B s hP hB h18 h38]
    have hq := hstep_length st P s ((B.drop 22).take 16)
    have hl := blkOf_length P hP s _ hq
    rw [show s + (r + 1) + 1 = (s + 1) + r + 1 by omega,
      ih (s + 1) _ hl (blkOf_take18 P hP s _ hq) (blkOf_drop38 P hP s _ hq),
      blkOf_q P hP s _ hq, G_succ (r := r + 1), show s + 1 + r = s + (r + 1) by omega]

end Harness.Sha2.Chain16
