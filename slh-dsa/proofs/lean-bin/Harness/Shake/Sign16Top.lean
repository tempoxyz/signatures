import Harness.Shake.Sign16Main
import Harness.Shake.Sign16Spec
import Harness.MemOpsProof
import Harness.Alloc.GrowOne
import Harness.Alloc.DoReserve
import Harness.Alloc.DoReserve1
import Harness.Shake.HMsg16Ok
import Harness.Shake.Thash16Ok
import Harness.Shake.ThashPair16Ok
import Harness.Shake.Fors16Node
import Harness.Shake.Fpk16Ok
import Harness.Shake.Start16Ok
import Harness.Shake.WDig16Ok
import Harness.Shake.Xmss16Node
import Harness.Shake.Xpk16Ok
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Alloc Harness.Sponge.Finish
  Harness.Adrs

namespace Harness.Shake.Sign16

arm64_proof_prelude

theorem authPathF_eq (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (i d a : Nat) : ∀ j r, j + r = a →
    authPathF seed sk layer tree 3#32 kp i d j r =
      (List.range' j r).flatMap (Sig16.authB seed sk layer tree kp i d a)
  | _, 0, _ => rfl
  | j, r + 1, h => by
    rw [authPathF, List.range'_succ, List.flatMap_cons,
      authPathF_eq seed sk layer tree kp i d a (j + 1) r (by omega)]
    simp only [Sig16.authB]
    rw [show a - j = r + 1 by omega]

theorem forsSigF_eq (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (n : Nat) (ds : List Nat) : ∀ i m,
    forsSigF seed sk layer tree kp 3#32 kp n ds i m =
      (List.range' i m).flatMap (fun j => Sig16.treeSig seed sk layer tree kp (n + 1) j (ds.getD j 0))
  | _, 0 => rfl
  | i, m + 1 => by
    rw [forsSigF, List.range'_succ, List.flatMap_cons, forsSigF_eq seed sk layer tree kp n ds (i + 1) m,
      authPathF_eq seed sk layer tree kp i (ds.getD i 0) (n + 1) 0 (n + 1) (by omega)]
    simp only [Sig16.treeSig, Sig16.skB, skV, List.append_assoc]
    rw [Nat.add_comm (ds.getD i 0) (i * 2 ^ (n + 1))]

theorem forsSigF0 (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp : BitVec 32) (n : Nat) (ds : List Nat) (m : Nat) :
    forsSigF seed sk layer tree kp 3#32 kp n ds 0 m = Sig16.forsSigL seed sk layer tree kp (n + 1) ds m := by
  rw [forsSigF_eq, Sig16.forsSigL, List.range_eq_range']

theorem sk32_eq (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15
    c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8) :
    ((0x1244642#64 ↦ₛ [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15]) ∗
     (0x1244652#64 ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15])) =
    SK32 (a1 ++ a0) (a3 ++ a2) (a5 ++ a4) (a7 ++ a6) (a9 ++ a8) (a11 ++ a10) (a13 ++ a12)
      (a15 ++ a14) (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12)
      (c15 ++ c14) := by
  simp only [SK32, ← pointsToBytes2_eq_pointsTo16, pointsToBytes_cons, pointsToBytes_nil,
    sepConj_emp, BitVec.reduceAdd, sepConj_assoc]

theorem sk_split (sk : List (BitVec 8)) (hsk : sk.length = 64) :
    (0x1244642#64 ↦ₛ sk) =
    ((0x1244642#64 ↦ₛ sk.take 16) ∗ (0x1244652#64 ↦ₛ (sk.drop 16).take 16) ∗
     (0x1244662#64 ↦ₛ (sk.drop 32).take 16) ∗ (0x1244672#64 ↦ₛ sk.drop 48)) := by
  rw [pointsToBytes_partition 0x1244642#64 sk 16 (by omega),
    pointsToBytes_partition (0x1244642#64 + BitVec.ofNat 64 16) (sk.drop 16) 16 (by simp; omega),
    pointsToBytes_partition (0x1244642#64 + BitVec.ofNat 64 16 + BitVec.ofNat 64 16)
      ((sk.drop 16).drop 16) 16 (by simp; omega), List.drop_drop, List.drop_drop]
  simp only [BitVec.reduceAdd]

theorem sepWP_mem8 {target : BitVec 64} {s : State} {a : BitVec 64} {R : SepProp}
    {post : State → SepProp → Prop}
    (h : ∀ d : BitVec 64, SepWP Harness.Text.textProg target s ((a ↦₆₄ d) ∗ R) post) :
    SepWP Harness.Text.textProg target s (memRegion a 8 ∗ R) post := by
  rw [memRegion_eight a]
  simp only [sepExists_sepConj_left]
  exact SepWP.exists_elim fun x => h x

theorem frame960 (S : BitVec 64) : memRegion S 960 =
    (memRegion S 8 ∗
      memRegion (S + 8#64) 16 ∗
      memRegion (S + 24#64) 8 ∗
      memRegion (S + 32#64) 8 ∗
      memRegion (S + 40#64) 8 ∗
      memRegion (S + 48#64) 8 ∗
      memRegion (S + 56#64) 8 ∗
      memRegion (S + 64#64) 8 ∗
      memRegion (S + 72#64) 8 ∗
      memRegion (S + 80#64) 8 ∗
      memRegion (S + 88#64) 8 ∗
      memRegion (S + 96#64) 8 ∗
      memRegion (S + 104#64) 8 ∗
      memRegion (S + 112#64) 8 ∗
      memRegion (S + 120#64) 8 ∗
      memRegion (S + 128#64) 8 ∗
      memRegion (S + 136#64) 8 ∗
      memRegion (S + 144#64) 8 ∗
      memRegion (S + 152#64) 8 ∗
      memRegion (S + 160#64) 4 ∗
      memRegion (S + 164#64) 4 ∗
      memRegion (S + 168#64) 8 ∗
      memRegion (S + 176#64) 8 ∗
      memRegion (S + 184#64) 8 ∗
      memRegion (S + 192#64) 8 ∗
      memRegion (S + 200#64) 8 ∗
      memRegion (S + 208#64) 8 ∗
      memRegion (S + 216#64) 8 ∗
      memRegion (S + 224#64) 24 ∗
      memRegion (S + 248#64) 8 ∗
      memRegion (S + 256#64) 8 ∗
      memRegion (S + 264#64) 4 ∗
      memRegion (S + 268#64) 4 ∗
      memRegion (S + 272#64) 4 ∗
      memRegion (S + 276#64) 4 ∗
      memRegion (S + 280#64) 8 ∗
      memRegion (S + 288#64) 8 ∗
      memRegion (S + 296#64) 16 ∗
      memRegion (S + 312#64) 8 ∗
      memRegion (S + 320#64) 8 ∗
      memRegion (S + 328#64) 8 ∗
      memRegion (S + 336#64) 8 ∗
      memRegion (S + 344#64) 8 ∗
      memRegion (S + 352#64) 24 ∗
      memRegion (S + 376#64) 16 ∗
      memRegion (S + 392#64) 8 ∗
      memRegion (S + 400#64) 16 ∗
      memRegion (S + 416#64) 8 ∗
      memRegion (S + 424#64) 8 ∗
      memRegion (S + 432#64) 8 ∗
      memRegion (S + 440#64) 4 ∗
      memRegion (S + 444#64) 4 ∗
      memRegion (S + 448#64) 208 ∗
      memRegion (S + 656#64) 208 ∗
      memRegion (S + 864#64) 8 ∗
      memRegion (S + 872#64) 8 ∗
      memRegion (S + 880#64) 8 ∗
      memRegion (S + 888#64) 8 ∗
      memRegion (S + 896#64) 8 ∗
      memRegion (S + 904#64) 8 ∗
      memRegion (S + 912#64) 8 ∗
      memRegion (S + 920#64) 8 ∗
      memRegion (S + 928#64) 8 ∗
      memRegion (S + 936#64) 8 ∗
      memRegion (S + 944#64) 8 ∗
      memRegion (S + 952#64) 8) := by
  rw [memRegion_split S 8 952 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 8#64) 16 936 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 24#64) 8 928 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 32#64) 8 920 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 40#64) 8 912 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 48#64) 8 904 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 56#64) 8 896 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 64#64) 8 888 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 72#64) 8 880 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 80#64) 8 872 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 88#64) 8 864 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 96#64) 8 856 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 104#64) 8 848 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 112#64) 8 840 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 120#64) 8 832 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 128#64) 8 824 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 136#64) 8 816 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 144#64) 8 808 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 152#64) 8 800 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 160#64) 4 796 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 164#64) 4 792 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 168#64) 8 784 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 176#64) 8 776 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 184#64) 8 768 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 192#64) 8 760 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 200#64) 8 752 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 208#64) 8 744 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 216#64) 8 736 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 224#64) 24 712 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 248#64) 8 704 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 256#64) 8 696 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 264#64) 4 692 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 268#64) 4 688 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 272#64) 4 684 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 276#64) 4 680 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 280#64) 8 672 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 288#64) 8 664 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 296#64) 16 648 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 312#64) 8 640 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 320#64) 8 632 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 328#64) 8 624 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 336#64) 8 616 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 344#64) 8 608 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 352#64) 24 584 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 376#64) 16 568 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 392#64) 8 560 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 400#64) 16 544 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 416#64) 8 536 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 424#64) 8 528 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 432#64) 8 520 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 440#64) 4 516 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 444#64) 4 512 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 448#64) 208 304 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 656#64) 208 96 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 864#64) 8 88 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 872#64) 8 80 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 880#64) 8 72 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 888#64) 8 64 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 896#64) 8 56 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 904#64) 8 48 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 912#64) 8 40 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 920#64) 8 32 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 928#64) 8 24 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 936#64) 8 16 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (S + 944#64) 8 8 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]


theorem m24 (o : BitVec 64) : memRegion o 24 = (memRegion o 8 ∗ memRegion (o + 8#64) 8 ∗ memRegion (o + 16#64) 8) := by
  rw [memRegion_split o 8 16 (by decide)]
  try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [memRegion_split (o + 8#64) 8 8 (by decide)]
  all_goals try simp only [BitVec.add_assoc, BitVec.reduceAdd]
  all_goals try rfl

/-- The returned `Vec<u8>`: capacity, pointer, length, and the bytes. -/
abbrev OutSig (outp : BitVec 64) (sig : List (BitVec 8)) : SepProp :=
  ∃∗ cap : BitVec 64, ∃∗ ptr : BitVec 64, ∃∗ Rest : SepProp,
    (outp ↦₆₄ cap) ∗ ((outp + 8#64) ↦₆₄ ptr) ∗
    ((outp + 16#64) ↦₆₄ BitVec.ofNat 64 sig.length) ∗ (ptr ↦ₛ sig) ∗ Rest

/-- The heap the signer's per-layer work may use. -/
abbrev sgW (p : _root_.Spec.Params) : Nat :=
  2500 + 6 * (560 + 16 * p.hp) + 2 * (p.d * (560 + 16 * p.hp))

/-- `slh_sign_internal_with::<Shake, 16>`: `x0` the return slot, `x1` the parameters, `x2, x3`
the message; the secret key at `0x1244642`, `addrnd` at `0x1244682`. -/
def sign16Spec : Arm64.Spec (_root_.Spec.Params × BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Nat) where
  pre := fun (p, outp, P, pm, msg, sk, addrnd, off) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = outp ∧ s0.readReg64 (.gpr 1#5) = P ∧
      s0.readReg64 (.gpr 2#5) = pm ∧ s0.readReg64 (.gpr 3#5) = BitVec.ofNat 64 msg.length ∧
      p.family = .shake ∧ p.n = 16 ∧ p.Valid ∧ sk.length = 64 ∧ addrnd.length = 16 ∧
      msg.length < 2 ^ 64 ∧
      off + p.m + 48 * p.k + 200 + 7 * (p.k * (16 + 16 * p.a)) + p.d * sgW p +
        p.d * (560 + 16 * p.hp) ≤ 0x1000000⌝ ∗
    Vfy16.Prm P 16 p.m p.h p.d p.hp p.a p.k ∗ (pm ↦ₛ msg) ∗ (0x1244642#64 ↦ₛ sk) ∗
    (0x1244682#64 ↦ₛ addrnd) ∗ memRegion outp 24 ∗
    Tables ∗ Thash16.Tables2 ∗ Xmss16.TreeTyp ∗ TypS ∗ rc ∗ HMsg16.HeapAt off ∗
    stackFrameAt s0.sp 10768
  post := fun (p, outp, _P, _pm, msg, sk, addrnd, _off) _s0 _sf =>
    OutSig outp (Sig16.signB p msg sk addrnd)

theorem tabZ_fold' (sp t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 64) (R : SepProp) :
    (((sp + 80#64) ↦₆₄ t0) ∗ ((sp + 88#64) ↦₆₄ t1) ∗ ((sp + 96#64) ↦₆₄ t2) ∗
      ((sp + 104#64) ↦₆₄ t3) ∗ ((sp + 112#64) ↦₆₄ t4) ∗ ((sp + 120#64) ↦₆₄ t5) ∗
      ((sp + 128#64) ↦₆₄ t6) ∗ ((sp + 136#64) ↦₆₄ t7) ∗ R) = (TabZ sp t0 t1 t2 t3 t4 t5 t6 t7 ∗ R) := by
  simp only [TabZ, sepConj_assoc]

theorem heapM_fold (off : Nat) (R : SepProp) :
    ((0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off) (0x1000000 - off) ∗ R) = (HMsg16.HeapAt off ∗ R) := by
  simp only [HMsg16.HeapAt, sepConj_assoc]

theorem tables2_fold' (R : SepProp) :
    ((0x2001f0#64 ↦₆₄ᵣ 0#64) ∗ (0x2001f8#64 ↦₆₄ᵣ 0xfffffffffffffff8#64) ∗
      (0x2001e0#64 ↦₆₄ᵣ 0xffffffffffffffe0#64) ∗ (0x2001e8#64 ↦₆₄ᵣ 0xffffffffffffffd8#64) ∗
      (0x200200#64 ↦₆₄ᵣ 0xffffffffffffffd0#64) ∗ (0x200208#64 ↦₆₄ᵣ 0xffffffffffffffc8#64) ∗
      (0x200280#64 ↦₆₄ᵣ 0xfffffffffffffff0#64) ∗ (0x200288#64 ↦₆₄ᵣ 0xffffffffffffffe8#64) ∗ R) =
    (Thash16.Tables2 ∗ R) := by
  simp only [Thash16.Tables2, sepConj_assoc]


theorem w2b_R (a b c0 c1 : BitVec 64) (R : SepProp) (hb : b = a + 8#64) :
    ((a ↦₆₄ c0) ∗ (b ↦₆₄ c1) ∗ R) = ((a ↦ₛ (unpack64 c0 ++ unpack64 c1)) ∗ R) := by
  subst hb; rw [← sepConj_assoc, words2_bytes]

theorem bytes_split_R (a : BitVec 64) (D : List (BitVec 8)) (X : Nat) (hX : X ≤ D.length)
    (R : SepProp) :
    ((a ↦ₛ D) ∗ R) = ((a ↦ₛ D.take X) ∗ ((a + BitVec.ofNat 64 X) ↦ₛ D.drop X) ∗ R) := by
  conv => lhs; rw [← List.take_append_drop X D]
  rw [pointsToBytes_append, List.length_take, Nat.min_eq_left hX, sepConj_assoc]

theorem sf_re (sp : BitVec 64) (R : SepProp) :
    (stackFrameAt sp 720 ∗ stackFrameAt (sp - 720#64) 9088 ∗ R) =
      (stackFrameAt sp 5616 ∗ stackFrameAt (sp - BitVec.ofNat 64 5616) (9808 - 5616) ∗ R) := by
  rw [sfN_split' sp 9808 5616 (by omega) (by omega), ← sfN_split' sp 9808 720 (by omega) (by omega)]

theorem mout_sig (b x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 sp outp : BitVec 64)
    (RF ht R fs : List (BitVec 8)) (fp : BitVec 64) (offB capJ' : Nat) (ptrJ' : BitVec 64)
    (Rest : SepProp) :
    (Xmss16.Saved b x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
      mOut sp outp RF ht R fs fp offB capJ' ptrJ' Rest) ⊢ OutSig outp (RF ++ ht) := by
  simp only [OutSig]
  refine Entails.sepExists_right (BitVec.ofNat 64 (rnc1 RF.length ht.length RF.length))
    (Entails.sepExists_right (newPtr1 (offB + 32 + fs.length)) (Entails.sepExists_right
      (Xmss16.Saved b x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
        ((sp + 656#64) ↦₆₄ BitVec.ofNat 64 (rnc1 RF.length ht.length RF.length)) ∗
        ((sp + 664#64) ↦₆₄ newPtr1 (offB + 32 + fs.length)) ∗
        memRegion (newPtr1 (offB + 32 + fs.length) + BitVec.ofNat 64 (RF.length + ht.length))
          (rnc1 RF.length ht.length RF.length - (RF.length + ht.length)) ∗
        HeapAt (offB + 32 + fs.length + rnc1 RF.length ht.length RF.length) ∗
        (fp ↦ₛ fs) ∗ ((sp + 208#64) ↦ₛ R) ∗
        VJ (sp + 312#64) capJ' ptrJ' ht ∗
        ((sp + 328#64) ↦₆₄ BitVec.ofNat 64 ht.length) ∗
        ((sp + 40#64) ↦₆₄ outp) ∗ stackFrameAt sp 112 ∗
        ((sp + 672#64) ↦₆₄ BitVec.ofNat 64 RF.length) ∗
        (newPtr1 (offB + 16) ↦ₛ RF) ∗ (newPtr1 offB ↦ₛ R) ∗ Rest) ?_))
  rw [List.length_append]
  exact Entails.of_eq (by simp only [mOut]; ac_rfl)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 400000000 in
theorem sign16_okC (hms : MemsetOk) (hmc : MemcpyOk)
    (hHM : subroutine_ok Harness.Text.textProg 0x22b2dc#64 HMsg16.hMsg16Spec)
    (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 growOneSpec)
    (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hth : subroutine_ok Harness.Text.textProg 0x22b568#64 Thash16.thash16Spec)
    (hfn : ∀ z, subroutine_ok Harness.Text.textProg 0x22b754#64 (Fors16.fors16Spec z))
    (hfpk : subroutine_ok Harness.Text.textProg 0x22b864#64 Fpk16.fpk16Spec)
    (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 Start16.start16Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x217d2c#64 WDig16.wdig16Spec)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x22c1d8#64 (Xmss16.xmss16Spec z))
    (hxpk : subroutine_ok Harness.Text.textProg 0x22c650#64 Xpk16.xpk16Spec) :
    subroutine_ok Harness.Text.textProg 0x22a0e8#64 sign16Spec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨p, outp, P, pm, msg, sk, addrnd, off⟩ R0 s0 hpc hrun hpre hal
  simp only [sign16Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hfam, hn, hv, hsk, hrnd, hmsg, hoff⟩, hm⟩ := hpre
  obtain ⟨S, hS⟩ : ∃ S, S = s0.sp - 960#64 := ⟨_, rfl⟩
  have hfr : stackFrameAt s0.sp 10768 =
      (memRegion S 960 ∗ stackFrameAt S 720 ∗ stackFrameAt (S - BitVec.ofNat 64 720) 9088) := by
    rw [stackFrameAt_split s0.sp 960 9808, stackFrameAt_eq_memRegion s0.sp 960,
      stackFrameAt_split (s0.sp - BitVec.ofNat 64 960) 720 9088, hS]
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, ha⟩ :=
    Kg16.len16 (sk.take 16) (by simp; omega)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, hc⟩ :=
    Kg16.len16 ((sk.drop 16).take 16) (by simp; omega)
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, he⟩ :=
    Kg16.len16 ((sk.drop 32).take 16) (by simp; omega)
  have hskm : (0x1244642#64 ↦ₛ sk) =
      (SK32 (a1 ++ a0) (a3 ++ a2) (a5 ++ a4) (a7 ++ a6) (a9 ++ a8) (a11 ++ a10) (a13 ++ a12)
        (a15 ++ a14) (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12)
        (c15 ++ c14) ∗ (0x1244662#64 ↦ₛ [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15]) ∗
        (0x1244672#64 ↦ₛ sk.drop 48)) := by
    rw [sk_split sk hsk, ha, hc, he, ← sk32_eq, sepConj_assoc]
  rw [hfr, frame960 S, m24 outp, hskm] at hm
  simp only [memRegion_eight, memRegion_four] at hm
  simp (config := { maxSteps := 4000000 }) only [sepExists_sepConj_left, sepExists_sepConj_right,
    satisfies_sepExists] at hm
  obtain ⟨m952, m944, m936, m928, m920, m912, m904, m896, m888, m880, m872, m864, m444, m440, m432, m424, m416, m392, m344, m336, m328, m320, m312, m288, m280, m276, m272, m268, m264, m256, m248, m216, m208, m200, m192, m184, m176, m168, m164, m160, m152, m144, m136, m128, m120, m112, m104, m96, m88, m80, m72, m64, m56, m48, m40, m32, m24, m0, o16, o8, o0, hm⟩ := hm
  subst hS
  have hmd : p.mdBytes = (p.a * p.k + 7) / 8 := by
    unfold _root_.Spec.Params.mdBytes; rw [Nat.mul_comm]
  have htb : p.treeBytes = (p.h - p.hp + 7) / 8 := by
    unfold _root_.Spec.Params.treeBytes; rw [Vfy16.hdiv p hv]
  have hlb : p.leafBytes = (p.hp + 7) / 8 := by
    unfold _root_.Spec.Params.leafBytes; rw [Vfy16.hdiv p hv]
  have hmeq : p.m = (p.a * p.k + 7) / 8 + (p.h - p.hp + 7) / 8 + (p.hp + 7) / 8 := by
    rw [hv.m_eq, hmd, htb, hlb]
  have hd2 := hv.d_ge
  have hd22 := hv.d_le
  have hp1 := hv.hp_pos
  have hp9 := hv.hp_le
  have ha1 := hv.a_pos
  have ha14 := hv.a_le
  have hk1 := hv.k_pos
  have hk35 := hv.k_le
  have hhe := hv.h_eq
  have hak : p.a * p.k ≤ 14 * 35 := Nat.mul_le_mul ha14 hk35
  have hhB : p.h ≤ 22 * 9 := by rw [hhe]; exact Nat.mul_le_mul hd22 hp9
  have hh2 : 2 * p.hp ≤ p.h := by rw [hhe]; exact Nat.mul_le_mul_right _ hd2
  have hm0 : 0 < p.m := by rw [hmeq]; omega
  refine ⟨_, hm, ?_⟩
  wp_reframe [(s0.sp - 96#64) ↦₆₄ m864, (s0.sp - 88#64) ↦₆₄ m872, (s0.sp - 80#64) ↦₆₄ m880,
     (s0.sp - 72#64) ↦₆₄ m888, (s0.sp - 64#64) ↦₆₄ m896, (s0.sp - 56#64) ↦₆₄ m904,
     (s0.sp - 48#64) ↦₆₄ m912, (s0.sp - 40#64) ↦₆₄ m920, (s0.sp - 32#64) ↦₆₄ m928,
     (s0.sp - 24#64) ↦₆₄ m936, (s0.sp - 16#64) ↦₆₄ m944, (s0.sp - 8#64) ↦₆₄ m952,
     (s0.sp - 784#64) ↦₆₄ m176, (s0.sp - 776#64) ↦₆₄ m184, (s0.sp - 768#64) ↦₆₄ m192,
     (s0.sp - 760#64) ↦₆₄ m200,
     SK32 (a1 ++ a0) (a3 ++ a2) (a5 ++ a4) (a7 ++ a6) (a9 ++ a8) (a11 ++ a10) (a13 ++ a12)
        (a15 ++ a14) (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12)
        (c15 ++ c14),
     memRegion (s0.sp - 960#64 + 448#64) 208, memRegion (s0.sp - 960#64 + 656#64) 208,
     (s0.sp - 960#64 + 208#64) ↦₆₄ m208, (s0.sp - 960#64 + 216#64) ↦₆₄ m216,
     memRegion (s0.sp - 960#64 + 224#64) 24,
     TabZ (s0.sp - 960#64) m80 m88 m96 m104 m112 m120 m128 m136, (P + 8#64) ↦₆₄ BitVec.ofNat 64 p.m,
     0x1244682#64 ↦ₛ addrnd, 0x1244662#64 ↦ₛ [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15],
     0x1244672#64 ↦ₛ sk.drop 48, pm ↦ₛ msg, HMsg16.HeapAt off, rc, stackFrameAt (s0.sp - 960#64) 720,
     Thash16.Tables2]
  simp only [sepConj_assoc]
  rw [tabZ_fold', heapM_fold, tables2_fold']
  refine shead hms hmc hHM s0 (s0.sp - 960#64) rfl (a1 ++ a0) (a3 ++ a2) (a5 ++ a4) (a7 ++ a6) (a9 ++ a8) (a11 ++ a10) (a13 ++ a12)
        (a15 ++ a14) (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12)
        (c15 ++ c14)
    m864 m872 m880 m888 m896 m904 m912 m920 m928 m936 m944 m952 m176 m184 m192 m200 m208 m216
    m80 m88 m96 m104 m112 m120 m128 m136 P pm addrnd [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15] (sk.drop 48) msg p.m off hrnd rfl
    (by simp; omega) hmsg hm0 (by omega) _ _ _ hpc hrun hal hx1 hx2 hx3 ?_
  intro sf hpc1 hrun1 hal1 hsp1 g20 g21 g22 g24 g28 gv1
  clear hm
  rw [← hsp1]
  generalize hR : Spec.shake256 (prfOf (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12) (c15 ++ c14) ++ addrnd ++ msg) 16 = R
  generalize hD : Sponge.finishRef (HMsg16.result R [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15] (List.drop 48 sk) msg).1 (HMsg16.result R [e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15] (List.drop 48 sk) msg).2 p.m = D
  have hDl : D.length = p.m := by rw [← hD]; exact Xpk16.finishRef_length _ _ _
  wp_reframe [(P + 16#64) ↦₃₂ BitVec.ofNat 32 p.h, (P + 24#64) ↦₃₂ BitVec.ofNat 32 p.hp,
    (P + 28#64) ↦₃₂ BitVec.ofNat 32 p.a, (P + 32#64) ↦₃₂ BitVec.ofNat 32 p.k,
    (sf.sp + 232#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 off), (sf.sp + 240#64) ↦₆₄ BitVec.ofNat 64 p.m,
    (sf.sp + 56#64) ↦₆₄ m56]
  simp only [sepConj_assoc]
  refine sdigA sf P (0x244638#64 + BitVec.ofNat 64 off) m56 p.m p.h p.hp p.a p.k (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) _ _ _ hpc1 hrun1 hal1 g28 ?_
  intro s2 hpc2 hrun2 hal2 hsp2 d8 d9 d10 d11 d12 d13 d25 d26 d27 d28 d29 hk2
  wp_reframe [(0x244638#64 + BitVec.ofNat 64 off) ↦ₛ D]
  refine dt (0x244638#64 + BitVec.ofNat 64 off) D ((p.a * p.k + 7) / 8) ((p.h - p.hp + 7) / 8) 0 s2 _ _ _
    (by omega) (by omega) (by omega) hpc2 hrun2 hal2 d13 d12 (by rw [d9, List.take_zero]) ?_
  intro s3 hpc3 hrun3 hal3 hsp3 d9' hk3
  refine sdigB s3 (0x244638#64 + BitVec.ofNat 64 off) D ((p.a * p.k + 7) / 8 + (p.h - p.hp + 7) / 8) p.m p.hp
    (by omega) (by omega) (by omega) (by omega) _ _ _ hpc3 hrun3 hal3
    (by rw [hk3.1 10#5 (by decide), d10]) (by rw [hk3.1 11#5 (by decide), d11])
    (by rw [hk3.1 28#5 (by decide), d28]) (by rw [hk3.1 29#5 (by decide), d29]) ?_
  intro s4 hpc4 hrun4 hal4 hsp4 d10' d11' d12' hk4
  refine dl (0x244638#64 + BitVec.ofNat 64 off) D ((p.a * p.k + 7) / 8 + (p.h - p.hp + 7) / 8)
    ((p.hp + 7) / 8) 0 s4 _ _ _ (by omega) (by omega) (by omega) hpc4 hrun4 hal4 d10' d12' d11' ?_
  intro s5 hpc5 hrun5 hal5 hsp5 d11'' hk5
  have esp : sf.sp = s5.sp := by rw [hsp5, hsp4, hsp3, hsp2]
  have hx8 : s5.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (p.h - p.hp) := by
    rw [hk5.1 8#5 (by decide), hk4.1 8#5 (by decide), hk3.1 8#5 (by decide), d8]
  have hx9 := d9'
  rw [← hk4.1 9#5 (by decide), ← hk5.1 9#5 (by decide)] at hx9
  have hx22 : s5.readReg64 (.gpr 22#5) = 0x1244662#64 := by
    rw [hk5.1 22#5 (by decide), hk4.1 22#5 (by decide), hk3.1 22#5 (by decide),
      hk2.1 22#5 (by decide), g22]
  have hx25 : s5.readReg64 (.gpr 25#5) = BitVec.ofNat 64 p.k := by
    rw [hk5.1 25#5 (by decide), hk4.1 25#5 (by decide), hk3.1 25#5 (by decide), d25]
  have hx29 : s5.readReg64 (.gpr 29#5) = BitVec.ofNat 64 p.hp := by
    rw [hk5.1 29#5 (by decide), hk4.1 29#5 (by decide), hk3.1 29#5 (by decide), d29]
  have htl := hv.tree_le
  rw [esp, Kg16.seed_eq]
  wp_reframe [memRegion (s5.sp + 448#64) 8]
  refine sepWP_mem8 fun u6 => ?_
  wp_reframe [memRegion (s5.sp + 456#64) 8]
  refine sepWP_mem8 fun u7 => ?_
  wp_reframe [memRegion (s5.sp + 464#64) 8]
  refine sepWP_mem8 fun u8 => ?_
  wp_reframe [memRegion (s5.sp + 472#64) 8]
  refine sepWP_mem8 fun u9 => ?_
  wp_reframe [memRegion (s5.sp + 656#64) 8]
  refine sepWP_mem8 fun u10 => ?_
  wp_reframe [memRegion (s5.sp + 664#64) 8]
  refine sepWP_mem8 fun u11 => ?_
  wp_reframe [memRegion (s5.sp + 672#64) 8]
  refine sepWP_mem8 fun u12 => ?_
  rw [show m276 = (m276.setWidth 64).setWidth 32 by
    apply BitVec.eq_of_toNat_eq; simp]
  wp_reframe [Kg16.Seed16 (e1 ++ e0) (e3 ++ e2) (e5 ++ e4) (e7 ++ e6) (e9 ++ e8) (e11 ++ e10) (e13 ++ e12) (e15 ++ e14),
    TypS, (s5.sp + 72#64) ↦₆₄ m72, (s5.sp + 152#64) ↦₆₄ m152, (s5.sp + 248#64) ↦₆₄ m248,
    (s5.sp + 256#64) ↦₆₄ m256, (s5.sp + 264#64) ↦₃₂ m264, (s5.sp + 268#64) ↦₃₂ m268,
    (s5.sp + 272#64) ↦₃₂ m272, (s5.sp + 276#64) ↦₃₂ (m276.setWidth 64).setWidth 32,
    (s5.sp + 280#64) ↦₆₄ m280, (s5.sp + 288#64) ↦₆₄ m288,
    (s5.sp + 448#64) ↦₆₄ u6, (s5.sp + 456#64) ↦₆₄ u7, (s5.sp + 464#64) ↦₆₄ u8,
    (s5.sp + 472#64) ↦₆₄ u9, (s5.sp + 656#64) ↦₆₄ u10, (s5.sp + 664#64) ↦₆₄ u11,
    (s5.sp + 672#64) ↦₆₄ u12]
  simp only [sepConj_assoc]
  refine sdigC s5 (m276.setWidth 64) m72 m152 m248 m256 m280 m288 u6 u7 u8 u9 u10 u11 u12
    m264 m268 m272 (e1 ++ e0) (e3 ++ e2) (e5 ++ e4) (e7 ++ e6) (e9 ++ e8) (e11 ++ e10) (e13 ++ e12) (e15 ++ e14)
    _ _ p.hp (p.h - p.hp) p.k (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) (by omega) (by omega)
    htl (by omega) (by omega) _ _ _ hpc5 hrun5 hal5 hx8 hx9 d11'' hx22 hx25 hx29 ?_
  intro s6 hpc6 hrun6 hal6 hsp6 f16 f20 f21 f22 hk6
  rw [← hsp6]
  have hs0 : s0.sp = s6.sp + 960#64 := by rw [hsp6, ← esp, hsp1]; bv_omega
  rw [hs0, show s6.sp + 960#64 - 480#64 = s6.sp + 480#64 from by bv_omega,
    show s6.sp + 960#64 - 280#64 = s6.sp + 680#64 from by bv_omega,
    memRegion_split' (b := s6.sp + 680#64) (N := 184) (n := 4) (k := 180) (b' := s6.sp + 684#64)
      rfl (by rw [BitVec.add_assoc]; rfl) (by omega),
    split32 (s6.sp + 456#64), split32 (s6.sp + 464#64), split32 (s6.sp + 472#64),
    w2b_R (s6.sp + 280#64) (s6.sp + 288#64) _ _ _ (by bv_omega),
    w2b_R (s6.sp + 176#64) (s6.sp + 184#64) _ _ _ (by bv_omega),
    Kg16.gather_hw, Kg16.gather_hw, Kg16.gather_hw, Kg16.gather_hw,
    bytes_split_R (2377272#64 + BitVec.ofNat 64 off) D ((p.a * p.k + 7) / 8) (by omega)]
  wp_reframe [(s6.sp + 472#64 + 4#64) ↦₃₂ BitVec.setWidth 32 (BitVec.setWidth 64 m276)]
  refine SepWP.weaken_pre (sepConj_mono_left (pointsTo32_entails_memRegion _ _)) ?_
  wp_reframe [stackFrameAt s6.sp 720, stackFrameAt (s6.sp - 720#64) 9088]
  rw [sepConj_assoc (stackFrameAt s6.sp 720), sf_re]
  have hRl : R.length = 16 := by rw [← hR]; simp [Spec.shake256_length]
  have hd1 : 1 ≤ p.d := by omega
  refine SepWP.weaken_pre (Entails.of_eq ?_) (sign16_6cc hgo hdr hmc hth hfn hfpk h16 hwd hxn hxpk
    ([e0, e1, e2, e3, e4, e5, e6, e7] ++ [e8, e9, e10, e11, e12, e13, e14, e15])
    ([a0, a1, a2, a3, a4, a5, a6, a7] ++ [a8, a9, a10, a11, a12, a13, a14, a15]) rfl rfl
    (p.d - 1) p.hp 9808 (sgW p) (BitVec.ofNat 64 (2 ^ p.hp - 1)) (by omega) (by omega) (by omega)
    (by decide) (by unfold Xmss16.frameN; omega) (by decide) rfl
    (by rw [Nat.sub_add_cancel hd1]; exact Nat.le_refl _)
    (by
      rw [Nat.sub_add_cancel hd1]
      have := Nat.mul_le_mul hd22 (show 560 + 16 * p.hp ≤ 560 + 16 * 9 by omega)
      omega)
    P 16 p.m p.h (2377272#64 + BitVec.ofNat 64 off) (D.take ((p.a * p.k + 7) / 8)) (p.a - 1) (p.k - 1) (off + p.m)
    (by omega) (by rw [List.length_take]; omega) (by omega)
    (by rw [Nat.sub_add_cancel ha1, Nat.sub_add_cancel hk1, List.length_take]; omega)
    (by
      rw [Nat.sub_add_cancel ha1, Nat.sub_add_cancel hk1]
      have h2 : 2 ^ p.a ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) ha14
      calc p.k * 2 ^ p.a ≤ 35 * 2 ^ 14 := Nat.mul_le_mul hk35 h2
        _ ≤ 2 ^ 32 := by decide)
    (Spec.toInt (List.take (0 + (p.h - p.hp + 7) / 8) (List.drop ((p.a * p.k + 7) / 8) D)) % 2 ^ 64 % 2 ^ (p.h - p.hp)) (Spec.toInt (List.take (0 + (p.hp + 7) / 8) (List.drop ((p.a * p.k + 7) / 8 + (p.h - p.hp + 7) / 8) D)) % 2 ^ 64 % 2 ^ p.hp)
    (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) htl))
    (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) (by omega)))
    (by rw [Nat.sub_add_cancel ha1, Nat.sub_add_cancel hk1, Nat.sub_add_cancel hd1]; omega)
    s6 (BitVec.ofNat 64 (Spec.toInt (List.take (0 + (p.h - p.hp + 7) / 8) (List.drop ((p.a * p.k + 7) / 8) D)) % 2 ^ 64 % 2 ^ (p.h - p.hp))) m32 m48 0#64 m416 m424 m432 m40 m168 m64 m0 m312 m320 m328 m336 m344
    m24 m392 0#32 3#32 (BitVec.ofNat 32 (Spec.toInt (List.take (0 + (p.hp + 7) / 8) (List.drop ((p.a * p.k + 7) / 8 + (p.h - p.hp + 7) / 8) D)) % 2 ^ 64 % 2 ^ p.hp)) 0#32 0#32 m160 m440 m164 R hRl outp o0 o8 o16
    (s0.readReg64 (.gpr 19#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 21#5))
    (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 24#5))
    (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 27#5))
    (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5))
    (Kg16.Seed16 (e1 ++ e0) (e3 ++ e2) (e5 ++ e4) (e7 ++ e6) (e9 ++ e8) (e11 ++ e10) (e13 ++ e12) (e15 ++ e14) ∗
      TypS ∗ ((2377272#64 + BitVec.ofNat 64 off + BitVec.ofNat 64 ((p.a * p.k + 7) / 8)) ↦ₛ D.drop ((p.a * p.k + 7) / 8)) ∗
      ((s6.sp + 232#64) ↦₆₄ (2377272#64 + BitVec.ofNat 64 off)) ∗
      ((s6.sp + 240#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗
      ((s6.sp + 192#64) ↦ₛ prfOf (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12) (c15 ++ c14)) ∗
      SK32 (a1 ++ a0) (a3 ++ a2) (a5 ++ a4) (a7 ++ a6) (a9 ++ a8) (a11 ++ a10) (a13 ++ a12)
        (a15 ++ a14) (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12)
        (c15 ++ c14) ∗
      ((s6.sp + 224#64) ↦₆₄ BitVec.ofNat 64 p.m) ∗ ((s6.sp + 144#64) ↦₆₄ m144) ∗
      memRegion (s6.sp + 8#64) 16 ∗ (0x1244682#64 ↦ₛ addrnd) ∗ (0x1244672#64 ↦ₛ sk.drop 48) ∗
      (pm ↦ₛ msg) ∗ ((s6.sp + 276#64) ↦₃₂ BitVec.setWidth 32 (BitVec.setWidth 64 m276)) ∗
      ((s6.sp + 444#64) ↦₃₂ m444))
    _ hpc6 hrun6 hal6 f20 f21
    (by rw [hk6.1 24#5 (by decide), hk5.1 24#5 (by decide), hk4.1 24#5 (by decide),
      hk3.1 24#5 (by decide), hk2.1 24#5 (by decide), g24, hx0])
    (by rw [hk6.1 25#5 (by decide), hx25, Nat.sub_add_cancel hk1])
    (by rw [hk6.1 26#5 (by decide), hk5.1 26#5 (by decide), hk4.1 26#5 (by decide),
      hk3.1 26#5 (by decide), d26, Nat.sub_add_cancel ha1])
    (by rw [hk6.1 27#5 (by decide), hk5.1 27#5 (by decide), hk4.1 27#5 (by decide),
      hk3.1 27#5 (by decide), d27, List.length_take, Nat.min_eq_left (by omega)])
    (by rw [hk6.1 28#5 (by decide), hk5.1 28#5 (by decide), hk4.1 28#5 (by decide),
      hk3.1 28#5 (by decide), d28]) ?_)
  · simp only [Xmss16.Cells, At, Tables, Thash16.Tables2, TabG, Vfy16.Prm, Xmss16.Saved,
      Harness.Alloc.HeapAt, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc,
      Nat.sub_add_cancel hd1, Nat.sub_add_cancel ha1, Nat.sub_add_cancel hk1]
    ac_rfl
  · intro fp capJ' ptrJ' offB Rest s' hpc' hrun' hsp' r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 hv'
    refine ⟨fun hmf => ?_, hsp', r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29,
      hv'.trans (hk6.2.2.trans (hk5.2.2.trans (hk4.2.2.trans (hk3.2.2.trans (hk2.2.2.trans gv1)))))⟩
    refine Satisfies.mono (sepConj_mono_left (Entails.trans (mout_sig _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      _ _ _ _ _ _ _ _ Rest) (Entails.of_eq ?_))) hmf
    have hRB : Sig16.rB msg sk addrnd = R := by
      rw [← hR]
      simp only [Sig16.rB, hc, prfOf, Kg16.gather_hw, List.cons_append, List.nil_append]
    have hdig : Sig16.digB p msg sk addrnd = D := by
      rw [← hD]
      simp only [Sig16.digB, hRB, he,
        List.take_of_length_le (show (sk.drop 48).length ≤ 16 by simp [hsk])]
    show OutSig outp _ = OutSig outp (Sig16.signB p msg sk addrnd)
    simp only [Sig16.signB, Sig16.sigFB, Sig16.sigHB, Sig16.pkFB, Sig16.dsB, Sig16.tB, Sig16.lB,
      hRB, hdig, ha, he, hmd, htb, hlb, mHT, mPK, Fpk16.digits, Vfy16.treeB, Vfy16.leafB,
      Nat.sub_add_cancel hd1, Nat.sub_add_cancel ha1, Nat.sub_add_cancel hk1, List.range_eq_range',
      forsSigF0, List.cons_append, List.nil_append, Nat.zero_add]

/-- `slh_sign_internal::<16>` (`0x22a0e8`) on any valid SHAKE parameter set with n = 16, with no
assumptions on its callees: it returns the signature Sig16.signB the binary assembles. -/
theorem sign16_ok : subroutine_ok Harness.Text.textProg 0x22a0e8#64 sign16Spec :=
  let hms := Harness.MemOpsProof.memset_ok
  let hmc := Harness.MemOpsProof.memcpy_ok
  let hgo := go_ok hmc
  let h16 := Start16.start16_ok hms hmc
  let hth := Thash16.thash16_ok hms hmc
  sign16_okC hms hmc (HMsg16.hMsg16_ok hms hmc) hgo (dr1_ok hmc) hth (Fors16.fors16_ok hms hmc)
    (Fpk16.fpk16_ok hgo h16 hth hmc) h16 (WDig16.wdig16_ok hgo (dr_ok hmc))
    (Xmss16.xmss16_ok hms hmc)
    (Xpk16.xpk16_ok hgo (dr_ok hmc) h16 (ThashPair16.thashPair16_ok hms hmc) hmc)

/-- sign16Spec at a fixed parameter set p, with FIPS 205's slh_sign_internal as the returned
signature. -/
def sign16SpecAt (p : _root_.Spec.Params) : Arm64.Spec (BitVec 64 × BitVec 64 × BitVec 64 ×
    List (BitVec 8) × List (BitVec 8) × List (BitVec 8) × Nat) where
  pre := fun (outp, P, pm, msg, sk, addrnd, off) s0 =>
    sign16Spec.pre (p, outp, P, pm, msg, sk, addrnd, off) s0
  post := fun (outp, _P, _pm, msg, sk, addrnd, _off) _s0 _sf =>
    OutSig outp (_root_.Spec.slhSignInternal p msg sk addrnd)

theorem sign16_ok_at (p : _root_.Spec.Params)
    (hsig : ∀ msg sk addrnd,
      _root_.Spec.slhSignInternal p msg sk addrnd = Sig16.signB p msg sk addrnd) :
    subroutine_ok Harness.Text.textProg 0x22a0e8#64 (sign16SpecAt p) :=
  subroutine_ok_refine sign16_ok (fun ⟨outp, P, pm, msg, sk, addrnd, off⟩ R _s0 hp =>
    ⟨(p, outp, P, pm, msg, sk, addrnd, off), hp, fun sf hq => by
      show sf.mem ⊨ OutSig outp (_root_.Spec.slhSignInternal p msg sk addrnd) ∗ R
      rw [hsig]; exact hq⟩)

/-- SLH-DSA-SHAKE-128s: slh_sign_internal::<16> returns FIPS 205's signature. -/
theorem sign16_ok_128s :
    subroutine_ok Harness.Text.textProg 0x22a0e8#64 (sign16SpecAt _root_.Spec.shake_128s) :=
  sign16_ok_at _ sign16_eq_spec_128s

/-- SLH-DSA-SHAKE-128f: slh_sign_internal::<16> returns FIPS 205's signature. -/
theorem sign16_ok_128f :
    subroutine_ok Harness.Text.textProg 0x22a0e8#64 (sign16SpecAt _root_.Spec.shake_128f) :=
  sign16_ok_at _ sign16_eq_spec_128f

end Harness.Shake.Sign16
