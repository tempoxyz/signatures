/-
sk_blocks::<16> (0x217f2c), the 35-block loop 0x218440..0x2184fc.
-/
import Harness.Sha2.SkBlocks16Body
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SkBlocks16
open Harness.Sha2.Kg16

arm64_proof_prelude

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem body (hmc : MemcpyOk) (hms : MemsetOk) (s : State) (S tree skp : BitVec 64)
    (layer kp : BitVec 32) (sk : List (BitVec 8)) (hsk : sk.length = 16) (i : Nat) (hi : i < 35)
    (c32 c40 c48 c56 c64 c72 c80 c88 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218440#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S)
    (h27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (64 * i))
    (h28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 i)
    (b25 : BitVec.setWidth 8 (s.readReg64 (.gpr 25#5)) = tree.extractLsb' 56 8)
    (b21 : BitVec.setWidth 8 (s.readReg64 (.gpr 21#5)) = tree.extractLsb' 48 8)
    (b19 : BitVec.setWidth 8 (s.readReg64 (.gpr 19#5)) = tree.extractLsb' 40 8)
    (b29 : BitVec.setWidth 8 (s.readReg64 (.gpr 29#5)) = tree.extractLsb' 32 8)
    (b20 : BitVec.setWidth 8 (s.readReg64 (.gpr 20#5)) = tree.extractLsb' 24 8)
    (b26 : BitVec.setWidth 8 (s.readReg64 (.gpr 26#5)) = tree.extractLsb' 16 8)
    (b23 : BitVec.setWidth 8 (s.readReg64 (.gpr 23#5)) = tree.extractLsb' 8 8)
    (b22 : BitVec.setWidth 8 (s.readReg64 (.gpr 22#5)) = tree.extractLsb' 0 8)
    (e80 : BitVec.setWidth 8 c80 = kp.extractLsb' 24 8)
    (e32 : BitVec.setWidth 8 c32 = kp.extractLsb' 16 8)
    (e48 : BitVec.setWidth 8 c48 = kp.extractLsb' 8 8)
    (e64 : BitVec.setWidth 8 c64 = kp.extractLsb' 0 8)
    (hnext : ∀ s' : State, s'.pc = (if i + 1 = 35 then 0x218500#64 else 0x218440#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = S →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (64 * (i + 1)) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (i + 1) → KeepRegs KB s s' →
      SepWP Harness.Text.textProg target s'
        (QC S c32 c40 c48 c56 c64 c72 c80 c88 layer skp ∗ (skp ↦ₛ sk) ∗
         ((S + 112#64 + BitVec.ofNat 64 (64 * i)) ↦ₛ skBlk layer tree kp sk i) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (QC S c32 c40 c48 c56 c64 c72 c80 c88 layer skp ∗ (skp ↦ₛ sk) ∗
       ((S + 112#64 + BitVec.ofNat 64 (64 * i)) ↦ₛ List.replicate 64 0#8) ∗ F) post := by
  subst hsp
  refine KeccakBin.Round.sepWP_of_pre_eq ?_ (body_cells hmc hms s tree skp layer kp sk hsk i hi
    c32 c40 c48 c56 c64 c72 c80 c88 F target post hpc hrun hal h27 h28 b25 b21 b19 b29 b20 b26
    b23 b22 e80 e32 e48 e64 hnext)
  rw [rep64_split, blk_split _ _ _ _ rfl (by simp) (by simp), pts22]
  simp only [QC, sepConj_assoc]
  ac_rfl

theorem pre_len (layer : BitVec 32) (tree : BitVec 64) (kp : BitVec 32) (sk : List (BitVec 8))
    (hsk : sk.length = 16) (i : Nat) :
    ((List.range i).flatMap (skBlk layer tree kp sk)).length = 64 * i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [skBlk, shortBlk_adc_length _ _ _ _ _ _ _ hsk]
    omega

theorem keep_b {s s' : State} (hk : KeepRegs KB s s') (r : BitVec 5) (hr : r ∈ KB) (v : BitVec 8)
    (h : BitVec.setWidth 8 (s.readReg64 (.gpr r)) = v) :
    BitVec.setWidth 8 (s'.readReg64 (.gpr r)) = v := by
  rw [hk.1 r hr]; exact h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
theorem loop (hmc : MemcpyOk) (hms : MemsetOk) (S tree skp : BitVec 64)
    (layer kp : BitVec 32) (sk : List (BitVec 8)) (hsk : sk.length = 16)
    (c32 c40 c48 c56 c64 c72 c80 c88 : BitVec 64)
    (e80 : BitVec.setWidth 8 c80 = kp.extractLsb' 24 8)
    (e32 : BitVec.setWidth 8 c32 = kp.extractLsb' 16 8)
    (e48 : BitVec.setWidth 8 c48 = kp.extractLsb' 8 8)
    (e64 : BitVec.setWidth 8 c64 = kp.extractLsb' 0 8) (n : Nat) :
    ∀ (i : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    i + n = 35 → i < 35 →
    s.pc = 0x218440#64 → s.status = .Running → s.spAligned = true → s.sp = S →
    s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (64 * i) →
    s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 i →
    BitVec.setWidth 8 (s.readReg64 (.gpr 25#5)) = tree.extractLsb' 56 8 →
    BitVec.setWidth 8 (s.readReg64 (.gpr 21#5)) = tree.extractLsb' 48 8 →
    BitVec.setWidth 8 (s.readReg64 (.gpr 19#5)) = tree.extractLsb' 40 8 →
    BitVec.setWidth 8 (s.readReg64 (.gpr 29#5)) = tree.extractLsb' 32 8 →
    BitVec.setWidth 8 (s.readReg64 (.gpr 20#5)) = tree.extractLsb' 24 8 →
    BitVec.setWidth 8 (s.readReg64 (.gpr 26#5)) = tree.extractLsb' 16 8 →
    BitVec.setWidth 8 (s.readReg64 (.gpr 23#5)) = tree.extractLsb' 8 8 →
    BitVec.setWidth 8 (s.readReg64 (.gpr 22#5)) = tree.extractLsb' 0 8 →
    (∀ s' : State, s'.pc = 0x218500#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = S → KeepRegs KB s s' →
      SepWP Harness.Text.textProg target s'
        (QC S c32 c40 c48 c56 c64 c72 c80 c88 layer skp ∗ (skp ↦ₛ sk) ∗
         ((S + 112#64) ↦ₛ skIn layer tree kp sk) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (QC S c32 c40 c48 c56 c64 c72 c80 c88 layer skp ∗ (skp ↦ₛ sk) ∗
       ((S + 112#64) ↦ₛ (List.range i).flatMap (skBlk layer tree kp sk)) ∗
       ((S + 112#64 + BitVec.ofNat 64 (64 * i)) ↦ₛ List.replicate (64 * (35 - i)) 0#8) ∗ F)
      post := by
  induction n with
  | zero => intro i s F target post h1 h2; omega
  | succ n ih =>
    intro i s F target post hin hi hpc hrun hal hsp h27 h28 b25 b21 b19 b29 b20 b26 b23 b22 hnext
    have hrest : 64 * (35 - i) = 64 + 64 * (35 - (i + 1)) := by omega
    have hadr : S + 112#64 + BitVec.ofNat 64 (64 * i) + BitVec.ofNat 64 64 =
        S + 112#64 + BitVec.ofNat 64 (64 * (i + 1)) := by
      rw [BitVec.add_assoc (S + 112#64), ← BitVec.ofNat_add]; congr 2
    rw [hrest, pointsToBytes_replicate_split, hadr]
    refine KeccakBin.Round.sepWP_of_pre_eq ?_ (body hmc hms s S tree skp layer kp sk hsk i hi
      c32 c40 c48 c56 c64 c72 c80 c88
      (((S + 112#64) ↦ₛ (List.range i).flatMap (skBlk layer tree kp sk)) ∗
       ((S + 112#64 + BitVec.ofNat 64 (64 * (i + 1))) ↦ₛ
         List.replicate (64 * (35 - (i + 1))) 0#8) ∗ F)
      target post hpc hrun hal hsp h27 h28 b25 b21 b19 b29 b20 b26 b23 b22 e80 e32 e48 e64 ?_)
    · simp only [QC, sepConj_assoc]; ac_rfl
    intro s1 hpc1 hrun1 hal1 hsp1 h27' h28' hk1
    have hmerge : (((S + 112#64) ↦ₛ (List.range i).flatMap (skBlk layer tree kp sk)) ∗
        ((S + 112#64 + BitVec.ofNat 64 (64 * i)) ↦ₛ skBlk layer tree kp sk i)) =
        ((S + 112#64) ↦ₛ (List.range (i + 1)).flatMap (skBlk layer tree kp sk)) := by
      rw [List.range_succ, List.flatMap_append, pointsToBytes_append, pre_len _ _ _ _ hsk]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    have hpre : (QC S c32 c40 c48 c56 c64 c72 c80 c88 layer skp ∗ (skp ↦ₛ sk) ∗
        ((S + 112#64 + BitVec.ofNat 64 (64 * i)) ↦ₛ skBlk layer tree kp sk i) ∗
        (((S + 112#64) ↦ₛ (List.range i).flatMap (skBlk layer tree kp sk)) ∗
         ((S + 112#64 + BitVec.ofNat 64 (64 * (i + 1))) ↦ₛ
           List.replicate (64 * (35 - (i + 1))) 0#8) ∗ F)) =
        (QC S c32 c40 c48 c56 c64 c72 c80 c88 layer skp ∗ (skp ↦ₛ sk) ∗
         ((S + 112#64) ↦ₛ (List.range (i + 1)).flatMap (skBlk layer tree kp sk)) ∗
         ((S + 112#64 + BitVec.ofNat 64 (64 * (i + 1))) ↦ₛ
           List.replicate (64 * (35 - (i + 1))) 0#8) ∗ F) := by
      rw [← hmerge]; simp only [sepConj_assoc]; ac_rfl
    rw [hpre]
    by_cases hl : i + 1 = 35
    · simp only [hl, if_true] at hpc1
      rw [hl]
      simp only [Nat.sub_self, Nat.mul_zero, List.replicate_zero, pointsToBytes_nil, emp_sepConj]
      exact hnext s1 hpc1 hrun1 hal1 hsp1 hk1
    · simp only [hl, if_false] at hpc1
      have hfp := hk1.2.1
      refine ih (i + 1) s1 F target post (by omega) (by omega) hpc1 hrun1 hal1 hsp1 h27' h28'
        (keep_b hk1 25#5 (by decide) _ b25) (keep_b hk1 21#5 (by decide) _ b21)
        (keep_b hk1 19#5 (by decide) _ b19) (by rw [show Reg.gpr 29#5 = Reg.fp from rfl, hfp]; exact b29)
        (keep_b hk1 20#5 (by decide) _ b20) (keep_b hk1 26#5 (by decide) _ b26)
        (keep_b hk1 23#5 (by decide) _ b23) (keep_b hk1 22#5 (by decide) _ b22) ?_
      intro s' hpc' hrun' hal' hsp' hk'
      exact hnext s' hpc' hrun' hal' hsp' (hk1.trans hk')

end Harness.Sha2.SkBlocks16
