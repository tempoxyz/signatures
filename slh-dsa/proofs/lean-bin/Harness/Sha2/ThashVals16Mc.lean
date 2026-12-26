/-
thash_values::<16>, 0x219274 to 0x219498: the 35 memcpy calls copying v_i = bs[64i+22 .. 64i+38)
to sp + 38 + 16 i, right after ADRSc, in the zeroed buffer.
-/
import Harness.Sha2.ThashVals16NeonA
import Harness.Sha2.ThashVals16Base
import Harness.Sha2.SkBlocks16Body
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.ThashVals16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

/-- One memcpy call: the 16-byte value moved from bs into the zeroed buffer. -/
theorem mc_one (hmc : MemcpyOk) (ac bs : List (BitVec 8)) (hac : ac.length = 22)
    (hbs : bs.length = 2240) (k : Nat) (hk : k < 35) (s : State) (sp bp ret : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x234370#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 .x0 = sp + BitVec.ofNat 64 (38 + 16 * k))
    (hx1 : s.readReg64 .x1 = bp + BitVec.ofNat 64 (64 * k + 22))
    (hx2 : s.readReg64 .x2 = BitVec.ofNat 64 16)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf (((sp + 16#64) ↦ₛ (ac ++ vpre bs (k + 1))) ∗
        ((sp + BitVec.ofNat 64 (38 + 16 * (k + 1))) ↦ₛ List.replicate (618 - 16 * (k + 1)) 0#8) ∗
        (bp ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (((sp + 16#64) ↦ₛ (ac ++ vpre bs k)) ∗
        ((sp + BitVec.ofNat 64 (38 + 16 * k)) ↦ₛ List.replicate (618 - 16 * k) 0#8) ∗
        (bp ↦ₛ bs) ∗ F) post := by
  have hz : List.replicate (618 - 16 * k) (0#8) =
      List.replicate 16 0#8 ++ List.replicate (618 - 16 * (k + 1)) 0#8 := by
    rw [← List.replicate_add]; congr 1; omega
  have hvl : (val bs k).length = 16 := val_length bs hbs k hk
  have hbp : (bp ↦ₛ bs) = (bp ↦ₛ bs.take (64 * k + 22)) ∗
      ((bp + BitVec.ofNat 64 (64 * k + 22)) ↦ₛ val bs k) ∗
      ((bp + BitVec.ofNat 64 (64 * k + 22) + 16#64) ↦ₛ (bs.drop (64 * k + 22)).drop 16) := by
    have hb : bs = bs.take (64 * k + 22) ++ (val bs k ++ (bs.drop (64 * k + 22)).drop 16) := by
      rw [val_eq]; simp only [List.take_append_drop]
    conv => lhs; rw [hb]
    have htl : (bs.take (64 * k + 22)).length = 64 * k + 22 := by simp [hbs]; omega
    rw [pointsToBytes_append, pointsToBytes_append, htl, hvl]
  have hD : sp + BitVec.ofNat 64 (38 + 16 * k) + 16#64 = sp + BitVec.ofNat 64 (38 + 16 * (k + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hA : sp + 16#64 + BitVec.ofNat 64 (ac ++ vpre bs k).length = sp + BitVec.ofNat 64 (38 + 16 * k) := by
    rw [List.length_append, hac, vpre_length bs hbs k (by omega), BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hz, pointsToBytes_append (sp + BitVec.ofNat 64 (38 + 16 * k)), List.length_replicate, hbp, hD]
  refine Harness.Sha2.Sched.pre_eq (P' := ((sp + BitVec.ofNat 64 (38 + 16 * k)) ↦ₛ List.replicate 16 0#8) ∗
      ((bp + BitVec.ofNat 64 (64 * k + 22)) ↦ₛ val bs k) ∗
      (((sp + 16#64) ↦ₛ (ac ++ vpre bs k)) ∗
        ((sp + BitVec.ofNat 64 (38 + 16 * (k + 1))) ↦ₛ List.replicate (618 - 16 * (k + 1)) 0#8) ∗
        (bp ↦ₛ bs.take (64 * k + 22)) ∗
        ((bp + BitVec.ofNat 64 (64 * k + 22) + 16#64) ↦ₛ (bs.drop (64 * k + 22)).drop 16) ∗ F))
    (by ac_rfl) ?_
  refine SepWP.weaken_pre (sepConj_mono_left (pointsToBytes_entails_memRegion _ _)) ?_
  rw [List.length_replicate]
  refine Harness.Sha2.SkBlocks16.call_memcpy16 hmc s _ _ (val bs k) hvl _ ret target post hpc hrun hal hlr hx0 hx1 hx2 ?_
  intro sf hpc' hrun' hal' hsp' hcs _
  refine Harness.Sha2.Sched.pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
  rw [vpre_succ, ← List.append_assoc, pointsToBytes_append, hA, hbp]
  ac_rfl

/-- The three instructions before call k (k ≥ 1) and the call. -/
def PreAt (k : Nat) : Prop :=
  ∀ (s : State) (sp bp : BitVec 64) (Q : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop),
    s.pc = BitVec.ofNat 64 (0x219268 + 16 * k) → s.status = .Running → s.spAligned = true →
    s.sp = sp → s.readReg64 (.gpr 23#5) = sp + 16#64 → s.readReg64 (.gpr 21#5) = bp →
    (∀ s' : State, s'.pc = 0x234370#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = sp → s'.readReg64 .lr = BitVec.ofNat 64 (0x219278 + 16 * k) →
      s'.readReg64 .x0 = sp + BitVec.ofNat 64 (38 + 16 * k) →
      s'.readReg64 .x1 = bp + BitVec.ofNat 64 (64 * k + 22) →
      s'.readReg64 .x2 = BitVec.ofNat 64 16 → KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s' Q post) →
    SepWP Harness.Text.textProg target s Q post

set_option maxHeartbeats 4000000 in
theorem preAt_1 : PreAt 1 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_2 : PreAt 2 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_3 : PreAt 3 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_4 : PreAt 4 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_5 : PreAt 5 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_6 : PreAt 6 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_7 : PreAt 7 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_8 : PreAt 8 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_9 : PreAt 9 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_10 : PreAt 10 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_11 : PreAt 11 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_12 : PreAt 12 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_13 : PreAt 13 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_14 : PreAt 14 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_15 : PreAt 15 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_16 : PreAt 16 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_17 : PreAt 17 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_18 : PreAt 18 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_19 : PreAt 19 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_20 : PreAt 20 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_21 : PreAt 21 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_22 : PreAt 22 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_23 : PreAt 23 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_24 : PreAt 24 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_25 : PreAt 25 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_26 : PreAt 26 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_27 : PreAt 27 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_28 : PreAt 28 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_29 : PreAt 29 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_30 : PreAt 30 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_31 : PreAt 31 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_32 : PreAt 32 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_33 : PreAt 33 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

set_option maxHeartbeats 4000000 in
theorem preAt_34 : PreAt 34 := by
  intro s sp bp Q target post hpc hrun hal hsp hx23 hx21 hnext
  have hcode := tv_hasCode
  simp only [Nat.reduceMul, Nat.reduceAdd] at hpc hnext
  wp_sym_steps 4
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm, hsp])
    (by simp [wp_norm]) (by simp [wp_norm, hx23, BitVec.add_assoc]) (by simp [wp_norm, hx21])
    (by simp [wp_norm]) ?_
  k_stepped10

theorem preAt_all : ∀ k, 1 ≤ k → k < 35 → PreAt k
  | 0, h, _ => absurd h (by omega)
  | 1, _, _ => preAt_1
  | 2, _, _ => preAt_2
  | 3, _, _ => preAt_3
  | 4, _, _ => preAt_4
  | 5, _, _ => preAt_5
  | 6, _, _ => preAt_6
  | 7, _, _ => preAt_7
  | 8, _, _ => preAt_8
  | 9, _, _ => preAt_9
  | 10, _, _ => preAt_10
  | 11, _, _ => preAt_11
  | 12, _, _ => preAt_12
  | 13, _, _ => preAt_13
  | 14, _, _ => preAt_14
  | 15, _, _ => preAt_15
  | 16, _, _ => preAt_16
  | 17, _, _ => preAt_17
  | 18, _, _ => preAt_18
  | 19, _, _ => preAt_19
  | 20, _, _ => preAt_20
  | 21, _, _ => preAt_21
  | 22, _, _ => preAt_22
  | 23, _, _ => preAt_23
  | 24, _, _ => preAt_24
  | 25, _, _ => preAt_25
  | 26, _, _ => preAt_26
  | 27, _, _ => preAt_27
  | 28, _, _ => preAt_28
  | 29, _, _ => preAt_29
  | 30, _, _ => preAt_30
  | 31, _, _ => preAt_31
  | 32, _, _ => preAt_32
  | 33, _, _ => preAt_33
  | 34, _, _ => preAt_34
  | k + 35, _, h => absurd h (by omega)

set_option maxHeartbeats 4000000 in
/-- The first call: its arguments were set by the address code. -/
theorem bl0 (s : State) (Q : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219274#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x234370#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 .lr = 0x219278#64 →
      s'.readReg64 .x0 = s.readReg64 .x0 → s'.readReg64 .x1 = s.readReg64 .x1 →
      s'.readReg64 .x2 = s.readReg64 .x2 → KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s' Q post) :
    SepWP Harness.Text.textProg target s Q post := by
  have hcode := tv_hasCode
  wp_sym_steps 1
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  k_stepped10

theorem keep_cs {a b : State} (h : CalleeSavedPreserved a b) : KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] a b :=
  KeepRegs.of_calleeSaved (by decide) h

theorem mc_loop (hmc : MemcpyOk) (ac bs : List (BitVec 8)) (hac : ac.length = 22)
    (hbs : bs.length = 2240) (sp bp : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop) :
    ∀ (n k : Nat) (s : State), k + n = 35 → 1 ≤ k →
    s.pc = BitVec.ofNat 64 (0x219268 + 16 * k) → s.status = .Running → s.spAligned = true →
    s.sp = sp → s.readReg64 (.gpr 23#5) = sp + 16#64 → s.readReg64 (.gpr 21#5) = bp →
    (∀ s' : State, s'.pc = 0x219498#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = sp → KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s' (((sp + 16#64) ↦ₛ (ac ++ vpre bs 35)) ∗
        ((sp + 598#64) ↦ₛ List.replicate 58 0#8) ∗ (bp ↦ₛ bs) ∗ F) post) →
    SepWP Harness.Text.textProg target s (((sp + 16#64) ↦ₛ (ac ++ vpre bs k)) ∗
        ((sp + BitVec.ofNat 64 (38 + 16 * k)) ↦ₛ List.replicate (618 - 16 * k) 0#8) ∗
        (bp ↦ₛ bs) ∗ F) post
  | 0, k, s, h, _, hpc, hrun, hal, hsp, _, _, hnext => by
    obtain rfl : k = 35 := by omega
    exact hnext s hpc hrun hal hsp ⟨fun _ _ => rfl, rfl, rfl⟩
  | n + 1, k, s, h, h1, hpc, hrun, hal, hsp, hx23, hx21, hnext => by
    refine preAt_all k h1 (by omega) s sp bp _ target post hpc hrun hal hsp hx23 hx21 ?_
    intro s1 h1pc h1run h1al h1sp h1lr h1x0 h1x1 h1x2 hk1
    refine mc_one hmc ac bs hac hbs k (by omega) s1 sp bp _ F target post h1pc h1run h1al h1lr
      h1x0 h1x1 h1x2 ?_
    intro sf hfpc hfrun hfal hfsp hcs
    have hkf := keep_cs hcs
    refine mc_loop hmc ac bs hac hbs sp bp F target post n (k + 1) sf (by omega) (by omega)
      ?_ hfrun hfal (hfsp.trans h1sp) ?_ ?_ ?_
    · rw [hfpc]; congr 1; omega
    · rw [hkf.1 23#5 (by decide), hk1.1 23#5 (by decide), hx23]
    · rw [hkf.1 21#5 (by decide), hk1.1 21#5 (by decide), hx21]
    · intro s' h'pc h'run h'al h'sp hk'
      exact hnext s' h'pc h'run h'al h'sp (hk1.trans (hkf.trans hk'))

/-- 0x219274 to 0x219498: all 35 values copied after ADRSc. -/
theorem mc_all (hmc : MemcpyOk) (ac bs : List (BitVec 8)) (hac : ac.length = 22)
    (hbs : bs.length = 2240) (s : State) (sp bp : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219274#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = sp) (hx23 : s.readReg64 (.gpr 23#5) = sp + 16#64)
    (hx21 : s.readReg64 (.gpr 21#5) = bp) (hx0 : s.readReg64 (.gpr 0#5) = sp + 38#64)
    (hx1 : s.readReg64 (.gpr 1#5) = bp + 22#64) (hx2 : s.readReg64 (.gpr 2#5) = 16#64)
    (hnext : ∀ s' : State, s'.pc = 0x219498#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = sp → KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s' (((sp + 16#64) ↦ₛ (ac ++ vpre bs 35)) ∗
        ((sp + 598#64) ↦ₛ List.replicate 58 0#8) ∗ (bp ↦ₛ bs) ∗ F) post) :
    SepWP Harness.Text.textProg target s (((sp + 16#64) ↦ₛ ac) ∗
        ((sp + 38#64) ↦ₛ List.replicate 618 0#8) ∗ (bp ↦ₛ bs) ∗ F) post := by
  refine Harness.Sha2.Sched.pre_eq (P' := ((sp + 16#64) ↦ₛ (ac ++ vpre bs 0)) ∗
      ((sp + BitVec.ofNat 64 (38 + 16 * 0)) ↦ₛ List.replicate (618 - 16 * 0) 0#8) ∗ (bp ↦ₛ bs) ∗ F)
    (by rw [vpre_zero, List.append_nil]) ?_
  refine bl0 s _ target post hpc hrun hal ?_
  intro s1 h1pc h1run h1al h1sp h1lr h1x0 h1x1 h1x2 hk1
  refine mc_one hmc ac bs hac hbs 0 (by omega) s1 sp bp 0x219278#64 F target post h1pc h1run h1al
    h1lr (by rw [h1x0]; exact hx0) (by rw [h1x1]; exact hx1) (by rw [h1x2]; exact hx2) ?_
  intro sf hfpc hfrun hfal hfsp hcs
  have hkf := keep_cs hcs
  refine mc_loop hmc ac bs hac hbs sp bp F target post 34 1 sf (by omega) (by omega)
    (by rw [hfpc]) hfrun hfal (hfsp.trans (h1sp.trans hsp)) ?_ ?_ ?_
  · rw [hkf.1 23#5 (by decide), hk1.1 23#5 (by decide), hx23]
  · rw [hkf.1 21#5 (by decide), hk1.1 21#5 (by decide), hx21]
  · intro s' h'pc h'run h'al h'sp hk'
    exact hnext s' h'pc h'run h'al h'sp (hk1.trans (hkf.trans hk'))

end Harness.Sha2.ThashVals16
