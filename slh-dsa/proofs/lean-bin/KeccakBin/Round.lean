/-
One Keccak round: the 152-instruction loop body (header `+0xb8` through `b.ne`), from lanes
held rotated at the header to the same layout holding `Ref.round` of them.
-/
import KeccakBin.Code
import KeccakBin.Rot
import KeccakBin.Ref
open Arm64 ProofLib KeccakBin.Code KeccakBin.Rot KeccakBin

namespace KeccakBin.Round

arm64_proof_prelude

theorem sepWP_of_pre_eq {prog : Program} {target_pc : BitVec 64}
    {s : State} {P P' : SepProp} {post : State → SepProp → Prop}
    (hP : P' = P) (h : SepWP prog target_pc s P' post) :
    SepWP prog target_pc s P post := by
  rw [← hP]; exact h

set_option maxHeartbeats 16000000 in
theorem round_step (s : State) (sp p t1 t2 t3 t4 lr rck : BitVec 64) (k : Nat)
    (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 : BitVec 64)
    (R : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e634#64) (hrun : s.status = .Running) (hsp : s.sp = sp) (hal : s.spAligned = true)
    (h5 : s.readReg64 .x5 = rotl l0 0)
    (h6 : s.readReg64 .x6 = rotl l1 20)
    (h18 : s.readReg64 .x18 = rotl l2 21)
    (h12 : s.readReg64 .x12 = rotl l3 43)
    (h21 : s.readReg64 .x21 = rotl l4 50)
    (h1 : s.readReg64 .x1 = rotl l5 36)
    (h17 : s.readReg64 .x17 = rotl l6 44)
    (h16 : s.readReg64 .x16 = rotl l7 61)
    (h22 : s.readReg64 .x22 = rotl l8 19)
    (h10 : s.readReg64 .x10 = rotl l10 63)
    (h14 : s.readReg64 .x14 = rotl l11 58)
    (h4 : s.readReg64 .x4 = rotl l12 39)
    (h2 : s.readReg64 .x2 = rotl l13 56)
    (h9 : s.readReg64 .x9 = rotl l14 46)
    (h24 : s.readReg64 .x24 = rotl l15 37)
    (h23 : s.readReg64 .x23 = rotl l16 28)
    (h20 : s.readReg64 .x20 = rotl l17 54)
    (h7 : s.readReg64 .x7 = rotl l18 49)
    (h3 : s.readReg64 .x3 = rotl l19 8)
    (h27 : s.readReg64 .x27 = rotl l20 2)
    (h26 : s.readReg64 .x26 = rotl l21 9)
    (h25 : s.readReg64 .x25 = rotl l22 25)
    (h28 : s.readReg64 .x28 = rotl l23 23)
    (h19 : s.readReg64 .x19 = rotl l24 62)
    (hpost : ∀ (s' : State) (t1' t2' t3' t4' v56 : BitVec 64),
      v56 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 9 0) 3 →
      s'.pc = (if (BitVec.ofNat 64 (8 * k) + 8#64 != 192#64) = true then 0x22e634#64 else 0x22e894#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = sp →
      s'.readReg64 .fp = s.readReg64 .fp → calleeSavedVRegs s' = calleeSavedVRegs s →
      s'.readReg64 .x5 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 0 0) 0 →
      s'.readReg64 .x6 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 1 0) 20 →
      s'.readReg64 .x18 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 2 0) 21 →
      s'.readReg64 .x12 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 3 0) 43 →
      s'.readReg64 .x21 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 4 0) 50 →
      s'.readReg64 .x1 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 5 0) 36 →
      s'.readReg64 .x17 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 6 0) 44 →
      s'.readReg64 .x16 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 7 0) 61 →
      s'.readReg64 .x22 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 8 0) 19 →
      s'.readReg64 .x10 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 10 0) 63 →
      s'.readReg64 .x14 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 11 0) 58 →
      s'.readReg64 .x4 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 12 0) 39 →
      s'.readReg64 .x2 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 13 0) 56 →
      s'.readReg64 .x9 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 14 0) 46 →
      s'.readReg64 .x24 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 15 0) 37 →
      s'.readReg64 .x23 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 16 0) 28 →
      s'.readReg64 .x20 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 17 0) 54 →
      s'.readReg64 .x7 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 18 0) 49 →
      s'.readReg64 .x3 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 19 0) 8 →
      s'.readReg64 .x27 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 20 0) 2 →
      s'.readReg64 .x26 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 21 0) 9 →
      s'.readReg64 .x25 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 22 0) 25 →
      s'.readReg64 .x28 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 23 0) 23 →
      s'.readReg64 .x19 = rotl ((Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 24 0) 62 →
      SepWP permuteProg target s'
        ((sp ↦₆₄ p) ∗ ((sp + 8#64) ↦₆₄ t1') ∗ ((sp + 16#64) ↦₆₄ t2') ∗ ((sp + 24#64) ↦₆₄ t3') ∗
         ((sp + 32#64) ↦₆₄ t4') ∗ ((sp + 40#64) ↦₆₄ (BitVec.ofNat 64 (8 * k) + 8#64)) ∗
         ((sp + 48#64) ↦₆₄ lr) ∗ ((sp + 56#64) ↦₆₄ v56) ∗
         ((0x204038#64 + BitVec.ofNat 64 (8 * k)) ↦₆₄ᵣ rck) ∗ R) post) :
    SepWP permuteProg target s
      ((sp ↦₆₄ p) ∗ ((sp + 8#64) ↦₆₄ t1) ∗ ((sp + 16#64) ↦₆₄ t2) ∗ ((sp + 24#64) ↦₆₄ t3) ∗
       ((sp + 32#64) ↦₆₄ t4) ∗ ((sp + 40#64) ↦₆₄ BitVec.ofNat 64 (8 * k)) ∗
       ((sp + 48#64) ↦₆₄ lr) ∗ ((sp + 56#64) ↦₆₄ rotl l9 3) ∗
       ((0x204038#64 + BitVec.ofNat 64 (8 * k)) ↦₆₄ᵣ rck) ∗ R)
      post := by
  have hcode := permuteProg_hasCode
  wp_sym_steps 151
  wp_sym_step
  refine sepWP_of_pre_eq ?heq (hpost _ ?t1 ?t2 ?t3 ?t4 ?v56 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  case heq => rfl
  all_goals (try simp only [Ref.round_getD_0, Ref.round_getD_1, Ref.round_getD_2, Ref.round_getD_3, Ref.round_getD_4, Ref.round_getD_5, Ref.round_getD_6, Ref.round_getD_7, Ref.round_getD_8, Ref.round_getD_9, Ref.round_getD_10, Ref.round_getD_11, Ref.round_getD_12, Ref.round_getD_13, Ref.round_getD_14, Ref.round_getD_15, Ref.round_getD_16, Ref.round_getD_17, Ref.round_getD_18, Ref.round_getD_19, Ref.round_getD_20, Ref.round_getD_21, Ref.round_getD_22, Ref.round_getD_23, Ref.round_getD_24])
  all_goals (try simp [wp_norm, hrun, hsp])
  all_goals (try lane_norm)
  all_goals (try simp (config := { decide := true }) only [setWidth_append_ushiftRight, rotateRight_eq_rotl, rotl_xor, rotl_and, rotl_not, rotl_rotl, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, rotl_zero])
  all_goals first
    | (rw [← hal]; simp only [State.spAligned, State.sp_setPC, State.sp_setMem, State.sp_setPState, State.sp_writeReg64_gpr])
    | (simp only [State.spAligned] at hal ⊢; simpa [wp_norm] using hal)

end KeccakBin.Round
