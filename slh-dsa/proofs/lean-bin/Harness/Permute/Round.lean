/-
One Keccak round: the 153-instruction loop body of the harness `permute`, from lanes
held at the loop header to the same layout holding `Ref.round` of them (generated).
-/
import Harness.Permute.Code
import KeccakBin.Rot
import KeccakBin.Round
open Arm64 ProofLib KeccakBin KeccakBin.Rot KeccakBin.Round Harness.Permute.Code

namespace Harness.Permute.Round

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem round_step (s : State) (sp rck : BitVec 64) (k : Nat)
    (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 : BitVec 64)
    (t16 t24 t32 t40 : BitVec 64)
    (R : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22af6c#64) (hrun : s.status = .Running) (hsp : s.sp = sp) (hal : s.spAligned = true)
    (h23 : s.readReg64 (.gpr 23#5) = rotl l0 0)
    (h11 : s.readReg64 (.gpr 11#5) = rotl l2 0)
    (h14 : s.readReg64 (.gpr 14#5) = rotl l3 0)
    (h30 : s.readReg64 (.gpr 30#5) = rotl l5 0)
    (h12 : s.readReg64 (.gpr 12#5) = rotl l6 0)
    (h4 : s.readReg64 (.gpr 4#5) = rotl l7 0)
    (h17 : s.readReg64 (.gpr 17#5) = rotl l8 0)
    (h2 : s.readReg64 (.gpr 2#5) = rotl l10 0)
    (h3 : s.readReg64 (.gpr 3#5) = rotl l11 0)
    (h24 : s.readReg64 (.gpr 24#5) = rotl l12 0)
    (h6 : s.readReg64 (.gpr 6#5) = rotl l14 0)
    (h18 : s.readReg64 (.gpr 18#5) = rotl l15 0)
    (h16 : s.readReg64 (.gpr 16#5) = rotl l16 0)
    (h5 : s.readReg64 (.gpr 5#5) = rotl l17 0)
    (h22 : s.readReg64 (.gpr 22#5) = rotl l18 0)
    (h20 : s.readReg64 (.gpr 20#5) = rotl l19 0)
    (h7 : s.readReg64 (.gpr 7#5) = rotl l20 0)
    (h15 : s.readReg64 (.gpr 15#5) = rotl l21 0)
    (h27 : s.readReg64 (.gpr 27#5) = rotl l22 0)
    (h26 : s.readReg64 (.gpr 26#5) = rotl l23 0)
    (h1 : s.readReg64 (.gpr 1#5) = rotl l24 0)
    (hcnt : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (8 * k))
    (hpost : ∀ (s' : State) (t16' t24' t32' t40' v48 v56 v64 v72 : BitVec 64),
      v48 = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 4 0) 0 →
      v56 = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 13 0) 0 →
      v64 = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 9 0) 0 →
      v72 = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 1 0) 0 →
      s'.pc = (if (BitVec.ofNat 64 (8 * k) + 8#64 != 192#64) = true then 0x22af6c#64 else 0x22b1d0#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = sp →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      s'.readReg64 (.gpr 23#5) = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 0 0) 0 →
      s'.readReg64 (.gpr 11#5) = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 2 0) 0 →
      s'.readReg64 (.gpr 14#5) = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 3 0) 0 →
      s'.readReg64 (.gpr 30#5) = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 5 0) 0 →
      s'.readReg64 (.gpr 12#5) = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 6 0) 0 →
      s'.readReg64 (.gpr 4#5) = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 7 0) 0 →
      s'.readReg64 (.gpr 17#5) = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 8 0) 0 →
      s'.readReg64 (.gpr 2#5) = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 10 0) 0 →
      s'.readReg64 (.gpr 3#5) = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 11 0) 0 →
      s'.readReg64 (.gpr 24#5) = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 12 0) 0 →
      s'.readReg64 (.gpr 6#5) = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 14 0) 0 →
      s'.readReg64 (.gpr 18#5) = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 15 0) 0 →
      s'.readReg64 (.gpr 16#5) = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 16 0) 0 →
      s'.readReg64 (.gpr 5#5) = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 17 0) 0 →
      s'.readReg64 (.gpr 22#5) = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 18 0) 0 →
      s'.readReg64 (.gpr 20#5) = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 19 0) 0 →
      s'.readReg64 (.gpr 7#5) = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 20 0) 0 →
      s'.readReg64 (.gpr 15#5) = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 21 0) 0 →
      s'.readReg64 (.gpr 27#5) = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 22 0) 0 →
      s'.readReg64 (.gpr 26#5) = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 23 0) 0 →
      s'.readReg64 (.gpr 1#5) = rotl ((KeccakBin.Ref.round [l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12, l13, l14, l15, l16, l17, l18, l19, l20, l21, l22, l23, l24] rck).getD 24 0) 0 →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (8 * k) + 8#64 →
      SepWP permuteProg target s' (((sp + 16#64) ↦₆₄ t16') ∗ ((sp + 24#64) ↦₆₄ t24') ∗ ((sp + 32#64) ↦₆₄ t32') ∗ ((sp + 40#64) ↦₆₄ t40') ∗ ((sp + 48#64) ↦₆₄ v48) ∗ ((sp + 56#64) ↦₆₄ v56) ∗ ((sp + 64#64) ↦₆₄ v64) ∗ ((sp + 72#64) ↦₆₄ v72) ∗ ((0x200a88#64 + BitVec.ofNat 64 (8 * k)) ↦₆₄ᵣ rck) ∗ R) post) :
    SepWP permuteProg target s (((sp + 16#64) ↦₆₄ t16) ∗ ((sp + 24#64) ↦₆₄ t24) ∗ ((sp + 32#64) ↦₆₄ t32) ∗ ((sp + 40#64) ↦₆₄ t40) ∗ ((sp + 48#64) ↦₆₄ rotl l4 0) ∗ ((sp + 56#64) ↦₆₄ rotl l13 0) ∗ ((sp + 64#64) ↦₆₄ rotl l9 0) ∗ ((sp + 72#64) ↦₆₄ rotl l1 0) ∗ ((0x200a88#64 + BitVec.ofNat 64 (8 * k)) ↦₆₄ᵣ rck) ∗ R) post := by
  have hcode := permuteProg_hasCode
  wp_sym_steps 152
  wp_sym_step
  refine sepWP_of_pre_eq ?heq (hpost _ ?t16 ?t24 ?t32 ?t40 ?v48 ?v56 ?v64 ?v72 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  case heq => rfl
  all_goals (try simp only [KeccakBin.Ref.round_getD_0, KeccakBin.Ref.round_getD_1, KeccakBin.Ref.round_getD_2, KeccakBin.Ref.round_getD_3, KeccakBin.Ref.round_getD_4, KeccakBin.Ref.round_getD_5, KeccakBin.Ref.round_getD_6, KeccakBin.Ref.round_getD_7, KeccakBin.Ref.round_getD_8, KeccakBin.Ref.round_getD_9, KeccakBin.Ref.round_getD_10, KeccakBin.Ref.round_getD_11, KeccakBin.Ref.round_getD_12, KeccakBin.Ref.round_getD_13, KeccakBin.Ref.round_getD_14, KeccakBin.Ref.round_getD_15, KeccakBin.Ref.round_getD_16, KeccakBin.Ref.round_getD_17, KeccakBin.Ref.round_getD_18, KeccakBin.Ref.round_getD_19, KeccakBin.Ref.round_getD_20, KeccakBin.Ref.round_getD_21, KeccakBin.Ref.round_getD_22, KeccakBin.Ref.round_getD_23, KeccakBin.Ref.round_getD_24])
  all_goals (try simp [wp_norm, hrun, hsp])
  all_goals (try lane_norm)
  all_goals (try simp (config := { decide := true }) only [setWidth_append_ushiftRight, rotateRight_eq_rotl, rotl_xor, rotl_and, rotl_not, rotl_rotl, Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, rotl_zero])
  all_goals first
    | rfl
    | (rw [← hal]; simp only [State.spAligned, State.sp_setPC, State.sp_setMem, State.sp_setPState,
        State.sp_writeReg64_gpr])
    | (simp only [State.spAligned] at hal ⊢; simpa [wp_norm] using hal)

end Harness.Permute.Round
