/-
The prologue of the harness `permute`: 24 instructions from entry to the loop header
(generated). Opens the 176-byte frame, spills `x19..x30`, saves the state pointer, and loads
the 25 lanes into the header layout.
-/
import Harness.Permute.Code
import KeccakBin.Rot
import KeccakBin.Round
open Arm64 ProofLib KeccakBin KeccakBin.Rot KeccakBin.Round Harness.Permute.Code

namespace Harness.Permute.Prologue

arm64_proof_prelude

/-- `sub sp, sp, #0xb0` keeps `sp` 16-byte aligned. -/
theorem aligned_sub (x : BitVec 64) (h : (x &&& 15#64 == 0#64) = true) :
    ((x - 176#64) &&& 15#64 == 0#64) = true := by
  have e : ∀ y : BitVec 64, (y &&& 15#64).toNat = y.toNat % 16 := fun y => by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod y.toNat 4
  simp only [beq_iff_eq, ← BitVec.toNat_inj, e, BitVec.toNat_sub, BitVec.toNat_ofNat] at *
  omega

set_option maxHeartbeats 16000000 in
theorem prologue (s : State) (p b : BitVec 64)
    (l0 l1 l2 l3 l4 l5 l6 l7 l8 l9 l10 l11 l12 l13 l14 l15 l16 l17 l18 l19 l20 l21 l22 l23 l24 : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 w16 w17 w18 w19 w20 w21 : BitVec 64)
    (R : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22af0c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hb : b = s.sp - 176#64) (hx0 : s.readReg64 (.gpr 0#5) = p)
    (hpost : ∀ (s' : State) (v0 v8 v16 v24 v32 v40 v48 v56 v64 v72 v80 v88 v96 v104 v112 v120 v128 v136 v144 v152 v160 v168 : BitVec 64),
      v0 = w0 → v8 = p → v16 = w2 → v24 = w3 → v32 = w4 → v40 = w5 → v48 = rotl l4 0 → v56 = rotl l13 0 → v64 = rotl l9 0 → v72 = rotl l1 0 → v80 = s.readReg64 (.gpr 29#5) → v88 = s.readReg64 (.gpr 30#5) → v96 = s.readReg64 (.gpr 28#5) → v104 = s.readReg64 (.gpr 27#5) → v112 = s.readReg64 (.gpr 26#5) → v120 = s.readReg64 (.gpr 25#5) → v128 = s.readReg64 (.gpr 24#5) → v136 = s.readReg64 (.gpr 23#5) → v144 = s.readReg64 (.gpr 22#5) → v152 = s.readReg64 (.gpr 21#5) → v160 = s.readReg64 (.gpr 20#5) → v168 = s.readReg64 (.gpr 19#5) →
      s'.pc = 0x22af6c#64 → s'.status = .Running → s'.spAligned = true → s'.sp = b →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      s'.readReg64 (.gpr 23#5) = rotl l0 0 →
      s'.readReg64 (.gpr 11#5) = rotl l2 0 →
      s'.readReg64 (.gpr 14#5) = rotl l3 0 →
      s'.readReg64 (.gpr 30#5) = rotl l5 0 →
      s'.readReg64 (.gpr 12#5) = rotl l6 0 →
      s'.readReg64 (.gpr 4#5) = rotl l7 0 →
      s'.readReg64 (.gpr 17#5) = rotl l8 0 →
      s'.readReg64 (.gpr 2#5) = rotl l10 0 →
      s'.readReg64 (.gpr 3#5) = rotl l11 0 →
      s'.readReg64 (.gpr 24#5) = rotl l12 0 →
      s'.readReg64 (.gpr 6#5) = rotl l14 0 →
      s'.readReg64 (.gpr 18#5) = rotl l15 0 →
      s'.readReg64 (.gpr 16#5) = rotl l16 0 →
      s'.readReg64 (.gpr 5#5) = rotl l17 0 →
      s'.readReg64 (.gpr 22#5) = rotl l18 0 →
      s'.readReg64 (.gpr 20#5) = rotl l19 0 →
      s'.readReg64 (.gpr 7#5) = rotl l20 0 →
      s'.readReg64 (.gpr 15#5) = rotl l21 0 →
      s'.readReg64 (.gpr 27#5) = rotl l22 0 →
      s'.readReg64 (.gpr 26#5) = rotl l23 0 →
      s'.readReg64 (.gpr 1#5) = rotl l24 0 →
      s'.readReg64 (.gpr 21#5) = 0#64 →
      SepWP permuteProg target s' ((b ↦₆₄ v0) ∗ ((b + 8#64) ↦₆₄ v8) ∗ ((b + 16#64) ↦₆₄ v16) ∗ ((b + 24#64) ↦₆₄ v24) ∗ ((b + 32#64) ↦₆₄ v32) ∗ ((b + 40#64) ↦₆₄ v40) ∗ ((b + 48#64) ↦₆₄ v48) ∗ ((b + 56#64) ↦₆₄ v56) ∗ ((b + 64#64) ↦₆₄ v64) ∗ ((b + 72#64) ↦₆₄ v72) ∗ ((b + 80#64) ↦₆₄ v80) ∗ ((b + 88#64) ↦₆₄ v88) ∗ ((b + 96#64) ↦₆₄ v96) ∗ ((b + 104#64) ↦₆₄ v104) ∗ ((b + 112#64) ↦₆₄ v112) ∗ ((b + 120#64) ↦₆₄ v120) ∗ ((b + 128#64) ↦₆₄ v128) ∗ ((b + 136#64) ↦₆₄ v136) ∗ ((b + 144#64) ↦₆₄ v144) ∗ ((b + 152#64) ↦₆₄ v152) ∗ ((b + 160#64) ↦₆₄ v160) ∗ ((b + 168#64) ↦₆₄ v168) ∗ (p ↦₆₄ l0) ∗ ((p + 8#64) ↦₆₄ l1) ∗ ((p + 16#64) ↦₆₄ l2) ∗ ((p + 24#64) ↦₆₄ l3) ∗ ((p + 32#64) ↦₆₄ l4) ∗ ((p + 40#64) ↦₆₄ l5) ∗ ((p + 48#64) ↦₆₄ l6) ∗ ((p + 56#64) ↦₆₄ l7) ∗ ((p + 64#64) ↦₆₄ l8) ∗ ((p + 72#64) ↦₆₄ l9) ∗ ((p + 80#64) ↦₆₄ l10) ∗ ((p + 88#64) ↦₆₄ l11) ∗ ((p + 96#64) ↦₆₄ l12) ∗ ((p + 104#64) ↦₆₄ l13) ∗ ((p + 112#64) ↦₆₄ l14) ∗ ((p + 120#64) ↦₆₄ l15) ∗ ((p + 128#64) ↦₆₄ l16) ∗ ((p + 136#64) ↦₆₄ l17) ∗ ((p + 144#64) ↦₆₄ l18) ∗ ((p + 152#64) ↦₆₄ l19) ∗ ((p + 160#64) ↦₆₄ l20) ∗ ((p + 168#64) ↦₆₄ l21) ∗ ((p + 176#64) ↦₆₄ l22) ∗ ((p + 184#64) ↦₆₄ l23) ∗ ((p + 192#64) ↦₆₄ l24) ∗ R) post) :
    SepWP permuteProg target s ((b ↦₆₄ w0) ∗ ((b + 8#64) ↦₆₄ w1) ∗ ((b + 16#64) ↦₆₄ w2) ∗ ((b + 24#64) ↦₆₄ w3) ∗ ((b + 32#64) ↦₆₄ w4) ∗ ((b + 40#64) ↦₆₄ w5) ∗ ((b + 48#64) ↦₆₄ w6) ∗ ((b + 56#64) ↦₆₄ w7) ∗ ((b + 64#64) ↦₆₄ w8) ∗ ((b + 72#64) ↦₆₄ w9) ∗ ((b + 80#64) ↦₆₄ w10) ∗ ((b + 88#64) ↦₆₄ w11) ∗ ((b + 96#64) ↦₆₄ w12) ∗ ((b + 104#64) ↦₆₄ w13) ∗ ((b + 112#64) ↦₆₄ w14) ∗ ((b + 120#64) ↦₆₄ w15) ∗ ((b + 128#64) ↦₆₄ w16) ∗ ((b + 136#64) ↦₆₄ w17) ∗ ((b + 144#64) ↦₆₄ w18) ∗ ((b + 152#64) ↦₆₄ w19) ∗ ((b + 160#64) ↦₆₄ w20) ∗ ((b + 168#64) ↦₆₄ w21) ∗ (p ↦₆₄ l0) ∗ ((p + 8#64) ↦₆₄ l1) ∗ ((p + 16#64) ↦₆₄ l2) ∗ ((p + 24#64) ↦₆₄ l3) ∗ ((p + 32#64) ↦₆₄ l4) ∗ ((p + 40#64) ↦₆₄ l5) ∗ ((p + 48#64) ↦₆₄ l6) ∗ ((p + 56#64) ↦₆₄ l7) ∗ ((p + 64#64) ↦₆₄ l8) ∗ ((p + 72#64) ↦₆₄ l9) ∗ ((p + 80#64) ↦₆₄ l10) ∗ ((p + 88#64) ↦₆₄ l11) ∗ ((p + 96#64) ↦₆₄ l12) ∗ ((p + 104#64) ↦₆₄ l13) ∗ ((p + 112#64) ↦₆₄ l14) ∗ ((p + 120#64) ↦₆₄ l15) ∗ ((p + 128#64) ↦₆₄ l16) ∗ ((p + 136#64) ↦₆₄ l17) ∗ ((p + 144#64) ↦₆₄ l18) ∗ ((p + 152#64) ↦₆₄ l19) ∗ ((p + 160#64) ↦₆₄ l20) ∗ ((p + 168#64) ↦₆₄ l21) ∗ ((p + 176#64) ↦₆₄ l22) ∗ ((p + 184#64) ↦₆₄ l23) ∗ ((p + 192#64) ↦₆₄ l24) ∗ R) post := by
  subst hb
  have hcode := permuteProg_hasCode
  wp_sym_steps 24
  refine sepWP_of_pre_eq ?heq (hpost _ ?v0 ?v8 ?v16 ?v24 ?v32 ?v40 ?v48 ?v56 ?v64 ?v72 ?v80 ?v88 ?v96 ?v104 ?v112 ?v120 ?v128 ?v136 ?v144 ?v152 ?v160 ?v168 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  case heq => rfl
  case refine_25 =>
    have h0 : (s.sp &&& 15#64 == 0#64) = true := hal
    have key : ∀ x : BitVec 64, x = s.sp - 176#64 → (x &&& 15#64 == 0#64) = true :=
      fun x hx => hx ▸ aligned_sub _ h0
    unfold State.spAligned
    apply key
    simp [wp_norm]
  all_goals (try simp [wp_norm, hrun, hx0])
  all_goals (try simp (config := { decide := true }) only [setWidth_append_ushiftRight, Nat.reduceSub, rotl_zero])
  all_goals (try rfl)

end Harness.Permute.Prologue
