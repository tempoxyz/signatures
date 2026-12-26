/-
The epilogue: 46 instructions from the loop exit `+0x318` through `ret`. Rotates each lane back,
stores the 25 lanes through `[sp]`, reloads the callee-saved registers and `lr`, and pops the
frame.
-/
import KeccakBin.Round
open Arm64 ProofLib KeccakBin.Code KeccakBin.Rot KeccakBin KeccakBin.Round

namespace KeccakBin.Epilogue

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem epilogue (s : State) (sp p t1 t2 t3 t4 c lrv : BitVec 64)
    (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 m18 m19 m20 m21 m22 m23 m24 : BitVec 64)
    (o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24 : BitVec 64)
    (w28 w27 w26 w25 w24 w23 w22 w21 w20 w19 : BitVec 64)
    (R : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22e894#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (hsp : s.sp = sp)
    (hx5 : s.readReg64 .x5 = rotl m0 0)
    (hx6 : s.readReg64 .x6 = rotl m1 20)
    (hx18 : s.readReg64 .x18 = rotl m2 21)
    (hx12 : s.readReg64 .x12 = rotl m3 43)
    (hx21 : s.readReg64 .x21 = rotl m4 50)
    (hx1 : s.readReg64 .x1 = rotl m5 36)
    (hx17 : s.readReg64 .x17 = rotl m6 44)
    (hx16 : s.readReg64 .x16 = rotl m7 61)
    (hx22 : s.readReg64 .x22 = rotl m8 19)
    (hx10 : s.readReg64 .x10 = rotl m10 63)
    (hx14 : s.readReg64 .x14 = rotl m11 58)
    (hx4 : s.readReg64 .x4 = rotl m12 39)
    (hx2 : s.readReg64 .x2 = rotl m13 56)
    (hx9 : s.readReg64 .x9 = rotl m14 46)
    (hx24 : s.readReg64 .x24 = rotl m15 37)
    (hx23 : s.readReg64 .x23 = rotl m16 28)
    (hx20 : s.readReg64 .x20 = rotl m17 54)
    (hx7 : s.readReg64 .x7 = rotl m18 49)
    (hx3 : s.readReg64 .x3 = rotl m19 8)
    (hx27 : s.readReg64 .x27 = rotl m20 2)
    (hx26 : s.readReg64 .x26 = rotl m21 9)
    (hx25 : s.readReg64 .x25 = rotl m22 25)
    (hx28 : s.readReg64 .x28 = rotl m23 23)
    (hx19 : s.readReg64 .x19 = rotl m24 62)
    (hpost : ∀ s' : State, s'.pc = lrv → s'.status = .Running → s'.sp = sp + 144#64 →
      s'.readReg64 (.gpr 19#5) = w19 → s'.readReg64 (.gpr 20#5) = w20 → s'.readReg64 (.gpr 21#5) = w21 → s'.readReg64 (.gpr 22#5) = w22 → s'.readReg64 (.gpr 23#5) = w23 → s'.readReg64 (.gpr 24#5) = w24 → s'.readReg64 (.gpr 25#5) = w25 → s'.readReg64 (.gpr 26#5) = w26 → s'.readReg64 (.gpr 27#5) = w27 → s'.readReg64 (.gpr 28#5) = w28 →
      s'.readReg64 .fp = s.readReg64 .fp → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP permuteProg target s' ((sp ↦₆₄ p) ∗ ((sp + 8#64) ↦₆₄ t1) ∗ ((sp + 16#64) ↦₆₄ t2) ∗ ((sp + 24#64) ↦₆₄ t3) ∗ ((sp + 32#64) ↦₆₄ t4) ∗ ((sp + 40#64) ↦₆₄ c) ∗ ((sp + 48#64) ↦₆₄ lrv) ∗ ((sp + 56#64) ↦₆₄ (rotl m9 3)) ∗ ((sp + 64#64) ↦₆₄ w28) ∗ ((sp + 72#64) ↦₆₄ w27) ∗ ((sp + 80#64) ↦₆₄ w26) ∗ ((sp + 88#64) ↦₆₄ w25) ∗ ((sp + 96#64) ↦₆₄ w24) ∗ ((sp + 104#64) ↦₆₄ w23) ∗ ((sp + 112#64) ↦₆₄ w22) ∗ ((sp + 120#64) ↦₆₄ w21) ∗ ((sp + 128#64) ↦₆₄ w20) ∗ ((sp + 136#64) ↦₆₄ w19) ∗ (p ↦₆₄ m0) ∗ ((p + 8#64) ↦₆₄ m1) ∗ ((p + 16#64) ↦₆₄ m2) ∗ ((p + 24#64) ↦₆₄ m3) ∗ ((p + 32#64) ↦₆₄ m4) ∗ ((p + 40#64) ↦₆₄ m5) ∗ ((p + 48#64) ↦₆₄ m6) ∗ ((p + 56#64) ↦₆₄ m7) ∗ ((p + 64#64) ↦₆₄ m8) ∗ ((p + 72#64) ↦₆₄ m9) ∗ ((p + 80#64) ↦₆₄ m10) ∗ ((p + 88#64) ↦₆₄ m11) ∗ ((p + 96#64) ↦₆₄ m12) ∗ ((p + 104#64) ↦₆₄ m13) ∗ ((p + 112#64) ↦₆₄ m14) ∗ ((p + 120#64) ↦₆₄ m15) ∗ ((p + 128#64) ↦₆₄ m16) ∗ ((p + 136#64) ↦₆₄ m17) ∗ ((p + 144#64) ↦₆₄ m18) ∗ ((p + 152#64) ↦₆₄ m19) ∗ ((p + 160#64) ↦₆₄ m20) ∗ ((p + 168#64) ↦₆₄ m21) ∗ ((p + 176#64) ↦₆₄ m22) ∗ ((p + 184#64) ↦₆₄ m23) ∗ ((p + 192#64) ↦₆₄ m24) ∗ R) post) :
    SepWP permuteProg target s ((sp ↦₆₄ p) ∗ ((sp + 8#64) ↦₆₄ t1) ∗ ((sp + 16#64) ↦₆₄ t2) ∗ ((sp + 24#64) ↦₆₄ t3) ∗ ((sp + 32#64) ↦₆₄ t4) ∗ ((sp + 40#64) ↦₆₄ c) ∗ ((sp + 48#64) ↦₆₄ lrv) ∗ ((sp + 56#64) ↦₆₄ (rotl m9 3)) ∗ ((sp + 64#64) ↦₆₄ w28) ∗ ((sp + 72#64) ↦₆₄ w27) ∗ ((sp + 80#64) ↦₆₄ w26) ∗ ((sp + 88#64) ↦₆₄ w25) ∗ ((sp + 96#64) ↦₆₄ w24) ∗ ((sp + 104#64) ↦₆₄ w23) ∗ ((sp + 112#64) ↦₆₄ w22) ∗ ((sp + 120#64) ↦₆₄ w21) ∗ ((sp + 128#64) ↦₆₄ w20) ∗ ((sp + 136#64) ↦₆₄ w19) ∗ (p ↦₆₄ o0) ∗ ((p + 8#64) ↦₆₄ o1) ∗ ((p + 16#64) ↦₆₄ o2) ∗ ((p + 24#64) ↦₆₄ o3) ∗ ((p + 32#64) ↦₆₄ o4) ∗ ((p + 40#64) ↦₆₄ o5) ∗ ((p + 48#64) ↦₆₄ o6) ∗ ((p + 56#64) ↦₆₄ o7) ∗ ((p + 64#64) ↦₆₄ o8) ∗ ((p + 72#64) ↦₆₄ o9) ∗ ((p + 80#64) ↦₆₄ o10) ∗ ((p + 88#64) ↦₆₄ o11) ∗ ((p + 96#64) ↦₆₄ o12) ∗ ((p + 104#64) ↦₆₄ o13) ∗ ((p + 112#64) ↦₆₄ o14) ∗ ((p + 120#64) ↦₆₄ o15) ∗ ((p + 128#64) ↦₆₄ o16) ∗ ((p + 136#64) ↦₆₄ o17) ∗ ((p + 144#64) ↦₆₄ o18) ∗ ((p + 152#64) ↦₆₄ o19) ∗ ((p + 160#64) ↦₆₄ o20) ∗ ((p + 168#64) ↦₆₄ o21) ∗ ((p + 176#64) ↦₆₄ o22) ∗ ((p + 184#64) ↦₆₄ o23) ∗ ((p + 192#64) ↦₆₄ o24) ∗ R) post := by
  have hcode := permuteProg_hasCode
  wp_sym_steps 46
  refine sepWP_of_pre_eq ?heq (hpost _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  case heq =>
    simp (config := { decide := true }) only [setWidth_append_ushiftRight, rotl_rotl, Nat.reduceAdd, Nat.reduceSub,
      Nat.reduceMod, rotl_zero]
  all_goals (simp [wp_norm, hrun])
