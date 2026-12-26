/-
The epilogue of the harness `permute`: 25 instructions from the loop exit through `ret`
(generated). Stores the 25 lanes through the saved state pointer, restores `x19..x30`, and pops the
frame.
-/
import Harness.Permute.Code
import KeccakBin.Rot
import KeccakBin.Round
open Arm64 ProofLib KeccakBin KeccakBin.Rot KeccakBin.Round Harness.Permute.Code

namespace Harness.Permute.Epilogue

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
theorem epilogue (s : State) (sp p : BitVec 64)
    (m0 m1 m2 m3 m4 m5 m6 m7 m8 m9 m10 m11 m12 m13 m14 m15 m16 m17 m18 m19 m20 m21 m22 m23 m24 : BitVec 64)
    (o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 o22 o23 o24 : BitVec 64)
    (v0 v16 v24 v32 v40 v80 v88 v96 v104 v112 v120 v128 v136 v144 v152 v160 v168 : BitVec 64)
    (R : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b1d0#64) (hrun : s.status = .Running) (hal : s.spAligned = true) (hsp : s.sp = sp)
    (h23 : s.readReg64 (.gpr 23#5) = rotl m0 0)
    (h11 : s.readReg64 (.gpr 11#5) = rotl m2 0)
    (h14 : s.readReg64 (.gpr 14#5) = rotl m3 0)
    (h30 : s.readReg64 (.gpr 30#5) = rotl m5 0)
    (h12 : s.readReg64 (.gpr 12#5) = rotl m6 0)
    (h4 : s.readReg64 (.gpr 4#5) = rotl m7 0)
    (h17 : s.readReg64 (.gpr 17#5) = rotl m8 0)
    (h2 : s.readReg64 (.gpr 2#5) = rotl m10 0)
    (h3 : s.readReg64 (.gpr 3#5) = rotl m11 0)
    (h24 : s.readReg64 (.gpr 24#5) = rotl m12 0)
    (h6 : s.readReg64 (.gpr 6#5) = rotl m14 0)
    (h18 : s.readReg64 (.gpr 18#5) = rotl m15 0)
    (h16 : s.readReg64 (.gpr 16#5) = rotl m16 0)
    (h5 : s.readReg64 (.gpr 5#5) = rotl m17 0)
    (h22 : s.readReg64 (.gpr 22#5) = rotl m18 0)
    (h20 : s.readReg64 (.gpr 20#5) = rotl m19 0)
    (h7 : s.readReg64 (.gpr 7#5) = rotl m20 0)
    (h15 : s.readReg64 (.gpr 15#5) = rotl m21 0)
    (h27 : s.readReg64 (.gpr 27#5) = rotl m22 0)
    (h26 : s.readReg64 (.gpr 26#5) = rotl m23 0)
    (h1 : s.readReg64 (.gpr 1#5) = rotl m24 0)
    (hpost : ∀ s' : State, s'.pc = v88 → s'.status = .Running → s'.sp = sp + 176#64 →
      s'.readReg64 (.gpr 19#5) = v168 →
      s'.readReg64 (.gpr 20#5) = v160 →
      s'.readReg64 (.gpr 21#5) = v152 →
      s'.readReg64 (.gpr 22#5) = v144 →
      s'.readReg64 (.gpr 23#5) = v136 →
      s'.readReg64 (.gpr 24#5) = v128 →
      s'.readReg64 (.gpr 25#5) = v120 →
      s'.readReg64 (.gpr 26#5) = v112 →
      s'.readReg64 (.gpr 27#5) = v104 →
      s'.readReg64 (.gpr 28#5) = v96 →
      s'.readReg64 (.gpr 29#5) = v80 →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP permuteProg target s' ((sp ↦₆₄ v0) ∗ ((sp + 8#64) ↦₆₄ p) ∗ ((sp + 16#64) ↦₆₄ v16) ∗ ((sp + 24#64) ↦₆₄ v24) ∗ ((sp + 32#64) ↦₆₄ v32) ∗ ((sp + 40#64) ↦₆₄ v40) ∗ ((sp + 48#64) ↦₆₄ (rotl m4 0)) ∗ ((sp + 56#64) ↦₆₄ (rotl m13 0)) ∗ ((sp + 64#64) ↦₆₄ (rotl m9 0)) ∗ ((sp + 72#64) ↦₆₄ (rotl m1 0)) ∗ ((sp + 80#64) ↦₆₄ v80) ∗ ((sp + 88#64) ↦₆₄ v88) ∗ ((sp + 96#64) ↦₆₄ v96) ∗ ((sp + 104#64) ↦₆₄ v104) ∗ ((sp + 112#64) ↦₆₄ v112) ∗ ((sp + 120#64) ↦₆₄ v120) ∗ ((sp + 128#64) ↦₆₄ v128) ∗ ((sp + 136#64) ↦₆₄ v136) ∗ ((sp + 144#64) ↦₆₄ v144) ∗ ((sp + 152#64) ↦₆₄ v152) ∗ ((sp + 160#64) ↦₆₄ v160) ∗ ((sp + 168#64) ↦₆₄ v168) ∗ (p ↦₆₄ m0) ∗ ((p + 8#64) ↦₆₄ m1) ∗ ((p + 16#64) ↦₆₄ m2) ∗ ((p + 24#64) ↦₆₄ m3) ∗ ((p + 32#64) ↦₆₄ m4) ∗ ((p + 40#64) ↦₆₄ m5) ∗ ((p + 48#64) ↦₆₄ m6) ∗ ((p + 56#64) ↦₆₄ m7) ∗ ((p + 64#64) ↦₆₄ m8) ∗ ((p + 72#64) ↦₆₄ m9) ∗ ((p + 80#64) ↦₆₄ m10) ∗ ((p + 88#64) ↦₆₄ m11) ∗ ((p + 96#64) ↦₆₄ m12) ∗ ((p + 104#64) ↦₆₄ m13) ∗ ((p + 112#64) ↦₆₄ m14) ∗ ((p + 120#64) ↦₆₄ m15) ∗ ((p + 128#64) ↦₆₄ m16) ∗ ((p + 136#64) ↦₆₄ m17) ∗ ((p + 144#64) ↦₆₄ m18) ∗ ((p + 152#64) ↦₆₄ m19) ∗ ((p + 160#64) ↦₆₄ m20) ∗ ((p + 168#64) ↦₆₄ m21) ∗ ((p + 176#64) ↦₆₄ m22) ∗ ((p + 184#64) ↦₆₄ m23) ∗ ((p + 192#64) ↦₆₄ m24) ∗ R) post) :
    SepWP permuteProg target s ((sp ↦₆₄ v0) ∗ ((sp + 8#64) ↦₆₄ p) ∗ ((sp + 16#64) ↦₆₄ v16) ∗ ((sp + 24#64) ↦₆₄ v24) ∗ ((sp + 32#64) ↦₆₄ v32) ∗ ((sp + 40#64) ↦₆₄ v40) ∗ ((sp + 48#64) ↦₆₄ (rotl m4 0)) ∗ ((sp + 56#64) ↦₆₄ (rotl m13 0)) ∗ ((sp + 64#64) ↦₆₄ (rotl m9 0)) ∗ ((sp + 72#64) ↦₆₄ (rotl m1 0)) ∗ ((sp + 80#64) ↦₆₄ v80) ∗ ((sp + 88#64) ↦₆₄ v88) ∗ ((sp + 96#64) ↦₆₄ v96) ∗ ((sp + 104#64) ↦₆₄ v104) ∗ ((sp + 112#64) ↦₆₄ v112) ∗ ((sp + 120#64) ↦₆₄ v120) ∗ ((sp + 128#64) ↦₆₄ v128) ∗ ((sp + 136#64) ↦₆₄ v136) ∗ ((sp + 144#64) ↦₆₄ v144) ∗ ((sp + 152#64) ↦₆₄ v152) ∗ ((sp + 160#64) ↦₆₄ v160) ∗ ((sp + 168#64) ↦₆₄ v168) ∗ (p ↦₆₄ o0) ∗ ((p + 8#64) ↦₆₄ o1) ∗ ((p + 16#64) ↦₆₄ o2) ∗ ((p + 24#64) ↦₆₄ o3) ∗ ((p + 32#64) ↦₆₄ o4) ∗ ((p + 40#64) ↦₆₄ o5) ∗ ((p + 48#64) ↦₆₄ o6) ∗ ((p + 56#64) ↦₆₄ o7) ∗ ((p + 64#64) ↦₆₄ o8) ∗ ((p + 72#64) ↦₆₄ o9) ∗ ((p + 80#64) ↦₆₄ o10) ∗ ((p + 88#64) ↦₆₄ o11) ∗ ((p + 96#64) ↦₆₄ o12) ∗ ((p + 104#64) ↦₆₄ o13) ∗ ((p + 112#64) ↦₆₄ o14) ∗ ((p + 120#64) ↦₆₄ o15) ∗ ((p + 128#64) ↦₆₄ o16) ∗ ((p + 136#64) ↦₆₄ o17) ∗ ((p + 144#64) ↦₆₄ o18) ∗ ((p + 152#64) ↦₆₄ o19) ∗ ((p + 160#64) ↦₆₄ o20) ∗ ((p + 168#64) ↦₆₄ o21) ∗ ((p + 176#64) ↦₆₄ o22) ∗ ((p + 184#64) ↦₆₄ o23) ∗ ((p + 192#64) ↦₆₄ o24) ∗ R) post := by
  have hcode := permuteProg_hasCode
  wp_sym_steps 25
  refine sepWP_of_pre_eq ?heq (hpost _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  case heq =>
    simp (config := { decide := true }) only [setWidth_append_ushiftRight, rotl_rotl, Nat.reduceAdd,
      Nat.reduceSub, Nat.reduceMod, rotl_zero]
  all_goals (simp [wp_norm, hrun])

end Harness.Permute.Epilogue
