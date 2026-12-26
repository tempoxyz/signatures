/-
`thash::<16>`'s output: the first 16 bytes of the squeezed block, extracted by NEON and stored
byte by byte (`0x22b640` to `0x22b748`).
-/
import Harness.Shake.Thash16Code
import Harness.Shake.Adrs
import Harness.Sponge.Finish
import Harness.Keep
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Adrs

namespace Harness.Shake.Thash16

arm64_proof_prelude

/-- The shift tables the extraction loads. -/
abbrev Tables2 : SepProp :=
  (0x2001f0#64 ↦₆₄ᵣ 0#64) ∗ (0x2001f8#64 ↦₆₄ᵣ 0xfffffffffffffff8#64) ∗
  (0x2001e0#64 ↦₆₄ᵣ 0xffffffffffffffe0#64) ∗ (0x2001e8#64 ↦₆₄ᵣ 0xffffffffffffffd8#64) ∗
  (0x200200#64 ↦₆₄ᵣ 0xffffffffffffffd0#64) ∗ (0x200208#64 ↦₆₄ᵣ 0xffffffffffffffc8#64) ∗
  (0x200280#64 ↦₆₄ᵣ 0xfffffffffffffff0#64) ∗ (0x200288#64 ↦₆₄ᵣ 0xffffffffffffffe8#64)

theorem app_lo (x y : BitVec 64) (i : Nat) (h : i < 64) (h' : i < 64 + 64) :
    (x ++ y)[i]'h' = y[i]'h := by
  rw [BitVec.getElem_append]; simp [h]

theorem app_hi (x y : BitVec 64) (i : Nat) (h : 64 ≤ i) (h2 : i - 64 < 64) (h' : i < 64 + 64) :
    (x ++ y)[i]'h' = x[i - 64]'h2 := by
  rw [BitVec.getElem_append]; simp [show ¬ i < 64 by omega]

theorem app_lo2 (x : BitVec 128) (y : BitVec (64 + 64)) (i : Nat) (h : i < 64 + 64)
    (h' : i < 128 + (64 + 64)) : (x ++ y)[i]'h' = y[i]'h := by
  rw [BitVec.getElem_append]; simp [h]

theorem getLsbD_app256 (x y : BitVec 128) (i : Nat) :
    @BitVec.getLsbD 256 (x ++ y) i = if i < 128 then y.getLsbD i else x.getLsbD (i - 128) :=
  BitVec.getLsbD_append

theorem getLsbD_app128 (x y : BitVec 64) (i : Nat) :
    @BitVec.getLsbD 128 (x ++ y) i = if i < 64 then y.getLsbD i else x.getLsbD (i - 64) :=
  BitVec.getLsbD_append

set_option hygiene false in
/-- A byte the SIMD extraction produces equals its specification, bit by bit. -/
macro "neon_byte" : tactic => `(tactic| (
  simp only [List.range', List.foldl_cons, List.foldl_nil, Nat.reduceMul, Nat.reduceAdd]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  iterate 8 (
    rcases i with _ | i
    · simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      first
        | simp [app_lo, app_hi]; done
        | simp [← BitVec.getLsbD_eq_getElem, getLsbD_app256, getLsbD_app128, BitVec.getLsbD_append,
            BitVec.getLsbD_setWidth])
  omega))

set_option maxHeartbeats 80000000 in
theorem out_raw (s : State) (out l0 l1 z0 z1 v29 v30 v22 v21 v20 v19 : BitVec 64)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b640#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = out)
    (hnext : ∀ (s' : State) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : BitVec 8) (z0' z1' : BitVec 64),
      d0 = l0.extractLsb' 0 8 →
      d1 = l0.extractLsb' 8 8 →
      d2 = l0.extractLsb' 16 8 →
      d3 = l0.extractLsb' 24 8 →
      d4 = l0.extractLsb' 32 8 →
      d5 = l0.extractLsb' 40 8 →
      d6 = l0.extractLsb' 48 8 →
      d7 = l0.extractLsb' 56 8 →
      d8 = l1.extractLsb' 0 8 →
      d9 = l1.extractLsb' 8 8 →
      d10 = l1.extractLsb' 16 8 →
      d11 = l1.extractLsb' 24 8 →
      d12 = l1.extractLsb' 32 8 →
      d13 = l1.extractLsb' 40 8 →
      d14 = l1.extractLsb' 48 8 →
      d15 = l1.extractLsb' 56 8 →
      s'.pc = v30 → s'.status = .Running → s'.sp = s.sp + 480#64 →
      s'.readReg64 (.gpr 19#5) = v19 → s'.readReg64 (.gpr 20#5) = v20 →
      s'.readReg64 (.gpr 21#5) = v21 → s'.readReg64 (.gpr 22#5) = v22 →
      s'.readReg64 Reg.fp = v29 →
      (∀ r ∈ [23#5, 24#5, 25#5, 26#5, 27#5, 28#5], s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
      (((s.sp + 224#64) ↦₆₄ l0) ∗ ((s.sp + 232#64) ↦₆₄ l1) ∗ Tables2 ∗
       (s.sp ↦₆₄ z0') ∗ ((s.sp + 8#64) ↦₆₄ z1') ∗
       ((s.sp + 432#64) ↦₆₄ v29) ∗ ((s.sp + 440#64) ↦₆₄ v30) ∗ ((s.sp + 448#64) ↦₆₄ v22) ∗
       ((s.sp + 456#64) ↦₆₄ v21) ∗ ((s.sp + 464#64) ↦₆₄ v20) ∗ ((s.sp + 472#64) ↦₆₄ v19) ∗
       (out ↦₈ d0) ∗
       ((out + 1#64) ↦₈ d1) ∗
       ((out + 2#64) ↦₈ d2) ∗
       ((out + 3#64) ↦₈ d3) ∗
       ((out + 4#64) ↦₈ d4) ∗
       ((out + 5#64) ↦₈ d5) ∗
       ((out + 6#64) ↦₈ d6) ∗
       ((out + 7#64) ↦₈ d7) ∗
       ((out + 8#64) ↦₈ d8) ∗
       ((out + 9#64) ↦₈ d9) ∗
       ((out + 10#64) ↦₈ d10) ∗
       ((out + 11#64) ↦₈ d11) ∗
       ((out + 12#64) ↦₈ d12) ∗
       ((out + 13#64) ↦₈ d13) ∗
       ((out + 14#64) ↦₈ d14) ∗
       ((out + 15#64) ↦₈ d15) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 224#64) ↦₆₄ l0) ∗ ((s.sp + 232#64) ↦₆₄ l1) ∗ Tables2 ∗
       (s.sp ↦₆₄ z0) ∗ ((s.sp + 8#64) ↦₆₄ z1) ∗
       ((s.sp + 432#64) ↦₆₄ v29) ∗ ((s.sp + 440#64) ↦₆₄ v30) ∗ ((s.sp + 448#64) ↦₆₄ v22) ∗
       ((s.sp + 456#64) ↦₆₄ v21) ∗ ((s.sp + 464#64) ↦₆₄ v20) ∗ ((s.sp + 472#64) ↦₆₄ v19) ∗
       (out ↦₈ c0) ∗
       ((out + 1#64) ↦₈ c1) ∗
       ((out + 2#64) ↦₈ c2) ∗
       ((out + 3#64) ↦₈ c3) ∗
       ((out + 4#64) ↦₈ c4) ∗
       ((out + 5#64) ↦₈ c5) ∗
       ((out + 6#64) ↦₈ c6) ∗
       ((out + 7#64) ↦₈ c7) ∗
       ((out + 8#64) ↦₈ c8) ∗
       ((out + 9#64) ↦₈ c9) ∗
       ((out + 10#64) ↦₈ c10) ∗
       ((out + 11#64) ↦₈ c11) ∗
       ((out + 12#64) ↦₈ c12) ∗
       ((out + 13#64) ↦₈ c13) ∗
       ((out + 14#64) ↦₈ c14) ∗
       ((out + 15#64) ↦₈ c15) ∗ F) post := by
  have hcode := thash16_hasCode
  simp only [Tables2]
  wp_sym_steps 67
  refine hnext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try simp [wp_norm, hrun]
  iterate 16 (· neon_byte)

end Harness.Shake.Thash16
