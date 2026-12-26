/-
`xmss_pk_from_sig::<32>`'s outer-loop head (`0x2315c0` to `0x231710`): the bounds checks, the
signature chunk's 32 bytes into `sp + 304`, and the digit into `w23`.
-/
import Harness.Shake.Xpk32Code
import Harness.Shake.Thash32Ok
import Harness.Shake.Xpk16Load
import Harness.Keep
open Arm64 ProofLib KeccakBin KeccakBin.Round
open Harness.Shake.Xpk16 (pk8 unpack_pk8)

namespace Harness.Shake.Xpk32

arm64_proof_prelude

theorem bytes32 (x : BitVec 64) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 : BitVec 8) :
    (x ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31]) =
     ((x ↦₈ d0) ∗
      ((x + 1#64) ↦₈ d1) ∗
      ((x + 2#64) ↦₈ d2) ∗
      ((x + 3#64) ↦₈ d3) ∗
      ((x + 4#64) ↦₈ d4) ∗
      ((x + 5#64) ↦₈ d5) ∗
      ((x + 6#64) ↦₈ d6) ∗
      ((x + 7#64) ↦₈ d7) ∗
      ((x + 8#64) ↦₈ d8) ∗
      ((x + 9#64) ↦₈ d9) ∗
      ((x + 10#64) ↦₈ d10) ∗
      ((x + 11#64) ↦₈ d11) ∗
      ((x + 12#64) ↦₈ d12) ∗
      ((x + 13#64) ↦₈ d13) ∗
      ((x + 14#64) ↦₈ d14) ∗
      ((x + 15#64) ↦₈ d15) ∗
      ((x + 16#64) ↦₈ d16) ∗
      ((x + 17#64) ↦₈ d17) ∗
      ((x + 18#64) ↦₈ d18) ∗
      ((x + 19#64) ↦₈ d19) ∗
      ((x + 20#64) ↦₈ d20) ∗
      ((x + 21#64) ↦₈ d21) ∗
      ((x + 22#64) ↦₈ d22) ∗
      ((x + 23#64) ↦₈ d23) ∗
      ((x + 24#64) ↦₈ d24) ∗
      ((x + 25#64) ↦₈ d25) ∗
      ((x + 26#64) ↦₈ d26) ∗
      ((x + 27#64) ↦₈ d27) ∗
      ((x + 28#64) ↦₈ d28) ∗
      ((x + 29#64) ↦₈ d29) ∗
      ((x + 30#64) ↦₈ d30) ∗
      ((x + 31#64) ↦₈ d31)) := by
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd]

theorem quad_bytes (a : BitVec 64) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 : BitVec 8) :
    ((a ↦₆₄ pk8 d0 d1 d2 d3 d4 d5 d6 d7) ∗ ((a + 8#64) ↦₆₄ pk8 d8 d9 d10 d11 d12 d13 d14 d15) ∗
      ((a + 16#64) ↦₆₄ pk8 d16 d17 d18 d19 d20 d21 d22 d23) ∗ ((a + 24#64) ↦₆₄ pk8 d24 d25 d26 d27 d28 d29 d30 d31)) =
      (a ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31]) := by
  rw [pointsTo64_eq_pointsToBytes, pointsTo64_eq_pointsToBytes, pointsTo64_eq_pointsToBytes,
    pointsTo64_eq_pointsToBytes, unpack_pk8, unpack_pk8, unpack_pk8, unpack_pk8,
    show [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31] =
      [d0, d1, d2, d3, d4, d5, d6, d7] ++ ([d8, d9, d10, d11, d12, d13, d14, d15] ++
        ([d16, d17, d18, d19, d20, d21, d22, d23] ++ [d24, d25, d26, d27, d28, d29, d30, d31])) from rfl,
    pointsToBytes_append, pointsToBytes_append, pointsToBytes_append]
  simp only [List.length_cons, List.length_nil, BitVec.add_assoc, BitVec.reduceAdd]
  rfl

theorem shl5 (c : Nat) (h : c < 2 ^ 32) : BitVec.ofNat 64 c <<< 5 = BitVec.ofNat 64 (32 * c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.reducePow]; omega

/-- The registers the load leaves alone. -/
abbrev KD : List (BitVec 5) := [19#5, 21#5, 22#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x2315c0` to the chain loop (`0x231794`) or, for digit 15, straight to the copy (`0x231714`). -/
theorem sload (s : State) (sigp dp z0 z1 z2 z3 : BitVec 64) (i lim d : Nat)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 : BitVec 8)
    (hi : i < lim) (hlim : lim < 2 ^ 32) (hd : d < 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2315c0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 i)
    (hnext : ∀ s' : State, s'.pc = (if 14 < d then 0x231714#64 else 0x231794#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 d → KeepRegs KD s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 40#64) ↦₆₄ dp) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 lim) ∗
         ((s.sp + 56#64) ↦₆₄ sigp) ∗
         ((s.sp + 304#64) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31]) ∗
         ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 d) ∗
         ((sigp + BitVec.ofNat 64 i <<< 5) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31]) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 40#64) ↦₆₄ dp) ∗ ((s.sp + 48#64) ↦₆₄ BitVec.ofNat 64 lim) ∗
       ((s.sp + 56#64) ↦₆₄ sigp) ∗ ((s.sp + 304#64) ↦₆₄ z0) ∗ ((s.sp + 312#64) ↦₆₄ z1) ∗
       ((s.sp + 320#64) ↦₆₄ z2) ∗ ((s.sp + 328#64) ↦₆₄ z3) ∗
       ((dp + BitVec.ofNat 64 i <<< 2) ↦₃₂ BitVec.ofNat 32 d) ∗
       ((sigp + BitVec.ofNat 64 i <<< 5) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31]) ∗ F) post := by
  have hcode := xpk32_hasCode
  have hne : (BitVec.ofNat 64 i == BitVec.ofNat 64 lim) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  have hule : (BitVec.ofNat 32 d).ule 14#32 = decide (d ≤ 14) := by
    simp only [BitVec.ule, BitVec.toNat_ofNat]; congr 1; simp; omega
  have hne2 : (BitVec.ofNat 64 i == 0x100000000#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  rw [bytes32]
  wp_sym_steps 85
  try rw [hule]
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [← quad_bytes, bytes32]
    simp only [pk8, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  · by_cases h : 14 < d
    · simp [wp_norm, h, show ¬ d ≤ 14 by omega]
    · simp [wp_norm, h, show d ≤ 14 by omega]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq; simp; omega
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [KD, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Xpk32
