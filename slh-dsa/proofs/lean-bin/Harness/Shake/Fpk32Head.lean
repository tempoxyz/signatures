/-
`fors_pk_from_sig::<32>`'s climb head (`0x230c30`): the path bounds check, the 32-byte path block
gathered into `sp + 0x160`, the level's address at `sp + 0x180`.
-/
import Harness.Shake.Fpk32Arith
import Harness.Shake.Fpk32Code
import Harness.Shake.Xmss16Wots
import Harness.Shake.Climb32
import Harness.Shake.Climb16
import Harness.Shake.Xpk16Load
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Adrs Harness.Shake.Xmss16

namespace Harness.Shake.Fpk32

arm64_proof_prelude

theorem pt64b (a e : BitVec 64) (l : List (BitVec 8)) (h : unpack64 e = l) :
    (a ↦₆₄ e) = (a ↦ₛ l) := by rw [pointsTo64_eq_pointsToBytes, h]

theorem bytes32 (x : BitVec 64) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 : BitVec 8) :
    (x ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31]) =
     ((x ↦₈ d0) ∗ ((x + 1#64) ↦₈ d1) ∗ ((x + 2#64) ↦₈ d2) ∗ ((x + 3#64) ↦₈ d3) ∗
      ((x + 4#64) ↦₈ d4) ∗ ((x + 5#64) ↦₈ d5) ∗ ((x + 6#64) ↦₈ d6) ∗ ((x + 7#64) ↦₈ d7) ∗
      ((x + 8#64) ↦₈ d8) ∗ ((x + 9#64) ↦₈ d9) ∗ ((x + 10#64) ↦₈ d10) ∗ ((x + 11#64) ↦₈ d11) ∗
      ((x + 12#64) ↦₈ d12) ∗ ((x + 13#64) ↦₈ d13) ∗ ((x + 14#64) ↦₈ d14) ∗ ((x + 15#64) ↦₈ d15) ∗
      ((x + 16#64) ↦₈ d16) ∗ ((x + 17#64) ↦₈ d17) ∗ ((x + 18#64) ↦₈ d18) ∗ ((x + 19#64) ↦₈ d19) ∗
      ((x + 20#64) ↦₈ d20) ∗ ((x + 21#64) ↦₈ d21) ∗ ((x + 22#64) ↦₈ d22) ∗ ((x + 23#64) ↦₈ d23) ∗
      ((x + 24#64) ↦₈ d24) ∗ ((x + 25#64) ↦₈ d25) ∗ ((x + 26#64) ↦₈ d26) ∗ ((x + 27#64) ↦₈ d27) ∗
      ((x + 28#64) ↦₈ d28) ∗ ((x + 29#64) ↦₈ d29) ∗ ((x + 30#64) ↦₈ d30) ∗ ((x + 31#64) ↦₈ d31)) := by
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd]

theorem quad_bytes (a : BitVec 64) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 : BitVec 8) :
    ((a ↦₆₄ Xpk16.pk8 d0 d1 d2 d3 d4 d5 d6 d7) ∗ ((a + 8#64) ↦₆₄ Xpk16.pk8 d8 d9 d10 d11 d12 d13 d14 d15) ∗
     ((a + 16#64) ↦₆₄ Xpk16.pk8 d16 d17 d18 d19 d20 d21 d22 d23) ∗
     ((a + 24#64) ↦₆₄ Xpk16.pk8 d24 d25 d26 d27 d28 d29 d30 d31)) =
      (a ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31]) := by
  rw [pointsTo64_eq_pointsToBytes, pointsTo64_eq_pointsToBytes, pointsTo64_eq_pointsToBytes,
    pointsTo64_eq_pointsToBytes, Xpk16.unpack_pk8, Xpk16.unpack_pk8, Xpk16.unpack_pk8, Xpk16.unpack_pk8,
    show [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31] =
      [d0, d1, d2, d3, d4, d5, d6, d7] ++ ([d8, d9, d10, d11, d12, d13, d14, d15] ++
        ([d16, d17, d18, d19, d20, d21, d22, d23] ++ [d24, d25, d26, d27, d28, d29, d30, d31])) from rfl,
    pointsToBytes_append, pointsToBytes_append, pointsToBytes_append]
  simp only [List.length_cons, List.length_nil, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceAdd]

theorem sw32 (d : BitVec 8) : BitVec.setWidth 32 (BitVec.zeroExtend 64 d) = BitVec.zeroExtend 32 d := by
  apply BitVec.eq_of_toNat_eq; simp

theorem lsb0' (ti : Nat) : (BitVec.ofNat 64 ti)[0] = decide (ti % 2 = 1) := by
  rw [← BitVec.getLsbD_eq_getElem]; exact Climb16.lsb0 ti

/-- The climb's fixed stack slots the head reads. -/
abbrev SlotsH (sp : BitVec 64) (b siglen : Nat) (sigp tree : BitVec 64) (layer typ kp : BitVec 32) :
    SepProp :=
  ((sp + 56#64) ↦₆₄ BitVec.ofNat 64 b) ∗ ((sp + 96#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
  ((sp + 88#64) ↦₆₄ sigp) ∗ ((sp + 80#64) ↦₆₄ tree) ∗ ((sp + 76#64) ↦₃₂ layer) ∗
  ((sp + 68#64) ↦₃₂ typ) ∗ ((sp + 72#64) ↦₃₂ kp)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
theorem chead (s : State) (sigp tree o0 w0 w1 w2 w3 : BitVec 64) (layer typ kp o1 o2 o3 o4 o5 : BitVec 32)
    (b j ti siglen : Nat) (hbnd : 32 * (b + j) + 31 < siglen) (hsl : siglen < 2 ^ 32)
    (hti : ti < 2 ^ 32) (hj : j + 1 < 2 ^ 32)
    (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 : BitVec 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x230c30#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 j)
    (h29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 ti)
    (hnext : ∀ s1 : State, s1.pc = (if ti % 2 = 1 then 0x230e20#64 else 0x230db4#64) →
      s1.status = .Running → s1.spAligned = true → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp + 416#64 → s1.readReg64 (.gpr 2#5) = s.sp + 384#64 →
      s1.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (j + 1) →
      s1.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (ti / 2) →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 27#5, 28#5, 29#5] s s1 →
      SepWP Harness.Text.textProg target s1
        (SlotsH s.sp b siglen sigp tree layer typ kp ∗
         ((s.sp + 352#64) ↦ₛ [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31]) ∗
         At (s.sp + 384#64) layer tree typ kp (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) ∗
         ((sigp + BitVec.ofNat 64 (b + j) <<< 5) ↦ₛ
           [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31]) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (SlotsH s.sp b siglen sigp tree layer typ kp ∗
       ((s.sp + 352#64) ↦₆₄ w0) ∗ ((s.sp + 360#64) ↦₆₄ w1) ∗ ((s.sp + 368#64) ↦₆₄ w2) ∗
       ((s.sp + 376#64) ↦₆₄ w3) ∗ Cells (s.sp + 384#64) o0 o1 o2 o3 o4 o5 ∗
       ((sigp + BitVec.ofNat 64 (b + j) <<< 5) ↦ₛ
         [d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31]) ∗ F) post := by
  have hcode := fpk32_hasCode
  have hadd : BitVec.ofNat 64 b + BitVec.ofNat 64 j = BitVec.ofNat 64 (b + j) := by
    apply BitVec.eq_of_toNat_eq; simp
  rw [bytes32]
  simp only [SlotsH, Cells, BitVec.add_assoc, BitVec.reduceAdd]
  have hule : (BitVec.ofNat 64 siglen).ule (BitVec.ofNat 64 (32 * (b + j) + 31)) = false := by
    unfold BitVec.ule; simp only [decide_eq_false_iff_not, Nat.not_le, BitVec.toNat_ofNat]; omega
  wp_sym_steps 4
  simp only [hadd]
  wp_sym_steps 1
  rw [bfi_val _ (by omega)]
  wp_sym_steps 2
  wp_sym_steps 90
  have htr : BitVec.truncate 32 (BitVec.ofNat 64 j + 1#64) = BitVec.ofNat 32 (j + 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add,
      BitVec.toNat_ofNat]; omega
  rw [Climb16.lsr1_64 ti hti, Climb16.lsr1_32 ti hti, htr]
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_ ?_ ?_)
  · rw [← cells_at, ← quad_bytes (s.sp + 352#64), bytes32]
    simp only [Cells, SlotsH, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc, wp_norm, sw32, Xpk16.pk8]
  · by_cases h : ti % 2 = 1 <;> simp [wp_norm, h, lsb0']
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq; simp
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Fpk32
