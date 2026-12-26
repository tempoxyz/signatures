/-
`slh_sign_internal::<16>`'s append of sixteen bytes to the signature `Vec<u8>` at `sp + 0x198`:
the FORS secret key, unpacked from two lanes by `strb` (`0x227e00` to `0x227e8c`).
-/
import Harness.Shake.Sig16FSk
import Harness.Shake.Xmss16Leaf
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps

namespace Harness.Shake.Sig16

arm64_proof_prelude

theorem unpack2_cells (b l0 l1 : BitVec 64) :
    (b ↦ₛ (unpack64 l0 ++ unpack64 l1)) =
      ((b ↦₈ BitVec.zeroExtend 8 l0) ∗ ((b + 1#64) ↦₈ BitVec.zeroExtend 8 (l0 >>> 8)) ∗
       ((b + 2#64) ↦₈ BitVec.zeroExtend 8 (l0 >>> 16)) ∗ ((b + 3#64) ↦₈ BitVec.zeroExtend 8 (l0 >>> 24)) ∗
       ((b + 4#64) ↦₈ BitVec.zeroExtend 8 (l0 >>> 32)) ∗ ((b + 5#64) ↦₈ BitVec.zeroExtend 8 (l0 >>> 40)) ∗
       ((b + 6#64) ↦₈ BitVec.zeroExtend 8 (l0 >>> 48)) ∗ ((b + 7#64) ↦₈ BitVec.zeroExtend 8 (l0 >>> 56)) ∗
       ((b + 8#64) ↦₈ BitVec.zeroExtend 8 l1) ∗ ((b + 9#64) ↦₈ BitVec.zeroExtend 8 (l1 >>> 8)) ∗
       ((b + 10#64) ↦₈ BitVec.zeroExtend 8 (l1 >>> 16)) ∗ ((b + 11#64) ↦₈ BitVec.zeroExtend 8 (l1 >>> 24)) ∗
       ((b + 12#64) ↦₈ BitVec.zeroExtend 8 (l1 >>> 32)) ∗ ((b + 13#64) ↦₈ BitVec.zeroExtend 8 (l1 >>> 40)) ∗
       ((b + 14#64) ↦₈ BitVec.zeroExtend 8 (l1 >>> 48)) ∗ ((b + 15#64) ↦₈ BitVec.zeroExtend 8 (l1 >>> 56))) := by
  simp only [unpack64, List.cons_append, List.nil_append, pointsToBytes_cons, pointsToBytes_nil,
    sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  simp only [BitVec.zeroExtend, Xmss16.byte0, Xmss16.shift_ext]

/-- What the append keeps. -/
abbrev KS2 : List (BitVec 5) := [20#5, 21#5, 22#5, 23#5, 25#5, 27#5]

set_option maxHeartbeats 80000000 in
/-- `0x227e00` to `0x227e8c`: the two lanes `l0, l1` (in `x26, x28`) unpacked into the sixteen bytes
at `ptr + len`, `len += 16` (in `x24` and at `sp + 0x1a8`), `x19 = 0`, `x28 = a`. -/
theorem skput (s : State) (ptr l0 l1 old : BitVec 64) (len a : Nat) (ha : a < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227e00#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 len) (hx25 : s.readReg64 (.gpr 25#5) = ptr)
    (hx26 : s.readReg64 (.gpr 26#5) = l0) (hx28 : s.readReg64 (.gpr 28#5) = l1)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a)
    (hnext : ∀ s' : State, s'.pc = 0x227e8c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 19#5) = 0#64 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (len + 16) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 a → KeepRegs KS2 s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 424#64) ↦₆₄ BitVec.ofNat 64 (len + 16)) ∗
         ((ptr + BitVec.ofNat 64 len) ↦ₛ (unpack64 l0 ++ unpack64 l1)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 424#64) ↦₆₄ old) ∗ memRegion (ptr + BitVec.ofNat 64 len) 16 ∗ F) post := by
  have hcode := sig16_hasCode
  rw [← sepConj_assoc, sepConj_comm ((s.sp + 424#64) ↦₆₄ old), sepConj_assoc]
  refine Xmss16.sepWP_bytes16 fun c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 => ?_
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp]
  wp_sym_steps 35
  have hl : BitVec.ofNat 64 len + 16#64 = BitVec.ofNat 64 (len + 16) := by
    rw [BitVec.ofNat_add]
  have hz : BitVec.setWidth 64 (BitVec.ofNat 32 a) = BitVec.ofNat 64 a := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm, hl]) (by simp [wp_norm, hz]) ?_)
  · rw [unpack2_cells, hl]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [KS2, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Sig16
