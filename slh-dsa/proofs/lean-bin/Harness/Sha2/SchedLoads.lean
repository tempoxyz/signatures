/-
`schedule`'s message loads (`0x219a9c` … `0x219e24`): sixteen big-endian words from
`data[off .. off+64]` (each behind a bounds check against `len`) stored to `sp`.
-/
import Harness.Sha2.SchedLoop
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Sched

arm64_proof_prelude

theorem hi_false (fs : Nat) (k : BitVec 64) (h : fs + k.toNat < 2 ^ 64) :
    ConditionHolds .HI (addsPState64 (BitVec.ofNat 64 fs) k) = false := by
  rw [conditionHolds_hi_addsPState64]
  have : (BitVec.ofNat 64 fs + k).ult (BitVec.ofNat 64 fs) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  rw [this, Bool.false_and]

set_option maxHeartbeats 80000000 in
/-- The 227 instructions of loads and stores, cell by cell. -/
theorem loads_cells (s : State) (data : BitVec 64) (off len : Nat) (hoff : off + 64 ≤ len) (hlen : len < 2 ^ 64)
    (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 : BitVec 8) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 32) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219a9c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 len)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 off)
    (hx22 : s.readReg64 (.gpr 22#5) = data)
    (hnext : ∀ s' : State, s'.pc = 0x219e28#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 8#5) = s.sp → s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (4 * 0) →
      KeepRegs [19#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
      (((data + BitVec.ofNat 64 off) ↦₈ b0) ∗
       ((data + BitVec.ofNat 64 off + 1#64) ↦₈ b1) ∗
       ((data + BitVec.ofNat 64 off + 2#64) ↦₈ b2) ∗
       ((data + BitVec.ofNat 64 off + 3#64) ↦₈ b3) ∗
       ((data + BitVec.ofNat 64 off + 4#64) ↦₈ b4) ∗
       ((data + BitVec.ofNat 64 off + 5#64) ↦₈ b5) ∗
       ((data + BitVec.ofNat 64 off + 6#64) ↦₈ b6) ∗
       ((data + BitVec.ofNat 64 off + 7#64) ↦₈ b7) ∗
       ((data + BitVec.ofNat 64 off + 8#64) ↦₈ b8) ∗
       ((data + BitVec.ofNat 64 off + 9#64) ↦₈ b9) ∗
       ((data + BitVec.ofNat 64 off + 10#64) ↦₈ b10) ∗
       ((data + BitVec.ofNat 64 off + 11#64) ↦₈ b11) ∗
       ((data + BitVec.ofNat 64 off + 12#64) ↦₈ b12) ∗
       ((data + BitVec.ofNat 64 off + 13#64) ↦₈ b13) ∗
       ((data + BitVec.ofNat 64 off + 14#64) ↦₈ b14) ∗
       ((data + BitVec.ofNat 64 off + 15#64) ↦₈ b15) ∗
       ((data + BitVec.ofNat 64 off + 16#64) ↦₈ b16) ∗
       ((data + BitVec.ofNat 64 off + 17#64) ↦₈ b17) ∗
       ((data + BitVec.ofNat 64 off + 18#64) ↦₈ b18) ∗
       ((data + BitVec.ofNat 64 off + 19#64) ↦₈ b19) ∗
       ((data + BitVec.ofNat 64 off + 20#64) ↦₈ b20) ∗
       ((data + BitVec.ofNat 64 off + 21#64) ↦₈ b21) ∗
       ((data + BitVec.ofNat 64 off + 22#64) ↦₈ b22) ∗
       ((data + BitVec.ofNat 64 off + 23#64) ↦₈ b23) ∗
       ((data + BitVec.ofNat 64 off + 24#64) ↦₈ b24) ∗
       ((data + BitVec.ofNat 64 off + 25#64) ↦₈ b25) ∗
       ((data + BitVec.ofNat 64 off + 26#64) ↦₈ b26) ∗
       ((data + BitVec.ofNat 64 off + 27#64) ↦₈ b27) ∗
       ((data + BitVec.ofNat 64 off + 28#64) ↦₈ b28) ∗
       ((data + BitVec.ofNat 64 off + 29#64) ↦₈ b29) ∗
       ((data + BitVec.ofNat 64 off + 30#64) ↦₈ b30) ∗
       ((data + BitVec.ofNat 64 off + 31#64) ↦₈ b31) ∗
       ((data + BitVec.ofNat 64 off + 32#64) ↦₈ b32) ∗
       ((data + BitVec.ofNat 64 off + 33#64) ↦₈ b33) ∗
       ((data + BitVec.ofNat 64 off + 34#64) ↦₈ b34) ∗
       ((data + BitVec.ofNat 64 off + 35#64) ↦₈ b35) ∗
       ((data + BitVec.ofNat 64 off + 36#64) ↦₈ b36) ∗
       ((data + BitVec.ofNat 64 off + 37#64) ↦₈ b37) ∗
       ((data + BitVec.ofNat 64 off + 38#64) ↦₈ b38) ∗
       ((data + BitVec.ofNat 64 off + 39#64) ↦₈ b39) ∗
       ((data + BitVec.ofNat 64 off + 40#64) ↦₈ b40) ∗
       ((data + BitVec.ofNat 64 off + 41#64) ↦₈ b41) ∗
       ((data + BitVec.ofNat 64 off + 42#64) ↦₈ b42) ∗
       ((data + BitVec.ofNat 64 off + 43#64) ↦₈ b43) ∗
       ((data + BitVec.ofNat 64 off + 44#64) ↦₈ b44) ∗
       ((data + BitVec.ofNat 64 off + 45#64) ↦₈ b45) ∗
       ((data + BitVec.ofNat 64 off + 46#64) ↦₈ b46) ∗
       ((data + BitVec.ofNat 64 off + 47#64) ↦₈ b47) ∗
       ((data + BitVec.ofNat 64 off + 48#64) ↦₈ b48) ∗
       ((data + BitVec.ofNat 64 off + 49#64) ↦₈ b49) ∗
       ((data + BitVec.ofNat 64 off + 50#64) ↦₈ b50) ∗
       ((data + BitVec.ofNat 64 off + 51#64) ↦₈ b51) ∗
       ((data + BitVec.ofNat 64 off + 52#64) ↦₈ b52) ∗
       ((data + BitVec.ofNat 64 off + 53#64) ↦₈ b53) ∗
       ((data + BitVec.ofNat 64 off + 54#64) ↦₈ b54) ∗
       ((data + BitVec.ofNat 64 off + 55#64) ↦₈ b55) ∗
       ((data + BitVec.ofNat 64 off + 56#64) ↦₈ b56) ∗
       ((data + BitVec.ofNat 64 off + 57#64) ↦₈ b57) ∗
       ((data + BitVec.ofNat 64 off + 58#64) ↦₈ b58) ∗
       ((data + BitVec.ofNat 64 off + 59#64) ↦₈ b59) ∗
       ((data + BitVec.ofNat 64 off + 60#64) ↦₈ b60) ∗
       ((data + BitVec.ofNat 64 off + 61#64) ↦₈ b61) ∗
       ((data + BitVec.ofNat 64 off + 62#64) ↦₈ b62) ∗
       ((data + BitVec.ofNat 64 off + 63#64) ↦₈ b63) ∗
       ((s.sp) ↦₃₂ (b0 ++ b1 ++ b2 ++ b3)) ∗ ((s.sp + 4#64) ↦₃₂ (b4 ++ b5 ++ b6 ++ b7)) ∗ ((s.sp + 8#64) ↦₃₂ (b8 ++ b9 ++ b10 ++ b11)) ∗ ((s.sp + 12#64) ↦₃₂ (b12 ++ b13 ++ b14 ++ b15)) ∗ ((s.sp + 16#64) ↦₃₂ (b16 ++ b17 ++ b18 ++ b19)) ∗ ((s.sp + 20#64) ↦₃₂ (b20 ++ b21 ++ b22 ++ b23)) ∗ ((s.sp + 24#64) ↦₃₂ (b24 ++ b25 ++ b26 ++ b27)) ∗ ((s.sp + 28#64) ↦₃₂ (b28 ++ b29 ++ b30 ++ b31)) ∗ ((s.sp + 32#64) ↦₃₂ (b32 ++ b33 ++ b34 ++ b35)) ∗ ((s.sp + 36#64) ↦₃₂ (b36 ++ b37 ++ b38 ++ b39)) ∗ ((s.sp + 40#64) ↦₃₂ (b40 ++ b41 ++ b42 ++ b43)) ∗ ((s.sp + 44#64) ↦₃₂ (b44 ++ b45 ++ b46 ++ b47)) ∗ ((s.sp + 48#64) ↦₃₂ (b48 ++ b49 ++ b50 ++ b51)) ∗ ((s.sp + 52#64) ↦₃₂ (b52 ++ b53 ++ b54 ++ b55)) ∗ ((s.sp + 56#64) ↦₃₂ (b56 ++ b57 ++ b58 ++ b59)) ∗ ((s.sp + 60#64) ↦₃₂ (b60 ++ b61 ++ b62 ++ b63)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((data + BitVec.ofNat 64 off) ↦₈ b0) ∗
       ((data + BitVec.ofNat 64 off + 1#64) ↦₈ b1) ∗
       ((data + BitVec.ofNat 64 off + 2#64) ↦₈ b2) ∗
       ((data + BitVec.ofNat 64 off + 3#64) ↦₈ b3) ∗
       ((data + BitVec.ofNat 64 off + 4#64) ↦₈ b4) ∗
       ((data + BitVec.ofNat 64 off + 5#64) ↦₈ b5) ∗
       ((data + BitVec.ofNat 64 off + 6#64) ↦₈ b6) ∗
       ((data + BitVec.ofNat 64 off + 7#64) ↦₈ b7) ∗
       ((data + BitVec.ofNat 64 off + 8#64) ↦₈ b8) ∗
       ((data + BitVec.ofNat 64 off + 9#64) ↦₈ b9) ∗
       ((data + BitVec.ofNat 64 off + 10#64) ↦₈ b10) ∗
       ((data + BitVec.ofNat 64 off + 11#64) ↦₈ b11) ∗
       ((data + BitVec.ofNat 64 off + 12#64) ↦₈ b12) ∗
       ((data + BitVec.ofNat 64 off + 13#64) ↦₈ b13) ∗
       ((data + BitVec.ofNat 64 off + 14#64) ↦₈ b14) ∗
       ((data + BitVec.ofNat 64 off + 15#64) ↦₈ b15) ∗
       ((data + BitVec.ofNat 64 off + 16#64) ↦₈ b16) ∗
       ((data + BitVec.ofNat 64 off + 17#64) ↦₈ b17) ∗
       ((data + BitVec.ofNat 64 off + 18#64) ↦₈ b18) ∗
       ((data + BitVec.ofNat 64 off + 19#64) ↦₈ b19) ∗
       ((data + BitVec.ofNat 64 off + 20#64) ↦₈ b20) ∗
       ((data + BitVec.ofNat 64 off + 21#64) ↦₈ b21) ∗
       ((data + BitVec.ofNat 64 off + 22#64) ↦₈ b22) ∗
       ((data + BitVec.ofNat 64 off + 23#64) ↦₈ b23) ∗
       ((data + BitVec.ofNat 64 off + 24#64) ↦₈ b24) ∗
       ((data + BitVec.ofNat 64 off + 25#64) ↦₈ b25) ∗
       ((data + BitVec.ofNat 64 off + 26#64) ↦₈ b26) ∗
       ((data + BitVec.ofNat 64 off + 27#64) ↦₈ b27) ∗
       ((data + BitVec.ofNat 64 off + 28#64) ↦₈ b28) ∗
       ((data + BitVec.ofNat 64 off + 29#64) ↦₈ b29) ∗
       ((data + BitVec.ofNat 64 off + 30#64) ↦₈ b30) ∗
       ((data + BitVec.ofNat 64 off + 31#64) ↦₈ b31) ∗
       ((data + BitVec.ofNat 64 off + 32#64) ↦₈ b32) ∗
       ((data + BitVec.ofNat 64 off + 33#64) ↦₈ b33) ∗
       ((data + BitVec.ofNat 64 off + 34#64) ↦₈ b34) ∗
       ((data + BitVec.ofNat 64 off + 35#64) ↦₈ b35) ∗
       ((data + BitVec.ofNat 64 off + 36#64) ↦₈ b36) ∗
       ((data + BitVec.ofNat 64 off + 37#64) ↦₈ b37) ∗
       ((data + BitVec.ofNat 64 off + 38#64) ↦₈ b38) ∗
       ((data + BitVec.ofNat 64 off + 39#64) ↦₈ b39) ∗
       ((data + BitVec.ofNat 64 off + 40#64) ↦₈ b40) ∗
       ((data + BitVec.ofNat 64 off + 41#64) ↦₈ b41) ∗
       ((data + BitVec.ofNat 64 off + 42#64) ↦₈ b42) ∗
       ((data + BitVec.ofNat 64 off + 43#64) ↦₈ b43) ∗
       ((data + BitVec.ofNat 64 off + 44#64) ↦₈ b44) ∗
       ((data + BitVec.ofNat 64 off + 45#64) ↦₈ b45) ∗
       ((data + BitVec.ofNat 64 off + 46#64) ↦₈ b46) ∗
       ((data + BitVec.ofNat 64 off + 47#64) ↦₈ b47) ∗
       ((data + BitVec.ofNat 64 off + 48#64) ↦₈ b48) ∗
       ((data + BitVec.ofNat 64 off + 49#64) ↦₈ b49) ∗
       ((data + BitVec.ofNat 64 off + 50#64) ↦₈ b50) ∗
       ((data + BitVec.ofNat 64 off + 51#64) ↦₈ b51) ∗
       ((data + BitVec.ofNat 64 off + 52#64) ↦₈ b52) ∗
       ((data + BitVec.ofNat 64 off + 53#64) ↦₈ b53) ∗
       ((data + BitVec.ofNat 64 off + 54#64) ↦₈ b54) ∗
       ((data + BitVec.ofNat 64 off + 55#64) ↦₈ b55) ∗
       ((data + BitVec.ofNat 64 off + 56#64) ↦₈ b56) ∗
       ((data + BitVec.ofNat 64 off + 57#64) ↦₈ b57) ∗
       ((data + BitVec.ofNat 64 off + 58#64) ↦₈ b58) ∗
       ((data + BitVec.ofNat 64 off + 59#64) ↦₈ b59) ∗
       ((data + BitVec.ofNat 64 off + 60#64) ↦₈ b60) ∗
       ((data + BitVec.ofNat 64 off + 61#64) ↦₈ b61) ∗
       ((data + BitVec.ofNat 64 off + 62#64) ↦₈ b62) ∗
       ((data + BitVec.ofNat 64 off + 63#64) ↦₈ b63) ∗
       ((s.sp) ↦₃₂ w0) ∗ ((s.sp + 4#64) ↦₃₂ w1) ∗ ((s.sp + 8#64) ↦₃₂ w2) ∗ ((s.sp + 12#64) ↦₃₂ w3) ∗ ((s.sp + 16#64) ↦₃₂ w4) ∗ ((s.sp + 20#64) ↦₃₂ w5) ∗ ((s.sp + 24#64) ↦₃₂ w6) ∗ ((s.sp + 28#64) ↦₃₂ w7) ∗ ((s.sp + 32#64) ↦₃₂ w8) ∗ ((s.sp + 36#64) ↦₃₂ w9) ∗ ((s.sp + 40#64) ↦₃₂ w10) ∗ ((s.sp + 44#64) ↦₃₂ w11) ∗ ((s.sp + 48#64) ↦₃₂ w12) ∗ ((s.sp + 52#64) ↦₃₂ w13) ∗ ((s.sp + 56#64) ↦₃₂ w14) ∗ ((s.sp + 60#64) ↦₃₂ w15) ∗ F) post := by
  have hcode := sched_hasCode
  have u4 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 4#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u8 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 8#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u12 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 12#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u16 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 16#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u20 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 20#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u24 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 24#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u28 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 28#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u32 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 32#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u36 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 36#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u40 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 40#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u44 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 44#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u48 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 48#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u52 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 52#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u56 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 56#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u60 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 60#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have u64 : (BitVec.ofNat 64 len).ult (BitVec.ofNat 64 off + 64#64) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have h5 := hi_false off 5#64 (by simp; omega)
  wp_sym_steps 227
  simp only [be_word]
  refine hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

theorem list64 {α : Type} (l : List α) (h : l.length = 64) :
    ∃ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63, l = [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] := by
  rcases l with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | ⟨b4, _ | ⟨b5, _ | ⟨b6, _ | ⟨b7, _ | ⟨b8, _ | ⟨b9, _ | ⟨b10, _ | ⟨b11, _ | ⟨b12, _ | ⟨b13, _ | ⟨b14, _ | ⟨b15, _ | ⟨b16, _ | ⟨b17, _ | ⟨b18, _ | ⟨b19, _ | ⟨b20, _ | ⟨b21, _ | ⟨b22, _ | ⟨b23, _ | ⟨b24, _ | ⟨b25, _ | ⟨b26, _ | ⟨b27, _ | ⟨b28, _ | ⟨b29, _ | ⟨b30, _ | ⟨b31, _ | ⟨b32, _ | ⟨b33, _ | ⟨b34, _ | ⟨b35, _ | ⟨b36, _ | ⟨b37, _ | ⟨b38, _ | ⟨b39, _ | ⟨b40, _ | ⟨b41, _ | ⟨b42, _ | ⟨b43, _ | ⟨b44, _ | ⟨b45, _ | ⟨b46, _ | ⟨b47, _ | ⟨b48, _ | ⟨b49, _ | ⟨b50, _ | ⟨b51, _ | ⟨b52, _ | ⟨b53, _ | ⟨b54, _ | ⟨b55, _ | ⟨b56, _ | ⟨b57, _ | ⟨b58, _ | ⟨b59, _ | ⟨b60, _ | ⟨b61, _ | ⟨b62, _ | ⟨b63, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals first | exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ | (simp at h)

theorem bytes64 (a : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 : BitVec 8) :
    (a ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63]) =
      (((a) ↦₈ b0) ∗ ((a + 1#64) ↦₈ b1) ∗ ((a + 2#64) ↦₈ b2) ∗ ((a + 3#64) ↦₈ b3) ∗ ((a + 4#64) ↦₈ b4) ∗ ((a + 5#64) ↦₈ b5) ∗ ((a + 6#64) ↦₈ b6) ∗ ((a + 7#64) ↦₈ b7) ∗ ((a + 8#64) ↦₈ b8) ∗ ((a + 9#64) ↦₈ b9) ∗ ((a + 10#64) ↦₈ b10) ∗ ((a + 11#64) ↦₈ b11) ∗ ((a + 12#64) ↦₈ b12) ∗ ((a + 13#64) ↦₈ b13) ∗ ((a + 14#64) ↦₈ b14) ∗ ((a + 15#64) ↦₈ b15) ∗ ((a + 16#64) ↦₈ b16) ∗ ((a + 17#64) ↦₈ b17) ∗ ((a + 18#64) ↦₈ b18) ∗ ((a + 19#64) ↦₈ b19) ∗ ((a + 20#64) ↦₈ b20) ∗ ((a + 21#64) ↦₈ b21) ∗ ((a + 22#64) ↦₈ b22) ∗ ((a + 23#64) ↦₈ b23) ∗ ((a + 24#64) ↦₈ b24) ∗ ((a + 25#64) ↦₈ b25) ∗ ((a + 26#64) ↦₈ b26) ∗ ((a + 27#64) ↦₈ b27) ∗ ((a + 28#64) ↦₈ b28) ∗ ((a + 29#64) ↦₈ b29) ∗ ((a + 30#64) ↦₈ b30) ∗ ((a + 31#64) ↦₈ b31) ∗ ((a + 32#64) ↦₈ b32) ∗ ((a + 33#64) ↦₈ b33) ∗ ((a + 34#64) ↦₈ b34) ∗ ((a + 35#64) ↦₈ b35) ∗ ((a + 36#64) ↦₈ b36) ∗ ((a + 37#64) ↦₈ b37) ∗ ((a + 38#64) ↦₈ b38) ∗ ((a + 39#64) ↦₈ b39) ∗ ((a + 40#64) ↦₈ b40) ∗ ((a + 41#64) ↦₈ b41) ∗ ((a + 42#64) ↦₈ b42) ∗ ((a + 43#64) ↦₈ b43) ∗ ((a + 44#64) ↦₈ b44) ∗ ((a + 45#64) ↦₈ b45) ∗ ((a + 46#64) ↦₈ b46) ∗ ((a + 47#64) ↦₈ b47) ∗ ((a + 48#64) ↦₈ b48) ∗ ((a + 49#64) ↦₈ b49) ∗ ((a + 50#64) ↦₈ b50) ∗ ((a + 51#64) ↦₈ b51) ∗ ((a + 52#64) ↦₈ b52) ∗ ((a + 53#64) ↦₈ b53) ∗ ((a + 54#64) ↦₈ b54) ∗ ((a + 55#64) ↦₈ b55) ∗ ((a + 56#64) ↦₈ b56) ∗ ((a + 57#64) ↦₈ b57) ∗ ((a + 58#64) ↦₈ b58) ∗ ((a + 59#64) ↦₈ b59) ∗ ((a + 60#64) ↦₈ b60) ∗ ((a + 61#64) ↦₈ b61) ∗ ((a + 62#64) ↦₈ b62) ∗ ((a + 63#64) ↦₈ b63)) := by
  conv => lhs; rw [show a = a + BitVec.ofNat 64 0 by simp]
  simp only [pointsToBytes_cons_off, pointsToBytes_nil, sepConj_emp, Nat.reduceAdd]
  simp only [BitVec.add_zero]

theorem words16 (p : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : BitVec 32) :
    (p ↦ₛ enc32 [w0, w1, w2, w3, w4, w5, w6, w7, w8, w9, w10, w11, w12, w13, w14, w15]) =
      (((p) ↦₃₂ w0) ∗ ((p + 4#64) ↦₃₂ w1) ∗ ((p + 8#64) ↦₃₂ w2) ∗ ((p + 12#64) ↦₃₂ w3) ∗ ((p + 16#64) ↦₃₂ w4) ∗ ((p + 20#64) ↦₃₂ w5) ∗ ((p + 24#64) ↦₃₂ w6) ∗ ((p + 28#64) ↦₃₂ w7) ∗ ((p + 32#64) ↦₃₂ w8) ∗ ((p + 36#64) ↦₃₂ w9) ∗ ((p + 40#64) ↦₃₂ w10) ∗ ((p + 44#64) ↦₃₂ w11) ∗ ((p + 48#64) ↦₃₂ w12) ∗ ((p + 52#64) ↦₃₂ w13) ∗ ((p + 56#64) ↦₃₂ w14) ∗ ((p + 60#64) ↦₃₂ w15)) := by
  conv => lhs; rw [show p = p + BitVec.ofNat 64 (4 * 0) by simp]
  rw [← cellsO_enc32]
  simp only [List.map_cons, List.map_nil, cellsO, sepConj_emp, Nat.reduceAdd, Nat.reduceMul]
  simp only [BitVec.add_zero]

theorem enc32_bytes (y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 y52 y53 y54 y55 y56 y57 y58 y59 y60 y61 y62 y63 : BitVec 8) :
    [y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27, y28, y29, y30, y31, y32, y33, y34, y35, y36, y37, y38, y39, y40, y41, y42, y43, y44, y45, y46, y47, y48, y49, y50, y51, y52, y53, y54, y55, y56, y57, y58, y59, y60, y61, y62, y63] = enc32 [y3 ++ y2 ++ y1 ++ y0, y7 ++ y6 ++ y5 ++ y4, y11 ++ y10 ++ y9 ++ y8, y15 ++ y14 ++ y13 ++ y12, y19 ++ y18 ++ y17 ++ y16, y23 ++ y22 ++ y21 ++ y20, y27 ++ y26 ++ y25 ++ y24, y31 ++ y30 ++ y29 ++ y28, y35 ++ y34 ++ y33 ++ y32, y39 ++ y38 ++ y37 ++ y36, y43 ++ y42 ++ y41 ++ y40, y47 ++ y46 ++ y45 ++ y44, y51 ++ y50 ++ y49 ++ y48, y55 ++ y54 ++ y53 ++ y52, y59 ++ y58 ++ y57 ++ y56, y63 ++ y62 ++ y61 ++ y60] := by
  simp only [enc32, List.flatMap_cons, List.flatMap_nil, unpack32_pack32, List.cons_append,
    List.nil_append, List.append_nil]

theorem blockWords64 (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 : BitVec 8) :
    Spec.SHA256.blockWords [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63] = [b0 ++ b1 ++ b2 ++ b3, b4 ++ b5 ++ b6 ++ b7, b8 ++ b9 ++ b10 ++ b11, b12 ++ b13 ++ b14 ++ b15, b16 ++ b17 ++ b18 ++ b19, b20 ++ b21 ++ b22 ++ b23, b24 ++ b25 ++ b26 ++ b27, b28 ++ b29 ++ b30 ++ b31, b32 ++ b33 ++ b34 ++ b35, b36 ++ b37 ++ b38 ++ b39, b40 ++ b41 ++ b42 ++ b43, b44 ++ b45 ++ b46 ++ b47, b48 ++ b49 ++ b50 ++ b51, b52 ++ b53 ++ b54 ++ b55, b56 ++ b57 ++ b58 ++ b59, b60 ++ b61 ++ b62 ++ b63] := by
  rfl

set_option maxHeartbeats 8000000 in
/-- The loads phase over byte lists: `blk` is `data[off .. off+64]`, `ys` the first 64 stack bytes. -/
theorem loads (s : State) (data : BitVec 64) (off len : Nat) (hoff : off + 64 ≤ len) (hlen : len < 2 ^ 64)
    (blk ys : List (BitVec 8)) (hb : blk.length = 64) (hy : ys.length = 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219a9c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 len)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 off)
    (hx22 : s.readReg64 (.gpr 22#5) = data)
    (hnext : ∀ s' : State, s'.pc = 0x219e28#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 8#5) = s.sp → s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (4 * 0) →
      KeepRegs [19#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((data + BitVec.ofNat 64 off) ↦ₛ blk) ∗ (s.sp ↦ₛ enc32 (Spec.SHA256.blockWords blk)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((data + BitVec.ofNat 64 off) ↦ₛ blk) ∗ (s.sp ↦ₛ ys) ∗ F) post := by
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17, b18, b19, b20, b21, b22, b23, b24, b25, b26, b27, b28, b29, b30, b31, b32, b33, b34, b35, b36, b37, b38, b39, b40, b41, b42, b43, b44, b45, b46, b47, b48, b49, b50, b51, b52, b53, b54, b55, b56, b57, b58, b59, b60, b61, b62, b63, rfl⟩ := list64 blk hb
  obtain ⟨y0, y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14, y15, y16, y17, y18, y19, y20, y21, y22, y23, y24, y25, y26, y27, y28, y29, y30, y31, y32, y33, y34, y35, y36, y37, y38, y39, y40, y41, y42, y43, y44, y45, y46, y47, y48, y49, y50, y51, y52, y53, y54, y55, y56, y57, y58, y59, y60, y61, y62, y63, rfl⟩ := list64 ys hy
  rw [enc32_bytes y0 y1 y2 y3 y4 y5 y6 y7 y8 y9 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y20 y21 y22 y23 y24 y25 y26 y27 y28 y29 y30 y31 y32 y33 y34 y35 y36 y37 y38 y39 y40 y41 y42 y43 y44 y45 y46 y47 y48 y49 y50 y51 y52 y53 y54 y55 y56 y57 y58 y59 y60 y61 y62 y63, words16, bytes64 (data + BitVec.ofNat 64 off) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63]
  simp only [sepConj_assoc]
  refine loads_cells s data off len hoff hlen b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63 (y3 ++ y2 ++ y1 ++ y0) (y7 ++ y6 ++ y5 ++ y4) (y11 ++ y10 ++ y9 ++ y8) (y15 ++ y14 ++ y13 ++ y12) (y19 ++ y18 ++ y17 ++ y16) (y23 ++ y22 ++ y21 ++ y20) (y27 ++ y26 ++ y25 ++ y24) (y31 ++ y30 ++ y29 ++ y28) (y35 ++ y34 ++ y33 ++ y32) (y39 ++ y38 ++ y37 ++ y36) (y43 ++ y42 ++ y41 ++ y40) (y47 ++ y46 ++ y45 ++ y44) (y51 ++ y50 ++ y49 ++ y48) (y55 ++ y54 ++ y53 ++ y52) (y59 ++ y58 ++ y57 ++ y56) (y63 ++ y62 ++ y61 ++ y60) F target post hpc hrun hal hx20 hx21 hx22 ?_
  intro s' h1 h2 h3 h4 h5 h6 h7
  have hn := hnext s' h1 h2 h3 h4 h5 h6 h7
  rw [blockWords64, words16, bytes64 (data + BitVec.ofNat 64 off) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b40 b41 b42 b43 b44 b45 b46 b47 b48 b49 b50 b51 b52 b53 b54 b55 b56 b57 b58 b59 b60 b61 b62 b63] at hn
  simpa only [sepConj_assoc] using hn

end Harness.Sha2.Sched
