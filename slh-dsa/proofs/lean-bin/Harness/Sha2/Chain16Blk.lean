/-
Block-level pieces of `chain_blocks_portable::<16>`: the chain-byte writeback (`0x21868c`).
-/
import Harness.Sha2.BvBits
import Harness.Sha2.Chain16Loop
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.Chain16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

theorem wb_v0 (v : BitVec 32) : BitVec.truncate 8 v = v.extractLsb' 0 8 := by bv_lanes
theorem wb_v8 (v : BitVec 32) : BitVec.zeroExtend 8 (BitVec.setWidth 64 v >>> 8) = v.extractLsb' 8 8 := by bv_lanes
theorem wb_v16 (v : BitVec 32) : BitVec.zeroExtend 8 (BitVec.setWidth 64 v >>> 16) = v.extractLsb' 16 8 := by bv_lanes
theorem wb_v24 (v : BitVec 32) : BitVec.zeroExtend 8 (BitVec.setWidth 64 v >>> 24) = v.extractLsb' 24 8 := by bv_lanes
theorem wb_d0 (d3 d2 d1 d0 : BitVec 8) : (d3 ++ d2 ++ d1 ++ d0).extractLsb' 0 8 = d0 := by bv_lanes
theorem wb_d8 (d3 d2 d1 d0 : BitVec 8) : (d3 ++ d2 ++ d1 ++ d0).extractLsb' 8 8 = d1 := by bv_lanes
theorem wb_d16 (d3 d2 d1 d0 : BitVec 8) : (d3 ++ d2 ++ d1 ++ d0).extractLsb' 16 8 = d2 := by bv_lanes
theorem wb_d24 (d3 d2 d1 d0 : BitVec 8) : (d3 ++ d2 ++ d1 ++ d0).extractLsb' 24 8 = d3 := by bv_lanes
theorem wb_h0 (d1 d0 : BitVec 8) : (0#16 ++ d1 ++ d0).extractLsb' 0 8 = d0 := by bv_lanes
theorem wb_h8 (d1 d0 : BitVec 8) : (0#16 ++ d1 ++ d0).extractLsb' 8 8 = d1 := by bv_lanes
theorem wb_c21 (c : BitVec 8) : (0#16 ++ c ++ 0#8).extractLsb' 8 8 = c := by bv_lanes
theorem wb_c20 (c20 c21 d23 d22 : BitVec 8) :
    BitVec.zeroExtend 8 (BitVec.setWidth 64 (0#16 ++ c21 ++ 0#8 ||| (0#16 ++ d23 ++ d22) <<< 16) |||
      BitVec.setWidth 64 c20) = c20 := by bv_lanes

set_option maxHeartbeats 16000000 in
/-- The writeback of chain bytes 16..39 and the block counter bump. -/
theorem wback (s : State) (sp0 a iv n : BitVec 64) (c20 c21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 d32 d33 d34 d35 d36 d37 d38 d39 u16 u17 u18 u19 u20 u21 u22 u23 u24 u25 u26 u27 u28 u29 u30 u31 u32 u33 u34 u35 u36 u37 u38 u39 : BitVec 8) (v : BitVec 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21868c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = sp0) (hx19 : s.readReg64 (.gpr 19#5) = a) (hx1 : s.readReg64 (.gpr 1#5) = iv) (hx2 : s.readReg64 (.gpr 2#5) = n)
    (hx12 : s.readReg64 (.gpr 12#5) = BitVec.setWidth 64 (0#16 ++ c21 ++ 0#8))
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.setWidth 64 c20)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 (0#16 ++ d23 ++ d22))
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (d27 ++ d26 ++ d25 ++ d24))
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 (d31 ++ d30 ++ d29 ++ d28))
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (d35 ++ d34 ++ d33 ++ d32))
    (hx6 : s.readReg64 (.gpr 6#5) = BitVec.setWidth 64 (d39 ++ d38 ++ d37 ++ d36))
    (hk : ∀ s' : State, s'.pc = (if iv + 1#64 = n then 0x218bec#64 else 0x218748#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = sp0 →
      s'.readReg64 (.gpr 1#5) = iv + 1#64 →
      KeepRegsV [2#5, 3#5, 5#5, 11#5, 20#5, 23#5, 24#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((sp0 + 0x2c8#64) ↦₃₂ v) ∗ ((a + 16#64) ↦₈ (v.extractLsb' 0 8)) ∗ ((a + 17#64) ↦₈ (v.extractLsb' 8 8)) ∗ ((a + 18#64) ↦₈ (v.extractLsb' 16 8)) ∗ ((a + 19#64) ↦₈ (v.extractLsb' 24 8)) ∗ ((a + 20#64) ↦₈ c20) ∗ ((a + 21#64) ↦₈ c21) ∗ ((a + 22#64) ↦₈ d22) ∗ ((a + 23#64) ↦₈ d23) ∗ ((a + 24#64) ↦₈ d24) ∗ ((a + 25#64) ↦₈ d25) ∗ ((a + 26#64) ↦₈ d26) ∗ ((a + 27#64) ↦₈ d27) ∗ ((a + 28#64) ↦₈ d28) ∗ ((a + 29#64) ↦₈ d29) ∗ ((a + 30#64) ↦₈ d30) ∗ ((a + 31#64) ↦₈ d31) ∗ ((a + 32#64) ↦₈ d32) ∗ ((a + 33#64) ↦₈ d33) ∗ ((a + 34#64) ↦₈ d34) ∗ ((a + 35#64) ↦₈ d35) ∗ ((a + 36#64) ↦₈ d36) ∗ ((a + 37#64) ↦₈ d37) ∗ ((a + 38#64) ↦₈ d38) ∗ ((a + 39#64) ↦₈ d39) ∗ F) post) :
    SepWP Harness.Text.textProg target s (((sp0 + 0x2c8#64) ↦₃₂ v) ∗ ((a + 16#64) ↦₈ u16) ∗ ((a + 17#64) ↦₈ u17) ∗ ((a + 18#64) ↦₈ u18) ∗ ((a + 19#64) ↦₈ u19) ∗ ((a + 20#64) ↦₈ u20) ∗ ((a + 21#64) ↦₈ u21) ∗ ((a + 22#64) ↦₈ u22) ∗ ((a + 23#64) ↦₈ u23) ∗ ((a + 24#64) ↦₈ u24) ∗ ((a + 25#64) ↦₈ u25) ∗ ((a + 26#64) ↦₈ u26) ∗ ((a + 27#64) ↦₈ u27) ∗ ((a + 28#64) ↦₈ u28) ∗ ((a + 29#64) ↦₈ u29) ∗ ((a + 30#64) ↦₈ u30) ∗ ((a + 31#64) ↦₈ u31) ∗ ((a + 32#64) ↦₈ u32) ∗ ((a + 33#64) ↦₈ u33) ∗ ((a + 34#64) ↦₈ u34) ∗ ((a + 35#64) ↦₈ u35) ∗ ((a + 36#64) ↦₈ u36) ∗ ((a + 37#64) ↦₈ u37) ∗ ((a + 38#64) ↦₈ u38) ∗ ((a + 39#64) ↦₈ u39) ∗ F) post := by
  subst hsp
  have hcode := chain_hasCode
  wp_sym_steps 47
  simp only [wb_v0, wb_v8, wb_v16, wb_v24, wb_c20]
  simp only [wb_d0, wb_d8, wb_d16, wb_d24, wb_h0, wb_h8, wb_c21]
  refine hk _ ?_ ?_ ?_ ?_ ?_ ?_
  · by_cases h : iv + 1#64 = n <;> simp [wp_norm, h]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]

theorem hw32 (x0 x1 x2 x3 : BitVec 8) :
    BitVec.setWidth 32 (BitVec.zeroExtend 64 x2 <<< 16) ||| BitVec.zeroExtend 32 x3 <<< 24 |||
      (BitVec.zeroExtend 32 x0 ||| BitVec.zeroExtend 32 x1 <<< 8) = x3 ++ x2 ++ x1 ++ x0 := by
  bv_lanes

theorem hd28 (b22 b23 : BitVec 8) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.zeroExtend 64 b22 <<< 16) ||| BitVec.zeroExtend 32 b23 <<< 24) >>> 16)) =
    BitVec.setWidth 64 (0#16 ++ b23 ++ b22) := by bv_lanes

theorem hd12 (b20 b21 b22 b23 : BitVec 8) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.zeroExtend 64 b22 <<< 16) ||| BitVec.zeroExtend 32 b23 <<< 24 |||
      (BitVec.setWidth 32 (BitVec.zeroExtend 64 b20) ||| BitVec.setWidth 32 (BitVec.zeroExtend 64 b21) <<< 8)) &&&
      280375465148160#64)) = BitVec.setWidth 64 (0#16 ++ b21 ++ 0#8) := by bv_lanes

theorem hd21 (b20 b21 b22 b23 : BitVec 8) :
    BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32
      (BitVec.zeroExtend 64 b22 <<< 16) ||| BitVec.zeroExtend 32 b23 <<< 24 |||
      (BitVec.setWidth 32 (BitVec.zeroExtend 64 b20) ||| BitVec.setWidth 32 (BitVec.zeroExtend 64 b21) <<< 8)) &&&
      1095216660735#64)) = BitVec.setWidth 64 b20 := by bv_lanes

theorem keep_sub {l1 l2 : List (BitVec 5)} {a b : State} (h : KeepRegsV l1 a b) (hs : ∀ r ∈ l2, r ∈ l1) :
    KeepRegsV l2 a b := ⟨fun r hr => h.1 r (hs r hr), trivial, h.2.2⟩

set_option maxHeartbeats 16000000 in
/-- A block whose counter range is empty: the head, the empty path and the writeback. -/
theorem eblock (s : State) (sp0 bp iv c3 c5 a n : BitVec 64) (b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 : BitVec 8)
    (t0 ew e8c j2c8 : BitVec 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x218748#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = sp0)
    (hx11 : s.readReg64 (.gpr 11#5) = bp) (hx1 : s.readReg64 (.gpr 1#5) = iv)
    (hx3 : s.readReg64 (.gpr 3#5) = c3) (hx5 : s.readReg64 (.gpr 5#5) = c5) (ha : bp + iv <<< 6 = a)
    (hemp : ew.ule t0 = true)
    (hk : ∀ s' : State, s'.pc = (if iv + 1#64 = n then 0x218bec#64 else 0x218748#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = sp0 →
      s'.readReg64 (.gpr 1#5) = iv + 1#64 → s'.readReg64 (.gpr 11#5) = bp →
      KeepRegsV [3#5, 5#5, 20#5, 23#5, 24#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((c3 + iv <<< 2) ↦₃₂ᵣ t0) ∗ ((c5 + iv <<< 2) ↦₃₂ᵣ ew) ∗ ((sp0 + 0x8c#64) ↦₃₂ ew) ∗
         ((sp0 + 0x30#64) ↦₆₄ n) ∗ ((sp0 + 0x2c8#64) ↦₃₂ (b19 ++ b18 ++ b17 ++ b16)) ∗
         ((a + 16#64) ↦₈ b16) ∗ ((a + 17#64) ↦₈ b17) ∗ ((a + 18#64) ↦₈ b18) ∗ ((a + 19#64) ↦₈ b19) ∗ ((a + 20#64) ↦₈ b20) ∗ ((a + 21#64) ↦₈ b21) ∗ ((a + 22#64) ↦₈ b22) ∗ ((a + 23#64) ↦₈ b23) ∗ ((a + 24#64) ↦₈ b24) ∗ ((a + 25#64) ↦₈ b25) ∗ ((a + 26#64) ↦₈ b26) ∗ ((a + 27#64) ↦₈ b27) ∗ ((a + 28#64) ↦₈ b28) ∗ ((a + 29#64) ↦₈ b29) ∗ ((a + 30#64) ↦₈ b30) ∗ ((a + 31#64) ↦₈ b31) ∗ ((a + 32#64) ↦₈ b32) ∗ ((a + 33#64) ↦₈ b33) ∗ ((a + 34#64) ↦₈ b34) ∗ ((a + 35#64) ↦₈ b35) ∗ ((a + 36#64) ↦₈ b36) ∗ ((a + 37#64) ↦₈ b37) ∗ ((a + 38#64) ↦₈ b38) ∗ ((a + 39#64) ↦₈ b39) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((c3 + iv <<< 2) ↦₃₂ᵣ t0) ∗ ((c5 + iv <<< 2) ↦₃₂ᵣ ew) ∗ ((sp0 + 0x8c#64) ↦₃₂ e8c) ∗
       ((sp0 + 0x30#64) ↦₆₄ n) ∗ ((sp0 + 0x2c8#64) ↦₃₂ j2c8) ∗
       ((a + 16#64) ↦₈ b16) ∗ ((a + 17#64) ↦₈ b17) ∗ ((a + 18#64) ↦₈ b18) ∗ ((a + 19#64) ↦₈ b19) ∗ ((a + 20#64) ↦₈ b20) ∗ ((a + 21#64) ↦₈ b21) ∗ ((a + 22#64) ↦₈ b22) ∗ ((a + 23#64) ↦₈ b23) ∗ ((a + 24#64) ↦₈ b24) ∗ ((a + 25#64) ↦₈ b25) ∗ ((a + 26#64) ↦₈ b26) ∗ ((a + 27#64) ↦₈ b27) ∗ ((a + 28#64) ↦₈ b28) ∗ ((a + 29#64) ↦₈ b29) ∗ ((a + 30#64) ↦₈ b30) ∗ ((a + 31#64) ↦₈ b31) ∗ ((a + 32#64) ↦₈ b32) ∗ ((a + 33#64) ↦₈ b33) ∗ ((a + 34#64) ↦₈ b34) ∗ ((a + 35#64) ↦₈ b35) ∗ ((a + 36#64) ↦₈ b36) ∗ ((a + 37#64) ↦₈ b37) ∗ ((a + 38#64) ↦₈ b38) ∗ ((a + 39#64) ↦₈ b39) ∗ F) post := by
  subst hsp
  have hcode := chain_hasCode
  wp_sym_steps 67
  simp only [hw32]
  refine Sched.pre_eq (Eq.symm (by sep_frame)) (wback _ s.sp a iv n b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39 b16 b17 b18 b19 b20 b21 b22 b23 b24 b25 b26 b27 b28 b29 b30 b31 b32 b33 b34 b35 b36 b37 b38 b39
    (b19 ++ b18 ++ b17 ++ b16) _ target post (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm, hx1]) (by simp [wp_norm]) (by simp only [wp_norm]; exact hd12 _ _ _ _)
    (by simp only [wp_norm]; exact hd21 _ _ _ _) (by simp only [wp_norm]; exact hd28 _ _)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  intro s' hpc' hrun' hal' hsp' hx1' hkv
  refine Sched.pre_eq ?_ (hk s' hpc' hrun' hal' hsp' hx1' ?_ ?_)
  · simp only [wb_d0, wb_d8, wb_d16, wb_d24]
    ac_rfl
  · rw [hkv.1 11#5 (by simp)]; simp [wp_norm]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> (rw [hkv.1 _ (by simp)]; simp [wp_norm])
    · rw [hkv.2.2]; simp [wp_norm]

end Harness.Sha2.Chain16
