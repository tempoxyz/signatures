/-
`hash::start::<16>` in the harness ELF: a fresh sponge absorbs `PK.seed` and the 32-byte
address. The two absorb loops are generated (`Start16Loops.lean`); this file proves the NEON
block between them, which serializes the address, and composes the function.
-/
import Harness.Shake.Start16Loops
import Harness.Shake.Adrs
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs

namespace Harness.Shake.Start16

arm64_proof_prelude

private theorem split64_32 (p : BitVec 64) (hi lo : BitVec 32) :
    (p ↦₆₄ (hi ++ lo)) = (p ↦₃₂ lo) ∗ ((p + 4#64) ↦₃₂ hi) := by
  rw [pointsTo64_eq_pointsToBytes, pointsTo32_eq_pointsToBytes, pointsTo32_eq_pointsToBytes]
  have h : unpack64 (hi ++ lo) = unpack32 lo ++ unpack32 hi := by
    simp only [unpack64, unpack32, List.cons_append, List.nil_append, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> bv_bits
  rw [h, pointsToBytes_append]
  rfl

/-! ## Serializing the address (`0x22c050` to `0x22c15c`) -/

set_option maxHeartbeats 80000000 in
/-- The 64 instructions as stepped: eight 32-bit stores, each equal to a byte-swapped field. -/
theorem neon_raw (s : State) (a t : BitVec 64) (layer typ kp w2 w3 : BitVec 32)
    (u0 u1 u2 u3 pos : BitVec 64) (o0 o1 o2 o3 o4 o5 o6 o7 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c050#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = a)
    (hnext : ∀ (s' : State) (v0 v1 v2 v3 v4 v5 v6 v7 : BitVec 32) (u0' u1' u2' u3' : BitVec 64),
      v0 = be32 layer → v1 = 0#32 → v2 = (be64 t).extractLsb' 0 32 →
      v3 = (be64 t).extractLsb' 32 32 → v4 = be32 typ → v5 = be32 kp →
      v6 = be32 w2 → v7 = be32 w3 →
      s'.pc = 0x22c15c#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = pos → s'.readReg64 (.gpr 20#5) = s.sp + 240#64 →
      s'.readReg64 (.gpr 21#5) = 0#64 → s'.readReg64 (.gpr 22#5) = s.sp + 32#64 →
      K_adrs s s' →
      SepWP Harness.Text.textProg target s'
      ((a ↦₆₄ t) ∗ ((a + 8#64) ↦₃₂ layer) ∗ ((a + 12#64) ↦₃₂ typ) ∗ ((a + 16#64) ↦₃₂ kp) ∗
       ((a + 20#64) ↦₃₂ w2) ∗ ((a + 24#64) ↦₃₂ w3) ∗ Tables ∗
       (s.sp ↦₆₄ u0') ∗ ((s.sp + 8#64) ↦₆₄ u1') ∗ ((s.sp + 16#64) ↦₆₄ u2') ∗
       ((s.sp + 24#64) ↦₆₄ u3') ∗ ((s.sp + 232#64) ↦₆₄ pos) ∗
       ((s.sp + 240#64) ↦₃₂ v0) ∗ ((s.sp + 244#64) ↦₃₂ v1) ∗ ((s.sp + 248#64) ↦₃₂ v2) ∗
       ((s.sp + 252#64) ↦₃₂ v3) ∗ ((s.sp + 256#64) ↦₃₂ v4) ∗ ((s.sp + 260#64) ↦₃₂ v5) ∗
       ((s.sp + 264#64) ↦₃₂ v6) ∗ ((s.sp + 268#64) ↦₃₂ v7) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((a ↦₆₄ t) ∗ ((a + 8#64) ↦₃₂ layer) ∗ ((a + 12#64) ↦₃₂ typ) ∗ ((a + 16#64) ↦₃₂ kp) ∗
       ((a + 20#64) ↦₃₂ w2) ∗ ((a + 24#64) ↦₃₂ w3) ∗ Tables ∗
       (s.sp ↦₆₄ u0) ∗ ((s.sp + 8#64) ↦₆₄ u1) ∗ ((s.sp + 16#64) ↦₆₄ u2) ∗
       ((s.sp + 24#64) ↦₆₄ u3) ∗ ((s.sp + 232#64) ↦₆₄ pos) ∗
       ((s.sp + 240#64) ↦₃₂ o0) ∗ ((s.sp + 244#64) ↦₃₂ o1) ∗ ((s.sp + 248#64) ↦₃₂ o2) ∗
       ((s.sp + 252#64) ↦₃₂ o3) ∗ ((s.sp + 256#64) ↦₃₂ o4) ∗ ((s.sp + 260#64) ↦₃₂ o5) ∗
       ((s.sp + 264#64) ↦₃₂ o6) ∗ ((s.sp + 268#64) ↦₃₂ o7) ∗ F) post := by
  have hcode := start16_hasCode
  simp only [Tables]
  wp_sym_steps 31
  wp_step
  wp_sym_steps 8
  wp_step
  wp_sym_steps 18
  wp_step
  wp_sym_steps 4
  refine hnext _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · generalize hr : Arm64.rev32_64 (BitVec.setWidth 64 layer) = r
    have hrr : BitVec.setWidth 32 r = be32 layer := by
      subst hr; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_setWidth, rev32_64_getLsbD, be32, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      iterate 32 (rcases i with _ | i; · simp)
      omega
    rw [← hrr]; neon_cell
  · rfl
  · generalize hr : Arm64.rev64 t = r
    have hrr : r = be64 t := by
      subst hr; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [rev64_getLsbD, be64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      iterate 64 (rcases i with _ | i; · simp)
      omega
    rw [← hrr]; neon_cell
  · generalize hr : Arm64.rev64 t = r
    have hrr : r = be64 t := by
      subst hr; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [rev64_getLsbD, be64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      iterate 64 (rcases i with _ | i; · simp)
      omega
    rw [← hrr]; neon_cell
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, List.foldl_cons, List.foldl_nil, Id.run,
      pure_bind, id_pure, id_bind, List.range_succ, List.range_zero, List.foldl_append,
      List.nil_append, List.cons_append]
    try simp only [BitVec.zeroExtend_eq_setWidth, pack128_eq_append,
      extract_pack128_0, extract_pack128_32, extract_pack128_64, extract_pack128_96,
      extract_append32_0, extract_append32_64, extract_32_0_append32, extract_32_hi_append32,
      Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd,
      BitVec.ushiftRight_zero, BitVec.shiftLeft_zero, BitVec.zero_or, BitVec.or_zero,
      BitVec.and_assoc, BitVec.and_self, BitVec.zero_and, BitVec.and_zero,
      byteswap32_eq_be32]
    generalize hq : (be32 w3 ++ be32 w2 ++ be32 kp ++ be32 typ) = q
    have hq0 : q.extractLsb' 0 32 = be32 typ := by
      subst hq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]; simp [hi]
    rw [← hq0]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    all_goals iterate 32 (rcases i with _ | i; neon_bit)
    omega
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, Id.run, id_pure, id_bind]
    try simp only [BitVec.zeroExtend_eq_setWidth, extract_pack128_0, extract_pack128_32,
      extract_pack128_64, extract_pack128_96, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd,
      BitVec.ushiftRight_zero, BitVec.shiftLeft_zero, BitVec.zero_or, BitVec.and_assoc,
      BitVec.and_self, byteswap32_eq_be32]
    generalize hq : (be32 w3 ++ be32 w2 ++ be32 kp ++ be32 typ) = q
    have hq1 : q.extractLsb' 32 32 = be32 kp := by
      subst hq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [hi, show ¬(32 + i < 32) by omega]
    rw [← hq1]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    all_goals iterate 32 (rcases i with _ | i; neon_bit)
    omega
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, Id.run, id_pure, id_bind]
    try simp only [BitVec.zeroExtend_eq_setWidth, extract_pack128_0, extract_pack128_32,
      extract_pack128_64, extract_pack128_96, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd,
      BitVec.ushiftRight_zero, BitVec.shiftLeft_zero, BitVec.zero_or, BitVec.and_assoc,
      BitVec.and_self, byteswap32_eq_be32]
    generalize hq : (be32 w3 ++ be32 w2 ++ be32 kp ++ be32 typ) = q
    have hq2 : q.extractLsb' 64 32 = be32 w2 := by
      subst hq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [hi, show ¬(64 + i < 32) by omega, show ¬(64 + i - 32 < 32) by omega, show 64 + i - 32 - 32 = i by omega]
    rw [← hq2]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    all_goals iterate 32 (rcases i with _ | i; neon_bit)
    omega
  · simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, Id.run, id_pure, id_bind]
    try simp only [BitVec.zeroExtend_eq_setWidth, extract_pack128_0, extract_pack128_32,
      extract_pack128_64, extract_pack128_96, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd,
      BitVec.ushiftRight_zero, BitVec.shiftLeft_zero, BitVec.zero_or, BitVec.and_assoc,
      BitVec.and_self, byteswap32_eq_be32]
    generalize hq : (be32 w3 ++ be32 w2 ++ be32 kp ++ be32 typ) = q
    have hq3 : q.extractLsb' 96 32 = be32 w3 := by
      subst hq; apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
      simp [hi, show ¬(96 + i < 32) by omega, show ¬(96 + i - 32 < 32) by omega,
        show ¬(96 + i - 32 - 32 < 32) by omega, show 96 + i - 32 - 32 - 32 = i by omega]
    rw [← hq3]; apply BitVec.eq_of_getLsbD_eq; intro i hi
    all_goals iterate 32 (rcases i with _ | i; neon_bit)
    omega
  all_goals try simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  all_goals try (simp only [wp_norm]; done)
  all_goals k_stepped_adrs

/-- The address block: from a Rust `Adrs` at `x20`, the 32 bytes `Adrs.bytes` at `sp + 240`. -/
theorem neon (s : State) (a : BitVec 64) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp w2 w3 : BitVec 32) (u0 u1 u2 u3 pos : BitVec 64) (o0 o1 o2 o3 o4 o5 o6 o7 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c050#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = a)
    (hnext : ∀ (s' : State) (u0' u1' u2' u3' : BitVec 64),
      s'.pc = 0x22c15c#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = pos → s'.readReg64 (.gpr 20#5) = s.sp + 240#64 →
      s'.readReg64 (.gpr 21#5) = 0#64 → s'.readReg64 (.gpr 22#5) = s.sp + 32#64 →
      K_adrs s s' →
      SepWP Harness.Text.textProg target s'
      (At a layer tree typ kp w2 w3 ∗ Tables ∗
       (s.sp ↦₆₄ u0') ∗ ((s.sp + 8#64) ↦₆₄ u1') ∗ ((s.sp + 16#64) ↦₆₄ u2') ∗
       ((s.sp + 24#64) ↦₆₄ u3') ∗ ((s.sp + 232#64) ↦₆₄ pos) ∗
       ((s.sp + 240#64) ↦ₛ bytesOf layer tree typ kp w2 w3) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (At a layer tree typ kp w2 w3 ∗ Tables ∗
       (s.sp ↦₆₄ u0) ∗ ((s.sp + 8#64) ↦₆₄ u1) ∗ ((s.sp + 16#64) ↦₆₄ u2) ∗
       ((s.sp + 24#64) ↦₆₄ u3) ∗ ((s.sp + 232#64) ↦₆₄ pos) ∗
       ((s.sp + 240#64) ↦₃₂ o0) ∗ ((s.sp + 244#64) ↦₃₂ o1) ∗ ((s.sp + 248#64) ↦₃₂ o2) ∗
       ((s.sp + 252#64) ↦₃₂ o3) ∗ ((s.sp + 256#64) ↦₃₂ o4) ∗ ((s.sp + 260#64) ↦₃₂ o5) ∗
       ((s.sp + 264#64) ↦₃₂ o6) ∗ ((s.sp + 268#64) ↦₃₂ o7) ∗ F) post := by
  have hs64 : ((a + 8#64) ↦₆₄ (typ ++ layer)) = ((a + 8#64) ↦₃₂ layer) ∗ ((a + 12#64) ↦₃₂ typ) := by
    rw [split64_32, show a + 8#64 + 4#64 = a + 12#64 by bv_omega]
  refine sepWP_of_pre_eq (by simp only [At, hs64, sepConj_assoc]) (neon_raw s a tree layer typ
    kp w2 w3 u0 u1 u2 u3 pos o0 o1 o2 o3 o4 o5 o6 o7 F target post hpc hrun hal hx20 ?_)
  intro s' v0 v1 v2 v3 v4 v5 v6 v7 u0' u1' u2' u3' e0 e1 e2 e3 e4 e5 e6 e7 hpc' hrun' hal' hsp'
    hx8' hx20' hx21' hx22' hk'
  subst e0 e1 e2 e3 e4 e5 e6 e7
  have hc := cells_eq s.sp 240 (be32 layer) 0#32 ((be64 tree).extractLsb' 0 32)
    ((be64 tree).extractLsb' 32 32) (be32 typ) (be32 kp) (be32 w2) (be32 w3)
  simp only [Nat.reduceAdd] at hc
  refine sepWP_of_pre_eq ?_ (hnext s' u0' u1' u2' u3' hpc' hrun' hal' hsp' hx8' hx20' hx21' hx22' hk')
  simp only [At, hs64, bytesOf]
  rw [← hc]
  simp only [sepConj_assoc]

end Harness.Shake.Start16
