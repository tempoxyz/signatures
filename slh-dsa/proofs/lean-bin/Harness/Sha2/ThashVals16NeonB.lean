import Harness.Sha2.ThashVals16NeonA
open Arm64 ProofLib Harness.MemOps Harness.Adrs

namespace Harness.Sha2.ThashVals16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- 0x219164 to 0x2191a8: the tree bytes narrowed into d0, the word lanes duplicated and inserted. -/
theorem nB (s : State) (a bp t : BitVec 64) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp w2 w3 : BitVec 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219164#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx22 : s.readReg64 (.gpr 22#5) = a)
    (hv0 : s.readVReg128 0#5 = (t >>> 40) ++ (t >>> 32))
    (hv1 : s.readVReg128 1#5 = (t >>> 24) ++ (t >>> 16))
    (hv3 : s.readVReg128 3#5 = (t >>> 8) ++ t)
    (hv4 : s.readVReg128 4#5 = (t >>> 56) ++ (t >>> 48))
    (hv2 : s.readVReg128 2#5 = 0#64 ++ be32 w2 ++ be32 kp)
    (hx9 : s.readReg64 (.gpr 9#5) = 0x200000#64)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.zeroExtend 64 typ ||| BitVec.zeroExtend 64 kp <<< 32)
    (hx10 : s.readReg64 (.gpr 10#5) = BitVec.zeroExtend 64 w3)
    (hnext : ∀ s' : State, s'.pc = 0x2191a8#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readVReg128 0#5 = 0#64 ++ t →
      s'.readVReg128 1#5 = be32 w2 ++ be32 w2 ++ be32 w2 ++ be32 kp →
      s'.readVReg128 2#5 = 0#64 ++ be32 w3 ++ be32 w2 →
      s'.readVReg128 3#5 = 0xfffffff0fffffff8#64 ++ 0x00000000ffffffe8#64 →
      s'.readVReg128 4#5 = be32 kp ++ be32 kp ++ be32 kp ++ typ →
      s'.readVReg128 5#5 = 0xfffffff0fffffff8#64 ++ 0#64 →
      s'.readReg64 (.gpr 8#5) = BitVec.setWidth 64 (be32 w3) →
      s'.readReg64 (.gpr 9#5) = BitVec.setWidth 64 layer →
      s'.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) → s'.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) →
      s'.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) → s'.readReg64 (.gpr 12#5) = s.readReg64 (.gpr 12#5) →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s' (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗ F) post) :
    SepWP Harness.Text.textProg target s (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗ F) post := by
  have hcode := tv_hasCode
  simp only [Ad, Tables, Tab2] at hnext ⊢
  wp_sym_steps 17
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, rv_mem, ite_true, ite_false, hv0, hv1, hv2, hv3, hv4, hx8, hx9, hx10]
    clear hnext hcode hv0 hv1 hv2 hv3 hv4 hx8 hx9 hx10 hx22 hpc hrun hal
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, List.foldl_cons, List.foldl_nil, Id.run, bind_pure_comp,
      pure_bind, id_pure, id_bind, List.range_succ, List.range_zero, List.foldl_append,
      List.nil_append, List.cons_append, Int.reduceToNat, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    lanes
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, rv_mem, ite_true, ite_false, hv0, hv1, hv2, hv3, hv4, hx8, hx9, hx10]
    clear hnext hcode hv0 hv1 hv2 hv3 hv4 hx8 hx9 hx10 hx22 hpc hrun hal
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, List.foldl_cons, List.foldl_nil, Id.run, bind_pure_comp,
      pure_bind, id_pure, id_bind, List.range_succ, List.range_zero, List.foldl_append,
      List.nil_append, List.cons_append, Int.reduceToNat, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    lanes
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, rv_mem, ite_true, ite_false, hv0, hv1, hv2, hv3, hv4, hx8, hx9, hx10]
    clear hnext hcode hv0 hv1 hv2 hv3 hv4 hx8 hx9 hx10 hx22 hpc hrun hal
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, List.foldl_cons, List.foldl_nil, Id.run, bind_pure_comp,
      pure_bind, id_pure, id_bind, List.range_succ, List.range_zero, List.foldl_append,
      List.nil_append, List.cons_append, Int.reduceToNat, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    lanes
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, rv_mem, ite_true, ite_false, hv0, hv1, hv2, hv3, hv4, hx8, hx9, hx10]
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, rv_mem, ite_true, ite_false, hv0, hv1, hv2, hv3, hv4, hx8, hx9, hx10]
    clear hnext hcode hv0 hv1 hv2 hv3 hv4 hx8 hx9 hx10 hx22 hpc hrun hal
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, List.foldl_cons, List.foldl_nil, Id.run, bind_pure_comp,
      pure_bind, id_pure, id_bind, List.range_succ, List.range_zero, List.foldl_append,
      List.nil_append, List.cons_append, Int.reduceToNat, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    lanes
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, rv_mem, ite_true, ite_false, hv0, hv1, hv2, hv3, hv4, hx8, hx9, hx10]
  · simp [wp_norm, hx10, Vec.rvbe]
  · simp [wp_norm, hx9]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · k_stepped10

end Harness.Sha2.ThashVals16
