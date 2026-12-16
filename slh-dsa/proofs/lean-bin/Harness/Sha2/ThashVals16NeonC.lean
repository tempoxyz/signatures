/-
thash_values::<16>'s address bytes, 0x2191a8 to 0x219274: the 22 compressed ADRS bytes stored to the
stack buffer at sp+16 (layer, tree, type, keypair, chain and hash words).
-/
import Harness.Sha2.ThashVals16NeonB
import Harness.Sha2.ThashVals16Vec2
open Arm64 ProofLib Harness.MemOps Harness.Adrs

namespace Harness.Sha2.ThashVals16
open Harness.Sha2.Sched Harness.Sha2.SF256 Harness.Sha2.Kg16

arm64_proof_prelude

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- 0x2191a8 to 0x219210: the layer, tree and last word bytes stored; type, kp and w2 bytes in x10. -/
theorem nC1 (s : State) (a : BitVec 64) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp w2 w3 : BitVec 32) (o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 : BitVec 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2191a8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx23 : s.readReg64 (.gpr 23#5) = s.sp + 16#64) (hx12 : s.readReg64 (.gpr 12#5) = s.sp + 17#64)
    (hv0 : s.readVReg128 0#5 = 0#64 ++ rev64 tree)
    (hv1 : s.readVReg128 1#5 = be32 w2 ++ be32 w2 ++ be32 w2 ++ be32 kp)
    (hv2 : s.readVReg128 2#5 = 0#64 ++ be32 w3 ++ be32 w2)
    (hv3 : s.readVReg128 3#5 = 0xfffffff0fffffff8#64 ++ 0x00000000ffffffe8#64)
    (hv4 : s.readVReg128 4#5 = be32 kp ++ be32 kp ++ be32 kp ++ typ)
    (hv5 : s.readVReg128 5#5 = 0xfffffff0fffffff8#64 ++ 0#64)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.setWidth 64 (be32 w3))
    (hx9 : s.readReg64 (.gpr 9#5) = BitVec.setWidth 64 layer)
    (hnext : ∀ (s' : State) (v0 v1 v2 v4 v5 v6 v7 v8 v21 : BitVec 8),
      v0 = layer.extractLsb' 0 8 → v1 = tree.extractLsb' 56 8 → v2 = tree.extractLsb' 48 8 →
      v4 = tree.extractLsb' 32 8 → v5 = tree.extractLsb' 24 8 → v6 = tree.extractLsb' 16 8 →
      v7 = tree.extractLsb' 8 8 → v8 = tree.extractLsb' 0 8 → v21 = w3.extractLsb' 0 8 →
      s'.pc = 0x219210#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readVReg128 0#5 = (be32 w3 >>> 16) ++ (be32 w3 >>> 8) ++ be32 w3 ++ (be32 w2 >>> 24) →
      s'.readReg64 (.gpr 10#5) = w2.extractLsb' 8 8 ++ w2.extractLsb' 16 8 ++ w2.extractLsb' 24 8 ++
        kp.extractLsb' 0 8 ++ kp.extractLsb' 8 8 ++ kp.extractLsb' 16 8 ++ kp.extractLsb' 24 8 ++
        typ.extractLsb' 0 8 →
      s'.readReg64 (.gpr 12#5) = rev64 tree >>> 16 →
      s'.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) → s'.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) →
      s'.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s' (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗
       ((s.sp + 16#64) ↦₈ v0) ∗
       ((s.sp + 17#64) ↦₈ v1) ∗
       ((s.sp + 18#64) ↦₈ v2) ∗
       ((s.sp + 19#64) ↦₈ o3) ∗
       ((s.sp + 20#64) ↦₈ v4) ∗
       ((s.sp + 21#64) ↦₈ v5) ∗
       ((s.sp + 22#64) ↦₈ v6) ∗
       ((s.sp + 23#64) ↦₈ v7) ∗
       ((s.sp + 24#64) ↦₈ v8) ∗
       ((s.sp + 25#64) ↦₈ o9) ∗
       ((s.sp + 26#64) ↦₈ o10) ∗
       ((s.sp + 27#64) ↦₈ o11) ∗
       ((s.sp + 28#64) ↦₈ o12) ∗
       ((s.sp + 29#64) ↦₈ o13) ∗
       ((s.sp + 30#64) ↦₈ o14) ∗
       ((s.sp + 31#64) ↦₈ o15) ∗
       ((s.sp + 32#64) ↦₈ o16) ∗
       ((s.sp + 33#64) ↦₈ o17) ∗
       ((s.sp + 34#64) ↦₈ o18) ∗
       ((s.sp + 35#64) ↦₈ o19) ∗
       ((s.sp + 36#64) ↦₈ o20) ∗
       ((s.sp + 37#64) ↦₈ v21) ∗ F) post) :
    SepWP Harness.Text.textProg target s (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗
       ((s.sp + 16#64) ↦₈ o0) ∗
       ((s.sp + 17#64) ↦₈ o1) ∗
       ((s.sp + 18#64) ↦₈ o2) ∗
       ((s.sp + 19#64) ↦₈ o3) ∗
       ((s.sp + 20#64) ↦₈ o4) ∗
       ((s.sp + 21#64) ↦₈ o5) ∗
       ((s.sp + 22#64) ↦₈ o6) ∗
       ((s.sp + 23#64) ↦₈ o7) ∗
       ((s.sp + 24#64) ↦₈ o8) ∗
       ((s.sp + 25#64) ↦₈ o9) ∗
       ((s.sp + 26#64) ↦₈ o10) ∗
       ((s.sp + 27#64) ↦₈ o11) ∗
       ((s.sp + 28#64) ↦₈ o12) ∗
       ((s.sp + 29#64) ↦₈ o13) ∗
       ((s.sp + 30#64) ↦₈ o14) ∗
       ((s.sp + 31#64) ↦₈ o15) ∗
       ((s.sp + 32#64) ↦₈ o16) ∗
       ((s.sp + 33#64) ↦₈ o17) ∗
       ((s.sp + 34#64) ↦₈ o18) ∗
       ((s.sp + 35#64) ↦₈ o19) ∗
       ((s.sp + 36#64) ↦₈ o20) ∗
       ((s.sp + 37#64) ↦₈ o21) ∗ F) post := by
  have hcode := tv_hasCode
  simp only [Ad, Tables, Tab2] at hnext ⊢
  wp_sym_steps 26
  refine hnext _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Vec.tr8 layer
  · exact Vec.rb0 tree
  · exact Vec.rb1 tree
  · exact Vec.rb3 tree
  · exact Vec.rb4 tree
  · exact Vec.rb5 tree
  · exact Vec.rb6 tree
  · exact Vec.rb7 tree
  · exact Vec.w3b0 w3
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, rv_mem, ite_true, ite_false, hv0, hv1, hv2, hv3, hv4, hv5, hx8, hx9, hx12, hx23]
    clear hnext hcode hv0 hv1 hv2 hv3 hv4 hv5 hx8 hx9 hx12 hx23 hpc hrun hal
    try simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, List.foldl_cons, List.foldl_nil, Id.run, bind_pure_comp,
      pure_bind, id_pure, id_bind, List.range_succ, List.range_zero, List.foldl_append,
      List.nil_append, List.cons_append, Int.reduceToNat, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    lanes2
  · simp (config := { decide := true }) only [rv_w, rv_r64, rv_pc, rv_mem, ite_true, ite_false, hv0, hv1, hv2, hv3, hv4, hv5, hx8, hx9, hx12, hx23]
    clear hnext hcode hv0 hv1 hv2 hv3 hv4 hv5 hx8 hx9 hx12 hx23 hpc hrun hal
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, List.foldl_cons, List.foldl_nil, Id.run, bind_pure_comp,
      pure_bind, id_pure, id_bind, List.range_succ, List.range_zero, List.foldl_append,
      List.nil_append, List.cons_append, Int.reduceToNat, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    lanes2
    simp only [wp_norm]
    simp only [be32]
    lanes2
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · k_stepped10

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- 0x219210 to 0x219274: the type, kp, w2 and remaining w3 bytes stored. -/
theorem nC2 (s : State) (a : BitVec 64) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp w2 w3 : BitVec 32) (o0 o1 o2 o3 o4 o5 o6 o7 o8 o9 o10 o11 o12 o13 o14 o15 o16 o17 o18 o19 o20 o21 : BitVec 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x219210#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx23 : s.readReg64 (.gpr 23#5) = s.sp + 16#64)
    (hv0 : s.readVReg128 0#5 = (be32 w3 >>> 16) ++ (be32 w3 >>> 8) ++ be32 w3 ++ (be32 w2 >>> 24))
    (hx10 : s.readReg64 (.gpr 10#5) = w2.extractLsb' 8 8 ++ w2.extractLsb' 16 8 ++ w2.extractLsb' 24 8 ++
        kp.extractLsb' 0 8 ++ kp.extractLsb' 8 8 ++ kp.extractLsb' 16 8 ++ kp.extractLsb' 24 8 ++
        typ.extractLsb' 0 8)
    (hx12 : s.readReg64 (.gpr 12#5) = rev64 tree >>> 16)
    (hnext : ∀ (s' : State) (v3 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v20 : BitVec 8),
      v3 = tree.extractLsb' 40 8 →
      v9 = typ.extractLsb' 0 8 →
      v10 = kp.extractLsb' 24 8 →
      v11 = kp.extractLsb' 16 8 →
      v12 = kp.extractLsb' 8 8 →
      v13 = kp.extractLsb' 0 8 →
      v14 = w2.extractLsb' 24 8 →
      v15 = w2.extractLsb' 16 8 →
      v16 = w2.extractLsb' 8 8 →
      v17 = w2.extractLsb' 0 8 →
      v18 = w3.extractLsb' 24 8 →
      v19 = w3.extractLsb' 16 8 →
      v20 = w3.extractLsb' 8 8 →
      s'.pc = 0x219274#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 0#5) = s.readReg64 (.gpr 0#5) → s'.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 1#5) →
      s'.readReg64 (.gpr 2#5) = s.readReg64 (.gpr 2#5) →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s' (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗
       ((s.sp + 16#64) ↦₈ o0) ∗
       ((s.sp + 17#64) ↦₈ o1) ∗
       ((s.sp + 18#64) ↦₈ o2) ∗
       ((s.sp + 19#64) ↦₈ v3) ∗
       ((s.sp + 20#64) ↦₈ o4) ∗
       ((s.sp + 21#64) ↦₈ o5) ∗
       ((s.sp + 22#64) ↦₈ o6) ∗
       ((s.sp + 23#64) ↦₈ o7) ∗
       ((s.sp + 24#64) ↦₈ o8) ∗
       ((s.sp + 25#64) ↦₈ v9) ∗
       ((s.sp + 26#64) ↦₈ v10) ∗
       ((s.sp + 27#64) ↦₈ v11) ∗
       ((s.sp + 28#64) ↦₈ v12) ∗
       ((s.sp + 29#64) ↦₈ v13) ∗
       ((s.sp + 30#64) ↦₈ v14) ∗
       ((s.sp + 31#64) ↦₈ v15) ∗
       ((s.sp + 32#64) ↦₈ v16) ∗
       ((s.sp + 33#64) ↦₈ v17) ∗
       ((s.sp + 34#64) ↦₈ v18) ∗
       ((s.sp + 35#64) ↦₈ v19) ∗
       ((s.sp + 36#64) ↦₈ v20) ∗
       ((s.sp + 37#64) ↦₈ o21) ∗ F) post) :
    SepWP Harness.Text.textProg target s (Ad a layer tree typ kp w2 w3 ∗ Tables ∗ Tab2 ∗
       ((s.sp + 16#64) ↦₈ o0) ∗
       ((s.sp + 17#64) ↦₈ o1) ∗
       ((s.sp + 18#64) ↦₈ o2) ∗
       ((s.sp + 19#64) ↦₈ o3) ∗
       ((s.sp + 20#64) ↦₈ o4) ∗
       ((s.sp + 21#64) ↦₈ o5) ∗
       ((s.sp + 22#64) ↦₈ o6) ∗
       ((s.sp + 23#64) ↦₈ o7) ∗
       ((s.sp + 24#64) ↦₈ o8) ∗
       ((s.sp + 25#64) ↦₈ o9) ∗
       ((s.sp + 26#64) ↦₈ o10) ∗
       ((s.sp + 27#64) ↦₈ o11) ∗
       ((s.sp + 28#64) ↦₈ o12) ∗
       ((s.sp + 29#64) ↦₈ o13) ∗
       ((s.sp + 30#64) ↦₈ o14) ∗
       ((s.sp + 31#64) ↦₈ o15) ∗
       ((s.sp + 32#64) ↦₈ o16) ∗
       ((s.sp + 33#64) ↦₈ o17) ∗
       ((s.sp + 34#64) ↦₈ o18) ∗
       ((s.sp + 35#64) ↦₈ o19) ∗
       ((s.sp + 36#64) ↦₈ o20) ∗
       ((s.sp + 37#64) ↦₈ o21) ∗ F) post := by
  have hcode := tv_hasCode
  simp only [Ad, Tables, Tab2] at hnext ⊢
  wp_sym_steps 25
  refine hnext _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact Vec.rb2 tree
  · clear hnext hcode hx23 hv0 hx10 hx12 hpc hrun hal; bv_slice
  · clear hnext hcode hx23 hv0 hx10 hx12 hpc hrun hal; bv_slice
  · clear hnext hcode hx23 hv0 hx10 hx12 hpc hrun hal; bv_slice
  · clear hnext hcode hx23 hv0 hx10 hx12 hpc hrun hal; bv_slice
  · clear hnext hcode hx23 hv0 hx10 hx12 hpc hrun hal; bv_slice
  · clear hnext hcode hx23 hv0 hx10 hx12 hpc hrun hal; bv_slice
  · clear hnext hcode hx23 hv0 hx10 hx12 hpc hrun hal; bv_slice
  · clear hnext hcode hx23 hv0 hx10 hx12 hpc hrun hal; bv_slice
  · clear hnext hcode hx23 hv0 hx10 hx12 hpc hrun hal; simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, List.foldl_cons, List.foldl_nil, Id.run, bind_pure_comp,
      pure_bind, id_pure, id_bind, List.range_succ, List.range_zero, List.foldl_append,
      List.nil_append, List.cons_append, Int.reduceToNat, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    simp only [be32]; bv_slice
  · clear hnext hcode hx23 hv0 hx10 hx12 hpc hrun hal; simp (config := { decide := true }) only [evalSimdDupScalar, getSimdLane, ite_true, ite_false]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, List.foldl_cons, List.foldl_nil, Id.run, bind_pure_comp,
      pure_bind, id_pure, id_bind, List.range_succ, List.range_zero, List.foldl_append,
      List.nil_append, List.cons_append, Int.reduceToNat, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceShiftRight, Nat.reduceMul, BitVec.reduceShiftLeft, BitVec.reduceSub, BitVec.reduceHShiftLeft']
    simp only [show (1#128 <<< 16) - 1#128 = 65535#128 from by decide]
    simp only [be32]; bv_slice
  · clear hnext hcode hx23 hv0 hx10 hx12 hpc hrun hal; simp (config := { decide := true }) only [evalSimdDupScalar, getSimdLane, ite_true, ite_false]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, List.foldl_cons, List.foldl_nil, Id.run, bind_pure_comp,
      pure_bind, id_pure, id_bind, List.range_succ, List.range_zero, List.foldl_append,
      List.nil_append, List.cons_append, Int.reduceToNat, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceShiftRight, Nat.reduceMul, BitVec.reduceShiftLeft, BitVec.reduceSub, BitVec.reduceHShiftLeft']
    simp only [show (1#128 <<< 16) - 1#128 = 65535#128 from by decide]
    simp only [be32]; bv_slice
  · clear hnext hcode hx23 hv0 hx10 hx12 hpc hrun hal; simp (config := { decide := true }) only [evalSimdDupScalar, getSimdLane, ite_true, ite_false]
    simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, List.range',
      List.forIn_cons, List.forIn_nil, List.foldl_cons, List.foldl_nil, Id.run, bind_pure_comp,
      pure_bind, id_pure, id_bind, List.range_succ, List.range_zero, List.foldl_append,
      List.nil_append, List.cons_append, Int.reduceToNat, Nat.reduceMul, Nat.reduceSub, Nat.reduceAdd]
    simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod, Nat.reduceShiftRight, Nat.reduceMul, BitVec.reduceShiftLeft, BitVec.reduceSub, BitVec.reduceHShiftLeft']
    simp only [show (1#128 <<< 16) - 1#128 = 65535#128 from by decide]
    simp only [be32]; bv_slice
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · k_stepped10

end Harness.Sha2.ThashVals16
