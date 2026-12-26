/-
sha256_from's epilogue (0x21a4d4 … ret): the big-endian digest of the state words written to out,
the callee-saved registers restored and the frame popped.
-/
import Harness.Sha2.Sha256FromMid
import Harness.Shake.Thash32Ok
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SF256
open Harness.Sha2.Sched

arm64_proof_prelude

theorem db0 (t : BitVec 32) :
    BitVec.zeroExtend 8 (rev32_64 (BitVec.setWidth 64 t)) = t.extractLsb' 24 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, Harness.Adrs.rev32_64_getLsbD,
    BitVec.getLsbD_extractLsb']
  iterate 8 (rcases i with _ | i; · simp)
  omega

theorem dbk (t : BitVec 32) (k : Nat) (hk : k = 8 ∨ k = 16 ∨ k = 24) :
    BitVec.zeroExtend 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (rev32_64 (BitVec.setWidth 64 t))) >>> k) =
      t.extractLsb' (24 - k) 8 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.zeroExtend_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
    Harness.Adrs.rev32_64_getLsbD, BitVec.getLsbD_extractLsb']
  rcases hk with rfl | rfl | rfl <;>
  · iterate 8 (rcases i with _ | i; · simp)
    omega

theorem db8 (t : BitVec 32) :
    BitVec.zeroExtend 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (rev32_64 (BitVec.setWidth 64 t))) >>> 8) =
      t.extractLsb' 16 8 := dbk t 8 (by decide)
theorem db16 (t : BitVec 32) :
    BitVec.zeroExtend 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (rev32_64 (BitVec.setWidth 64 t))) >>> 16) =
      t.extractLsb' 8 8 := dbk t 16 (by decide)
theorem db24 (t : BitVec 32) :
    BitVec.zeroExtend 8 (BitVec.setWidth 64 (BitVec.setWidth 32 (rev32_64 (BitVec.setWidth 64 t))) >>> 24) =
      t.extractLsb' 0 8 := dbk t 24 (by decide)

set_option maxHeartbeats 64000000 in
/-- The epilogue on the expanded cells: each out byte is the specified state-word byte. -/
theorem fin_core (s : State) (S out : BitVec 64) (t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 32)
    (o0 o1 o2 o3 v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a4d4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hS : StR s [t0, t1, t2, t3, t4, t5, t6, t7])
    (hnext : ∀ (s' : State) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31 : BitVec 8),
      d0 = t0.extractLsb' 24 8 → d1 = t0.extractLsb' 16 8 → d2 = t0.extractLsb' 8 8 → d3 = t0.extractLsb' 0 8 → d4 = t1.extractLsb' 24 8 → d5 = t1.extractLsb' 16 8 → d6 = t1.extractLsb' 8 8 → d7 = t1.extractLsb' 0 8 → d8 = t2.extractLsb' 24 8 → d9 = t2.extractLsb' 16 8 → d10 = t2.extractLsb' 8 8 → d11 = t2.extractLsb' 0 8 → d12 = t3.extractLsb' 24 8 → d13 = t3.extractLsb' 16 8 → d14 = t3.extractLsb' 8 8 → d15 = t3.extractLsb' 0 8 → d16 = t4.extractLsb' 24 8 → d17 = t4.extractLsb' 16 8 → d18 = t4.extractLsb' 8 8 → d19 = t4.extractLsb' 0 8 → d20 = t5.extractLsb' 24 8 → d21 = t5.extractLsb' 16 8 → d22 = t5.extractLsb' 8 8 → d23 = t5.extractLsb' 0 8 → d24 = t6.extractLsb' 24 8 → d25 = t6.extractLsb' 16 8 → d26 = t6.extractLsb' 8 8 → d27 = t6.extractLsb' 0 8 → d28 = t7.extractLsb' 24 8 → d29 = t7.extractLsb' 16 8 → d30 = t7.extractLsb' 8 8 → d31 = t7.extractLsb' 0 8 →
      s'.pc = v30 → s'.status = .Running → s'.spAligned = true → s'.sp = S + 416#64 →
      s'.readReg64 (.gpr 19#5) = v19 → s'.readReg64 (.gpr 20#5) = v20 →
      s'.readReg64 (.gpr 21#5) = v21 → s'.readReg64 (.gpr 22#5) = v22 →
      s'.readReg64 (.gpr 23#5) = v23 → s'.readReg64 (.gpr 24#5) = v24 →
      s'.readReg64 (.gpr 25#5) = v25 → s'.readReg64 (.gpr 26#5) = v26 →
      s'.readReg64 (.gpr 27#5) = v27 → s'.readReg64 (.gpr 28#5) = v28 →
      s'.readReg64 (.gpr 29#5) = v29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((S + 24#64) ↦₆₄ out) ∗ (out ↦₈ d0) ∗ ((out + 1#64) ↦₈ d1) ∗ ((out + 2#64) ↦₈ d2) ∗ ((out + 3#64) ↦₈ d3) ∗ ((out + 4#64) ↦₈ d4) ∗ ((out + 5#64) ↦₈ d5) ∗ ((out + 6#64) ↦₈ d6) ∗ ((out + 7#64) ↦₈ d7) ∗ ((out + 8#64) ↦₈ d8) ∗ ((out + 9#64) ↦₈ d9) ∗ ((out + 10#64) ↦₈ d10) ∗ ((out + 11#64) ↦₈ d11) ∗ ((out + 12#64) ↦₈ d12) ∗ ((out + 13#64) ↦₈ d13) ∗ ((out + 14#64) ↦₈ d14) ∗ ((out + 15#64) ↦₈ d15) ∗ ((out + 16#64) ↦₈ d16) ∗ ((out + 17#64) ↦₈ d17) ∗ ((out + 18#64) ↦₈ d18) ∗ ((out + 19#64) ↦₈ d19) ∗ ((out + 20#64) ↦₈ d20) ∗ ((out + 21#64) ↦₈ d21) ∗ ((out + 22#64) ↦₈ d22) ∗ ((out + 23#64) ↦₈ d23) ∗ ((out + 24#64) ↦₈ d24) ∗ ((out + 25#64) ↦₈ d25) ∗ ((out + 26#64) ↦₈ d26) ∗ ((out + 27#64) ↦₈ d27) ∗ ((out + 28#64) ↦₈ d28) ∗ ((out + 29#64) ↦₈ d29) ∗ ((out + 30#64) ↦₈ d30) ∗ ((out + 31#64) ↦₈ d31) ∗
       ((S + 320#64) ↦₆₄ v29) ∗ ((S + 328#64) ↦₆₄ v30) ∗ ((S + 336#64) ↦₆₄ v28) ∗
       ((S + 344#64) ↦₆₄ v27) ∗ ((S + 352#64) ↦₆₄ v26) ∗ ((S + 360#64) ↦₆₄ v25) ∗
       ((S + 368#64) ↦₆₄ v24) ∗ ((S + 376#64) ↦₆₄ v23) ∗ ((S + 384#64) ↦₆₄ v22) ∗
       ((S + 392#64) ↦₆₄ v21) ∗ ((S + 400#64) ↦₆₄ v20) ∗ ((S + 408#64) ↦₆₄ v19) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((S + 24#64) ↦₆₄ out) ∗
       (out ↦₆₄ o0) ∗ ((out + 8#64) ↦₆₄ o1) ∗ ((out + 16#64) ↦₆₄ o2) ∗ ((out + 24#64) ↦₆₄ o3) ∗
       ((S + 320#64) ↦₆₄ v29) ∗ ((S + 328#64) ↦₆₄ v30) ∗ ((S + 336#64) ↦₆₄ v28) ∗
       ((S + 344#64) ↦₆₄ v27) ∗ ((S + 352#64) ↦₆₄ v26) ∗ ((S + 360#64) ↦₆₄ v25) ∗
       ((S + 368#64) ↦₆₄ v24) ∗ ((S + 376#64) ↦₆₄ v23) ∗ ((S + 384#64) ↦₆₄ v22) ∗
       ((S + 392#64) ↦₆₄ v21) ∗ ((S + 400#64) ↦₆₄ v20) ∗ ((S + 408#64) ↦₆₄ v19) ∗ F) post := by
  have hcode := sf256_hasCode
  subst hsp
  obtain ⟨r23, r19, r29, r28, r27, r26, r25, r4⟩ := hS
  simp only [List.getD_cons_zero, List.getD_cons_succ] at r23 r19 r29 r28 r27 r26 r25 r4
  rw [Harness.Shake.Thash32.tword out o0, Harness.Shake.Thash32.tword (out + 8#64) o1,
    Harness.Shake.Thash32.tword (out + 16#64) o2, Harness.Shake.Thash32.tword (out + 24#64) o3]
  simp only [sepConj_assoc, BitVec.add_assoc, BitVec.reduceAdd] at hnext ⊢
  wp_sym_steps 80
  refine hnext _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  all_goals try simp only [db0, db8, db16, db24]
  simp [wp_norm]

theorem toByte4 (t : BitVec 32) :
    Spec.toByte t.toNat 4 = [t.extractLsb' 24 8, t.extractLsb' 16 8, t.extractLsb' 8 8,
      t.extractLsb' 0 8] := by
  simp [Spec.toByte, List.range_succ, BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

/-- The digest of eight state words, byte by byte. -/
theorem digest8 (t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 32) :
    digest [t0, t1, t2, t3, t4, t5, t6, t7] = [t0.extractLsb' 24 8, t0.extractLsb' 16 8, t0.extractLsb' 8 8, t0.extractLsb' 0 8, t1.extractLsb' 24 8, t1.extractLsb' 16 8, t1.extractLsb' 8 8, t1.extractLsb' 0 8, t2.extractLsb' 24 8, t2.extractLsb' 16 8, t2.extractLsb' 8 8, t2.extractLsb' 0 8, t3.extractLsb' 24 8, t3.extractLsb' 16 8, t3.extractLsb' 8 8, t3.extractLsb' 0 8, t4.extractLsb' 24 8, t4.extractLsb' 16 8, t4.extractLsb' 8 8, t4.extractLsb' 0 8, t5.extractLsb' 24 8, t5.extractLsb' 16 8, t5.extractLsb' 8 8, t5.extractLsb' 0 8, t6.extractLsb' 24 8, t6.extractLsb' 16 8, t6.extractLsb' 8 8, t6.extractLsb' 0 8, t7.extractLsb' 24 8, t7.extractLsb' 16 8, t7.extractLsb' 8 8, t7.extractLsb' 0 8] := by
  simp only [digest, List.flatMap_cons, List.flatMap_nil, toByte4, List.cons_append,
    List.nil_append, List.append_nil]

set_option maxRecDepth 100000 in
theorem out_cells (out : BitVec 64) (t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 32) :
    (out ↦ₛ digest [t0, t1, t2, t3, t4, t5, t6, t7]) = ((out ↦₈ t0.extractLsb' 24 8) ∗ ((out + 1#64) ↦₈ t0.extractLsb' 16 8) ∗ ((out + 2#64) ↦₈ t0.extractLsb' 8 8) ∗ ((out + 3#64) ↦₈ t0.extractLsb' 0 8) ∗ ((out + 4#64) ↦₈ t1.extractLsb' 24 8) ∗ ((out + 5#64) ↦₈ t1.extractLsb' 16 8) ∗ ((out + 6#64) ↦₈ t1.extractLsb' 8 8) ∗ ((out + 7#64) ↦₈ t1.extractLsb' 0 8) ∗ ((out + 8#64) ↦₈ t2.extractLsb' 24 8) ∗ ((out + 9#64) ↦₈ t2.extractLsb' 16 8) ∗ ((out + 10#64) ↦₈ t2.extractLsb' 8 8) ∗ ((out + 11#64) ↦₈ t2.extractLsb' 0 8) ∗ ((out + 12#64) ↦₈ t3.extractLsb' 24 8) ∗ ((out + 13#64) ↦₈ t3.extractLsb' 16 8) ∗ ((out + 14#64) ↦₈ t3.extractLsb' 8 8) ∗ ((out + 15#64) ↦₈ t3.extractLsb' 0 8) ∗ ((out + 16#64) ↦₈ t4.extractLsb' 24 8) ∗ ((out + 17#64) ↦₈ t4.extractLsb' 16 8) ∗ ((out + 18#64) ↦₈ t4.extractLsb' 8 8) ∗ ((out + 19#64) ↦₈ t4.extractLsb' 0 8) ∗ ((out + 20#64) ↦₈ t5.extractLsb' 24 8) ∗ ((out + 21#64) ↦₈ t5.extractLsb' 16 8) ∗ ((out + 22#64) ↦₈ t5.extractLsb' 8 8) ∗ ((out + 23#64) ↦₈ t5.extractLsb' 0 8) ∗ ((out + 24#64) ↦₈ t6.extractLsb' 24 8) ∗ ((out + 25#64) ↦₈ t6.extractLsb' 16 8) ∗ ((out + 26#64) ↦₈ t6.extractLsb' 8 8) ∗ ((out + 27#64) ↦₈ t6.extractLsb' 0 8) ∗ ((out + 28#64) ↦₈ t7.extractLsb' 24 8) ∗ ((out + 29#64) ↦₈ t7.extractLsb' 16 8) ∗ ((out + 30#64) ↦₈ t7.extractLsb' 8 8) ∗ ((out + 31#64) ↦₈ t7.extractLsb' 0 8)) := by
  rw [digest8]
  conv => lhs; rw [show out = out + BitVec.ofNat 64 0 by simp]
  simp only [pointsToBytes_cons_off, pointsToBytes_nil, sepConj_emp, Nat.reduceAdd]
  simp only [BitVec.add_zero]

theorem mr32 (a : BitVec 64) :
    memRegion a 32 = ∃∗ c0, ∃∗ c1, ∃∗ c2, ∃∗ c3,
      (a ↦₆₄ c0) ∗ ((a + 8#64) ↦₆₄ c1) ∗ ((a + 16#64) ↦₆₄ c2) ∗ ((a + 24#64) ↦₆₄ c3) := by
  rw [memRegion_uncons _ (n := 32) (by decide) (by decide), show (32 : Nat) - 8 = 24 from rfl,
    memRegion_uncons _ (n := 24) (by decide) (by decide), show (24 : Nat) - 8 = 16 from rfl,
    memRegion_uncons _ (n := 16) (by decide) (by decide), show (16 : Nat) - 8 = 8 from rfl,
    memRegion_uncons _ (n := 8) (by decide) (by decide), show (8 : Nat) - 8 = 0 from rfl,
    memRegion_zero]
  simp only [sepExists_sepConj_right, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]

set_option maxHeartbeats 64000000 in
/-- 0x21a4d4 to the return: the digest of the state words written to out, the callee-saved
registers restored from the frame and the frame popped. -/
theorem fin (s : State) (S out : BitVec 64) (t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 32)
    (v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a4d4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hS : StR s [t0, t1, t2, t3, t4, t5, t6, t7])
    (hnext : ∀ s' : State,
      s'.pc = v30 → s'.status = .Running → s'.spAligned = true → s'.sp = S + 416#64 →
      s'.readReg64 (.gpr 19#5) = v19 → s'.readReg64 (.gpr 20#5) = v20 →
      s'.readReg64 (.gpr 21#5) = v21 → s'.readReg64 (.gpr 22#5) = v22 →
      s'.readReg64 (.gpr 23#5) = v23 → s'.readReg64 (.gpr 24#5) = v24 →
      s'.readReg64 (.gpr 25#5) = v25 → s'.readReg64 (.gpr 26#5) = v26 →
      s'.readReg64 (.gpr 27#5) = v27 → s'.readReg64 (.gpr 28#5) = v28 →
      s'.readReg64 (.gpr 29#5) = v29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((S + 24#64) ↦₆₄ out) ∗ (out ↦ₛ digest [t0, t1, t2, t3, t4, t5, t6, t7]) ∗
         ((S + 320#64) ↦₆₄ v29) ∗ ((S + 328#64) ↦₆₄ v30) ∗ ((S + 336#64) ↦₆₄ v28) ∗
       ((S + 344#64) ↦₆₄ v27) ∗ ((S + 352#64) ↦₆₄ v26) ∗ ((S + 360#64) ↦₆₄ v25) ∗
       ((S + 368#64) ↦₆₄ v24) ∗ ((S + 376#64) ↦₆₄ v23) ∗ ((S + 384#64) ↦₆₄ v22) ∗
       ((S + 392#64) ↦₆₄ v21) ∗ ((S + 400#64) ↦₆₄ v20) ∗ ((S + 408#64) ↦₆₄ v19) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((S + 24#64) ↦₆₄ out) ∗ memRegion out 32 ∗ ((S + 320#64) ↦₆₄ v29) ∗ ((S + 328#64) ↦₆₄ v30) ∗ ((S + 336#64) ↦₆₄ v28) ∗
       ((S + 344#64) ↦₆₄ v27) ∗ ((S + 352#64) ↦₆₄ v26) ∗ ((S + 360#64) ↦₆₄ v25) ∗
       ((S + 368#64) ↦₆₄ v24) ∗ ((S + 376#64) ↦₆₄ v23) ∗ ((S + 384#64) ↦₆₄ v22) ∗
       ((S + 392#64) ↦₆₄ v21) ∗ ((S + 400#64) ↦₆₄ v20) ∗ ((S + 408#64) ↦₆₄ v19) ∗ F) post := by
  rw [mr32 out]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun o0 => SepWP.exists_elim fun o1 => SepWP.exists_elim fun o2 =>
    SepWP.exists_elim fun o3 => ?_
  refine pre_eq (by simp only [sepConj_assoc]) (fin_core s S out t0 t1 t2 t3 t4 t5 t6 t7 o0 o1 o2 o3
    v29 v30 v28 v27 v26 v25 v24 v23 v22 v21 v20 v19 F target post hpc hrun hal hsp hS ?_)
  intro s' d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 d16 d17 d18 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 d29 d30 d31
  intro hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15 hd16 hd17 hd18 hd19 hd20 hd21 hd22 hd23 hd24 hd25 hd26 hd27 hd28 hd29 hd30 hd31
  intro h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  subst hd0 hd1 hd2 hd3 hd4 hd5 hd6 hd7 hd8 hd9 hd10 hd11 hd12 hd13 hd14 hd15 hd16 hd17 hd18 hd19 hd20 hd21 hd22 hd23 hd24 hd25 hd26 hd27 hd28 hd29 hd30 hd31
  refine pre_eq ?_ (hnext s' h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16)
  rw [out_cells]
  simp only [sepConj_assoc]

end Harness.Sha2.SF256
