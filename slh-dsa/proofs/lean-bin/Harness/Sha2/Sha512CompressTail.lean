/-
`compress_portable`'s tail: the schedule copied for the rounds (`memcpy`), the state loaded,
the round loop, the state added back and stored, the registers restored, the return.
-/
import Harness.Sha2.Sha512CompressRound
import Harness.Sha2.Sha512CompressSched
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.C512

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
/-- From the loop exit: `out[i] = st[i] + v_i`, registers restored, return. -/
theorem epi (s : State) (b out : BitVec 64) (a bb c d e f g h t0 t1 t2 t3 t4 t5 t6 t7
    o0 o1 o2 o3 o4 o5 o6 o7 v29 v30 v24 v23 v22 v21 v20 v19 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x221510#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = b) (hx19 : s.readReg64 (.gpr 19#5) = out)
    (h7 : s.readReg64 (.gpr 7#5) = a) (h4 : s.readReg64 (.gpr 4#5) = bb)
    (h1 : s.readReg64 (.gpr 1#5) = c) (h0 : s.readReg64 (.gpr 0#5) = d)
    (h6 : s.readReg64 (.gpr 6#5) = e) (h2 : s.readReg64 (.gpr 2#5) = f)
    (h18 : s.readReg64 (.gpr 18#5) = g) (h17 : s.readReg64 (.gpr 17#5) = h)
    (h12 : s.readReg64 (.gpr 12#5) = t0) (h14 : s.readReg64 (.gpr 14#5) = t1)
    (h8 : s.readReg64 (.gpr 8#5) = t2) (h9 : s.readReg64 (.gpr 9#5) = t3)
    (h10 : s.readReg64 (.gpr 10#5) = t4) (h11 : s.readReg64 (.gpr 11#5) = t5)
    (h16 : s.readReg64 (.gpr 16#5) = t6) (h15 : s.readReg64 (.gpr 15#5) = t7)
    (hnext : ∀ s' : State, s'.pc = v30 → s'.status = .Running → s'.sp = b + 1376#64 →
      s'.readReg64 (.gpr 19#5) = v19 → s'.readReg64 (.gpr 20#5) = v20 →
      s'.readReg64 (.gpr 21#5) = v21 → s'.readReg64 (.gpr 22#5) = v22 →
      s'.readReg64 (.gpr 23#5) = v23 → s'.readReg64 (.gpr 24#5) = v24 →
      s'.readReg64 Reg.fp = v29 → KeepRegsV [25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        ((out ↦₆₄ (a + t0)) ∗ ((out + 8#64) ↦₆₄ (bb + t1)) ∗ ((out + 16#64) ↦₆₄ (c + t2)) ∗
         ((out + 24#64) ↦₆₄ (d + t3)) ∗ ((out + 32#64) ↦₆₄ (e + t4)) ∗
         ((out + 40#64) ↦₆₄ (f + t5)) ∗ ((out + 48#64) ↦₆₄ (g + t6)) ∗
         ((out + 56#64) ↦₆₄ (h + t7)) ∗
         ((b + 1312#64) ↦₆₄ v29) ∗ ((b + 1320#64) ↦₆₄ v30) ∗ ((b + 1328#64) ↦₆₄ v24) ∗
         ((b + 1336#64) ↦₆₄ v23) ∗ ((b + 1344#64) ↦₆₄ v22) ∗ ((b + 1352#64) ↦₆₄ v21) ∗
         ((b + 1360#64) ↦₆₄ v20) ∗ ((b + 1368#64) ↦₆₄ v19) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((out ↦₆₄ o0) ∗ ((out + 8#64) ↦₆₄ o1) ∗ ((out + 16#64) ↦₆₄ o2) ∗
       ((out + 24#64) ↦₆₄ o3) ∗ ((out + 32#64) ↦₆₄ o4) ∗
       ((out + 40#64) ↦₆₄ o5) ∗ ((out + 48#64) ↦₆₄ o6) ∗ ((out + 56#64) ↦₆₄ o7) ∗
       ((b + 1312#64) ↦₆₄ v29) ∗ ((b + 1320#64) ↦₆₄ v30) ∗ ((b + 1328#64) ↦₆₄ v24) ∗
       ((b + 1336#64) ↦₆₄ v23) ∗ ((b + 1344#64) ↦₆₄ v22) ∗ ((b + 1352#64) ↦₆₄ v21) ∗
       ((b + 1360#64) ↦₆₄ v20) ∗ ((b + 1368#64) ↦₆₄ v19) ∗ F) post := by
  have hcode := c512_hasCode
  subst hsp hx19
  wp_sym_steps 18
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try simp [wp_norm, hrun]
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 32000000 in
/-- From the schedule loop's exit to the return. -/
theorem tail (hmc : MemcpyOk) (s : State) (b out stp : BitVec 64) (wl : List (BitVec 64))
    (hwl : wl.length = 80) (t0 t1 t2 t3 t4 t5 t6 t7
    o0 o1 o2 o3 o4 o5 o6 o7 v29 v30 v24 v23 v22 v21 v20 v19 : BitVec 64) (F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x221434#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = b) (hx19 : s.readReg64 (.gpr 19#5) = out) (hx20 : s.readReg64 (.gpr 20#5) = stp)
    (hnext : ∀ s' : State, s'.pc = v30 → s'.status = .Running → s'.sp = b + 1376#64 →
      s'.readReg64 (.gpr 19#5) = v19 → s'.readReg64 (.gpr 20#5) = v20 →
      s'.readReg64 (.gpr 21#5) = v21 → s'.readReg64 (.gpr 22#5) = v22 →
      s'.readReg64 (.gpr 23#5) = v23 → s'.readReg64 (.gpr 24#5) = v24 →
      s'.readReg64 Reg.fp = v29 → KeepRegsV [25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        ((out ↦₆₄ ((rounds wl (t0, t1, t2, t3, t4, t5, t6, t7) 80).1 + t0)) ∗
         ((out + 8#64) ↦₆₄ ((rounds wl (t0, t1, t2, t3, t4, t5, t6, t7) 80).2.1 + t1)) ∗
         ((out + 16#64) ↦₆₄ ((rounds wl (t0, t1, t2, t3, t4, t5, t6, t7) 80).2.2.1 + t2)) ∗
         ((out + 24#64) ↦₆₄ ((rounds wl (t0, t1, t2, t3, t4, t5, t6, t7) 80).2.2.2.1 + t3)) ∗
         ((out + 32#64) ↦₆₄ ((rounds wl (t0, t1, t2, t3, t4, t5, t6, t7) 80).2.2.2.2.1 + t4)) ∗
         ((out + 40#64) ↦₆₄ ((rounds wl (t0, t1, t2, t3, t4, t5, t6, t7) 80).2.2.2.2.2.1 + t5)) ∗
         ((out + 48#64) ↦₆₄ ((rounds wl (t0, t1, t2, t3, t4, t5, t6, t7) 80).2.2.2.2.2.2.1 + t6)) ∗
         ((out + 56#64) ↦₆₄ ((rounds wl (t0, t1, t2, t3, t4, t5, t6, t7) 80).2.2.2.2.2.2.2 + t7)) ∗
         ((b + 1312#64) ↦₆₄ v29) ∗ ((b + 1320#64) ↦₆₄ v30) ∗ ((b + 1328#64) ↦₆₄ v24) ∗
         ((b + 1336#64) ↦₆₄ v23) ∗ ((b + 1344#64) ↦₆₄ v22) ∗ ((b + 1352#64) ↦₆₄ v21) ∗
         ((b + 1360#64) ↦₆₄ v20) ∗ ((b + 1368#64) ↦₆₄ v19) ∗
         ((b + 32#64) ↦ₛ enc64 wl) ∗ ((b + 672#64) ↦ₛ enc64 wl) ∗
         (stp ↦₆₄ t0) ∗ ((stp + 8#64) ↦₆₄ t1) ∗ ((stp + 16#64) ↦₆₄ t2) ∗ ((stp + 24#64) ↦₆₄ t3) ∗
         ((stp + 32#64) ↦₆₄ t4) ∗ ((stp + 40#64) ↦₆₄ t5) ∗ ((stp + 48#64) ↦₆₄ t6) ∗
         ((stp + 56#64) ↦₆₄ t7) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (b + 32#64) 640 ∗ ((b + 672#64) ↦ₛ enc64 wl) ∗
       (stp ↦₆₄ t0) ∗ ((stp + 8#64) ↦₆₄ t1) ∗ ((stp + 16#64) ↦₆₄ t2) ∗ ((stp + 24#64) ↦₆₄ t3) ∗
       ((stp + 32#64) ↦₆₄ t4) ∗ ((stp + 40#64) ↦₆₄ t5) ∗ ((stp + 48#64) ↦₆₄ t6) ∗
       ((stp + 56#64) ↦₆₄ t7) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
       (out ↦₆₄ o0) ∗ ((out + 8#64) ↦₆₄ o1) ∗ ((out + 16#64) ↦₆₄ o2) ∗
       ((out + 24#64) ↦₆₄ o3) ∗ ((out + 32#64) ↦₆₄ o4) ∗
       ((out + 40#64) ↦₆₄ o5) ∗ ((out + 48#64) ↦₆₄ o6) ∗ ((out + 56#64) ↦₆₄ o7) ∗
       ((b + 1312#64) ↦₆₄ v29) ∗ ((b + 1320#64) ↦₆₄ v30) ∗ ((b + 1328#64) ↦₆₄ v24) ∗
       ((b + 1336#64) ↦₆₄ v23) ∗ ((b + 1344#64) ↦₆₄ v22) ∗ ((b + 1352#64) ↦₆₄ v21) ∗
       ((b + 1360#64) ↦₆₄ v20) ∗ ((b + 1368#64) ↦₆₄ v19) ∗ F) post := by
  have hcode := c512_hasCode
  subst hsp
  have hlen : (enc64 wl).length = 640 := by rw [enc64_length, hwl]
  wp_sym_steps 5
  rw [show memRegion (s.sp + 32#64) 640 = memRegion (s.sp + 32#64) (enc64 wl).length by rw [hlen]]
  refine call_memcpy hmc _ (s.sp + 32#64) (s.sp + 672#64) (enc64 wl) (by omega) _ 0x221448#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hlen]
  intro s1 hpc1 hrun1 hal1 hsp1 hcs1 _
  have hk1 := KeepRegs.of_calleeSaved (rs := [25#5, 26#5, 27#5, 28#5]) (by decide) hcs1
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs1
  simp only [wp_norm] at hsp1 c19 c20 c21
  rw [hx20] at c20
  rw [hx19] at c19
  wp_sym_steps 15
  have hc : ((s.sp + 32#64) ↦ₛ enc64 wl) = cells (s.sp + 32#64) 0 (wl.map some) := by
    rw [cells_enc64]; simp only [Nat.mul_zero, BitVec.add_zero]
  rw [hc]
  refine pre_eq (by ac_rfl) (round_loop (s.sp + 32#64) wl hwl (t0, t1, t2, t3, t4, t5, t6, t7) 80 0 _
    (((s.sp + 672#64) ↦ₛ enc64 wl) ∗
       (stp ↦₆₄ t0) ∗ ((stp + 8#64) ↦₆₄ t1) ∗ ((stp + 16#64) ↦₆₄ t2) ∗ ((stp + 24#64) ↦₆₄ t3) ∗
       ((stp + 32#64) ↦₆₄ t4) ∗ ((stp + 40#64) ↦₆₄ t5) ∗ ((stp + 48#64) ↦₆₄ t6) ∗
       ((stp + 56#64) ↦₆₄ t7) ∗
       (out ↦₆₄ o0) ∗ ((out + 8#64) ↦₆₄ o1) ∗ ((out + 16#64) ↦₆₄ o2) ∗
       ((out + 24#64) ↦₆₄ o3) ∗ ((out + 32#64) ↦₆₄ o4) ∗
       ((out + 40#64) ↦₆₄ o5) ∗ ((out + 48#64) ↦₆₄ o6) ∗ ((out + 56#64) ↦₆₄ o7) ∗
       ((s.sp + 1312#64) ↦₆₄ v29) ∗ ((s.sp + 1320#64) ↦₆₄ v30) ∗ ((s.sp + 1328#64) ↦₆₄ v24) ∗
       ((s.sp + 1336#64) ↦₆₄ v23) ∗ ((s.sp + 1344#64) ↦₆₄ v22) ∗ ((s.sp + 1352#64) ↦₆₄ v21) ∗
       ((s.sp + 1360#64) ↦₆₄ v20) ∗ ((s.sp + 1368#64) ↦₆₄ v19) ∗ F)
    target post rfl (by decide) (by simp [wp_norm]) (by simp [wp_norm, hrun1])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal1) (by simp [wp_norm])
    (by simp [wp_norm, c21, hsp1]) (by simp [wp_norm]) ?_ ?_)
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm, rounds]
  intro s3 hpc3 hrun3 hal3 hsp3 hr3 h43 h23 hk3
  obtain ⟨r7, r5, r1, r0, r6, r20, r18, r17⟩ := hr3
  have K3 : KeepRegs [25#5, 26#5, 27#5, 28#5] s s3 := by
    obtain ⟨k1a, k1b, k1c⟩ := hk1
    obtain ⟨k3a, k3b, k3c⟩ := hk3
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have hr' := hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr'
      have a1 := k1a r hr
      have a3 := k3a r (by rcases hr' with rfl | rfl | rfl | rfl <;> decide)
      rcases hr' with rfl | rfl | rfl | rfl <;> simp [wp_norm] at a1 a3 ⊢ <;> rw [a3, a1]
    · simp [wp_norm] at k1b k3b ⊢; rw [k3b, k1b]
    · simp [wp_norm] at k1c k3c ⊢; rw [k3c, k1c]
  have q : ∀ r ∈ [3#5, 8#5, 9#5, 10#5, 11#5, 12#5, 14#5, 15#5, 16#5, 19#5, 21#5, 25#5, 26#5, 27#5, 28#5],
      s3.readReg64 (.gpr r) = _ := hk3.1
  have e12 := q 12#5 (by decide)
  have e14 := q 14#5 (by decide)
  have e8 := q 8#5 (by decide)
  have e9 := q 9#5 (by decide)
  have e10 := q 10#5 (by decide)
  have e11 := q 11#5 (by decide)
  have e16 := q 16#5 (by decide)
  have e15 := q 15#5 (by decide)
  have e19 := q 19#5 (by decide)
  simp only [wp_norm] at e12 e14 e8 e9 e10 e11 e16 e15 e19 hsp3
  rw [c19] at e19
  refine pre_eq (by ac_rfl) (epi s3 s.sp out _ _ _ _ _ _ _ _ t0 t1 t2 t3 t4 t5 t6 t7
    o0 o1 o2 o3 o4 o5 o6 o7 v29 v30 v24 v23 v22 v21 v20 v19
    ((0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ cells (s.sp + 32#64) 0 (List.map some wl) ∗
      ((s.sp + 672#64) ↦ₛ enc64 wl) ∗
      (stp ↦₆₄ t0) ∗ ((stp + 8#64) ↦₆₄ t1) ∗ ((stp + 16#64) ↦₆₄ t2) ∗ ((stp + 24#64) ↦₆₄ t3) ∗
      ((stp + 32#64) ↦₆₄ t4) ∗ ((stp + 40#64) ↦₆₄ t5) ∗ ((stp + 48#64) ↦₆₄ t6) ∗
      ((stp + 56#64) ↦₆₄ t7) ∗ F)
    target post hpc3 hrun3 hal3 (hsp3.trans hsp1) e19 r7 h43 r1 r0 r6 h23 r18 r17
    e12 e14 e8 e9 e10 e11 e16 e15 ?_)
  intro s4 hpc4 hrun4 hsp4 g19 g20 g21 g22 g23 g24 gfp hk4
  exact pre_eq (by rw [hc]; ac_rfl) (hnext s4 hpc4 hrun4 hsp4 g19 g20 g21 g22 g23 g24 gfp
    (K3.toV.trans hk4))

end Harness.Sha2.C512
