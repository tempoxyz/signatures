/-
`hash::thash::<16>`: `start::<16>`, the inlined absorb of the 16-byte value, then the inlined
`finish` (copy, pad, permute, 16 bytes out).
-/
import Harness.Shake.Thash16Loops
import Harness.Shake.Thash16Out
import Harness.Shake.Start16Ok
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16

namespace Harness.Shake.Thash16

arm64_proof_prelude

/-- A call to `start::<16>`, by its contract. -/
theorem call_start16 (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (s : State) (out src a : BitVec 64) (seed : List (BitVec 8)) (hseed : seed.length = 16)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22bfb8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = out)
    (hx1 : s.readReg64 (.gpr 1#5) = src) (hx2 : s.readReg64 (.gpr 2#5) = a)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((out ↦₆₄* (result seed layer tree typ kp w2 w3).1) ∗
         ((out + 200#64) ↦₆₄ BitVec.ofNat 64 (result seed layer tree typ kp w2 w3).2) ∗
         (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗ F)
        post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 208 ∗ (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ Tables ∗ rc ∗
        stackFrameAt s.sp 512 ∗ F) post := by
  refine SepWP.call_subroutine_frame h16
    (x := (out, src, a, seed, layer, tree, typ, kp, w2, w3)) (F := F) hpc hrun hal hlr
    ?_ ?_ ?_ ?_
  · intro R hm
    simp only [start16Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hseed⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [start16Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [start16Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [start16Spec, sepConj_assoc]

set_option maxHeartbeats 8000000 in
/-- Entry to the return from `start::<16>`: the frame is opened, `x19..x22`, `fp` and `lr`
saved, and the sponge at `sp + 16` holds `PK.seed ‖ ADRS` absorbed. -/
theorem pro (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (s : State) (out src a vp : BitVec 64) (seed : List (BitVec 8)) (hseed : seed.length = 16)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32)
    (c0 c1 c2 c3 c4 c5 : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b568#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = out) (hx1 : s.readReg64 (.gpr 1#5) = src)
    (hx2 : s.readReg64 (.gpr 2#5) = a) (hx3 : s.readReg64 (.gpr 3#5) = vp)
    (hnext : ∀ s1 : State, s1.pc = 0x22b58c#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 480#64 → s1.readReg64 (.gpr 19#5) = out →
      s1.readReg64 (.gpr 20#5) = vp → s1.readReg64 (.gpr 21#5) = s.sp - 480#64 + 16#64 →
      KeepRegs [22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s1 →
      SepWP Harness.Text.textProg target s1
        (((s.sp - 480#64 + 16#64) ↦₆₄* (result seed layer tree typ kp w2 w3).1) ∗
         ((s.sp - 480#64 + 16#64 + 200#64) ↦₆₄
           BitVec.ofNat 64 (result seed layer tree typ kp w2 w3).2) ∗
         (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ Tables ∗ rc ∗
         stackFrameAt (s.sp - 480#64) 512 ∗
         ((s.sp - 48#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗
         ((s.sp - 40#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
         ((s.sp - 32#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗
         ((s.sp - 24#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
         ((s.sp - 16#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗
         ((s.sp - 8#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp - 480#64 + 16#64) 208 ∗ (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗
       Tables ∗ rc ∗ stackFrameAt (s.sp - 480#64) 512 ∗
       ((s.sp - 48#64) ↦₆₄ c0) ∗ ((s.sp - 40#64) ↦₆₄ c1) ∗ ((s.sp - 32#64) ↦₆₄ c2) ∗
       ((s.sp - 24#64) ↦₆₄ c3) ∗ ((s.sp - 16#64) ↦₆₄ c4) ∗ ((s.sp - 8#64) ↦₆₄ c5) ∗ F) post := by
  have hcode := thash16_hasCode
  have e1 : s.sp - 480#64 + 432#64 = s.sp - 48#64 := by bv_omega
  have e2 : s.sp - 480#64 + 440#64 = s.sp - 40#64 := by bv_omega
  have e3 : s.sp - 480#64 + 448#64 = s.sp - 32#64 := by bv_omega
  have e4 : s.sp - 480#64 + 456#64 = s.sp - 24#64 := by bv_omega
  have e5 : s.sp - 480#64 + 464#64 = s.sp - 16#64 := by bv_omega
  have e6 : s.sp - 480#64 + 472#64 = s.sp - 8#64 := by bv_omega
  wp_sym_steps 9
  refine sepWP_of_pre_eq ?_ (call_start16 h16 _ (s.sp - 480#64 + 16#64) src a seed hseed layer tree
    typ kp w2 w3
    (((s.sp - 48#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗ ((s.sp - 40#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗
     ((s.sp - 32#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗ ((s.sp - 24#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
     ((s.sp - 16#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗ ((s.sp - 8#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗ F)
    0x22b58c#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · simp only [wp_norm]; try bv_omega
  · simp [wp_norm, hx1]
  · simp [wp_norm, hx2]
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  refine sepWP_of_pre_eq ?_ (hnext sf hpcf hrunf half hspf (by rw [c19]) (by rw [c20])
    (by rw [c21]; bv_omega) ⟨fun r hr => ?_, cfp, cv⟩)
  · simp only [wp_norm]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h <;> subst h <;> assumption

set_option maxHeartbeats 8000000 in
/-- The inlined `finish` up to the squeeze: the sponge is copied to `sp + 224` (`memcpy`), the
copy padded and permuted. -/
theorem fin (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (pos : BitVec 64)
    (hpos : pos.toNat < 136) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22b5f0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22b640#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) →
      (∀ r ∈ [21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5],
        s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) →
      s'.readReg64 Reg.fp = s.readReg64 Reg.fp → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 224#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 424#64) ↦₆₄ pos) ∗ ((s.sp + 16#64) ↦ₛ unpackL (A ++ [pos])) ∗ rc ∗
         stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 224#64) 208 ∗ ((s.sp + 16#64) ↦ₛ unpackL (A ++ [pos])) ∗ rc ∗
        stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := thash16_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [← hbs]
  wp_sym_steps 5
  refine call_memcpy hmc _ (s.sp + 224#64) (s.sp + 16#64) _ (by omega) _ 0x22b604#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hbs]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [← sponge_bytes _ A hA pos, BitVec.add_assoc]
  simp only [BitVec.reduceAdd]
  rw [← hspf] at c20 ⊢
  rw [sepConj_assoc]
  wp_sym_steps 3
  have hc : (200#64).ule pos = false := by
    unfold BitVec.ule; simp only [decide_eq_false_iff_not, Nat.not_le, BitVec.toNat_ofNat]; omega
  simp only [hc, Bool.false_eq_true, ite_false]
  wp_sym_steps 5
  have hi : (pos >>> 3).toNat < A.length := by rw [hA, idx_toNat]; omega
  have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
  rw [pointsToWords64_focus_idx (sf.sp + 224#64) A (pos >>> 3) hi hsh, ← and_neg8_eq pos]
  wp_sym_steps 3
  rw [and_neg8_eq pos, words_update_idx (sf.sp + 224#64) A (pos >>> 3) _ hi hsh]
  generalize hL1 : A.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
  rw [pointsToWords64_focus (sf.sp + 224#64) L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  wp_sym_steps 3
  rw [show sf.sp + 224#64 + 128#64 = sf.sp + 224#64 + BitVec.ofNat 64 (8 * 16) from rfl,
    show BitVec.ofNat 64 136 = BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 224#64) L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  rw [pad_eq]
  refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 224#64) (Sponge.pad A pos.toNat)
    (by rw [Sponge.pad_length, hA])
    (((sf.sp + 424#64) ↦₆₄ pos) ∗ ((sf.sp + 16#64) ↦ₛ unpackL (A ++ [pos])) ∗ F) 0x22b640#64
    target post ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm, hspf]
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
  simp only [wp_norm] at hsp2 d19 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
  refine sepWP_of_pre_eq ?_ (hnext s2 hpc2 hrun2 hal2 (hsp2.trans hspf) (d19.trans c19) ?_
    (dfp.trans cfp) (dv.trans cv))
  · simp only [wp_norm, hspf]; ac_rfl
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h <;> subst h
    · exact d21.trans c21
    · exact d22.trans c22
    · exact d23.trans c23
    · exact d24.trans c24
    · exact d25.trans c25
    · exact d26.trans c26
    · exact d27.trans c27
    · exact d28.trans c28

end Harness.Shake.Thash16
