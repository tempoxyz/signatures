/-
`slh_sign_internal::<16>`'s inlined `PRF_msg` finish: copy the sponge at `sp + 448` to
`sp + 656`, pad, permute (`0x22a28c` to `0x22a2dc`), then extract the first 16 bytes with NEON
into `R` at `sp + 208` while setting up the `h_msg` call (`0x22a2dc` to `0x22a37c`).
-/
import Harness.Shake.Sign16Code
import Harness.Shake.Xmss16Chain
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Thash16 Harness.Shake.Start16

namespace Harness.Shake.Sign16

arm64_proof_prelude

/-- Registers the finish leaves alone (`x19` becomes the copy pointer). -/
abbrev KF : List (BitVec 5) := [20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- The inlined `finish`: copy the sponge at `sp + 448` to `sp + 656`, pad, permute. -/
theorem sfin (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (pos : BitVec 64)
    (hpos : pos.toNat < 136) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a28c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22a2dc#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs KF s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 656#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 856#64) ↦₆₄ pos) ∗ ((s.sp + 448#64) ↦ₛ unpackL (A ++ [pos])) ∗ rc ∗
         stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 656#64) 208 ∗ ((s.sp + 448#64) ↦ₛ unpackL (A ++ [pos])) ∗ rc ∗
        stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := sign16_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [← hbs]
  wp_sym_steps 5
  refine call_memcpy hmc _ (s.sp + 656#64) (s.sp + 448#64) _ (by omega) _ 0x22a2a0#64 target post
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
  have h19 : sf.readReg64 (.gpr 19#5) = sf.sp + 656#64 := by rw [c19, hspf]
  rw [← hspf]
  rw [sepConj_assoc]
  wp_sym_steps 3
  have hc : (200#64).ule pos = false := by
    unfold BitVec.ule; simp only [decide_eq_false_iff_not, Nat.not_le, BitVec.toNat_ofNat]; omega
  simp only [hc, Bool.false_eq_true, ite_false]
  wp_sym_steps 5
  have hi : (pos >>> 3).toNat < A.length := by rw [hA, idx_toNat]; omega
  have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
  rw [pointsToWords64_focus_idx (sf.sp + 656#64) A (pos >>> 3) hi hsh, ← and_neg8_eq pos]
  wp_sym_steps 3
  rw [and_neg8_eq pos, words_update_idx (sf.sp + 656#64) A (pos >>> 3) _ hi hsh]
  generalize hL1 : A.set (pos >>> 3).toNat _ = L1
  have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
  rw [pointsToWords64_focus (sf.sp + 656#64) L1 16 (by omega)]
  simp only [Nat.reduceMul, Nat.reduceAdd]
  have e784 : sf.sp + 784#64 = sf.sp + 656#64 + 128#64 := by bv_omega
  rw [← e784]
  wp_sym_steps 3
  rw [e784, show sf.sp + 656#64 + 128#64 = sf.sp + 656#64 + BitVec.ofNat 64 (8 * 16) from rfl,
    show sf.sp + 656#64 + 136#64 = sf.sp + 656#64 + BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
    show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 656#64) L1 16 _ (by omega)]
  wp_sym_step
  subst hL1
  rw [pad_eq]
  refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 656#64) (Sponge.pad A pos.toNat)
    (by rw [Sponge.pad_length, hA])
    (((sf.sp + 856#64) ↦₆₄ pos) ∗ ((sf.sp + 448#64) ↦ₛ unpackL (A ++ [pos])) ∗ F) 0x22a2dc#64
    target post ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrunf]
  · unfold State.spAligned at *; simpa [wp_norm] using half
  · simp [wp_norm]
  · simp [wp_norm, hspf]
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2
  obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
  simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
  refine sepWP_of_pre_eq ?_ (hnext s2 hpc2 hrun2 hal2 (hsp2.trans hspf)
    ⟨fun r hr => ?_, dfp.trans cfp, dv.trans cv⟩)
  · simp only [wp_norm, hspf]; ac_rfl
  · simp only [KF, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;> subst h
    · exact d20.trans c20
    · exact d21.trans c21
    · exact d22.trans c22
    · exact d23.trans c23
    · exact d24.trans c24
    · exact d25.trans c25
    · exact d26.trans c26
    · exact d27.trans c27
    · exact d28.trans c28

/-- The shift tables `slh_sign_internal` copies to `sp + 80 .. sp + 144`. -/
abbrev TabG (sp : BitVec 64) : SepProp :=
  ((sp + 80#64) ↦₆₄ 0#64) ∗ ((sp + 88#64) ↦₆₄ 0xfffffffffffffff8#64) ∗
  ((sp + 96#64) ↦₆₄ 0xffffffffffffffd0#64) ∗ ((sp + 104#64) ↦₆₄ 0xffffffffffffffc8#64) ∗
  ((sp + 112#64) ↦₆₄ 0xfffffffffffffff0#64) ∗ ((sp + 120#64) ↦₆₄ 0xffffffffffffffe8#64) ∗
  ((sp + 128#64) ↦₆₄ 0xffffffffffffffe0#64) ∗ ((sp + 136#64) ↦₆₄ 0xffffffffffffffd8#64)

/-- Eight stack words of anything, where `TabG` goes. -/
abbrev TabZ (sp t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 64) : SepProp :=
  ((sp + 80#64) ↦₆₄ t0) ∗ ((sp + 88#64) ↦₆₄ t1) ∗ ((sp + 96#64) ↦₆₄ t2) ∗
  ((sp + 104#64) ↦₆₄ t3) ∗ ((sp + 112#64) ↦₆₄ t4) ∗ ((sp + 120#64) ↦₆₄ t5) ∗
  ((sp + 128#64) ↦₆₄ t6) ∗ ((sp + 136#64) ↦₆₄ t7)

set_option maxHeartbeats 80000000 in
/-- The NEON extraction of `R` and the `h_msg` argument setup. -/
theorem sneon (s : State) (l0 l1 z0 z1 t0 t1 t2 t3 t4 t5 t6 t7 p m : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a2dc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx28 : s.readReg64 (.gpr 28#5) = p)
    (hnext : ∀ (s' : State) (c0 c1 : BitVec 64), c0 = l0 → c1 = l1 →
      s'.pc = 0x22a37c#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 .x0 = s.sp + 224#64 → s'.readReg64 .x1 = m →
      s'.readReg64 .x2 = s.sp + 208#64 → s'.readReg64 (.gpr 3#5) = 0x1244662#64 →
      s'.readReg64 (.gpr 4#5) = 0x1244672#64 →
      s'.readReg64 (.gpr 5#5) = s.readReg64 (.gpr 21#5) →
      s'.readReg64 (.gpr 6#5) = s.readReg64 (.gpr 20#5) →
      s'.readReg64 (.gpr 22#5) = 0x1244662#64 →
      KeepRegs [19#5, 20#5, 21#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 656#64) ↦₆₄ l0) ∗ ((s.sp + 664#64) ↦₆₄ l1) ∗ Tables2 ∗ TabG s.sp ∗
         ((p + 8#64) ↦₆₄ m) ∗ ((s.sp + 208#64) ↦₆₄ c0) ∗ ((s.sp + 216#64) ↦₆₄ c1) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 656#64) ↦₆₄ l0) ∗ ((s.sp + 664#64) ↦₆₄ l1) ∗ Tables2 ∗
       TabZ s.sp t0 t1 t2 t3 t4 t5 t6 t7 ∗
       ((p + 8#64) ↦₆₄ m) ∗ ((s.sp + 208#64) ↦₆₄ z0) ∗ ((s.sp + 216#64) ↦₆₄ z1) ∗ F) post := by
  have hcode := sign16_hasCode
  simp only [TabG, TabZ, Tables2] at hnext ⊢
  wp_sym_steps 40
  refine hnext _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try simp [wp_norm, hrun, hx28]
  · neon_word
  · neon_word
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Sign16
