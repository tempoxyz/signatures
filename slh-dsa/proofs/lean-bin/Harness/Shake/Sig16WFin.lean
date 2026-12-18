/-
`slh_sign_internal::<16>`'s inlined `finish` after a WOTS+ hash (secret-key PRF at `0x22823c`,
chain step at `0x228384`): copy the sponge at `sp + 480` to `sp + 688`, pad, permute; then the
NEON extraction of the 16-byte result into the chain value at `sp + 0x1b0` (`0x228288`,
`0x2283d0`).
-/
import Harness.Shake.Sig16Fin
import Harness.Shake.Fpk16Base
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Thash16 Harness.Shake.Start16

namespace Harness.Shake.Sig16

arm64_proof_prelude

/-- Registers the WOTS finish leaves alone. -/
abbrev KW : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

/-- The two finish sites. -/
abbrev wfinPc (chain : Bool) : BitVec 64 := if chain then 0x228384#64 else 0x22823c#64

set_option maxHeartbeats 16000000 in
/-- The inlined `finish`: copy the sponge at `sp + 480` to `sp + 688` (`x29`), pad, permute. -/
theorem wfin (hmc : MemcpyOk) (chain : Bool) (s : State) (A : Sponge.Lanes) (hA : A.length = 25)
    (pos : BitVec 64) (hpos : pos.toNat < 136) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = wfinPc chain) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx29 : s.readReg64 (.gpr 29#5) = s.sp + 688#64)
    (hnext : ∀ s' : State, s'.pc = wfinPc chain + 76#64 → s'.status = .Running →
      s'.spAligned = true → s'.sp = s.sp → s'.readReg64 (.gpr 29#5) = s.sp + 688#64 →
      KeepRegs KW s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 688#64) ↦₆₄* Ref.keccakF (Sponge.pad A pos.toNat)) ∗
         ((s.sp + 888#64) ↦₆₄ pos) ∗ ((s.sp + 480#64) ↦ₛ unpackL (A ++ [pos])) ∗ rc ∗
         stackFrameAt s.sp 176 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 688#64) 208 ∗ ((s.sp + 480#64) ↦ₛ unpackL (A ++ [pos])) ∗ rc ∗
        stackFrameAt s.sp 176 ∗ F) post := by
  have hcode := sig16_hasCode
  have hbs : (unpackL (A ++ [pos])).length = 208 := by simp [unpackL_length, hA]
  rw [← hbs]
  have hpcN := hpc
  cases chain <;> simp only [wfinPc, Bool.false_eq_true, ite_false, ite_true] at hpc <;>
  · wp_sym_steps 4
    refine call_memcpy hmc _ (s.sp + 688#64) (s.sp + 480#64) _ (by omega) _ (s.pc + 16#64) target post
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    all_goals try first
      | (rw [hpc]; rfl)
      | (simp only [wp_norm]; rw [hpc]; rfl)
      | (unfold State.spAligned at *; simpa [wp_norm] using hal)
      | (simp [wp_norm, hrun, hbs]; done)
    intro sf hpcf hrunf half hspf hcs _
    obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
    rw [hpc] at hpcf
    simp only [BitVec.reduceAdd] at hpcf
    simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
    rw [← sponge_bytes _ A hA pos, BitVec.add_assoc]
    simp only [BitVec.reduceAdd]
    rw [← hspf] at hx29 ⊢
    have h29 : sf.readReg64 (.gpr 29#5) = sf.sp + 688#64 := by
      first | rw [cfp, hx29] | (simp only [wp_norm] at cfp ⊢; rw [cfp, hx29])
    rw [sepConj_assoc]
    wp_sym_steps 4
    have hc : (200#64).ule pos = false := by
      unfold BitVec.ule; simp only [decide_eq_false_iff_not, Nat.not_le, BitVec.toNat_ofNat]; omega
    simp only [hc, Bool.false_eq_true, ite_false]
    wp_sym_steps 3
    have hi : (pos >>> 3).toNat < A.length := by rw [hA, idx_toNat]; omega
    have hsh : 8 * (pos >>> 3).toNat < 2 ^ 64 := by rw [idx_toNat]; omega
    rw [pointsToWords64_focus_idx (sf.sp + 688#64) A (pos >>> 3) hi hsh]
    wp_sym_steps 3
    rw [words_update_idx (sf.sp + 688#64) A (pos >>> 3) _ hi hsh]
    generalize hL1 : A.set (pos >>> 3).toNat _ = L1
    have hL1len : L1.length = 25 := by rw [← hL1, List.length_set, hA]
    wp_sym_steps 1
    rw [pointsToWords64_focus (sf.sp + 688#64) L1 16 (by omega)]
    simp only [Nat.reduceMul, Nat.reduceAdd]
    wp_sym_steps 3
    rw [show sf.sp + 688#64 + 128#64 = sf.sp + 688#64 + BitVec.ofNat 64 (8 * 16) from rfl,
      show sf.sp + 688#64 + 136#64 = sf.sp + 688#64 + BitVec.ofNat 64 (8 * (16 + 1)) from rfl,
      show (17 : Nat) = 16 + 1 from rfl, words_update (sf.sp + 688#64) L1 16 _ (by omega)]
    wp_sym_step
    subst hL1
    rw [pad_eq]
    refine sepWP_of_pre_eq ?_ (call_permute _ (sf.sp + 688#64) (Sponge.pad A pos.toNat)
      (by rw [Sponge.pad_length, hA])
      (((sf.sp + 888#64) ↦₆₄ pos) ∗ ((sf.sp + 480#64) ↦ₛ unpackL (A ++ [pos])) ∗ F) (s.pc + 76#64)
      target post ?_ ?_ ?_ ?_ ?_ ?_)
    all_goals try first
      | (rw [hpc]; rfl)
      | (simp only [wp_norm]; rw [hpc]; rfl)
      | (unfold State.spAligned at *; simpa [wp_norm] using half)
      | (simp [wp_norm, hrunf, hspf]; done)
      | (simp only [wp_norm]; ac_rfl)
    intro s2 hpc2 hrun2 hal2 hsp2 hcs2
    obtain ⟨d19, d20, d21, d22, d23, d24, d25, d26, d27, d28, dfp, dv⟩ := hcs2
    simp only [wp_norm] at hsp2 d19 d20 d21 d22 d23 d24 d25 d26 d27 d28 dfp dv
    refine sepWP_of_pre_eq ?_ (hnext s2 (by rw [hpc2, hpcN]) hrun2 hal2 (hsp2.trans hspf)
      ?_ ⟨fun r hr => ?_, dfp.trans cfp, dv.trans cv⟩)
    · simp only [wp_norm, hspf]; ac_rfl
    · first | rw [dfp, h29, hspf] | (simp only [wp_norm] at dfp ⊢; rw [dfp, h29, hspf])
    · simp only [KW, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h
      · exact d19.trans c19
      · exact d20.trans c20
      · exact d21.trans c21
      · exact d22.trans c22
      · exact d23.trans c23
      · exact d24.trans c24
      · exact d25.trans c25
      · exact d26.trans c26
      · exact d27.trans c27
      · exact d28.trans c28

set_option maxHeartbeats 80000000 in
/-- `0x228288`: the NEON extraction of the secret key into the chain value at `sp + 0x1b0`, and
chain `c`'s digit loaded into `x19` from the digits at `dp`. -/
theorem wneonP (s : State) (l0 l1 z0 z1 dp : BitVec 64) (dv : BitVec 32) (c : Nat)
    (hc : c < 2 ^ 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x228288#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 c)
    (hnext : ∀ (s' : State) (c0 c1 : BitVec 64), c0 = l0 → c1 = l1 →
      s'.pc = 0x2282e8#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = BitVec.setWidth 64 dv →
      KeepRegs [20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 688#64) ↦₆₄ l0) ∗ ((s.sp + 696#64) ↦₆₄ l1) ∗ TabG s.sp ∗
         ((s.sp + 88#64) ↦₆₄ dp) ∗ ((dp + BitVec.ofNat 64 (4 * c)) ↦₃₂ dv) ∗
         ((s.sp + 432#64) ↦₆₄ c0) ∗ ((s.sp + 440#64) ↦₆₄ c1) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 688#64) ↦₆₄ l0) ∗ ((s.sp + 696#64) ↦₆₄ l1) ∗ TabG s.sp ∗
       ((s.sp + 88#64) ↦₆₄ dp) ∗ ((dp + BitVec.ofNat 64 (4 * c)) ↦₃₂ dv) ∗
       ((s.sp + 432#64) ↦₆₄ z0) ∗ ((s.sp + 440#64) ↦₆₄ z1) ∗ F) post := by
  have hcode := sig16_hasCode
  simp only [TabG] at hnext ⊢
  rw [← Fpk16.shl2 c (by omega)] at hnext ⊢
  wp_sym_steps 24
  refine hnext _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try simp [wp_norm, hrun]
  · neon_word
  · neon_word
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

set_option maxHeartbeats 80000000 in
/-- `0x2283d0`: the NEON extraction of the new chain value into `sp + 0x1b0`, the step counter
`x21` incremented and compared with the digit in `x19`. -/
theorem wneonC (s : State) (l0 l1 z0 z1 : BitVec 64) (j dg : Nat) (hj : j < dg) (hdg : dg < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2283d0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 dg)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 j)
    (hnext : ∀ (s' : State) (c0 c1 : BitVec 64), c0 = l0 → c1 = l1 →
      s'.pc = (if j + 1 = dg then 0x228434#64 else 0x2282f0#64) → s'.status = .Running →
      s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (j + 1) →
      KeepRegs [19#5, 20#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 688#64) ↦₆₄ l0) ∗ ((s.sp + 696#64) ↦₆₄ l1) ∗ TabG s.sp ∗
         ((s.sp + 432#64) ↦₆₄ c0) ∗ ((s.sp + 440#64) ↦₆₄ c1) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 688#64) ↦₆₄ l0) ∗ ((s.sp + 696#64) ↦₆₄ l1) ∗ TabG s.sp ∗
       ((s.sp + 432#64) ↦₆₄ z0) ∗ ((s.sp + 440#64) ↦₆₄ z1) ∗ F) post := by
  have hcode := sig16_hasCode
  simp only [TabG] at hnext ⊢
  wp_sym_steps 25
  have hj1 : BitVec.setWidth 32 (BitVec.ofNat 64 j) + 1#32 = BitVec.ofNat 32 (j + 1) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  simp only [hj1]
  refine hnext _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try simp [wp_norm, hrun]
  · neon_word
  · neon_word
  · have hiff : BitVec.ofNat 32 (j + 1) = BitVec.ofNat 32 dg → j + 1 = dg := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this; omega
    by_cases h : j + 1 = dg
    · simp [h]
    · rw [if_neg h, if_neg (fun e => h (hiff e))]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · apply BitVec.eq_of_toNat_eq
    simp [wp_norm, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Sig16
