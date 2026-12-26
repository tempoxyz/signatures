/-
sha256_from's first loop (0x21a1ec): for each whole 64-byte block of the message, the schedule
into sp+0x40, the 64 rounds, and the add-back into the state words w23, w19, w29, w28, w27, w26,
w25, w4.
-/
import Harness.Sha2.Sha256FromR2
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.SF256
open Harness.Sha2.Sched

arm64_proof_prelude

/-- The state words in the registers sha256_from keeps them in between blocks. -/
def StR (s : State) (w : List (BitVec 32)) : Prop :=
  s.readReg64 (.gpr 23#5) = BitVec.setWidth 64 (w.getD 0 0) ∧
  s.readReg64 (.gpr 19#5) = BitVec.setWidth 64 (w.getD 1 0) ∧
  s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 (w.getD 2 0) ∧
  s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 (w.getD 3 0) ∧
  s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 (w.getD 4 0) ∧
  s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 (w.getD 5 0) ∧
  s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 (w.getD 6 0) ∧
  s.readReg64 (.gpr 4#5) = BitVec.setWidth 64 (w.getD 7 0)

theorem StR_lit (s : State) (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) :
    StR s [a0, a1, a2, a3, a4, a5, a6, a7] =
    (s.readReg64 (.gpr 23#5) = BitVec.setWidth 64 a0 ∧
     s.readReg64 (.gpr 19#5) = BitVec.setWidth 64 a1 ∧
     s.readReg64 (.gpr 29#5) = BitVec.setWidth 64 a2 ∧
     s.readReg64 (.gpr 28#5) = BitVec.setWidth 64 a3 ∧
     s.readReg64 (.gpr 27#5) = BitVec.setWidth 64 a4 ∧
     s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 a5 ∧
     s.readReg64 (.gpr 25#5) = BitVec.setWidth 64 a6 ∧
     s.readReg64 (.gpr 4#5) = BitVec.setWidth 64 a7) := rfl

theorem list8 {α : Type} (l : List α) (h : l.length = 8) :
    ∃ a0 a1 a2 a3 a4 a5 a6 a7, l = [a0, a1, a2, a3, a4, a5, a6, a7] := by
  match l, h with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _ => exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩

theorem compress_eq (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) (b : List (BitVec 8))
    (r : Spec.SHA256.State)
    (hr : rounds (Spec.SHA256.schedule b) (w0, w1, w2, w3, w4, w5, w6, w7) 64 = r) :
    Spec.SHA256.compress [w0, w1, w2, w3, w4, w5, w6, w7] b =
      [r.1 + w0, r.2.1 + w1, r.2.2.1 + w2, r.2.2.2.1 + w3, r.2.2.2.2.1 + w4,
       r.2.2.2.2.2.1 + w5, r.2.2.2.2.2.2.1 + w6, r.2.2.2.2.2.2.2 + w7] := by
  unfold rounds at hr
  simp only [Spec.SHA256.compress, List.getElem!_cons_zero, List.getElem!_cons_succ]
  rw [hr]
  obtain ⟨a, b, c, d, e, f, g, h⟩ := r
  simp only [BitVec.add_comm]

theorem schedule_length (b : List (BitVec 8)) : (Spec.SHA256.schedule b).length = 64 := by
  have := schedule_enc_length b
  rw [enc32_length] at this
  omega

theorem ule_iff (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ule (BitVec.ofNat 64 b) = decide (a ≤ b) := by
  simp only [BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

theorem ult_iff (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]

set_option maxHeartbeats 16000000 in
/-- One pass of the first loop: the block at off. -/
theorem l1_body (hs : subroutine_ok Harness.Text.textProg 0x219a68#64 schedSpec)
    (s : State) (mp : BitVec 64) (msg : List (BitVec 8)) (st : List (BitVec 32)) (off : Nat)
    (hoff : off + 64 ≤ msg.length) (hlen2 : msg.length + 128 < 2 ^ 64) (hst : st.length = 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21a1ec#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length)
    (hx12 : s.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (off + 64))
    (hx20 : s.readReg64 (.gpr 20#5) = 0x200708#64)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 off)
    (hx22 : s.readReg64 (.gpr 22#5) = s.sp + 64#64)
    (hr : StR s st)
    (hnext : ∀ s' : State, s'.pc = (if off + 128 ≤ msg.length then 0x21a1ec#64 else 0x21a2e4#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (off + 128) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (off + 64) →
      StR s' (Spec.SHA256.compress st ((msg.drop off).take 64)) →
      KeepRegsV [20#5, 22#5] s s' →
      SepWP Harness.Text.textProg target s'
        (memRegion (s.sp + 64#64) 256 ∗ (mp ↦ₛ msg) ∗ ((s.sp + 48#64) ↦₆₄ mp) ∗
         ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 msg.length) ∗ KTab ∗ stackFrameAt s.sp 304 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 64#64) 256 ∗ (mp ↦ₛ msg) ∗ ((s.sp + 48#64) ↦₆₄ mp) ∗
       ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 msg.length) ∗ KTab ∗ stackFrameAt s.sp 304 ∗ F) post := by
  have hcode := sf256_hasCode
  have hlen : msg.length < 2 ^ 64 := by omega
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, rfl⟩ := list8 st hst
  rw [StR_lit] at hr
  obtain ⟨r23, r19, r29, r28, r27, r26, r25, r4⟩ := hr
  have e128 : BitVec.ofNat 64 (off + 64) + 64#64 = BitVec.ofNat 64 (off + 128) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  wp_sym_steps 6
  refine KeccakBin.Round.sepWP_of_pre_eq ?_ (call_sched hs _ (s.sp + 64#64) mp msg off hoff hlen
    (((s.sp + 48#64) ↦₆₄ mp) ∗ ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 msg.length) ∗ KTab ∗ F)
    0x21a204#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · (try simp only [wp_norm]) <;> ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hx2]
  · simp [wp_norm, hx21]
  intro s1 h1pc h1run h1al h1sp hcs1
  simp only [wp_norm] at h1sp
  have k1 := KeepRegs.of_calleeSaved
    (rs := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]) (by decide) hcs1
  obtain ⟨a1, fp1, v1⟩ := k1
  have q19 := a1 19#5 (by decide)
  have q20 := a1 20#5 (by decide)
  have q21 := a1 21#5 (by decide)
  have q22 := a1 22#5 (by decide)
  have q23 := a1 23#5 (by decide)
  have q24 := a1 24#5 (by decide)
  have q25 := a1 25#5 (by decide)
  have q26 := a1 26#5 (by decide)
  have q27 := a1 27#5 (by decide)
  have q28 := a1 28#5 (by decide)
  simp only [wp_norm, hx12, hx20, hx22, r19, r23, r25, r26, r27, r28, r4] at q19 q20 q21 q22 q23 q24 q25 q26 q27 q28 fp1
  rw [r29] at fp1
  have hW := schedule_length ((msg.drop off).take 64)
  have hc := cellsO_enc32 (s.sp + 64#64) (Spec.SHA256.schedule ((msg.drop off).take 64)) 0
  simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero] at hc
  rw [← hc]
  wp_sym_steps 10
  refine KeccakBin.Round.sepWP_of_pre_eq ?_ (r1_loop (s.sp + 64#64)
    (Spec.SHA256.schedule ((msg.drop off).take 64)) hW (w0, w1, w2, w3, w4, w5, w6, w7) 64 0 _
    ((mp ↦ₛ msg) ∗ ((s.sp + 48#64) ↦₆₄ mp) ∗ ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 msg.length) ∗
      stackFrameAt s.sp 304 ∗ F) target post (by omega) (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [State.sp_setPC, State.sp_writeReg64, reduceCtorEq, ite_false]
    generalize KTab = A
    generalize cellsO (s.sp + 64#64) 0 _ = B
    generalize (mp ↦ₛ msg) = C
    generalize ((s.sp + 48#64) ↦₆₄ mp) = D
    generalize ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 msg.length) = E
    generalize stackFrameAt s.sp 304 = G
    ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, h1run]
  · unfold State.spAligned at *; simpa [wp_norm, h1sp] using hal
  · simp [wp_norm, q20]
  · simp [wp_norm, q22]
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [wp_norm, rounds, q19, q23, q24, q25, q26, q27, q28, fp1]
  intro s2 h2pc h2run h2al h2sp h2r h2x15 h2x11 k2
  obtain ⟨g16, g14, g12, g9, g17, g18, g8, g10⟩ := h2r
  generalize hR : rounds (Spec.SHA256.schedule ((msg.drop off).take 64)) (w0, w1, w2, w3, w4, w5, w6, w7) 64 = R at g16 g14 g12 g9 g17 g18 g8 g10 h2x15 h2x11
  obtain ⟨a2, fp2, v2⟩ := k2
  have p4 := a2 4#5 (by decide)
  have p19 := a2 19#5 (by decide)
  have p20 := a2 20#5 (by decide)
  have p21 := a2 21#5 (by decide)
  have p22 := a2 22#5 (by decide)
  have p23 := a2 23#5 (by decide)
  have p25 := a2 25#5 (by decide)
  have p26 := a2 26#5 (by decide)
  have p27 := a2 27#5 (by decide)
  have p28 := a2 28#5 (by decide)
  simp only [wp_norm, q19, q20, q21, q22, q23, q24, q25, q26, q27, q28] at p4 p19 p20 p21 p22 p23 p25 p26 p27 p28 fp2
  try simp only [wp_norm] at fp2
  try rw [fp1] at fp2
  simp only [wp_norm] at h2sp
  rw [hc]
  refine SepWP.weaken_pre (Entails.trans (Entails.of_eq (sepConj_left_comm _ _ _))
    (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length (n := 256)
      (by rw [enc32_length, hW])))) ?_
  wp_sym_steps 12
  refine pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · generalize KTab = A
    generalize memRegion (s.sp + 64#64) 256 = B
    generalize (mp ↦ₛ msg) = C
    generalize ((s.sp + 48#64) ↦₆₄ mp) = D
    generalize ((s.sp + 56#64) ↦₆₄ BitVec.ofNat 64 msg.length) = E
    generalize stackFrameAt s.sp 304 = G
    ac_rfl
  · simp only [wp_norm, p21, e128]
    rw [ule_iff _ _ (by omega) hlen]
    by_cases h : off + 128 ≤ msg.length <;> simp [h]
  · simp [wp_norm, h2run]
  · unfold State.spAligned at *; simpa [wp_norm, h2sp, h1sp] using hal
  · simp [wp_norm, h2sp, h1sp]
  · simp [wp_norm]
  · simp [wp_norm, p21, e128]
  · simp [wp_norm, p21]
  · rw [compress_eq w0 w1 w2 w3 w4 w5 w6 w7 _ R hR, StR_lit]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [wp_norm, g16, g14, g12, g9, g17, g18, g8, g10, h2x15, h2x11, p4, p19, p23, p25, p26,
        p27, p28, fp2]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;> simp [wp_norm, p20, p22, hx20, hx22]
    · simp [wp_norm] at v1 v2 ⊢; rw [v2, v1]

set_option linter.deprecated false

theorem foldB_blk (st : List (BitVec 32)) (p : List (BitVec 8)) (k : Nat) :
    Spec.SHA256.compress (foldB st p k) ((p.drop (64 * k)).take 64) = foldB st p (k + 1) := by
  rw [foldB_succ]; rfl

set_option maxHeartbeats 4000000 in
/-- The whole first loop: from block k on, compress every whole block of msg. -/
theorem l1_loop (hs : subroutine_ok Harness.Text.textProg 0x219a68#64 schedSpec)
    (mp sp0 : BitVec 64) (msg : List (BitVec 8)) (st : List (BitVec 32))
    (hlen2 : msg.length + 128 < 2 ^ 64) (hst : st.length = 8)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (n : Nat) :
    ∀ (k : Nat) (s : State), msg.length / 64 = k + 1 + n →
    s.pc = 0x21a1ec#64 → s.status = .Running → s.spAligned = true → s.sp = sp0 →
    s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length →
    s.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (64 * k + 64) →
    s.readReg64 (.gpr 20#5) = 0x200708#64 →
    s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (64 * k) →
    s.readReg64 (.gpr 22#5) = sp0 + 64#64 →
    StR s (foldB st msg k) →
    (∀ s' : State, s'.pc = 0x21a2e4#64 →
      s'.status = .Running → s'.spAligned = true → s'.sp = sp0 →
      s'.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (64 * (msg.length / 64) + 64) →
      s'.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (64 * (msg.length / 64)) →
      StR s' (foldB st msg (msg.length / 64)) →
      KeepRegsV [20#5, 22#5] s s' →
      SepWP Harness.Text.textProg target s'
        (memRegion (sp0 + 64#64) 256 ∗ (mp ↦ₛ msg) ∗ ((sp0 + 48#64) ↦₆₄ mp) ∗
         ((sp0 + 56#64) ↦₆₄ BitVec.ofNat 64 msg.length) ∗ KTab ∗ stackFrameAt sp0 304 ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (memRegion (sp0 + 64#64) 256 ∗ (mp ↦ₛ msg) ∗ ((sp0 + 48#64) ↦₆₄ mp) ∗
       ((sp0 + 56#64) ↦₆₄ BitVec.ofNat 64 msg.length) ∗ KTab ∗ stackFrameAt sp0 304 ∗ F) post := by
  induction n with
  | zero =>
    intro k s hn hpc hrun hal hsp hx2 hx12 hx20 hx21 hx22 hr hnext
    rw [← hsp]
    refine l1_body hs s mp msg (foldB st msg k) (64 * k) (by omega) hlen2
      (foldB_length _ _ hst k) F target post hpc hrun hal hx2 hx12 hx20 hx21 (hx22.trans (by rw [hsp])) hr ?_
    intro s' hpc' hrun' hal' hsp' hx2' hx12' hx21' hr' hk'
    have hc1 : ¬ (64 * k + 128 ≤ msg.length) := by omega
    rw [if_neg hc1] at hpc'
    rw [foldB_blk] at hr'
    have e : msg.length / 64 = k + 1 := by omega
    rw [hsp]
    refine hnext s' hpc' hrun' hal' (hsp'.trans hsp) hx2' ?_ ?_ (by rw [e]; exact hr') hk'
    · rw [hx12', e]; congr 1 <;> omega
    · rw [hx21', e]; congr 1 <;> omega
  | succ n ih =>
    intro k s hn hpc hrun hal hsp hx2 hx12 hx20 hx21 hx22 hr hnext
    rw [← hsp]
    refine l1_body hs s mp msg (foldB st msg k) (64 * k) (by omega) hlen2
      (foldB_length _ _ hst k) F target post hpc hrun hal hx2 hx12 hx20 hx21 (hx22.trans (by rw [hsp])) hr ?_
    intro s' hpc' hrun' hal' hsp' hx2' hx12' hx21' hr' hk'
    have hc1 : 64 * k + 128 ≤ msg.length := by omega
    rw [if_pos hc1] at hpc'
    rw [foldB_blk] at hr'
    rw [hsp]
    refine ih (k + 1) s' (by omega) hpc' hrun' hal' (hsp'.trans hsp) hx2'
      (by rw [hx12']; congr 1) ((hk'.1 20#5 (by decide)).trans hx20)
      (by rw [hx21']; congr 1) ((hk'.1 22#5 (by decide)).trans hx22) hr' ?_
    intro s'' hpc'' hrun'' hal'' hsp'' hx2'' hx12'' hx21'' hr'' hk''
    exact hnext s'' hpc'' hrun'' hal'' hsp'' hx2'' hx12'' hx21'' hr'' (hk'.trans hk'')

end Harness.Sha2.SF256
