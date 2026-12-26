/-
slhdsa::sha512::sha512_from (0x221860): its contract sha512FromSpec and sf_ok, from the
prologue, the whole-block loop, the padded tail and the digest store.
-/
import Harness.Sha2.Sha512FromMid
import Harness.Sha2.Sha512FromFin
open Arm64 ProofLib Harness.MemOps Harness.Alloc

namespace Harness.Sha2.SF
open Harness.Sha2.C512

arm64_proof_prelude

theorem br (s : State) (len : Nat) (hlen : len < 2 ^ 64) (P : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x221894#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 len)
    (hbig : 128 ≤ len → ∀ s' : State, s'.pc = 0x2218a8#64 → s'.status = .Running →
      s'.spAligned = true → s'.sp = s.sp → s'.readReg64 (.gpr 23#5) = 0#64 →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s' P post)
    (hsmall : len < 128 → ∀ s' : State, s'.pc = 0x2218e4#64 → s'.status = .Running →
      s'.spAligned = true → s'.sp = s.sp → s'.readReg64 (.gpr 24#5) = 0#64 →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s' P post) :
    SepWP Harness.Text.textProg target s P post := by
  have hcode := sf_hasCode
  have hu := ule_iff 128 len (by decide) hlen
  by_cases h : 128 ≤ len
  · wp_sym_steps 2
    wp_sym_steps 1
    refine hbig h _ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    · refine ⟨fun r hr => ?_, by simp [wp_norm], by simp [wp_norm]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
  · wp_sym_steps 2
    wp_sym_steps 2
    refine hsmall (by omega) _ ?_ ?_ ?_ ?_ ?_ ?_
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm]
    · simp [wp_norm]
    · refine ⟨fun r hr => ?_, by simp [wp_norm], by simp [wp_norm]⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]

theorem mr80 (a : BitVec 64) :
    memRegion a 80 = ∃∗ c0, ∃∗ c1, ∃∗ c2, ∃∗ c3, ∃∗ c4, ∃∗ c5, ∃∗ c6, ∃∗ c7, ∃∗ c8, ∃∗ c9,
      (a ↦₆₄ c0) ∗ ((a + 8#64) ↦₆₄ c1) ∗ ((a + 16#64) ↦₆₄ c2) ∗ ((a + 24#64) ↦₆₄ c3) ∗ ((a + 32#64) ↦₆₄ c4) ∗ ((a + 40#64) ↦₆₄ c5) ∗ ((a + 48#64) ↦₆₄ c6) ∗ ((a + 56#64) ↦₆₄ c7) ∗ ((a + 64#64) ↦₆₄ c8) ∗ ((a + 72#64) ↦₆₄ c9) := by
  rw [memRegion_uncons _ (n := 80) (by decide) (by decide), show (80 : Nat) - 8 = 72 from rfl,
    memRegion_uncons _ (n := 72) (by decide) (by decide), show (72 : Nat) - 8 = 64 from rfl,
    memRegion_uncons _ (n := 64) (by decide) (by decide), show (64 : Nat) - 8 = 56 from rfl,
    memRegion_uncons _ (n := 56) (by decide) (by decide), show (56 : Nat) - 8 = 48 from rfl,
    memRegion_uncons _ (n := 48) (by decide) (by decide), show (48 : Nat) - 8 = 40 from rfl,
    memRegion_uncons _ (n := 40) (by decide) (by decide), show (40 : Nat) - 8 = 32 from rfl,
    memRegion_uncons _ (n := 32) (by decide) (by decide), show (32 : Nat) - 8 = 24 from rfl,
    memRegion_uncons _ (n := 24) (by decide) (by decide), show (24 : Nat) - 8 = 16 from rfl,
    memRegion_uncons _ (n := 16) (by decide) (by decide), show (16 : Nat) - 8 = 8 from rfl,
    memRegion_uncons _ (n := 8) (by decide) (by decide), show (8 : Nat) - 8 = 0 from rfl,
    memRegion_zero]
  simp only [sepExists_sepConj_right, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]

theorem cells80_frame (a : BitVec 64) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : BitVec 64) (Q : SepProp) :
    ((a ↦₆₄ c0) ∗ ((a + 8#64) ↦₆₄ c1) ∗ ((a + 16#64) ↦₆₄ c2) ∗ ((a + 24#64) ↦₆₄ c3) ∗ ((a + 32#64) ↦₆₄ c4) ∗ ((a + 40#64) ↦₆₄ c5) ∗ ((a + 48#64) ↦₆₄ c6) ∗ ((a + 56#64) ↦₆₄ c7) ∗ ((a + 64#64) ↦₆₄ c8) ∗ ((a + 72#64) ↦₆₄ c9) ∗ Q) ⊢ memRegion a 80 ∗ Q := by
  have h : ((a ↦₆₄ c0) ∗ ((a + 8#64) ↦₆₄ c1) ∗ ((a + 16#64) ↦₆₄ c2) ∗ ((a + 24#64) ↦₆₄ c3) ∗ ((a + 32#64) ↦₆₄ c4) ∗ ((a + 40#64) ↦₆₄ c5) ∗ ((a + 48#64) ↦₆₄ c6) ∗ ((a + 56#64) ↦₆₄ c7) ∗ ((a + 64#64) ↦₆₄ c8) ∗ ((a + 72#64) ↦₆₄ c9)) ⊢ memRegion a 80 := by
    rw [mr80]
    exact Entails.sepExists_right c0 (Entails.sepExists_right c1 (Entails.sepExists_right c2 (Entails.sepExists_right c3 (Entails.sepExists_right c4 (Entails.sepExists_right c5 (Entails.sepExists_right c6 (Entails.sepExists_right c7 (Entails.sepExists_right c8 (Entails.sepExists_right c9 (Entails.refl _))))))))))
  have h2 := sepConj_mono_left (Q := Q) h
  simpa only [sepConj_assoc] using h2

theorem frame1648 (sp : BitVec 64) :
    stackFrameAt sp 1648 = memRegion (sp - 272#64) 64 ∗ memRegion ((sp - 272#64) + 64#64) 64 ∗
      memRegion ((sp - 272#64) + 128#64) 64 ∗ memRegion ((sp - 272#64) + 192#64) 80 ∗
      stackFrameAt (sp - 272#64) 1376 := by
  rw [show stackFrameAt sp 1648 = _ from stackFrameAt_split sp 272 1376,
    stackFrameAt_eq_memRegion sp 272 (by decide),
    memRegion_split_le _ 64 272 (by decide) (by decide),
    memRegion_split_le (_ + _) 64 (272 - 64) (by decide) (by decide),
    memRegion_split_le (_ + _ + _) 64 (272 - 64 - 64) (by decide) (by decide)]
  simp only [Nat.reduceSub, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

theorem frame1648_cells (sp : BitVec 64) :
    stackFrameAt sp 1648 = memRegion (sp - 272#64) 64 ∗ memRegion ((sp - 272#64) + 64#64) 64 ∗
      memRegion ((sp - 272#64) + 128#64) 64 ∗ (∃∗ c0, ∃∗ c1, ∃∗ c2, ∃∗ c3, ∃∗ c4, ∃∗ c5, ∃∗ c6, ∃∗ c7, ∃∗ c8, ∃∗ c9,
      (((sp - 272#64) + 192#64) ↦₆₄ c0) ∗ (((sp - 272#64) + 200#64) ↦₆₄ c1) ∗ (((sp - 272#64) + 208#64) ↦₆₄ c2) ∗ (((sp - 272#64) + 216#64) ↦₆₄ c3) ∗ (((sp - 272#64) + 224#64) ↦₆₄ c4) ∗ (((sp - 272#64) + 232#64) ↦₆₄ c5) ∗ (((sp - 272#64) + 240#64) ↦₆₄ c6) ∗ (((sp - 272#64) + 248#64) ↦₆₄ c7) ∗ (((sp - 272#64) + 256#64) ↦₆₄ c8) ∗ (((sp - 272#64) + 264#64) ↦₆₄ c9)) ∗
      stackFrameAt (sp - 272#64) 1376 := by
  rw [frame1648, mr80]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]

theorem frame_close (sp : BitVec 64) (bs : List (BitVec 8)) (hbs : bs.length = 64)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 : BitVec 64) (Q : SepProp) :
    memRegion (sp - 272#64) 64 ∗ (((sp - 272#64) + 64#64) ↦ₛ bs) ∗ memRegion ((sp - 272#64) + 128#64) 64 ∗
      (((sp - 272#64) + 192#64) ↦₆₄ c0) ∗ (((sp - 272#64) + 200#64) ↦₆₄ c1) ∗ (((sp - 272#64) + 208#64) ↦₆₄ c2) ∗ (((sp - 272#64) + 216#64) ↦₆₄ c3) ∗ (((sp - 272#64) + 224#64) ↦₆₄ c4) ∗ (((sp - 272#64) + 232#64) ↦₆₄ c5) ∗ (((sp - 272#64) + 240#64) ↦₆₄ c6) ∗ (((sp - 272#64) + 248#64) ↦₆₄ c7) ∗ (((sp - 272#64) + 256#64) ↦₆₄ c8) ∗ (((sp - 272#64) + 264#64) ↦₆₄ c9) ∗ stackFrameAt (sp - 272#64) 1376 ∗ Q ⊢ stackFrameAt sp 1648 ∗ Q := by
  have h10 := cells80_frame ((sp - 272#64) + 192#64) c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 (stackFrameAt (sp - 272#64) 1376 ∗ Q)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h10
  rw [frame1648]
  simp only [sepConj_assoc]
  exact Entails.trans (sepConj_mono_right (sepConj_mono_left
    (pointsToBytes_entails_memRegion_of_length hbs)))
    (sepConj_mono_right (sepConj_mono_right (sepConj_mono_right h10)))

set_option maxHeartbeats 16000000 in
/-- 0x221894 to 0x221a38: the whole blocks of msg, then the padded tail. -/
theorem core (hc : subroutine_ok Harness.Text.textProg 0x220dcc#64 compressSpec) (hmc : MemcpyOk)
    (hg : subroutine_ok Harness.Text.textProg 0x2142b4#64 growOneU8Spec)
    (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (s : State) (S mp : BitVec 64) (msg : List (BitVec 8)) (st : List (BitVec 64))
    (pre off0 : Nat) (R : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hst : st.length = 8)
    (hpc : s.pc = 0x221894#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 pre)
    (hx22 : s.readReg64 (.gpr 22#5) = mp)
    (hlen : msg.length + pre < 2 ^ 60) (hoff0 : off0 + 2048 ≤ 0x1000000)
    (hnext : ∀ s' : State, s'.pc = 0x221a38#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = S → KeepRegs [19#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (memRegion (S + 128#64) 64 ∗
         ((S + 64#64) ↦ₛ enc64 (foldB (foldB st msg (msg.length / 128)) (padTail pre msg)
           ((padTail pre msg).length / 128))) ∗
         (mp ↦ₛ msg) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt S 1376 ∗
         HeapPost off0 ∗ R) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (S + 128#64) 64 ∗ ((S + 64#64) ↦ₛ enc64 st) ∗ (mp ↦ₛ msg) ∗
        (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt S 1376 ∗ HeapAt off0 ∗ R) post := by
  refine br s msg.length (by omega) _ target post hpc hrun hal hx20 ?_ ?_
  · intro hbig s1 h1pc h1run h1al h1sp h1x23 hk1
    refine pre_eq ?_ (l1_loop hc hmc mp S msg st (by omega) hst (HeapAt off0 ∗ R) target post
      (msg.length / 128 - 1) 0 s1 (by omega) h1pc h1run h1al (h1sp.trans hsp)
      ((hk1.1 20#5 (by decide)).trans hx20) ((hk1.1 22#5 (by decide)).trans hx22)
      (by rw [h1x23]) ?_)
    · simp only [foldB, List.range_zero, List.foldl_nil]
    intro s2 h2pc h2run h2al h2sp h2x24 hk2
    refine mid hc hmc hg hdr s2 S mp msg (foldB st msg (msg.length / 128)) pre off0 R target post
      (foldB_length _ _ hst _) h2pc h2run h2al h2sp
      ((hk2.1 20#5 (by decide)).trans ((hk1.1 20#5 (by decide)).trans hx20))
      ((hk2.1 21#5 (by decide)).trans ((hk1.1 21#5 (by decide)).trans hx21))
      ((hk2.1 22#5 (by decide)).trans ((hk1.1 22#5 (by decide)).trans hx22)) h2x24 hlen hoff0 ?_
    intro s3 h3pc h3run h3al h3sp hk3
    exact hnext s3 h3pc h3run h3al h3sp (((hk1.trans hk2).mono (by decide)).trans hk3)
  · intro hsm s1 h1pc h1run h1al h1sp h1x24 hk1
    have hq : msg.length / 128 = 0 := Nat.div_eq_of_lt hsm
    refine mid hc hmc hg hdr s1 S mp msg st pre off0 R target post hst h1pc h1run h1al
      (h1sp.trans hsp) ((hk1.1 20#5 (by decide)).trans hx20)
      ((hk1.1 21#5 (by decide)).trans hx21) ((hk1.1 22#5 (by decide)).trans hx22)
      (by rw [h1x24, hq]) hlen hoff0 ?_
    intro s3 h3pc h3run h3al h3sp hk3
    refine pre_eq ?_ (hnext s3 h3pc h3run h3al h3sp ((hk1.mono (by decide)).trans hk3))
    simp only [hq, foldB, List.range_zero, List.foldl_nil]

/-- The contract of sha512_from(out, state, pre, msg, len): the digest of msg hashed on from the
eight state words, with pre bytes counted as already compressed into the length, written to out. -/
def sha512FromSpec :
    Spec (BitVec 64 × BitVec 64 × List (BitVec 64) × Nat × BitVec 64 × List (BitVec 8) × Nat) where
  pre := fun (out, stp, st, pre, mp, msg, off) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = stp ∧
      s0.readReg64 (.gpr 2#5) = BitVec.ofNat 64 pre ∧ s0.readReg64 (.gpr 3#5) = mp ∧
      s0.readReg64 (.gpr 4#5) = BitVec.ofNat 64 msg.length ∧ st.length = 8 ∧
      msg.length + pre < 2 ^ 60 ∧ off + 2048 ≤ 0x1000000⌝ ∗
    memRegion out 64 ∗ (stp ↦ₛ enc64 st) ∗ (mp ↦ₛ msg) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗
    HeapAt off ∗ stackFrameAt s0.sp 1648
  post := fun (out, stp, st, pre, mp, msg, off) s0 _ =>
    (out ↦ₛ sha512From st pre msg) ∗ (stp ↦ₛ enc64 st) ∗ (mp ↦ₛ msg) ∗
    (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ HeapPost off ∗ stackFrameAt s0.sp 1648

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
theorem sf_ok (hc : subroutine_ok Harness.Text.textProg 0x220dcc#64 compressSpec) (hmc : MemcpyOk)
    (hg : subroutine_ok Harness.Text.textProg 0x2142b4#64 growOneU8Spec)
    (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec) :
    subroutine_ok Harness.Text.textProg 0x221860#64 sha512FromSpec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, stp, st, pre, mp, msg, off⟩ R s0 hpc hrun hpre hal
  simp only [sha512FromSpec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hst, hlen, hoff⟩, hm⟩ := hpre
  generalize hH : HeapAt off = H at hm
  rw [frame1648_cells] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, hm⟩ := hm
  have hm2 : s0.mem ⊨ (memRegion ((s0.sp - 272#64) + 64#64) 64 ∗ (stp ↦ₛ enc64 st) ∗
      (((s0.sp - 272#64) + 192#64) ↦₆₄ c0) ∗ (((s0.sp - 272#64) + 200#64) ↦₆₄ c1) ∗ (((s0.sp - 272#64) + 208#64) ↦₆₄ c2) ∗ (((s0.sp - 272#64) + 216#64) ↦₆₄ c3) ∗ (((s0.sp - 272#64) + 224#64) ↦₆₄ c4) ∗ (((s0.sp - 272#64) + 232#64) ↦₆₄ c5) ∗ (((s0.sp - 272#64) + 240#64) ↦₆₄ c6) ∗ (((s0.sp - 272#64) + 248#64) ↦₆₄ c7) ∗ (((s0.sp - 272#64) + 256#64) ↦₆₄ c8) ∗ (((s0.sp - 272#64) + 264#64) ↦₆₄ c9) ∗ memRegion ((s0.sp - 272#64) + 128#64) 64 ∗ (mp ↦ₛ msg) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt (s0.sp - 272#64) 1376 ∗ H ∗ memRegion (s0.sp - 272#64) 64 ∗ memRegion out 64) ∗ R :=
    Satisfies.mono (Entails.of_eq (by ac_rfl)) hm
  subst hH
  refine ⟨_, hm2, ?_⟩
  clear hm hm2
  refine pro hmc s0 stp st hst c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 _ _ _ hpc hrun hal hx1 ?_
  intro s1 h1pc h1run h1al h1sp h19 h20 h21 h22 hk1
  refine pre_eq ?_ (core hc hmc hg hdr s1 (s0.sp - 272#64) mp msg st pre off
    ((stp ↦ₛ enc64 st) ∗ memRegion (s0.sp - 272#64) 64 ∗ memRegion out 64 ∗ (((s0.sp - 272#64) + 192#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗ (((s0.sp - 272#64) + 200#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗ (((s0.sp - 272#64) + 208#64) ↦₆₄ s0.readReg64 (.gpr 26#5)) ∗ (((s0.sp - 272#64) + 216#64) ↦₆₄ s0.readReg64 (.gpr 25#5)) ∗ (((s0.sp - 272#64) + 224#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗ (((s0.sp - 272#64) + 232#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗ (((s0.sp - 272#64) + 240#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗ (((s0.sp - 272#64) + 248#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗ (((s0.sp - 272#64) + 256#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗ (((s0.sp - 272#64) + 264#64) ↦₆₄ s0.readReg64 (.gpr 19#5))) _ _ hst h1pc h1run h1al h1sp (h20.trans hx4) (h21.trans hx2) (h22.trans hx3)
    hlen hoff ?_)
  · ac_rfl
  intro s2 h2pc h2run h2al h2sp hk2
  obtain ⟨T, hT⟩ : ∃ T, T = foldB (foldB st msg (msg.length / 128)) (padTail pre msg)
      ((padTail pre msg).length / 128) := ⟨_, rfl⟩
  have hTl : T.length = 8 := by rw [hT]; exact foldB_length _ _ (foldB_length _ _ hst _) _
  rw [← hT]
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, rfl⟩ : ∃ t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 64, T = [t0, t1, t2, t3, t4, t5, t6, t7] :=
    match T, hTl with
    | [t0, t1, t2, t3, t4, t5, t6, t7], _ => ⟨t0, t1, t2, t3, t4, t5, t6, t7, rfl⟩
  refine pre_eq ?_ (fin s2 (s0.sp - 272#64) out t0 t1 t2 t3 t4 t5 t6 t7 (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5))
    (memRegion ((s0.sp - 272#64) + 128#64) 64 ∗ (mp ↦ₛ msg) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt (s0.sp - 272#64) 1376 ∗ HeapPost off ∗ (stp ↦ₛ enc64 st)) _ _ h2pc h2run h2al h2sp
    (by rw [hk2.1 19#5 (by decide), h19, hx0]) ?_)
  · ac_rfl
  intro s3 h3pc h3run h3al h3sp r19 r20 r21 r22 r23 r24 r25 r26 r29 hk3
  refine SepWP.done h3pc h3run ⟨fun hmf => Satisfies.mono (sepConj_mono_left ?_) hmf, ?_, ?_⟩
  · simp only [sha512FromSpec]
    rw [← sha512From_split, ← hT]
    exact Entails.trans (Entails.of_eq (by ac_rfl)) (Entails.trans
      (frame_close s0.sp (enc64 [t0, t1, t2, t3, t4, t5, t6, t7]) (enc64_len8 _ rfl) (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5))
        ((out ↦ₛ digest [t0, t1, t2, t3, t4, t5, t6, t7]) ∗ (stp ↦ₛ enc64 st) ∗ (mp ↦ₛ msg) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ HeapPost off)) (Entails.of_eq (by ac_rfl)))
  · rw [h3sp]; exact BitVec.sub_add_cancel _ _
  · exact ⟨r19, r20, r21, r22, r23, r24, r25, r26,
      (hk3.1 27#5 (by decide)).trans ((hk2.1 27#5 (by decide)).trans (hk1.1 27#5 (by decide))),
      (hk3.1 28#5 (by decide)).trans ((hk2.1 28#5 (by decide)).trans (hk1.1 28#5 (by decide))), r29,
      hk3.2.2.trans (hk2.2.2.trans hk1.2.2)⟩

end Harness.Sha2.SF
