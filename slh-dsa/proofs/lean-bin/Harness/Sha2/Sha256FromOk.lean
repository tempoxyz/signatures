/-
slhdsa::sha256::sha256_from (0x21a194): its contract sha256FromSpec and sha256_from_ok, from the
prologue, the whole-block loop, the padded tail on the heap and the digest store.
-/
import Harness.Sha2.Sha256FromPro
import Harness.Sha2.Sha256FromMid
import Harness.Sha2.Sha256FromFin
open Arm64 ProofLib Harness.MemOps Harness.Alloc

namespace Harness.Sha2.SF256
open Harness.Sha2.Sched

arm64_proof_prelude

theorem enc32_cells8 (p : BitVec 64) (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 32) :
    (p ↦ₛ enc32 [a0, a1, a2, a3, a4, a5, a6, a7]) =
    ((p ↦₃₂ a0) ∗ ((p + 4#64) ↦₃₂ a1) ∗ ((p + 8#64) ↦₃₂ a2) ∗ ((p + 12#64) ↦₃₂ a3) ∗
     ((p + 16#64) ↦₃₂ a4) ∗ ((p + 20#64) ↦₃₂ a5) ∗ ((p + 24#64) ↦₃₂ a6) ∗ ((p + 28#64) ↦₃₂ a7)) := by
  have h := cellsO_enc32 p [a0, a1, a2, a3, a4, a5, a6, a7] 0
  simp only [List.map_cons, List.map_nil, cellsO, sepConj_emp] at h
  rw [show p + BitVec.ofNat 64 (4 * 0) = p by simp] at h
  rw [← h]

theorem cut0 (S : BitVec 64) (m n n2 : Nat) (hn : n - m = n2) (hmn : m ≤ n) (hle : n ≤ 2 ^ 64) :
    memRegion S n = memRegion S m ∗ memRegion (S + BitVec.ofNat 64 m) n2 := by
  subst hn; exact memRegion_split_le S m n hmn hle

theorem cut (S : BitVec 64) (o m n o2 n2 : Nat) (ho : o + m = o2) (hn : n - m = n2) (hmn : m ≤ n)
    (hle : n ≤ 2 ^ 64) :
    memRegion (S + BitVec.ofNat 64 o) n =
      memRegion (S + BitVec.ofNat 64 o) m ∗ memRegion (S + BitVec.ofNat 64 o2) n2 := by
  subst hn ho
  rw [memRegion_split_le _ m n hmn hle]
  have e : S + BitVec.ofNat 64 o + BitVec.ofNat 64 m = S + BitVec.ofNat 64 (o + m) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [e]

/-- sha256_from's 720-byte frame: its own 416 bytes, cut at the slots it uses, and sched's 304. -/
theorem frame720 (sp : BitVec 64) :
    stackFrameAt sp 720 =
      memRegion (sp - 416#64) 16 ∗ memRegion (sp - 416#64 + 16#64) 8 ∗ memRegion (sp - 416#64 + 24#64) 8 ∗ memRegion (sp - 416#64 + 32#64) 4 ∗
      memRegion (sp - 416#64 + 36#64) 4 ∗ memRegion (sp - 416#64 + 40#64) 8 ∗ memRegion (sp - 416#64 + 48#64) 8 ∗ memRegion (sp - 416#64 + 56#64) 8 ∗
      memRegion (sp - 416#64 + 64#64) 256 ∗ memRegion (sp - 416#64 + 320#64) 8 ∗ memRegion (sp - 416#64 + 328#64) 8 ∗ memRegion (sp - 416#64 + 336#64) 8 ∗ memRegion (sp - 416#64 + 344#64) 8 ∗ memRegion (sp - 416#64 + 352#64) 8 ∗ memRegion (sp - 416#64 + 360#64) 8 ∗ memRegion (sp - 416#64 + 368#64) 8 ∗ memRegion (sp - 416#64 + 376#64) 8 ∗ memRegion (sp - 416#64 + 384#64) 8 ∗ memRegion (sp - 416#64 + 392#64) 8 ∗ memRegion (sp - 416#64 + 400#64) 8 ∗ memRegion (sp - 416#64 + 408#64) 8 ∗
      stackFrameAt (sp - 416#64) 304 := by
  rw [show stackFrameAt sp 720 = _ from stackFrameAt_split sp 416 304,
    stackFrameAt_eq_memRegion sp 416 (by decide)]
  generalize sp - BitVec.ofNat 64 416 = S
  rw [cut0 S 16 416 400 rfl (by decide) (by decide),
    cut S 16 8 400 24 392 rfl rfl (by decide) (by decide),
    cut S 24 8 392 32 384 rfl rfl (by decide) (by decide),
    cut S 32 4 384 36 380 rfl rfl (by decide) (by decide),
    cut S 36 4 380 40 376 rfl rfl (by decide) (by decide),
    cut S 40 8 376 48 368 rfl rfl (by decide) (by decide),
    cut S 48 8 368 56 360 rfl rfl (by decide) (by decide),
    cut S 56 8 360 64 352 rfl rfl (by decide) (by decide),
    cut S 64 256 352 320 96 rfl rfl (by decide) (by decide),
    cut S 320 8 96 328 88 rfl rfl (by decide) (by decide),
    cut S 328 8 88 336 80 rfl rfl (by decide) (by decide),
    cut S 336 8 80 344 72 rfl rfl (by decide) (by decide),
    cut S 344 8 72 352 64 rfl rfl (by decide) (by decide),
    cut S 352 8 64 360 56 rfl rfl (by decide) (by decide),
    cut S 360 8 56 368 48 rfl rfl (by decide) (by decide),
    cut S 368 8 48 376 40 rfl rfl (by decide) (by decide),
    cut S 376 8 40 384 32 rfl rfl (by decide) (by decide),
    cut S 384 8 32 392 24 rfl rfl (by decide) (by decide),
    cut S 392 8 24 400 16 rfl rfl (by decide) (by decide),
    cut S 400 8 16 408 8 rfl rfl (by decide) (by decide)]
  simp only [sepConj_assoc]

theorem p32 (a : BitVec 64) (v : BitVec 32) : (a ↦₃₂ v) ⊢ memRegion a 4 := by
  rw [memRegion_four]; exact Entails.sepExists_intro v

theorem close720 (sp : BitVec 64) (v16 v24 v40 v48 v56 : BitVec 64) (v36 : BitVec 32)
    (e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 : BitVec 64) (Q : SepProp) :
    memRegion (sp - 416#64) 16 ∗ ((sp - 416#64 + 16#64) ↦₆₄ v16) ∗ ((sp - 416#64 + 24#64) ↦₆₄ v24) ∗ memRegion (sp - 416#64 + 32#64) 4 ∗
      ((sp - 416#64 + 36#64) ↦₃₂ v36) ∗ ((sp - 416#64 + 40#64) ↦₆₄ v40) ∗ ((sp - 416#64 + 48#64) ↦₆₄ v48) ∗ ((sp - 416#64 + 56#64) ↦₆₄ v56) ∗
      memRegion (sp - 416#64 + 64#64) 256 ∗ ((sp - 416#64 + 320#64) ↦₆₄ e0) ∗ ((sp - 416#64 + 328#64) ↦₆₄ e1) ∗ ((sp - 416#64 + 336#64) ↦₆₄ e2) ∗ ((sp - 416#64 + 344#64) ↦₆₄ e3) ∗ ((sp - 416#64 + 352#64) ↦₆₄ e4) ∗ ((sp - 416#64 + 360#64) ↦₆₄ e5) ∗ ((sp - 416#64 + 368#64) ↦₆₄ e6) ∗ ((sp - 416#64 + 376#64) ↦₆₄ e7) ∗ ((sp - 416#64 + 384#64) ↦₆₄ e8) ∗ ((sp - 416#64 + 392#64) ↦₆₄ e9) ∗ ((sp - 416#64 + 400#64) ↦₆₄ e10) ∗ ((sp - 416#64 + 408#64) ↦₆₄ e11) ∗
      stackFrameAt (sp - 416#64) 304 ∗ Q ⊢ stackFrameAt sp 720 ∗ Q := by
  have p := pointsTo64_entails_memRegion
  rw [frame720]
  simp only [sepConj_assoc]
  exact sepConj_mono_right (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono_right
    (sepConj_mono (p32 _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _)
    (sepConj_mono_right (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (sepConj_mono (p _ _) (Entails.refl _)))))))))))))))))))))

theorem foldB_zero (st : List (BitVec 32)) (p : List (BitVec 8)) : foldB st p 0 = st := by
  simp only [foldB, List.range_zero, List.foldl_nil]

set_option maxHeartbeats 16000000 in
/-- From the end of the prologue (either branch) to 0x21a4d4, the state words after the whole
blocks and the padded tail. -/
theorem core (hs : subroutine_ok Harness.Text.textProg 0x219a68#64 schedSpec)
    (hg : subroutine_ok Harness.Text.textProg 0x2142b4#64 growOneU8Spec)
    (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec) (hmc : MemcpyOk)
    (s : State) (S mp : BitVec 64) (msg : List (BitVec 8)) (st : List (BitVec 32))
    (pre off0 : Nat) (c16 : BitVec 64) (c36 : BitVec 32)
    (R : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hst : st.length = 8)
    (hpc : s.pc = (if 64 ≤ msg.length then 0x21a1ec#64 else 0x21a2e4#64))
    (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length)
    (hbig : 64 ≤ msg.length → s.readReg64 (.gpr 12#5) = 64#64 ∧ s.readReg64 (.gpr 22#5) = S + 64#64)
    (hx20 : s.readReg64 (.gpr 20#5) = 0x200708#64) (hx21 : s.readReg64 (.gpr 21#5) = 0#64)
    (hS : StR s st)
    (hlen : msg.length + pre < 2 ^ 61) (hoff0 : off0 + 2048 ≤ 0x1000000)
    (hnext : ∀ (s' : State) (c16' c48 c56 : BitVec 64) (c36' : BitVec 32),
      s'.pc = 0x21a4d4#64 → s'.status = .Running → s'.spAligned = true → s'.sp = S →
      StR s' (foldB (foldB st msg (msg.length / 64)) (padTail pre msg)
        ((padTail pre msg).length / 64)) →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (memRegion (S + 64#64) 256 ∗ (mp ↦ₛ msg) ∗ ((S + 48#64) ↦₆₄ c48) ∗
         ((S + 56#64) ↦₆₄ c56) ∗ ((S + 16#64) ↦₆₄ c16') ∗ ((S + 36#64) ↦₃₂ c36') ∗
         ((S + 40#64) ↦₆₄ BitVec.ofNat 64 pre) ∗ KTab ∗ stackFrameAt S 304 ∗
         HeapPost off0 ∗ R) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (S + 64#64) 256 ∗ (mp ↦ₛ msg) ∗ ((S + 48#64) ↦₆₄ mp) ∗
       ((S + 56#64) ↦₆₄ BitVec.ofNat 64 msg.length) ∗ ((S + 16#64) ↦₆₄ c16) ∗
       ((S + 36#64) ↦₃₂ c36) ∗ ((S + 40#64) ↦₆₄ BitVec.ofNat 64 pre) ∗ KTab ∗
       stackFrameAt S 304 ∗ HeapAt off0 ∗ R) post := by
  by_cases h : 64 ≤ msg.length
  · rw [if_pos h] at hpc
    obtain ⟨h12, h22⟩ := hbig h
    generalize hH : HeapAt off0 = H
    refine pre_eq (by ac_rfl) (l1_loop hs mp S msg st (by omega) hst
      (((S + 16#64) ↦₆₄ c16) ∗ ((S + 36#64) ↦₃₂ c36) ∗ ((S + 40#64) ↦₆₄ BitVec.ofNat 64 pre) ∗
        H ∗ R) target post (msg.length / 64 - 1) 0 s (by omega) hpc hrun hal hsp hx2
      (by rw [h12]) hx20 (by rw [hx21]) h22 (by rw [foldB_zero]; exact hS) ?_)
    intro s2 h2pc h2run h2al h2sp h2x2 _ h2x21 h2S hk2
    subst hH
    refine pre_eq (by ac_rfl) (mid hs hg hdr hmc s2 S mp msg (foldB st msg (msg.length / 64)) pre
      off0 c16 c36 R target post (foldB_length _ _ hst _) h2pc h2run h2al h2sp h2x2
      ((hk2.1 20#5 (by decide)).trans hx20) h2x21 h2S hlen hoff0 ?_)
    intro s' c16' c48 c56 c36' h3pc h3run h3al h3sp h3S h3v
    exact hnext s' c16' c48 c56 c36' h3pc h3run h3al h3sp h3S (h3v.trans hk2.2.2)
  · rw [if_neg h] at hpc
    have hq : msg.length / 64 = 0 := Nat.div_eq_of_lt (by omega)
    rw [hq, foldB_zero] at hnext
    refine mid hs hg hdr hmc s S mp msg st pre off0 c16 c36 R target post hst hpc hrun hal hsp hx2
      hx20 (by rw [hx21, hq]) hS hlen hoff0 hnext

/-- The contract of sha256_from(out, state, pre, msg, len): the digest of msg hashed on from the
eight state words, with pre bytes counted as already compressed into the length, written to out. -/
def sha256FromSpec :
    Spec (BitVec 64 × BitVec 64 × List (BitVec 32) × Nat × BitVec 64 × List (BitVec 8) × Nat) where
  pre := fun (out, stp, st, pre, mp, msg, off) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = stp ∧
      s0.readReg64 (.gpr 2#5) = BitVec.ofNat 64 pre ∧ s0.readReg64 (.gpr 3#5) = mp ∧
      s0.readReg64 (.gpr 4#5) = BitVec.ofNat 64 msg.length ∧ st.length = 8 ∧
      msg.length + pre < 2 ^ 61 ∧ off + 2048 ≤ 0x1000000⌝ ∗
    memRegion out 32 ∗ (stp ↦ₛ enc32 st) ∗ (mp ↦ₛ msg) ∗ KTab ∗ HeapAt off ∗
    stackFrameAt s0.sp 720
  post := fun (out, stp, st, pre, mp, msg, off) s0 _ =>
    (out ↦ₛ sha256From st pre msg) ∗ (stp ↦ₛ enc32 st) ∗ (mp ↦ₛ msg) ∗ KTab ∗ HeapPost off ∗
    stackFrameAt s0.sp 720

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
theorem sha256_from_ok (hs : subroutine_ok Harness.Text.textProg 0x219a68#64 schedSpec)
    (hg : subroutine_ok Harness.Text.textProg 0x2142b4#64 growOneU8Spec)
    (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec) (hmc : MemcpyOk) :
    subroutine_ok Harness.Text.textProg 0x21a194#64 sha256FromSpec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨out, stp, st, pre, mp, msg, off⟩ R s0 hpc hrun hpre hal
  simp only [sha256FromSpec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hst, hlen, hoff⟩, hm⟩ := hpre
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, rfl⟩ := list8 st hst
  generalize hH : HeapAt off = H at hm
  rw [frame720, enc32_cells8, memRegion_four (s0.sp - 416#64 + 36#64), memRegion_eight (s0.sp - 416#64 + 16#64), memRegion_eight (s0.sp - 416#64 + 24#64), memRegion_eight (s0.sp - 416#64 + 40#64), memRegion_eight (s0.sp - 416#64 + 48#64), memRegion_eight (s0.sp - 416#64 + 56#64), memRegion_eight (s0.sp - 416#64 + 320#64), memRegion_eight (s0.sp - 416#64 + 328#64), memRegion_eight (s0.sp - 416#64 + 336#64), memRegion_eight (s0.sp - 416#64 + 344#64), memRegion_eight (s0.sp - 416#64 + 352#64), memRegion_eight (s0.sp - 416#64 + 360#64), memRegion_eight (s0.sp - 416#64 + 368#64), memRegion_eight (s0.sp - 416#64 + 376#64), memRegion_eight (s0.sp - 416#64 + 384#64), memRegion_eight (s0.sp - 416#64 + 392#64), memRegion_eight (s0.sp - 416#64 + 400#64), memRegion_eight (s0.sp - 416#64 + 408#64)] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨d11, d10, d9, d8, d7, d6, d5, d4, d3, d2, d1, d0, c56, c48, c40, c36, c24, c16, hm⟩ := hm
  have hm2 : s0.mem ⊨ (((s0.sp - 416#64 + 24#64) ↦₆₄ c24) ∗ ((s0.sp - 416#64 + 40#64) ↦₆₄ c40) ∗ ((s0.sp - 416#64 + 48#64) ↦₆₄ c48) ∗ ((s0.sp - 416#64 + 56#64) ↦₆₄ c56) ∗
       ((s0.sp - 416#64 + 320#64) ↦₆₄ d0) ∗ ((s0.sp - 416#64 + 328#64) ↦₆₄ d1) ∗ ((s0.sp - 416#64 + 336#64) ↦₆₄ d2) ∗ ((s0.sp - 416#64 + 344#64) ↦₆₄ d3) ∗ ((s0.sp - 416#64 + 352#64) ↦₆₄ d4) ∗ ((s0.sp - 416#64 + 360#64) ↦₆₄ d5) ∗ ((s0.sp - 416#64 + 368#64) ↦₆₄ d6) ∗ ((s0.sp - 416#64 + 376#64) ↦₆₄ d7) ∗ ((s0.sp - 416#64 + 384#64) ↦₆₄ d8) ∗ ((s0.sp - 416#64 + 392#64) ↦₆₄ d9) ∗ ((s0.sp - 416#64 + 400#64) ↦₆₄ d10) ∗ ((s0.sp - 416#64 + 408#64) ↦₆₄ d11) ∗
       (stp ↦₃₂ a0) ∗ ((stp + 4#64) ↦₃₂ a1) ∗ ((stp + 8#64) ↦₃₂ a2) ∗ ((stp + 12#64) ↦₃₂ a3) ∗
       ((stp + 16#64) ↦₃₂ a4) ∗ ((stp + 20#64) ↦₃₂ a5) ∗ ((stp + 24#64) ↦₃₂ a6) ∗
       ((stp + 28#64) ↦₃₂ a7) ∗ (memRegion (s0.sp - 416#64) 16 ∗ ((s0.sp - 416#64 + 16#64) ↦₆₄ c16) ∗ memRegion (s0.sp - 416#64 + 32#64) 4 ∗ ((s0.sp - 416#64 + 36#64) ↦₃₂ c36) ∗
       memRegion (s0.sp - 416#64 + 64#64) 256 ∗ stackFrameAt (s0.sp - 416#64) 304 ∗ memRegion out 32 ∗ (mp ↦ₛ msg) ∗ KTab ∗ H)) ∗ R :=
    Satisfies.mono (Entails.of_eq (by ac_rfl)) hm
  subst hH
  refine ⟨_, hm2, ?_⟩
  clear hm hm2
  refine pro s0 stp a0 a1 a2 a3 a4 a5 a6 a7 msg.length (by omega) c24 c40 c48 c56
    d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 _ _ _ hpc hrun hal hx1 hx4 ?_
  intro s1 h1pc h1run h1al h1sp h1x2 h1big h1x20 h1x21 h1S h1v
  rw [hx0, hx2, hx3]
  refine pre_eq (by ac_rfl) (core hs hg hdr hmc s1 (s0.sp - 416#64) mp msg [a0, a1, a2, a3, a4, a5, a6, a7]
    pre off c16 c36 (memRegion (s0.sp - 416#64) 16 ∗ memRegion (s0.sp - 416#64 + 32#64) 4 ∗ memRegion out 32 ∗ ((s0.sp - 416#64 + 24#64) ↦₆₄ out) ∗
       ((s0.sp - 416#64 + 320#64) ↦₆₄ s0.readReg64 (.gpr 29#5)) ∗ ((s0.sp - 416#64 + 328#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗ ((s0.sp - 416#64 + 336#64) ↦₆₄ s0.readReg64 (.gpr 28#5)) ∗ ((s0.sp - 416#64 + 344#64) ↦₆₄ s0.readReg64 (.gpr 27#5)) ∗ ((s0.sp - 416#64 + 352#64) ↦₆₄ s0.readReg64 (.gpr 26#5)) ∗ ((s0.sp - 416#64 + 360#64) ↦₆₄ s0.readReg64 (.gpr 25#5)) ∗ ((s0.sp - 416#64 + 368#64) ↦₆₄ s0.readReg64 (.gpr 24#5)) ∗ ((s0.sp - 416#64 + 376#64) ↦₆₄ s0.readReg64 (.gpr 23#5)) ∗ ((s0.sp - 416#64 + 384#64) ↦₆₄ s0.readReg64 (.gpr 22#5)) ∗ ((s0.sp - 416#64 + 392#64) ↦₆₄ s0.readReg64 (.gpr 21#5)) ∗ ((s0.sp - 416#64 + 400#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗ ((s0.sp - 416#64 + 408#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗ (stp ↦₃₂ a0) ∗ ((stp + 4#64) ↦₃₂ a1) ∗ ((stp + 8#64) ↦₃₂ a2) ∗ ((stp + 12#64) ↦₃₂ a3) ∗
       ((stp + 16#64) ↦₃₂ a4) ∗ ((stp + 20#64) ↦₃₂ a5) ∗ ((stp + 24#64) ↦₃₂ a6) ∗
       ((stp + 28#64) ↦₃₂ a7)) _ _ rfl h1pc h1run h1al h1sp h1x2 h1big h1x20 h1x21 h1S hlen hoff ?_)
  intro s2 c16' c48' c56' c36' h2pc h2run h2al h2sp h2S h2v
  obtain ⟨T, hT⟩ : ∃ T, T = foldB (foldB [a0, a1, a2, a3, a4, a5, a6, a7] msg (msg.length / 64))
      (padTail pre msg) ((padTail pre msg).length / 64) := ⟨_, rfl⟩
  have hTl : T.length = 8 := by rw [hT]; exact foldB_length _ _ (foldB_length _ _ rfl _) _
  rw [← hT] at h2S
  obtain ⟨t0, t1, t2, t3, t4, t5, t6, t7, rfl⟩ := list8 T hTl
  refine pre_eq (by ac_rfl) (fin s2 (s0.sp - 416#64) out t0 t1 t2 t3 t4 t5 t6 t7 (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5))
    (memRegion (s0.sp - 416#64 + 64#64) 256 ∗ (mp ↦ₛ msg) ∗ ((s0.sp - 416#64 + 48#64) ↦₆₄ c48') ∗ ((s0.sp - 416#64 + 56#64) ↦₆₄ c56') ∗
       ((s0.sp - 416#64 + 16#64) ↦₆₄ c16') ∗ ((s0.sp - 416#64 + 36#64) ↦₃₂ c36') ∗ ((s0.sp - 416#64 + 40#64) ↦₆₄ BitVec.ofNat 64 pre) ∗ KTab ∗
       stackFrameAt (s0.sp - 416#64) 304 ∗ HeapPost off ∗ memRegion (s0.sp - 416#64) 16 ∗ memRegion (s0.sp - 416#64 + 32#64) 4 ∗ (stp ↦₃₂ a0) ∗ ((stp + 4#64) ↦₃₂ a1) ∗ ((stp + 8#64) ↦₃₂ a2) ∗ ((stp + 12#64) ↦₃₂ a3) ∗
       ((stp + 16#64) ↦₃₂ a4) ∗ ((stp + 20#64) ↦₃₂ a5) ∗ ((stp + 24#64) ↦₃₂ a6) ∗
       ((stp + 28#64) ↦₃₂ a7)) _ _ h2pc h2run h2al h2sp h2S ?_)
  intro s3 h3pc h3run h3al h3sp r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 h3v
  refine SepWP.done h3pc h3run ⟨fun hmf => Satisfies.mono (sepConj_mono_left ?_) hmf, ?_, ?_⟩
  · simp only [sha256FromSpec]
    rw [← sha256From_split, ← hT, enc32_cells8]
    exact Entails.trans (Entails.of_eq (by ac_rfl)) (Entails.trans
      (close720 s0.sp c16' out (BitVec.ofNat 64 pre) c48' c56' c36' (s0.readReg64 (.gpr 29#5)) (s0.readReg64 (.gpr 30#5)) (s0.readReg64 (.gpr 28#5)) (s0.readReg64 (.gpr 27#5)) (s0.readReg64 (.gpr 26#5)) (s0.readReg64 (.gpr 25#5)) (s0.readReg64 (.gpr 24#5)) (s0.readReg64 (.gpr 23#5)) (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5))
        ((out ↦ₛ digest [t0, t1, t2, t3, t4, t5, t6, t7]) ∗ (stp ↦₃₂ a0) ∗ ((stp + 4#64) ↦₃₂ a1) ∗ ((stp + 8#64) ↦₃₂ a2) ∗ ((stp + 12#64) ↦₃₂ a3) ∗
       ((stp + 16#64) ↦₃₂ a4) ∗ ((stp + 20#64) ↦₃₂ a5) ∗ ((stp + 24#64) ↦₃₂ a6) ∗
       ((stp + 28#64) ↦₃₂ a7) ∗ (mp ↦ₛ msg) ∗ KTab ∗ HeapPost off))
      (Entails.of_eq (by ac_rfl)))
  · rw [h3sp]; exact BitVec.sub_add_cancel _ _
  · exact ⟨r19, r20, r21, r22, r23, r24, r25, r26, r27, r28, r29, h3v.trans (h2v.trans h1v)⟩

end Harness.Sha2.SF256
