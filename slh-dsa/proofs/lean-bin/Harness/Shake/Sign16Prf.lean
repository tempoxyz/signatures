/-
`slh_sign_internal::<16>`'s inlined `PRF_msg`: from the sponge zeroed by `memset` (`0x22a1b0`)
through the three absorb loops, `finish` and the NEON extraction, to the `h_msg` call
(`0x22a37c`), with `R = SHAKE256(SK.prf ‖ addrnd ‖ M, 16)`.
-/
import Harness.Shake.Sign16Fin
import Harness.Shake.Sign16Loops
import Harness.Shake.Sign16Rand
import Harness.Shake.Climb16
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Thash16 Harness.Shake.Start16

namespace Harness.Shake.Sign16

arm64_proof_prelude

/-- Two words are their sixteen bytes. -/
theorem words2_bytes (a c0 c1 : BitVec 64) :
    (a ↦₆₄ c0) ∗ ((a + 8#64) ↦₆₄ c1) = (a ↦ₛ (unpack64 c0 ++ unpack64 c1)) := by
  rw [show unpack64 c0 ++ unpack64 c1 = unpackL [c0, c1] by simp [unpackL],
    ← pointsToWords64_eq_pointsToBytes]
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]

/-- A permuted copy at `x + 656` (with its position word) is a 208-byte region. -/
theorem area656 (x c0 c1 v : BitVec 64) (t : List (BitVec 64)) (ht : t.length = 23) :
    ((x + 656#64) ↦₆₄ c0) ∗ ((x + 664#64) ↦₆₄ c1) ∗ ((x + 672#64) ↦₆₄* t) ∗
      ((x + 856#64) ↦₆₄ v) ⊢ memRegion (x + 656#64) 208 := by
  have e : ((x + 656#64) ↦₆₄ c0) ∗ ((x + 664#64) ↦₆₄ c1) ∗ ((x + 672#64) ↦₆₄* t) ∗
      ((x + 856#64) ↦₆₄ v) = ((x + 656#64) ↦ₛ unpackL ((c0 :: c1 :: t) ++ [v])) := by
    rw [← sponge_bytes _ _ (by simp [ht]) v, pointsToWords64_cons, pointsToWords64_cons]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  rw [e]
  exact pointsToBytes_entails_memRegion_of_length (by simp [unpackL_length, ht])

/-- Registers the tail leaves alone. -/
abbrev KT : List (BitVec 5) := [20#5, 21#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- `0x22a28c` to the `h_msg` call: finish the absorbed sponge, extract `R`. -/
theorem stail (hmc : MemcpyOk) (s : State) (A : Sponge.Lanes) (hA : A.length = 25) (k : Nat)
    (hk : k < 136) (p m z0 z1 t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a28c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx28 : s.readReg64 (.gpr 28#5) = p)
    (hnext : ∀ s' : State, s'.pc = 0x22a37c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 .x0 = s.sp + 224#64 → s'.readReg64 .x1 = m →
      s'.readReg64 .x2 = s.sp + 208#64 → s'.readReg64 (.gpr 3#5) = 0x1244662#64 →
      s'.readReg64 (.gpr 4#5) = 0x1244672#64 →
      s'.readReg64 (.gpr 5#5) = s.readReg64 (.gpr 21#5) →
      s'.readReg64 (.gpr 6#5) = s.readReg64 (.gpr 20#5) →
      s'.readReg64 (.gpr 22#5) = 0x1244662#64 → KeepRegs KT s s' →
      SepWP Harness.Text.textProg target s'
        (memRegion (s.sp + 448#64) 208 ∗ memRegion (s.sp + 656#64) 208 ∗
         ((s.sp + 208#64) ↦ₛ Sponge.finishRef A k 16) ∗ rc ∗ stackFrameAt s.sp 176 ∗
         Tables2 ∗ TabG s.sp ∗ ((p + 8#64) ↦₆₄ m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 448#64) ↦₆₄* A) ∗ ((s.sp + 648#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       memRegion (s.sp + 656#64) 208 ∗ rc ∗ stackFrameAt s.sp 176 ∗ Tables2 ∗
       TabZ s.sp t0 t1 t2 t3 t4 t5 t6 t7 ∗ ((p + 8#64) ↦₆₄ m) ∗
       ((s.sp + 208#64) ↦₆₄ z0) ∗ ((s.sp + 216#64) ↦₆₄ z1) ∗ F) post := by
  have e680 : s.sp + 448#64 + 200#64 = s.sp + 648#64 := by rw [BitVec.add_assoc]; rfl
  have hkpos : (BitVec.ofNat 64 k).toNat < 136 := by simp only [BitVec.toNat_ofNat]; omega
  refine sepWP_of_pre_eq ?_ (sfin hmc s A hA (BitVec.ofNat 64 k) hkpos
    (Tables2 ∗ TabZ s.sp t0 t1 t2 t3 t4 t5 t6 t7 ∗ ((p + 8#64) ↦₆₄ m) ∗
      ((s.sp + 208#64) ↦₆₄ z0) ∗ ((s.sp + 216#64) ↦₆₄ z1) ∗ F) target post hpc hrun hal ?_)
  · rw [← sponge_bytes _ A hA, e680]; ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 hk1
  have hLl : (Ref.keccakF (Sponge.pad A (BitVec.ofNat 64 k).toNat)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hA])
  obtain ⟨c0, c1, t, hct⟩ : ∃ c0 c1 t,
      Ref.keccakF (Sponge.pad A (BitVec.ofNat 64 k).toNat) = c0 :: c1 :: t := by
    rcases h : Ref.keccakF (Sponge.pad A (BitVec.ofNat 64 k).toNat) with _ | ⟨c0, _ | ⟨c1, t⟩⟩
    · rw [h] at hLl; simp at hLl
    · rw [h] at hLl; simp at hLl
    · exact ⟨c0, c1, t, rfl⟩
  have ht : t.length = 23 := by rw [hct] at hLl; simpa using hLl
  rw [hct, pointsToWords64_cons, pointsToWords64_cons]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  have h28 : s1.readReg64 (.gpr 28#5) = p := by rw [hk1.1 28#5 (by simp [KF]), hx28]
  refine sepWP_of_pre_eq ?_ (sneon s1 c0 c1 z0 z1 t0 t1 t2 t3 t4 t5 t6 t7 p m
    (((s.sp + 672#64) ↦₆₄* t) ∗ ((s.sp + 856#64) ↦₆₄ BitVec.ofNat 64 k) ∗
      ((s.sp + 448#64) ↦ₛ unpackL (A ++ [BitVec.ofNat 64 k])) ∗ rc ∗ stackFrameAt s.sp 176 ∗ F)
    target post hpc1 hrun1 hal1 h28 ?_)
  · rw [hsp1]; ac_rfl
  intro s2 d0 d1 hd0 hd1 hpc2 hrun2 hal2 hsp2 hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx22 hk2
  subst d0 d1
  rw [hsp1] at hx0 hx2
  have hfin : Sponge.finishRef A k 16 = unpack64 c0 ++ unpack64 c1 :=
    Climb16.fin16_bytes A k c0 c1 t (by
      rw [show (BitVec.ofNat 64 k).toNat = k by simp only [BitVec.toNat_ofNat]; omega] at hct
      exact hct)
  refine SepWP.weaken_pre ?_ (hnext s2 hpc2 hrun2 hal2 (hsp2.trans hsp1) hx0 hx1 hx2 hx3 hx4
    (by rw [hx5, hk1.1 21#5 (by simp [KF])]) (by rw [hx6, hk1.1 20#5 (by simp [KF])]) hx22
    ⟨fun r hr => ?_, hk2.2.1.trans hk1.2.1, hk2.2.2.trans hk1.2.2⟩)
  · rw [hsp1, hfin, ← words2_bytes]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    have hu : (unpackL (A ++ [BitVec.ofNat 64 k])).length = 208 := by
      simp [unpackL_length, hA]
    refine Entails.trans (Entails.of_eq (?_ :
      _ = (((s.sp + 656#64) ↦₆₄ c0) ∗ ((s.sp + 664#64) ↦₆₄ c1) ∗ ((s.sp + 672#64) ↦₆₄* t) ∗
        ((s.sp + 856#64) ↦₆₄ BitVec.ofNat 64 k)) ∗
        ((s.sp + 448#64) ↦ₛ unpackL (A ++ [BitVec.ofNat 64 k])) ∗
        (((s.sp + 208#64) ↦₆₄ c0) ∗ ((s.sp + 216#64) ↦₆₄ c1) ∗ rc ∗ stackFrameAt s.sp 176 ∗
          Tables2 ∗ TabG s.sp ∗ ((p + 8#64) ↦₆₄ m) ∗ F)))
      (Entails.trans (sepConj_mono_left (area656 s.sp c0 c1 _ t ht))
        (Entails.trans (sepConj_mono_right (sepConj_mono_left
          (pointsToBytes_entails_memRegion_of_length hu))) (Entails.of_eq ?_)))
    · ac_rfl
    · ac_rfl
  · simp only [KT, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h <;> subst h
    · exact (hk2.1 20#5 (by decide)).trans (hk1.1 20#5 (by decide))
    · exact (hk2.1 21#5 (by decide)).trans (hk1.1 21#5 (by decide))
    · exact (hk2.1 23#5 (by decide)).trans (hk1.1 23#5 (by decide))
    · exact (hk2.1 24#5 (by decide)).trans (hk1.1 24#5 (by decide))
    · exact (hk2.1 25#5 (by decide)).trans (hk1.1 25#5 (by decide))
    · exact (hk2.1 26#5 (by decide)).trans (hk1.1 26#5 (by decide))
    · exact (hk2.1 27#5 (by decide)).trans (hk1.1 27#5 (by decide))
    · exact (hk2.1 28#5 (by decide)).trans (hk1.1 28#5 (by decide))

/-- Registers the `PRF_msg` phase leaves alone. -/
abbrev KpP : List (BitVec 5) := [20#5, 21#5, 24#5, 25#5, 26#5, 27#5, 28#5]

theorem kp_trans {a b c : State} {rs : List (BitVec 5)} (h1 : KeepRegs KpP a b) (h2 : KeepRegs rs b c)
    (hsub : ∀ r ∈ KpP, r ∈ rs) : KeepRegs KpP a c :=
  KeepRegs.trans h1 (KeepRegs.mono hsub h2)

theorem kp_kt (r : BitVec 5) (hr : r ∈ KpP) : r ∈ KT := by
  simp only [KpP, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h | h | h <;> subst h <;> decide

set_option maxHeartbeats 16000000 in
/-- The message part: `0x22a288` (after the `addrnd` loop) to the `h_msg` call. -/
theorem smsg (hmc : MemcpyOk) (s : State) (msg : List (BitVec 8)) (hmsg : msg.length < 2 ^ 64)
    (A : Sponge.Lanes) (hA : A.length = 25) (k : Nat) (hk : k < 136)
    (pm p m z0 z1 t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a288#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 k)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length)
    (hx21 : s.readReg64 (.gpr 21#5) = pm) (hx28 : s.readReg64 (.gpr 28#5) = p)
    (hnext : ∀ s' : State, s'.pc = 0x22a37c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 .x0 = s.sp + 224#64 → s'.readReg64 .x1 = m →
      s'.readReg64 .x2 = s.sp + 208#64 → s'.readReg64 (.gpr 3#5) = 0x1244662#64 →
      s'.readReg64 (.gpr 4#5) = 0x1244672#64 →
      s'.readReg64 (.gpr 5#5) = pm → s'.readReg64 (.gpr 6#5) = BitVec.ofNat 64 msg.length →
      s'.readReg64 (.gpr 22#5) = 0x1244662#64 → KeepRegs KpP s s' →
      SepWP Harness.Text.textProg target s'
        (memRegion (s.sp + 448#64) 208 ∗ memRegion (s.sp + 656#64) 208 ∗
         ((s.sp + 208#64) ↦ₛ Sponge.finishRef (Sponge.absorbL (A, k) msg).1
           (Sponge.absorbL (A, k) msg).2 16) ∗ (pm ↦ₛ msg) ∗ rc ∗ stackFrameAt s.sp 176 ∗
         Tables2 ∗ TabG s.sp ∗ ((p + 8#64) ↦₆₄ m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 448#64) ↦₆₄* A) ∗ ((s.sp + 648#64) ↦₆₄ BitVec.ofNat 64 k) ∗
       memRegion (s.sp + 656#64) 208 ∗ (pm ↦ₛ msg) ∗ rc ∗ stackFrameAt s.sp 176 ∗ Tables2 ∗
       TabZ s.sp t0 t1 t2 t3 t4 t5 t6 t7 ∗ ((p + 8#64) ↦₆₄ m) ∗
       ((s.sp + 208#64) ↦₆₄ z0) ∗ ((s.sp + 216#64) ↦₆₄ z1) ∗ F) post := by
  have hcode := sign16_hasCode
  by_cases h0 : msg.length = 0
  · have hmn : msg = [] := List.eq_nil_of_length_eq_zero h0
    subst hmn
    wp_sym_step
    refine sepWP_of_pre_eq ?_ (stail hmc _ A hA k hk p m z0 z1 t0 t1 t2 t3 t4 t5 t6 t7
      ((pm ↦ₛ []) ∗ F) target post ?_ ?_ ?_ ?_ ?_)
    · simp only [wp_norm]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm, hx28]
    intro s' hpc' hrun' hal' hsp' hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx22 hk'
    simp only [wp_norm] at hsp' hx0 hx2 hx5 hx6
    refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' hsp' hx0 hx1 hx2 hx3 hx4
      (by rw [hx5, hx21]) (by rw [hx6, hx20]) hx22 ?_)
    · simp only [Sponge.absorbL, List.foldl_nil]; ac_rfl
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · rw [hk'.1 r (kp_kt r hr)]; simp [wp_norm]
      · rw [hk'.2.1]; simp [wp_norm]
      · rw [hk'.2.2]; simp [wp_norm]
  · wp_sym_step
    have hz : (s.readReg64 (.gpr 20#5) != 0#64) = true := by
      rw [hx20]; simp only [bne_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
    try simp only [hz, ite_true]
    wp_sym_steps 4
    refine sepWP_of_pre_eq ?_ (pm_loop msg hmsg (msg.length - 1) _ (s.sp + 448#64) pm A k 0
      (memRegion (s.sp + 656#64) 208 ∗ Tables2 ∗ TabZ s.sp t0 t1 t2 t3 t4 t5 t6 t7 ∗
        ((p + 8#64) ↦₆₄ m) ∗ ((s.sp + 208#64) ↦₆₄ z0) ∗ ((s.sp + 216#64) ↦₆₄ z1) ∗ F)
      target post hA hk (by omega) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · simp only [Inv_pm, wp_norm]; ac_rfl
    · simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm, hrun]
    · unfold State.spAligned at *; simpa [wp_norm] using hal
    · simp [wp_norm, hx8]
    · simp [wp_norm, hx20]
    · simp [wp_norm, hx21]
    · simp [wp_norm]
    intro s2 hpc2 hrun2 hal2 hsp2 hx82 _ hk2
    simp only [wp_norm, List.drop_zero] at hsp2 hx82
    simp only [List.drop_zero]
    have hA2 := Sponge.absorbL_length (A, k) msg hA
    have hk2' := Sponge.absorbL_pos (A, k) msg hk
    refine sepWP_of_pre_eq ?_ (stail hmc s2 _ hA2 _ hk2' p m z0 z1 t0 t1 t2 t3 t4 t5 t6 t7
      ((pm ↦ₛ msg) ∗ F) target post hpc2 hrun2 hal2 ?_ ?_)
    · simp only [Inv_pm, wp_norm]; rw [hsp2]; ac_rfl
    · rw [hk2.1 28#5 (by decide)]; simp [wp_norm, hx28]
    intro s' hpc' hrun' hal' hsp' hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx22 hk'
    rw [hsp2] at hsp' hx0 hx2
    have h20 : s2.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length := by
      rw [hk2.1 20#5 (by decide)]; simp [wp_norm, hx20]
    have h21 : s2.readReg64 (.gpr 21#5) = pm := by
      rw [hk2.1 21#5 (by decide)]; simp [wp_norm, hx21]
    refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' hsp' hx0 hx1 hx2 hx3 hx4
      (by rw [hx5, h21]) (by rw [hx6, h20]) hx22 ?_)
    · rw [hsp2]; ac_rfl
    · refine ⟨fun r hr => ?_, ?_, ?_⟩
      · rw [hk'.1 r (kp_kt r hr), hk2.1 r hr]
        simp only [KpP, List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
      · rw [hk'.2.1, hk2.2.1]; simp [wp_norm]
      · rw [hk'.2.2, hk2.2.2]; simp [wp_norm]

set_option maxHeartbeats 16000000 in
/-- `0x22a1b0` (after `memset`) to the `h_msg` call: `R = SHAKE256(SK.prf ‖ addrnd ‖ M, 16)`. -/
theorem sprf (hmc : MemcpyOk) (s : State) (prf rnd msg : List (BitVec 8)) (hprf : prf.length = 16)
    (hrnd : rnd.length = 16) (hmsg : msg.length < 2 ^ 64)
    (pm p m z0 z1 t0 t1 t2 t3 t4 t5 t6 t7 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a1b0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = s.sp + 448#64)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length)
    (hx21 : s.readReg64 (.gpr 21#5) = pm) (hx28 : s.readReg64 (.gpr 28#5) = p)
    (hnext : ∀ s' : State, s'.pc = 0x22a37c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 .x0 = s.sp + 224#64 → s'.readReg64 .x1 = m →
      s'.readReg64 .x2 = s.sp + 208#64 → s'.readReg64 (.gpr 3#5) = 0x1244662#64 →
      s'.readReg64 (.gpr 4#5) = 0x1244672#64 →
      s'.readReg64 (.gpr 5#5) = pm → s'.readReg64 (.gpr 6#5) = BitVec.ofNat 64 msg.length →
      s'.readReg64 (.gpr 22#5) = 0x1244662#64 → KeepRegs KpP s s' →
      SepWP Harness.Text.textProg target s'
        (memRegion (s.sp + 448#64) 208 ∗ memRegion (s.sp + 656#64) 208 ∗
         ((s.sp + 208#64) ↦ₛ Spec.shake256 (prf ++ rnd ++ msg) 16) ∗
         ((s.sp + 192#64) ↦ₛ prf) ∗ (0x1244682#64 ↦ₛ rnd) ∗ (pm ↦ₛ msg) ∗ rc ∗
         stackFrameAt s.sp 176 ∗ Tables2 ∗ TabG s.sp ∗ ((p + 8#64) ↦₆₄ m) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 448#64) ↦ₛ List.replicate 208 0#8) ∗ memRegion (s.sp + 656#64) 208 ∗
       ((s.sp + 192#64) ↦ₛ prf) ∗ (0x1244682#64 ↦ₛ rnd) ∗ (pm ↦ₛ msg) ∗ rc ∗
       stackFrameAt s.sp 176 ∗ Tables2 ∗ TabZ s.sp t0 t1 t2 t3 t4 t5 t6 t7 ∗
       ((p + 8#64) ↦₆₄ m) ∗ ((s.sp + 208#64) ↦₆₄ z0) ∗ ((s.sp + 216#64) ↦₆₄ z1) ∗ F) post := by
  have hcode := sign16_hasCode
  rw [zero_bytes, BitVec.add_assoc]
  simp only [BitVec.reduceAdd]
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (pb_loop prf hprf 15 _ (s.sp + 448#64) (s.sp + 192#64)
    Sponge.zeroLanes 0 0
    (memRegion (s.sp + 656#64) 208 ∗ (0x1244682#64 ↦ₛ rnd) ∗ (pm ↦ₛ msg) ∗ Tables2 ∗
      TabZ s.sp t0 t1 t2 t3 t4 t5 t6 t7 ∗ ((p + 8#64) ↦₆₄ m) ∗ ((s.sp + 208#64) ↦₆₄ z0) ∗
      ((s.sp + 216#64) ↦₆₄ z1) ∗ F)
    target post rfl (by decide) rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_pb, wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hx19]
  intro s1 hpc1 hrun1 hal1 hsp1 hx81 _ _ hk1
  simp only [wp_norm, List.drop_zero] at hsp1 hx81
  simp only [List.drop_zero]
  have hA1 := Sponge.absorbL_length (Sponge.zeroLanes, 0) prf rfl
  have hp1 := Sponge.absorbL_pos (Sponge.zeroLanes, 0) prf (by decide)
  rw [← hsp1] at hx19 ⊢
  wp_sym_steps 5
  refine sepWP_of_pre_eq ?_ (pr_loop rnd hrnd 15 _ (s1.sp + 448#64) 0x1244640#64 _ _ 0
    (memRegion (s1.sp + 656#64) 208 ∗ ((s1.sp + 192#64) ↦ₛ prf) ∗ (pm ↦ₛ msg) ∗ Tables2 ∗
      TabZ s1.sp t0 t1 t2 t3 t4 t5 t6 t7 ∗ ((p + 8#64) ↦₆₄ m) ∗ ((s1.sp + 208#64) ↦₆₄ z0) ∗
      ((s1.sp + 216#64) ↦₆₄ z1) ∗ F)
    target post hA1 hp1 rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [Inv_pb, Inv_pr, wp_norm]; rw [hsp1]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrun1]
  · unfold State.spAligned at *; simpa [wp_norm] using hal1
  · simp [wp_norm, hx81]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hsp1]
  intro s2 hpc2 hrun2 hal2 hsp2 hx82 _ _ hk2
  simp only [wp_norm, List.drop_zero] at hsp2 hx82
  simp only [List.drop_zero]
  have hA2 := Sponge.absorbL_length _ rnd hA1
  have hp2 := Sponge.absorbL_pos _ rnd hp1
  have h20 : s2.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length := by
    rw [hk2.1 20#5 (by decide)]; simp only [wp_norm]; rw [hk1.1 20#5 (by decide)]
    simp [wp_norm, hx20]
  have h21 : s2.readReg64 (.gpr 21#5) = pm := by
    rw [hk2.1 21#5 (by decide)]; simp only [wp_norm]; rw [hk1.1 21#5 (by decide)]
    simp [wp_norm, hx21]
  have h28 : s2.readReg64 (.gpr 28#5) = p := by
    rw [hk2.1 28#5 (by decide)]; simp only [wp_norm]; rw [hk1.1 28#5 (by decide)]
    simp [wp_norm, hx28]
  refine sepWP_of_pre_eq ?_ (smsg hmc s2 msg hmsg _ hA2 _ hp2 pm p m z0 z1 t0 t1 t2 t3 t4 t5 t6 t7
    (((s1.sp + 192#64) ↦ₛ prf) ∗ (0x1244682#64 ↦ₛ rnd) ∗ F) target post hpc2 hrun2 hal2 hx82
    h20 h21 h28 ?_)
  · simp only [Inv_pr, wp_norm]; rw [hsp2]; ac_rfl
  intro s' hpc' hrun' hal' hsp' hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx22 hk'
  rw [hsp2] at hsp' hx0 hx2
  rw [hsp1] at hsp' hx0 hx2
  have hR : Sponge.finishRef (Sponge.absorbL (Sponge.absorbL (Sponge.absorbL
      (Sponge.zeroLanes, 0) prf) rnd) msg).1 (Sponge.absorbL (Sponge.absorbL (Sponge.absorbL
      (Sponge.zeroLanes, 0) prf) rnd) msg).2 16 = Spec.shake256 (prf ++ rnd ++ msg) 16 := by
    rw [Sponge.shake256_eq, Sponge.absorbL_append, Sponge.absorbL_append]
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' hsp' hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx22 ?_)
  · rw [hsp2, hsp1, ← hR]
    have e1 : ∀ q : Sponge.Lanes × Nat, (q.1, q.2) = q := fun _ => rfl
    simp only [e1]
    ac_rfl
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [KpP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h <;> subst h <;>
        (rw [hk'.1 _ (by decide), hk2.1 _ (by decide)]; simp only [wp_norm]
         rw [hk1.1 _ (by decide)]; simp [wp_norm])
    · rw [hk'.2.1, hk2.2.1]; simp only [wp_norm]; rw [hk1.2.1]; simp [wp_norm]
    · rw [hk'.2.2, hk2.2.2]; simp only [wp_norm]; rw [hk1.2.2]; simp [wp_norm]

end Harness.Shake.Sign16
