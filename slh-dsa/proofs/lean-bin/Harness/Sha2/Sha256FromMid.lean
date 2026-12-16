/-
sha256_from after the whole blocks (0x21a2e4 … 0x21a4d4): the tail buffer built on the heap
(remainder, 0x80, zeros, bit length) and its one or two blocks compressed into the state.
-/
import Harness.Sha2.Sha256FromL2
import Harness.Sha2.Sha256FromMath
open Arm64 ProofLib Harness.MemOps Harness.Alloc

namespace Harness.Sha2.SF256
open Harness.Sha2.Sched

arm64_proof_prelude

/-- The bump arena after the call: the bytes from off0 to the new offset are used. -/
abbrev HeapPost (off0 : Nat) : SepProp :=
  ∃∗ off : Nat, ⌜off0 ≤ off ∧ off ≤ off0 + 1024⌝ ∗
    memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) ∗ HeapAt off

theorem heap_fin (ptr : BitVec 64) (buf : List (BitVec 8)) (off0 cap off : Nat) (Q : SepProp)
    (hl : buf.length ≤ cap) (hc : 0 < cap) (hp : ptr = newPtr1 (off - cap))
    (h1 : off0 + cap ≤ off) (h2 : off ≤ off0 + 2 * cap) (h3 : cap ≤ 512)
    (h4 : off0 + 2048 ≤ 0x1000000) :
    (ptr ↦ₛ buf) ∗ memRegion (ptr + BitVec.ofNat 64 buf.length) (cap - buf.length) ∗
      memRegion (newPtr1 off0) (off - off0 - cap) ∗ HeapAt off ∗ Q ⊢ HeapPost off0 ∗ Q := by
  refine Entails.trans (sepConj_mono_left
    (pointsToBytes_entails_memRegion_of_length (a := ptr) (n := buf.length) rfl)) ?_
  rw [← sepConj_assoc, ← memRegion_split' (b := ptr) (b' := ptr + BitVec.ofNat 64 buf.length)
    (n := buf.length) (k := cap - buf.length) (N := cap) (by omega) rfl (by omega),
    ← sepConj_assoc, sepConj_comm (memRegion ptr cap),
    ← memRegion_split' (b := newPtr1 off0) (b' := ptr) (n := off - off0 - cap) (k := cap)
      (N := off - off0) (by omega) ?_ (by omega)]
  · simp only [HeapPost, sepExists_sepConj_left]
    refine Entails.sepExists_right off ?_
    rw [sepConj_assoc]
    refine Entails.trans ?_ (Entails.of_eq (sepConj_assoc _ _ _).symm)
    refine Entails.pure_right ⟨by omega, by omega⟩ ?_
    simp only [sepConj_assoc, newPtr1, HeapAt]
    exact Entails.refl _
  · rw [hp, newPtr1, newPtr1, ← heap_add']; congr 2; omega

theorem foc4 (a b c d F : SepProp) : ((a ∗ b ∗ c ∗ d) ∗ F) = (a ∗ b ∗ c ∗ d ∗ F) := by
  simp only [sepConj_assoc]
theorem foc6 (a b c d e f F : SepProp) :
    ((a ∗ b ∗ c ∗ d ∗ e ∗ f) ∗ F) = (a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ F) := by
  simp only [sepConj_assoc]
theorem foc7 (a b c d e f g F : SepProp) :
    ((a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ g) ∗ F) = (a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ g ∗ F) := by
  simp only [sepConj_assoc]
theorem foc9 (a b c d e f g h i F : SepProp) :
    ((a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ g ∗ h ∗ i) ∗ F) = (a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ g ∗ h ∗ i ∗ F) := by
  simp only [sepConj_assoc]

/-- The schedule area: the Vec header (cap, ptr, len) and the scratch after it. -/
theorem mr256 (S : BitVec 64) :
    memRegion (S + 64#64) 256 = ∃∗ c0, ∃∗ c1, ∃∗ c2,
      ((S + 64#64) ↦₆₄ c0) ∗ ((S + 72#64) ↦₆₄ c1) ∗ ((S + 80#64) ↦₆₄ c2) ∗
      memRegion (S + 88#64) 232 := by
  rw [memRegion_uncons _ (n := 256) (by decide) (by decide), show (256 : Nat) - 8 = 248 from rfl,
    memRegion_uncons _ (n := 248) (by decide) (by decide), show (248 : Nat) - 8 = 240 from rfl,
    memRegion_uncons _ (n := 240) (by decide) (by decide), show (240 : Nat) - 8 = 232 from rfl]
  simp only [sepExists_sepConj_right, BitVec.add_assoc, BitVec.reduceAdd]

theorem cells256 (S c0 c1 c2 : BitVec 64) (Q : SepProp) :
    ((S + 64#64) ↦₆₄ c0) ∗ ((S + 72#64) ↦₆₄ c1) ∗ ((S + 80#64) ↦₆₄ c2) ∗
      memRegion (S + 88#64) 232 ∗ Q ⊢ memRegion (S + 64#64) 256 ∗ Q := by
  rw [mr256]
  simp only [← sepConj_assoc] at *
  refine sepConj_mono_left ?_
  simp only [sepConj_assoc]
  exact Entails.sepExists_right c0 (Entails.sepExists_right c1 (Entails.sepExists_right c2
    (Entails.refl _)))

theorem StR_keep (s s' : State) (st : List (BitVec 32)) (h : StR s st)
    (hk : KeepRegs [19#5, 23#5, 25#5, 26#5, 27#5, 28#5] s s')
    (h4 : s'.readReg64 (.gpr 4#5) = BitVec.setWidth 64 (st.getD 7 0)) : StR s' st := by
  obtain ⟨a, b, c, d, e, f, g, _⟩ := h
  have hfp := hk.2.1
  simp only [wp_norm] at hfp
  exact ⟨(hk.1 23#5 (by decide)).trans a, (hk.1 19#5 (by decide)).trans b, hfp.trans c,
    (hk.1 28#5 (by decide)).trans d, (hk.1 27#5 (by decide)).trans e,
    (hk.1 26#5 (by decide)).trans f, (hk.1 25#5 (by decide)).trans g, h4⟩

set_option maxHeartbeats 16000000 in
/-- 0x21a2e4 to 0x21a4d4: the padded tail built on the heap and compressed into the state. -/
theorem mid (hs : subroutine_ok Harness.Text.textProg 0x219a68#64 schedSpec)
    (hg : subroutine_ok Harness.Text.textProg 0x2142b4#64 growOneU8Spec)
    (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec) (hmc : MemcpyOk)
    (s : State) (S mp : BitVec 64) (msg : List (BitVec 8)) (st : List (BitVec 32))
    (pre off0 : Nat) (c16 : BitVec 64) (c36 : BitVec 32)
    (R : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hst : st.length = 8)
    (hpc : s.pc = 0x21a2e4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length)
    (hx20 : s.readReg64 (.gpr 20#5) = 0x200708#64)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (64 * (msg.length / 64)))
    (hS : StR s st)
    (hlen : msg.length + pre < 2 ^ 61) (hoff0 : off0 + 2048 ≤ 0x1000000)
    (hnext : ∀ (s' : State) (c16' c48 c56 : BitVec 64) (c36' : BitVec 32),
      s'.pc = 0x21a4d4#64 → s'.status = .Running → s'.spAligned = true → s'.sp = S →
      StR s' (foldB st (padTail pre msg) ((padTail pre msg).length / 64)) →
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
  have hq : 64 * (msg.length / 64) ≤ msg.length := Nat.mul_div_le _ _
  have hq2 : msg.length - 64 * (msg.length / 64) < 64 := by
    have := Nat.div_add_mod msg.length 64; have := Nat.mod_lt msg.length (show 64 > 0 by decide)
    omega
  rw [mr256, show stackFrameAt S 304 = _ from stackFrameAt_split S 112 192]
  simp only [sepExists_sepConj_left]
  refine SepWP.exists_elim fun z0 => SepWP.exists_elim fun z1 => SepWP.exists_elim fun z2 => ?_
  wp_reframe [(S + 64#64) ↦₆₄ z0, (S + 72#64) ↦₆₄ z1, (S + 80#64) ↦₆₄ z2, HeapAt off0,
    stackFrameAt S 112, (S + 36#64) ↦₃₂ c36, (S + 16#64) ↦₆₄ c16, (S + 48#64) ↦₆₄ mp, mp ↦ₛ msg]
  rw [foc9]
  refine rem_phase hg hdr hmc s S mp msg (64 * (msg.length / 64)) off0 (st.getD 7 0)
    z0 z1 z2 c16 c36 _ target post hpc hrun hal hsp hx2 hx21 hS.2.2.2.2.2.2.2 hq hq2
    (by omega) hoff0 ?_
  intro s1 cap off1 ptr c4' h1pc h1run h1al h1sp h1x24 h1x10 h1x4 k1 hv1 hlt1
  have ht : (msg.drop (64 * (msg.length / 64))).length = msg.length - 64 * (msg.length / 64) :=
    List.length_drop
  generalize htd : msg.drop (64 * (msg.length / 64)) = t at ht ⊢
  rw [← ht] at h1x24 hv1 hlt1 ⊢
  wp_reframe [VB S off0 cap ptr off1 t, (S + 80#64) ↦₆₄ BitVec.ofNat 64 t.length,
    stackFrameAt S 112, (S + 36#64) ↦₃₂ st.getD 7 0, (S + 40#64) ↦₆₄ BitVec.ofNat 64 pre,
    (S + 56#64) ↦₆₄ BitVec.ofNat 64 msg.length]
  rw [foc6]
  refine z_all hg s1 S off0 cap off1 ptr t (st.getD 7 0) (BitVec.ofNat 64 pre)
    (BitVec.ofNat 64 msg.length) _ target post h1pc h1run h1al h1sp h1x24 h1x10 h1x4 hv1 hlt1
    (by omega) ?_
  intro s2 cap2 off2 ptr2 h2pc h2run h2al h2sp h2x22 h2x24 h2x21 h2x4 k2 hv2
  have hd : (t ++ [0x80#8] ++ List.replicate ((119 - t.length) % 64) 0#8).length =
      t.length + 1 + (119 - t.length) % 64 := by simp; omega
  generalize hdata : t ++ [0x80#8] ++ List.replicate ((119 - t.length) % 64) 0#8 = data at hd ⊢
  rw [← hd] at h2x22 hv2 ⊢
  have e21 : s2.readReg64 (.gpr 21#5) =
      BitVec.ofNat 64 (64 * (msg.length / 64) + pre) := by
    rw [h2x21, k1.1 21#5 (by decide), hx21, BitVec.ofNat_add]
  refine v3 hdr s2 S off0 cap2 off2 ptr2 data msg.length pre (64 * (msg.length / 64) + pre)
    (st.getD 7 0) _ target post h2pc h2run h2al h2sp h2x24 e21 h2x22 h2x4 (by omega) (by omega)
    hv2 (by omega) ?_
  intro s3 cap3 off3 ptr3 h3pc h3run h3al h3sp h3x22 h3x24 h3x4 k3 hv3 hcap3
  wp_reframe [VB S off0 cap3 ptr3 off3 data, (S + 48#64) ↦₆₄ mp,
    (S + 56#64) ↦₆₄ BitVec.ofNat 64 msg.length, stackFrameAt S 112]
  rw [foc4]
  refine len_put s3 S off0 cap3 off3 ptr3 data (msg.length + pre) mp _ _ target post h3pc h3run
    h3al h3sp h3x22 h3x24 (by omega) hcap3 hv3.2.2.2.1 ?_
  intro s4 h4pc h4run h4al h4sp h4x2 h4x3 h4x22 k4
  -- the tail blocks
  have hbuf : data ++ Spec.toByte (8 * (msg.length + pre)) 8 = padTail pre msg := by
    rw [← hdata, ← htd]; rfl
  have hbl : (padTail pre msg).length = data.length + 8 := by
    rw [← hbuf]; simp [Spec.toByte]
  obtain ⟨hm0, hm1, hm2⟩ := padTail_length pre msg
  rw [hbuf]
  unfold VB
  wp_reframe [(S + 64#64) ↦₆₄ BitVec.ofNat 64 cap3, (S + 72#64) ↦₆₄ ptr3,
    (S + 80#64) ↦₆₄ BitVec.ofNat 64 data.length, memRegion (S + 88#64) 232]
  rw [foc4]
  refine SepWP.weaken_pre (cells256 S _ _ _ _) ?_
  wp_reframe [memRegion (S + 64#64) 256, ptr3 ↦ₛ padTail pre msg,
    (S + 48#64) ↦₆₄ BitVec.ofNat 64 (data.length + 8), (S + 56#64) ↦₆₄ ptr3, KTab,
    stackFrameAt S 112, stackFrameAt (S - 112#64) 192]
  rw [foc7, ← sepConj_assoc (stackFrameAt S 112),
    ← show stackFrameAt S 304 = _ from stackFrameAt_split S 112 192, ← hbl]
  have kS : StR s4 st := by
    refine StR_keep s s4 st hS ?_ ?_
    · exact KeepRegs.trans (KeepRegs.mono (by decide) k1) (KeepRegs.trans
        (KeepRegs.mono (by decide) k2) (KeepRegs.trans (KeepRegs.mono (by decide) k3)
          (KeepRegs.mono (by decide) k4)))
    · rw [k4.1 4#5 (by decide), h3x4]
  have k20 : s4.readReg64 (.gpr 20#5) = 0x200708#64 := by
    rw [k4.1 20#5 (by decide), k3.1 20#5 (by decide), k2.1 20#5 (by decide),
      k1.1 20#5 (by decide), hx20]
  rw [show st = foldB st (padTail pre msg) 0 from by simp [foldB]] at kS
  refine l2_loop hs ptr3 S (padTail pre msg) st (by omega) hst _ target post
    ((padTail pre msg).length / 64 - 1) 0 s4 (by omega) h4pc h4run h4al h4sp
    (by rw [h4x2, hbl]) (by rw [h4x3]) k20 h4x22 kS ?_
  intro s5 h5pc h5run h5al h5sp kS5 k5
  obtain ⟨_, hv3b, hv3c, hv3d, hv3e, hv3f⟩ := hv3
  have hp3 : ptr3 = newPtr1 (off3 - cap3) := by
    rcases hv3f with ⟨h, _⟩ | ⟨_, h⟩
    · omega
    · exact h
  wp_reframe [ptr3 ↦ₛ padTail pre msg,
    memRegion (ptr3 + BitVec.ofNat 64 (padTail pre msg).length) (cap3 - (padTail pre msg).length),
    memRegion (newPtr1 off0) (off3 - off0 - cap3), HeapAt off3]
  rw [foc4]
  refine SepWP.weaken_pre (heap_fin ptr3 (padTail pre msg) off0 cap3 off3 _ (by omega) (by omega)
    hp3 hv3b hv3c hv3d hv3e) ?_
  refine SepWP.weaken_pre ?_ (hnext s5 c4' (BitVec.ofNat 64 (padTail pre msg).length) ptr3 (st.getD 7 0) h5pc h5run h5al h5sp kS5
    (k5.2.2.trans (k4.2.2.trans (k3.2.2.trans (k2.2.2.trans k1.2.2)))))
  sep_frame

end Harness.Sha2.SF256
