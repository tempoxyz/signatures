/-
sha512_from after the whole blocks (0x2218e4 … 0x221a38): the tail buffer built on the heap
(remainder, 0x80, zeros, bit length) and its one or two blocks compressed into the state.
-/
import Harness.Sha2.Sha512FromLen
import Harness.Sha2.Sha512FromL2
import Harness.Sha2.Sha512FromMath
open Arm64 ProofLib Harness.MemOps Harness.Alloc

namespace Harness.Sha2.SF
open Harness.Sha2.C512

arm64_proof_prelude

/-- The bump arena after the call: the bytes from off0 to the new offset are used. -/
abbrev HeapPost (off0 : Nat) : SepProp :=
  ∃∗ off : Nat, ⌜off0 ≤ off ∧ off ≤ off0 + 1024⌝ ∗
    memRegion (0x244638#64 + BitVec.ofNat 64 off0) (off - off0) ∗ HeapAt off

theorem mr64S (S : BitVec 64) :
    memRegion (S + 128#64) 64 = ∃∗ c0, ∃∗ c1, ∃∗ c2, ∃∗ c3, ∃∗ c4, ∃∗ c5, ∃∗ c6, ∃∗ c7,
      ((S + 128#64) ↦₆₄ c0) ∗ ((S + 136#64) ↦₆₄ c1) ∗ ((S + 144#64) ↦₆₄ c2) ∗
      ((S + 152#64) ↦₆₄ c3) ∗ ((S + 160#64) ↦₆₄ c4) ∗ ((S + 168#64) ↦₆₄ c5) ∗
      ((S + 176#64) ↦₆₄ c6) ∗ ((S + 184#64) ↦₆₄ c7) := by
  rw [mr64_at]; simp only [BitVec.reduceAdd]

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

theorem foc3 (a b c F : SepProp) : ((a ∗ b ∗ c) ∗ F) = (a ∗ b ∗ c ∗ F) := by
  simp only [sepConj_assoc]
theorem foc4 (a b c d F : SepProp) : ((a ∗ b ∗ c ∗ d) ∗ F) = (a ∗ b ∗ c ∗ d ∗ F) := by
  simp only [sepConj_assoc]
theorem foc5 (a b c d e F : SepProp) : ((a ∗ b ∗ c ∗ d ∗ e) ∗ F) = (a ∗ b ∗ c ∗ d ∗ e ∗ F) := by
  simp only [sepConj_assoc]
theorem foc6 (a b c d e f F : SepProp) :
    ((a ∗ b ∗ c ∗ d ∗ e ∗ f) ∗ F) = (a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ F) := by
  simp only [sepConj_assoc]

theorem foc8 (a b c d e f g h F : SepProp) :
    ((a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ g ∗ h) ∗ F) = (a ∗ b ∗ c ∗ d ∗ e ∗ f ∗ g ∗ h ∗ F) := by
  simp only [sepConj_assoc]

theorem cells_memS (S z0 z1 z2 z3 z4 z5 z6 z7 : BitVec 64) (Q : SepProp) :
    ((S + 128#64) ↦₆₄ z0) ∗ ((S + 136#64) ↦₆₄ z1) ∗ ((S + 144#64) ↦₆₄ z2) ∗
      ((S + 152#64) ↦₆₄ z3) ∗ ((S + 160#64) ↦₆₄ z4) ∗ ((S + 168#64) ↦₆₄ z5) ∗
      ((S + 176#64) ↦₆₄ z6) ∗ ((S + 184#64) ↦₆₄ z7) ∗ Q ⊢ memRegion (S + 128#64) 64 ∗ Q := by
  rw [mr64S]
  simp only [← sepConj_assoc] at *
  refine sepConj_mono_left ?_
  simp only [sepConj_assoc]
  exact Entails.sepExists_right z0 (Entails.sepExists_right z1 (Entails.sepExists_right z2
    (Entails.sepExists_right z3 (Entails.sepExists_right z4 (Entails.sepExists_right z5
    (Entails.sepExists_right z6 (Entails.sepExists_right z7 (Entails.refl _))))))))

theorem sf_join (S : BitVec 64) (F : SepProp) :
    stackFrameAt S 112 ∗ stackFrameAt (S - 112#64) 1264 ∗ F = stackFrameAt S 1376 ∗ F := by
  rw [show stackFrameAt S 1376 = _ from stackFrameAt_split S 112 1264, sepConj_assoc]

set_option maxHeartbeats 16000000 in
/-- 0x2218e4 to 0x221a38: the padded tail built on the heap and compressed into the state. -/
theorem mid (hc : subroutine_ok Harness.Text.textProg 0x220dcc#64 compressSpec) (hmc : MemcpyOk)
    (hg : subroutine_ok Harness.Text.textProg 0x2142b4#64 growOneU8Spec)
    (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (s : State) (S mp : BitVec 64) (msg : List (BitVec 8)) (st1 : List (BitVec 64))
    (pre off0 : Nat) (R : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hst : st1.length = 8)
    (hpc : s.pc = 0x2218e4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = S) (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 pre)
    (hx22 : s.readReg64 (.gpr 22#5) = mp)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (128 * (msg.length / 128)))
    (hlen : msg.length + pre < 2 ^ 60) (hoff0 : off0 + 2048 ≤ 0x1000000)
    (hnext : ∀ s' : State, s'.pc = 0x221a38#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = S → KeepRegs [19#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (memRegion (S + 128#64) 64 ∗
         ((S + 64#64) ↦ₛ enc64 (foldB st1 (padTail pre msg) ((padTail pre msg).length / 128))) ∗
         (mp ↦ₛ msg) ∗ (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt S 1376 ∗
         HeapPost off0 ∗ R) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (S + 128#64) 64 ∗ ((S + 64#64) ↦ₛ enc64 st1) ∗ (mp ↦ₛ msg) ∗
        (0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ stackFrameAt S 1376 ∗ HeapAt off0 ∗ R) post := by
  have hq : 128 * (msg.length / 128) ≤ msg.length := Nat.mul_div_le _ _
  have hq2 : msg.length - 128 * (msg.length / 128) < 128 := by
    have := Nat.div_add_mod msg.length 128; have := Nat.mod_lt msg.length (show 128 > 0 by decide)
    omega
  rw [mr64S, show stackFrameAt S 1376 = _ from stackFrameAt_split S 112 1264]
  simp only [sepExists_sepConj_left]
  refine SepWP.exists_elim fun z0 => SepWP.exists_elim fun z1 => SepWP.exists_elim fun z2 =>
    SepWP.exists_elim fun z3 => SepWP.exists_elim fun z4 => SepWP.exists_elim fun z5 =>
    SepWP.exists_elim fun z6 => SepWP.exists_elim fun z7 => ?_
  wp_reframe [(S + 128#64) ↦₆₄ z0, (S + 136#64) ↦₆₄ z1, (S + 144#64) ↦₆₄ z2, HeapAt off0,
    stackFrameAt S 112, mp ↦ₛ msg]
  rw [foc6]
  refine rem_phase hg hdr hmc s S mp msg (128 * (msg.length / 128)) off0 z0 z1 z2 _ target post
    hpc hrun hal hsp hx20 hx22 hx24 hq hq2 (by omega) hoff0 ?_
  intro s1 cap off1 ptr h1pc h1run h1al h1sp h1x23 h1x25 k1 hv1 hlt1
  -- the remainder
  have ht : (msg.drop (128 * (msg.length / 128))).length = msg.length - 128 * (msg.length / 128) :=
    List.length_drop
  generalize htd : msg.drop (128 * (msg.length / 128)) = t at ht ⊢
  rw [← ht] at h1x23 hv1 hlt1 ⊢
  refine z_all hg s1 S off0 cap off1 ptr t _ target post h1pc h1run h1al h1sp h1x23 h1x25 hv1 hlt1
    (by omega) ?_
  intro s2 cap2 off2 ptr2 h2pc h2run h2al h2sp h2x22 h2x24 k2 hv2
  have hd : (t ++ [0x80#8] ++ List.replicate ((239 - t.length) % 128) 0#8).length =
      t.length + 1 + (239 - t.length) % 128 := by simp; omega
  generalize hdata : t ++ [0x80#8] ++ List.replicate ((239 - t.length) % 128) 0#8 = data at hd ⊢
  rw [← hd] at h2x22 hv2 ⊢
  have e20 : s2.readReg64 (.gpr 20#5) = BitVec.ofNat 64 msg.length := by
    rw [k2.1 20#5 (by decide), k1.1 20#5 (by decide), hx20]
  have e21 : s2.readReg64 (.gpr 21#5) = BitVec.ofNat 64 pre := by
    rw [k2.1 21#5 (by decide), k1.1 21#5 (by decide), hx21]
  have e24 : s2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (128 * (msg.length / 128) + pre) := by
    rw [h2x24, k1.1 24#5 (by decide), k1.1 21#5 (by decide), hx24, hx21, BitVec.ofNat_add]
  refine v3 hdr s2 S off0 cap2 off2 ptr2 data msg.length pre _ _ target post h2pc h2run h2al h2sp
    e20 e21 h2x22 e24 (by omega) (by omega) hv2 (by omega) (by omega) ?_
  intro s3 cap3 off3 ptr3 h3pc h3run h3al h3sp h3x22 h3x23 k3 hv3 hcap3
  refine len_put s3 S off0 cap3 off3 ptr3 data (msg.length + pre) _ target post h3pc h3run h3al
    h3sp h3x22 h3x23 (by omega) hcap3 hv3.2.2.2.1 ?_
  intro s4 h4pc h4run h4al h4sp h4x20 h4x21 h4x22 k4
  -- the tail blocks
  have hbuf : data ++ Spec.toByte (8 * (msg.length + pre)) 16 = padTail pre msg := by
    rw [← hdata, ← htd]; rfl
  have hbl : (padTail pre msg).length = data.length + 16 := by
    rw [← hbuf]; simp [Spec.toByte]
  obtain ⟨hm0, hm1, hm2⟩ := padTail_length pre msg
  rw [hbuf]
  unfold VB
  wp_reframe [(S + 128#64) ↦₆₄ BitVec.ofNat 64 cap3, (S + 136#64) ↦₆₄ ptr3,
    (S + 144#64) ↦₆₄ BitVec.ofNat 64 data.length, (S + 152#64) ↦₆₄ z3, (S + 160#64) ↦₆₄ z4,
    (S + 168#64) ↦₆₄ z5, (S + 176#64) ↦₆₄ z6, (S + 184#64) ↦₆₄ z7]
  rw [foc8]
  refine SepWP.weaken_pre (cells_memS S _ _ _ _ _ _ _ _ _) ?_
  wp_reframe [memRegion (S + 128#64) 64, (S + 64#64) ↦ₛ enc64 st1, ptr3 ↦ₛ padTail pre msg,
    0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K, stackFrameAt S 112, stackFrameAt (S - 112#64) 1264]
  rw [foc6, sf_join]
  rw [show st1 = foldB st1 (padTail pre msg) 0 from by simp [foldB]]
  refine l2_loop hc hmc ptr3 S (padTail pre msg) st1 (by omega) hst _ target post
    ((padTail pre msg).length / 128 - 1) 0 s4 (by omega) h4pc h4run h4al h4sp
    (by rw [h4x20]) h4x21 (by rw [h4x22, hbl]) ?_
  intro s5 h5pc h5run h5al h5sp k5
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
  have kk : KeepRegs [19#5, 27#5, 28#5] s s5 :=
    KeepRegs.trans (KeepRegs.mono (by decide) k1) (KeepRegs.trans (KeepRegs.mono (by decide) k2)
      (KeepRegs.trans (KeepRegs.mono (by decide) k3) (KeepRegs.trans k4
        (KeepRegs.mono (by decide) k5))))
  refine SepWP.weaken_pre ?_ (hnext s5 h5pc h5run h5al h5sp kk)
  sep_frame

end Harness.Sha2.SF
