/-
slh_sign_internal_with::<Shake, 16> (0x22a0e8): chaining the proved pieces.

Proved here (all closed, axioms propext / Classical.choice / Quot.sound only):
* sign16_tail: 0x22aeb4 (after the last hypertree layer) through the bridge
  (ldr x25, [sp, #0x140]; b 0x22a59c) and the epilogue epiA..epiD to ret, with
  R ‖ SIG_FORS ‖ SIG_HT moved to the caller's return slot.
* htLoop26 (and lfin26 / lxb26 / lxa26 / lxab26 / layer26): the hypertree layer loop, also
  tracking x26 = current signature length.
* sign16_htt: 0x22a794 (loop entry) to ret.
* hpk29 / sign16_4ec: 0x22a4ec (FORS public key copied to the root slot, empty SIG_HT Vec,
  loop setup) to ret.
* fpkCall29: the fors_pk_from_sig call 0x22a4bc to 0x22a4ec, also keeping x29.

Not yet here: the head of the function (0x22a0e8 to 0x22a4bc: prologue, randomizer, message
digest, digit split, base_2b, FORS signature), the frame reconciliation between the pieces,
sign16Spec and sign16_ok.
-/
import Harness.Shake.Sign16Epi
import Harness.Shake.Sign16HtInd
import Harness.Shake.Sign16Spec
import Harness.Shake.Sign16HPk
import Harness.Shake.Sign16FGo
import Harness.Shake.Vfy16Call
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Alloc Harness.Sponge.Finish
  Harness.Adrs

namespace Harness.Shake.Sign16

arm64_proof_prelude

theorem e320 (sp : BitVec 64) : sp + 312#64 + 8#64 = sp + 320#64 := by
  rw [BitVec.add_assoc]; rfl

/-! ## Rearrangements (abstract) -/

/-- The precondition, the Vec's pointer cell first for the bridge. -/
theorem tl0 (vcap vptr hsb hsr x328 r208 c656 c664 c672 heap fsb x40 sav o0 o1 o2 sf F : SepProp) :
    ((vcap ∗ vptr ∗ hsb ∗ hsr) ∗ x328 ∗ r208 ∗ c656 ∗ c664 ∗ c672 ∗ heap ∗ fsb ∗ x40 ∗ sav ∗
      o0 ∗ o1 ∗ o2 ∗ sf ∗ F) =
    (vptr ∗ (c656 ∗ c664 ∗ c672 ∗ r208 ∗ heap ∗ sf ∗
      (vcap ∗ hsb ∗ hsr ∗ x328 ∗ fsb ∗ x40 ∗ sav ∗ o0 ∗ o1 ∗ o2 ∗ F))) := by
  ac_rfl

/-- After the bridge, into epiA. -/
theorem tl1 (vptr c656 c664 c672 r208 heap sf vcap X : SepProp) :
    (vptr ∗ (c656 ∗ c664 ∗ c672 ∗ r208 ∗ heap ∗ sf ∗ (vcap ∗ X))) =
    (c656 ∗ c664 ∗ c672 ∗ r208 ∗ heap ∗ sf ∗ (vcap ∗ vptr ∗ X)) := by
  ac_rfl

/-- epiA's result into epiB. -/
theorem tlB (c656 c664 c672 rb r208 heap sf vcap vptr hsb hsr x328 fsb x40 sav o0 o1 o2 F : SepProp) :
    (c656 ∗ c664 ∗ c672 ∗ rb ∗ r208 ∗ heap ∗ sf ∗
      (vcap ∗ vptr ∗ hsb ∗ hsr ∗ x328 ∗ fsb ∗ x40 ∗ sav ∗ o0 ∗ o1 ∗ o2 ∗ F)) =
    (c656 ∗ c664 ∗ c672 ∗ rb ∗ heap ∗ fsb ∗ sf ∗
      (r208 ∗ vcap ∗ vptr ∗ hsb ∗ hsr ∗ x328 ∗ x40 ∗ sav ∗ o0 ∗ o1 ∗ o2 ∗ F)) := by
  ac_rfl

/-- epiB's result into epiC. -/
theorem tlC (c656 c664 c672 db sp0 rb heap fsb sf r208 vcap vptr hsb hsr x328 x40 sav o0 o1 o2
    F : SepProp) :
    (c656 ∗ c664 ∗ c672 ∗ db ∗ sp0 ∗ rb ∗ heap ∗ fsb ∗ sf ∗
      (r208 ∗ vcap ∗ vptr ∗ hsb ∗ hsr ∗ x328 ∗ x40 ∗ sav ∗ o0 ∗ o1 ∗ o2 ∗ F)) =
    (c656 ∗ c664 ∗ c672 ∗ db ∗ sp0 ∗ heap ∗ hsb ∗ x40 ∗ sf ∗
      (rb ∗ fsb ∗ r208 ∗ vcap ∗ vptr ∗ hsr ∗ x328 ∗ sav ∗ o0 ∗ o1 ∗ o2 ∗ F)) := by
  ac_rfl

/-- epiC's result into epiD. -/
theorem tlD (c656 c664 c672 db spare p2 heap hsb x40 sf rb fsb r208 vcap vptr hsr x328 sav o0 o1
    o2 F : SepProp) :
    (c656 ∗ c664 ∗ c672 ∗ db ∗ spare ∗ p2 ∗ heap ∗ hsb ∗ x40 ∗ sf ∗
      (rb ∗ fsb ∗ r208 ∗ vcap ∗ vptr ∗ hsr ∗ x328 ∗ sav ∗ o0 ∗ o1 ∗ o2 ∗ F)) =
    (sav ∗ c656 ∗ c664 ∗ o0 ∗ o1 ∗ o2 ∗
      (db ∗ spare ∗ heap ∗ fsb ∗ r208 ∗ (vcap ∗ vptr ∗ hsb ∗ hsr) ∗ x328 ∗ x40 ∗ sf ∗
        (c672 ∗ p2 ∗ rb ∗ F))) := by
  ac_rfl

/-! ## The bridge at 0x22aeb4 -/

/-- What the bridge keeps. -/
abbrev KB : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 8000000 in
/-- 0x22aeb4: ldr x25, [sp, #0x140] (the hypertree signature's pointer), then b 0x22a59c. -/
theorem tbridge (s : State) (ptrJ : BitVec 64) (G : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22aeb4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22a59c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 25#5) = ptrJ → KeepRegs KB s s' →
      SepWP Harness.Text.textProg target s' (((s.sp + 320#64) ↦₆₄ ptrJ) ∗ G) post) :
    SepWP Harness.Text.textProg target s (((s.sp + 320#64) ↦₆₄ ptrJ) ∗ G) post := by
  have hcode := sign16_hasCode
  wp_sym_steps 2
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) ?_)
  · rfl
  · refine ⟨fun r hr => ?_, by simp [wp_norm], by simp [wp_norm]⟩
    simp only [KB, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]

/-! ## The tail: 0x22aeb4 to ret -/

set_option maxHeartbeats 80000000 in
/-- 0x22aeb4 to ret: the hypertree signature's pointer reloaded from its Vec, then the epilogue
assembles R ‖ SIG_FORS ‖ SIG_HT in a fresh Vec, moves it to the return slot and restores the
twelve saved registers. -/
theorem sign16_tail (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (s : State) (R fs hs : List (BitVec 8)) (hR : R.length = 16)
    (hfs : 16 ≤ fs.length) (hfs' : fs.length < 2 ^ 23) (hhs : 0 < hs.length)
    (hhs' : hs.length < 2 ^ 23) (capJ : Nat) (ptrJ fp outp z0 z1 z2 o0 o1 o2 lenc : BitVec 64)
    (off0 : Nat) (hoff : off0 + 3 * fs.length + hs.length + 72 ≤ 0x1000000)
    (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22aeb4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 fs.length)
    (hx24 : s.readReg64 (.gpr 24#5) = fp)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 hs.length)
    (hfin : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 960#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Xmss16.Saved (s.sp + 960#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
        ((s.sp + 656#64) ↦₆₄
          BitVec.ofNat 64 (rnc1 (R ++ fs).length hs.length (R ++ fs).length)) ∗
        ((s.sp + 664#64) ↦₆₄ newPtr1 (off0 + 32 + fs.length)) ∗
        (outp ↦₆₄ BitVec.ofNat 64 (rnc1 (R ++ fs).length hs.length (R ++ fs).length)) ∗
        ((outp + 8#64) ↦₆₄ newPtr1 (off0 + 32 + fs.length)) ∗
        ((outp + 16#64) ↦₆₄ BitVec.ofNat 64 ((R ++ fs).length + hs.length)) ∗
        ((newPtr1 (off0 + 32 + fs.length) ↦ₛ ((R ++ fs) ++ hs)) ∗
         memRegion (newPtr1 (off0 + 32 + fs.length) +
             BitVec.ofNat 64 ((R ++ fs).length + hs.length))
           (rnc1 (R ++ fs).length hs.length (R ++ fs).length - ((R ++ fs).length + hs.length)) ∗
         HeapAt (off0 + 32 + fs.length + rnc1 (R ++ fs).length hs.length (R ++ fs).length) ∗
         (fp ↦ₛ fs) ∗ ((s.sp + 208#64) ↦ₛ R) ∗ VJ (s.sp + 312#64) capJ ptrJ hs ∗
         ((s.sp + 328#64) ↦₆₄ lenc) ∗ ((s.sp + 40#64) ↦₆₄ outp) ∗ stackFrameAt s.sp 112 ∗
         (((s.sp + 672#64) ↦₆₄ BitVec.ofNat 64 (R ++ fs).length) ∗
          (newPtr1 (off0 + 16) ↦ₛ (R ++ fs)) ∗ (newPtr1 off0 ↦ₛ R) ∗ F)))) :
    SepWP Harness.Text.textProg x30 s
      (VJ (s.sp + 312#64) capJ ptrJ hs ∗ ((s.sp + 328#64) ↦₆₄ lenc) ∗ ((s.sp + 208#64) ↦ₛ R) ∗
       ((s.sp + 656#64) ↦₆₄ z0) ∗ ((s.sp + 664#64) ↦₆₄ z1) ∗ ((s.sp + 672#64) ↦₆₄ z2) ∗
       HeapAt off0 ∗ (fp ↦ₛ fs) ∗ ((s.sp + 40#64) ↦₆₄ outp) ∗
       Xmss16.Saved (s.sp + 960#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
       (outp ↦₆₄ o0) ∗ ((outp + 8#64) ↦₆₄ o1) ∗ ((outp + 16#64) ↦₆₄ o2) ∗
       stackFrameAt s.sp 112 ∗ F) post := by
  have hDl : (R ++ fs).length = 16 + fs.length := by rw [List.length_append, hR]
  simp only [VJ, e320]
  rw [tl0]
  refine tbridge s ptrJ _ x30 post hpc hrun hal ?_
  intro s1 hpc1 hrun1 hal1 hsp1 h25 k1
  rw [tl1]
  refine sepWP_of_pre_eq ?_ (epiA hdr hmc s1 R hR z0 z1 z2 off0 (by omega) ?FA x30 post hpc1 hrun1
    hal1 ?_)
  · rw [hsp1]
  intro sA hpcA hrunA halA hspA hA19 hA20 hA21 hA8 kA
  refine sepWP_of_pre_eq ?_ (epiB hdr hmc sA R fs hR hfs (by omega) fp off0 (by omega) ?FB x30
    post hpcA hrunA halA hA19 hA20 hA21 hA8
    (by rw [kA.1 22#5 (by decide), k1.1 22#5 (by decide), hx22])
    (by rw [kA.1 24#5 (by decide), k1.1 24#5 (by decide), hx24]) ?_)
  · rw [hspA, hsp1]
    exact (tlB _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  intro sB hpcB hrunB halB hspB hB19 hB20 hB21 hB22 kB
  refine sepWP_of_pre_eq ?_ (epiC hdr hmc sB (R ++ fs) hs (by rw [hDl]; omega) hhs (by omega)
    (newPtr1 (off0 + 16)) ptrJ (off0 + 32 + fs.length) (by rw [hDl]; omega) ?FC x30 post
    hpcB hrunB halB hB19 hB20 (by rw [hB21, hDl])
    (by rw [hB22, hDl, Nat.add_sub_cancel_left]) (by rw [hDl]; omega)
    (by rw [kB.1 25#5 (by decide), kA.1 25#5 (by decide), h25])
    (by rw [kB.1 26#5 (by decide), kA.1 26#5 (by decide), k1.1 26#5 (by decide), hx26])
    outp ?_)
  · rw [hspB, hspA, hsp1, hDl]
    exact (tlC _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  intro sC hpcC hrunC halC hspC hC19 hC20 hC26 hC21 kC
  refine sepWP_of_pre_eq ?_ (epiD sC outp
    (BitVec.ofNat 64 (rnc1 (R ++ fs).length hs.length (R ++ fs).length))
    (newPtr1 (off0 + 32 + fs.length)) o0 o1 o2 (R ++ fs).length hs.length
    x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ?FD post hpcC hrunC halC hC20 hC21 hC26 ?_)
  · rw [hspC, hspB, hspA, hsp1]
    exact (tlD _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).symm
  intro sD hpcD hrunD hspD hD19 hD20 hD21 hD22 hD23 hD24 hD25 hD26 hD27 hD28 hD29 hvD
  rw [hspC, hspB, hspA, hsp1]
  simpa only [VJ, e320] using hfin sD hpcD hrunD (by rw [hspD, hspC, hspB, hspA, hsp1]) hD19 hD20
    hD21 hD22 hD23 hD24 hD25 hD26 hD27 hD28 hD29
    (hvD.trans (kC.2.2.trans (kB.2.2.trans (kA.2.2.trans k1.2.2))))


/-! ## The hypertree loop, keeping the signature length in x26 -/

set_option maxHeartbeats 16000000 in
/-- 0x22abd0: the layer's XMSS signature pushed onto the hypertree signature, the new root
copied to sp + 0x150, the next tree and leaf, then on to the next layer (or out). -/
theorem lfin26 (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (s : State) (capJ : Nat) (ptrJ : BitVec 64) (sigJ xsig : List (BitVec 8))
    (L d hp t offA : Nat) (mask sigp r0 r1 q0 q1 : BitVec 64)
    (hg : xsig.length = 560 + 16 * hp) (hv : VJg (560 + 16 * hp) capJ sigJ.length)
    (hfit : offA + 2 * (sigJ.length + (560 + 16 * hp)) ≤ 0x1000000)
    (hL : L + 1 < 2 ^ 32) (hd : d < 2 ^ 32) (hp32 : hp < 32) (ht : t < 2 ^ 64)
    (hmask : mask = BitVec.ofNat 64 (2 ^ hp - 1))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22abd0#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (560 + 16 * hp))
    (hx27 : s.readReg64 (.gpr 27#5) = sigp)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (L + 1))
    (hnext : ∀ (s' : State) (capJ' : Nat) (ptrJ' : BitVec 64) (offB : Nat) (J : SepProp),
      VJg (560 + 16 * hp) capJ' (sigJ ++ xsig).length → offA ≤ offB →
      offB ≤ offA + 2 * (sigJ.length + (560 + 16 * hp)) →
      s'.pc = (if L + 1 = d then 0x22aeb4#64 else 0x22a794#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (L + 1) →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (t % 2 ^ hp) →
      s'.readReg64 (.gpr 27#5) = 1#64 →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (sigJ ++ xsig).length → KeepRegsV KHL s s' →
      SepWP Harness.Text.textProg target s'
        (VJ (s.sp + 312#64) capJ' ptrJ' (sigJ ++ xsig) ∗ HeapAt offB ∗ J ∗
         ((s.sp + 328#64) ↦₆₄ BitVec.ofNat 64 (sigJ ++ xsig).length) ∗ (sigp ↦ₛ xsig) ∗
         ((s.sp + 336#64) ↦₆₄ r0) ∗ ((s.sp + 344#64) ↦₆₄ r1) ∗
         ((s.sp + 656#64) ↦₆₄ r0) ∗ ((s.sp + 664#64) ↦₆₄ r1) ∗
         ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ ((s.sp + 32#64) ↦₆₄ mask) ∗
         ((s.sp + 48#64) ↦₃₂ BitVec.ofNat 32 d) ∗
         ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 (t >>> hp)) ∗ stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VJ (s.sp + 312#64) capJ ptrJ sigJ ∗ HeapAt offA ∗
       ((s.sp + 328#64) ↦₆₄ BitVec.ofNat 64 sigJ.length) ∗ (sigp ↦ₛ xsig) ∗
       ((s.sp + 336#64) ↦₆₄ q0) ∗ ((s.sp + 344#64) ↦₆₄ q1) ∗
       ((s.sp + 656#64) ↦₆₄ r0) ∗ ((s.sp + 664#64) ↦₆₄ r1) ∗ stackFrameAt s.sp 112 ∗
       (((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ ((s.sp + 32#64) ↦₆₄ mask) ∗
        ((s.sp + 48#64) ↦₃₂ BitVec.ofNat 32 d) ∗ ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 t) ∗ F))
      post := by
  refine lpushJ hdr hmc s ptrJ capJ offA (560 + 16 * hp) sigJ xsig hg (by omega) hv hfit sigp r0 r1
    q0 q1 _ target post hpc hrun hal hx26 hx27 ?_
  intro s1 cap1 ptr1 off1 J hv1 h1 h2 hpc1 hrun1 hal1 hsp1 h23 h26 hk1
  rw [← hsp1, finQ1]
  have hand := and_mask t hp ht (by omega)
  refine lstep s1 sigJ.length (560 + 16 * hp) L d hp (BitVec.ofNat 64 t) mask _
    (by omega) hL hd (by omega)
    (by rw [hmask, hand, BitVec.toNat_ofNat]; have := mod_lt32 t hp hp32; omega)
    _ target post hpc1 hrun1 hal1 h23 h26 (by rw [hk1.1 28#5 (by decide), hx28]) ?_
  intro s2 hpc2 hrun2 hal2 hsp2 g23 g25 g26 g27 hk2
  rw [hmask, hand] at g25
  rw [finQ2, shr_ofNat t hp ht, ← hg, ← List.length_append, hsp1]
  refine hnext s2 cap1 ptr1 off1 J (by rw [List.length_append, hg]; exact hv1) h1 h2 hpc2 hrun2 hal2
      (hsp2.trans hsp1) g23 g25 g27 (by rw [g26, List.length_append, hg]) ?_
  refine ⟨fun r hr => ?_, trivial, hk2.2.2.trans hk1.2.2⟩
  simp only [KHL, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h <;> subst h <;>
    rw [hk2.1 _ (by decide), hk1.1 _ (by decide)]

set_option maxHeartbeats 16000000 in
/-- The last layer (0x22ab5c, L + 1 = d): no climb, the root stays. -/
theorem lxb26 (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (s : State) (L d hp t N off4 capJ : Nat) (l0 : BitVec 32)
    (c0 c1 ptr4 ptrJ mask : BitVec 64) (xsig root sigJ seed : List (BitVec 8))
    (hLd : d ≤ L + 1) (hL : L + 1 < 2 ^ 32) (hd : d < 2 ^ 32) (hp32 : hp < 32) (ht : t < 2 ^ 64)
    (hN : 1936 ≤ N) (hN64 : N < 2 ^ 64) (hroot : root.length = 16)
    (hg : xsig.length = 560 + 16 * hp) (hv : VJg (560 + 16 * hp) capJ sigJ.length)
    (hfit : off4 + 2 * (sigJ.length + (560 + 16 * hp)) ≤ 0x1000000)
    (hmask : mask = BitVec.ofNat 64 (2 ^ hp - 1))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ab5c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 L)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (560 + 16 * hp))
    (hx27 : s.readReg64 (.gpr 27#5) = ptr4)
    (hnext : ∀ (s' : State) (root' : List (BitVec 8)) (l' : BitVec 32) (capJ' : Nat)
      (ptrJ' : BitVec 64) (offB : Nat) (J : SepProp),
      root'.length = 16 → VJg (560 + 16 * hp) capJ' (sigJ ++ xsig).length → off4 ≤ offB →
      offB ≤ off4 + 1200 + 2 * (sigJ.length + (560 + 16 * hp)) →
      s'.pc = (if L + 1 = d then 0x22aeb4#64 else 0x22a794#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (L + 1) →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (t % 2 ^ hp) →
      s'.readReg64 (.gpr 27#5) = 1#64 →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (sigJ ++ xsig).length → KeepRegsV KHL s s' →
      SepWP Harness.Text.textProg target s'
        (TPost s.sp root' ptr4 xsig l' capJ' ptrJ' (sigJ ++ xsig) hp mask d t seed N offB J F) post) :
    SepWP Harness.Text.textProg target s
      (TPre s.sp l0 d t c0 c1 ptr4 xsig off4 root capJ ptrJ sigJ hp mask seed N F) post := by
  obtain ⟨q0, q1, hq⟩ := bytes_pair root hroot
  simp only [TPre, TPost] at hnext ⊢
  rw [hq, e344, sfN_split s.sp N 112 (by omega) hN64, xbP1]
  refine ltB s L d hL hd hLd q0 q1 c0 c1 _ target post hpc hrun hal hx23 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 h28 hk1
  rw [← hsp1, xbP2]
  refine lfin26 hdr hmc s1 capJ ptrJ sigJ xsig L d hp t off4 mask ptr4 q0 q1 q0 q1 hg hv hfit hL hd
    hp32 ht hmask _ target post hpc1 hrun1 hal1 (by rw [hk1.1 26#5 (by decide), hx26])
    (by rw [hk1.1 27#5 (by decide), hx27]) h28 ?_
  intro s2 cap2 ptr2 off2 J hv2 h1 h2 hpc2 hrun2 hal2 hsp2 g23 g25 g27 g26 hk2
  refine sepWP_of_pre_eq ?_ (hnext s2 root l0 cap2 ptr2 off2 J hroot hv2 h1 (by omega) hpc2 hrun2
    hal2 (hsp2.trans hsp1) g23 g25 g27 g26 ?_)
  · rw [hsp1, hq, hq, e344, e664, sfN_split s.sp N 112 (by omega) hN64, xbP3]
  · refine ⟨fun r hr => ?_, trivial, hk2.2.2.trans hk1.2.2⟩
    simp only [KHL, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h <;> subst h <;>
      rw [hk2.1 _ (by decide), hk1.1 _ (by decide)]

set_option maxHeartbeats 16000000 in
/-- A layer below the top (0x22ab5c, L + 1 < d): the next root by xmss_pk_from_sig. -/
theorem lxa26 (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (hxpk : subroutine_ok Harness.Text.textProg 0x22c650#64 Xpk16.xpk16Spec)
    (s : State) (L d hp t N off4 capJ : Nat) (l0 kp : BitVec 32)
    (c0 c1 ptr4 ptrJ mask : BitVec 64) (xsig root sigJ seed : List (BitVec 8))
    (hLd : L + 1 < d) (hL : L + 1 < 2 ^ 32) (hd : d < 2 ^ 32) (hp0 : 0 < hp) (hp32 : hp < 32)
    (ht : t < 2 ^ 64)
    (hN : 1936 ≤ N) (hN64 : N < 2 ^ 64) (hroot : root.length = 16) (hseed : seed.length = 16)
    (hg : xsig.length = 560 + 16 * hp) (hv : VJg (560 + 16 * hp) capJ sigJ.length)
    (hfit : off4 + 1200 + 2 * (sigJ.length + (560 + 16 * hp)) ≤ 0x1000000)
    (hmask : mask = BitVec.ofNat 64 (2 ^ hp - 1))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ab5c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 L)
    (hx25 : (s.readReg64 (.gpr 25#5)).truncate 32 = kp)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (560 + 16 * hp))
    (hx27 : s.readReg64 (.gpr 27#5) = ptr4)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 hp)
    (hnext : ∀ (s' : State) (capJ' : Nat) (ptrJ' : BitVec 64) (offB : Nat) (J : SepProp),
      VJg (560 + 16 * hp) capJ' (sigJ ++ xsig).length → off4 ≤ offB →
      offB ≤ off4 + 1200 + 2 * (sigJ.length + (560 + 16 * hp)) →
      s'.pc = (if L + 1 = d then 0x22aeb4#64 else 0x22a794#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (L + 1) →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (t % 2 ^ hp) →
      s'.readReg64 (.gpr 27#5) = 1#64 →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (sigJ ++ xsig).length → KeepRegsV KHL s s' →
      SepWP Harness.Text.textProg target s'
        (TPost s.sp (Xpk16.rootP seed (BitVec.ofNat 32 L) (BitVec.ofNat 64 t) kp xsig
          (WDig16.wdig root) hp) ptr4 xsig (BitVec.ofNat 32 L) capJ' ptrJ' (sigJ ++ xsig) hp mask
          d t seed N offB J F) post) :
    SepWP Harness.Text.textProg target s
      (TPre s.sp l0 d t c0 c1 ptr4 xsig off4 root capJ ptrJ sigJ hp mask seed N F) post := by
  simp only [TPre, TPost] at hnext ⊢
  rw [sfN_split s.sp N 1936 hN hN64]
  refine ltA s L d hp hL hd hLd (by omega) (BitVec.ofNat 64 t) l0 _ target post hpc hrun hal hx23
    hx29 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 hlr1 h0 h1 h2 h3 h4 h5 h6 h7 h28 hk1
  rw [xaP1, ← hsp1]
  refine SepWP.weaken_pre (sepConj_mono_left (cells656 _ _ _)) ?_
  refine Ht16.call_xpk16 hxpk s1 (s1.sp + 656#64) ptr4 (s1.sp + 336#64) (s1.sp + 280#64) xsig root
    seed (BitVec.ofNat 32 L) (BitVec.ofNat 64 t) kp hp off4 hseed hroot (by omega) (by omega) hp0
    (by omega) (by omega) _ 0x22abc0#64 target post hpc1 hrun1 hal1 hlr1 (by rw [h0, hsp1]) h1
    (by rw [h2, hx25]) (by rw [h3, hx27]) (by rw [h4, hx26, hg]) (by rw [h5, hsp1])
    (by rw [h6, hsp1]) h7 ?_
  intro sf hpcf hrunf half hspf hcs off ho1 ho2 ho3
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  refine lbr sf _ target post hpcf hrunf half ?_
  intro s2 hpc2 hrun2 hal2 hsp2 hfp2 hr2 hv2
  obtain ⟨r0, r1, hr⟩ := bytes_pair _ (Xpk16.rootP_length seed (BitVec.ofNat 32 L)
    (BitVec.ofNat 64 t) kp xsig (WDig16.wdig root) hp)
  obtain ⟨q0, q1, hq⟩ := bytes_pair root hroot
  rw [hr, hq, e664, e344, sfN_split s1.sp 1936 112 (by omega) (by omega), xaP2, ← hspf, ← hsp2]
  refine lfin26 hdr hmc s2 capJ ptrJ sigJ xsig L d hp t off mask ptr4 r0 r1 q0 q1 hg hv (by omega)
    hL hd hp32 ht hmask _ target post hpc2 hrun2 hal2
    (by rw [hr2, c26, hk1.1 26#5 (by decide), hx26]) (by rw [hr2, c27, hk1.1 27#5 (by decide), hx27])
    (by rw [hr2, c28, h28]) ?_
  intro s3 cap3 ptr3 off3 J hv3 g1 g2 hpc3 hrun3 hal3 hsp3 g23 g25 g27 g26 hk3
  refine sepWP_of_pre_eq ?_ (hnext s3 cap3 ptr3 off3
    (memRegion (0x244638#64 + BitVec.ofNat 64 off4) (off - off4) ∗ J) hv3 (by omega) (by omega)
    hpc3 hrun3 hal3 (by rw [hsp3, hsp2, hspf, hsp1]) g23 g25 g27 g26 ?_)
  · rw [hsp2, hspf, hsp1, hr, hr, e344, e664, sfN_split s.sp N 1936 hN hN64,
      sfN_split s.sp 1936 112 (by omega) (by omega), xaP3]
  · refine ⟨fun r hr' => ?_, trivial, hk3.2.2.trans (hv2.trans (cv.trans hk1.2.2))⟩
    simp only [KHL, List.mem_cons, List.not_mem_nil, or_false] at hr'
    rcases hr' with h | h | h | h | h <;> subst h <;> rw [hk3.1 _ (by decide), hr2]
    · rw [c19, hk1.1 _ (by decide)]
    · rw [c20, hk1.1 _ (by decide)]
    · rw [c21, hk1.1 _ (by decide)]
    · rw [c22, hk1.1 _ (by decide)]
    · rw [c24, hk1.1 _ (by decide)]

/-- The tail of either kind of layer. -/
theorem lxab26 (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (hxpk : subroutine_ok Harness.Text.textProg 0x22c650#64 Xpk16.xpk16Spec)
    (s : State) (L d hp t N off4 capJ : Nat) (l0 kp : BitVec 32)
    (c0 c1 ptr4 ptrJ mask : BitVec 64) (xsig root sigJ seed : List (BitVec 8))
    (hLd : L < d) (hd : d < 2 ^ 32) (hp0 : 0 < hp) (hp32 : hp < 32) (ht : t < 2 ^ 64)
    (hN : 1936 ≤ N) (hN64 : N < 2 ^ 64) (hroot : root.length = 16) (hseed : seed.length = 16)
    (hg : xsig.length = 560 + 16 * hp) (hv : VJg (560 + 16 * hp) capJ sigJ.length)
    (hfit : off4 + 1200 + 2 * (sigJ.length + (560 + 16 * hp)) ≤ 0x1000000)
    (hmask : mask = BitVec.ofNat 64 (2 ^ hp - 1))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ab5c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 L)
    (hx25 : (s.readReg64 (.gpr 25#5)).truncate 32 = kp)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (560 + 16 * hp))
    (hx27 : s.readReg64 (.gpr 27#5) = ptr4)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 hp)
    (hnext : ∀ (s' : State) (root' : List (BitVec 8)) (l' : BitVec 32) (capJ' : Nat)
      (ptrJ' : BitVec 64) (offB : Nat) (J : SepProp),
      root'.length = 16 →
      (L + 1 < d → root' = Xpk16.rootP seed (BitVec.ofNat 32 L) (BitVec.ofNat 64 t) kp xsig
          (WDig16.wdig root) hp) →
      VJg (560 + 16 * hp) capJ' (sigJ ++ xsig).length → off4 ≤ offB →
      offB ≤ off4 + 1200 + 2 * (sigJ.length + (560 + 16 * hp)) →
      s'.pc = (if L + 1 = d then 0x22aeb4#64 else 0x22a794#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (L + 1) →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (t % 2 ^ hp) →
      s'.readReg64 (.gpr 27#5) = 1#64 →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (sigJ ++ xsig).length → KeepRegsV KHL s s' →
      SepWP Harness.Text.textProg target s'
        (TPost s.sp root' ptr4 xsig l' capJ' ptrJ' (sigJ ++ xsig) hp mask d t seed N offB J F) post) :
    SepWP Harness.Text.textProg target s
      (TPre s.sp l0 d t c0 c1 ptr4 xsig off4 root capJ ptrJ sigJ hp mask seed N F) post := by
  by_cases h : L + 1 < d
  · exact lxa26 hdr hmc hxpk s L d hp t N off4 capJ l0 kp c0 c1 ptr4 ptrJ mask xsig root sigJ seed h
      (by omega) hd hp0 hp32 ht hN hN64 hroot hseed hg hv hfit hmask F target post hpc hrun hal
      hx23 hx25 hx26 hx27 hx29 (fun s' capJ' ptrJ' offB J => hnext s' _ _ capJ' ptrJ' offB J
        (Xpk16.rootP_length _ _ _ _ _ _ _) (fun _ => rfl))
  · exact lxb26 hdr hmc s L d hp t N off4 capJ l0 c0 c1 ptr4 ptrJ mask xsig root sigJ seed
      (by omega) (by omega) hd hp32 ht hN hN64 hroot hg hv (by omega) hmask F target post hpc
      hrun hal hx23 hx26 hx27 (fun s' root' l' capJ' ptrJ' offB J hr =>
        hnext s' root' l' capJ' ptrJ' offB J hr (fun h' => absurd h' h))

set_option maxHeartbeats 32000000 in
/-- One hypertree layer, 0x22a794 to the next layer's head (or 0x22aeb4 after the last). -/
theorem layer26 (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 Start16.start16Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x217d2c#64 WDig16.wdig16Spec)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x22c1d8#64 (Xmss16.xmss16Spec z))
    (hxpk : subroutine_ok Harness.Text.textProg 0x22c650#64 Xpk16.xpk16Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (L d hp t leaf N off capJ : Nat) (l0 : BitVec 32)
    (ptrJ mask z0 z1 z2 z3 z4 z5 w o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (root sigJ : List (BitVec 8))
    (hLd : L < d) (hd : d < 2 ^ 32) (hp0 : 0 < hp) (hp32 : hp < 32) (ht : t < 2 ^ 64)
    (hleaf : leaf < 2 ^ 32) (hN : 1936 ≤ N) (hNf : Xmss16.frameN hp ≤ N) (hN64 : N < 2 ^ 64)
    (hroot : root.length = 16) (hv : VJg (560 + 16 * hp) capJ sigJ.length)
    (hfit : off + 2500 + 6 * (560 + 16 * hp) + 2 * sigJ.length ≤ 0x1000000)
    (hmask : mask = BitVec.ofNat 64 (2 ^ hp - 1))
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a794#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = s.sp + 448#64)
    (hx20 : s.readReg64 (.gpr 20#5) = s.sp + 176#64)
    (hx21 : s.readReg64 (.gpr 21#5) = s.sp + 400#64)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 L)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 leaf)
    (hx27 : s.readReg64 (.gpr 27#5) = 1#64)
    (hnext : ∀ (s' : State) (root' : List (BitVec 8)) (l' : BitVec 32) (capJ' : Nat)
      (ptrJ' : BitVec 64) (offB : Nat) (J : SepProp) (y0 y1 y2 y3 y4 y5 w' q0 : BitVec 64)
      (q1 q2 q3 q4 q5 : BitVec 32),
      root'.length = 16 →
      (L + 1 < d → root' = Xpk16.rootP seed (BitVec.ofNat 32 L) (BitVec.ofNat 64 t)
        (BitVec.ofNat 32 leaf)
        (Sig16.xsigB seed sk (BitVec.ofNat 32 L) (BitVec.ofNat 64 t) leaf hp root)
        (WDig16.wdig root) hp) →
      VJg (560 + 16 * hp) capJ'
        (sigJ ++ Sig16.xsigB seed sk (BitVec.ofNat 32 L) (BitVec.ofNat 64 t) leaf hp root).length →
      off ≤ offB → offB ≤ off + 2500 + 6 * (560 + 16 * hp) + 2 * sigJ.length →
      s'.pc = (if L + 1 = d then 0x22aeb4#64 else 0x22a794#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (L + 1) →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (t % 2 ^ hp) →
      s'.readReg64 (.gpr 27#5) = 1#64 →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (sigJ ++ Sig16.xsigB seed sk (BitVec.ofNat 32 L) (BitVec.ofNat 64 t) leaf hp root).length → KeepRegsV KHL s s' →
      SepWP Harness.Text.textProg target s'
        (LInv s.sp d (t >>> hp) root'
          (sigJ ++ Sig16.xsigB seed sk (BitVec.ofNat 32 L) (BitVec.ofNat 64 t) leaf hp root)
          seed sk capJ' ptrJ' hp mask offB N l' y0 y1 y2 y3 y4 y5 w' q0 q1 q2 q3 q4 q5 (J ∗ F))
        post) :
    SepWP Harness.Text.textProg target s
      (LInv s.sp d t root sigJ seed sk capJ ptrJ hp mask off N l0 z0 z1 z2 z3 z4 z5 w o0 o1 o2 o3
        o4 o5 F) post := by
  have hwl : (WDig16.wdig root).length = 35 := Xpk16.wdig_length root hroot
  have hwsl : (Sig16.wsigB seed sk (BitVec.ofNat 32 L) (BitVec.ofNat 64 t) (BitVec.ofNat 32 leaf)
      (WDig16.wdig root)).length = 560 := Sig16.wsigB_length _ _ _ _ _ _
  have hws : wsigF seed sk L leaf (BitVec.ofNat 64 t) (WDig16.wdig root) 0 35 =
      Sig16.wsigB seed sk (BitVec.ofNat 32 L) (BitVec.ofNat 64 t) (BitVec.ofNat 32 leaf)
        (WDig16.wdig root) :=
    wsigF_eq seed sk L leaf _ _ (by omega) (fun j h => by
      have := Xpk16.wdig_lt root j h; omega)
  simp only [LInv] at hnext ⊢
  -- the layer head
  rw [sfN_split s.sp N 224 (by omega) hN64, acA]
  refine lhead hwd s root hroot off (by omega) z0 z1 z2 z3 z4 z5 _ target post hpc hrun hal hx27 ?_
  intro s1 capF pOff off1 g1 g2 g3 g4 hpc1 hrun1 hal1 hsp1 h27a h28a k1
  rw [sfN_split' s.sp N 224 (by omega) hN64, sfN_split s.sp N 512 (by omega) hN64, acB, ← e384,
    ← (vmo_empty (s.sp + 376#64) off1 g3).2, ← hsp1]
  -- the WOTS+ chains
  refine wloop hdr hmc h16 seed sk hseed hsk L leaf 35 (by decide) (BitVec.ofNat 64 t)
    (BitVec.ofNat 64 hp) (0x244638#64 + BitVec.ofNat 64 pOff) (WDig16.wdig root) (by omega) _
    target post 34 0 s1 1#64 off1 0 off1 [] w o0 o1 o2 o3 o4 o5 (vmo_empty (s1.sp + 376#64) off1 g3).1
    (by simp only [List.length_nil]; omega) rfl hpc1 hrun1 hal1
    (by rw [k1.1 19#5 (by decide), hx19, hsp1]) (by rw [k1.1 20#5 (by decide), hx20, hsp1])
    (by rw [k1.1 21#5 (by decide), hx21, hsp1]) (by rw [k1.1 23#5 (by decide), hx23])
    (by rw [k1.1 25#5 (by decide), hx25]) (by rw [h27a]; rfl) (by rw [h28a]) ?_
  intro s2 cap2 ptr2 off2 w2 q0 q1 q2 q3 q4 q5 hv2 hpc2 hrun2 hal2 hsp2 h27b h28b h29b k2
  rw [List.nil_append, hws]
  unfold WInv
  rw [vmo_cells, e384, m448_split, acC1]
  refine sepWP_m656 s1.sp _ fun a b c => ?_
  rw [acC2, ← hsp2]
  -- the copy of the WOTS+ signature Vec
  refine lmid s2 (BitVec.ofNat 64 cap2) ptr2 _ a b c hp hp0 (by omega) _ target post hpc2 hrun2
    hal2 h29b ?_
  intro s3 hpc3 hrun3 hal3 hsp3 h26c h28c k3
  rw [acC3, sfN_split' s2.sp N 512 (by omega) hN64, ← e664,
    ← vmo_cells (s2.sp + 656#64) off1 cap2 ptr2 off2, ← hsp3]
  -- the authentication path
  refine xloop hdr hmc hxn seed sk hseed hsk L leaf hp N (by omega) hleaf hp32 hNf hN64
    (BitVec.ofNat 64 t) _ target post (hp - 1) 0 s3 ptr2 off1 cap2 off2 _ (by rw [hwsl]; exact hv2)
    (by obtain ⟨_, _, _, _, _, _, _, _⟩ := hv2; rw [hwsl]; omega) (by omega) hpc3 hrun3 hal3
    (by rw [k3.1 23#5 (by decide), k2.1 23#5 (by decide), k1.1 23#5 (by decide), hx23])
    (by rw [k3.1 25#5 (by decide), k2.1 25#5 (by decide), k1.1 25#5 (by decide), hx25])
    h26c (by rw [h28c]) (by rw [k3.1 29#5 (by decide), h29b]) ?_
  intro s4 cap4 ptr4 off4 hv4 hpc4 hrun4 hal4 hsp4 h26d h27d h29d k4
  rw [Nat.sub_add_cancel hp0] at hv4 h26d ⊢
  rw [xauthF_eq, xs_eq, vmo_cells, vr_def, e664, acD, ← hsp4]
  -- the tail
  obtain ⟨_, _, _, v4a, v4b, v4c, _, _⟩ := hv4
  obtain ⟨_, _, _, _, v2b, _, _, _⟩ := hv2
  rw [hwsl] at v4a
  refine lxab26 hdr hmc hxpk s4 L d hp t N off4 capJ l0 (BitVec.ofNat 32 leaf)
    (BitVec.ofNat 64 cap4) ptr4 ptr4 ptrJ mask _ root sigJ seed hLd hd hp0 hp32 ht hN hN64 hroot
    hseed (xsigB_length _ _ _ _ _ _ _) hv (by omega) hmask _ target post hpc4 hrun4 hal4
    (by rw [k4.1 23#5 (by decide), k3.1 23#5 (by decide), k2.1 23#5 (by decide),
      k1.1 23#5 (by decide), hx23])
    (by rw [k4.1 25#5 (by decide), k3.1 25#5 (by decide), k2.1 25#5 (by decide),
      k1.1 25#5 (by decide), hx25, tr64_32])
    (by rw [h26d, hwsl]) h27d h29d ?_
  intro s5 root' l' capJ' ptrJ' offB J hr' hrp hvj ho1 ho2 hpc5 hrun5 hal5 hsp5 h23e h25e h27e h26e k5
  unfold TPost
  rw [acE1]
  refine SepWP.weaken_pre (sepConj_mono (back656 _ root' hr' _)
    (sepConj_mono (m448_back _)
      (sepConj_mono_left (back352 _ _ _ _)))) ?_
  rw [acE2, hsp4, hsp3, hsp2, hsp1]
  exact hnext s5 root' l' capJ' ptrJ' offB _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr' hrp hvj (by omega)
    (by omega) hpc5 hrun5 hal5 (by rw [hsp5, hsp4, hsp3, hsp2, hsp1]) h23e h25e h27e h26e
    (KeepRegsV.trans (KeepRegsV.mono (by decide) k1) (KeepRegsV.trans
      (KeepRegsV.mono (by decide) k2) (KeepRegsV.trans (KeepRegsV.mono (by decide) k3)
        (KeepRegsV.trans (KeepRegsV.mono (by decide) k4) k5))))

/-- The hypertree loop from layer L with k + 1 layers left (0x22a794 to 0x22aeb4): the
signature Vec gains the layers' XMSS signatures as Sig16.htStepS folds them. -/
theorem htLoop26 (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 Start16.start16Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x217d2c#64 WDig16.wdig16Spec)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x22c1d8#64 (Xmss16.xmss16Spec z))
    (hxpk : subroutine_ok Harness.Text.textProg 0x22c650#64 Xpk16.xpk16Spec)
    (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (d hp N M W : Nat) (mask : BitVec 64) (hd : d < 2 ^ 32) (hp0 : 0 < hp) (hp32 : hp < 32)
    (hN : 1936 ≤ N) (hNf : Xmss16.frameN hp ≤ N) (hN64 : N < 2 ^ 64)
    (hmask : mask = BitVec.ofNat 64 (2 ^ hp - 1))
    (hW : 2500 + 6 * (560 + 16 * hp) + 2 * M ≤ W)
    (target : BitVec 64) (post : State → SepProp → Prop) :
    ∀ (k L : Nat) (s : State) (root sigJ : List (BitVec 8)) (t leaf off capJ : Nat)
      (l0 : BitVec 32) (ptrJ z0 z1 z2 z3 z4 z5 w o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
      (F : SepProp),
    L + (k + 1) = d → t < 2 ^ 64 → leaf < 2 ^ 32 → root.length = 16 →
    VJg (560 + 16 * hp) capJ sigJ.length →
    sigJ.length + (k + 1) * (560 + 16 * hp) ≤ M → off + (k + 1) * W ≤ 0x1000000 →
    s.pc = 0x22a794#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 19#5) = s.sp + 448#64 →
    s.readReg64 (.gpr 20#5) = s.sp + 176#64 →
    s.readReg64 (.gpr 21#5) = s.sp + 400#64 →
    s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 L →
    s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 leaf →
    s.readReg64 (.gpr 27#5) = 1#64 →
    (∀ (s' : State) (root' : List (BitVec 8)) (l' : BitVec 32) (capJ' : Nat)
      (ptrJ' : BitVec 64) (offB : Nat) (J : SepProp) (y0 y1 y2 y3 y4 y5 w' q0 : BitVec 64)
      (q1 q2 q3 q4 q5 : BitVec 32),
      VJg (560 + 16 * hp) capJ'
        ((List.range' L (k + 1)).foldl (Sig16.htStepS seed sk hp) (sigJ, root, t, leaf)).1.length →
      off ≤ offB → offB ≤ off + (k + 1) * W →
      s'.pc = 0x22aeb4#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 d → s'.readReg64 (.gpr 27#5) = 1#64 →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64
        ((List.range' L (k + 1)).foldl (Sig16.htStepS seed sk hp) (sigJ, root, t, leaf)).1.length →
      KeepRegsV KHL s s' →
      SepWP Harness.Text.textProg target s'
        (LInv s.sp d
          ((List.range' L (k + 1)).foldl (Sig16.htStepS seed sk hp) (sigJ, root, t, leaf)).2.2.1
          root'
          ((List.range' L (k + 1)).foldl (Sig16.htStepS seed sk hp) (sigJ, root, t, leaf)).1
          seed sk capJ' ptrJ' hp mask offB N l' y0 y1 y2 y3 y4 y5 w' q0 q1 q2 q3 q4 q5 (J ∗ F))
        post) →
    SepWP Harness.Text.textProg target s
      (LInv s.sp d t root sigJ seed sk capJ ptrJ hp mask off N l0 z0 z1 z2 z3 z4 z5 w o0 o1 o2 o3
        o4 o5 F) post := by
  intro k
  induction k with
  | zero =>
    intro L s root sigJ t leaf off capJ l0 ptrJ z0 z1 z2 z3 z4 z5 w o0 o1 o2 o3 o4 o5 F hk ht
      hleaf hroot hv hM hfit hpc hrun hal hx19 hx20 hx21 hx23 hx25 hx27 hfin
    rw [List.range'_succ, List.foldl_cons, htStepS_mk, List.range'_zero, List.foldl_nil] at hfin
    rw [Nat.zero_add, Nat.one_mul] at hM hfit
    refine layer26 hdr hmc h16 hwd hxn hxpk s seed sk hseed hsk L d hp t leaf N off capJ l0 ptrJ
      mask z0 z1 z2 z3 z4 z5 w o0 o1 o2 o3 o4 o5 root sigJ (by omega) hd hp0 hp32 ht hleaf hN hNf
      hN64 hroot hv (by omega) hmask F target post hpc hrun hal hx19 hx20 hx21 hx23 hx25 hx27 ?_
    intro s' root' l' capJ' ptrJ' offB J y0 y1 y2 y3 y4 y5 w' q0 q1 q2 q3 q4 q5 _ _ hvj ho1 ho2
      hpc' hrun' hal' hsp' h23 _ h27 h26 kk
    rw [if_pos (by omega)] at hpc'
    exact hfin s' root' l' capJ' ptrJ' offB J y0 y1 y2 y3 y4 y5 w' q0 q1 q2 q3 q4 q5 hvj ho1
      (by rw [Nat.zero_add, Nat.one_mul]; omega) hpc' hrun' hal' hsp'
      (by rw [h23, show L + 1 = d by omega]) h27 h26 kk
  | succ k ih =>
    intro L s root sigJ t leaf off capJ l0 ptrJ z0 z1 z2 z3 z4 z5 w o0 o1 o2 o3 o4 o5 F hk ht
      hleaf hroot hv hM hfit hpc hrun hal hx19 hx20 hx21 hx23 hx25 hx27 hfin
    rw [List.range'_succ, List.foldl_cons, htStepS_mk] at hfin
    rw [Nat.succ_mul] at hM hfit
    refine layer26 hdr hmc h16 hwd hxn hxpk s seed sk hseed hsk L d hp t leaf N off capJ l0 ptrJ
      mask z0 z1 z2 z3 z4 z5 w o0 o1 o2 o3 o4 o5 root sigJ (by omega) hd hp0 hp32 ht hleaf hN hNf
      hN64 hroot hv (by omega) hmask F target post hpc hrun hal hx19 hx20 hx21 hx23 hx25 hx27 ?_
    intro s' root' l' capJ' ptrJ' offB J y0 y1 y2 y3 y4 y5 w' q0 q1 q2 q3 q4 q5 hr' hrp hvj ho1 ho2
      hpc' hrun' hal' hsp' h23 h25 h27 _ kk
    rw [if_neg (by omega)] at hpc'
    have hre := hrp (by omega)
    subst hre
    rw [← hsp']
    refine ih (L + 1) s' _ _ (t >>> hp) (t % 2 ^ hp) offB capJ' l' ptrJ' y0 y1 y2 y3 y4 y5 w' q0
      q1 q2 q3 q4 q5 (J ∗ F) (by omega) (Nat.lt_of_le_of_lt (Nat.shiftRight_le _ _) ht)
      (Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
        (Nat.pow_le_pow_right (by decide) (by omega))) hr' hvj
      (by rw [List.length_append, xsigB_length]; omega) (by omega) hpc' hrun' hal'
      (by rw [kk.1 19#5 (by decide), hx19, hsp']) (by rw [kk.1 20#5 (by decide), hx20, hsp'])
      (by rw [kk.1 21#5 (by decide), hx21, hsp']) h23 h25 h27 ?_
    intro s2 root2 l2 capJ2 ptrJ2 offB2 J2 v0 v1 v2 v3 v4 v5 w2 p0 p1 p2 p3 p4 p5 hvj2 hb1 hb2
      hpc2 hrun2 hal2 hsp2 h23b h27b h26b kk2
    refine sepWP_of_pre_eq ?_ (hfin s2 root2 l2 capJ2 ptrJ2 offB2 (J2 ∗ J) v0 v1 v2 v3 v4 v5 w2 p0
      p1 p2 p3 p4 p5 hvj2 (by omega) (by rw [Nat.succ_mul (k + 1)]; omega) hpc2 hrun2 hal2 (hsp2.trans hsp') h23b h27b h26b
      (kk.trans kk2))
    rw [hsp', sepConj_assoc]


/-! ## The hypertree loop and the tail: 0x22a794 to ret -/

theorem htLen (seed sk : List (BitVec 8)) (hp : Nat) : ∀ (n L : Nat) (sig root : List (BitVec 8))
    (t leaf : Nat),
    ((List.range' L n).foldl (Sig16.htStepS seed sk hp) (sig, root, t, leaf)).1.length =
      sig.length + n * (560 + 16 * hp) := by
  intro n
  induction n with
  | zero => intro L sig root t leaf; simp
  | succ n ih =>
    intro L sig root t leaf
    rw [List.range'_succ, List.foldl_cons, htStepS_mk, ih, List.length_append, xsigB_length,
      Nat.add_mul, Nat.one_mul]
    omega

theorem acH1 (x0 x24 x32 x48 x56 x64 x72 tg x152 x160 x168 sk seed vj x328 root m352 x376 x384
    x392 m400 cells m448 m656 T T2 TT rc heap sf J r208 fpfs x40 sv o0 o1 o2 F : SepProp) :
    (x0 ∗ x24 ∗ x32 ∗ x48 ∗ x56 ∗ x64 ∗ x72 ∗ tg ∗ x152 ∗ x160 ∗ x168 ∗ sk ∗ seed ∗ vj ∗ x328 ∗
      root ∗ m352 ∗ x376 ∗ x384 ∗ x392 ∗ m400 ∗ cells ∗ m448 ∗ m656 ∗ T ∗ T2 ∗ TT ∗ rc ∗ heap ∗
      sf ∗ (J ∗ (r208 ∗ fpfs ∗ x40 ∗ sv ∗ o0 ∗ o1 ∗ o2 ∗ F))) =
    (m656 ∗ (vj ∗ x328 ∗ r208 ∗ heap ∗ fpfs ∗ x40 ∗ sv ∗ o0 ∗ o1 ∗ o2 ∗ sf ∗
      (x0 ∗ x24 ∗ x32 ∗ x48 ∗ x56 ∗ x64 ∗ x72 ∗ tg ∗ x152 ∗ x160 ∗ x168 ∗ sk ∗ seed ∗ root ∗
        m352 ∗ x376 ∗ x384 ∗ x392 ∗ m400 ∗ cells ∗ m448 ∗ T ∗ T2 ∗ TT ∗ rc ∗ J ∗ F))) := by
  ac_rfl

theorem acH2 (c656 c664 c672 m680 vj x328 r208 heap fpfs x40 sv o0 o1 o2 sfa sfb Q : SepProp) :
    (c656 ∗ c664 ∗ c672 ∗ m680 ∗ (vj ∗ x328 ∗ r208 ∗ heap ∗ fpfs ∗ x40 ∗ sv ∗ o0 ∗ o1 ∗ o2 ∗
      (sfa ∗ sfb) ∗ Q)) =
    (vj ∗ x328 ∗ r208 ∗ c656 ∗ c664 ∗ c672 ∗ heap ∗ fpfs ∗ x40 ∗ sv ∗ o0 ∗ o1 ∗ o2 ∗ sfa ∗
      (m680 ∗ sfb ∗ Q)) := by
  ac_rfl

set_option maxHeartbeats 32000000 in
/-- 0x22a794 to ret: the d hypertree layers (Sig16.htStepS folded over the layers from an
empty signature Vec), then the tail that assembles R ‖ SIG_FORS ‖ SIG_HT. -/
theorem sign16_htt (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 Start16.start16Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x217d2c#64 WDig16.wdig16Spec)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x22c1d8#64 (Xmss16.xmss16Spec z))
    (hxpk : subroutine_ok Harness.Text.textProg 0x22c650#64 Xpk16.xpk16Spec)
    (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (k hp N W : Nat) (mask : BitVec 64) (hd : k + 1 < 2 ^ 32) (hp0 : 0 < hp) (hp32 : hp < 32)
    (hN : 1936 ≤ N) (hNf : Xmss16.frameN hp ≤ N) (hN64 : N < 2 ^ 64)
    (hmask : mask = BitVec.ofNat 64 (2 ^ hp - 1))
    (hW : 2500 + 6 * (560 + 16 * hp) + 2 * ((k + 1) * (560 + 16 * hp)) ≤ W)
    (hlen : (k + 1) * (560 + 16 * hp) < 2 ^ 23)
    (s : State) (root : List (BitVec 8)) (t leaf off capJ : Nat) (l0 : BitVec 32)
    (ptrJ z0 z1 z2 z3 z4 z5 w o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (R fs : List (BitVec 8)) (hR : R.length = 16) (hfs : 16 ≤ fs.length)
    (hfs' : fs.length < 2 ^ 23) (fp outp q0 q1 q2 : BitVec 64)
    (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (ht : t < 2 ^ 64) (hleaf : leaf < 2 ^ 32) (hroot : root.length = 16)
    (hv : VJg (560 + 16 * hp) capJ 0)
    (hoff : off + (k + 1) * W + 3 * fs.length + (k + 1) * (560 + 16 * hp) + 72 ≤ 0x1000000)
    (hpc : s.pc = 0x22a794#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = s.sp + 448#64)
    (hx20 : s.readReg64 (.gpr 20#5) = s.sp + 176#64)
    (hx21 : s.readReg64 (.gpr 21#5) = s.sp + 400#64)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 fs.length)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 0)
    (hx24 : s.readReg64 (.gpr 24#5) = fp)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 leaf)
    (hx27 : s.readReg64 (.gpr 27#5) = 1#64)
    (hfin : ∀ (capJ' : Nat) (ptrJ' : BitVec 64) (offB : Nat) (Rest : SepProp) (s' : State),
      off ≤ offB → offB ≤ off + (k + 1) * W →
      s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 960#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Xmss16.Saved (s.sp + 960#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
        ((s.sp + 656#64) ↦₆₄ BitVec.ofNat 64 (rnc1 (R ++ fs).length
          ((List.range' 0 (k + 1)).foldl (Sig16.htStepS seed sk hp) ([], root, t, leaf)).1.length
          (R ++ fs).length)) ∗
        ((s.sp + 664#64) ↦₆₄ newPtr1 (offB + 32 + fs.length)) ∗
        (outp ↦₆₄ BitVec.ofNat 64 (rnc1 (R ++ fs).length
          ((List.range' 0 (k + 1)).foldl (Sig16.htStepS seed sk hp) ([], root, t, leaf)).1.length
          (R ++ fs).length)) ∗
        ((outp + 8#64) ↦₆₄ newPtr1 (offB + 32 + fs.length)) ∗
        ((outp + 16#64) ↦₆₄ BitVec.ofNat 64 ((R ++ fs).length +
          ((List.range' 0 (k + 1)).foldl (Sig16.htStepS seed sk hp) ([], root, t, leaf)).1.length)) ∗
        ((newPtr1 (offB + 32 + fs.length) ↦ₛ ((R ++ fs) ++
           ((List.range' 0 (k + 1)).foldl (Sig16.htStepS seed sk hp) ([], root, t, leaf)).1)) ∗
         memRegion (newPtr1 (offB + 32 + fs.length) +
             BitVec.ofNat 64 ((R ++ fs).length +
               ((List.range' 0 (k + 1)).foldl (Sig16.htStepS seed sk hp)
                 ([], root, t, leaf)).1.length))
           (rnc1 (R ++ fs).length
              ((List.range' 0 (k + 1)).foldl (Sig16.htStepS seed sk hp) ([], root, t, leaf)).1.length
              (R ++ fs).length -
            ((R ++ fs).length +
              ((List.range' 0 (k + 1)).foldl (Sig16.htStepS seed sk hp)
                ([], root, t, leaf)).1.length)) ∗
         HeapAt (offB + 32 + fs.length + rnc1 (R ++ fs).length
           ((List.range' 0 (k + 1)).foldl (Sig16.htStepS seed sk hp) ([], root, t, leaf)).1.length
           (R ++ fs).length) ∗
         (fp ↦ₛ fs) ∗ ((s.sp + 208#64) ↦ₛ R) ∗
         VJ (s.sp + 312#64) capJ' ptrJ'
           ((List.range' 0 (k + 1)).foldl (Sig16.htStepS seed sk hp) ([], root, t, leaf)).1 ∗
         ((s.sp + 328#64) ↦₆₄ BitVec.ofNat 64
           ((List.range' 0 (k + 1)).foldl (Sig16.htStepS seed sk hp) ([], root, t, leaf)).1.length) ∗
         ((s.sp + 40#64) ↦₆₄ outp) ∗ stackFrameAt s.sp 112 ∗
         (((s.sp + 672#64) ↦₆₄ BitVec.ofNat 64 (R ++ fs).length) ∗
          (newPtr1 (offB + 16) ↦ₛ (R ++ fs)) ∗ (newPtr1 offB ↦ₛ R) ∗ Rest)))) :
    SepWP Harness.Text.textProg x30 s
      (LInv s.sp (k + 1) t root [] seed sk capJ ptrJ hp mask off N l0 z0 z1 z2 z3 z4 z5 w o0 o1
        o2 o3 o4 o5
        (((s.sp + 208#64) ↦ₛ R) ∗ (fp ↦ₛ fs) ∗ ((s.sp + 40#64) ↦₆₄ outp) ∗
         Xmss16.Saved (s.sp + 960#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
         (outp ↦₆₄ q0) ∗ ((outp + 8#64) ↦₆₄ q1) ∗ ((outp + 16#64) ↦₆₄ q2) ∗ F)) post := by
  have hHS := htLen seed sk hp (k + 1) 0 [] root t leaf
  rw [List.length_nil, Nat.zero_add] at hHS
  refine htLoop26 hdr hmc h16 hwd hxn hxpk seed sk hseed hsk (k + 1) hp N
    ((k + 1) * (560 + 16 * hp)) W mask hd hp0 hp32 hN hNf hN64 hmask hW x30 post k 0 s root []
    t leaf off capJ l0 ptrJ z0 z1 z2 z3 z4 z5 w o0 o1 o2 o3 o4 o5 _ (by omega) ht hleaf hroot hv
    (by rw [List.length_nil]; omega) (by omega) hpc hrun hal hx19 hx20 hx21 hx23 hx25 hx27 ?_
  intro s' root' l' capJ' ptrJ' offB J y0 y1 y2 y3 y4 y5 w' p0 p1 p2 p3 p4 p5 hvj ho1 ho2 hpc'
    hrun' hal' hsp' h23 h27 h26 kk
  simp only [LInv]
  rw [acH1]
  refine sepWP_m656 s.sp _ fun a b c => ?_
  rw [sfN_split s.sp N 112 (by omega) hN64, acH2]
  refine sepWP_of_pre_eq (by rw [hsp']) (sign16_tail hdr hmc s' R fs
    ((List.range' 0 (k + 1)).foldl (Sig16.htStepS seed sk hp) ([], root, t, leaf)).1 hR hfs hfs'
    (by rw [hHS]; exact Nat.mul_pos (Nat.succ_pos k) (by omega)) (by rw [hHS]; exact hlen)
    capJ' ptrJ' fp outp a b c q0 q1 q2 _ offB (by rw [hHS]; omega)
    x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 _ post hpc' hrun' hal'
    (by rw [kk.1 22#5 (by decide), hx22]) (by rw [kk.1 24#5 (by decide), hx24]) h26 ?_)
  · intro sf g1 g2 g3 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29 gv
    rw [hsp'] at g3 ⊢
    exact hfin capJ' ptrJ' offB _ sf ho1 ho2 g1 g2 g3 g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29
      (gv.trans kk.2.2)


/-! ## From the hypertree public key copy (0x22a4ec) to ret -/

/-- What hpk keeps, with x29. -/
abbrev KH29 : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 64000000 in
theorem hpk29 (s : State) (P : BitVec 64) (n m h d hp a k : Nat) (z0 z1 z2 z3 z4 : BitVec 64)
    (o : BitVec 32) (pk : List (BitVec 8)) (hpk : pk.length = 16) (hd0 : 0 < d) (hd : d < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a4ec#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = s.sp + 296#64)
    (hnext : ∀ s' : State, s'.pc = 0x22a770#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 25#5) = 1#64 → s'.readReg64 (.gpr 26#5) = 0#64 →
      KeepRegsV KH29 s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 296#64) ↦ₛ pk) ∗ ((s.sp + 312#64) ↦₆₄ 0#64) ∗ ((s.sp + 320#64) ↦₆₄ 1#64) ∗
         ((s.sp + 328#64) ↦₆₄ 0#64) ∗ ((s.sp + 336#64) ↦ₛ pk) ∗ ((s.sp + 56#64) ↦₆₄ P) ∗
         Vfy16.Prm P n m h d hp a k ∗ ((s.sp + 48#64) ↦₃₂ BitVec.ofNat 32 d) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 296#64) ↦ₛ pk) ∗
       ((s.sp + 312#64) ↦₆₄ z0) ∗ ((s.sp + 320#64) ↦₆₄ z1) ∗ ((s.sp + 328#64) ↦₆₄ z2) ∗
       ((s.sp + 336#64) ↦₆₄ z3) ∗ ((s.sp + 344#64) ↦₆₄ z4) ∗ ((s.sp + 56#64) ↦₆₄ P) ∗
       Vfy16.Prm P n m h d hp a k ∗ ((s.sp + 48#64) ↦₃₂ o) ∗ F) post := by
  have hcode := sign16_hasCode
  match pk, hpk with
  | [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15], _ =>
  simp only [Vfy16.Prm] at hnext ⊢
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd] at hnext ⊢
  wp_sym_steps 44
  have hz : ¬(BitVec.zeroExtend 64 (BitVec.ofNat 32 d) == 0#64) = true := by
    simp only [beq_iff_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.zeroExtend_eq_setWidth,
      BitVec.toNat_ofNat]; omega
  simp only [hz]
  have e := Xpk16.pair_bytes (s.sp + 336#64) b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15
  simp only [Xpk16.pk8, pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd] at e
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ⟨fun r hr => ?_, trivial, ?_⟩)
  · rw [← e]; simp only [sepConj_assoc]
  · simp only [KH29, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

theorem acS1 (pk296 c312 c320 c328 pk336 x56 prm x48 x24 x32 X : SepProp) :
    (pk296 ∗ c312 ∗ c320 ∗ c328 ∗ pk336 ∗ x56 ∗ prm ∗ x48 ∗ x24 ∗ x32 ∗ X) =
    (x24 ∗ x32 ∗ (pk296 ∗ c312 ∗ c320 ∗ c328 ∗ pk336 ∗ x56 ∗ prm ∗ x48 ∗ X)) := by
  ac_rfl

theorem acS2 (x0 x24 x32 x48 x56 x64 x72 tg x152 x160 x168 sk seed c312 c320 x328 root m352 x376
    x384 x392 m400 cells m448 m656 T T2 TT rc heap sf r1 r2 r3 r4 r5 r6 r7 pk296 prm G : SepProp) :
    (x0 ∗ x24 ∗ x32 ∗ x48 ∗ x56 ∗ x64 ∗ x72 ∗ tg ∗ x152 ∗ x160 ∗ x168 ∗ sk ∗ seed ∗ (c312 ∗ c320) ∗
      x328 ∗ root ∗ m352 ∗ x376 ∗ x384 ∗ x392 ∗ m400 ∗ cells ∗ m448 ∗ m656 ∗ T ∗ T2 ∗ TT ∗ rc ∗
      heap ∗ sf ∗ (r1 ∗ r2 ∗ r3 ∗ r4 ∗ r5 ∗ r6 ∗ r7 ∗ (pk296 ∗ prm ∗ G))) =
    (x24 ∗ x32 ∗ (pk296 ∗ c312 ∗ c320 ∗ x328 ∗ root ∗ x56 ∗ prm ∗ x48 ∗ x0 ∗ x64 ∗ x72 ∗ tg ∗
      x152 ∗ x160 ∗ x168 ∗ sk ∗ seed ∗ m352 ∗ x376 ∗ x384 ∗ x392 ∗ m400 ∗ cells ∗ m448 ∗ m656 ∗
      T ∗ T2 ∗ TT ∗ rc ∗ heap ∗ sf ∗ r1 ∗ r2 ∗ r3 ∗ r4 ∗ r5 ∗ r6 ∗ r7 ∗ G)) := by
  ac_rfl

theorem and3f (hp : Nat) (hp32 : hp < 32) : BitVec.ofNat 64 hp &&& 0x3f#64 = BitVec.ofNat 64 hp := by
  have h := and_mask hp 6 (by omega) (by omega)
  rw [Nat.mod_eq_of_lt (by omega : hp < 2 ^ 6)] at h
  exact h

set_option maxHeartbeats 32000000 in
/-- 0x22a4ec to ret: the FORS public key copied to the hypertree root slot and an empty
hypertree signature Vec, the loop setup, the d layers and the tail. -/
theorem sign16_4ec (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 Start16.start16Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x217d2c#64 WDig16.wdig16Spec)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x22c1d8#64 (Xmss16.xmss16Spec z))
    (hxpk : subroutine_ok Harness.Text.textProg 0x22c650#64 Xpk16.xpk16Spec)
    (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (k hp N W : Nat) (mask : BitVec 64) (hd : k + 1 < 2 ^ 32) (hp0 : 0 < hp) (hp32 : hp < 32)
    (hN : 1936 ≤ N) (hNf : Xmss16.frameN hp ≤ N) (hN64 : N < 2 ^ 64)
    (hmask : mask = BitVec.ofNat 64 (2 ^ hp - 1))
    (hW : 2500 + 6 * (560 + 16 * hp) + 2 * ((k + 1) * (560 + 16 * hp)) ≤ W)
    (hlen : (k + 1) * (560 + 16 * hp) < 2 ^ 23)
    (s : State) (P : BitVec 64) (n m h a kk : Nat) (pk : List (BitVec 8)) (hpk : pk.length = 16)
    (t leaf off : Nat) (l0 o : BitVec 32)
    (c0 c1 c2 c3 c4 u0 u1 z0 z1 z2 z3 z4 w o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (R fs : List (BitVec 8)) (hR : R.length = 16) (hfs : 16 ≤ fs.length)
    (hfs' : fs.length < 2 ^ 23) (fp outp q0 q1 q2 : BitVec 64)
    (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (ht : t < 2 ^ 64) (hleaf : leaf < 2 ^ 32)
    (hoff : off + (k + 1) * W + 3 * fs.length + (k + 1) * (560 + 16 * hp) + 72 ≤ 0x1000000)
    (hpc : s.pc = 0x22a4ec#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = s.sp + 296#64)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 leaf)
    (hx21 : s.readReg64 (.gpr 21#5) = ~~~mask)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 fs.length)
    (hx24 : s.readReg64 (.gpr 24#5) = fp)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 hp)
    (hfin : ∀ (capJ' : Nat) (ptrJ' : BitVec 64) (offB : Nat) (Rest : SepProp) (s' : State),
      off ≤ offB → offB ≤ off + (k + 1) * W →
      s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 960#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Xmss16.Saved (s.sp + 960#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
        ((s.sp + 656#64) ↦₆₄ BitVec.ofNat 64 (rnc1 (R ++ fs).length
          ((List.range' 0 (k + 1)).foldl (Sig16.htStepS seed sk hp) ([], pk, t, leaf)).1.length
          (R ++ fs).length)) ∗
        ((s.sp + 664#64) ↦₆₄ newPtr1 (offB + 32 + fs.length)) ∗
        (outp ↦₆₄ BitVec.ofNat 64 (rnc1 (R ++ fs).length
          ((List.range' 0 (k + 1)).foldl (Sig16.htStepS seed sk hp) ([], pk, t, leaf)).1.length
          (R ++ fs).length)) ∗
        ((outp + 8#64) ↦₆₄ newPtr1 (offB + 32 + fs.length)) ∗
        ((outp + 16#64) ↦₆₄ BitVec.ofNat 64 ((R ++ fs).length +
          ((List.range' 0 (k + 1)).foldl (Sig16.htStepS seed sk hp) ([], pk, t, leaf)).1.length)) ∗
        ((newPtr1 (offB + 32 + fs.length) ↦ₛ ((R ++ fs) ++
           ((List.range' 0 (k + 1)).foldl (Sig16.htStepS seed sk hp) ([], pk, t, leaf)).1)) ∗
         memRegion (newPtr1 (offB + 32 + fs.length) +
             BitVec.ofNat 64 ((R ++ fs).length +
               ((List.range' 0 (k + 1)).foldl (Sig16.htStepS seed sk hp)
                 ([], pk, t, leaf)).1.length))
           (rnc1 (R ++ fs).length
              ((List.range' 0 (k + 1)).foldl (Sig16.htStepS seed sk hp) ([], pk, t, leaf)).1.length
              (R ++ fs).length -
            ((R ++ fs).length +
              ((List.range' 0 (k + 1)).foldl (Sig16.htStepS seed sk hp)
                ([], pk, t, leaf)).1.length)) ∗
         HeapAt (offB + 32 + fs.length + rnc1 (R ++ fs).length
           ((List.range' 0 (k + 1)).foldl (Sig16.htStepS seed sk hp) ([], pk, t, leaf)).1.length
           (R ++ fs).length) ∗
         (fp ↦ₛ fs) ∗ ((s.sp + 208#64) ↦ₛ R) ∗
         VJ (s.sp + 312#64) capJ' ptrJ'
           ((List.range' 0 (k + 1)).foldl (Sig16.htStepS seed sk hp) ([], pk, t, leaf)).1 ∗
         ((s.sp + 328#64) ↦₆₄ BitVec.ofNat 64
           ((List.range' 0 (k + 1)).foldl (Sig16.htStepS seed sk hp) ([], pk, t, leaf)).1.length) ∗
         ((s.sp + 40#64) ↦₆₄ outp) ∗ stackFrameAt s.sp 112 ∗
         (((s.sp + 672#64) ↦₆₄ BitVec.ofNat 64 (R ++ fs).length) ∗
          (newPtr1 (offB + 16) ↦ₛ (R ++ fs)) ∗ (newPtr1 offB ↦ₛ R) ∗ Rest)))) :
    SepWP Harness.Text.textProg x30 s
      (((s.sp + 296#64) ↦ₛ pk) ∗ ((s.sp + 312#64) ↦₆₄ c0) ∗ ((s.sp + 320#64) ↦₆₄ c1) ∗
       ((s.sp + 328#64) ↦₆₄ c2) ∗ ((s.sp + 336#64) ↦₆₄ c3) ∗ ((s.sp + 344#64) ↦₆₄ c4) ∗
       ((s.sp + 56#64) ↦₆₄ P) ∗ Vfy16.Prm P n m h (k + 1) hp a kk ∗ ((s.sp + 48#64) ↦₃₂ o) ∗
       ((s.sp + 24#64) ↦₆₄ u0) ∗ ((s.sp + 32#64) ↦₆₄ u1) ∗
       (s.sp ↦₃₂ l0) ∗ ((s.sp + 64#64) ↦₆₄ z3) ∗ ((s.sp + 72#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       TabG s.sp ∗ ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 t) ∗ ((s.sp + 160#64) ↦₆₄ z4) ∗
       ((s.sp + 168#64) ↦₆₄ w) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗ ((s.sp + 280#64) ↦ₛ seed) ∗
       memRegion (s.sp + 352#64) 24 ∗ ((s.sp + 376#64) ↦₆₄ z0) ∗ ((s.sp + 384#64) ↦₆₄ z1) ∗
       ((s.sp + 392#64) ↦₆₄ z2) ∗ memRegion (s.sp + 400#64) 16 ∗
       Xmss16.Cells (s.sp + 416#64) o0 o1 o2 o3 o4 o5 ∗ memRegion (s.sp + 448#64) 208 ∗
       memRegion (s.sp + 656#64) 208 ∗ Tables ∗ Thash16.Tables2 ∗ Xmss16.TreeTyp ∗ rc ∗
       HeapAt off ∗ stackFrameAt s.sp N ∗
       ((s.sp + 208#64) ↦ₛ R) ∗ (fp ↦ₛ fs) ∗ ((s.sp + 40#64) ↦₆₄ outp) ∗
       Xmss16.Saved (s.sp + 960#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
       (outp ↦₆₄ q0) ∗ ((outp + 8#64) ↦₆₄ q1) ∗ ((outp + 16#64) ↦₆₄ q2) ∗ F) post := by
  refine hpk29 s P n m h (k + 1) hp a kk c0 c1 c2 c3 c4 o pk hpk (by omega) hd _ x30 post hpc hrun
    hal hx19 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 h25 h26 k1
  rw [acS1, ← hsp1]
  refine lsetup s1 u0 u1 _ x30 post hpc1 hrun1 hal1 ?_
  intro s2 hpc2 hrun2 hal2 hsp2 h23 h27 h19 h20 h21 h25' hfp k2
  have e29 : s1.readReg64 (.gpr 29#5) = BitVec.ofNat 64 hp := by
    rw [k1.1 29#5 (by decide), hx29]
  have e21 : s1.readReg64 (.gpr 21#5) = ~~~mask := by rw [k1.1 21#5 (by decide), hx21]
  rw [show s1.readReg64 Reg.fp = s1.readReg64 (.gpr 29#5) from rfl, e29, e21, BitVec.not_not,
    and3f hp hp32]
  refine sepWP_of_pre_eq ?_ (sign16_htt hdr hmc h16 hwd hxn hxpk seed sk hseed hsk k hp N W mask
    hd hp0 hp32 hN hNf hN64 hmask hW hlen s2 pk t leaf off 0 l0 1#64 z0 z1 z2 z3 z4 P w o0 o1 o2
    o3 o4 o5 R fs hR hfs hfs' fp outp q0 q1 q2 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
    (((s1.sp + 296#64) ↦ₛ pk) ∗ Vfy16.Prm P n m h (k + 1) hp a kk ∗ F) post ht hleaf hpk
    (vj_empty (s2.sp + 312#64) (560 + 16 * hp)).1 hoff hpc2 hrun2 hal2
    (by rw [h19, hsp2]) (by rw [h20, hsp2]) (by rw [h21, hsp2])
    (by rw [k2.1 22#5 (by decide), k1.1 22#5 (by decide), hx22]) (by rw [h23])
    (by rw [k2.1 24#5 (by decide), k1.1 24#5 (by decide), hx24])
    (by rw [h25', k1.1 20#5 (by decide), hx20]) h27 ?_)
  · simp only [LInv]
    rw [(vj_empty (s2.sp + 312#64) (560 + 16 * hp)).2, e320, List.length_nil, hsp2]
    exact acS2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  · intro capJ' ptrJ' offB Rest sf ho1 ho2 gpc grun gsp g19 g20 g21 g22 g23 g24 g25 g26 g27 g28
      g29 gv
    have hs : s2.sp = s.sp := hsp2.trans hsp1
    rw [hs] at gsp ⊢
    exact hfin capJ' ptrJ' offB _ sf ho1 ho2 gpc grun gsp g19 g20 g21 g22 g23 g24 g25 g26 g27 g28
      g29 (gv.trans (k2.2.2.trans k1.2.2))

/-- What the call keeps, with the frame pointer. -/
abbrev KF29 : List (BitVec 5) := [20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
/-- \`0x22a4bc\`: \`fors_pk_from_sig(sp + 0x128, a, k, sig, md, seed, adrs)\` with the address at
\`sp + 0xf8\` passed on the stack. -/
theorem fpkCall29 (hfpk : subroutine_ok Harness.Text.textProg 0x22b864#64 Fpk16.fpk16Spec)
    (s : State) (md sigp z0 : BitVec 64) (bytes sig seed : List (BitVec 8))
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32) (a k off : Nat)
    (ha0 : 0 < a) (ha : a < 24) (hk0 : 0 < k) (hk : k < 2 ^ 20)
    (hheap : off + 20 * k + 20 ≤ 0x1000000) (hL : (a * k + 7) / 8 ≤ bytes.length)
    (hbl : bytes.length < 2 ^ 32) (hka : k * 2 ^ a ≤ 2 ^ 32)
    (hsig : 16 * (k * (a + 1)) ≤ sig.length) (hsl : sig.length < 2 ^ 32)
    (hseed : seed.length = 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a4bc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 sig.length)
    (hx24 : s.readReg64 (.gpr 24#5) = sigp)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 k)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 bytes.length)
    (hx28 : s.readReg64 (.gpr 28#5) = md)
    (hnext : ∀ (sf : State) (off' : Nat), off ≤ off' → off' ≤ 0x1000000 →
      off' ≤ off + 24 * k + 48 →
      sf.pc = 0x22a4ec#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 19#5) = s.sp + 296#64 → KeepRegsV KF29 s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 296#64) ↦ₛ Sponge.finishRef
            (Fpk16.rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a k) a k).1
            (Fpk16.rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a k) a k).2 16) ∗
         (md ↦ₛ bytes) ∗ (sigp ↦ₛ sig) ∗ ((s.sp + 280#64) ↦ₛ seed) ∗
         (s.sp ↦₆₄ (s.sp + 248#64)) ∗ At (s.sp + 248#64) layer tree typ kp w2 w3 ∗ Tables ∗
         Thash16.Tables2 ∗ rc ∗ memRegion (0x244638#64 + BitVec.ofNat 64 off) (off' - off) ∗
         HeapAt off' ∗ stackFrameAt s.sp 1968 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 296#64) 16 ∗ (md ↦ₛ bytes) ∗ (sigp ↦ₛ sig) ∗
       ((s.sp + 280#64) ↦ₛ seed) ∗ (s.sp ↦₆₄ z0) ∗ At (s.sp + 248#64) layer tree typ kp w2 w3 ∗
       Tables ∗ Thash16.Tables2 ∗ rc ∗ HeapAt off ∗ stackFrameAt s.sp 1968 ∗ F) post := by
  have hcode := sign16_hasCode
  wp_sym_steps 12
  refine sepWP_of_pre_eq ?_ (Vfy16.call_fpk16 hfpk _ (s.sp + 296#64) md sigp (s.sp + 280#64)
    (s.sp + 248#64) bytes sig seed layer tree typ kp w2 w3 a k off ha0 ha hk0 hk hheap hL hbl hka
    hsig hsl hseed F 0x22a4ec#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show a < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega)]
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq
    simp [Nat.mod_eq_of_lt (show k < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs off' h1 h2 h3
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  refine sepWP_of_pre_eq ?_ (hnext sf off' h1 h2 h3 hpcf hrunf half hspf (by rw [c19])
    ⟨fun r hr => ?_, trivial, ?_⟩)
  · simp only [wp_norm]
  · simp only [KF29, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      first
      | simp [wp_norm, c20, c21, c22, c23, c24, c25, c26, c27, c28]
      | exact cfp
      | simpa [wp_norm] using cfp
  · simp [wp_norm, cv]

end Harness.Shake.Sign16
