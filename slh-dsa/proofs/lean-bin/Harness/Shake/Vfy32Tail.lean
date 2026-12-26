/-
`slh_verify_with::<Shake, 32>` from `h_msg`'s return (`0x233240`) to its own return: the digest
split and `fors_pk_from_sig` (`vmid`), then the hypertree, the compare and the epilogue (`vfin`).
-/
import Harness.Shake.Vfy32Mid
import Harness.Shake.Vfy32Fin
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16 Harness.Shake.Xmss16 Harness.Alloc

namespace Harness.Shake.Vfy32

arm64_proof_prelude

open Harness.Shake.Vfy16 (treeI leafI ForsTyp)

/-- The FORS public key `vmid` leaves at `sp + 0x80`. -/
abbrev nodeF32 (seed sigF dg : List (BitVec 8)) (h hp a k : Nat) : List (BitVec 8) :=
  Sponge.finishRef
    (Fpk32.rootsSt seed 0#32
      (BitVec.ofNat 64 (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg)) 3#32
      (BitVec.ofNat 32 (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg)) sigF
      (Fpk16.digits (dg.take ((a * k + 7) / 8)) a k) a k).1
    (Fpk32.rootsSt seed 0#32
      (BitVec.ofNat 64 (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg)) 3#32
      (BitVec.ofNat 32 (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg)) sigF
      (Fpk16.digits (dg.take ((a * k + 7) / 8)) a k) a k).2 32

/-- The node the hypertree loop leaves. -/
abbrev foldF32 (seed sigF htsig dg : List (BitVec 8)) (h hp a k d : Nat) : List (BitVec 8) :=
  ((List.range' 0 d).foldl (Ht32.htStep seed htsig hp (2144 + 32 * hp))
    (nodeF32 seed sigF dg h hp a k, treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg,
      leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg)).1

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x233240` to the return. -/
theorem vtail (hmc : MemcmpOk) (hf : subroutine_ok Harness.Text.textProg 0x230a14#64 Fpk32.fpk32Spec)
    (hx : subroutine_ok Harness.Text.textProg 0x231500#64 Xpk32.xpk32Spec)
    (s : State) (P dp u0 u1 u5 : BitVec 64) (u2 u3 u4 : BitVec 32)
    (r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 : BitVec 64)
    (dg sigF seed htsig : List (BitVec 8))
    (root : List (BitVec 8)) (hroot : root.length = 32)
    (m h hp a k fs sl d off1 : Nat)
    (hdl : dg.length = m) (hsigF : sigF.length = fs) (hfs : 32 * (k * (a + 1)) ≤ fs)
    (hseed : seed.length = 32)
    (hhp : hp ≤ h) (hh : h + 7 < 2 ^ 32) (hak : a * k + 7 < 2 ^ 32) (ha0 : 0 < a) (ha : a < 24)
    (hk0 : 0 < k) (hk : k < 2 ^ 20) (htb : 0 < (h - hp + 7) / 8) (hlb : 0 < (hp + 7) / 8)
    (hm : (a * k + 7) / 8 + (h - hp + 7) / 8 + (hp + 7) / 8 ≤ m) (hm32 : m < 2 ^ 32)
    (hhd : h - hp ≤ 64) (hp0 : 0 < hp) (hp32 : hp ≤ 32) (hsl : fs + 32 ≤ sl) (hsl64 : sl < 2 ^ 64)
    (hKa : k * 2 ^ a ≤ 2 ^ 32) (hfs32 : fs < 2 ^ 32)
    (hd0 : 0 < d) (hd : d < 2 ^ 32) (hXd : d * (2144 + 32 * hp) ≤ sl - (fs + 32))
    (hsig : d * (2144 + 32 * hp) ≤ htsig.length)
    (hheap : off1 + 24 * k + 48 + 1800 * d ≤ 0x1000000)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x233240#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx27 : s.readReg64 (.gpr 27#5) = P) (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 a)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 k)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 fs)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 sl)
    (hx25 : s.readReg64 (.gpr 25#5) = 0x1244642#64)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (2144 + 32 * hp))
    (hnext : ∀ s' : State, s'.pc = r30 → s'.status = .Running → s'.sp = s.sp + 288#64 →
      s'.readReg64 (.gpr 0#5) =
        (if foldF32 seed sigF htsig dg h hp a k d = root then 1#64 else 0#64) →
      s'.readReg64 (.gpr 19#5) = r19 → s'.readReg64 (.gpr 20#5) = r20 →
      s'.readReg64 (.gpr 21#5) = r21 → s'.readReg64 (.gpr 22#5) = r22 →
      s'.readReg64 (.gpr 23#5) = r23 → s'.readReg64 (.gpr 24#5) = r24 →
      s'.readReg64 (.gpr 25#5) = r25 → s'.readReg64 (.gpr 26#5) = r26 →
      s'.readReg64 (.gpr 27#5) = r27 → s'.readReg64 (.gpr 28#5) = r28 →
      s'.readReg64 (.gpr 29#5) = r29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      ∀ off' : Nat, off1 ≤ off' → off' ≤ off1 + 24 * k + 48 + 1800 * d →
      post s' (Saved (s.sp + 288#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
        (s.sp ↦₃₂ BitVec.ofNat 32 (0 + d - 1)) ∗ ((s.sp + 4#64) ↦₃₂ (s.sp + 96#64).extractLsb' 32 32) ∗
        ((s.sp + 128#64) ↦ₛ foldF32 seed sigF htsig dg h hp a k d) ∗
        memRegion (s.sp + 160#64) 32 ∗ Ht16.Used off1 off' ∗
        Ht32.Inv s.sp 0x1244642#64 (0x12446a2#64 + BitVec.ofNat 64 fs) seed htsig ∗
        ((s.sp + 40#64) ↦ₛ root) ∗
        stackFrameAt (s.sp - BitVec.ofNat 64 1936) 32 ∗
        (((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗ ((s.sp + 80#64) ↦₆₄ dp) ∗
         ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (dp ↦ₛ dg) ∗ ForsTyp ∗
         At (s.sp + 96#64) 0#32
           (BitVec.ofNat 64 (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg)) 3#32
           (BitVec.ofNat 32 (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg)) 0#32 0#32 ∗
         (0x12446a2#64 ↦ₛ sigF) ∗ F))) :
    SepWP Harness.Text.textProg r30 s
      (Saved (s.sp + 288#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
       ((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗ ((s.sp + 80#64) ↦₆₄ dp) ∗
       ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (dp ↦ₛ dg) ∗
       ForsTyp ∗ TreeTyp ∗
       ((s.sp + 96#64) ↦₆₄ u0) ∗ ((s.sp + 104#64) ↦₆₄ u1) ∗ ((s.sp + 112#64) ↦₃₂ u2) ∗
       ((s.sp + 116#64) ↦₃₂ u3) ∗ ((s.sp + 120#64) ↦₃₂ u4) ∗ (s.sp ↦₆₄ u5) ∗
       memRegion (s.sp + 128#64) 32 ∗ memRegion (s.sp + 160#64) 32 ∗
       (0x12446a2#64 ↦ₛ sigF) ∗ ((0x12446a2#64 + BitVec.ofNat 64 fs) ↦ₛ htsig) ∗
       (0x1244642#64 ↦ₛ seed) ∗ Tables ∗ rc ∗ HeapAt off1 ∗ ((s.sp + 40#64) ↦ₛ root) ∗
       stackFrameAt s.sp 1968 ∗ F) post := by
  refine sepWP_of_pre_eq ?_ (vmid hf s P dp u0 u1 u5 u2 u3 u4 dg sigF seed m h hp a k fs sl
    off1 hdl hsigF hfs hseed hhp hh hak ha0 ha hk0 hk htb hlb hm hm32 hhd hp32 hsl hsl64 hKa hfs32
    (by omega)
    (Saved (s.sp + 288#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
      TreeTyp ∗ memRegion (s.sp + 160#64) 32 ∗ ((0x12446a2#64 + BitVec.ofNat 64 fs) ↦ₛ htsig) ∗
      ((s.sp + 40#64) ↦ₛ root) ∗ F)
    r30 post hpc hrun hal hx27 hx23 hx21 hx19 hx24 hx22 hx25 ?_)
  · ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 g22 g27 g28 g29 g19 g20 g24 g26 gv offx q1 q2 q3
  have ht : treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) hhd)
  have hl : leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg < 2 ^ 32 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _)) (Nat.pow_le_pow_right (by decide) hp32)
  have hsplit : stackFrameAt s.sp 1968 =
      (stackFrameAt s.sp 1936 ∗ stackFrameAt (s.sp - BitVec.ofNat 64 1936) 32) :=
    stackFrameAt_split s.sp 1936 32
  rw [hsplit, ← hsp1]
  refine sepWP_of_pre_eq ?_ (vfin hmc hx s1 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30
    (s1.sp + 96#64) seed htsig (nodeF32 seed sigF dg h hp a k) hseed (Xpk32.finishRef_length _ _ _)
    root hroot d (2144 + 32 * hp) (sl - (fs + 32)) hp
    (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg)
    (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg)
    fs off1 offx hd0 hd hXd (by omega) hsig rfl hp0 hp32 ht hl q1 (by omega)
    (stackFrameAt (s1.sp - BitVec.ofNat 64 1936) 32 ∗
      ((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗ ((s1.sp + 80#64) ↦₆₄ dp) ∗
      ((s1.sp + 88#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (dp ↦ₛ dg) ∗ ForsTyp ∗
      At (s1.sp + 96#64) 0#32
        (BitVec.ofNat 64 (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg)) 3#32
        (BitVec.ofNat 32 (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg)) 0#32 0#32 ∗
      (0x12446a2#64 ↦ₛ sigF) ∗ F)
    post hpc1 hrun1 hal1 (by rw [g19, hx19]) (by rw [g20, hx20]) g22 (by rw [g24, hx24])
    (by rw [g26, hx26]) g27 g28 g29 ?_)
  · simp only [Ht16.Used, Ht32.Inv, nodeF32, sepConj_assoc]
    ac_rfl
  intro s' hpc' hrun' hsp' h0 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 hv off' o1 o2
  rw [hsp1] at hsp' ⊢
  refine cast (congrArg (post s') ?_) (hnext s' hpc' hrun' hsp' h0 e19 e20 e21 e22 e23 e24 e25 e26
    e27 e28 e29 (hv.trans gv) off' (Nat.le_trans q1 o1) (by omega))
  simp only [foldF32, nodeF32, sepConj_assoc]

end Harness.Shake.Vfy32
