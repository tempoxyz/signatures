/-
`slh_verify_with::<Shake, 16>` from `h_msg`'s return (`0x232ac8`) to `fors_pk_from_sig`'s return
(`0x232bcc`): the digest split, the tree and leaf indices, the FORS address and the call.
-/
import Harness.Shake.Vfy16Blk
import Harness.Shake.Vfy16Dig
import Harness.Shake.Vfy16Call
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16 Harness.Shake.Xmss16 Harness.Alloc

namespace Harness.Shake.Vfy16

arm64_proof_prelude

/-- The tree index from a digest, as the binary computes it. -/
abbrev treeI (md tb hd : Nat) (dg : List (BitVec 8)) : Nat :=
  Spec.toInt ((dg.drop md).take tb) % 2 ^ 64 % 2 ^ hd

/-- The leaf index from a digest, as the binary computes it. -/
abbrev leafI (md tb lb hp : Nat) (dg : List (BitVec 8)) : Nat :=
  Spec.toInt ((dg.drop (md + tb)).take lb) % 2 ^ 64 % 2 ^ hp

theorem keep_of {rs : List (BitVec 5)} {a b : State} (h : KeepRegsV rs a b) (r : BitVec 5)
    (hr : r ∈ rs) : b.readReg64 (.gpr r) = a.readReg64 (.gpr r) := h.1 r hr

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x232ac8` to `0x232bcc`. -/
theorem vmid (hf : subroutine_ok Harness.Text.textProg 0x22b864#64 Fpk16.fpk16Spec)
    (s : State) (P dp w0 w1 u0 u1 u5 : BitVec 64) (u2 u3 u4 : BitVec 32)
    (dg sigF seed : List (BitVec 8)) (m h hp a k fs sl off1 : Nat)
    (hdl : dg.length = m) (hsigF : sigF.length = fs) (hfs : 16 * (k * (a + 1)) ≤ fs)
    (hseed : seed.length = 16)
    (hhp : hp ≤ h) (hh : h + 7 < 2 ^ 32) (hak : a * k + 7 < 2 ^ 32) (ha0 : 0 < a) (ha : a < 24)
    (hk0 : 0 < k) (hk : k < 2 ^ 20) (htb : 0 < (h - hp + 7) / 8) (hlb : 0 < (hp + 7) / 8)
    (hm : (a * k + 7) / 8 + (h - hp + 7) / 8 + (hp + 7) / 8 ≤ m) (hm32 : m < 2 ^ 32)
    (hhd : h - hp ≤ 64) (hp32 : hp ≤ 32) (hsl : fs + 16 ≤ sl) (hsl64 : sl < 2 ^ 64)
    (hKa : k * 2 ^ a ≤ 2 ^ 32) (hfs32 : fs < 2 ^ 32) (hheap : off1 + 20 * k + 20 ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232ac8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx27 : s.readReg64 (.gpr 27#5) = P) (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 k)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 fs)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 sl)
    (hx25 : s.readReg64 (.gpr 25#5) = 0x1244642#64)
    (hnext : ∀ s' : State, s'.pc = 0x232bcc#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 24#5) =
        BitVec.ofNat 64 (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg) →
      s'.readReg64 (.gpr 27#5) =
        BitVec.ofNat 64 (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg) →
      s'.readReg64 (.gpr 28#5) = 18446744073709551615#64 <<< ((BitVec.ofNat 64 hp).toNat % 64) →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (sl - (fs + 16)) →
      s'.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 19#5) →
      s'.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 20#5) →
      s'.readReg64 (.gpr 23#5) = s.readReg64 (.gpr 23#5) →
      s'.readReg64 (.gpr 26#5) = s.readReg64 (.gpr 26#5) →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      ∀ offx : Nat, off1 ≤ offx → offx ≤ 0x1000000 → offx ≤ off1 + 24 * k + 48 →
      SepWP Harness.Text.textProg target s'
        (((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗ ((s.sp + 96#64) ↦₆₄ dp) ∗
         ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (dp ↦ₛ dg) ∗
         ((s.sp + 16#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗ ((s.sp + 24#64) ↦₆₄ s.readReg64 (.gpr 28#5)) ∗
         ForsTyp ∗
         At (s.sp + 112#64) 0#32
           (BitVec.ofNat 64 (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg)) 3#32
           (BitVec.ofNat 32 (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg)) 0#32 0#32 ∗
         (s.sp ↦₆₄ (s.sp + 112#64)) ∗
         ((s.sp + 144#64) ↦ₛ Sponge.finishRef
           (Fpk16.rootsSt seed 0#32
             (BitVec.ofNat 64 (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg)) 3#32
             (BitVec.ofNat 32 (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg)) sigF
             (Fpk16.digits (dg.take ((a * k + 7) / 8)) a k) a k).1
           (Fpk16.rootsSt seed 0#32
             (BitVec.ofNat 64 (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg)) 3#32
             (BitVec.ofNat 32 (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg)) sigF
             (Fpk16.digits (dg.take ((a * k + 7) / 8)) a k) a k).2 16) ∗
         (0x1244672#64 ↦ₛ sigF) ∗ (0x1244642#64 ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 off1) (offx - off1) ∗ HeapAt offx ∗
         stackFrameAt s.sp 1968 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗ ((s.sp + 96#64) ↦₆₄ dp) ∗
       ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 m) ∗ (dp ↦ₛ dg) ∗
       ((s.sp + 16#64) ↦₆₄ w0) ∗ ((s.sp + 24#64) ↦₆₄ w1) ∗ ForsTyp ∗
       ((s.sp + 112#64) ↦₆₄ u0) ∗ ((s.sp + 120#64) ↦₆₄ u1) ∗ ((s.sp + 128#64) ↦₃₂ u2) ∗
       ((s.sp + 132#64) ↦₃₂ u3) ∗ ((s.sp + 136#64) ↦₃₂ u4) ∗ (s.sp ↦₆₄ u5) ∗
       memRegion (s.sp + 144#64) 16 ∗ (0x1244672#64 ↦ₛ sigF) ∗ (0x1244642#64 ↦ₛ seed) ∗
       Tables ∗ Thash16.Tables2 ∗ rc ∗ HeapAt off1 ∗ stackFrameAt s.sp 1968 ∗ F) post := by
  have hhd0 : 0 < h - hp := by omega
  -- block A
  refine vdigA s P dp m h hp a k sl hhp hh hak (by omega) (by omega) htb (by omega) (by omega) _ target post
    hpc hrun hal hx27 hx22 hx21 hx19 hx24 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 g2 g5 g6 g8 g9 g10 g11 g12 g13 hk1
  -- loop 1
  wp_reframe [dp ↦ₛ dg]
  try simp only [sepConj_assoc]
  refine loop1 dp dg ((a * k + 7) / 8) ((h - hp + 7) / 8) 0 s1 _ target post
    htb (by omega) (by omega) hpc1 hrun1 hal1 g13 g12 (by rw [g9]; simp) ?_
  intro s2 hpc2 hrun2 hal2 hsp2 h9 hk2
  simp only [Nat.zero_add] at h9
  -- block B
  rw [← hsp1, ← hsp2]
  wp_reframe [(s2.sp + 24#64) ↦₆₄ w1]
  try simp only [sepConj_assoc]
  refine vdigB s2 dp w1 m ((a * k + 7) / 8 + (h - hp + 7) / 8) hp
    (by omega) hlb (by omega) (by omega) (by omega) _ target post
    hpc2 hrun2 hal2 (by rw [keep_of hk2 19#5 (by decide), keep_of hk1 19#5 (by decide), hx19])
    (by rw [keep_of hk2 10#5 (by decide), g10]) (by rw [keep_of hk2 11#5 (by decide), g11])
    (by rw [keep_of hk2 5#5 (by decide), g5]) ?_
  intro s3 hpc3 hrun3 hal3 hsp3 h10 h11 h12 hk3
  -- loop 2
  wp_reframe [dp ↦ₛ dg]
  try simp only [sepConj_assoc]
  refine loop2 dp dg ((a * k + 7) / 8 + (h - hp + 7) / 8) ((hp + 7) / 8) 0 s3 _
    target post hlb (by omega) (by omega) hpc3 hrun3 hal3 h10 h12 (by rw [h11]; simp) ?_
  intro s4 hpc4 hrun4 hal4 hsp4 h11' hk4
  simp only [Nat.zero_add] at h11'
  -- block C
  have r2 : s4.readReg64 (.gpr 2#5) = BitVec.ofNat 64 sl := by
    rw [keep_of hk4 2#5 (by decide), keep_of hk3 2#5 (by decide), keep_of hk2 2#5 (by decide), g2]
  have r8 : s4.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (h - hp) := by
    rw [keep_of hk4 8#5 (by decide), keep_of hk3 8#5 (by decide), keep_of hk2 8#5 (by decide), g8]
  have r9 : s4.readReg64 (.gpr 9#5) =
      BitVec.ofNat 64 (Spec.toInt ((dg.drop ((a * k + 7) / 8)).take ((h - hp + 7) / 8)) % 2 ^ 64) := by
    rw [keep_of hk4 9#5 (by decide), keep_of hk3 9#5 (by decide), h9]
  have r19 : s4.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp := by
    rw [keep_of hk4 19#5 (by decide), keep_of hk3 19#5 (by decide), keep_of hk2 19#5 (by decide),
      keep_of hk1 19#5 (by decide), hx19]
  have r21 : s4.readReg64 (.gpr 21#5) = BitVec.ofNat 64 k := by
    rw [keep_of hk4 21#5 (by decide), keep_of hk3 21#5 (by decide), keep_of hk2 21#5 (by decide),
      keep_of hk1 21#5 (by decide), hx21]
  have r22 : s4.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a := by
    rw [keep_of hk4 22#5 (by decide), keep_of hk3 22#5 (by decide), keep_of hk2 22#5 (by decide),
      keep_of hk1 22#5 (by decide), hx22]
  have r23 : s4.readReg64 (.gpr 23#5) = BitVec.ofNat 64 fs := by
    rw [keep_of hk4 23#5 (by decide), keep_of hk3 23#5 (by decide), keep_of hk2 23#5 (by decide),
      keep_of hk1 23#5 (by decide), hx23]
  have r25 : s4.readReg64 (.gpr 25#5) = 0x1244642#64 := by
    rw [keep_of hk4 25#5 (by decide), keep_of hk3 25#5 (by decide), keep_of hk2 25#5 (by decide),
      keep_of hk1 25#5 (by decide), hx25]
  have s28 : s2.readReg64 (.gpr 28#5) = s.readReg64 (.gpr 28#5) := by
    rw [keep_of hk2 28#5 (by decide), keep_of hk1 28#5 (by decide)]
  have s429 : s4.readReg64 (.gpr 29#5) = s.readReg64 (.gpr 29#5) := by
    rw [keep_of hk4 29#5 (by decide), keep_of hk3 29#5 (by decide), keep_of hk2 29#5 (by decide),
      keep_of hk1 29#5 (by decide)]
  have hsp42 : s4.sp = s.sp := by rw [hsp4, hsp3, hsp2, hsp1]
  rw [s28, ← hsp3, ← hsp4]
  wp_reframe [(s4.sp + 16#64) ↦₆₄ w0, ForsTyp, (s4.sp + 112#64) ↦₆₄ u0, (s4.sp + 120#64) ↦₆₄ u1,
    (s4.sp + 128#64) ↦₃₂ u2, (s4.sp + 132#64) ↦₃₂ u3, (s4.sp + 136#64) ↦₃₂ u4, s4.sp ↦₆₄ u5]
  try simp only [sepConj_assoc]
  refine vdigC s4 w0 u0 u1 u5 u2 u3 u4
    (Spec.toInt ((dg.drop ((a * k + 7) / 8)).take ((h - hp + 7) / 8)) % 2 ^ 64)
    (Spec.toInt ((dg.drop ((a * k + 7) / 8 + (h - hp + 7) / 8)).take ((hp + 7) / 8)) % 2 ^ 64)
    (h - hp) hp fs sl a k (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)) hhd0 hhd hp32
    (by omega) hsl hsl64 (by omega) (by omega) _ target post hpc4 hrun4 hal4
    r2 r8 r9 h11' r19 r21 r22 r23 r25 ?_
  intro s5 hpc5 hrun5 hal5 hsp5 hlr5 e0 e1 e2 e3 e4 e7 e24 e27 e28 e29 hk5
  rw [s429]
  -- the call
  have hmd : (a * k + 7) / 8 ≤ dg.length := by omega
  have htl : (dg.take ((a * k + 7) / 8)).length = (a * k + 7) / 8 := by simp [List.length_take]; omega
  rw [pointsToBytes_partition dp dg ((a * k + 7) / 8) hmd, ← hsp5]
  refine sepWP_of_pre_eq ?eqc (call_fpk16 hf s5 (s5.sp + 144#64) dp 0x1244672#64
    0x1244642#64 (s5.sp + 112#64) (dg.take ((a * k + 7) / 8)) sigF seed 0#32
    (BitVec.ofNat 64 (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp) dg)) 3#32
    (BitVec.ofNat 32 (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp dg)) 0#32 0#32 a k off1
    ha0 ha hk0 hk hheap (by rw [htl]; omega) (by rw [htl]; omega) hKa (by rw [hsigF]; exact hfs)
    (by rw [hsigF]; exact hfs32) hseed
    (((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗ ((s5.sp + 96#64) ↦₆₄ dp) ∗
      ((s5.sp + 104#64) ↦₆₄ BitVec.ofNat 64 m) ∗
      ((dp + BitVec.ofNat 64 ((a * k + 7) / 8)) ↦ₛ dg.drop ((a * k + 7) / 8)) ∗
      ((s5.sp + 16#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗ ((s5.sp + 24#64) ↦₆₄ s.readReg64 (.gpr 28#5)) ∗
      ForsTyp ∗ F) 0x232bcc#64 target post hpc5 hrun5 hal5 hlr5
    (by rw [e0, hsp5]) e1 e2 e3 (by rw [e4, hsigF])
    (by rw [keep_of hk5 5#5 (by decide), keep_of hk4 5#5 (by decide),
      keep_of hk3 5#5 (by decide), keep_of hk2 5#5 (by decide), g5])
    (by rw [keep_of hk5 6#5 (by decide), keep_of hk4 6#5 (by decide),
      keep_of hk3 6#5 (by decide), keep_of hk2 6#5 (by decide), g6, htl])
    e7 ?_)
  case eqc =>
    simp only [At, Tables, Thash16.Tables2, ForsTyp, sepConj_assoc]
    ac_rfl
  intro sf hpcf hrunf half hspf hcs offx q1 q2 q3
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  have hs5 : s5.sp = s.sp := by rw [hsp5, hsp42]
  refine sepWP_of_pre_eq ?_ (hnext sf hpcf hrunf half (by rw [hspf, hs5])
    (by rw [c24, e24]) (by rw [c27, e27]) (by rw [c28, e28])
    (by rw [cfp, show Reg.fp = Reg.gpr 29#5 from rfl, e29])
    (by rw [c19, keep_of hk5 19#5 (by decide), keep_of hk4 19#5 (by decide), keep_of hk3 19#5 (by decide),
      keep_of hk2 19#5 (by decide), keep_of hk1 19#5 (by decide)])
    (by rw [c20, keep_of hk5 20#5 (by decide), keep_of hk4 20#5 (by decide), keep_of hk3 20#5 (by decide),
      keep_of hk2 20#5 (by decide), keep_of hk1 20#5 (by decide)])
    (by rw [c23, keep_of hk5 23#5 (by decide), keep_of hk4 23#5 (by decide), keep_of hk3 23#5 (by decide),
      keep_of hk2 23#5 (by decide), keep_of hk1 23#5 (by decide)])
    (by rw [c26, keep_of hk5 26#5 (by decide), keep_of hk4 26#5 (by decide), keep_of hk3 26#5 (by decide),
      keep_of hk2 26#5 (by decide), keep_of hk1 26#5 (by decide)])
    (by rw [cv, hk5.2.2, hk4.2.2, hk3.2.2, hk2.2.2, hk1.2.2]) offx q1 q2 q3)
  rw [hs5, pointsToBytes_partition dp dg ((a * k + 7) / 8) hmd]
  simp only [At, Tables, Thash16.Tables2, ForsTyp, sepConj_assoc]
  ac_rfl

end Harness.Shake.Vfy16
