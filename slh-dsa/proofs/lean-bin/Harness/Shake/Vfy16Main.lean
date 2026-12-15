/-
`slh_verify_with::<Shake, 16>` once the signature length passes (`0x232a44`): `with_context`,
`h_msg::<16>`, then `vtail` to the return.
-/
import Harness.Shake.Vfy16Pro
import Harness.Shake.Vfy16Tail
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start16 Harness.Shake.Xmss16 Harness.Alloc

namespace Harness.Shake.Vfy16

arm64_proof_prelude

/-- The digest `h_msg::<16>` returns. -/
abbrev digF (r seed root mctx : List (BitVec 8)) (m : Nat) : List (BitVec 8) :=
  Sponge.finishRef (HMsg16.result r seed root mctx).1 (HMsg16.result r seed root mctx).2 m

/-- The sixteen root bytes as `Root16`. -/
theorem root16_bytes (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8) :
    (0x1244652#64 ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]) =
    Root16 (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12) (c15 ++ c14) := by
  simp only [Root16, ← pointsToBytes2_eq_pointsTo16]
  rw [show [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] =
    [c0, c1] ++ ([c2, c3] ++ ([c4, c5] ++ ([c6, c7] ++ ([c8, c9] ++ ([c10, c11] ++
      ([c12, c13] ++ [c14, c15])))))) from rfl]
  simp only [pointsToBytes_append, List.length_cons, List.length_nil, Nat.reduceAdd,
    BitVec.reduceAdd]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x232a44` to the return. -/
theorem vmain (hwc : subroutine_ok Harness.Text.textProg 0x232464#64 withContextSpec)
    (hhm : subroutine_ok Harness.Text.textProg 0x22b2dc#64 HMsg16.hMsg16Spec)
    (hf : subroutine_ok Harness.Text.textProg 0x22b864#64 Fpk16.fpk16Spec)
    (hx : subroutine_ok Harness.Text.textProg 0x22c650#64 Xpk16.xpk16Spec)
    (s : State) (P msgp ctxp w0 w1 u0 u1 u5 v0 v1 : BitVec 64)
    (u2 u3 u4 z0 z1 z2 z3 : BitVec 32)
    (r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 : BitVec 64)
    (msg ctx r seed sigF htsig : List (BitVec 8))
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8)
    (m h hp a k ka sl d off0 : Nat)
    (hr : r.length = 16) (hseed : seed.length = 16)
    (hctx : ctx.length < 256) (hmsg : msg.length < 2 ^ 24)
    (hsigF : sigF.length = 16 * ka) (hka_eq : ka = k * (a + 1)) (hka32 : ka < 2 ^ 32)
    (hhp : hp ≤ h) (hh : h + 7 < 2 ^ 32) (hak : a * k + 7 < 2 ^ 32) (ha0 : 0 < a) (ha : a < 24)
    (hk0 : 0 < k) (hk : k < 2 ^ 20) (htb : 0 < (h - hp + 7) / 8) (hlb : 0 < (hp + 7) / 8)
    (hm : (a * k + 7) / 8 + (h - hp + 7) / 8 + (hp + 7) / 8 ≤ m) (hm0 : 0 < m) (hm32 : m < 2 ^ 32)
    (hhd : h - hp ≤ 64) (hp0 : 0 < hp) (hp32 : hp ≤ 32)
    (hsl : sl = 16 + 16 * ka + d * (560 + 16 * hp)) (hsl64 : sl < 2 ^ 64)
    (hKa : k * 2 ^ a ≤ 2 ^ 32) (hfs32 : 16 * ka < 2 ^ 32)
    (hd0 : 0 < d) (hd : d < 2 ^ 32) (hdX40 : d * (560 + 16 * hp) < 2 ^ 40)
    (hsig : d * (560 + 16 * hp) ≤ htsig.length)
    (hheap : off0 + wcBudget ctx.length msg.length + m + 24 * k + 48 + 1200 * d ≤ 0x1000000)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232a44#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = P)
    (hx1 : s.readReg64 (.gpr 1#5) = msgp)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 msg.length)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 sl)
    (hx4 : s.readReg64 (.gpr 4#5) = ctxp)
    (hx5 : s.readReg64 (.gpr 5#5) = BitVec.ofNat 64 ctx.length)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 (560 + 16 * hp))
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 k)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 ka)
    (hx25 : s.readReg64 (.gpr 25#5) = 16#64)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (d * (560 + 16 * hp)))
    (hnext : ∀ s' : State, s'.pc = r30 → s'.status = .Running → s'.sp = s.sp + 272#64 →
      s'.readReg64 (.gpr 0#5) =
        (if foldF seed sigF htsig
              (digF r seed [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
                (wcBytes msg ctx) m)
              h hp a k d =
            [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] then 1#64
          else 0#64) →
      s'.readReg64 (.gpr 19#5) = r19 → s'.readReg64 (.gpr 20#5) = r20 →
      s'.readReg64 (.gpr 21#5) = r21 → s'.readReg64 (.gpr 22#5) = r22 →
      s'.readReg64 (.gpr 23#5) = r23 → s'.readReg64 (.gpr 24#5) = r24 →
      s'.readReg64 (.gpr 25#5) = r25 → s'.readReg64 (.gpr 26#5) = r26 →
      s'.readReg64 (.gpr 27#5) = r27 → s'.readReg64 (.gpr 28#5) = r28 →
      s'.readReg64 (.gpr 29#5) = r29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      ∀ capF pOff offF off' : Nat,
      off0 ≤ pOff → pOff + (2 + ctx.length + msg.length) ≤ offF →
      offF ≤ off0 + wcBudget ctx.length msg.length →
      offF + m ≤ off' → off' ≤ offF + m + 24 * k + 48 + 1200 * d →
      post s' (Saved (s.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
        (s.sp ↦₃₂ BitVec.ofNat 32 (0 + d - 1)) ∗ ((s.sp + 4#64) ↦₃₂ (s.sp + 112#64).extractLsb' 32 32) ∗
        ((s.sp + 144#64) ↦ₛ
          foldF seed sigF htsig
            (digF r seed [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
              (wcBytes msg ctx) m)
            h hp a k d) ∗
        memRegion (s.sp + 160#64) 16 ∗ Ht16.Used (offF + m) off' ∗
        Ht16.Inv s.sp (0x1244672#64 + BitVec.ofNat 64 (16 * ka)) seed htsig ∗
        stackFrameAt (s.sp - BitVec.ofNat 64 1936) 32 ∗
        Halves s.sp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 ∗
        (((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗
         ((s.sp + 96#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 offF)) ∗
         ((s.sp + 104#64) ↦₆₄ BitVec.ofNat 64 m) ∗
         ((0x244638#64 + BitVec.ofNat 64 offF) ↦ₛ
           digF r seed [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
             (wcBytes msg ctx) m) ∗
         ForsTyp ∗
         At (s.sp + 112#64) 0#32
           (BitVec.ofNat 64
             (treeI ((a * k + 7) / 8) ((h - hp + 7) / 8) (h - hp)
               (digF r seed [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
                 (wcBytes msg ctx) m))) 3#32
           (BitVec.ofNat 32
             (leafI ((a * k + 7) / 8) ((h - hp + 7) / 8) ((hp + 7) / 8) hp
               (digF r seed [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
                 (wcBytes msg ctx) m))) 0#32 0#32 ∗
         (0x1244672#64 ↦ₛ sigF) ∗
         ((s.sp + 88#64) ↦₆₄ BitVec.ofNat 64 m) ∗
         ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 capF) ∗
         ((s.sp + 72#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗
         ((s.sp + 80#64) ↦₆₄ BitVec.ofNat 64 (2 + ctx.length + msg.length)) ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
         ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ wcBytes msg ctx) ∗
         memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + (2 + ctx.length + msg.length)))
           (offF - (pOff + (2 + ctx.length + msg.length))) ∗
         (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗
         ((P + 8#64) ↦₆₄ BitVec.ofNat 64 m) ∗
         (0x1244662#64 ↦ₛ r) ∗
         (0x1244652#64 ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]) ∗
         F))) :
    SepWP Harness.Text.textProg r30 s
      (Saved (s.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
       ((P + 8#64) ↦₆₄ BitVec.ofNat 64 m) ∗ ((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗
       memRegion (s.sp + 64#64) 24 ∗ memRegion (s.sp + 88#64) 24 ∗
       ((s.sp + 16#64) ↦₆₄ w0) ∗ ((s.sp + 24#64) ↦₆₄ w1) ∗
       ((s.sp + 32#64) ↦₃₂ z0) ∗ ((s.sp + 36#64) ↦₃₂ z1) ∗
       ((s.sp + 40#64) ↦₆₄ v0) ∗ ((s.sp + 48#64) ↦₆₄ v1) ∗
       ((s.sp + 56#64) ↦₃₂ z2) ∗ ((s.sp + 60#64) ↦₃₂ z3) ∗
       ForsTyp ∗ TreeTyp ∗
       ((s.sp + 112#64) ↦₆₄ u0) ∗ ((s.sp + 120#64) ↦₆₄ u1) ∗ ((s.sp + 128#64) ↦₃₂ u2) ∗
       ((s.sp + 132#64) ↦₃₂ u3) ∗ ((s.sp + 136#64) ↦₃₂ u4) ∗ (s.sp ↦₆₄ u5) ∗
       memRegion (s.sp + 144#64) 16 ∗ memRegion (s.sp + 160#64) 16 ∗
       (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗ (0x1244662#64 ↦ₛ r) ∗
       (0x1244652#64 ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]) ∗
       (0x1244672#64 ↦ₛ sigF) ∗ ((0x1244672#64 + BitVec.ofNat 64 (16 * ka)) ↦ₛ htsig) ∗
       (0x1244642#64 ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ HeapAt off0 ∗
       stackFrameAt s.sp 1968 ∗ F) post := by
  refine vctx s P sl _ r30 post hpc hrun hal hx0 hx3 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 hlr1 g0 g1 g2 g3 g4 g24 g27 hkctx
  have hsf1 : stackFrameAt s.sp 1968 =
      (stackFrameAt s.sp 224 ∗ stackFrameAt (s.sp - BitVec.ofNat 64 224) 1744) :=
    stackFrameAt_split s.sp 224 1744
  rw [hsf1, ← hsp1]
  refine sepWP_of_pre_eq ?_ (call_withContext hwc s1 (s1.sp + 64#64) msgp ctxp msg ctx off0
    hctx hmsg (by omega) (by omega)
    (Saved (s1.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
     ((P + 8#64) ↦₆₄ BitVec.ofNat 64 m) ∗ ((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗
     memRegion (s1.sp + 88#64) 24 ∗
     ((s1.sp + 16#64) ↦₆₄ w0) ∗ ((s1.sp + 24#64) ↦₆₄ w1) ∗
     ((s1.sp + 32#64) ↦₃₂ z0) ∗ ((s1.sp + 36#64) ↦₃₂ z1) ∗
     ((s1.sp + 40#64) ↦₆₄ v0) ∗ ((s1.sp + 48#64) ↦₆₄ v1) ∗
     ((s1.sp + 56#64) ↦₃₂ z2) ∗ ((s1.sp + 60#64) ↦₃₂ z3) ∗
     ForsTyp ∗ TreeTyp ∗
     ((s1.sp + 112#64) ↦₆₄ u0) ∗ ((s1.sp + 120#64) ↦₆₄ u1) ∗ ((s1.sp + 128#64) ↦₃₂ u2) ∗
     ((s1.sp + 132#64) ↦₃₂ u3) ∗ ((s1.sp + 136#64) ↦₃₂ u4) ∗ (s1.sp ↦₆₄ u5) ∗
     memRegion (s1.sp + 144#64) 16 ∗ memRegion (s1.sp + 160#64) 16 ∗
     (0x1244662#64 ↦ₛ r) ∗
     (0x1244652#64 ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]) ∗
     (0x1244672#64 ↦ₛ sigF) ∗ ((0x1244672#64 + BitVec.ofNat 64 (16 * ka)) ↦ₛ htsig) ∗
     (0x1244642#64 ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
     stackFrameAt (s1.sp - BitVec.ofNat 64 224) 1744 ∗ F)
    0x232a5c#64 r30 post hpc1 hrun1 hal1 hlr1 (by rw [g0, hsp1]) (by rw [g1, hx1]) (by rw [g2, hx2])
    (by rw [g3, hx4]) (by rw [g4, hx5]) ?_)
  · ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 hcs2 capF pOff offF hp1 hp2 hp3 hp4
  rcases hcs2 with ⟨c2_19, c2_20, c2_21, c2_22, c2_23, c2_24, c2_25, c2_26, c2_27, c2_28, c2_29, c2_v⟩
  rw [← hsp1, ← hsp2] at hsf1
  rw [root16_bytes c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15]
  have hr2 : ∀ r ∈ KCtx, s2.readReg64 (.gpr r) = s.readReg64 (.gpr r) := fun r hr => by
    have h1 := hkctx.1 r hr
    have h2 : s2.readReg64 (.gpr r) = s1.readReg64 (.gpr r) := by
      simp only [KCtx, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact c2_19
      · exact c2_20
      · exact c2_21
      · exact c2_22
      · exact c2_23
      · exact c2_25
      · exact c2_26
      · exact c2_28
    rw [h2, h1]
  have h24_2 : s2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (16 + 16 * ka + d * (560 + 16 * hp)) := by
    rw [c2_24, g24, hsl]
  have h27_2 : s2.readReg64 (.gpr 27#5) = P := by
    rw [c2_27, g27]
  refine sepWP_of_pre_eq ?_ (vargs s2 P (0x244638#64 + BitVec.ofNat 64 pOff) m
    (2 + ctx.length + msg.length) ka (d * (560 + 16 * hp)) hka32 hdX40
    (c1 ++ c0) (c3 ++ c2) (c5 ++ c4) (c7 ++ c6) (c9 ++ c8) (c11 ++ c10) (c13 ++ c12) (c15 ++ c14)
    z0 z1 z2 z3 v0 v1
    (Saved (s2.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
     ((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗
     memRegion (s2.sp + 88#64) 24 ∗
     ((s2.sp + 64#64) ↦₆₄ BitVec.ofNat 64 capF) ∗
     ((s2.sp + 16#64) ↦₆₄ w0) ∗ ((s2.sp + 24#64) ↦₆₄ w1) ∗
     ForsTyp ∗ TreeTyp ∗
     ((s2.sp + 112#64) ↦₆₄ u0) ∗ ((s2.sp + 120#64) ↦₆₄ u1) ∗ ((s2.sp + 128#64) ↦₃₂ u2) ∗
     ((s2.sp + 132#64) ↦₃₂ u3) ∗ ((s2.sp + 136#64) ↦₃₂ u4) ∗ (s2.sp ↦₆₄ u5) ∗
     memRegion (s2.sp + 144#64) 16 ∗ memRegion (s2.sp + 160#64) 16 ∗
     memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
     ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ wcBytes msg ctx) ∗
     memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + (2 + ctx.length + msg.length)))
       (offF - (pOff + (2 + ctx.length + msg.length))) ∗
     HeapAt offF ∗ (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗ (0x1244662#64 ↦ₛ r) ∗
     (0x1244672#64 ↦ₛ sigF) ∗ ((0x1244672#64 + BitVec.ofNat 64 (16 * ka)) ↦ₛ htsig) ∗
     (0x1244642#64 ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
     stackFrameAt s2.sp 1968 ∗ F)
    r30 post hpc2 hrun2 hal2
    (by rw [hr2 23#5 (by simp [KCtx]), hx23]) h24_2
    (by rw [hr2 25#5 (by simp [KCtx]), hx25]) h27_2
    (by rw [hr2 28#5 (by simp [KCtx]), hx28]) ?_)
  · simp only [hsf1, ← hsp2, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
    ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 hlr3 a0 a1 a2 a3 a4 a5 a6 a23 a25 a28 a29 hka_keep
  rw [← root16_bytes c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15]
  have hsf2 : stackFrameAt s2.sp 1968 =
      (stackFrameAt s2.sp 720 ∗ stackFrameAt (s2.sp - BitVec.ofNat 64 720) 1248) :=
    stackFrameAt_split s2.sp 720 1248
  rw [hsf2, ← hsp3]
  refine sepWP_of_pre_eq ?_ (call_hmsg hhm s3 (s3.sp + 88#64) 0x1244662#64 0x1244642#64
    0x1244652#64 (0x244638#64 + BitVec.ofNat 64 pOff) r seed
    [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
    (wcBytes msg ctx) m offF hr hseed (by simp) (by simp; omega) hm0 (by omega)
    (Saved (s3.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
     ((P + 8#64) ↦₆₄ BitVec.ofNat 64 m) ∗ ((P + 16#64) ↦₃₂ BitVec.ofNat 32 h) ∗
     ((s3.sp + 64#64) ↦₆₄ BitVec.ofNat 64 capF) ∗
     ((s3.sp + 72#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗
     ((s3.sp + 80#64) ↦₆₄ BitVec.ofNat 64 (2 + ctx.length + msg.length)) ∗
     ((s3.sp + 16#64) ↦₆₄ w0) ∗ ((s3.sp + 24#64) ↦₆₄ w1) ∗
     ((s3.sp + 32#64) ↦₃₂ BitVec.zeroExtend 32 (c5 ++ c4)) ∗
     ((s3.sp + 36#64) ↦₃₂ BitVec.zeroExtend 32 (c7 ++ c6)) ∗
     ((s3.sp + 40#64) ↦₆₄ BitVec.zeroExtend 64 (c1 ++ c0)) ∗
     ((s3.sp + 48#64) ↦₆₄ BitVec.zeroExtend 64 (c3 ++ c2)) ∗
     ((s3.sp + 56#64) ↦₃₂ BitVec.zeroExtend 32 (c13 ++ c12)) ∗
     ((s3.sp + 60#64) ↦₃₂ BitVec.zeroExtend 32 (c15 ++ c14)) ∗
     ForsTyp ∗ TreeTyp ∗
     ((s3.sp + 112#64) ↦₆₄ u0) ∗ ((s3.sp + 120#64) ↦₆₄ u1) ∗ ((s3.sp + 128#64) ↦₃₂ u2) ∗
     ((s3.sp + 132#64) ↦₃₂ u3) ∗ ((s3.sp + 136#64) ↦₃₂ u4) ∗ (s3.sp ↦₆₄ u5) ∗
     memRegion (s3.sp + 144#64) 16 ∗ memRegion (s3.sp + 160#64) 16 ∗
     memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
     memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + (2 + ctx.length + msg.length)))
       (offF - (pOff + (2 + ctx.length + msg.length))) ∗
     (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗
     (0x1244672#64 ↦ₛ sigF) ∗ ((0x1244672#64 + BitVec.ofNat 64 (16 * ka)) ↦ₛ htsig) ∗
     Tables ∗ Thash16.Tables2 ∗
     stackFrameAt (s3.sp - BitVec.ofNat 64 720) 1248 ∗ F)
    0x232ac8#64 r30 post hpc3 hrun3 hal3 hlr3 (by rw [a0, hsp3]) a1 a2 a3 a4 a5
    (by rw [a6, wcBytes_length]) ?_)
  · simp only [sepConj_assoc]; ac_rfl
  intro s4 hpc4 hrun4 hal4 hsp4 hcs4
  rcases hcs4 with ⟨c4_19, c4_20, c4_21, c4_22, c4_23, c4_24, c4_25, c4_26, c4_27, c4_28, c4_29, c4_v⟩
  rw [← hsp3, ← hsp4] at hsf2
  have hka_eq' : ∀ r ∈ KA, s3.readReg64 (.gpr r) = s2.readReg64 (.gpr r) := hka_keep.1
  refine sepWP_of_pre_eq ?_ (vtail hf hx s4 P (0x244638#64 + BitVec.ofNat 64 offF)
    w0 w1 u0 u1 u5 u2 u3 u4 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30
    (digF r seed [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]
      (wcBytes msg ctx) m)
    sigF seed htsig c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
    m h hp a k (16 * ka) sl d (offF + m)
    (Xpk16.finishRef_length _ _ _) hsigF (by rw [hka_eq]; exact Nat.le_refl _) hseed hhp hh hak ha0 ha hk0 hk htb hlb
    hm hm32 hhd hp0 hp32 (by omega) hsl64 hKa hfs32 hd0 hd (by omega) hsig (by omega)
    (((s4.sp + 88#64) ↦₆₄ BitVec.ofNat 64 m) ∗
     ((s4.sp + 64#64) ↦₆₄ BitVec.ofNat 64 capF) ∗
     ((s4.sp + 72#64) ↦₆₄ (0x244638#64 + BitVec.ofNat 64 pOff)) ∗
     ((s4.sp + 80#64) ↦₆₄ BitVec.ofNat 64 (2 + ctx.length + msg.length)) ∗
     memRegion (0x244638#64 + BitVec.ofNat 64 off0) (pOff - off0) ∗
     ((0x244638#64 + BitVec.ofNat 64 pOff) ↦ₛ wcBytes msg ctx) ∗
     memRegion (0x244638#64 + BitVec.ofNat 64 (pOff + (2 + ctx.length + msg.length)))
       (offF - (pOff + (2 + ctx.length + msg.length))) ∗
     (msgp ↦ₛ msg) ∗ (ctxp ↦ₛ ctx) ∗
     ((P + 8#64) ↦₆₄ BitVec.ofNat 64 m) ∗
     (0x1244662#64 ↦ₛ r) ∗
     (0x1244652#64 ↦ₛ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15]) ∗
     F)
    post hpc4 hrun4 hal4
    (by rw [c4_27, hka_eq' 27#5 (by simp [KA]), h27_2])
    (by rw [c4_22, hka_eq' 22#5 (by simp [KA]), hr2 22#5 (by simp [KCtx]), hx22])
    (by rw [c4_21, hka_eq' 21#5 (by simp [KA]), hr2 21#5 (by simp [KCtx]), hx21])
    (by rw [c4_19, hka_eq' 19#5 (by simp [KA]), hr2 19#5 (by simp [KCtx]), hx19])
    (by rw [c4_23, a23])
    (by rw [c4_24, hka_eq' 24#5 (by simp [KA]), h24_2, hsl])
    (by rw [c4_25, a25])
    (by rw [c4_26, hka_eq' 26#5 (by simp [KA]), hr2 26#5 (by simp [KCtx]), hx26])
    (by rw [c4_20, hka_eq' 20#5 (by simp [KA]), hr2 20#5 (by simp [KCtx]), hx20])
    (by rw [show Reg.gpr 29#5 = Reg.fp from rfl, c4_29, a29])
    (by rw [c4_28, a28]) ?_)
  · simp only [digF, hsf2, BitVec.add_assoc, BitVec.reduceAdd, ← hsp4, sepConj_assoc]
    ac_rfl
  intro s' hpc' hrun' hsp' h0 e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 hv4 off' o1 o2
  have hsp_eq : s4.sp = s.sp := by rw [hsp4, hsp3, hsp2, hsp1]
  rw [hsp_eq] at hsp' ⊢
  have hv_all : calleeSavedVRegs s' = calleeSavedVRegs s := by
    rw [hv4, c4_v, hka_keep.2.2, c2_v, hkctx.2.2]
  refine cast (congrArg (post s') ?_) (hnext s' hpc' hrun' hsp' h0 e19 e20 e21 e22 e23 e24 e25 e26
    e27 e28 e29 hv_all capF pOff offF off' hp1 hp2 hp4 o1 o2)
  simp only [sepConj_assoc]

end Harness.Shake.Vfy16
