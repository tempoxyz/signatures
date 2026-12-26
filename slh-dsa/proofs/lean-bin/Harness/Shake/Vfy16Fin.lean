/-
`slh_verify_with::<Shake, 16>` from `fors_pk_from_sig`'s return (`0x232bcc`) to its own return: the
hypertree loop, the compare with `PK.root`, the epilogue.
-/
import Harness.Shake.Vfy16Pro
import Harness.Shake.Vfy16Init
import Harness.Shake.Vfy16Cmp
import Harness.Shake.Ht16Loop
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Xmss16 Harness.Alloc

namespace Harness.Shake.Vfy16

arm64_proof_prelude

/-- The root's halfwords as spilled at `sp + 0x10 .. sp + 0x40`. -/
abbrev Halves (sp : BitVec 64) (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8) :
    SepProp :=
  ((sp + 16#64) ↦₆₄ BitVec.zeroExtend 64 (c9 ++ c8)) ∗
  ((sp + 24#64) ↦₆₄ BitVec.zeroExtend 64 (c11 ++ c10)) ∗
  ((sp + 32#64) ↦₃₂ BitVec.zeroExtend 32 (c5 ++ c4)) ∗
  ((sp + 36#64) ↦₃₂ BitVec.zeroExtend 32 (c7 ++ c6)) ∗
  ((sp + 40#64) ↦₆₄ BitVec.zeroExtend 64 (c1 ++ c0)) ∗
  ((sp + 48#64) ↦₆₄ BitVec.zeroExtend 64 (c3 ++ c2)) ∗
  ((sp + 56#64) ↦₃₂ BitVec.zeroExtend 32 (c13 ++ c12)) ∗
  ((sp + 60#64) ↦₃₂ BitVec.zeroExtend 32 (c15 ++ c14))

theorem fold_len (seed htsig : List (BitVec 8)) (hp X : Nat) :
    ∀ (js : List Nat) (st : List (BitVec 8) × Nat × Nat), st.1.length = 16 →
      (js.foldl (Ht16.htStep seed htsig hp X) st).1.length = 16
  | [], _, h => h
  | j :: js, st, _ => by
    rw [List.foldl_cons]
    exact fold_len seed htsig hp X js _ (Xpk16.rootP_length _ _ _ _ _ _ _)

set_option maxHeartbeats 64000000 in
/-- `0x232bcc` to the return: `d > 0` layers, then `x0 = 1` exactly when the last node is
`PK.root`. -/
theorem vfin (hx : subroutine_ok Harness.Text.textProg 0x22c650#64 Xpk16.xpk16Spec)
    (s : State) (r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 w : BitVec 64)
    (seed htsig node : List (BitVec 8)) (hseed : seed.length = 16) (hnode : node.length = 16)
    (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : BitVec 8)
    (d X R hp t l fs off0 off : Nat)
    (hd0 : 0 < d) (hd : d < 2 ^ 32) (hXd : d * X ≤ R) (hR64 : R < 2 ^ 64)
    (hsig : d * X ≤ htsig.length) (hX : X = 560 + 16 * hp) (hp0 : 0 < hp) (hp32 : hp ≤ 32)
    (ht : t < 2 ^ 64) (hl : l < 2 ^ 32) (hoff1 : off0 ≤ off) (hoff2 : off + 1200 * d ≤ 0x1000000)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232bcc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 hp)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 X)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 fs)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 t)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 d)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 l)
    (hx28 : s.readReg64 (.gpr 28#5) = 18446744073709551615#64 <<< ((BitVec.ofNat 64 hp).toNat % 64))
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 R)
    (hnext : ∀ s' : State, s'.pc = r30 → s'.status = .Running → s'.sp = s.sp + 272#64 →
      s'.readReg64 (.gpr 0#5) =
        (if ((List.range' 0 d).foldl (Ht16.htStep seed htsig hp X) (node, t, l)).1 =
            [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15] then 1#64
          else 0#64) →
      s'.readReg64 (.gpr 19#5) = r19 → s'.readReg64 (.gpr 20#5) = r20 →
      s'.readReg64 (.gpr 21#5) = r21 → s'.readReg64 (.gpr 22#5) = r22 →
      s'.readReg64 (.gpr 23#5) = r23 → s'.readReg64 (.gpr 24#5) = r24 →
      s'.readReg64 (.gpr 25#5) = r25 → s'.readReg64 (.gpr 26#5) = r26 →
      s'.readReg64 (.gpr 27#5) = r27 → s'.readReg64 (.gpr 28#5) = r28 →
      s'.readReg64 (.gpr 29#5) = r29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      ∀ off' : Nat, off ≤ off' → off' ≤ off + 1200 * d →
      post s' (Saved (s.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
        (s.sp ↦₃₂ BitVec.ofNat 32 (0 + d - 1)) ∗ ((s.sp + 4#64) ↦₃₂ w.extractLsb' 32 32) ∗
        ((s.sp + 144#64) ↦ₛ ((List.range' 0 d).foldl (Ht16.htStep seed htsig hp X) (node, t, l)).1) ∗
        memRegion (s.sp + 160#64) 16 ∗ Ht16.Used off0 off' ∗
        Ht16.Inv s.sp (0x1244672#64 + BitVec.ofNat 64 fs) seed htsig ∗
        Halves s.sp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 ∗ F)) :
    SepWP Harness.Text.textProg r30 s
      (Saved (s.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
        (s.sp ↦₆₄ w) ∗ ((s.sp + 144#64) ↦ₛ node) ∗ memRegion (s.sp + 160#64) 16 ∗
        Ht16.Used off0 off ∗ Ht16.Inv s.sp (0x1244672#64 + BitVec.ofNat 64 fs) seed htsig ∗
        Halves s.sp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 ∗ F) post := by
  refine vinit s d fs hp l hd0 hd (by omega) hl _ _ post hpc hrun hal hx19 hx23 hx26 hx27 hx28 ?_
  intro s1 hpc1 hrun1 hal1 hsp1 g2 g21 g22 g23 g25 g27 g28 hk1
  rw [pointsTo64_split32 s.sp w, ← hsp1]
  refine sepWP_of_pre_eq ?_ (Ht16.vloop hx s1 (0x1244672#64 + BitVec.ofNat 64 fs) seed
    htsig node (w.extractLsb' 0 32) hseed hnode 0 d d X R hp t l off0 off hd0 (by omega) hd hXd hR64
    hsig hX hp0 hp32 ht hoff1 hoff2
    (((s1.sp + 4#64) ↦₃₂ w.extractLsb' 32 32) ∗
      Saved (s1.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗
      Halves s1.sp c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 ∗ F)
    r30 post hpc1 hrun1 hal1 (by rw [hk1.1 20#5 (by decide), hx20])
    (by rw [g22]; simp) g25 (by rw [hk1.1 29#5 (by decide), hx29]) g23
    (by rw [hk1.1 19#5 (by decide), hx19]) g2 (by rw [hk1.1 24#5 (by decide), hx24])
    (by rw [g21, hsp1]) g27 g28 (by rw [hk1.1 26#5 (by decide), hx26]) ?_)
  · ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 hk2 off' h1 h2
  have hfin := fold_len seed htsig hp X (List.range' 0 d) (node, t, l) hnode
  rw [← hsp2]
  refine sepWP_of_pre_eq ?_ (vcmp s2 _ hfin c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
    ((s2.sp ↦₃₂ BitVec.ofNat 32 (0 + d - 1)) ∗ memRegion (s2.sp + 160#64) 16 ∗ Ht16.Used off0 off' ∗
      Ht16.Inv s2.sp (0x1244672#64 + BitVec.ofNat 64 fs) seed htsig ∗
      ((s2.sp + 4#64) ↦₃₂ w.extractLsb' 32 32) ∗
      Saved (s2.sp + 272#64) r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30 ∗ F)
    r30 post hpc2 hrun2 hal2 ?_)
  · simp only [Halves, sepConj_assoc]; ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 h0 hk3
  rw [← hsp3]
  refine sepWP_of_pre_eq ?_ (vepi s3 r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29 r30
    (((s3.sp + 16#64) ↦₆₄ BitVec.zeroExtend 64 (c9 ++ c8)) ∗
     ((s3.sp + 24#64) ↦₆₄ BitVec.zeroExtend 64 (c11 ++ c10)) ∗
     ((s3.sp + 32#64) ↦₃₂ BitVec.zeroExtend 32 (c5 ++ c4)) ∗
     ((s3.sp + 36#64) ↦₃₂ BitVec.zeroExtend 32 (c7 ++ c6)) ∗
     ((s3.sp + 40#64) ↦₆₄ BitVec.zeroExtend 64 (c1 ++ c0)) ∗
     ((s3.sp + 48#64) ↦₆₄ BitVec.zeroExtend 64 (c3 ++ c2)) ∗
     ((s3.sp + 56#64) ↦₃₂ BitVec.zeroExtend 32 (c13 ++ c12)) ∗
     ((s3.sp + 60#64) ↦₃₂ BitVec.zeroExtend 32 (c15 ++ c14)) ∗
     ((s3.sp + 144#64) ↦ₛ ((List.range' 0 d).foldl (Ht16.htStep seed htsig hp X) (node, t, l)).1) ∗
     (s3.sp ↦₃₂ BitVec.ofNat 32 (0 + d - 1)) ∗ memRegion (s3.sp + 160#64) 16 ∗ Ht16.Used off0 off' ∗
     Ht16.Inv s3.sp (0x1244672#64 + BitVec.ofNat 64 fs) seed htsig ∗
     ((s3.sp + 4#64) ↦₃₂ w.extractLsb' 32 32) ∗ F)
    post hpc3 hrun3 hal3 ?_)
  · ac_rfl
  intro s4 hpc4 hrun4 hsp4 h0' e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29 hv4
  have hs : s3.sp = s.sp := by rw [hsp3, hsp2, hsp1]
  refine cast (congrArg (post s4) ?_) (hnext s4 hpc4 hrun4 (by rw [hsp4, hs])
    (by rw [h0', h0]) e19 e20 e21 e22 e23 e24 e25 e26 e27 e28 e29
    (by rw [hv4, hk3.2.2, hk2.2.2, hk1.2.2]) off' h1 h2)
  rw [hs]; simp only [Halves, sepConj_assoc]; ac_rfl

end Harness.Shake.Vfy16
