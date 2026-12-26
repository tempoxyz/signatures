/-
slh_sign_internal_with::<Shake, 16> (0x22a0e8): the pieces chained into one proof.
-/
import Harness.Shake.Sign16Ok
import Harness.Shake.Sign16Head
import Harness.Shake.Sign16Blk2
import Harness.Shake.Sign16Blk3
import Harness.Shake.Sign16B2bTop
import Harness.Shake.Sign16FGo
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Alloc Harness.Sponge.Finish
  Harness.Adrs

namespace Harness.Shake.Sign16

arm64_proof_prelude

/-- The FORS public key `fors_pk_from_sig` returns. -/
abbrev mPK (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (typ kp : BitVec 32)
    (sig bytes : List (BitVec 8)) (a k : Nat) : List (BitVec 8) :=
  Sponge.finishRef (Fpk16.rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a k) a k).1
    (Fpk16.rootsSt seed layer tree typ kp sig (Fpk16.digits bytes a k) a k).2 16

/-- The hypertree signature, layers `0..d`. -/
abbrev mHT (seed sk : List (BitVec 8)) (hp d : Nat) (pk : List (BitVec 8)) (t leaf : Nat) :
    List (BitVec 8) :=
  ((List.range' 0 d).foldl (Sig16.htStepS seed sk hp) ([], pk, t, leaf)).1

/-- What `sign16_4ec` leaves at ret (below the saved registers). -/
abbrev mOut (sp outp : BitVec 64) (RF ht : List (BitVec 8)) (R fs : List (BitVec 8))
    (fp : BitVec 64) (offB capJ' : Nat) (ptrJ' : BitVec 64) (Rest : SepProp) : SepProp :=
  ((sp + 656#64) ↦₆₄ BitVec.ofNat 64 (rnc1 RF.length ht.length RF.length)) ∗
  ((sp + 664#64) ↦₆₄ newPtr1 (offB + 32 + fs.length)) ∗
  (outp ↦₆₄ BitVec.ofNat 64 (rnc1 RF.length ht.length RF.length)) ∗
  ((outp + 8#64) ↦₆₄ newPtr1 (offB + 32 + fs.length)) ∗
  ((outp + 16#64) ↦₆₄ BitVec.ofNat 64 (RF.length + ht.length)) ∗
  ((newPtr1 (offB + 32 + fs.length) ↦ₛ (RF ++ ht)) ∗
   memRegion (newPtr1 (offB + 32 + fs.length) + BitVec.ofNat 64 (RF.length + ht.length))
     (rnc1 RF.length ht.length RF.length - (RF.length + ht.length)) ∗
   HeapAt (offB + 32 + fs.length + rnc1 RF.length ht.length RF.length) ∗
   (fp ↦ₛ fs) ∗ ((sp + 208#64) ↦ₛ R) ∗
   VJ (sp + 312#64) capJ' ptrJ' ht ∗
   ((sp + 328#64) ↦₆₄ BitVec.ofNat 64 ht.length) ∗
   ((sp + 40#64) ↦₆₄ outp) ∗ stackFrameAt sp 112 ∗
   (((sp + 672#64) ↦₆₄ BitVec.ofNat 64 RF.length) ∗
    (newPtr1 (offB + 16) ↦ₛ RF) ∗ (newPtr1 offB ↦ₛ R) ∗ Rest))

theorem acB1 (pk md fs seed l0 hi at_ T T2 rc hj H sf1 c312 c320 c328 c336 c344 p56 prm o48 u24 u32
    z64 hp72 tg t152 z160 w168 sk176 m352 z376 z384 z392 m400 cl416 m448 m656 TT r208 o40 sv q0 q1
    q2 sfR F : SepProp) :
    (pk ∗ md ∗ fs ∗ seed ∗ (l0 ∗ hi) ∗ at_ ∗ T ∗ T2 ∗ rc ∗ hj ∗ H ∗ sf1 ∗
      (c312 ∗ c320 ∗ c328 ∗ c336 ∗ c344 ∗ p56 ∗ prm ∗ o48 ∗ u24 ∗ u32 ∗ z64 ∗ hp72 ∗ tg ∗ t152 ∗
       z160 ∗ w168 ∗ sk176 ∗ m352 ∗ z376 ∗ z384 ∗ z392 ∗ m400 ∗ cl416 ∗ m448 ∗ m656 ∗ TT ∗ r208 ∗
       o40 ∗ sv ∗ q0 ∗ q1 ∗ q2 ∗ sfR ∗ F)) =
    (pk ∗ c312 ∗ c320 ∗ c328 ∗ c336 ∗ c344 ∗ p56 ∗ prm ∗ o48 ∗ u24 ∗ u32 ∗ l0 ∗ z64 ∗ hp72 ∗ tg ∗
      t152 ∗ z160 ∗ w168 ∗ sk176 ∗ seed ∗ m352 ∗ z376 ∗ z384 ∗ z392 ∗ m400 ∗ cl416 ∗ m448 ∗ m656 ∗
      T ∗ T2 ∗ TT ∗ rc ∗ H ∗ (sf1 ∗ sfR) ∗ r208 ∗ fs ∗ o40 ∗ sv ∗ q0 ∗ q1 ∗ q2 ∗
      (md ∗ hi ∗ at_ ∗ hj ∗ F)) := by
  ac_rfl

set_option maxHeartbeats 32000000 in
/-- 0x22a4bc to ret: `fors_pk_from_sig`, then `sign16_4ec`. -/
theorem sign16_4bc (hfpk : subroutine_ok Harness.Text.textProg 0x22b864#64 Fpk16.fpk16Spec)
    (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 Start16.start16Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x217d2c#64 WDig16.wdig16Spec)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x22c1d8#64 (Xmss16.xmss16Spec z))
    (hxpk : subroutine_ok Harness.Text.textProg 0x22c650#64 Xpk16.xpk16Spec)
    (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (k hp N W : Nat) (mask : BitVec 64) (hd : k + 1 < 2 ^ 32) (hp0 : 0 < hp) (hp32 : hp < 32)
    (hN : 1968 ≤ N) (hNf : Xmss16.frameN hp ≤ N) (hN64 : N < 2 ^ 64)
    (hmask : mask = BitVec.ofNat 64 (2 ^ hp - 1))
    (hW : 2500 + 6 * (560 + 16 * hp) + 2 * ((k + 1) * (560 + 16 * hp)) ≤ W)
    (hlen : (k + 1) * (560 + 16 * hp) < 2 ^ 23)
    (s : State) (P : BitVec 64) (n m h a kf : Nat)
    (ha0 : 0 < a) (ha : a < 24) (hk0 : 0 < kf) (hk : kf < 2 ^ 20)
    (md : BitVec 64) (bytes : List (BitVec 8))
    (hL : (a * kf + 7) / 8 ≤ bytes.length) (hbl : bytes.length < 2 ^ 32)
    (hka : kf * 2 ^ a ≤ 2 ^ 32)
    (layer : BitVec 32) (tree : BitVec 64) (typ kp w2 w3 : BitVec 32)
    (t leaf off : Nat) (o : BitVec 32)
    (c0 c1 c2 c3 c4 u0 u1 y0 z0 z1 z2 z3 z4 w o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (R fs : List (BitVec 8)) (hR : R.length = 16) (hfs : 16 ≤ fs.length)
    (hsig : 16 * (kf * (a + 1)) ≤ fs.length)
    (hfs' : fs.length < 2 ^ 23) (fp outp q0 q1 q2 : BitVec 64)
    (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (ht : t < 2 ^ 64) (hleaf : leaf < 2 ^ 32)
    (hoff : off + 24 * kf + 48 + (k + 1) * W + 3 * fs.length + (k + 1) * (560 + 16 * hp) + 72 ≤
      0x1000000)
    (hpc : s.pc = 0x22a4bc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 leaf)
    (hx21 : s.readReg64 (.gpr 21#5) = ~~~mask)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 fs.length)
    (hx24 : s.readReg64 (.gpr 24#5) = fp)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 kf)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 a)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 bytes.length)
    (hx28 : s.readReg64 (.gpr 28#5) = md)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 hp)
    (hfin : ∀ (capJ' : Nat) (ptrJ' : BitVec 64) (offB : Nat) (Rest : SepProp) (s' : State),
      off ≤ offB → offB ≤ off + 24 * kf + 48 + (k + 1) * W →
      s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 960#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Xmss16.Saved (s.sp + 960#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
        mOut s.sp outp (R ++ fs)
          (mHT seed sk hp (k + 1) (mPK seed layer tree typ kp fs bytes a kf) t leaf) R fs fp offB
          capJ' ptrJ' Rest)) :
    SepWP Harness.Text.textProg x30 s
      (memRegion (s.sp + 296#64) 16 ∗ (md ↦ₛ bytes) ∗ (fp ↦ₛ fs) ∗
       ((s.sp + 280#64) ↦ₛ seed) ∗ (s.sp ↦₆₄ y0) ∗ At (s.sp + 248#64) layer tree typ kp w2 w3 ∗
       Tables ∗ Thash16.Tables2 ∗ rc ∗ HeapAt off ∗ stackFrameAt s.sp 1968 ∗
       (((s.sp + 312#64) ↦₆₄ c0) ∗ ((s.sp + 320#64) ↦₆₄ c1) ∗
       ((s.sp + 328#64) ↦₆₄ c2) ∗ ((s.sp + 336#64) ↦₆₄ c3) ∗ ((s.sp + 344#64) ↦₆₄ c4) ∗
       ((s.sp + 56#64) ↦₆₄ P) ∗ Vfy16.Prm P n m h (k + 1) hp a kf ∗ ((s.sp + 48#64) ↦₃₂ o) ∗
       ((s.sp + 24#64) ↦₆₄ u0) ∗ ((s.sp + 32#64) ↦₆₄ u1) ∗
       ((s.sp + 64#64) ↦₆₄ z3) ∗ ((s.sp + 72#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       TabG s.sp ∗ ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 t) ∗ ((s.sp + 160#64) ↦₆₄ z4) ∗
       ((s.sp + 168#64) ↦₆₄ w) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗
       memRegion (s.sp + 352#64) 24 ∗ ((s.sp + 376#64) ↦₆₄ z0) ∗ ((s.sp + 384#64) ↦₆₄ z1) ∗
       ((s.sp + 392#64) ↦₆₄ z2) ∗ memRegion (s.sp + 400#64) 16 ∗
       Xmss16.Cells (s.sp + 416#64) o0 o1 o2 o3 o4 o5 ∗ memRegion (s.sp + 448#64) 208 ∗
       memRegion (s.sp + 656#64) 208 ∗ Xmss16.TreeTyp ∗
       ((s.sp + 208#64) ↦ₛ R) ∗ ((s.sp + 40#64) ↦₆₄ outp) ∗
       Xmss16.Saved (s.sp + 960#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
       (outp ↦₆₄ q0) ∗ ((outp + 8#64) ↦₆₄ q1) ∗ ((outp + 16#64) ↦₆₄ q2) ∗
       stackFrameAt (s.sp - BitVec.ofNat 64 1968) (N - 1968) ∗ F)) post := by
  refine fpkCall29 hfpk s md fp y0 bytes fs seed layer tree typ kp w2 w3 a kf off ha0 ha hk0 hk
    (by omega) hL hbl hka hsig (by omega) hseed _ x30 post hpc hrun hal hx22 hx24 hx25 hx26 hx27
    hx28 ?_
  intro sf off' ho1 ho2 ho3 hpcf hrunf half hspf h19 kf29
  have hpk : (mPK seed layer tree typ kp fs bytes a kf).length = 16 := Xpk16.finishRef_length _ _ _
  refine sepWP_of_pre_eq ?_ (sign16_4ec hdr hmc h16 hwd hxn hxpk seed sk hseed hsk k hp N W mask
    hd hp0 hp32 (by omega) hNf hN64 hmask hW hlen sf P n m h a kf
    (mPK seed layer tree typ kp fs bytes a kf) hpk t leaf off'
    ((s.sp + 248#64).extractLsb' 0 32) o c0 c1 c2 c3 c4 u0 u1 z0 z1 z2 z3 z4 w o0 o1 o2 o3 o4 o5
    R fs hR hfs hfs' fp outp q0 q1 q2 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
    ((md ↦ₛ bytes) ∗ ((s.sp + 4#64) ↦₃₂ (s.sp + 248#64).extractLsb' 32 32) ∗
      At (s.sp + 248#64) layer tree typ kp w2 w3 ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off) (off' - off) ∗ F)
    post ht hleaf (by omega) hpcf hrunf half (by rw [h19, hspf])
    (by rw [kf29.1 20#5 (by decide), hx20]) (by rw [kf29.1 21#5 (by decide), hx21])
    (by rw [kf29.1 22#5 (by decide), hx22]) (by rw [kf29.1 24#5 (by decide), hx24])
    (by rw [kf29.1 29#5 (by decide), hx29]) ?_)
  · rw [hspf, pointsTo64_split32 s.sp, sfN_split s.sp N 1968 hN hN64]
    exact (acB1 ..).symm
  · intro capJ' ptrJ' offB Rest s' g1 g2 gpc grun gsp g19 g20 g21 g22 g23 g24 g25 g26 g27 g28 g29 gv
    rw [hspf] at gsp ⊢
    exact hfin capJ' ptrJ' offB Rest s' (by omega) (by omega) gpc grun gsp g19 g20 g21 g22 g23 g24
      g25 g26 g27 g28 g29 (gv.trans kf29.2.2)


theorem b2_length (x : List (BitVec 8)) (b : Nat) :
    ∀ out inp bits total, (Spec.base2bGo x b out inp bits total).length = out := by
  intro out
  induction out with
  | zero => intros; rfl
  | succ o ih => intros; simp [Spec.base2bGo, ih]

theorem b2_lt (x : List (BitVec 8)) (b : Nat) :
    ∀ out inp bits total, ∀ v ∈ Spec.base2bGo x b out inp bits total, v < 2 ^ b := by
  intro out
  induction out with
  | zero => intro _ _ _ v hv; simp [Spec.base2bGo] at hv
  | succ o ih =>
    intro inp bits total v hv
    simp only [Spec.base2bGo, List.mem_cons] at hv
    rcases hv with hv | hv
    · rw [hv]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact ih _ _ _ _ hv

theorem forsSigF_length (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (kp ty kq : BitVec 32) (n : Nat) (ds : List Nat) :
    ∀ i m, (forsSigF seed sk layer tree kp ty kq n ds i m).length = m * (16 + 16 * (n + 1))
  | _, 0 => by simp [forsSigF]
  | i, m + 1 => by
    rw [forsSigF, List.length_append, List.length_append, skV_length, authPathF_length,
      forsSigF_length seed sk layer tree kp ty kq n ds (i + 1) m, Nat.add_mul, Nat.one_mul]
    generalize m * (16 + 16 * (n + 1)) = X
    omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 16000000 in
/-- `0x22a6cc → 0x22a4bc`: the FORS digits (`base_2b`) and the FORS signature. -/
theorem sign16_fg (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 growOneSpec)
    (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk)
    (hth : subroutine_ok Harness.Text.textProg 0x22b568#64 Thash16.thash16Spec)
    (hfn : ∀ z, subroutine_ok Harness.Text.textProg 0x22b754#64 (Fors16.fors16Spec z))
    (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (md : BitVec 64) (bytes : List (BitVec 8)) (n m off : Nat) (hn : n + 1 < 24)
    (hbl : bytes.length < 2 ^ 32) (hk : m + 1 < 2 ^ 20)
    (hL : ((n + 1) * (m + 1) + 7) / 8 ≤ bytes.length) (hka : (m + 1) * 2 ^ (n + 1) ≤ 2 ^ 32)
    (hoff : off + 24 * (m + 1) + 48 + 4 * ((m + 1) * (16 + 16 * (n + 1))) ≤ 0x1000000)
    (s : State) (tree u32 u48 w0 v0 v1 v2 v3 v4 v6 v29 r w20 w21 : BitVec 64)
    (layer typ kq w2 w3 v5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a6cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = w20) (hx21 : s.readReg64 (.gpr 21#5) = w21)
    (hx24 : s.readReg64 (.gpr 24#5) = r)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (m + 1))
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (n + 1))
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 bytes.length)
    (hx28 : s.readReg64 (.gpr 28#5) = md)
    (hnext : ∀ (s' : State) (cap' : Nat) (ptr' dp : BitVec 64) (off0' off' : Nat) (Lft : SepProp),
      off ≤ off0' → off0' ≤ off + 24 * (m + 1) + 48 →
      VIo off0' cap' ((m + 1) * (16 + 16 * (n + 1))) off' ptr' →
      s'.pc = 0x22a4bc#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 20#5) = w20 → s'.readReg64 (.gpr 21#5) = w21 →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ((m + 1) * (16 + 16 * (n + 1))) →
      s'.readReg64 (.gpr 24#5) = ptr' → s'.readReg64 (.gpr 29#5) = v29 →
      KeepRegsV [25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 48#64) ↦₆₄ w20) ∗ ((s.sp + 32#64) ↦₆₄ w21) ∗
         (memRegion (s.sp + 656#64) 28 ∗
          VMo (s.sp + 416#64) off0' cap' ptr' off'
            (forsSigF seed sk layer tree kq typ kq n (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0)
              0 (m + 1)) ∗
          ((s.sp + 432#64) ↦₆₄ BitVec.ofNat 64 ((m + 1) * (16 + 16 * (n + 1)))) ∗
          memRegion (s.sp + 376#64) 16 ∗
          ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗
          ((s.sp + 168#64) ↦₆₄ tree) ∗ ((s.sp + 160#64) ↦₃₂ kq) ∗
          Lft ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 5616 ∗
          At (s.sp + 448#64) layer tree typ kq w2 w3 ∗
          ((s.sp + 64#64) ↦₆₄ dp) ∗ ((s.sp + 72#64) ↦₆₄ v29) ∗ ((s.sp + 40#64) ↦₆₄ r) ∗
          (md ↦ₛ bytes) ∗ F)) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 32#64) ↦₆₄ u32) ∗ ((s.sp + 48#64) ↦₆₄ u48) ∗
       ((s.sp + 656#64) ↦₆₄ 0#64) ∗ ((s.sp + 664#64) ↦₆₄ 4#64) ∗ ((s.sp + 672#64) ↦₆₄ w0) ∗
       HeapAt off ∗ (md ↦ₛ bytes) ∗
       Xmss16.Cells (s.sp + 448#64) tree layer typ kq w2 w3 ∗
       ((s.sp + 416#64) ↦₆₄ v0) ∗ ((s.sp + 424#64) ↦₆₄ v1) ∗ ((s.sp + 432#64) ↦₆₄ v2) ∗
       ((s.sp + 40#64) ↦₆₄ v3) ∗ ((s.sp + 168#64) ↦₆₄ v4) ∗ ((s.sp + 160#64) ↦₃₂ v5) ∗
       ((s.sp + 64#64) ↦₆₄ v6) ∗ memRegion (s.sp + 680#64) 4 ∗ ((s.sp + 72#64) ↦₆₄ v29) ∗
       memRegion (s.sp + 376#64) 16 ∗ ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗
       Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 5616 ∗ F) post := by
  have hdl := b2_length bytes (n + 1) (m + 1) 0 0 0
  rw [sfN_split s.sp 5616 112 (by omega) (by omega)]
  refine sepWP_of_pre_eq ?_ (sb2b hgo md bytes (n + 1) (m + 1) off hn (by omega) hbl (by omega) hk
    (by omega) hL s w20 w21 u32 u48 w0
    (Xmss16.Cells (s.sp + 448#64) tree layer typ kq w2 w3 ∗
       ((s.sp + 416#64) ↦₆₄ v0) ∗ ((s.sp + 424#64) ↦₆₄ v1) ∗ ((s.sp + 432#64) ↦₆₄ v2) ∗
       ((s.sp + 40#64) ↦₆₄ v3) ∗ ((s.sp + 168#64) ↦₆₄ v4) ∗ ((s.sp + 160#64) ↦₃₂ v5) ∗
       ((s.sp + 64#64) ↦₆₄ v6) ∗ memRegion (s.sp + 680#64) 4 ∗ ((s.sp + 72#64) ↦₆₄ v29) ∗
       memRegion (s.sp + 376#64) 16 ∗ ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗
       Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt (s.sp - BitVec.ofNat 64 112) (5616 - 112) ∗ F)
    target post hpc hrun hal hx20 hx21 hx25 hx26 hx27 hx28 ?_)
  · ac_rfl
  intro s1 dp cap1 g1 off1 hok hpc1 hrun1 hal1 hsp1 h8 hk1
  have hds : ∀ j (h : j < (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0).length),
      (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0)[j] < 2 ^ (n + 1) :=
    fun j h => b2_lt _ _ _ _ _ _ _ (List.getElem_mem h)
  obtain ⟨o1, o2, o3, o4, o5⟩ := hok
  have hlo : off ≤ off1 := by rcases o5 with ⟨_, _, h, _⟩ | ⟨_, _, h⟩ <;> omega
  refine sepWP_of_pre_eq ?_ (forsGo hdr hmc hth hfn seed sk hseed hsk s1 dp tree v0 v1 v2 v3 v4 v6
    r (BitVec.ofNat 64 cap1) (BitVec.ofNat 64 (m + 1)) v29 w20 w21 layer typ kq w2 w3 v5
    (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0) n m off1 (by omega) (by omega) hds (by omega) hka
    (by omega)
    (memRegion (dp + BitVec.ofNat 64 (4 * (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0).length))
        (4 * cap1 - 4 * (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0).length) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off) g1 ∗ (md ↦ₛ bytes) ∗ F)
    target post hpc1 hrun1 hal1
    (by rw [hk1.1 24#5 (by decide), hx24]) (by rw [hk1.1 25#5 (by decide), hx25])
    (by rw [hk1.1 26#5 (by decide), hx26]) ?_)
  · rw [hsp1, sfN_split s.sp 5616 112 (by omega) (by omega)]
    simp only [VecMemS]
    ac_rfl
  intro s2 cap2 ptr2 off2 hvio hpc2 hrun2 hal2 hsp2 h19 h20 h21 h22 h23 h24 h29 hk2
  refine sepWP_of_pre_eq ?_ (hnext s2 cap2 ptr2 dp off1 off2
    ((dp ↦ₛ B2.enc (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0)) ∗
      memRegion (dp + BitVec.ofNat 64 (4 * (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0).length))
        (4 * cap1 - 4 * (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0).length) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 off) g1)
    hlo (by omega) hvio hpc2 hrun2 hal2 (hsp2.trans hsp1) h20 h21 h22 h24 h29
    ((KeepRegsV.mono (by simp [KbE]) hk1).trans hk2))
  rw [hsp1]
  ac_rfl


theorem fl_eq (m n : Nat) : (m + 1) * (16 + 16 * (n + 1)) = 16 * ((m + 1) * (n + 1 + 1)) := by
  rw [Nat.mul_left_comm]; congr 1; omega

theorem fl_pos (m n : Nat) : 1 ≤ (m + 1) * (n + 1 + 1) :=
  Nat.mul_le_mul (Nat.succ_le_succ (Nat.zero_le m)) (Nat.succ_le_succ (Nat.zero_le (n + 1)))

theorem sub2 (x : BitVec 64) :
    x - BitVec.ofNat 64 1968 - BitVec.ofNat 64 3648 = x - BitVec.ofNat 64 5616 := by
  rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl

theorem at28_ent (a t x : BitVec 64) (k w2 w3 : BitVec 32) (Rst : SepProp) :
    (((a ↦₆₄ t) ∗ ((a + 8#64) ↦₆₄ x) ∗ ((a + 16#64) ↦₃₂ k) ∗ ((a + 20#64) ↦₃₂ w2) ∗
      ((a + 24#64) ↦₃₂ w3)) ∗ Rst) ⊢ (memRegion a 28 ∗ Rst) := by
  refine sepConj_mono_left ?_
  rw [memRegion_split' (b := a) (N := 28) (n := 8) (k := 20) (b' := a + 8#64) rfl rfl (by omega),
    memRegion_split' (b := a + 8#64) (N := 20) (n := 8) (k := 12) (b' := a + 16#64) rfl
      (by rw [BitVec.add_assoc]; rfl) (by omega),
    memRegion_split' (b := a + 16#64) (N := 12) (n := 4) (k := 8) (b' := a + 20#64) rfl
      (by rw [BitVec.add_assoc]; rfl) (by omega),
    memRegion_split' (b := a + 20#64) (N := 8) (n := 4) (k := 4) (b' := a + 24#64) rfl
      (by rw [BitVec.add_assoc]; rfl) (by omega)]
  exact sepConj_mono (pointsTo64_entails_memRegion _ _) (sepConj_mono
    (pointsTo64_entails_memRegion _ _) (sepConj_mono (pointsTo32_entails_memRegion _ _)
      (sepConj_mono (pointsTo32_entails_memRegion _ _) (pointsTo32_entails_memRegion _ _))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 32000000 in
/-- `0x22a6cc → ret`: the FORS digits and signature, then the hypertree and the output. -/
theorem sign16_6cc (hgo : subroutine_ok Harness.Text.textProg 0x216818#64 growOneSpec)
    (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk)
    (hth : subroutine_ok Harness.Text.textProg 0x22b568#64 Thash16.thash16Spec)
    (hfn : ∀ z, subroutine_ok Harness.Text.textProg 0x22b754#64 (Fors16.fors16Spec z))
    (hfpk : subroutine_ok Harness.Text.textProg 0x22b864#64 Fpk16.fpk16Spec)
    (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 Start16.start16Spec)
    (hwd : subroutine_ok Harness.Text.textProg 0x217d2c#64 WDig16.wdig16Spec)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x22c1d8#64 (Xmss16.xmss16Spec z))
    (hxpk : subroutine_ok Harness.Text.textProg 0x22c650#64 Xpk16.xpk16Spec)
    (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (k hp N W : Nat) (mask : BitVec 64) (hd : k + 1 < 2 ^ 32) (hp0 : 0 < hp) (hp32 : hp < 32)
    (hN : 5616 ≤ N) (hNf : Xmss16.frameN hp ≤ N) (hN64 : N < 2 ^ 64)
    (hmask : mask = BitVec.ofNat 64 (2 ^ hp - 1))
    (hW : 2500 + 6 * (560 + 16 * hp) + 2 * ((k + 1) * (560 + 16 * hp)) ≤ W)
    (hlen : (k + 1) * (560 + 16 * hp) < 2 ^ 23)
    (P : BitVec 64) (pn pm h : Nat)
    (md : BitVec 64) (bytes : List (BitVec 8)) (n m off : Nat) (hn : n + 1 < 24)
    (hbl : bytes.length < 2 ^ 32) (hk : m + 1 < 2 ^ 20)
    (hL : ((n + 1) * (m + 1) + 7) / 8 ≤ bytes.length) (hka : (m + 1) * 2 ^ (n + 1) ≤ 2 ^ 32)
    (t leaf : Nat) (ht : t < 2 ^ 64) (hleaf : leaf < 2 ^ 32)
    (hoff : off + 48 * (m + 1) + 200 + 7 * ((m + 1) * (16 + 16 * (n + 1))) + (k + 1) * W +
      (k + 1) * (560 + 16 * hp) ≤ 0x1000000)
    (s : State) (tree u32 u48 w0 v0 v1 v2 v3 v4 v6 y0 c0 c1 c2 c3 c4 u24 z2 : BitVec 64)
    (layer typ kq w2 w3 v5 j440 j164 : BitVec 32)
    (R : List (BitVec 8)) (hR : R.length = 16) (outp q0 q1 q2 : BitVec 64)
    (x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a6cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = BitVec.ofNat 64 leaf)
    (hx21 : s.readReg64 (.gpr 21#5) = ~~~mask)
    (hx24 : s.readReg64 (.gpr 24#5) = outp)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (m + 1))
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (n + 1))
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 bytes.length)
    (hx28 : s.readReg64 (.gpr 28#5) = md)
    (hfin : ∀ (fp : BitVec 64) (capJ' : Nat) (ptrJ' : BitVec 64) (offB : Nat) (Rest : SepProp)
      (s' : State),
      s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 960#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → s'.readReg64 (.gpr 24#5) = x24 →
      s'.readReg64 (.gpr 25#5) = x25 → s'.readReg64 (.gpr 26#5) = x26 →
      s'.readReg64 (.gpr 27#5) = x27 → s'.readReg64 (.gpr 28#5) = x28 →
      s'.readReg64 (.gpr 29#5) = x29 → calleeSavedVRegs s' = calleeSavedVRegs s →
      post s' (Xmss16.Saved (s.sp + 960#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
        mOut s.sp outp
          (R ++ forsSigF seed sk layer tree kq typ kq n (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0)
            0 (m + 1))
          (mHT seed sk hp (k + 1)
            (mPK seed layer tree typ kq
              (forsSigF seed sk layer tree kq typ kq n (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0)
                0 (m + 1)) bytes (n + 1) (m + 1)) t leaf) R
          (forsSigF seed sk layer tree kq typ kq n (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0)
            0 (m + 1)) fp offB capJ' ptrJ' Rest)) :
    SepWP Harness.Text.textProg x30 s
      (((s.sp + 32#64) ↦₆₄ u32) ∗ ((s.sp + 48#64) ↦₆₄ u48) ∗
       ((s.sp + 656#64) ↦₆₄ 0#64) ∗ ((s.sp + 664#64) ↦₆₄ 4#64) ∗ ((s.sp + 672#64) ↦₆₄ w0) ∗
       HeapAt off ∗ (md ↦ₛ bytes) ∗
       Xmss16.Cells (s.sp + 448#64) tree layer typ kq w2 w3 ∗
       ((s.sp + 416#64) ↦₆₄ v0) ∗ ((s.sp + 424#64) ↦₆₄ v1) ∗ ((s.sp + 432#64) ↦₆₄ v2) ∗
       ((s.sp + 40#64) ↦₆₄ v3) ∗ ((s.sp + 168#64) ↦₆₄ v4) ∗ ((s.sp + 160#64) ↦₃₂ v5) ∗
       ((s.sp + 64#64) ↦₆₄ v6) ∗ memRegion (s.sp + 680#64) 4 ∗
       ((s.sp + 72#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
       memRegion (s.sp + 376#64) 16 ∗ ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗
       Tables ∗ Thash16.Tables2 ∗ rc ∗ stackFrameAt s.sp 5616 ∗
       (memRegion (s.sp + 296#64) 16 ∗ (s.sp ↦₆₄ y0) ∗ At (s.sp + 248#64) layer tree typ kq w2 w3 ∗
        ((s.sp + 312#64) ↦₆₄ c0) ∗ ((s.sp + 320#64) ↦₆₄ c1) ∗ ((s.sp + 328#64) ↦₆₄ c2) ∗
        ((s.sp + 336#64) ↦₆₄ c3) ∗ ((s.sp + 344#64) ↦₆₄ c4) ∗
        ((s.sp + 56#64) ↦₆₄ P) ∗ Vfy16.Prm P pn pm h (k + 1) hp (n + 1) (m + 1) ∗
        ((s.sp + 24#64) ↦₆₄ u24) ∗ TabG s.sp ∗ ((s.sp + 152#64) ↦₆₄ BitVec.ofNat 64 t) ∗
        memRegion (s.sp + 352#64) 24 ∗ ((s.sp + 392#64) ↦₆₄ z2) ∗ memRegion (s.sp + 400#64) 16 ∗
        ((s.sp + 440#64) ↦₃₂ j440) ∗ ((s.sp + 164#64) ↦₃₂ j164) ∗
        memRegion (s.sp + 476#64) 4 ∗ memRegion (s.sp + 480#64) 176 ∗
        memRegion (s.sp + 684#64) 180 ∗ Xmss16.TreeTyp ∗ ((s.sp + 208#64) ↦ₛ R) ∗
        Xmss16.Saved (s.sp + 960#64) x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 ∗
        (outp ↦₆₄ q0) ∗ ((outp + 8#64) ↦₆₄ q1) ∗ ((outp + 16#64) ↦₆₄ q2) ∗
        stackFrameAt (s.sp - BitVec.ofNat 64 5616) (N - 5616) ∗ F)) post := by
  have hfl := forsSigF_length seed sk layer tree kq typ kq n
    (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0) 0 (m + 1)
  have hfe := fl_eq m n
  have hfp := fl_pos m n
  refine sign16_fg hgo hdr hmc hth hfn seed sk hseed hsk md bytes n m off hn hbl hk hL hka
    (by omega) s tree u32 u48 w0 v0 v1 v2 v3 v4 v6 (BitVec.ofNat 64 hp) outp
    (BitVec.ofNat 64 leaf) (~~~mask) layer typ kq w2 w3 v5 _ x30 post hpc hrun hal hx20 hx21 hx24
    hx25 hx26 hx27 hx28 ?_
  intro s1 cap1 ptr1 dp off0' off1 Lft hlo hhi hvio hpc1 hrun1 hal1 hsp1 h20 h21 h22 h24 h29 hk1
  obtain ⟨i1, i2, i3, i4, i5, i6, i7, i8⟩ := hvio
  wp_reframe [memRegion (s.sp + 376#64) 16]
  refine Xmss16.sepWP_mem16 fun z0 z1 => ?_
  wp_reframe [(s.sp + 448#64) ↦₆₄ tree, (s.sp + 448#64 + 8#64) ↦₆₄ (typ ++ layer),
    (s.sp + 448#64 + 16#64) ↦₃₂ kq, (s.sp + 448#64 + 20#64) ↦₃₂ w2,
    (s.sp + 448#64 + 24#64) ↦₃₂ w3]
  refine SepWP.weaken_pre (at28_ent _ _ _ _ _ _ _) ?_
  refine SepWP.weaken_pre (Entails.of_eq ?_) (sign16_4bc hfpk hdr hmc h16 hwd hxn hxpk seed sk hseed hsk k hp N W mask
    hd hp0 hp32 (by omega) hNf hN64 hmask hW hlen s1 P pn pm h (n + 1) (m + 1) (by omega) hn
    (by omega) hk md bytes hL hbl hka layer tree typ kq w2 w3 t leaf off1
    ((BitVec.ofNat 64 leaf).extractLsb' 0 32) c0 c1 c2 c3 c4 u24 (~~~mask) y0 z0 z1 z2 dp
    (j164 ++ kq) tree (BitVec.ofNat 64 cap1) (ptr1.extractLsb' 0 32) (ptr1.extractLsb' 32 32)
    ((BitVec.ofNat 64 ((m + 1) * (16 + 16 * (n + 1)))).extractLsb' 0 32)
    ((BitVec.ofNat 64 ((m + 1) * (16 + 16 * (n + 1)))).extractLsb' 32 32) j440 R
    (forsSigF seed sk layer tree kq typ kq n (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0) 0 (m + 1))
    hR (by omega) (by omega) (by omega) ptr1 outp q0 q1 q2
    x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30
    (Lft ∗
      memRegion (ptr1 + BitVec.ofNat 64 (forsSigF seed sk layer tree kq typ kq n
        (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0) 0 (m + 1)).length)
        (cap1 - (forsSigF seed sk layer tree kq typ kq n
          (Spec.base2bGo bytes (n + 1) (m + 1) 0 0 0) 0 (m + 1)).length) ∗
      memRegion (newPtr1 off0') (off1 - off0' - cap1) ∗
      ((s.sp + 52#64) ↦₃₂ (BitVec.ofNat 64 leaf).extractLsb' 32 32) ∗ F)
    post ht hleaf (by omega) hpc1 hrun1 hal1 h20 h21 (by rw [h22, hfl])
    h24 (by rw [hk1.1 25#5 (by decide), hx25]) (by rw [hk1.1 26#5 (by decide), hx26])
    (by rw [hk1.1 27#5 (by decide), hx27]) (by rw [hk1.1 28#5 (by decide), hx28]) h29 ?_)
  · rw [hsp1]
    rw [sfN_split s.sp 5616 1968 (by omega) (by omega),
      sfN_split (s.sp - BitVec.ofNat 64 1968) (N - 1968) 3648 (by omega) (by omega), sub2,
      show N - 1968 - 3648 = N - 5616 by omega]
    rw [e384]
    simp only [vmo_cells, vr_def, Tables, Thash16.Tables2, TabG, Vfy16.Prm, At, Xmss16.Saved,
      Xmss16.Cells, BitVec.add_assoc, BitVec.reduceAdd, Nat.reduceSub]
    rw [pointsTo64_split32 (s.sp + 424#64), pointsTo64_split32 (s.sp + 432#64),
      pointsTo64_split32 (s.sp + 48#64), ← Xmss16.merge32 (s.sp + 160#64) kq j164,
      memRegion_split' (b := s.sp + 448#64) (N := 208) (n := 28) (k := 180) (b' := s.sp + 476#64)
        rfl (by rw [BitVec.add_assoc]; rfl) (by omega),
      memRegion_split' (b := s.sp + 476#64) (N := 180) (n := 4) (k := 176) (b' := s.sp + 480#64)
        rfl (by rw [BitVec.add_assoc]; rfl) (by omega),
      memRegion_split' (b := s.sp + 656#64) (N := 208) (n := 28) (k := 180) (b' := s.sp + 684#64)
        rfl (by rw [BitVec.add_assoc]; rfl) (by omega)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    ac_rfl
  · intro capJ' ptrJ' offB Rest s' _ _ hpc' hrun' hsp' r19 r20 r21 r22 r23 r24 r25 r26 r27 r28 r29
      hv
    have := hfin ptr1 capJ' ptrJ' offB Rest s' hpc' hrun' (by rw [hsp', hsp1]) r19 r20 r21 r22 r23
      r24 r25 r26 r27 r28 r29 (hv.trans hk1.2.2)
    rw [hsp1]; exact this

end Harness.Shake.Sign16
