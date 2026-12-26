/-
`slh_sign_internal::<16>`'s FORS tree `i` (`0x227cec` to `0x227cdc`): the secret key of leaf
`d` and its authentication path, appended to the signature `Vec<u8>`.
-/
import Harness.Shake.Sig16FSkF
import Harness.Shake.Sig16FALoop
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Alloc Harness.Shake.Thash16 Harness.Shake.Start16

namespace Harness.Shake.Sig16

arm64_proof_prelude

/-- What one tree keeps. -/
abbrev KI : List (BitVec 5) := [20#5, 21#5, 23#5, 27#5]

theorem ent_swap {P Q A B R : SepProp} (h : A ⊢ B) (hp : P = (A ∗ R)) (hq : Q = (B ∗ R)) :
    P ⊢ Q := by
  rw [hp, hq]; exact sepConj_mono_left h

theorem area704 (x : BitVec 64) (t : List (BitVec 64)) (ht : t.length = 23) (v : BitVec 64) :
    ((x + 704#64) ↦₆₄* t) ∗ ((x + 888#64) ↦₆₄ v) ⊢ memRegion (x + 704#64) 192 := by
  have e : ((x + 704#64) ↦₆₄* t) ∗ ((x + 888#64) ↦₆₄ v) = ((x + 704#64) ↦ₛ unpackL (t ++ [v])) := by
    rw [← pointsToWords64_eq_pointsToBytes, pointsToWords64_append, ht, pointsToWords64_cons,
      pointsToWords64_nil, sepConj_emp, BitVec.add_assoc]
    rfl
  rw [e]
  exact pointsToBytes_entails_memRegion_of_length (by simp [unpackL_length, ht])

theorem area688 (x : BitVec 64) (t : List (BitVec 64)) (ht : t.length = 23) (v : BitVec 64) :
    memRegion (x + 688#64) 16 ∗ ((x + 704#64) ↦₆₄* t) ∗ ((x + 888#64) ↦₆₄ v) ⊢
      memRegion (x + 688#64) 208 := by
  refine Entails.trans (sepConj_mono_right (area704 x t ht v)) (Entails.of_eq ?_)
  rw [memRegion_split' (b := x + 688#64) (N := 208) (n := 16) (k := 192) (b' := x + 704#64) (by omega)
    (by rw [BitVec.add_assoc]; rfl) (by omega)]

set_option maxHeartbeats 16000000 in
theorem fiter (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x2254fc#64 start16Spec)
    (hdr : subroutine_ok Harness.Text.textProg 0x218c88#64 doReserve1Spec)
    (hF : ∀ z, subroutine_ok Harness.Text.textProg 0x2288c0#64 (Fors16.fors16Spec z))
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (layer kp w2 w3 : BitVec 32) (tree dptr ptr : BitVec 64) (i a d FS off0 cap off : Nat)
    (data : List (BitVec 8))
    (ha0 : 0 < a) (ha : a < 32) (hI : (i + 1) * 2 ^ a ≤ 2 ^ 32) (hd : d < 2 ^ a) (hi : i < 2 ^ 28)
    (hFS : Fors16.frameN a ≤ FS) (hFS5 : 512 ≤ FS) (hFS64 : FS < 2 ^ 63)
    (hv : VInv off0 cap data.length off ptr)
    (hfit : off0 + 4 * (data.length + 16 * (a + 1)) ≤ 0x1000000)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227cec#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = s.sp + 480#64)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 i)
    (hx23 : s.readReg64 (.gpr 23#5) = s.sp + 192#64)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 data.length)
    (hx25 : s.readReg64 (.gpr 25#5) = ptr)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a)
    (hnext : ∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat),
      VInv off0 cap' (data.length + 16 * (a + 1)) off' ptr' →
      s'.pc = 0x227cdc#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (data.length + 16 * (a + 1)) →
      s'.readReg64 (.gpr 25#5) = ptr' → KeepRegs KI s s' →
      SepWP Harness.Text.textProg target s'
        (VM s.sp off0 cap' ptr' off' ((data ++ skB seed sk layer tree kp i d a) ++
            (List.range' 0 a).flatMap (authB seed sk layer tree kp i d a)) ∗
         ((s.sp + 424#64) ↦₆₄ BitVec.ofNat 64 (data.length + 16 * (a + 1))) ∗
         memRegion (s.sp + 480#64) 208 ∗ memRegion (s.sp + 688#64) 208 ∗
         At (s.sp + 448#64) layer tree 6#32 kp 0#32 (BitVec.ofNat 32 (i * 2 ^ a + d)) ∗
         ((s.sp + 80#64) ↦₃₂ layer) ∗ ((s.sp + 76#64) ↦₃₂ kp) ∗ ((s.sp + 88#64) ↦₆₄ tree) ∗
         ((s.sp + 96#64) ↦₆₄ dptr) ∗ ((dptr + BitVec.ofNat 64 (4 * i)) ↦₃₂ BitVec.ofNat 32 d) ∗
         ((s.sp + 304#64) ↦ₛ seed) ∗ ((s.sp + 192#64) ↦ₛ sk) ∗
         At (s.sp + 336#64) layer tree 3#32 kp w2 w3 ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
         stackFrameAt s.sp FS ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VM s.sp off0 cap ptr off data ∗ ((s.sp + 424#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
       memRegion (s.sp + 480#64) 208 ∗ memRegion (s.sp + 688#64) 208 ∗
       ((s.sp + 448#64) ↦₆₄ o0) ∗ ((s.sp + 456#64) ↦₃₂ o1) ∗ ((s.sp + 460#64) ↦₃₂ o2) ∗
       ((s.sp + 464#64) ↦₃₂ o3) ∗ ((s.sp + 468#64) ↦₃₂ o4) ∗ ((s.sp + 472#64) ↦₃₂ o5) ∗
       ((s.sp + 80#64) ↦₃₂ layer) ∗ ((s.sp + 76#64) ↦₃₂ kp) ∗ ((s.sp + 88#64) ↦₆₄ tree) ∗
       ((s.sp + 96#64) ↦₆₄ dptr) ∗ ((dptr + BitVec.ofNat 64 (4 * i)) ↦₃₂ BitVec.ofNat 32 d) ∗
       ((s.sp + 304#64) ↦ₛ seed) ∗ ((s.sp + 192#64) ↦ₛ sk) ∗
       At (s.sp + 336#64) layer tree 3#32 kp w2 w3 ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
       stackFrameAt s.sp FS ∗ F) post := by
  have hpa : 2 ^ a ≤ 2 ^ 32 := Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega)) hI
  have hb : i * 2 ^ a + d < 2 ^ 32 := by rw [Nat.succ_mul] at hI; omega
  have e1 := stackFrameAt_split s.sp 512 (FS - 512) (by omega)
  have e2 := stackFrameAt_split s.sp 112 400 (by omega)
  rw [show 512 + (FS - 512) = FS by omega] at e1
  rw [show (112 : Nat) + 400 = 512 from rfl] at e2
  generalize hG : stackFrameAt (s.sp - BitVec.ofNat 64 512) (FS - 512) = G at e1
  generalize hH : stackFrameAt (s.sp - BitVec.ofNat 64 112) 400 = H at e2
  rw [e1]
  refine sepWP_of_pre_eq ?_ (fsk hmc h16 s seed sk hseed hsk layer kp tree dptr i a d ha hb hi
    o0 o1 o2 o3 o4 o5
    (VM s.sp off0 cap ptr off data ∗ ((s.sp + 424#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
     At (s.sp + 336#64) layer tree 3#32 kp w2 w3 ∗ Thash16.Tables2 ∗ G ∗ F)
    target post hpc hrun hal hx20 hx21 hx23 hx27 ?_)
  · ac_rfl
  intro s1 c0 c1 pos t ht hbytes hpc1 hrun1 hal1 hsp1 h20 h22 h23 hk1
  rw [e2]
  have hsk2 : (unpack64 c0 ++ unpack64 c1).length = 16 := by simp [unpack64]
  refine sepWP_of_pre_eq ?_ (skpush hdr s1 ptr c0 c1 off0 cap off a data (by omega) hv (by omega)
    (((s.sp + 704#64) ↦₆₄* t) ∗ ((s.sp + 888#64) ↦₆₄ pos) ∗ memRegion (s.sp + 480#64) 208 ∗
      At (s.sp + 448#64) layer tree 6#32 kp 0#32 (BitVec.ofNat 32 (i * 2 ^ a + d)) ∗
      ((s.sp + 80#64) ↦₃₂ layer) ∗ ((s.sp + 76#64) ↦₃₂ kp) ∗ ((s.sp + 88#64) ↦₆₄ tree) ∗
      ((s.sp + 96#64) ↦₆₄ dptr) ∗ ((dptr + BitVec.ofNat 64 (4 * i)) ↦₃₂ BitVec.ofNat 32 d) ∗
      ((s.sp + 304#64) ↦ₛ seed) ∗ ((s.sp + 192#64) ↦ₛ sk) ∗ Tables ∗ rc ∗
      At (s.sp + 336#64) layer tree 3#32 kp w2 w3 ∗ Thash16.Tables2 ∗ H ∗ G ∗ F)
    target post hpc1 hrun1 hal1 (by rw [hk1.1 24#5 (by decide), hx24])
    (by rw [hk1.1 25#5 (by decide), hx25]) (by rw [hk1.1 27#5 (by decide), hx27]) ?_)
  · rw [hsp1]; ac_rfl
  intro s2 cap2 ptr2 off2 hv2 hpc2 hrun2 hal2 hsp2 h19 h24 h25 h28 hk2
  have hsp : s2.sp = s.sp := hsp2.trans hsp1
  rw [hsp1, ← hbytes]
  rw [show Spec.shake256 (seed ++ (toSpec layer tree 6#32 kp 0#32
      (BitVec.ofNat 32 (i * 2 ^ a + d))).bytes ++ sk) 16 = skB seed sk layer tree kp i d a from rfl]
  have hl2 : (data ++ skB seed sk layer tree kp i d a).length = data.length + 16 := by
    simp [skB_length]
  rw [← hl2] at hv2 h24
  rw [← hsp]
  -- the lanes at 688/696 become the node buffer for the auth loop
  refine SepWP.weaken_pre ?_ (aloop hmc hdr hF sk seed hsk hseed layer tree kp w2 w3 i d a FS ha hI
    hd hFS hFS64 a 0 s2 ptr2 off0 cap2 off2 (data ++ skB seed sk layer tree kp i d a)
    (((s.sp + 704#64) ↦₆₄* t) ∗ ((s.sp + 888#64) ↦₆₄ pos) ∗ memRegion (s.sp + 480#64) 208 ∗
      At (s.sp + 448#64) layer tree 6#32 kp 0#32 (BitVec.ofNat 32 (i * 2 ^ a + d)) ∗
      ((s.sp + 80#64) ↦₃₂ layer) ∗ ((s.sp + 76#64) ↦₃₂ kp) ∗ ((s.sp + 88#64) ↦₆₄ tree) ∗
      ((s.sp + 96#64) ↦₆₄ dptr) ∗ ((dptr + BitVec.ofNat 64 (4 * i)) ↦₃₂ BitVec.ofNat 32 d) ∗ F)
    target post (by omega) ha0 hv2 (by rw [hl2]; omega) hpc2 hrun2 hal2
    (by rw [h19]) (by rw [hk2.1 21#5 (by decide), hk1.1 21#5 (by decide), hx21])
    (by rw [hk2.1 22#5 (by decide), h22]) h24 h28 ?_)
  · rw [hsp, e1, e2, hl2]
    refine ent_swap (A := ((s.sp + 688#64) ↦₆₄ c0) ∗ ((s.sp + 688#64 + 8#64) ↦₆₄ c1))
      (B := memRegion (s.sp + 688#64) 16)
      (R := VM s.sp off0 cap2 ptr2 off2 (data ++ skB seed sk layer tree kp i d a) ∗
        ((s.sp + 424#64) ↦₆₄ BitVec.ofNat 64 (data.length + 16)) ∗ stackFrameAt s.sp 112 ∗ H ∗ G ∗
        ((s.sp + 704#64) ↦₆₄* t) ∗ ((s.sp + 888#64) ↦₆₄ pos) ∗ memRegion (s.sp + 480#64) 208 ∗
        At (s.sp + 448#64) layer tree 6#32 kp 0#32 (BitVec.ofNat 32 (i * 2 ^ a + d)) ∗
        ((s.sp + 80#64) ↦₃₂ layer) ∗ ((s.sp + 76#64) ↦₃₂ kp) ∗ ((s.sp + 88#64) ↦₆₄ tree) ∗
        ((s.sp + 96#64) ↦₆₄ dptr) ∗ ((dptr + BitVec.ofNat 64 (4 * i)) ↦₃₂ BitVec.ofNat 32 d) ∗
        ((s.sp + 304#64) ↦ₛ seed) ∗ ((s.sp + 192#64) ↦ₛ sk) ∗ Tables ∗ rc ∗
        At (s.sp + 336#64) layer tree 3#32 kp w2 w3 ∗ Thash16.Tables2 ∗ F) ?_ ?_ ?_
    · rw [← Xmss16.words2]
      exact pointsToBytes_entails_memRegion_of_length hsk2
    · rw [show s.sp + 688#64 + 8#64 = s.sp + 696#64 by rw [BitVec.add_assoc]; rfl]
      ac_rfl
    · ac_rfl
  intro s3 cap3 ptr3 off3 hv3 hpc3 hrun3 hal3 hsp3 h243 h253 hk3
  have hl3 : (data ++ skB seed sk layer tree kp i d a).length + 16 * a =
      data.length + 16 * (a + 1) := by rw [hl2]; omega
  rw [hl3] at hv3 h243
  refine SepWP.weaken_pre ?_ (hnext s3 cap3 ptr3 off3 hv3 hpc3 hrun3 hal3 (hsp3.trans hsp) h243 h253
    ⟨fun q hq => ?_, ?_, ?_⟩)
  · rw [hsp, hl3, e1]
    refine ent_swap (A := memRegion (s.sp + 688#64) 16 ∗ ((s.sp + 704#64) ↦₆₄* t) ∗
        ((s.sp + 888#64) ↦₆₄ pos)) (B := memRegion (s.sp + 688#64) 208)
      (R := VM s.sp off0 cap3 ptr3 off3 ((data ++ skB seed sk layer tree kp i d a) ++
          (List.range' 0 a).flatMap (authB seed sk layer tree kp i d a)) ∗
        ((s.sp + 424#64) ↦₆₄ BitVec.ofNat 64 (data.length + 16 * (a + 1))) ∗
        memRegion (s.sp + 480#64) 208 ∗
        At (s.sp + 448#64) layer tree 6#32 kp 0#32 (BitVec.ofNat 32 (i * 2 ^ a + d)) ∗
        ((s.sp + 80#64) ↦₃₂ layer) ∗ ((s.sp + 76#64) ↦₃₂ kp) ∗ ((s.sp + 88#64) ↦₆₄ tree) ∗
        ((s.sp + 96#64) ↦₆₄ dptr) ∗ ((dptr + BitVec.ofNat 64 (4 * i)) ↦₃₂ BitVec.ofNat 32 d) ∗
        ((s.sp + 304#64) ↦ₛ seed) ∗ ((s.sp + 192#64) ↦ₛ sk) ∗
        At (s.sp + 336#64) layer tree 3#32 kp w2 w3 ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
        stackFrameAt s.sp 512 ∗ G ∗ F) (area688 s.sp t ht pos) ?_ ?_
    · ac_rfl
    · ac_rfl
  · simp only [KI, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with h | h | h | h <;> subst h
    · rw [hk3.1 _ (by decide), hk2.1 _ (by decide), h20, hx20]
    · rw [hk3.1 _ (by decide), hk2.1 _ (by decide), hk1.1 _ (by decide)]
    · rw [hk3.1 _ (by decide), hk2.1 _ (by decide), h23, hx23]
    · rw [hk3.1 _ (by decide), hk2.1 _ (by decide), hk1.1 _ (by decide)]
  · rw [hk3.2.1, hk2.2.1, hk1.2.1]
  · rw [hk3.2.2, hk2.2.2, hk1.2.2]

end Harness.Shake.Sig16
