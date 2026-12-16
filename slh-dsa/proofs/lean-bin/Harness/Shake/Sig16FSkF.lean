/-
`slh_sign_internal::<16>`'s FORS secret key `i` (`0x227cec` to `0x227de8`): the PRF address,
`start::<16>`, the absorb of `SK.seed` and `finish`, leaving
`PRF(PK.seed, SK.seed, ADRS) = shake256(PK.seed ‖ ADRS ‖ SK.seed, 16)` in the first two lanes
at `sp + 0x2b0`.
-/
import Harness.Shake.Sig16FSk
import Harness.Shake.Sig16FLoop
import Harness.Shake.Sig16FFin
import Harness.Shake.Sig16Math
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Thash16 Harness.Shake.Start16

namespace Harness.Shake.Sig16

arm64_proof_prelude

/-- What the key generation keeps. -/
abbrev KFK : List (BitVec 5) := [21#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
theorem fsk (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x2254fc#64 start16Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (layer kp : BitVec 32) (tree dptr : BitVec 64) (i a d : Nat) (ha : a < 32)
    (hb : i * 2 ^ a + d < 2 ^ 32) (hi : i < 2 ^ 28)
    (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227cec#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx20 : s.readReg64 (.gpr 20#5) = s.sp + 480#64)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 i)
    (hx23 : s.readReg64 (.gpr 23#5) = s.sp + 192#64)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a)
    (hnext : ∀ (sf : State) (c0 c1 pos : BitVec 64) (t : List (BitVec 64)), t.length = 23 →
      Spec.shake256 (seed ++ (toSpec layer tree 6#32 kp 0#32
        (BitVec.ofNat 32 (i * 2 ^ a + d))).bytes ++ sk) 16 = unpack64 c0 ++ unpack64 c1 →
      sf.pc = 0x227de8#64 → sf.status = .Running → sf.spAligned = true → sf.sp = s.sp →
      sf.readReg64 (.gpr 20#5) = s.sp + 480#64 → sf.readReg64 (.gpr 22#5) = BitVec.ofNat 64 d →
      sf.readReg64 (.gpr 23#5) = s.sp + 192#64 → KeepRegs KFK s sf →
      SepWP Harness.Text.textProg target sf
        (((s.sp + 688#64) ↦₆₄ c0) ∗ ((s.sp + 696#64) ↦₆₄ c1) ∗ ((s.sp + 704#64) ↦₆₄* t) ∗
         ((s.sp + 888#64) ↦₆₄ pos) ∗ memRegion (s.sp + 480#64) 208 ∗
         At (s.sp + 448#64) layer tree 6#32 kp 0#32 (BitVec.ofNat 32 (i * 2 ^ a + d)) ∗
         ((s.sp + 80#64) ↦₃₂ layer) ∗ ((s.sp + 76#64) ↦₃₂ kp) ∗ ((s.sp + 88#64) ↦₆₄ tree) ∗
         ((s.sp + 96#64) ↦₆₄ dptr) ∗ ((dptr + BitVec.ofNat 64 (4 * i)) ↦₃₂ BitVec.ofNat 32 d) ∗
         ((s.sp + 304#64) ↦ₛ seed) ∗ ((s.sp + 192#64) ↦ₛ sk) ∗ Tables ∗ rc ∗
         stackFrameAt s.sp 512 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 480#64) 208 ∗ memRegion (s.sp + 688#64) 208 ∗
       ((s.sp + 448#64) ↦₆₄ o0) ∗ ((s.sp + 456#64) ↦₃₂ o1) ∗ ((s.sp + 460#64) ↦₃₂ o2) ∗
       ((s.sp + 464#64) ↦₃₂ o3) ∗ ((s.sp + 468#64) ↦₃₂ o4) ∗ ((s.sp + 472#64) ↦₃₂ o5) ∗
       ((s.sp + 80#64) ↦₃₂ layer) ∗ ((s.sp + 76#64) ↦₃₂ kp) ∗ ((s.sp + 88#64) ↦₆₄ tree) ∗
       ((s.sp + 96#64) ↦₆₄ dptr) ∗ ((dptr + BitVec.ofNat 64 (4 * i)) ↦₃₂ BitVec.ofNat 32 d) ∗
       ((s.sp + 304#64) ↦ₛ seed) ∗ ((s.sp + 192#64) ↦ₛ sk) ∗ Tables ∗ rc ∗
       stackFrameAt s.sp 512 ∗ F) post := by
  generalize hW : BitVec.ofNat 32 (i * 2 ^ a + d) = W at hnext
  refine sepWP_of_pre_eq ?_ (fskpro h16 s seed hseed layer kp tree dptr i a d ha hb hi
    o0 o1 o2 o3 o4 o5 (memRegion (s.sp + 688#64) 208 ∗ ((s.sp + 192#64) ↦ₛ sk) ∗ F)
    target post hpc hrun hal hx21 hx27 ?_)
  · ac_rfl
  intro sf hpcf hrunf half hspf hx8f hx19f hx22f hkf
  rw [hW] at hx8f ⊢
  rw [← hspf, show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split sf.sp 176 336]
  have hA0 := result_length seed layer tree 6#32 kp 0#32 W
  have hk0 : (result seed layer tree 6#32 kp 0#32 W).2 < 136 := Sponge.absorbL_pos _ _ (by decide)
  have hx20f : sf.readReg64 (.gpr 20#5) = sf.sp + 480#64 := by
    rw [hkf.1 20#5 (by decide), hx20, hspf]
  have hx23f : sf.readReg64 (.gpr 23#5) = sf.sp + 192#64 := by
    rw [hkf.1 23#5 (by decide), hx23, hspf]
  refine sepWP_of_pre_eq ?_ (fs_loop sk hsk 15 sf (sf.sp + 480#64) (sf.sp + 192#64)
    (result seed layer tree 6#32 kp 0#32 W).1 (result seed layer tree 6#32 kp 0#32 W).2 0
    (memRegion (sf.sp + 688#64) 208 ∗
      At (sf.sp + 448#64) layer tree 6#32 kp 0#32 W ∗
      ((sf.sp + 80#64) ↦₃₂ layer) ∗ ((sf.sp + 76#64) ↦₃₂ kp) ∗ ((sf.sp + 88#64) ↦₆₄ tree) ∗
      ((sf.sp + 96#64) ↦₆₄ dptr) ∗ ((dptr + BitVec.ofNat 64 (4 * i)) ↦₃₂ BitVec.ofNat 32 d) ∗
      ((sf.sp + 304#64) ↦ₛ seed) ∗ Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ F)
    target post hA0 hk0 rfl rfl hpcf hrunf half (by rw [hx8f]) (by rw [hx19f]) hx23f hx20f ?_)
  · simp only [Inv_fs]; ac_rfl
  intro s2 hpc2 hrun2 hal2 hsp2 hx82 hx232 hx202 hk2
  simp only [List.drop_zero] at hx82
  simp only [List.drop_zero]
  generalize hres : result seed layer tree 6#32 kp 0#32 W = res at *
  generalize hfin : Sponge.absorbL (res.1, res.2) sk = fs at *
  have hA1 : fs.1.length = 25 := by rw [← hfin]; exact Sponge.absorbL_length _ _ hA0
  have hfp : fs.2 < 136 := by rw [← hfin]; exact Sponge.absorbL_pos _ _ hk0
  have hkk : (BitVec.ofNat 64 fs.2).toNat = fs.2 := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine sepWP_of_pre_eq ?_ (ffin2 hmc s2 fs.1 hA1 (BitVec.ofNat 64 fs.2) (by rw [hkk]; exact hfp)
    (((sf.sp + 192#64) ↦ₛ sk) ∗ At (sf.sp + 448#64) layer tree 6#32 kp 0#32 W ∗
      ((sf.sp + 80#64) ↦₃₂ layer) ∗ ((sf.sp + 76#64) ↦₃₂ kp) ∗ ((sf.sp + 88#64) ↦₆₄ tree) ∗
      ((sf.sp + 96#64) ↦₆₄ dptr) ∗ ((dptr + BitVec.ofNat 64 (4 * i)) ↦₃₂ BitVec.ofNat 32 d) ∗
      ((sf.sp + 304#64) ↦ₛ seed) ∗ Tables ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ F)
    target post hpc2 hrun2 hal2 ?_)
  · simp only [Inv_fs]
    rw [hsp2, ← sponge_bytes (sf.sp + 480#64) fs.1 hA1, BitVec.add_assoc]
    simp only [BitVec.reduceAdd]; ac_rfl
  intro s3 hpc3 hrun3 hal3 hsp3 hk3
  rw [hkk, hsp2]
  have hA2 : (Ref.keccakF (Sponge.pad fs.1 fs.2)).length = 25 :=
    Sponge.keccakF_length _ (by rw [Sponge.pad_length, hA1])
  obtain ⟨l0, l1, t, hlt⟩ : ∃ l0 l1 t, Ref.keccakF (Sponge.pad fs.1 fs.2) = l0 :: l1 :: t := by
    match Ref.keccakF (Sponge.pad fs.1 fs.2), hA2 with
    | l0 :: l1 :: t, _ => exact ⟨l0, l1, t, rfl⟩
  have ht23 : t.length = 23 := by rw [hlt] at hA2; simpa using hA2
  rw [hlt, pointsToWords64_cons, pointsToWords64_cons, BitVec.add_assoc, BitVec.add_assoc]
  simp only [BitVec.reduceAdd]
  have hbytes : Spec.shake256 (seed ++ (toSpec layer tree 6#32 kp 0#32 W).bytes ++ sk) 16 =
      unpack64 l0 ++ unpack64 l1 := by
    refine shake16_lanes _ sk l0 l1 t ?_
    have e : Sponge.absorbL (Sponge.absorbL (Sponge.zeroLanes, 0)
        (seed ++ (toSpec layer tree 6#32 kp 0#32 W).bytes)) sk = fs := by
      rw [← hfin]; exact congrArg (fun r => Sponge.absorbL r sk) hres
    rw [e]; exact hlt
  have hs3 : s3.sp = sf.sp := by rw [hsp3, hsp2]
  have hv : (unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])).length = 208 := by
    simp [unpackL_length, hA1]
  have hK : KeepRegs KFK s s3 := by
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [KFK, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h <;> subst h <;>
        rw [hk3.1 _ (by decide), hk2.1 _ (by decide), hkf.1 _ (by decide)]
    · rw [hk3.2.1, hk2.2.1, hkf.2.1]
    · rw [hk3.2.2, hk2.2.2, hkf.2.2]
  refine SepWP.weaken_pre ?_ (hnext s3 l0 l1 (BitVec.ofNat 64 fs.2) t ht23 hbytes hpc3 hrun3 hal3
    (by rw [hs3, hspf]) (by rw [hk3.1 20#5 (by decide), hx202, hspf])
    (by rw [hk3.1 22#5 (by decide), hk2.1 22#5 (by decide), hx22f])
    (by rw [hk3.1 23#5 (by decide), hx232, hspf]) hK)
  rw [hspf, show (512 : Nat) = 176 + 336 from rfl, stackFrameAt_split s.sp 176 336]
  rw [← hspf]
  refine Entails.trans (Entails.of_eq (?_ : _ = (((sf.sp + 480#64) ↦ₛ
      unpackL (fs.1 ++ [BitVec.ofNat 64 fs.2])) ∗ (((sf.sp + 688#64) ↦₆₄ l0) ∗
      ((sf.sp + 696#64) ↦₆₄ l1) ∗ ((sf.sp + 704#64) ↦₆₄* t) ∗
      ((sf.sp + 888#64) ↦₆₄ BitVec.ofNat 64 fs.2) ∗
      At (sf.sp + 448#64) layer tree 6#32 kp 0#32 W ∗
      ((sf.sp + 80#64) ↦₃₂ layer) ∗ ((sf.sp + 76#64) ↦₃₂ kp) ∗ ((sf.sp + 88#64) ↦₆₄ tree) ∗
      ((sf.sp + 96#64) ↦₆₄ dptr) ∗ ((dptr + BitVec.ofNat 64 (4 * i)) ↦₃₂ BitVec.ofNat 32 d) ∗
      ((sf.sp + 304#64) ↦ₛ seed) ∗ ((sf.sp + 192#64) ↦ₛ sk) ∗ Tables ∗ rc ∗
      stackFrameAt sf.sp 176 ∗ stackFrameAt (sf.sp - BitVec.ofNat 64 176) 336 ∗ F))))
    (Entails.trans (sepConj_mono_left (pointsToBytes_entails_memRegion_of_length hv))
      (Entails.of_eq ?_))
  · ac_rfl
  · ac_rfl

end Harness.Shake.Sig16
