/-
`slh_sign_internal_with::<Shake, 16>`: one WOTS+ chain of the layer loop, from its secret key
(`0x22a7cc`) through the chain hashes and the append to the signature to the loop test.
-/
import Harness.Shake.Sign16WPush
import Harness.Shake.WDig16Ok
import Harness.Shake.Sign16WPrf
import Harness.Shake.Sign16HLoop
import Harness.Shake.Sig16HMath
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Alloc Harness.Sponge.Finish
  Harness.Adrs Harness.Shake.Thash16 Harness.Shake.Start16

namespace Harness.Shake.Sign16

arm64_proof_prelude

theorem finP1 (a m u v x1 x2 x3 x4 w x5 x6 x7 x8 x9 f1 f2 V l p h n F : SepProp) :
    (a ∗ m ∗ (u ∗ v) ∗ x1 ∗ x2 ∗ x3 ∗ x4 ∗ w ∗ x5 ∗ x6 ∗ x7 ∗ x8 ∗ x9 ∗ (f1 ∗ f2) ∗
      (V ∗ l ∗ p ∗ h ∗ n ∗ F)) =
    (V ∗ l ∗ p ∗ w ∗ h ∗ a ∗ u ∗ f1 ∗
      (n ∗ (m ∗ v ∗ x1 ∗ x2 ∗ x3 ∗ x4 ∗ x5 ∗ x6 ∗ x7 ∗ x8 ∗ x9 ∗ f2 ∗ F))) := by
  ac_rfl

theorem finP2 (V l p w h a b f1 n G : SepProp) :
    (V ∗ l ∗ p ∗ w ∗ h ∗ a ∗ b ∗ f1 ∗ (n ∗ G)) = (n ∗ l ∗ (V ∗ p ∗ w ∗ h ∗ a ∗ b ∗ f1 ∗ G)) := by
  ac_rfl

theorem finP3 (a m b v x1 x2 x3 x4 w x5 x6 x7 x8 x9 f1 f2 V l p h n F : SepProp) :
    (n ∗ l ∗ (V ∗ p ∗ w ∗ h ∗ a ∗ b ∗ f1 ∗
      (m ∗ v ∗ x1 ∗ x2 ∗ x3 ∗ x4 ∗ x5 ∗ x6 ∗ x7 ∗ x8 ∗ x9 ∗ f2 ∗ F))) =
    (a ∗ m ∗ (b ∗ v) ∗ x1 ∗ x2 ∗ x3 ∗ x4 ∗ w ∗ x5 ∗ x6 ∗ x7 ∗ x8 ∗ x9 ∗ (f1 ∗ f2) ∗
      (V ∗ l ∗ p ∗ h ∗ n ∗ F)) := by
  ac_rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x22aa6c` to the loop test: the chain value `bs` at `sp + 0x190` appended to the WOTS+
signature, the chain counter and the length advanced. -/
theorem wfin (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (s : State) (bs : List (BitVec 8)) (hbs : bs.length = 16)
    (c n : Nat) (hcn : c < n) (hn : n < 2 ^ 64)
    (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8))
    (hv : VIo off0 cap data.length off ptr) (hfit : off0 + 4 * (data.length + 16) ≤ 0x1000000)
    (hpv : BitVec 64) (x1 x2 x3 x4 x5 x6 x7 x8 x9 F : SepProp)
    (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22aa6c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c)
    (hnext : ∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat),
      VIo off0 cap' (data.length + 16) off' ptr' →
      s'.pc = (if c + 1 = n then 0x22aae0#64 else 0x22a7cc#64) → s'.status = .Running →
      s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (data.length + 16) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (c + 1) →
      s'.readReg64 (.gpr 29#5) = hpv →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5] s s' →
      SepWP Harness.Text.textProg target s'
        (memRegion (s.sp + 400#64) 16 ∗ memRegion (s.sp + 448#64) 208 ∗
         memRegion (s.sp + 656#64) 208 ∗ x1 ∗ x2 ∗ x3 ∗ x4 ∗
         ((s.sp + 168#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ x5 ∗ x6 ∗ x7 ∗ x8 ∗ x9 ∗
         stackFrameAt s.sp 512 ∗
         (VMo (s.sp + 376#64) off0 cap' ptr' off' (data ++ bs) ∗
          ((s.sp + 392#64) ↦₆₄ BitVec.ofNat 64 (data.length + 16)) ∗ ((s.sp + 56#64) ↦₆₄ ptr') ∗
          ((s.sp + 72#64) ↦₆₄ hpv) ∗ ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 n) ∗ F)) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 400#64) ↦ₛ bs) ∗ memRegion (s.sp + 448#64) 208 ∗
       memRegion (s.sp + 656#64) 208 ∗ x1 ∗ x2 ∗ x3 ∗ x4 ∗
       ((s.sp + 168#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ x5 ∗ x6 ∗ x7 ∗ x8 ∗ x9 ∗
       stackFrameAt s.sp 512 ∗
       (VMo (s.sp + 376#64) off0 cap ptr off data ∗
        ((s.sp + 392#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 56#64) ↦₆₄ ptr) ∗
        ((s.sp + 72#64) ↦₆₄ hpv) ∗ ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 n) ∗ F)) post := by
  have hsf : stackFrameAt s.sp 512 =
      (stackFrameAt s.sp 112 ∗ stackFrameAt (s.sp - BitVec.ofNat 64 112) 400) :=
    stackFrameAt_split s.sp 112 400
  have hm : memRegion (s.sp + 656#64) 208 = (memRegion (s.sp + 656#64) 16 ∗
      memRegion (s.sp + 656#64 + BitVec.ofNat 64 16) (208 - 16)) :=
    memRegion_split_le _ 16 208 (by omega) (by omega)
  rw [hsf, hm, finP1]
  refine wpush hdr hmc s ptr off0 cap off data bs hbs hv hfit hpv _ target post hpc hrun hal ?_
  intro s1 cap1 ptr1 off1 hv1 hpc1 hrun1 hal1 hsp1 h27 h29 hk1
  rw [finP2, ← hsp1]
  refine wtail s1 c n data.length hcn hn (by omega) (BitVec.ofNat 64 data.length) _ target post
    hpc1 hrun1 hal1 h27 (by rw [hk1.1 28#5 (by decide), hx28]) ?_
  intro s2 hpc2 hrun2 hal2 hsp2 h27' h28' h29w hk2
  refine SepWP.weaken_pre ?_ (hnext s2 cap1 ptr1 off1 hv1 hpc2 hrun2 hal2 (hsp2.trans hsp1) h27'
    h28' (h29w.trans h29) ?_)
  · rw [hsf, hm, hsp1, finP3]
    exact sepConj_mono (pointsToBytes_entails_memRegion_of_length hbs)
      (sepConj_mono_right (sepConj_mono_left (sepConj_mono_left
        (pointsToBytes_entails_memRegion_of_length hbs))))
  · refine ⟨fun r hr => ?_, trivial, hk2.2.2.trans hk1.2.2⟩
    have hr' : r ∈ KWQ ∧ r ∈ [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h <;> subst h <;> decide
    rw [hk2.1 r hr'.2, hk1.1 r hr'.1]

theorem chP1 (a b c x1 x2 x3 x4 w x5 x6 x7 x8 x9 sf G : SepProp) :
    (a ∗ b ∗ c ∗ x1 ∗ x2 ∗ x3 ∗ x4 ∗ w ∗ x5 ∗ x6 ∗ x7 ∗ x8 ∗ x9 ∗ sf ∗ G) =
    (a ∗ b ∗ c ∗ x1 ∗ x2 ∗ x3 ∗ x5 ∗ x8 ∗ x9 ∗ sf ∗ (x4 ∗ w ∗ x6 ∗ x7 ∗ G)) := by
  ac_rfl

/-- The chain value of chain `c`: `dv` chain hashes of its secret key. -/
abbrev wval (seed sk : List (BitVec 8)) (L leaf : Nat) (tr : BitVec 64) (c : Nat)
    (dv : BitVec 32) : List (BitVec 8) :=
  Xmss16.chainH seed (BitVec.ofNat 32 L) tr (BitVec.ofNat 32 leaf) (BitVec.ofNat 32 c) 0 dv.toNat
    (Xmss16.skC seed sk (BitVec.ofNat 32 L) tr (BitVec.ofNat 32 leaf) c)

theorem wval_length (seed sk : List (BitVec 8)) (L leaf : Nat) (tr : BitVec 64) (c : Nat)
    (dv : BitVec 32) : (wval seed sk L leaf tr c dv).length = 16 :=
  Xmss16.chainH_length _ _ _ _ _ _ _ _ (by simp [Xmss16.skC, Spec.shake256_length])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- One WOTS+ chain, `0x22a7cc` to the loop test: chain `c`'s value appended to the signature. -/
theorem wchain (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (L leaf c n : Nat) (hcn : c < n) (hn : n < 2 ^ 32) (tree o0 hpv dp w : BitVec 64)
    (o1 o2 o3 o4 o5 dv : BitVec 32)
    (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8))
    (hv : VIo off0 cap data.length off ptr) (hfit : off0 + 4 * (data.length + 16) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a7cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = s.sp + 448#64)
    (hx20 : s.readReg64 (.gpr 20#5) = s.sp + 176#64)
    (hx21 : s.readReg64 (.gpr 21#5) = s.sp + 400#64)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 L)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 leaf)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 data.length)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c)
    (hnext : ∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat) (q0 : BitVec 64)
      (q1 q2 q3 q4 q5 : BitVec 32),
      VIo off0 cap' (data.length + 16) off' ptr' →
      s'.pc = (if c + 1 = n then 0x22aae0#64 else 0x22a7cc#64) → s'.status = .Running →
      s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (data.length + 16) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (c + 1) →
      s'.readReg64 (.gpr 29#5) = hpv →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5] s s' →
      SepWP Harness.Text.textProg target s'
        (memRegion (s.sp + 400#64) 16 ∗ memRegion (s.sp + 448#64) 208 ∗
         memRegion (s.sp + 656#64) 208 ∗ Xmss16.Cells (s.sp + 416#64) q0 q1 q2 q3 q4 q5 ∗
         ((s.sp + 152#64) ↦₆₄ tree) ∗ ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗
         ((s.sp + 168#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗
         TabG s.sp ∗ ((s.sp + 160#64) ↦₆₄ dp) ∗ ((dp + BitVec.ofNat 64 (4 * c)) ↦₃₂ dv) ∗
         Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗
         (VMo (s.sp + 376#64) off0 cap' ptr' off' (data ++ wval seed sk L leaf tree c dv) ∗
          ((s.sp + 392#64) ↦₆₄ BitVec.ofNat 64 (data.length + 16)) ∗ ((s.sp + 56#64) ↦₆₄ ptr') ∗
          ((s.sp + 72#64) ↦₆₄ hpv) ∗ ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 n) ∗ F)) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 400#64) 16 ∗ memRegion (s.sp + 448#64) 208 ∗
       memRegion (s.sp + 656#64) 208 ∗ Xmss16.Cells (s.sp + 416#64) o0 o1 o2 o3 o4 o5 ∗
       ((s.sp + 152#64) ↦₆₄ tree) ∗ ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗
       ((s.sp + 168#64) ↦₆₄ w) ∗
       TabG s.sp ∗ ((s.sp + 160#64) ↦₆₄ dp) ∗ ((dp + BitVec.ofNat 64 (4 * c)) ↦₃₂ dv) ∗
       Tables ∗ rc ∗ stackFrameAt s.sp 512 ∗
       (VMo (s.sp + 376#64) off0 cap ptr off data ∗
        ((s.sp + 392#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 56#64) ↦₆₄ ptr) ∗
        ((s.sp + 72#64) ↦₆₄ hpv) ∗ ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 n) ∗ F)) post := by
  refine wprf hmc h16 s seed sk hseed hsk L c leaf (by omega) tree o0 dp
    (BitVec.ofNat 64 data.length) w o1 o2 o3 o4 o5 dv _ target post hpc hrun hal hx19 hx20 hx23
    hx25 hx27 hx28 ?_
  intro sf hpcf hrunf half hspf h27f h19f h20f h29f hkf
  have f28 : sf.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c := by rw [hkf.1 28#5 (by decide), hx28]
  by_cases hd : dv = 0#32
  · simp only [hd, ite_true] at hpcf
    have hch : wval seed sk L leaf tree c dv =
        Xmss16.skC seed sk (BitVec.ofNat 32 L) tree (BitVec.ofNat 32 leaf) c := by
      subst hd; rfl
    rw [← hspf]
    refine sepWP_of_pre_eq (by rw [hch]) (wfin hdr hmc sf (wval seed sk L leaf tree c dv)
      (wval_length _ _ _ _ _ _ _) c n hcn (by omega) ptr off0 cap off data hv hfit hpv
      _ _ _ _ _ _ _ _ _ _ target post hpcf hrunf half f28 ?_)
    intro s' cap' ptr' off' hv' hpc' hrun' hal' hsp' h27' h28' h29' hk'
    rw [hspf, ← Xmss16.cells_at]
    refine hnext s' cap' ptr' off' _ _ _ _ _ _ hv' hpc' hrun' hal' (hsp'.trans hspf) h27' h28' h29' ?_
    refine ⟨fun r hr => ?_, trivial, hk'.2.2.trans hkf.2.2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h <;> subst h <;>
      rw [hk'.1 _ (by decide)]
    · rw [h19f, hx19]
    · rw [h20f, hx20]
    all_goals exact hkf.1 _ (by decide)
  · simp only [hd, ite_false] at hpcf
    rw [chP1, ← Xmss16.cells_at, ← hspf]
    refine hchain hmc h16 sf seed _ hseed (by simp [Xmss16.skC, Spec.shake256_length]) L c leaf dv
      hd tree _ _ _ _ _ _ _ target post hpcf hrunf half (by rw [h19f, hspf])
      (by rw [hkf.1 21#5 (by decide), hx21, hspf]) (by rw [hkf.1 23#5 (by decide), hx23])
      (by rw [hkf.1 25#5 (by decide), hx25]) h27f f28 h29f ?_
    intro s2 hpc2 hrun2 hal2 hsp2 h19b h21b h29b hk2
    rw [← chP1, ← hsp2]
    refine wfin hdr hmc s2 (wval seed sk L leaf tree c dv)
      (wval_length _ _ _ _ _ _ _) c n hcn (by omega) ptr off0 cap off data hv hfit hpv
      _ _ _ _ _ _ _ _ _ _ target post hpc2 hrun2 hal2 (by rw [hk2.1 28#5 (by decide), f28]) ?_
    intro s' cap' ptr' off' hv' hpc' hrun' hal' hsp' h27' h28' h29' hk'
    rw [hsp2, hspf, ← Xmss16.cells_at]
    refine hnext s' cap' ptr' off' _ _ _ _ _ _ hv' hpc' hrun' hal' (hsp'.trans (hsp2.trans hspf))
      h27' h28' h29' ?_
    refine ⟨fun r hr => ?_, trivial, hk'.2.2.trans (hk2.2.2.trans hkf.2.2)⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h <;> subst h <;>
      rw [hk'.1 _ (by decide)]
    · rw [h19b, hx19, hspf]
    · rw [hk2.1 _ (by decide), h20f, hx20]
    · rw [h21b, hx21, hspf]
    all_goals rw [hk2.1 _ (by decide)]; exact hkf.1 _ (by decide)

theorem dP (d t c r T rc sf V l p h n F : SepProp) :
    (d ∗ (t ∗ c ∗ r) ∗ T ∗ rc ∗ sf ∗ (V ∗ l ∗ p ∗ h ∗ n ∗ F)) =
    (d ∗ c ∗ T ∗ rc ∗ sf ∗ (V ∗ l ∗ p ∗ h ∗ n ∗ (t ∗ r ∗ F))) := by
  ac_rfl

/-- The WOTS+ loop's memory at the head of a chain: the digits `ds` at `dp`, the signature so far
`data` in the `Vec` at `sp + 0x178`, the chain count `n` at `sp + 0x40`. -/
abbrev WInv (sp : BitVec 64) (seed sk : List (BitVec 8)) (tree dp hpv : BitVec 64) (ds : List Nat)
    (n : Nat) (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32) (w : BitVec 64)
    (off0 cap off : Nat) (ptr : BitVec 64) (data : List (BitVec 8)) (F : SepProp) : SepProp :=
  memRegion (sp + 400#64) 16 ∗ memRegion (sp + 448#64) 208 ∗
  memRegion (sp + 656#64) 208 ∗ Xmss16.Cells (sp + 416#64) o0 o1 o2 o3 o4 o5 ∗
  ((sp + 152#64) ↦₆₄ tree) ∗ ((sp + 280#64) ↦ₛ seed) ∗ ((sp + 176#64) ↦ₛ sk) ∗
  ((sp + 168#64) ↦₆₄ w) ∗ TabG sp ∗ ((sp + 160#64) ↦₆₄ dp) ∗ (dp ↦ₛ WDig.enc ds) ∗
  Tables ∗ rc ∗ stackFrameAt sp 512 ∗
  (VMo (sp + 376#64) off0 cap ptr off data ∗
   ((sp + 392#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((sp + 56#64) ↦₆₄ ptr) ∗
   ((sp + 72#64) ↦₆₄ hpv) ∗ ((sp + 64#64) ↦₆₄ BitVec.ofNat 64 n) ∗ F)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `wchain` with the whole digit array in memory. -/
theorem wchainD (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (L leaf c n : Nat) (hcn : c < n) (hn : n < 2 ^ 32) (tree o0 hpv dp w : BitVec 64)
    (o1 o2 o3 o4 o5 : BitVec 32) (ds : List Nat) (hc : c < ds.length)
    (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8))
    (hv : VIo off0 cap data.length off ptr) (hfit : off0 + 4 * (data.length + 16) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a7cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = s.sp + 448#64)
    (hx20 : s.readReg64 (.gpr 20#5) = s.sp + 176#64)
    (hx21 : s.readReg64 (.gpr 21#5) = s.sp + 400#64)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 L)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 leaf)
    (hx27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 data.length)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 c)
    (hnext : ∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat) (q0 : BitVec 64)
      (q1 q2 q3 q4 q5 : BitVec 32),
      VIo off0 cap' (data.length + 16) off' ptr' →
      s'.pc = (if c + 1 = n then 0x22aae0#64 else 0x22a7cc#64) → s'.status = .Running →
      s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (data.length + 16) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (c + 1) →
      s'.readReg64 (.gpr 29#5) = hpv →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5] s s' →
      SepWP Harness.Text.textProg target s'
        (WInv s.sp seed sk tree dp hpv ds n q0 q1 q2 q3 q4 q5 (BitVec.ofNat 64 data.length)
          off0 cap' off' ptr' (data ++ wval seed sk L leaf tree c (BitVec.ofNat 32 ds[c])) F) post) :
    SepWP Harness.Text.textProg target s
      (WInv s.sp seed sk tree dp hpv ds n o0 o1 o2 o3 o4 o5 w off0 cap off ptr data F) post := by
  have hlen : (data ++ wval seed sk L leaf tree c (BitVec.ofNat 32 ds[c])).length =
      data.length + 16 := by simp only [List.length_append, wval_length]
  simp only [WInv]
  rw [WDig.enc_focus dp ds c hc, dP ((s.sp + 160#64) ↦₆₄ dp)]
  refine wchain hdr hmc h16 s seed sk hseed hsk L leaf c n hcn hn tree o0 hpv dp w o1 o2 o3 o4 o5
    (BitVec.ofNat 32 ds[c]) ptr off0 cap off data hv hfit _ target post hpc hrun hal hx19 hx20 hx21
    hx23 hx25 hx27 hx28 ?_
  intro s' cap' ptr' off' q0 q1 q2 q3 q4 q5 hv' hpc' hrun' hal' hsp' h27' h28' h29' hk'
  refine sepWP_of_pre_eq ?_ (hnext s' cap' ptr' off' q0 q1 q2 q3 q4 q5 hv' hpc' hrun' hal' hsp'
    h27' h28' h29' hk')
  simp only [WInv]
  rw [WDig.enc_focus dp ds c hc, dP ((s.sp + 160#64) ↦₆₄ dp), hlen]

theorem wgetD (ds : List Nat) (i : Nat) (h : i < ds.length) : ds.getD i 0 = ds[i] := by
  simp [h]

/-- The WOTS+ signature bytes of chains `i, ..., i + m - 1`. -/
def wsigF (seed sk : List (BitVec 8)) (L leaf : Nat) (tree : BitVec 64) (ds : List Nat) :
    Nat → Nat → List (BitVec 8)
  | _, 0 => []
  | i, m + 1 => wval seed sk L leaf tree i (BitVec.ofNat 32 (ds.getD i 0)) ++
      wsigF seed sk L leaf tree ds (i + 1) m

theorem wsigF_length (seed sk : List (BitVec 8)) (L leaf : Nat) (tree : BitVec 64)
    (ds : List Nat) : ∀ m i, (wsigF seed sk L leaf tree ds i m).length = 16 * m := by
  intro m
  induction m with
  | zero => intro i; rfl
  | succ m ih => intro i; simp only [wsigF, List.length_append, wval_length, ih]; omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- The WOTS+ chain loop, `0x22a7cc` to `0x22aae0`, for chains `i` to `i + m` of `n`. -/
theorem wloop (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec)
    (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (L leaf n : Nat) (hn : n < 2 ^ 32) (tree hpv dp : BitVec 64) (ds : List Nat)
    (hdl : n ≤ ds.length)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) :
    ∀ (m i : Nat) (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8))
      (w o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32),
    VIo off0 cap data.length off ptr →
    off0 + 4 * (data.length + 16 * (m + 1)) ≤ 0x1000000 → i + m + 1 = n →
    s.pc = 0x22a7cc#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 19#5) = s.sp + 448#64 →
    s.readReg64 (.gpr 20#5) = s.sp + 176#64 →
    s.readReg64 (.gpr 21#5) = s.sp + 400#64 →
    s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 L →
    s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 leaf →
    s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 data.length →
    s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 i →
    (∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat) (w' q0 : BitVec 64)
      (q1 q2 q3 q4 q5 : BitVec 32),
      VIo off0 cap' (data.length + 16 * (m + 1)) off' ptr' →
      s'.pc = 0x22aae0#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (data.length + 16 * (m + 1)) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 n →
      s'.readReg64 (.gpr 29#5) = hpv →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5] s s' →
      SepWP Harness.Text.textProg target s'
        (WInv s.sp seed sk tree dp hpv ds n q0 q1 q2 q3 q4 q5 w' off0 cap' off' ptr'
          (data ++ wsigF seed sk L leaf tree ds i (m + 1)) F) post) →
    SepWP Harness.Text.textProg target s
      (WInv s.sp seed sk tree dp hpv ds n o0 o1 o2 o3 o4 o5 w off0 cap off ptr data F) post := by
  intro m
  induction m with
  | zero =>
    intro i s ptr off0 cap off data w o0 o1 o2 o3 o4 o5 hv hfit hi hpc hrun hal hx19 hx20 hx21
      hx23 hx25 hx27 hx28 hnext
    refine wchainD hdr hmc h16 s seed sk hseed hsk L leaf i n (by omega) hn tree o0 hpv dp w
      o1 o2 o3 o4 o5 ds (by omega) ptr off0 cap off data hv (by omega) F target post hpc hrun hal
      hx19 hx20 hx21 hx23 hx25 hx27 hx28 ?_
    intro s' cap' ptr' off' q0 q1 q2 q3 q4 q5 hv' hpc' hrun' hal' hsp' h27' h28' h29' hk'
    rw [if_pos (by omega)] at hpc'
    refine sepWP_of_pre_eq ?_ (hnext s' cap' ptr' off' (BitVec.ofNat 64 data.length) q0 q1 q2 q3 q4 q5 hv' hpc' hrun' hal' hsp'
      h27' (by rw [h28', show i + 1 = n by omega]) h29' hk')
    simp only [wsigF, wgetD ds i (by omega), List.append_nil]
  | succ m ih =>
    intro i s ptr off0 cap off data w o0 o1 o2 o3 o4 o5 hv hfit hi hpc hrun hal hx19 hx20 hx21
      hx23 hx25 hx27 hx28 hnext
    refine wchainD hdr hmc h16 s seed sk hseed hsk L leaf i n (by omega) hn tree o0 hpv dp w
      o1 o2 o3 o4 o5 ds (by omega) ptr off0 cap off data hv (by omega) F target post hpc hrun hal
      hx19 hx20 hx21 hx23 hx25 hx27 hx28 ?_
    intro s' cap' ptr' off' q0 q1 q2 q3 q4 q5 hv' hpc' hrun' hal' hsp' h27' h28' h29' hk'
    rw [if_neg (by omega)] at hpc'
    have hlen : (data ++ wval seed sk L leaf tree i (BitVec.ofNat 32 ds[i])).length =
        data.length + 16 := by simp only [List.length_append, wval_length]
    rw [← hlen] at hv' h27'
    rw [← hsp']
    refine ih (i + 1) s' ptr' off0 cap' off' _ _ q0 q1 q2 q3 q4 q5 hv' (by rw [hlen]; omega)
      (by omega) hpc' hrun' hal'
      (by rw [hk'.1 19#5 (by decide), hx19, hsp'])
      (by rw [hk'.1 20#5 (by decide), hx20, hsp'])
      (by rw [hk'.1 21#5 (by decide), hx21, hsp'])
      (by rw [hk'.1 23#5 (by decide), hx23])
      (by rw [hk'.1 25#5 (by decide), hx25]) h27' h28' ?_
    intro s2 cap2 ptr2 off2 w2 r0 r1 r2 r3 r4 r5 hv2 hpc2 hrun2 hal2 hsp2 h27b h28b h29b hk2
    rw [hlen, show data.length + 16 + 16 * (m + 1) = data.length + 16 * (m + 1 + 1) by omega]
      at hv2 h27b
    refine sepWP_of_pre_eq ?_ (hnext s2 cap2 ptr2 off2 w2 r0 r1 r2 r3 r4 r5 hv2 hpc2 hrun2 hal2
      (hsp2.trans hsp') h27b h28b h29b (KeepRegsV.trans hk' hk2))
    rw [hsp']
    simp only [wsigF, wgetD ds i (by omega), List.append_assoc]

theorem wsigF_range (seed sk : List (BitVec 8)) (L leaf : Nat) (tree : BitVec 64)
    (ds : List Nat) : ∀ m i, wsigF seed sk L leaf tree ds i m =
      (List.range' i m).flatMap fun c => wval seed sk L leaf tree c (BitVec.ofNat 32 (ds.getD c 0)) := by
  intro m
  induction m with
  | zero => intro i; rfl
  | succ m ih => intro i; rw [wsigF, ih, List.range'_succ, List.flatMap_cons]

/-- The loop's 35 chains are `wsigB`, when the digits fit in 32 bits. -/
theorem wsigF_eq (seed sk : List (BitVec 8)) (L leaf : Nat) (tree : BitVec 64)
    (ds : List Nat) (hl : 35 ≤ ds.length) (hd : ∀ j (h : j < ds.length), ds[j] < 2 ^ 32) :
    wsigF seed sk L leaf tree ds 0 35 =
      Sig16.wsigB seed sk (BitVec.ofNat 32 L) tree (BitVec.ofNat 32 leaf) ds := by
  rw [wsigF_range, ← List.range_eq_range', Sig16.wsigB, List.flatMap_def, List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro c hc
  rw [List.mem_range] at hc
  have hc' : c < ds.length := by omega
  have h1 : ds.getD c 0 = ds[c]! := by simp [hc']
  have h2 : (BitVec.ofNat 32 ds[c]!).toNat = ds[c]! := by
    have := hd c hc'
    simp only [getElem!_pos ds c hc', BitVec.toNat_ofNat]
    omega
  simp only [wval, h1, h2]

end Harness.Shake.Sign16
