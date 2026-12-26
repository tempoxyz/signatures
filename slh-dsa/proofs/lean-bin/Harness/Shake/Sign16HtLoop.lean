/-
slh_sign_internal_with::<Shake, 16>: the hypertree loop (0x22a794 to 0x22aeb4). Layer L
signs the current root with WOTS+ (wsigB), appends the authentication path (xauthB), pushes
the XMSS signature onto the hypertree signature Vec at sp + 0x138, climbs to the next root by
xmss_pk_from_sig::<16> (all but the last layer), and moves to the next tree and leaf
(Sig16.htStepS).
-/
import Harness.Shake.Sign16Layer
import Harness.Shake.Sign16LTail
import Harness.Shake.Sign16XAuth
import Harness.Shake.Sign16Setup
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Alloc
  Harness.Adrs

namespace Harness.Shake.Sign16

arm64_proof_prelude

/-! ## Arithmetic -/

theorem shr_ofNat (t hp : Nat) (ht : t < 2 ^ 64) :
    BitVec.ofNat 64 t >>> hp = BitVec.ofNat 64 (t >>> hp) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : t >>> hp ≤ t := Nat.shiftRight_le _ _
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht,
    Nat.mod_eq_of_lt (by omega)]

/-- The leaf mask: tree & (2^h' - 1) is tree mod 2^h'. -/
theorem and_mask (t hp : Nat) (ht : t < 2 ^ 64) (hp64 : hp < 64) :
    BitVec.ofNat 64 t &&& BitVec.ofNat 64 (2 ^ hp - 1) = BitVec.ofNat 64 (t % 2 ^ hp) := by
  apply BitVec.eq_of_toNat_eq
  have h2 : 2 ^ hp ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : t % 2 ^ hp < 2 ^ hp := Nat.mod_lt _ (Nat.two_pow_pos hp)
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt (by omega : 2 ^ hp - 1 < 2 ^ 64),
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : t % 2 ^ hp < 2 ^ 64)]

theorem mod_lt32 (t hp : Nat) (hp32 : hp < 32) : t % 2 ^ hp < 2 ^ 32 :=
  Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos hp))
    (Nat.pow_le_pow_right (by decide) (by omega))

/-! ## Push and step (0x22abd0 to the next layer) -/

theorem finQ1 (a b c z e f g h i sf x24 x32 x48 x152 F : SepProp) :
    (a ∗ b ∗ c ∗ z ∗ e ∗ f ∗ g ∗ h ∗ i ∗ sf ∗ (x24 ∗ x32 ∗ x48 ∗ x152 ∗ F)) =
      (x24 ∗ x32 ∗ x48 ∗ x152 ∗ z ∗ (a ∗ b ∗ c ∗ e ∗ f ∗ g ∗ h ∗ i ∗ sf ∗ F)) := by
  ac_rfl

theorem finQ2 (a b c z e f g h i sf x24 x32 x48 x152 F : SepProp) :
    (x24 ∗ x32 ∗ x48 ∗ x152 ∗ z ∗ (a ∗ b ∗ c ∗ e ∗ f ∗ g ∗ h ∗ i ∗ sf ∗ F)) =
      (a ∗ b ∗ c ∗ z ∗ e ∗ f ∗ g ∗ h ∗ i ∗ x24 ∗ x32 ∗ x48 ∗ x152 ∗ sf ∗ F) := by
  ac_rfl

/-- What a layer keeps. -/
abbrev KHL : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 24#5]

set_option maxHeartbeats 16000000 in
/-- 0x22abd0: the layer's XMSS signature pushed onto the hypertree signature, the new root
copied to sp + 0x150, the next tree and leaf, then on to the next layer (or out). -/
theorem lfin (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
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
      s'.readReg64 (.gpr 27#5) = 1#64 → KeepRegsV KHL s s' →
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
      (hsp2.trans hsp1) g23 g25 g27 ?_
  refine ⟨fun r hr => ?_, trivial, hk2.2.2.trans hk1.2.2⟩
  simp only [KHL, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with h | h | h | h | h <;> subst h <;>
    rw [hk2.1 _ (by decide), hk1.1 _ (by decide)]

/-! ## The tail of a layer (0x22ab5c) -/

theorem cells656 (sp x y : BitVec 64) :
    (((sp + 656#64) ↦₆₄ x) ∗ ((sp + 664#64) ↦₆₄ y)) ⊢ memRegion (sp + 656#64) 16 := by
  rw [memRegion_split' (b := sp + 656#64) (n := 8) (k := 8) (b' := sp + 664#64) (by omega)
      (by rw [BitVec.add_assoc]; rfl) (by omega)]
  exact sepConj_mono (pointsTo64_entails_memRegion _ _) (pointsTo64_entails_memRegion _ _)

theorem e664 (sp : BitVec 64) : sp + 656#64 + 8#64 = sp + 664#64 := by rw [BitVec.add_assoc]; rfl
theorem e344 (sp : BitVec 64) : sp + 336#64 + 8#64 = sp + 344#64 := by rw [BitVec.add_assoc]; rfl

theorem xaP1 (x0 x48 x152 c656 c664 sig heap root vj l328 x24 x32 seed T T2 TT rc sfA sfB F : SepProp) :
    (x0 ∗ x48 ∗ x152 ∗ c656 ∗ c664 ∗ sig ∗ heap ∗ root ∗ vj ∗ l328 ∗ x24 ∗ x32 ∗ seed ∗ T ∗ T2 ∗ TT ∗
      rc ∗ (sfA ∗ sfB) ∗ F) =
    ((c656 ∗ c664) ∗ root ∗ seed ∗ sig ∗ x0 ∗ T ∗ T2 ∗ TT ∗ rc ∗ heap ∗ sfA ∗
      (x48 ∗ x152 ∗ vj ∗ l328 ∗ x24 ∗ x32 ∗ sfB ∗ F)) := by
  ac_rfl

theorem xaP2 (r0 r1 q0 q1 seed sig x0 T T2 TT rc ar heap s1 s2 x48 x152 vj l328 x24 x32 sfB F : SepProp) :
    ((r0 ∗ r1) ∗ (q0 ∗ q1) ∗ seed ∗ sig ∗ x0 ∗ T ∗ T2 ∗ TT ∗ rc ∗ ar ∗ heap ∗ (s1 ∗ s2) ∗
      (x48 ∗ x152 ∗ vj ∗ l328 ∗ x24 ∗ x32 ∗ sfB ∗ F)) =
    (vj ∗ heap ∗ l328 ∗ sig ∗ q0 ∗ q1 ∗ r0 ∗ r1 ∗ s1 ∗
      (x24 ∗ x32 ∗ x48 ∗ x152 ∗ (seed ∗ x0 ∗ T ∗ T2 ∗ TT ∗ rc ∗ ar ∗ s2 ∗ sfB ∗ F))) := by
  ac_rfl

theorem xaP3 (vj hb J l sig a b c e x24 x32 x48 x152 s1 seed x0 T T2 TT rc ar s2 sfB F : SepProp) :
    (vj ∗ hb ∗ J ∗ l ∗ sig ∗ a ∗ b ∗ c ∗ e ∗ x24 ∗ x32 ∗ x48 ∗ x152 ∗ s1 ∗
      (seed ∗ x0 ∗ T ∗ T2 ∗ TT ∗ rc ∗ ar ∗ s2 ∗ sfB ∗ F)) =
    ((c ∗ e) ∗ sig ∗ (a ∗ b) ∗ x0 ∗ vj ∗ l ∗ x24 ∗ x32 ∗ x48 ∗ x152 ∗ seed ∗ T ∗ T2 ∗ TT ∗ rc ∗
      ((s1 ∗ s2) ∗ sfB) ∗ hb ∗ (ar ∗ J) ∗ F) := by
  ac_rfl

theorem xbP1 (x0 x48 x152 c656 c664 sig heap q0 q1 vj l328 x24 x32 seed T T2 TT rc s1 s2 F : SepProp) :
    (x0 ∗ x48 ∗ x152 ∗ c656 ∗ c664 ∗ sig ∗ heap ∗ (q0 ∗ q1) ∗ vj ∗ l328 ∗ x24 ∗ x32 ∗ seed ∗ T ∗
      T2 ∗ TT ∗ rc ∗ (s1 ∗ s2) ∗ F) =
    (x48 ∗ q0 ∗ q1 ∗ c656 ∗ c664 ∗ (vj ∗ heap ∗ l328 ∗ sig ∗ s1 ∗
      (x24 ∗ x32 ∗ x152 ∗ x0 ∗ seed ∗ T ∗ T2 ∗ TT ∗ rc ∗ s2 ∗ F))) := by
  ac_rfl

theorem xbP2 (x48 a b c e vj heap l328 sig s1 x24 x32 x152 G : SepProp) :
    (x48 ∗ a ∗ b ∗ c ∗ e ∗ (vj ∗ heap ∗ l328 ∗ sig ∗ s1 ∗ (x24 ∗ x32 ∗ x152 ∗ G))) =
    (vj ∗ heap ∗ l328 ∗ sig ∗ a ∗ b ∗ c ∗ e ∗ s1 ∗ (x24 ∗ x32 ∗ x48 ∗ x152 ∗ G)) := by
  ac_rfl

theorem xbP3 (vj hb J l sig a b c e x24 x32 x48 x152 s1 x0 seed T T2 TT rc s2 F : SepProp) :
    (vj ∗ hb ∗ J ∗ l ∗ sig ∗ a ∗ b ∗ c ∗ e ∗ x24 ∗ x32 ∗ x48 ∗ x152 ∗ s1 ∗
      (x0 ∗ seed ∗ T ∗ T2 ∗ TT ∗ rc ∗ s2 ∗ F)) =
    ((c ∗ e) ∗ sig ∗ (a ∗ b) ∗ x0 ∗ vj ∗ l ∗ x24 ∗ x32 ∗ x48 ∗ x152 ∗ seed ∗ T ∗ T2 ∗ TT ∗ rc ∗
      (s1 ∗ s2) ∗ hb ∗ J ∗ F) := by
  ac_rfl

/-- What the tail of a layer needs, at 0x22ab5c. -/
abbrev TPre (sp : BitVec 64) (l0 : BitVec 32) (d t : Nat) (c0 c1 ptr4 : BitVec 64)
    (xsig : List (BitVec 8)) (off4 : Nat) (root : List (BitVec 8)) (capJ : Nat) (ptrJ : BitVec 64)
    (sigJ : List (BitVec 8)) (hp : Nat) (mask : BitVec 64) (seed : List (BitVec 8)) (N : Nat)
    (F : SepProp) : SepProp :=
  (sp ↦₃₂ l0) ∗ ((sp + 48#64) ↦₃₂ BitVec.ofNat 32 d) ∗ ((sp + 152#64) ↦₆₄ BitVec.ofNat 64 t) ∗
  ((sp + 656#64) ↦₆₄ c0) ∗ ((sp + 664#64) ↦₆₄ c1) ∗ (ptr4 ↦ₛ xsig) ∗ HeapAt off4 ∗
  ((sp + 336#64) ↦ₛ root) ∗ VJ (sp + 312#64) capJ ptrJ sigJ ∗
  ((sp + 328#64) ↦₆₄ BitVec.ofNat 64 sigJ.length) ∗ ((sp + 24#64) ↦₆₄ BitVec.ofNat 64 hp) ∗
  ((sp + 32#64) ↦₆₄ mask) ∗ ((sp + 280#64) ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗
  Xmss16.TreeTyp ∗ rc ∗ stackFrameAt sp N ∗ F

/-- What the tail of a layer gives back. -/
abbrev TPost (sp : BitVec 64) (root' : List (BitVec 8)) (ptr4 : BitVec 64) (xsig : List (BitVec 8))
    (l' : BitVec 32) (capJ' : Nat) (ptrJ' : BitVec 64) (sig' : List (BitVec 8)) (hp : Nat)
    (mask : BitVec 64) (d t : Nat) (seed : List (BitVec 8)) (N offB : Nat) (J F : SepProp) :
    SepProp :=
  ((sp + 656#64) ↦ₛ root') ∗ (ptr4 ↦ₛ xsig) ∗ ((sp + 336#64) ↦ₛ root') ∗ (sp ↦₃₂ l') ∗
  VJ (sp + 312#64) capJ' ptrJ' sig' ∗ ((sp + 328#64) ↦₆₄ BitVec.ofNat 64 sig'.length) ∗
  ((sp + 24#64) ↦₆₄ BitVec.ofNat 64 hp) ∗ ((sp + 32#64) ↦₆₄ mask) ∗
  ((sp + 48#64) ↦₃₂ BitVec.ofNat 32 d) ∗ ((sp + 152#64) ↦₆₄ BitVec.ofNat 64 (t >>> hp)) ∗
  ((sp + 280#64) ↦ₛ seed) ∗ Tables ∗ Thash16.Tables2 ∗ Xmss16.TreeTyp ∗ rc ∗ stackFrameAt sp N ∗
  HeapAt offB ∗ J ∗ F

set_option maxHeartbeats 16000000 in
/-- The last layer (0x22ab5c, L + 1 = d): no climb, the root stays. -/
theorem lxb (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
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
      s'.readReg64 (.gpr 27#5) = 1#64 → KeepRegsV KHL s s' →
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
  refine lfin hdr hmc s1 capJ ptrJ sigJ xsig L d hp t off4 mask ptr4 q0 q1 q0 q1 hg hv hfit hL hd
    hp32 ht hmask _ target post hpc1 hrun1 hal1 (by rw [hk1.1 26#5 (by decide), hx26])
    (by rw [hk1.1 27#5 (by decide), hx27]) h28 ?_
  intro s2 cap2 ptr2 off2 J hv2 h1 h2 hpc2 hrun2 hal2 hsp2 g23 g25 g27 hk2
  refine sepWP_of_pre_eq ?_ (hnext s2 root l0 cap2 ptr2 off2 J hroot hv2 h1 (by omega) hpc2 hrun2
    hal2 (hsp2.trans hsp1) g23 g25 g27 ?_)
  · rw [hsp1, hq, hq, e344, e664, sfN_split s.sp N 112 (by omega) hN64, xbP3]
  · refine ⟨fun r hr => ?_, trivial, hk2.2.2.trans hk1.2.2⟩
    simp only [KHL, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h <;> subst h <;>
      rw [hk2.1 _ (by decide), hk1.1 _ (by decide)]

set_option maxHeartbeats 16000000 in
/-- A layer below the top (0x22ab5c, L + 1 < d): the next root by xmss_pk_from_sig. -/
theorem lxa (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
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
      s'.readReg64 (.gpr 27#5) = 1#64 → KeepRegsV KHL s s' →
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
  refine lfin hdr hmc s2 capJ ptrJ sigJ xsig L d hp t off mask ptr4 r0 r1 q0 q1 hg hv (by omega)
    hL hd hp32 ht hmask _ target post hpc2 hrun2 hal2
    (by rw [hr2, c26, hk1.1 26#5 (by decide), hx26]) (by rw [hr2, c27, hk1.1 27#5 (by decide), hx27])
    (by rw [hr2, c28, h28]) ?_
  intro s3 cap3 ptr3 off3 J hv3 g1 g2 hpc3 hrun3 hal3 hsp3 g23 g25 g27 hk3
  refine sepWP_of_pre_eq ?_ (hnext s3 cap3 ptr3 off3
    (memRegion (0x244638#64 + BitVec.ofNat 64 off4) (off - off4) ∗ J) hv3 (by omega) (by omega)
    hpc3 hrun3 hal3 (by rw [hsp3, hsp2, hspf, hsp1]) g23 g25 g27 ?_)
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

end Harness.Shake.Sign16
