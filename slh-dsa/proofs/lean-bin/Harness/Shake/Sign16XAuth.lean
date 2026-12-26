/-
`slh_sign_internal_with::<Shake, 16>`: a hypertree layer's authentication path (`0x22ab00` to
`0x22ab5c`): for each height `j < hp`, the sibling node from `xmss_node` appended to the layer
signature `Vec<u8>` at `sp + 0x290`.
-/
import Harness.Shake.Sign16XPush
import Harness.Shake.Sign16FIdx
import Harness.Shake.Xmss16Frame
import Harness.Shake.Sig16HMath
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.MemOps Harness.Alloc
  Harness.Adrs

namespace Harness.Shake.Sign16

arm64_proof_prelude

/-- A stack frame of `N` bytes split for a callee taking `n`. -/
theorem sfN_split (sp : BitVec 64) (N n : Nat) (hn : n ≤ N) (hN : N < 2 ^ 64) :
    stackFrameAt sp N = (stackFrameAt sp n ∗ stackFrameAt (sp - BitVec.ofNat 64 n) (N - n)) := by
  have := stackFrameAt_split sp n (N - n) (by omega)
  rw [show n + (N - n) = N by omega] at this
  exact this

theorem sfN_split' (sp : BitVec 64) (N n : Nat) (hn : n ≤ N) (hN : N < 2 ^ 64) (R : SepProp) :
    (stackFrameAt sp n ∗ stackFrameAt (sp - BitVec.ofNat 64 n) (N - n) ∗ R) =
      (stackFrameAt sp N ∗ R) := by
  rw [sfN_split sp N n hn hN, sepConj_assoc]

/-- What a step of the hypertree authentication path keeps. -/
abbrev KXA : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5]

theorem tr_sw_sw (X : BitVec 64) :
    BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.setWidth 32 X)) = BitVec.setWidth 32 X := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth]
  omega

theorem lsr_xor_val (d j : Nat) (hd : d < 2 ^ 32) (hj : j < 32) :
    BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      (BitVec.setWidth 32 (BitVec.ofNat 64 d) >>> ((BitVec.setWidth 32 (BitVec.ofNat 64 j)).toNat % 32)) ^^^
        4294967297#64))) =
    BitVec.ofNat 32 (d / 2 ^ j ^^^ 1) := by
  rw [tr_sw_sw]; exact xr_val d j hd hj

set_option maxRecDepth 20000 in
set_option maxHeartbeats 80000000 in
theorem xstep (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x22c1d8#64 (Xmss16.xmss16Spec z))
    (s : State) (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (L leaf hp j N : Nat) (hL : L < 2 ^ 32) (hleaf : leaf < 2 ^ 32) (hj : j < hp) (hp32 : hp < 32)
    (hN : Xmss16.frameN j ≤ N) (hN64 : N < 2 ^ 64) (tree : BitVec 64)
    (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8))
    (hv : VIo off0 cap data.length off ptr) (hfit : off0 + 4 * (data.length + 16) ≤ 0x1000000)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22ab00#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 L)
    (hx25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 leaf)
    (hx26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 data.length)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 j)
    (hx29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 hp)
    (hnext : ∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat),
      VIo off0 cap' (data.length + 16) off' ptr' →
      s'.pc = (if j + 1 = hp then 0x22ab5c#64 else 0x22ab00#64) → s'.status = .Running →
      s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (data.length + 16) →
      s'.readReg64 (.gpr 27#5) = ptr' →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 1) →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 hp →
      KeepRegsV KXA s s' →
      SepWP Harness.Text.textProg target s'
        (VMo (s.sp + 656#64) off0 cap' ptr' off' (data ++ Xmss16.xmssH seed sk (BitVec.ofNat 32 L)
            tree j (BitVec.ofNat 32 (leaf / 2 ^ j ^^^ 1))) ∗
         ((s.sp + 672#64) ↦₆₄ BitVec.ofNat 64 (data.length + 16)) ∗ memRegion (s.sp + 448#64) 16 ∗
         ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗ ((s.sp + 152#64) ↦₆₄ tree) ∗
         Tables ∗ Thash16.Tables2 ∗ Xmss16.TreeTyp ∗ rc ∗ stackFrameAt s.sp N ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 656#64) off0 cap ptr off data ∗
       ((s.sp + 672#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ memRegion (s.sp + 448#64) 16 ∗
       ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗ ((s.sp + 152#64) ↦₆₄ tree) ∗
       Tables ∗ Thash16.Tables2 ∗ Xmss16.TreeTyp ∗ rc ∗ stackFrameAt s.sp N ∗ F) post := by
  have hcode := sign16_hasCode
  wp_sym_steps 9
  rw [sfN_split s.sp N (Xmss16.frameN j) hN hN64]
  refine sepWP_of_pre_eq ?_ (Xmss16.call_xmss16 j (hxn j) _ (s.sp + 448#64) (s.sp + 176#64)
    (s.sp + 280#64) sk seed (BitVec.ofNat 32 L) tree (BitVec.ofNat 32 (leaf / 2 ^ j ^^^ 1))
    hseed hsk (by omega)
    (stackFrameAt (s.sp - BitVec.ofNat 64 (Xmss16.frameN j)) (N - Xmss16.frameN j) ∗
     VMo (s.sp + 656#64) off0 cap ptr off data ∗
     ((s.sp + 672#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((s.sp + 152#64) ↦₆₄ tree) ∗ F)
    0x22ab24#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm, hx25, hx28]
    exact lsr_xor_val leaf j hleaf (by omega)
  · simp [wp_norm, hx28]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hx23]
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  simp only [wp_norm]
  have h112 : 112 ≤ N := by simp only [Xmss16.frameN] at hN; omega
  rw [sfN_split' s.sp N (Xmss16.frameN j) hN hN64, sfN_split s.sp N 112 h112 hN64, sepConj_assoc]
  refine sepWP_of_pre_eq ?_ (xpush hdr hmc sf ptr off0 cap off data
    (Xmss16.xmssH seed sk (BitVec.ofNat 32 L) tree j (BitVec.ofNat 32 (leaf / 2 ^ j ^^^ 1)))
    (Xmss16.xmssH_length _ _ _ _ _ _) hv hfit
    (((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗ ((s.sp + 152#64) ↦₆₄ tree) ∗
     Tables ∗ Thash16.Tables2 ∗ Xmss16.TreeTyp ∗ rc ∗
     stackFrameAt (s.sp - BitVec.ofNat 64 112) (N - 112) ∗ F)
    target post hpcf hrunf half (by rw [c26, hx26]) ?_)
  · rw [hspf]; simp only [Tables]; ac_rfl
  intro s2 cap2 ptr2 off2 hv2 hpc2 hrun2 hal2 hsp2 h26 h27 hk
  have e28 : s2.readReg64 (.gpr 28#5) = BitVec.ofNat 64 j := by
    rw [hk.1 28#5 (by decide), c28, hx28]
  have e29 : s2.readReg64 (.gpr 29#5) = BitVec.ofNat 64 hp := by
    have := hk.2.1; simp only [wp_norm] at this; rw [this, cfp, hx29]
  rw [← hspf, ← hsp2]
  wp_sym_steps 5
  have hj32 : BitVec.setWidth 32 (BitVec.ofNat 64 j) = BitVec.ofNat 32 j := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have hp32' : BitVec.setWidth 32 (BitVec.ofNat 64 hp) = BitVec.ofNat 32 hp := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]; omega
  have e2 : BitVec.setWidth 64 (BitVec.ofNat 32 j + 1#32) = BitVec.ofNat 64 (j + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add]; omega
  have e3 : BitVec.ofNat 64 data.length + 16#64 = BitVec.ofNat 64 (data.length + 16) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_add]; omega
  have hc : (BitVec.ofNat 32 hp != BitVec.ofNat 32 j + 1#32) = !decide (j + 1 = hp) := by
    by_cases h : j + 1 = hp
    · subst h
      have : BitVec.ofNat 32 (j + 1) = BitVec.ofNat 32 j + 1#32 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat, BitVec.toNat_add]; omega
      simp [this]
    · simp only [h, decide_false, Bool.not_false, bne_iff_ne, ne_eq, ← BitVec.toNat_inj,
        BitVec.toNat_ofNat, BitVec.toNat_add]
      omega
  rw [hj32, hp32', e2, e3, hsp2, hspf]
  refine SepWP.weaken_pre ?_ (hnext _ cap2 ptr2 off2 hv2 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [sfN_split s.sp N 112 h112 hN64]
    sep_frame_apply entails_frame_left (pointsToBytes_entails_memRegion_of_length
      (a := s.sp + 448#64) (Xmss16.xmssH_length seed sk (BitVec.ofNat 32 L) tree j
        (BitVec.ofNat 32 (leaf / 2 ^ j ^^^ 1))))
    sep_entail
  · simp only [wp_norm, hc]; by_cases h : j + 1 = hp <;> simp [h]
  · simp [wp_norm, hrun2]
  · unfold State.spAligned at *; simpa [wp_norm] using hal2
  · simp [wp_norm, hsp2, hspf]
  · simp [wp_norm]
  · simp [wp_norm, h27]
  · simp [wp_norm]
  · simp [wp_norm, e29]
  · refine ⟨fun q hq => ?_, trivial, ?_⟩
    · simp only [KXA, List.mem_cons, List.mem_nil_iff, or_false] at hq
      rcases hq with h | h | h | h | h | h | h <;> subst h <;>
        simp [wp_norm, hk.1 19#5 (by decide), hk.1 20#5 (by decide), hk.1 21#5 (by decide),
          hk.1 22#5 (by decide), hk.1 23#5 (by decide), hk.1 24#5 (by decide),
          hk.1 25#5 (by decide), c19, c20, c21, c22, c23, c24, c25]
    · simp [wp_norm, hk.2.2, cv]

/-- The authentication path from height `j`, `r` siblings of leaf `leaf`. -/
def xauthF (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64) (leaf : Nat) :
    Nat → Nat → List (BitVec 8)
  | _, 0 => []
  | j, r + 1 => Xmss16.xmssH seed sk layer tree j (BitVec.ofNat 32 (leaf / 2 ^ j ^^^ 1)) ++
      xauthF seed sk layer tree leaf (j + 1) r

theorem xauthF_range (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (leaf : Nat) : ∀ r j, xauthF seed sk layer tree leaf j r =
      (List.range' j r).flatMap fun i =>
        Xmss16.xmssH seed sk layer tree i (BitVec.ofNat 32 (leaf / 2 ^ i ^^^ 1)) := by
  intro r
  induction r with
  | zero => intro j; rfl
  | succ r ih => intro j; rw [xauthF, ih, List.range'_succ, List.flatMap_cons]

/-- The whole path is `Sig16.xauthB`. -/
theorem xauthF_eq (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (leaf hp : Nat) : xauthF seed sk layer tree leaf 0 hp = Sig16.xauthB seed sk layer tree leaf hp := by
  rw [xauthF_range, ← List.range_eq_range', Sig16.xauthB]

theorem xauthF_length (seed sk : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (leaf : Nat) : ∀ r j, (xauthF seed sk layer tree leaf j r).length = 16 * r := by
  intro r
  induction r with
  | zero => intro j; rfl
  | succ r ih =>
    intro j; simp only [xauthF, List.length_append, Xmss16.xmssH_length, ih]; omega

theorem frameN_mono (a b : Nat) (h : a ≤ b) : Xmss16.frameN a ≤ Xmss16.frameN b := by
  simp only [Xmss16.frameN]; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
/-- The authentication loop, heights `j` to `hp` (`n + 1` of them), `0x22ab00` to `0x22ab5c`. -/
theorem xloop (hdr : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec)
    (hmc : MemcpyOk)
    (hxn : ∀ z, subroutine_ok Harness.Text.textProg 0x22c1d8#64 (Xmss16.xmss16Spec z))
    (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (L leaf hp N : Nat) (hL : L < 2 ^ 32) (hleaf : leaf < 2 ^ 32) (hp32 : hp < 32)
    (hN : Xmss16.frameN hp ≤ N) (hN64 : N < 2 ^ 64) (tree : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) :
    ∀ (n j : Nat) (s : State) (ptr : BitVec 64) (off0 cap off : Nat) (data : List (BitVec 8)),
    VIo off0 cap data.length off ptr → off0 + 4 * (data.length + 16 * (n + 1)) ≤ 0x1000000 →
    j + (n + 1) = hp →
    s.pc = 0x22ab00#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 L →
    s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 leaf →
    s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 data.length →
    s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 j →
    s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 hp →
    (∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat),
      VIo off0 cap' (data.length + 16 * (n + 1)) off' ptr' →
      s'.pc = 0x22ab5c#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (data.length + 16 * (n + 1)) →
      s'.readReg64 (.gpr 27#5) = ptr' →
      s'.readReg64 (.gpr 29#5) = BitVec.ofNat 64 hp →
      KeepRegsV KXA s s' →
      SepWP Harness.Text.textProg target s'
        (VMo (s.sp + 656#64) off0 cap' ptr' off'
            (data ++ xauthF seed sk (BitVec.ofNat 32 L) tree leaf j (n + 1)) ∗
         ((s.sp + 672#64) ↦₆₄ BitVec.ofNat 64 (data.length + 16 * (n + 1))) ∗
         memRegion (s.sp + 448#64) 16 ∗
         ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗ ((s.sp + 152#64) ↦₆₄ tree) ∗
         Tables ∗ Thash16.Tables2 ∗ Xmss16.TreeTyp ∗ rc ∗ stackFrameAt s.sp N ∗ F) post) →
    SepWP Harness.Text.textProg target s
      (VMo (s.sp + 656#64) off0 cap ptr off data ∗
       ((s.sp + 672#64) ↦₆₄ BitVec.ofNat 64 data.length) ∗ memRegion (s.sp + 448#64) 16 ∗
       ((s.sp + 280#64) ↦ₛ seed) ∗ ((s.sp + 176#64) ↦ₛ sk) ∗ ((s.sp + 152#64) ↦₆₄ tree) ∗
       Tables ∗ Thash16.Tables2 ∗ Xmss16.TreeTyp ∗ rc ∗ stackFrameAt s.sp N ∗ F) post := by
  intro n
  induction n with
  | zero =>
    intro j s ptr off0 cap off data hv hfit hj hpc hrun hal hx23 hx25 hx26 hx28 hx29 hnext
    refine xstep hdr hmc hxn s seed sk hseed hsk L leaf hp j N hL hleaf (by omega) hp32
      (Nat.le_trans (frameN_mono j hp (by omega)) hN) hN64 tree ptr off0 cap off data hv
      (by omega) F target post hpc hrun hal hx23 hx25 hx26 hx28 hx29 ?_
    intro s' cap' ptr' off' hv' hpc' hrun' hal' hsp' h26 h27 h28 h29 hk
    rw [if_pos (by omega)] at hpc'
    have ha : xauthF seed sk (BitVec.ofNat 32 L) tree leaf j (0 + 1) =
        Xmss16.xmssH seed sk (BitVec.ofNat 32 L) tree j (BitVec.ofNat 32 (leaf / 2 ^ j ^^^ 1)) := by
      simp [xauthF]
    have := hnext s' cap' ptr' off' (by simpa using hv') hpc' hrun' hal' hsp'
      (by simpa using h26) h27 h29 hk
    rw [ha] at this
    simpa using this
  | succ n ih =>
    intro j s ptr off0 cap off data hv hfit hj hpc hrun hal hx23 hx25 hx26 hx28 hx29 hnext
    refine xstep hdr hmc hxn s seed sk hseed hsk L leaf hp j N hL hleaf (by omega) hp32
      (Nat.le_trans (frameN_mono j hp (by omega)) hN) hN64 tree ptr off0 cap off data hv
      (by omega) F target post hpc hrun hal hx23 hx25 hx26 hx28 hx29 ?_
    intro s' cap' ptr' off' hv' hpc' hrun' hal' hsp' h26 h27 h28 h29 hk
    rw [if_neg (by omega)] at hpc'
    have hl : (data ++ Xmss16.xmssH seed sk (BitVec.ofNat 32 L) tree j
        (BitVec.ofNat 32 (leaf / 2 ^ j ^^^ 1))).length = data.length + 16 := by
      simp [Xmss16.xmssH_length]
    refine sepWP_of_pre_eq ?_ (ih (j + 1) s' ptr' off0 cap' off' _ (by rw [hl]; exact hv')
      (by rw [hl]; omega) (by omega) hpc' hrun' hal'
      (by rw [hk.1 23#5 (by decide), hx23]) (by rw [hk.1 25#5 (by decide), hx25])
      (by rw [hl]; exact h26) h28 h29 ?_)
    · rw [hsp', hl]
    intro s2 cap2 ptr2 off2 hv2 hpc2 hrun2 hal2 hsp2 h26' h27' h29' hk2
    rw [hl] at hv2 h26'
    have e : data.length + 16 + 16 * (n + 1) = data.length + 16 * (n + 1 + 1) := by omega
    rw [e] at hv2 h26'
    refine sepWP_of_pre_eq ?_ (hnext s2 cap2 ptr2 off2 hv2 hpc2 hrun2 hal2 (by rw [hsp2, hsp'])
      h26' h27' h29' (hk.trans hk2))
    rw [hsp', hl, e]
    simp only [xauthF, List.append_assoc]

end Harness.Shake.Sign16
