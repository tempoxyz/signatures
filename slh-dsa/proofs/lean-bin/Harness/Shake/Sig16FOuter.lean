/-
`slh_sign_internal::<16>`'s FORS tree loop (`0x227cec` .. `0x227cdc`, exit `0x227f34`): trees
`i, …, k - 1`, each appending `treeSig` for leaf `ds[i]` to the signature `Vec<u8>`.
-/
import Harness.Shake.Sig16FIter
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Alloc Harness.Shake.Thash16 Harness.Shake.Start16

namespace Harness.Shake.Sig16

arm64_proof_prelude

theorem at_cells (x : BitVec 64) (layer : BitVec 32) (tree : BitVec 64) (ty kp w2 w3 : BitVec 32) :
    At (x + 448#64) layer tree ty kp w2 w3 =
      (((x + 448#64) ↦₆₄ tree) ∗ ((x + 456#64) ↦₃₂ layer) ∗ ((x + 460#64) ↦₃₂ ty) ∗
       ((x + 464#64) ↦₃₂ kp) ∗ ((x + 468#64) ↦₃₂ w2) ∗ ((x + 472#64) ↦₃₂ w3)) := by
  simp only [At, split32, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

/-- What the tree loop keeps. -/
abbrev KO : List (BitVec 5) := [20#5, 23#5, 27#5]

set_option maxHeartbeats 32000000 in
theorem floop (hmc : MemcpyOk) (h16 : subroutine_ok Harness.Text.textProg 0x2254fc#64 start16Spec)
    (hdr : subroutine_ok Harness.Text.textProg 0x218c88#64 doReserve1Spec)
    (hF : ∀ z, subroutine_ok Harness.Text.textProg 0x2288c0#64 (Fors16.fors16Spec z))
    (seed sk : List (BitVec 8)) (hseed : seed.length = 16) (hsk : sk.length = 16)
    (layer kp w2 w3 : BitVec 32) (tree dptr : BitVec 64) (a k FS off0 : Nat) (ds : List Nat)
    (hds : ds.length = k) (hdsa : ∀ x ∈ ds, x < 2 ^ a)
    (ha0 : 0 < a) (ha : a < 32) (hk : k * 2 ^ a ≤ 2 ^ 32) (hk28 : k < 2 ^ 28)
    (hFS : Fors16.frameN a ≤ FS) (hFS5 : 512 ≤ FS) (hFS64 : FS < 2 ^ 63)
    (hfitA : off0 + 4 * (16 * (a + 1) * k) ≤ 0x1000000) :
    ∀ (n i : Nat) (s : State) (ptr : BitVec 64) (cap off : Nat)
      (o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
      (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
      i + n = k → 0 < n → VInv off0 cap (16 * (a + 1) * i) off ptr →
      s.pc = 0x227cec#64 → s.status = .Running → s.spAligned = true →
      s.readReg64 (.gpr 20#5) = s.sp + 480#64 →
      s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 i →
      s.readReg64 (.gpr 23#5) = s.sp + 192#64 →
      s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (16 * (a + 1) * i) →
      s.readReg64 (.gpr 25#5) = ptr →
      s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 a →
      (∀ (s' : State) (cap' : Nat) (ptr' : BitVec 64) (off' : Nat)
        (o0' : BitVec 64) (o1' o2' o3' o4' o5' : BitVec 32),
        VInv off0 cap' (16 * (a + 1) * k) off' ptr' →
        s'.pc = 0x227f34#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
        s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (16 * (a + 1) * k) →
        s'.readReg64 (.gpr 25#5) = ptr' → s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 k →
        KeepRegs KO s s' →
        SepWP Harness.Text.textProg target s'
          (VM s.sp off0 cap' ptr' off' (forsSigL seed sk layer tree kp a ds k) ∗
           ((s.sp + 424#64) ↦₆₄ BitVec.ofNat 64 (16 * (a + 1) * k)) ∗
           memRegion (s.sp + 480#64) 208 ∗ memRegion (s.sp + 688#64) 208 ∗
           ((s.sp + 448#64) ↦₆₄ o0') ∗ ((s.sp + 456#64) ↦₃₂ o1') ∗ ((s.sp + 460#64) ↦₃₂ o2') ∗
           ((s.sp + 464#64) ↦₃₂ o3') ∗ ((s.sp + 468#64) ↦₃₂ o4') ∗ ((s.sp + 472#64) ↦₃₂ o5') ∗
           ((s.sp + 80#64) ↦₃₂ layer) ∗ ((s.sp + 76#64) ↦₃₂ kp) ∗ ((s.sp + 88#64) ↦₆₄ tree) ∗
           ((s.sp + 96#64) ↦₆₄ dptr) ∗ (dptr ↦ₛ Fpk16.enc ds) ∗
           ((s.sp + 304#64) ↦ₛ seed) ∗ ((s.sp + 192#64) ↦ₛ sk) ∗
           At (s.sp + 336#64) layer tree 3#32 kp w2 w3 ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
           ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 k) ∗ stackFrameAt s.sp FS ∗ F) post) →
      SepWP Harness.Text.textProg target s
        (VM s.sp off0 cap ptr off (forsSigL seed sk layer tree kp a ds i) ∗
         ((s.sp + 424#64) ↦₆₄ BitVec.ofNat 64 (16 * (a + 1) * i)) ∗
         memRegion (s.sp + 480#64) 208 ∗ memRegion (s.sp + 688#64) 208 ∗
         ((s.sp + 448#64) ↦₆₄ o0) ∗ ((s.sp + 456#64) ↦₃₂ o1) ∗ ((s.sp + 460#64) ↦₃₂ o2) ∗
         ((s.sp + 464#64) ↦₃₂ o3) ∗ ((s.sp + 468#64) ↦₃₂ o4) ∗ ((s.sp + 472#64) ↦₃₂ o5) ∗
         ((s.sp + 80#64) ↦₃₂ layer) ∗ ((s.sp + 76#64) ↦₃₂ kp) ∗ ((s.sp + 88#64) ↦₆₄ tree) ∗
         ((s.sp + 96#64) ↦₆₄ dptr) ∗ (dptr ↦ₛ Fpk16.enc ds) ∗
         ((s.sp + 304#64) ↦ₛ seed) ∗ ((s.sp + 192#64) ↦ₛ sk) ∗
         At (s.sp + 336#64) layer tree 3#32 kp w2 w3 ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
         ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 k) ∗ stackFrameAt s.sp FS ∗ F) post := by
  have hcode := sig16_hasCode
  intro n
  induction n with
  | zero => intro i s ptr cap off o0 o1 o2 o3 o4 o5 F target post _ h0; omega
  | succ n ih =>
  intro i s ptr cap off o0 o1 o2 o3 o4 o5 F target post hin _ hv hpc hrun hal hx20 hx21 hx23 hx24
    hx25 hx27 hnext
  have hik : i < k := by omega
  have hil : i < ds.length := by omega
  have hd : ds[i] < 2 ^ a := hdsa _ (List.getElem_mem hil)
  have hI : (i + 1) * 2 ^ a ≤ 2 ^ 32 :=
    Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hk
  have hlen := forsSigL_length seed sk layer tree kp a ds i
  have hfit : off0 + 4 * ((forsSigL seed sk layer tree kp a ds i).length + 16 * (a + 1)) ≤
      0x1000000 := by
    rw [hlen]
    have : 16 * (a + 1) * i + 16 * (a + 1) ≤ 16 * (a + 1) * k := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hik
    omega
  rw [Fpk16.enc_focus dptr ds i hil]
  refine sepWP_of_pre_eq ?_ (fiter hmc h16 hdr hF s seed sk hseed hsk layer kp w2 w3 tree dptr ptr
    i a ds[i] FS off0 cap off (forsSigL seed sk layer tree kp a ds i) ha0 ha hI hd (by omega)
    hFS hFS5 hFS64 (by rw [hlen]; exact hv) hfit o0 o1 o2 o3 o4 o5
    ((dptr ↦ₛ Fpk16.enc (ds.take i)) ∗
      ((dptr + BitVec.ofNat 64 (4 * i + 4)) ↦ₛ Fpk16.enc (ds.drop (i + 1))) ∗
      ((s.sp + 64#64) ↦₆₄ BitVec.ofNat 64 k) ∗ F)
    target post hpc hrun hal hx20 hx21 hx23 (by rw [hlen]; exact hx24) hx25 hx27 ?_)
  · rw [hlen]; ac_rfl
  intro s1 cap1 ptr1 off1 hv1 hpc1 hrun1 hal1 hsp1 h24 h25 hk1
  rw [at_cells]
  have hl1 : (forsSigL seed sk layer tree kp a ds i).length + 16 * (a + 1) =
      16 * (a + 1) * (i + 1) := by rw [hlen]; exact (Nat.mul_succ _ _).symm
  rw [hl1] at hv1 h24 ⊢
  rw [← hsp1]
  have hx21' : s1.readReg64 (.gpr 21#5) = BitVec.ofNat 64 i := by
    rw [hk1.1 21#5 (by decide), hx21]
  wp_sym_steps 4
  try simp only [hx21']
  have hi1 : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by rw [BitVec.ofNat_add]
  have hK : KeepRegs KO s s1 := by
    refine ⟨fun q hq => ?_, hk1.2.1, hk1.2.2⟩
    simp only [KO, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with h | h | h <;> subst h <;> exact hk1.1 _ (by decide)
  by_cases hlast : i + 1 = k
  · have heq : (BitVec.ofNat 64 i + 1#64 == BitVec.ofNat 64 k) = true := by
      rw [hi1, hlast]; simp
    simp only [heq, ite_true]
    subst hlast
    refine sepWP_of_pre_eq ?_ (hnext _ cap1 ptr1 off1 tree layer 6#32 kp 0#32
      (BitVec.ofNat 32 (i * 2 ^ a + ds[i])) hv1 (by simp [wp_norm])
      (by simp [wp_norm, hrun1]) (by unfold State.spAligned at *; simpa [wp_norm] using hal1)
      (by simp [wp_norm, hsp1]) (by simp [wp_norm, h24]) (by simp [wp_norm, h25])
      (by simp [wp_norm]) ⟨fun q hq => ?_, ?_, ?_⟩)
    · rw [forsSigL_succ _ _ _ _ _ _ _ _ hil, Fpk16.enc_focus dptr ds i hil]
      simp only [treeSig, List.append_assoc, wp_norm, hsp1]; ac_rfl
    · rw [← hK.1 q hq]
      simp only [KO, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with h | h | h <;> subst h <;> simp [wp_norm]
    · rw [← hK.2.1]; simp [wp_norm]
    · rw [← hK.2.2]; simp [wp_norm]
  · have hne : (BitVec.ofNat 64 i + 1#64 == BitVec.ofNat 64 k) = false := by
      rw [hi1]; simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
      omega
    simp only [hne, Bool.false_eq_true, ite_false]
    refine sepWP_of_pre_eq ?_ (ih (i + 1) _ ptr1 cap1 off1 tree layer 6#32 kp 0#32
      (BitVec.ofNat 32 (i * 2 ^ a + ds[i])) F target post (by omega)
      (by omega) hv1 (by simp [wp_norm]) (by simp [wp_norm, hrun1])
      (by unfold State.spAligned at *; simpa [wp_norm] using hal1)
      (by simp [wp_norm, hk1.1 20#5 (by decide), hx20, hsp1])
      (by simp [wp_norm, hi1])
      (by simp [wp_norm, hk1.1 23#5 (by decide), hx23, hsp1])
      (by simp [wp_norm, h24]) (by simp [wp_norm, h25])
      (by simp [wp_norm, hk1.1 27#5 (by decide), hx27]) ?_)
    · rw [forsSigL_succ _ _ _ _ _ _ _ _ hil, Fpk16.enc_focus dptr ds i hil]
      simp only [treeSig, List.append_assoc, wp_norm, hsp1]; ac_rfl
    intro s' cap' ptr' off' o0' o1' o2' o3' o4' o5' hv' hpc' hrun' hal' hsp' h24' h25' h28' hk'
    refine sepWP_of_pre_eq ?_ (hnext s' cap' ptr' off' o0' o1' o2' o3' o4' o5' hv' hpc' hrun' hal'
      (by rw [hsp']; simp [wp_norm, hsp1]) h24' h25' h28' ⟨fun q hq => ?_, ?_, ?_⟩)
    · simp only [wp_norm, hsp1]
    · rw [hk'.1 q hq, ← hK.1 q hq]
      simp only [KO, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with h | h | h <;> subst h <;> simp [wp_norm]
    · rw [hk'.2.1, ← hK.2.1]; simp [wp_norm]
    · rw [hk'.2.2, ← hK.2.2]; simp [wp_norm]

end Harness.Shake.Sig16
