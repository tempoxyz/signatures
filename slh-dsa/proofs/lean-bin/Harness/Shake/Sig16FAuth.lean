/-
`slh_sign_internal::<16>`'s FORS authentication path for tree `i` (`0x227e8c` to `0x227eec`):
`fors_node` of the sibling at each height `j`, appended to the signature `Vec<u8>`.
-/
import Harness.Shake.Sig16FPush
import Harness.Shake.Fors16Node
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Alloc

namespace Harness.Shake.Sig16

arm64_proof_prelude

/-- What the node call keeps. -/
abbrev KN : List (BitVec 5) := [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

theorem aidx (i j r d : Nat) (hj : j < 32) (hr : r < 32) (hi : i * 2 ^ r + 2 ^ r ≤ 2 ^ 32)
    (hd : d / 2 ^ j ^^^ 1 < 2 ^ r) (hd32 : d < 2 ^ 32) :
    BitVec.ofNat 32 i <<< (r % 32) +
      (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 d) >>> (j % 32)) ^^^ 1#32) =
    BitVec.ofNat 32 (i * 2 ^ r + (d / 2 ^ j ^^^ 1)) := by
  rw [Nat.mod_eq_of_lt hr, Nat.mod_eq_of_lt hj]
  have hp := Nat.two_pow_pos r
  have hir : i * 2 ^ r < 2 ^ 32 := by omega
  have hi32 : i < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right i hp) hir
  have hq : d / 2 ^ j < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hd32
  have hsw : (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 d) >>> j)).toNat =
      d / 2 ^ j := by
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    rw [Nat.mod_eq_of_lt hd32, Nat.mod_eq_of_lt (show d < 2 ^ 64 by omega)]
    try rw [Nat.mod_eq_of_lt hq]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_xor, hsw, BitVec.toNat_ofNat,
    Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt hi32]
  generalize i * 2 ^ r = A at *
  generalize d / 2 ^ j ^^^ 1 = X at *
  have h1 : (1 : Nat) % 2 ^ 32 = 1 := by decide
  omega

set_option maxHeartbeats 16000000 in
/-- `0x227e8c` to `0x227eb4`: `fors_node(sp + 0x2b0, SK.seed, i·2^r + ((d >> j) ^ 1), j, PK.seed,
ADRS)`. -/
theorem anode (i j r d : Nat)
    (h16 : subroutine_ok Harness.Text.textProg 0x2288c0#64 (Fors16.fors16Spec j))
    (s : State) (sk seed : List (BitVec 8)) (hsk : sk.length = 16) (hseed : seed.length = 16)
    (layer : BitVec 32) (tree : BitVec 64) (kp w2 w3 : BitVec 32)
    (hj : j < 32) (hr : r < 32) (hi : i * 2 ^ r + 2 ^ r ≤ 2 ^ 32) (hd : d / 2 ^ j ^^^ 1 < 2 ^ r)
    (hd32 : d < 2 ^ 32) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227e8c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 j)
    (hx21 : s.readReg64 (.gpr 21#5) = BitVec.ofNat 64 i)
    (hx22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 d)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 r)
    (hnext : ∀ s' : State, s'.pc = 0x227eb4#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → KeepRegs KN s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 688#64) ↦ₛ Fors16.forsH seed sk layer tree 3#32 kp j
            (BitVec.ofNat 32 (i * 2 ^ r + (d / 2 ^ j ^^^ 1)))) ∗
         ((s.sp + 304#64) ↦ₛ seed) ∗ ((s.sp + 192#64) ↦ₛ sk) ∗
         At (s.sp + 336#64) layer tree 3#32 kp w2 w3 ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
         stackFrameAt s.sp (Fors16.frameN j) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 688#64) 16 ∗ ((s.sp + 304#64) ↦ₛ seed) ∗ ((s.sp + 192#64) ↦ₛ sk) ∗
       At (s.sp + 336#64) layer tree 3#32 kp w2 w3 ∗ Tables ∗ Thash16.Tables2 ∗ rc ∗
       stackFrameAt s.sp (Fors16.frameN j) ∗ F) post := by
  have hcode := sig16_hasCode
  wp_sym_steps 10
  refine Fors16.call_fors16 j h16 _ (s.sp + 688#64) (s.sp + 192#64) (s.sp + 304#64) (s.sp + 336#64)
    sk seed layer tree 3#32 kp w2 w3 (BitVec.ofNat 32 (i * 2 ^ r + (d / 2 ^ j ^^^ 1))) hseed hsk hj
    F 0x227eb4#64 target post ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hx21, hx22, hx28]
    exact aidx i j r d hj hr hi hd hd32
  · simp [wp_norm, hx19]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  refine sepWP_of_pre_eq ?_ (hnext sf hpcf hrunf half hspf ⟨fun r hr => ?_, ?_, ?_⟩)
  · simp only [wp_norm, hspf]
  · simp only [KN, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;>
      simp [wp_norm, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28]
  · simp [wp_norm, cfp]
  · simp [wp_norm, cv]

end Harness.Shake.Sig16
