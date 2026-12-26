/-
`slh_sign_internal::<16>`: append an authentication-path node (sixteen bytes at `sp + 0x2b0`) to
the signature `Vec<u8>` by `memcpy`, growing it first if full (`0x227eb4` to `0x227eec`).
-/
import Harness.Shake.Sig16FAuth
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Alloc

namespace Harness.Shake.Sig16

arm64_proof_prelude

/-- What the copy keeps. -/
abbrev KC2 : List (BitVec 5) := [20#5, 21#5, 22#5, 23#5, 26#5, 27#5]

set_option maxHeartbeats 16000000 in
/-- `0x227ec4` to the next node (`0x227e8c`) or, after the last, the outer loop (`0x227cdc`):
`memcpy` of the node to `ptr + len`, `len += 16`, `r -= 1`, `j += 1`. -/
theorem acopy (hmc : MemcpyOk) (s : State) (ptr old : BitVec 64) (len j r : Nat)
    (node : List (BitVec 8)) (hn : node.length = 16) (hr0 : 0 < r) (hr : r < 2 ^ 32)
    (hj : j + 1 < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x227ec4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 len)
    (hx19 : s.readReg64 (.gpr 19#5) = BitVec.ofNat 64 j)
    (hx28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 r)
    (hnext : ∀ s' : State, s'.pc = (if r = 1 then 0x227cdc#64 else 0x227e8c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (j + 1) →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (len + 16) →
      s'.readReg64 (.gpr 25#5) = ptr →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (r - 1) → KeepRegs KC2 s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 416#64) ↦₆₄ ptr) ∗ ((ptr + BitVec.ofNat 64 len) ↦ₛ node) ∗
         ((s.sp + 688#64) ↦ₛ node) ∗ ((s.sp + 424#64) ↦₆₄ BitVec.ofNat 64 (len + 16)) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 416#64) ↦₆₄ ptr) ∗ memRegion (ptr + BitVec.ofNat 64 len) 16 ∗
       ((s.sp + 688#64) ↦ₛ node) ∗ ((s.sp + 424#64) ↦₆₄ old) ∗ F) post := by
  have hcode := sig16_hasCode
  rw [← hn]
  wp_sym_steps 5
  refine sepWP_of_pre_eq (by ac_rfl) (call_memcpy hmc _ (ptr + BitVec.ofNat 64 len)
    (s.sp + 688#64) node (by omega)
    (((s.sp + 416#64) ↦₆₄ ptr) ∗ ((s.sp + 424#64) ↦₆₄ old) ∗ F) 0x227ed8#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm, hx24]
  · simp [wp_norm]
  · simp [wp_norm, hn]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  rw [← hspf]
  wp_sym_steps 5
  have hl : BitVec.ofNat 64 len + 16#64 = BitVec.ofNat 64 (len + 16) := by rw [BitVec.ofNat_add]
  have h28 : BitVec.setWidth 64 (BitVec.ofNat 32 r - 1#32) =
      BitVec.ofNat 64 (r - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have h19 : BitVec.setWidth 64 (BitVec.ofNat 32 j + 1#32) =
      BitVec.ofNat 64 (j + 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hK : ∀ s' : State, KeepRegs KC2 sf s' → KeepRegs KC2 s s' := by
    intro s' hk
    refine ⟨fun q hq => ?_, ?_, ?_⟩
    · rw [hk.1 q hq]
      simp only [KC2, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with h | h | h | h | h | h <;> subst h <;>
        simp [wp_norm, c20, c21, c22, c23, c25, c26, c27]
    · simp [wp_norm, hk.2.1, cfp]
    · simp [wp_norm, hk.2.2, cv]
  by_cases h1 : r = 1
  · subst h1
    simp only [show (BitVec.setWidth 32 (BitVec.ofNat 64 1) != 1#32) = false from rfl,
      Bool.false_eq_true, ite_false]
    wp_sym_steps 1
    refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrunf])
      (by unfold State.spAligned at *; simpa [wp_norm] using half) (by simp [wp_norm, hspf])
      (by simp [wp_norm, h19]) (by simp [wp_norm, hl]) (by simp [wp_norm, c25]) (by simp [wp_norm, h28])
      (hK _ ⟨fun q hq => ?_, ?_, ?_⟩))
    · simp only [wp_norm, hl, hspf]; ac_rfl
    · simp only [KC2, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]
  · have hne : (BitVec.setWidth 32 (BitVec.ofNat 64 r) != 1#32) = true := by
      simp only [bne_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    simp only [hne, ite_true]
    refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm, h1]) (by simp [wp_norm, hrunf])
      (by unfold State.spAligned at *; simpa [wp_norm] using half) (by simp [wp_norm, hspf])
      (by simp [wp_norm, h19]) (by simp [wp_norm, hl]) (by simp [wp_norm, c25]) (by simp [wp_norm, h28])
      (hK _ ⟨fun q hq => ?_, ?_, ?_⟩))
    · simp only [wp_norm, hl, hspf]; ac_rfl
    · simp only [KC2, List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

end Harness.Shake.Sig16
