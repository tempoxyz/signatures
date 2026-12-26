/-
`slh_verify_with::<Shake, 24>`'s two digest loops (`0x232ea4`, `0x232edc`): the tree and leaf
index bytes, big-endian, as `Spec.toInt`.
-/
import Harness.Shake.Vfy24Code
import Harness.Shake.Vfy16Dig
open Arm64 ProofLib Harness.MemOps
open Harness.Shake.Vfy16 (orr64 sub1 K1 K2 acc_step bneN add1)

namespace Harness.Shake.Vfy24

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
/-- One pass of the loop at `0x232ea4`: the next byte into the accumulator `x9`. -/
theorem loop1_body (s : State) (base : BitVec 64) (bytes : List (BitVec 8)) (i c acc : Nat)
    (hi : i < bytes.length) (hc : 0 < c) (hc64 : c < 2 ^ 64) (hacc : acc < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232ea4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx13 : s.readReg64 (.gpr 13#5) = base + BitVec.ofNat 64 i)
    (hx12 : s.readReg64 (.gpr 12#5) = BitVec.ofNat 64 c)
    (hx9 : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 acc)
    (hnext : ∀ s' : State, s'.pc = (if c = 1 then 0x232eb4#64 else 0x232ea4#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 13#5) = base + BitVec.ofNat 64 (i + 1) →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (c - 1) →
      s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 ((acc * 256 + bytes[i].toNat) % 2 ^ 64) →
      KeepRegsV K1 s s' →
      SepWP Harness.Text.textProg target s' ((base ↦ₛ bytes) ∗ F) post) :
    SepWP Harness.Text.textProg target s ((base ↦ₛ bytes) ∗ F) post := by
  have hcode := vfy24_hasCode
  rw [pointsToBytes_focus base bytes i 1 (by omega)]
  have hsl : ProofLib.ByteSlice.slice bytes i 1 = [bytes[i]] := by
    unfold ProofLib.ByteSlice.slice; rw [List.drop_eq_getElem_cons hi]; rfl
  rw [hsl, pointsToBytes_singleton]
  wp_sym_steps 4
  rw [← pointsToBytes_singleton, ← hsl, ← pointsToBytes_focus base bytes i 1 (by omega)]
  rw [orr64 _ acc hacc, sub1 c hc, bneN c 1 hc64 (by decide),
    show base + BitVec.ofNat 64 i + 1#64 = base + BitVec.ofNat 64 (i + 1) from by
      rw [BitVec.add_assoc, add1]]
  refine hnext _ (by by_cases h : c = 1 <;> simp [wp_norm, h]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [K1, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst h <;> simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 8000000 in
/-- The loop at `0x232ea4` with `c` bytes left: `x9` ends as the big-endian integer of
`bytes[st, st + j + c)`, mod `2^64`. -/
theorem loop1 (base : BitVec 64) (bytes : List (BitVec 8)) (st : Nat) (c : Nat) :
    ∀ (j : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    0 < c → st + j + c ≤ bytes.length → c < 2 ^ 64 →
    s.pc = 0x232ea4#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 13#5) = base + BitVec.ofNat 64 (st + j) →
    s.readReg64 (.gpr 12#5) = BitVec.ofNat 64 c →
    s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (Spec.toInt ((bytes.drop st).take j) % 2 ^ 64) →
    (∀ s' : State, s'.pc = 0x232eb4#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 9#5) =
        BitVec.ofNat 64 (Spec.toInt ((bytes.drop st).take (j + c)) % 2 ^ 64) →
      KeepRegsV K1 s s' →
      SepWP Harness.Text.textProg target s' ((base ↦ₛ bytes) ∗ F) post) →
    SepWP Harness.Text.textProg target s ((base ↦ₛ bytes) ∗ F) post := by
  induction c with
  | zero => intro j s F target post h; omega
  | succ c ih =>
    intro j s F target post _ hL hc64 hpc hrun hal hx13 hx12 hx9 hnext
    refine loop1_body s base bytes (st + j) (c + 1) _ (by omega) (by omega) hc64 (Nat.mod_lt _ (by decide))
      F target post hpc hrun hal hx13 hx12 hx9 ?_
    intro s1 hpc1 hrun1 hal1 hsp1 h13 h12 h9 hk1
    rw [acc_step bytes st j (by omega)] at h9
    by_cases h0 : c = 0
    · subst h0
      rw [if_pos rfl] at hpc1
      exact hnext s1 hpc1 hrun1 hal1 hsp1 h9 hk1
    · rw [if_neg (by omega)] at hpc1
      refine ih (j + 1) s1 F target post (by omega) (by omega) (by omega) hpc1 hrun1 hal1
        (by rw [h13]; congr 2) (by rw [h12]; rfl) h9 ?_
      intro s' hpc' hrun' hal' hsp' h9' hk'
      exact hnext s' hpc' hrun' hal' (hsp'.trans hsp1)
        (by rw [h9', show j + 1 + c = j + (c + 1) by omega]) (hk1.trans hk')

set_option maxHeartbeats 16000000 in
/-- One pass of the loop at `0x232edc`: the next byte into the accumulator `x11`. -/
theorem loop2_body (s : State) (base : BitVec 64) (bytes : List (BitVec 8)) (i c acc : Nat)
    (hi : i < bytes.length) (hc : 0 < c) (hc64 : c < 2 ^ 64) (hacc : acc < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x232edc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx10 : s.readReg64 (.gpr 10#5) = base + BitVec.ofNat 64 i)
    (hx12 : s.readReg64 (.gpr 12#5) = BitVec.ofNat 64 c)
    (hx11 : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 acc)
    (hnext : ∀ s' : State, s'.pc = (if c = 1 then 0x232eec#64 else 0x232edc#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 10#5) = base + BitVec.ofNat 64 (i + 1) →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (c - 1) →
      s'.readReg64 (.gpr 11#5) = BitVec.ofNat 64 ((acc * 256 + bytes[i].toNat) % 2 ^ 64) →
      KeepRegsV K2 s s' →
      SepWP Harness.Text.textProg target s' ((base ↦ₛ bytes) ∗ F) post) :
    SepWP Harness.Text.textProg target s ((base ↦ₛ bytes) ∗ F) post := by
  have hcode := vfy24_hasCode
  rw [pointsToBytes_focus base bytes i 1 (by omega)]
  have hsl : ProofLib.ByteSlice.slice bytes i 1 = [bytes[i]] := by
    unfold ProofLib.ByteSlice.slice; rw [List.drop_eq_getElem_cons hi]; rfl
  rw [hsl, pointsToBytes_singleton]
  wp_sym_steps 4
  rw [← pointsToBytes_singleton, ← hsl, ← pointsToBytes_focus base bytes i 1 (by omega)]
  rw [orr64 _ acc hacc, sub1 c hc, bneN c 1 hc64 (by decide),
    show base + BitVec.ofNat 64 i + 1#64 = base + BitVec.ofNat 64 (i + 1) from by
      rw [BitVec.add_assoc, add1]]
  refine hnext _ (by by_cases h : c = 1 <;> simp [wp_norm, h]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [K2, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
      subst h <;> simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 8000000 in
/-- The loop at `0x232edc` with `c` bytes left: `x11` ends as the big-endian integer of
`bytes[st, st + j + c)`, mod `2^64`. -/
theorem loop2 (base : BitVec 64) (bytes : List (BitVec 8)) (st : Nat) (c : Nat) :
    ∀ (j : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    0 < c → st + j + c ≤ bytes.length → c < 2 ^ 64 →
    s.pc = 0x232edc#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 10#5) = base + BitVec.ofNat 64 (st + j) →
    s.readReg64 (.gpr 12#5) = BitVec.ofNat 64 c →
    s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (Spec.toInt ((bytes.drop st).take j) % 2 ^ 64) →
    (∀ s' : State, s'.pc = 0x232eec#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 11#5) =
        BitVec.ofNat 64 (Spec.toInt ((bytes.drop st).take (j + c)) % 2 ^ 64) →
      KeepRegsV K2 s s' →
      SepWP Harness.Text.textProg target s' ((base ↦ₛ bytes) ∗ F) post) →
    SepWP Harness.Text.textProg target s ((base ↦ₛ bytes) ∗ F) post := by
  induction c with
  | zero => intro j s F target post h; omega
  | succ c ih =>
    intro j s F target post _ hL hc64 hpc hrun hal hx10 hx12 hx11 hnext
    refine loop2_body s base bytes (st + j) (c + 1) _ (by omega) (by omega) hc64 (Nat.mod_lt _ (by decide))
      F target post hpc hrun hal hx10 hx12 hx11 ?_
    intro s1 hpc1 hrun1 hal1 hsp1 h10 h12 h11 hk1
    rw [acc_step bytes st j (by omega)] at h11
    by_cases h0 : c = 0
    · subst h0
      rw [if_pos rfl] at hpc1
      exact hnext s1 hpc1 hrun1 hal1 hsp1 h11 hk1
    · rw [if_neg (by omega)] at hpc1
      refine ih (j + 1) s1 F target post (by omega) (by omega) (by omega) hpc1 hrun1 hal1
        (by rw [h10]; congr 2) (by rw [h12]; rfl) h11 ?_
      intro s' hpc' hrun' hal' hsp' h11' hk'
      exact hnext s' hpc' hrun' hal' (hsp'.trans hsp1)
        (by rw [h11', show j + 1 + c = j + (c + 1) by omega]) (hk1.trans hk')

end Harness.Shake.Vfy24
