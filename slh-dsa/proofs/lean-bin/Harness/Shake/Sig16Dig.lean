/-
`slh_sign_internal::<16>`'s two digest loops (`0x2278bc`, `0x22790c`): the tree and leaf index
bytes, big-endian, as `Spec.toInt`.
-/
import Harness.Shake.Sig16Code
import Harness.Shake.Vfy16Dig
import Harness.Keep
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps

namespace Harness.Shake.Sig16

arm64_proof_prelude

/-- What the tree-index loop leaves alone. -/
abbrev K_dt : List (BitVec 5) := [0#5, 1#5, 2#5, 8#5, 9#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- One pass of the tree-index loop at `0x2278bc`: the next byte into the accumulator `x10`. -/
theorem dt_body (s : State) (base : BitVec 64) (bytes : List (BitVec 8)) (i c acc : Nat)
    (hi : i < bytes.length) (hc : 0 < c) (hc64 : c < 2 ^ 64) (hacc : acc < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2278bc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hxp : s.readReg64 (.gpr 12#5) = base + BitVec.ofNat 64 i)
    (hxc : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 c)
    (hxa : s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 acc)
    (hnext : ∀ s' : State, s'.pc = (if c = 1 then 0x2278cc#64 else 0x2278bc#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 12#5) = base + BitVec.ofNat 64 (i + 1) →
      s'.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (c - 1) →
      s'.readReg64 (.gpr 10#5) = BitVec.ofNat 64 ((acc * 256 + bytes[i].toNat) % 2 ^ 64) →
      KeepRegs K_dt s s' →
      SepWP Harness.Text.textProg target s' ((base ↦ₛ bytes) ∗ F) post) :
    SepWP Harness.Text.textProg target s ((base ↦ₛ bytes) ∗ F) post := by
  have hcode := sig16_hasCode
  rw [pointsToBytes_focus base bytes i 1 (by omega)]
  have hsl : ProofLib.ByteSlice.slice bytes i 1 = [bytes[i]] := by
    unfold ProofLib.ByteSlice.slice; rw [List.drop_eq_getElem_cons hi]; rfl
  rw [hsl, pointsToBytes_singleton]
  wp_sym_steps 4
  rw [← pointsToBytes_singleton, ← hsl, ← pointsToBytes_focus base bytes i 1 (by omega)]
  rw [Vfy16.orr64 _ acc hacc, Vfy16.sub1 c hc, Vfy16.bneN c 1 hc64 (by decide),
    show base + BitVec.ofNat 64 i + 1#64 = base + BitVec.ofNat 64 (i + 1) from by
      rw [BitVec.add_assoc, Fpk16.add1]]
  refine hnext _ (by by_cases h : c = 1 <;> simp [wp_norm, h]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [K_dt, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 8000000 in
/-- The tree-index loop with `c` bytes left: `x10` ends as the big-endian integer of
`bytes[st, st + j + c)`, mod `2^64`. -/
theorem dt (base : BitVec 64) (bytes : List (BitVec 8)) (st : Nat) (c : Nat) :
    ∀ (j : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    0 < c → st + j + c ≤ bytes.length → c < 2 ^ 64 →
    s.pc = 0x2278bc#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 12#5) = base + BitVec.ofNat 64 (st + j) →
    s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 c →
    s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (Spec.toInt ((bytes.drop st).take j) % 2 ^ 64) →
    (∀ s' : State, s'.pc = 0x2278cc#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 10#5) =
        BitVec.ofNat 64 (Spec.toInt ((bytes.drop st).take (j + c)) % 2 ^ 64) →
      KeepRegs K_dt s s' →
      SepWP Harness.Text.textProg target s' ((base ↦ₛ bytes) ∗ F) post) →
    SepWP Harness.Text.textProg target s ((base ↦ₛ bytes) ∗ F) post := by
  induction c with
  | zero => intro j s F target post h; omega
  | succ c ih =>
    intro j s F target post _ hL hc64 hpc hrun hal hxp hxc hxa hnext
    refine dt_body s base bytes (st + j) (c + 1) _ (by omega) (by omega) hc64
      (Nat.mod_lt _ (by decide)) F target post hpc hrun hal hxp hxc hxa ?_
    intro s1 hpc1 hrun1 hal1 hsp1 h11 h12 h10 hk1
    rw [Vfy16.acc_step bytes st j (by omega)] at h10
    by_cases h0 : c = 0
    · subst h0
      rw [if_pos rfl] at hpc1
      exact hnext s1 hpc1 hrun1 hal1 hsp1 h10 hk1
    · rw [if_neg (by omega)] at hpc1
      refine ih (j + 1) s1 F target post (by omega) (by omega) (by omega) hpc1 hrun1 hal1
        (by rw [h11]; congr 2) (by rw [h12]; rfl) h10 ?_
      intro s' hpc' hrun' hal' hsp' h10' hk'
      exact hnext s' hpc' hrun' hal' (hsp'.trans hsp1)
        (by rw [h10', show j + 1 + c = j + (c + 1) by omega]) (hk1.trans hk')

/-- What the leaf-index loop leaves alone. -/
abbrev K_dl : List (BitVec 5) := [0#5, 1#5, 2#5, 12#5, 13#5, 14#5, 16#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5]

set_option maxHeartbeats 16000000 in
/-- One pass of the leaf-index loop at `0x22790c`: the next byte into the accumulator `x8`. -/
theorem dl_body (s : State) (base : BitVec 64) (bytes : List (BitVec 8)) (i c acc : Nat)
    (hi : i < bytes.length) (hc : 0 < c) (hc64 : c < 2 ^ 64) (hacc : acc < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22790c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hxp : s.readReg64 (.gpr 10#5) = base + BitVec.ofNat 64 i)
    (hxc : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 c)
    (hxa : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 acc)
    (hnext : ∀ s' : State, s'.pc = (if c = 1 then 0x22791c#64 else 0x22790c#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 10#5) = base + BitVec.ofNat 64 (i + 1) →
      s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (c - 1) →
      s'.readReg64 (.gpr 8#5) = BitVec.ofNat 64 ((acc * 256 + bytes[i].toNat) % 2 ^ 64) →
      KeepRegs K_dl s s' →
      SepWP Harness.Text.textProg target s' ((base ↦ₛ bytes) ∗ F) post) :
    SepWP Harness.Text.textProg target s ((base ↦ₛ bytes) ∗ F) post := by
  have hcode := sig16_hasCode
  rw [pointsToBytes_focus base bytes i 1 (by omega)]
  have hsl : ProofLib.ByteSlice.slice bytes i 1 = [bytes[i]] := by
    unfold ProofLib.ByteSlice.slice; rw [List.drop_eq_getElem_cons hi]; rfl
  rw [hsl, pointsToBytes_singleton]
  wp_sym_steps 4
  rw [← pointsToBytes_singleton, ← hsl, ← pointsToBytes_focus base bytes i 1 (by omega)]
  rw [Vfy16.orr64 _ acc hacc, Vfy16.sub1 c hc, Vfy16.bneN c 1 hc64 (by decide),
    show base + BitVec.ofNat 64 i + 1#64 = base + BitVec.ofNat 64 (i + 1) from by
      rw [BitVec.add_assoc, Fpk16.add1]]
  refine hnext _ (by by_cases h : c = 1 <;> simp [wp_norm, h]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [K_dl, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 8000000 in
/-- The leaf-index loop with `c` bytes left: `x8` ends as the big-endian integer of
`bytes[st, st + j + c)`, mod `2^64`. -/
theorem dl (base : BitVec 64) (bytes : List (BitVec 8)) (st : Nat) (c : Nat) :
    ∀ (j : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    0 < c → st + j + c ≤ bytes.length → c < 2 ^ 64 →
    s.pc = 0x22790c#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 10#5) = base + BitVec.ofNat 64 (st + j) →
    s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 c →
    s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (Spec.toInt ((bytes.drop st).take j) % 2 ^ 64) →
    (∀ s' : State, s'.pc = 0x22791c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) =
        BitVec.ofNat 64 (Spec.toInt ((bytes.drop st).take (j + c)) % 2 ^ 64) →
      KeepRegs K_dl s s' →
      SepWP Harness.Text.textProg target s' ((base ↦ₛ bytes) ∗ F) post) →
    SepWP Harness.Text.textProg target s ((base ↦ₛ bytes) ∗ F) post := by
  induction c with
  | zero => intro j s F target post h; omega
  | succ c ih =>
    intro j s F target post _ hL hc64 hpc hrun hal hxp hxc hxa hnext
    refine dl_body s base bytes (st + j) (c + 1) _ (by omega) (by omega) hc64
      (Nat.mod_lt _ (by decide)) F target post hpc hrun hal hxp hxc hxa ?_
    intro s1 hpc1 hrun1 hal1 hsp1 h11 h12 h10 hk1
    rw [Vfy16.acc_step bytes st j (by omega)] at h10
    by_cases h0 : c = 0
    · subst h0
      rw [if_pos rfl] at hpc1
      exact hnext s1 hpc1 hrun1 hal1 hsp1 h10 hk1
    · rw [if_neg (by omega)] at hpc1
      refine ih (j + 1) s1 F target post (by omega) (by omega) (by omega) hpc1 hrun1 hal1
        (by rw [h11]; congr 2) (by rw [h12]; rfl) h10 ?_
      intro s' hpc' hrun' hal' hsp' h10' hk'
      exact hnext s' hpc' hrun' hal' (hsp'.trans hsp1)
        (by rw [h10', show j + 1 + c = j + (c + 1) by omega]) (hk1.trans hk')

end Harness.Shake.Sig16
