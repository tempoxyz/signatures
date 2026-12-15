/-
`slh_sign_internal::<16>`'s two digest loops (`0x22a3cc`, `0x22a3fc`): the tree and leaf index
bytes, big-endian, as `Spec.toInt`.
-/
import Harness.Shake.Sign16Code
import Harness.Shake.Vfy16Nat
import Harness.Shake.WDigBase
import Harness.Keep
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps

namespace Harness.Shake.Sign16

arm64_proof_prelude

theorem orr64 (b : BitVec 8) (acc : Nat) (h : acc < 2 ^ 64) :
    BitVec.zeroExtend 64 b ||| BitVec.ofNat 64 acc <<< 8 =
      BitVec.ofNat 64 ((acc * 256 + b.toNat) % 2 ^ 64) := by
  have hb := b.isLt
  have h1 : BitVec.ofNat 64 acc <<< 8 = BitVec.ofNat 64 ((acc % 2 ^ 56) <<< 8) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have h2 : BitVec.zeroExtend 64 b = BitVec.ofNat 64 b.toNat := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth, BitVec.truncate_eq_setWidth,
      BitVec.toNat_ofNat]; try omega
  rw [h1, h2]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_or, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (a := b.toNat) (by omega),
    Nat.mod_eq_of_lt (a := (acc % 2 ^ 56) <<< 8) (by rw [Nat.shiftLeft_eq]; omega),
    Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt (by omega : b.toNat < 2 ^ 8), Nat.shiftLeft_eq]
  try omega

theorem sub1 (c : Nat) (hc : 0 < c) : BitVec.ofNat 64 c - 1#64 = BitVec.ofNat 64 (c - 1) := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

/-- What the loop at `0x22a3cc` leaves alone. -/
abbrev K_dt : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 10#5, 11#5, 15#5, 16#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 16000000 in
/-- One pass of the loop at `0x22a3cc`: the next byte into the accumulator `x9`. -/
theorem dt_body (s : State) (base : BitVec 64) (bytes : List (BitVec 8)) (i c acc : Nat)
    (hi : i < bytes.length) (hc : 0 < c) (hc64 : c < 2 ^ 64) (hacc : acc < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a3cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hxp : s.readReg64 (.gpr 13#5) = base + BitVec.ofNat 64 i)
    (hxc : s.readReg64 (.gpr 12#5) = BitVec.ofNat 64 c)
    (hxa : s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 acc)
    (hnext : ∀ s' : State, s'.pc = (if c = 1 then 0x22a3dc#64 else 0x22a3cc#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 13#5) = base + BitVec.ofNat 64 (i + 1) →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (c - 1) →
      s'.readReg64 (.gpr 9#5) = BitVec.ofNat 64 ((acc * 256 + bytes[i].toNat) % 2 ^ 64) →
      KeepRegs K_dt s s' →
      SepWP Harness.Text.textProg target s' ((base ↦ₛ bytes) ∗ F) post) :
    SepWP Harness.Text.textProg target s ((base ↦ₛ bytes) ∗ F) post := by
  have hcode := sign16_hasCode
  rw [pointsToBytes_focus base bytes i 1 (by omega)]
  have hsl : ProofLib.ByteSlice.slice bytes i 1 = [bytes[i]] := by
    unfold ProofLib.ByteSlice.slice; rw [List.drop_eq_getElem_cons hi]; rfl
  rw [hsl, pointsToBytes_singleton]
  wp_sym_steps 4
  rw [← pointsToBytes_singleton, ← hsl, ← pointsToBytes_focus base bytes i 1 (by omega)]
  rw [orr64 _ acc hacc, sub1 c hc, Vfy16.bneN c 1 hc64 (by decide),
    show base + BitVec.ofNat 64 i + 1#64 = base + BitVec.ofNat 64 (i + 1) from by
      rw [BitVec.add_assoc, WDig.add1]]
  refine hnext _ (by by_cases h : c = 1 <;> simp [wp_norm, h]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [K_dt, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 8000000 in
/-- The loop at `0x22a3cc` with `c` bytes left: `x9` ends as the big-endian integer of
`bytes[st, st + j + c)`, mod `2^64`. -/
theorem dt (base : BitVec 64) (bytes : List (BitVec 8)) (st : Nat) (c : Nat) :
    ∀ (j : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    0 < c → st + j + c ≤ bytes.length → c < 2 ^ 64 →
    s.pc = 0x22a3cc#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 13#5) = base + BitVec.ofNat 64 (st + j) →
    s.readReg64 (.gpr 12#5) = BitVec.ofNat 64 c →
    s.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (Spec.toInt ((bytes.drop st).take j) % 2 ^ 64) →
    (∀ s' : State, s'.pc = 0x22a3dc#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 9#5) =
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

/-- What the loop at `0x22a3fc` leaves alone. -/
abbrev K_dl : List (BitVec 5) := [0#5, 1#5, 2#5, 3#5, 4#5, 5#5, 6#5, 7#5, 8#5, 9#5, 14#5, 15#5, 16#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5, 29#5]

set_option maxHeartbeats 16000000 in
/-- One pass of the loop at `0x22a3fc`: the next byte into the accumulator `x11`. -/
theorem dl_body (s : State) (base : BitVec 64) (bytes : List (BitVec 8)) (i c acc : Nat)
    (hi : i < bytes.length) (hc : 0 < c) (hc64 : c < 2 ^ 64) (hacc : acc < 2 ^ 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22a3fc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hxp : s.readReg64 (.gpr 10#5) = base + BitVec.ofNat 64 i)
    (hxc : s.readReg64 (.gpr 12#5) = BitVec.ofNat 64 c)
    (hxa : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 acc)
    (hnext : ∀ s' : State, s'.pc = (if c = 1 then 0x22a40c#64 else 0x22a3fc#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 10#5) = base + BitVec.ofNat 64 (i + 1) →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (c - 1) →
      s'.readReg64 (.gpr 11#5) = BitVec.ofNat 64 ((acc * 256 + bytes[i].toNat) % 2 ^ 64) →
      KeepRegs K_dl s s' →
      SepWP Harness.Text.textProg target s' ((base ↦ₛ bytes) ∗ F) post) :
    SepWP Harness.Text.textProg target s ((base ↦ₛ bytes) ∗ F) post := by
  have hcode := sign16_hasCode
  rw [pointsToBytes_focus base bytes i 1 (by omega)]
  have hsl : ProofLib.ByteSlice.slice bytes i 1 = [bytes[i]] := by
    unfold ProofLib.ByteSlice.slice; rw [List.drop_eq_getElem_cons hi]; rfl
  rw [hsl, pointsToBytes_singleton]
  wp_sym_steps 4
  rw [← pointsToBytes_singleton, ← hsl, ← pointsToBytes_focus base bytes i 1 (by omega)]
  rw [orr64 _ acc hacc, sub1 c hc, Vfy16.bneN c 1 hc64 (by decide),
    show base + BitVec.ofNat 64 i + 1#64 = base + BitVec.ofNat 64 (i + 1) from by
      rw [BitVec.add_assoc, WDig.add1]]
  refine hnext _ (by by_cases h : c = 1 <;> simp [wp_norm, h]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [K_dl, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 8000000 in
/-- The loop at `0x22a3fc` with `c` bytes left: `x11` ends as the big-endian integer of
`bytes[st, st + j + c)`, mod `2^64`. -/
theorem dl (base : BitVec 64) (bytes : List (BitVec 8)) (st : Nat) (c : Nat) :
    ∀ (j : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    0 < c → st + j + c ≤ bytes.length → c < 2 ^ 64 →
    s.pc = 0x22a3fc#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 10#5) = base + BitVec.ofNat 64 (st + j) →
    s.readReg64 (.gpr 12#5) = BitVec.ofNat 64 c →
    s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (Spec.toInt ((bytes.drop st).take j) % 2 ^ 64) →
    (∀ s' : State, s'.pc = 0x22a40c#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp →
      s'.readReg64 (.gpr 11#5) =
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

end Harness.Shake.Sign16
