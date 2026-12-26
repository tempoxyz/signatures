/-
`wots_digits::<16>`'s checksum loop (`0x217dc4` to `0x217e10`): copy the digit `Vec` to `sp`, then
`acc += 15 - d` over its 32 digits.
-/
import Harness.Shake.WDig16Loop
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.WDig

namespace Harness.Shake.WDig16
arm64_proof_prelude

theorem csub (a d : Nat) (hd : d ≤ 15) (ha : a < 2 ^ 31) :
    BitVec.ofNat 32 a - BitVec.ofNat 32 d + 15#32 = BitVec.ofNat 32 (a + 15 - d) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega

theorem cult (a d : Nat) (hd : d ≤ 15) (ha : a < 2 ^ 31) :
    (BitVec.ofNat 32 (a + 15 - d)).ult (BitVec.ofNat 32 a) = false := by
  simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega

set_option maxHeartbeats 16000000 in
theorem cstep (s : State) (ptr : BitVec 64) (ds : List Nat) (i : Nat)
    (hds : ds.length = 32) (hle : ∀ x ∈ ds, x ≤ 15) (hi : i < 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217ddc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx8 : s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 i)
    (hx9 : s.readReg64 (.gpr 9#5) = ptr)
    (hx10 : s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 32)
    (hx11 : s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (15 * i - (ds.take i).sum))
    (hnext : ∀ s' : State, s'.pc = (if i + 1 = 32 then 0x217e10#64 else 0x217ddc#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 8#5) = BitVec.ofNat 64 (i + 1) →
      s'.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (15 * (i + 1) - (ds.take (i + 1)).sum) →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (15 * (i + 1) - (ds.take (i + 1)).sum) →
      KeepRegs [9#5, 10#5, 19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s' ((ptr ↦ₛ enc ds) ∗ F) post) :
    SepWP Harness.Text.textProg target s ((ptr ↦ₛ enc ds) ∗ F) post := by
  have hcode := wdig16_hasCode
  have hd := hle ds[i] (List.getElem_mem (by omega))
  have hs := sum_le (ds.take i) (fun x hx => hle x (List.mem_of_mem_take hx))
  rw [List.length_take, Nat.min_eq_left (by omega)] at hs
  rw [enc_focus ptr ds i (by omega), ← shl2 i (by omega)]
  have hult : (15#32).ult (BitVec.ofNat 32 ds[i]) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  wp_sym_steps 5
  try simp only [hult, Bool.false_eq_true, ite_false]
  wp_sym_steps 4
  have hacc : 15 * i - (ds.take i).sum < 2 ^ 31 := by omega
  rw [w32_of _ (by omega), csub _ _ hd hacc, cult _ _ hd hacc]
  simp only [Bool.false_eq_true, ite_false]
  wp_sym_steps 4
  have hnew : 15 * i - (ds.take i).sum + 15 - ds[i] = 15 * (i + 1) - (ds.take (i + 1)).sum := by
    rw [sum_take_succ ds i (by omega)]; omega
  rw [w64_of32 _ (by omega), add1, hnew, bne, beqN i 32 hi (by decide), shl2 i (by omega),
    ← enc_focus ptr ds i (by omega)]
  refine hnext _ (by by_cases h : i + 1 = 32 <;> simp [wp_norm, h]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 16000000 in
/-- The loop from `0x217ddc` with `r` digits left. -/
theorem cloop (ptr : BitVec 64) (ds : List Nat) (hds : ds.length = 32) (hle : ∀ x ∈ ds, x ≤ 15)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop) (r : Nat) :
    ∀ (i : Nat) (s : State), i + r = 32 → 0 < r →
    s.pc = 0x217ddc#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 8#5) = BitVec.ofNat 64 i → s.readReg64 (.gpr 9#5) = ptr →
    s.readReg64 (.gpr 10#5) = BitVec.ofNat 64 32 →
    s.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (15 * i - (ds.take i).sum) →
    (∀ s' : State, s'.pc = 0x217e10#64 → s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (15 * 32 - ds.sum) →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s' ((ptr ↦ₛ enc ds) ∗ F) post) →
    SepWP Harness.Text.textProg target s ((ptr ↦ₛ enc ds) ∗ F) post := by
  induction r with
  | zero => intro i s hr h0; omega
  | succ r ih =>
    intro i s hr _ hpc hrun hal hx8 hx9 hx10 hx11 hnext
    refine cstep s ptr ds i hds hle (by omega) F target post hpc hrun hal hx8 hx9 hx10 hx11 ?_
    intro s1 hpc1 hrun1 hal1 hsp1 h8 h11 h12 hk1
    by_cases hlast : i + 1 = 32
    · simp only [hlast, ↓reduceIte] at hpc1
      have htk : ds.take (i + 1) = ds := by rw [hlast, ← hds, List.take_length]
      rw [htk, hlast] at h12
      exact hnext s1 hpc1 hrun1 hal1 hsp1 h12 (KeepRegs.mono (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with h | h | h | h | h | h | h | h | h | h <;> simp [h]) hk1)
    · simp only [hlast, ↓reduceIte] at hpc1
      refine ih (i + 1) s1 (by omega) (by omega) hpc1 hrun1 hal1 h8
        (by rw [hk1.1 9#5 (by simp), hx9]) (by rw [hk1.1 10#5 (by simp), hx10]) h11 ?_
      intro s' hpc' hrun' hal' hsp' h12' hk'
      exact hnext s' hpc' hrun' hal' (hsp'.trans hsp1) h12' (KeepRegs.trans (KeepRegs.mono (by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with h | h | h | h | h | h | h | h | h | h <;> simp [h]) hk1) hk')

set_option maxHeartbeats 16000000 in
/-- `0x217dc4`: `(cap, ptr, 32)` copied to `sp`, then the checksum accumulated to `0x217e10`. -/
theorem csum (s : State) (ptr w0 w1 w2 : BitVec 64) (ds : List Nat) (cap : Nat)
    (hds : ds.length = 32) (hle : ∀ x ∈ ds, x ≤ 15)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x217dc4#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x217e10#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (15 * 32 - ds.sum) →
      KeepRegs [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        ((ptr ↦ₛ enc ds) ∗ ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 32#64) ↦₆₄ ptr) ∗
          ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 32) ∗ (s.sp ↦₆₄ BitVec.ofNat 64 cap) ∗
          ((s.sp + 8#64) ↦₆₄ ptr) ∗ ((s.sp + 16#64) ↦₆₄ BitVec.ofNat 64 32) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((ptr ↦ₛ enc ds) ∗ ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 cap) ∗ ((s.sp + 32#64) ↦₆₄ ptr) ∗
          ((s.sp + 40#64) ↦₆₄ BitVec.ofNat 64 32) ∗ (s.sp ↦₆₄ w0) ∗
          ((s.sp + 8#64) ↦₆₄ w1) ∗ ((s.sp + 16#64) ↦₆₄ w2) ∗ F) post := by
  have hcode := wdig16_hasCode
  wp_sym_steps 6
  refine cloop ptr ds hds hle _ target post 32 0 _ (by omega) (by omega) (by simp [wp_norm])
    (by simp [wp_norm, hrun]) (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_
  intro s' hpc' hrun' hal' hsp' h12 hk'
  refine hnext s' hpc' hrun' hal' (by rw [hsp']; simp [wp_norm]) h12 (KeepRegs.trans ?_ hk')
  refine ⟨fun r hr => ?_, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]

end Harness.Shake.WDig16
