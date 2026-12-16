/-
`compress_portable`'s round loop (`0x221484`): round `t` of FIPS 180-4 §6.4.2 step 3 for
`t = 0 … 79`, with `K_t` read from the read-only table at `0x200808` and `W_t` from the copy of the
schedule at `p`. The working variables live in `x7, x5, x1, x0, x6, x20, x18, x17`.
-/
import Harness.Sha2.Sha512CompressBase
open Arm64 ProofLib Harness.MemOps

namespace Harness.Sha2.C512

arm64_proof_prelude

/-- The working variables `(a, …, h)` in the registers the loop keeps them in. -/
def Regs8 (s : State) (v : Spec.SHA512.State) : Prop :=
  s.readReg64 (.gpr 7#5) = v.1 ∧ s.readReg64 (.gpr 5#5) = v.2.1 ∧
  s.readReg64 (.gpr 1#5) = v.2.2.1 ∧ s.readReg64 (.gpr 0#5) = v.2.2.2.1 ∧
  s.readReg64 (.gpr 6#5) = v.2.2.2.2.1 ∧ s.readReg64 (.gpr 20#5) = v.2.2.2.2.2.1 ∧
  s.readReg64 (.gpr 18#5) = v.2.2.2.2.2.2.1 ∧ s.readReg64 (.gpr 17#5) = v.2.2.2.2.2.2.2

/-- The working variables after `t` rounds. -/
def rounds (wl : List (BitVec 64)) (st0 : Spec.SHA512.State) (t : Nat) : Spec.SHA512.State :=
  (List.range t).foldl (Spec.SHA512.round wl) st0

theorem rounds_succ (wl : List (BitVec 64)) (st0 : Spec.SHA512.State) (t : Nat) :
    rounds wl st0 (t + 1) = Spec.SHA512.round wl (rounds wl st0 t) t := by
  simp [rounds, List.range_succ, List.foldl_append]

theorem K_length : Spec.SHA512.K.length = 80 := by decide

theorem K_getD (t : Nat) (ht : t < 80) : Spec.SHA512.K[t]! = Spec.SHA512.K.getD t 0#64 := by
  rw [getElem!_pos Spec.SHA512.K t (by rw [K_length]; exact ht)]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show t < Spec.SHA512.K.length by rw [K_length]; exact ht)]

theorem pre_eq {prog : Program} {target_pc : BitVec 64}
    {s : State} {P P' : SepProp} {post : State → SepProp → Prop}
    (hP : P' = P) (h : SepWP prog target_pc s P' post) :
    SepWP prog target_pc s P post := by
  rw [← hP]; exact h

set_option maxHeartbeats 16000000 in
/-- One round. -/
theorem round_body (s : State) (p : BitVec 64) (wl : List (BitVec 64)) (t : Nat) (ht : t < 80)
    (a b c d e f g h w : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x221484#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx3 : s.readReg64 (.gpr 3#5) = 0x200808#64) (hx21 : s.readReg64 (.gpr 21#5) = p)
    (hx13 : s.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (8 * t))
    (h7 : s.readReg64 (.gpr 7#5) = a) (h5 : s.readReg64 (.gpr 5#5) = b) (h1 : s.readReg64 (.gpr 1#5) = c)
    (h0 : s.readReg64 (.gpr 0#5) = d) (h6 : s.readReg64 (.gpr 6#5) = e) (h20 : s.readReg64 (.gpr 20#5) = f)
    (h18 : s.readReg64 (.gpr 18#5) = g) (h17 : s.readReg64 (.gpr 17#5) = h)
    (hw : wl[t]! = w)
    (hnext : ∀ s' : State, s'.pc = (if t + 1 = 80 then 0x221510#64 else 0x221484#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (8 * (t + 1)) →
      Regs8 s' (Spec.SHA512.round wl (a, b, c, d, e, f, g, h) t) →
      s'.readReg64 (.gpr 4#5) = a → s'.readReg64 (.gpr 2#5) = e →
      KeepRegs [3#5, 8#5, 9#5, 10#5, 11#5, 12#5, 14#5, 15#5, 16#5, 19#5, 21#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((0x200808#64 + BitVec.ofNat 64 (8 * t)) ↦₆₄ᵣ Spec.SHA512.K.getD t 0#64) ∗
         ((p + BitVec.ofNat 64 (8 * t)) ↦₆₄ w) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((0x200808#64 + BitVec.ofNat 64 (8 * t)) ↦₆₄ᵣ Spec.SHA512.K.getD t 0#64) ∗
       ((p + BitVec.ofNat 64 (8 * t)) ↦₆₄ w) ∗ F) post := by
  have hcode := c512_hasCode
  wp_sym_steps 35
  have h8 : BitVec.ofNat 64 (8 * t) + 8#64 = BitVec.ofNat 64 (8 * (t + 1)) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  have hK := K_getD t ht
  refine hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, h8]) ?_ (by simp [wp_norm]) (by simp [wp_norm]) ?_
  · simp only [wp_norm]
    rw [h8]
    by_cases h79 : t = 79
    · subst h79; simp
    · have hne : BitVec.ofNat 64 (8 * (t + 1)) ≠ 640#64 := by
        intro heq; have := congrArg BitVec.toNat heq
        simp only [BitVec.toNat_ofNat] at this; omega
      simp [h79, hne]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [wp_norm, Spec.SHA512.round] <;>
      try rfl
    · rw [ror_eq a 28 (by decide), ror_eq e 14 (by decide), ch_eq, maj_eq, hK, hw]
      simp only [Spec.SHA512.bsig0, Spec.SHA512.bsig1]
      ac_rfl
    · rw [ror_eq e 14 (by decide), ch_eq, hK, hw]
      simp only [Spec.SHA512.bsig1]
      ac_rfl
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

theorem wcell (wl : List (BitVec 64)) (t : Nat) (ht : t < wl.length) :
    (wl.map some)[t]? = some (some wl[t]!) := by
  rw [List.getElem?_map, List.getElem?_eq_getElem ht, getElem!_pos wl t ht]; rfl

set_option maxHeartbeats 16000000 in
/-- The round loop from its header with `r` rounds to go. -/
theorem round_loop (p : BitVec 64) (wl : List (BitVec 64)) (hwl : wl.length = 80)
    (st0 : Spec.SHA512.State) (r : Nat) :
    ∀ (t : Nat) (s : State) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    t + r = 80 → 0 < r →
    s.pc = 0x221484#64 → s.status = .Running → s.spAligned = true →
    s.readReg64 (.gpr 3#5) = 0x200808#64 → s.readReg64 (.gpr 21#5) = p →
    s.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (8 * t) → Regs8 s (rounds wl st0 t) →
    (∀ s' : State, s'.pc = 0x221510#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → Regs8 s' (rounds wl st0 80) →
      s'.readReg64 (.gpr 4#5) = (rounds wl st0 80).2.1 →
      s'.readReg64 (.gpr 2#5) = (rounds wl st0 80).2.2.2.2.2.1 →
      KeepRegs [3#5, 8#5, 9#5, 10#5, 11#5, 12#5, 14#5, 15#5, 16#5, 19#5, 21#5, 25#5, 26#5, 27#5, 28#5] s s' →
      SepWP Harness.Text.textProg target s'
        ((0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ cells p 0 (wl.map some) ∗ F) post) →
    SepWP Harness.Text.textProg target s
      ((0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ cells p 0 (wl.map some) ∗ F) post := by
  induction r with
  | zero => intro t s F target post hr h0; omega
  | succ r ih =>
    intro t s F target post hr _ hpc hrun hal hx3 hx21 hx13 hregs hnext
    have ht : t < 80 := by omega
    have hK := ktab_focus 0x200808#64 Spec.SHA512.K t (by rw [K_length]; exact ht)
    have hW := cells_focus p (wl.map some) 0 t (wl[t]!) (wcell wl t (by omega))
    simp only [Nat.zero_add] at hW
    have hfold : ((0x200808#64 ↦₆₄ᵣ* Spec.SHA512.K) ∗ cells p 0 (wl.map some) ∗ F) =
        (((0x200808#64 + BitVec.ofNat 64 (8 * t)) ↦₆₄ᵣ Spec.SHA512.K.getD t 0#64) ∗
         ((p + BitVec.ofNat 64 (8 * t)) ↦₆₄ wl[t]!) ∗
         ((pointsToArray 8 (· ↦₆₄ᵣ ·) 0x200808#64 (Spec.SHA512.K.take t) ∗
          pointsToArray 8 (· ↦₆₄ᵣ ·) (0x200808#64 + BitVec.ofNat 64 (8 * (t + 1))) (Spec.SHA512.K.drop (t + 1))) ∗
          cells p 0 ((wl.map some).set t none) ∗ F)) := by
      rw [hK, hW]; ac_rfl
    obtain ⟨h7, h5, h1, h0, h6, h20, h18, h17⟩ := hregs
    rw [hfold]
    refine round_body s p wl t ht _ _ _ _ _ _ _ _ _ _ target post hpc hrun hal hx3 hx21 hx13
      h7 h5 h1 h0 h6 h20 h18 h17 rfl ?_
    intro s1 hpc1 hrun1 hal1 hsp1 h13 hr1 h4 h2 hk1
    rw [← hfold]
    have hr1' : Regs8 s1 (rounds wl st0 (t + 1)) := by rw [rounds_succ]; exact hr1
    by_cases hlast : t + 1 = 80
    · simp only [hlast, ↓reduceIte] at hpc1
      rw [hlast] at hr1'
      refine hnext s1 hpc1 hrun1 hal1 hsp1 hr1' ?_ ?_ hk1
      · rw [h4, ← hlast, rounds_succ]; rfl
      · rw [h2, ← hlast, rounds_succ]; rfl
    · simp only [hlast, ↓reduceIte] at hpc1
      refine ih (t + 1) s1 F target post (by omega) (by omega) hpc1 hrun1 hal1
        ((hk1.1 3#5 (by simp)).trans hx3) ((hk1.1 21#5 (by simp)).trans hx21) h13 hr1' ?_
      intro s' hpc' hrun' hal' hsp' hr' h4' h2' hk'
      exact hnext s' hpc' hrun' hal' (hsp'.trans hsp1) hr' h4' h2' (hk1.trans hk')

end Harness.Sha2.C512
