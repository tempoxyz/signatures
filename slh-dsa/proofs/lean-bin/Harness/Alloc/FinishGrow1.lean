/-
`RawVecInner::finish_grow` (`0x21bd70`) for elements of size and alignment 1: it takes
`nc` bytes from the harness's bump arena at the offset itself and, when the old capacity `oc`
is not zero, copies the old `oc` bytes there with `memcpy`. The result slot gets `Ok(ptr, nc)`.
The overflow and out-of-memory branches are ruled out by `nc < 2^32` and `off + nc ≤ 2^24`.
-/
import Harness.Alloc.FinishGrow
import Harness.Keep
import KeccakBin.Round
open Arm64 ProofLib Harness.MemOps KeccakBin.Round

namespace Harness.Alloc

arm64_proof_prelude

/-- The new buffer. -/
abbrev newPtr1 (off : Nat) : BitVec 64 := 2377272#64 + BitVec.ofNat 64 off

theorem fg1_facts (off nc : Nat) (hnc : nc < 2 ^ 32) (hoff : off < 2 ^ 32)
    (hfit : off + nc ≤ 0x1000000) :
    BitVec.setWidth 64 ((1#128 * BitVec.setWidth 128 (BitVec.ofNat 64 nc)) >>> 64) = 0#64 ∧
    (9223372036854775807#64).ult (1#64 * BitVec.ofNat 64 nc) = false ∧
    (2377273#64 + BitVec.ofNat 64 off - 1#64 &&& 18446744073709551615#64) = newPtr1 off ∧
    (16777216#64).ult (newPtr1 off - 2377272#64 + 1#64 * BitVec.ofNat 64 nc) = false ∧
    (newPtr1 off == 0#64) = false := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    omega
  · unfold BitVec.ult
    simp only [decide_eq_false_iff_not, BitVec.toNat_mul, BitVec.toNat_ofNat]; omega
  · rw [show (18446744073709551615#64) = BitVec.allOnes 64 from rfl, BitVec.and_allOnes]
    apply BitVec.eq_of_toNat_eq
    simp only [newPtr1, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_sub]
    omega
  · unfold BitVec.ult
    simp only [newPtr1, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_add,
      BitVec.toNat_sub, BitVec.toNat_mul]
    omega
  · simp only [newPtr1, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_add,
      BitVec.toNat_ofNat]
    omega

theorem new_off1 (off nc : Nat) (hnc : nc < 2 ^ 32) (hoff : off < 2 ^ 32) :
    newPtr1 off - 2377272#64 + 1#64 * BitVec.ofNat 64 nc = BitVec.ofNat 64 (off + nc) := by
  apply BitVec.eq_of_toNat_eq
  simp only [newPtr1, BitVec.toNat_ofNat, BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_mul]
  omega

/-- What `finish_grow` leaves, both paths. -/
abbrev fgPost1 (sp : BitVec 64) (x30 g x22 x21 x20 x19 res op : BitVec 64) (nc off : Nat)
    (data : List (BitVec 8)) (F : SepProp) : SepProp :=
  Sv sp x30 g x22 x21 x20 x19 ∗ (res ↦₆₄ 0#64) ∗ ((res + 8#64) ↦₆₄ newPtr1 off) ∗
  ((res + 16#64) ↦₆₄ (1#64 * BitVec.ofNat 64 nc)) ∗
  (0x1244638#64 ↦₆₄ BitVec.ofNat 64 (off + nc)) ∗ (newPtr1 off ↦ₛ data) ∗ (op ↦ₛ data) ∗ F

set_option maxHeartbeats 16000000 in
/-- The copy path (`oc ≠ 0`). -/
theorem fg1_copy (hmc : MemcpyOk) (s : State) (res op : BitVec 64) (oc nc off : Nat)
    (data : List (BitVec 8)) (hd : data.length = oc)
    (g r0 r1 r2 w0 w2 w3 w4 w5 : BitVec 64) (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21bd70#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = res) (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 oc)
    (hx2 : s.readReg64 (.gpr 2#5) = op) (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 nc)
    (hx4 : s.readReg64 (.gpr 4#5) = 1#64) (hx5 : s.readReg64 (.gpr 5#5) = 1#64)
    (hoc : oc ≠ 0) (hocb : oc < 2 ^ 32) (hnc : nc < 2 ^ 32) (hoff : off < 2 ^ 32)
    (hfit : off + nc ≤ 0x1000000)
    (hnext : ∀ s' : State, s'.pc = s.readReg64 (.gpr 30#5) → s'.status = .Running →
      s'.sp = s.sp → CalleeSavedPreserved s s' →
      post s' (fgPost1 s.sp (s.readReg64 (.gpr 30#5)) g (s.readReg64 (.gpr 22#5))
        (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 19#5)) res op nc
        off data F)) :
    SepWP Harness.Text.textProg (s.readReg64 (.gpr 30#5)) s
      (Sv s.sp w0 g w2 w3 w4 w5 ∗ (res ↦₆₄ r0) ∗ ((res + 8#64) ↦₆₄ r1) ∗
       ((res + 16#64) ↦₆₄ r2) ∗ (0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗
       memRegion (newPtr1 off) data.length ∗ (op ↦ₛ data) ∗ F) post := by
  have hcode := finishGrow_hasCode
  obtain ⟨hmulh, hult, hp, hcap, hz19⟩ := fg1_facts off nc hnc hoff hfit
  have hc0 : (BitVec.ofNat 64 oc == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  have hlen : 1#64 * BitVec.ofNat 64 oc = BitVec.ofNat 64 data.length := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hd]; omega
  have hcap' := hcap
  rw [new_off1 off nc hnc hoff] at hcap'
  simp only [Sv]
  wp_sym_steps 14
  try rw [if_neg (by simp [hult])]
  wp_sym_steps 10
  try simp only [hp]
  wp_sym_steps 4
  try simp only [new_off1 off nc hnc hoff]
  wp_sym_steps 10
  refine sepWP_of_pre_eq (P' := memRegion (newPtr1 off) data.length ∗ (op ↦ₛ data) ∗
    (((s.sp - 48#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗ ((s.sp - 40#64) ↦₆₄ g) ∗
     ((s.sp - 32#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗ ((s.sp - 24#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
     ((s.sp - 16#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗ ((s.sp - 8#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗
     (res ↦₆₄ r0) ∗ ((res + 8#64) ↦₆₄ r1) ∗ ((res + 16#64) ↦₆₄ r2) ∗
     (0x1244638#64 ↦₆₄ BitVec.ofNat 64 (off + nc)) ∗ F)) (by ac_rfl) ?_
  refine call_memcpy hmc _ (newPtr1 off) op data (by omega) _ 0x21be08#64 _ post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm, hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  wp_sym_steps 13
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrunf]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
  · simp only [fgPost1, Sv, wp_norm, newPtr1, r4]
    ac_rfl
  all_goals simp [wp_norm, hrunf, hspf, c23, c24, c25, c26, c27, c28, cfp, cv]

set_option maxHeartbeats 16000000 in
/-- The fresh path (`oc = 0`): no copy. -/
theorem fg1_fresh (s : State) (res op : BitVec 64) (nc off : Nat)
    (g r0 r1 r2 w0 w2 w3 w4 w5 : BitVec 64) (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21bd70#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = res) (hx1 : s.readReg64 (.gpr 1#5) = 0#64)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 nc)
    (hx4 : s.readReg64 (.gpr 4#5) = 1#64) (hx5 : s.readReg64 (.gpr 5#5) = 1#64)
    (hnc0 : 0 < nc) (hnc : nc < 2 ^ 32) (hoff : off < 2 ^ 32)
    (hfit : off + nc ≤ 0x1000000)
    (hnext : ∀ s' : State, s'.pc = s.readReg64 (.gpr 30#5) → s'.status = .Running →
      s'.sp = s.sp → CalleeSavedPreserved s s' →
      post s' (fgPost1 s.sp (s.readReg64 (.gpr 30#5)) g (s.readReg64 (.gpr 22#5))
        (s.readReg64 (.gpr 21#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 19#5)) res op nc
        off [] F)) :
    SepWP Harness.Text.textProg (s.readReg64 (.gpr 30#5)) s
      (Sv s.sp w0 g w2 w3 w4 w5 ∗ (res ↦₆₄ r0) ∗ ((res + 8#64) ↦₆₄ r1) ∗
       ((res + 16#64) ↦₆₄ r2) ∗ (0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗ F) post := by
  have hcode := finishGrow_hasCode
  obtain ⟨hmulh, hult, hp, hcap, hz19⟩ := fg1_facts off nc hnc hoff hfit
  have hz20 : (1#64 * BitVec.ofNat 64 nc == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_mul,
      BitVec.toNat_ofNat]; omega
  have hcap' := hcap
  rw [new_off1 off nc hnc hoff] at hcap'
  simp only [Sv]
  wp_sym_steps 14
  try rw [if_neg (by simp [hult])]
  wp_sym_steps 11
  try simp only [hp]
  wp_sym_steps 4
  try simp only [new_off1 off nc hnc hoff]
  wp_sym_steps 13
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩)
  · simp only [fgPost1, Sv, wp_norm, pointsToBytes_nil, emp_sepConj]
    try ac_rfl
  all_goals simp [wp_norm, hrun]

end Harness.Alloc
