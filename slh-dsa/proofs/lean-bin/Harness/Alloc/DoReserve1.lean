/-
`dr1_ok`: `RawVecInner::reserve::do_reserve_and_handle` (`0x21687c`) for `Vec<u8>`: room for
`add` more bytes past `len` by moving the buffer of capacity `cap` to a fresh
`rnc1 len add cap`-byte block of the bump arena, where `rnc1 = max(len + add, 2·cap, 8)`.
-/
import Harness.Alloc.DoReserve
import Harness.Alloc.FinishGrow1Ok
open Arm64 ProofLib Harness.MemOps KeccakBin.Round

namespace Harness.Alloc

arm64_proof_prelude

/-- The capacity `do_reserve` asks for. -/
abbrev rnc1 (len add cap : Nat) : Nat :=
  if 8 < (if 2 * cap < len + add then len + add else 2 * cap) then
    (if 2 * cap < len + add then len + add else 2 * cap) else 8

/-- `do_reserve_and_handle(&mut vec, len, add, 1, 1)`. -/
def doReserve1Spec : Spec (BitVec 64 × BitVec 64 × Nat × Nat × Nat × Nat × List (BitVec 8)) where
  pre := fun (vp, ptr, cap, len, add, off, data) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = vp ∧ s0.readReg64 (.gpr 1#5) = BitVec.ofNat 64 len ∧
      s0.readReg64 (.gpr 2#5) = BitVec.ofNat 64 add ∧ s0.readReg64 (.gpr 3#5) = 1#64 ∧
      s0.readReg64 (.gpr 4#5) = 1#64 ∧ data.length = cap ∧ cap < 2 ^ 28 ∧
      len + add < 2 ^ 28 ∧ off < 2 ^ 32 ∧ off + rnc1 len add cap ≤ 0x1000000⌝ ∗
    (vp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((vp + 8#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗ HeapAt off ∗
    stackFrameAt s0.sp 112
  post := fun (vp, ptr, cap, len, add, off, data) s0 _ =>
    (vp ↦₆₄ BitVec.ofNat 64 (rnc1 len add cap)) ∗ ((vp + 8#64) ↦₆₄ newPtr1 off) ∗
    (newPtr1 off ↦ₛ data) ∗
    memRegion (newPtr1 off + BitVec.ofNat 64 (cap)) (rnc1 len add cap - cap) ∗
    (ptr ↦ₛ data) ∗ memRegion (0x244638#64 + BitVec.ofNat 64 off) (off - off) ∗
    HeapAt (off + rnc1 len add cap) ∗ stackFrameAt s0.sp 112

theorem rnc1_eq (len add cap : Nat) (hc : cap < 2 ^ 62) (hl : len + add < 2 ^ 62) :
    (if (8#64).ult (if (BitVec.ofNat 64 cap <<< 1).ult (BitVec.ofNat 64 (len + add)) = true then
        BitVec.ofNat 64 (len + add) else BitVec.ofNat 64 cap <<< 1) = true then
      (if (BitVec.ofNat 64 cap <<< 1).ult (BitVec.ofNat 64 (len + add)) = true then
        BitVec.ofNat 64 (len + add) else BitVec.ofNat 64 cap <<< 1) else 8#64) =
      BitVec.ofNat 64 (rnc1 len add cap) := by
  have hs : BitVec.ofNat 64 cap <<< 1 = BitVec.ofNat 64 (2 * cap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  have hult : ∀ a b : Nat, a < 2 ^ 64 → b < 2 ^ 64 →
      (BitVec.ofNat 64 a).ult (BitVec.ofNat 64 b) = decide (a < b) := by
    intro a b ha hb; simp only [BitVec.ult, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  rw [hs, hult _ _ (by omega) (by omega)]
  unfold rnc1
  by_cases h1 : 2 * cap < len + add
  · simp only [h1, decide_true, ite_true]
    rw [show (8#64) = BitVec.ofNat 64 8 from rfl, hult _ _ (by omega) (by omega)]
    by_cases h2 : 8 < len + add <;> simp [h2]
  · simp only [h1, decide_false, ite_false, Bool.false_eq_true]
    rw [show (8#64) = BitVec.ofNat 64 8 from rfl, hult _ _ (by omega) (by omega)]
    by_cases h2 : 8 < 2 * cap <;> simp [h2]

theorem heap_alloc1 (off cap nc : Nat) (hcn : cap ≤ nc) (hoff : off < 2 ^ 32)
    (hfit : off + nc ≤ 0x1000000) :
    memRegion (0x244638#64 + BitVec.ofNat 64 off) (0x1000000 - off) =
      memRegion (0x244638#64 + BitVec.ofNat 64 off) (off - off) ∗
      memRegion (newPtr1 off) cap ∗
      memRegion (newPtr1 off + BitVec.ofNat 64 cap) (nc - cap) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 (off + nc)) (0x1000000 - (off + nc)) := by
  rw [Nat.sub_self, memRegion_zero, emp_sepConj,
    show (0x244638#64 + BitVec.ofNat 64 off) = newPtr1 off from rfl,
    memRegion_split' (b := newPtr1 off) (n := cap) (k := 0x1000000 - off - cap)
      (b' := newPtr1 off + BitVec.ofNat 64 cap) (by omega) rfl (by omega),
    memRegion_split' (b := newPtr1 off + BitVec.ofNat 64 cap) (n := nc - cap)
      (k := 0x1000000 - (off + nc))
      (b' := 0x244638#64 + BitVec.ofNat 64 (off + nc)) (by omega)
      (by unfold newPtr1 at *; bv_omega) (by omega)]

set_option maxHeartbeats 32000000 in
theorem dr1_ok (hmc : MemcpyOk) : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec := by
  have hfg := fg1_ok hmc
  apply subroutine_ok_of_sepWP_init
  rintro ⟨vp, ptr, cap, len, add, off, data⟩ R s0 hpc hrun hpre hal
  simp only [doReserve1Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hd, hcap, hla, hoff, hfit⟩, hm⟩ := hpre
  have hcn : cap ≤ rnc1 len add cap := by unfold rnc1; split <;> split <;> omega
  have hnc0 : 0 < rnc1 len add cap := by unfold rnc1; split <;> split <;> omega
  have hncb : rnc1 len add cap < 2 ^ 32 := by unfold rnc1; split <;> split <;> omega
  simp only [HeapAt] at hm
  rw [heap_alloc1 off cap (rnc1 len add cap) hcn hoff hfit, frame112,
    show stackFrameAt s0.sp 32 = _ from stackFrameAt_eq_exists_pointsToWords64 s0.sp 4] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨ws, hm⟩ := hm
  have hm2 := Satisfies.mono (Entails.of_eq (by ac_rfl : _ = (⌜ws.length = 4⌝ ∗
    (((s0.sp - BitVec.ofNat 64 (8 * 4)) ↦₆₄* ws) ∗ (vp ↦₆₄ BitVec.ofNat 64 cap) ∗
      ((vp + 8#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗ (0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗
      memRegion (newPtr1 off) (cap) ∗ memRegion (s0.sp - 56#64) 24 ∗
      stackFrameAt (s0.sp - 64#64) 48 ∗
      (memRegion (0x244638#64 + BitVec.ofNat 64 off) (off - off) ∗
        memRegion (newPtr1 off + BitVec.ofNat 64 (cap)) (rnc1 len add cap - cap) ∗
        memRegion (0x244638#64 + BitVec.ofNat 64 (off + rnc1 len add cap))
          (0x1000000 - (off + rnc1 len add cap)) ∗ memRegion (s0.sp - 64#64) 8) ∗ R)))) hm
  clear hm
  rw [satisfies_pure_sepConj] at hm2
  obtain ⟨hws, hm⟩ := hm2
  obtain ⟨u0, u1, u2, u3, rfl⟩ : ∃ a b c d, ws = [a, b, c, d] := by
    match ws, hws with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  rw [words4] at hm
  generalize hJ : memRegion (0x244638#64 + BitVec.ofNat 64 off) (off - off) ∗
    memRegion (newPtr1 off + BitVec.ofNat 64 (cap)) (rnc1 len add cap - cap) ∗
    memRegion (0x244638#64 + BitVec.ofNat 64 (off + rnc1 len add cap))
      (0x1000000 - (off + rnc1 len add cap)) ∗ memRegion (s0.sp - 64#64) 8 = J at hm
  refine ⟨_, Satisfies.mono (Entails.of_eq (by ac_rfl : _ = ((((s0.sp - 32#64) ↦₆₄ u0) ∗
    ((s0.sp - 24#64) ↦₆₄ u1) ∗ ((s0.sp - 16#64) ↦₆₄ u2) ∗ ((s0.sp - 8#64) ↦₆₄ u3) ∗
    (vp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((vp + 8#64) ↦₆₄ ptr) ∗
    (memRegion (s0.sp - 56#64) 24 ∗ (0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗
      memRegion (newPtr1 off) (cap) ∗ (ptr ↦ₛ data) ∗ stackFrameAt (s0.sp - 64#64) 48 ∗ J)) ∗
    R))) hm, ?_⟩
  clear hm
  have hcode := doReserve_hasCode
  have hov : (BitVec.ofNat 64 add + BitVec.ofNat 64 len).ult (BitVec.ofNat 64 add) = false := by
    simp only [BitVec.ult, BitVec.toNat_add, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have hal' : BitVec.ofNat 64 add + BitVec.ofNat 64 len = BitVec.ofNat 64 (len + add) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  wp_sym_steps 5
  try rw [hal']
  have hov2 : (BitVec.ofNat 64 (len + add)).ult (BitVec.ofNat 64 add) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  try simp only [hov, hov2, Bool.false_eq_true, ite_false]
  wp_sym_steps 16
  try rw [rnc1_eq len add cap (by omega) (by omega)]
  subst hd
  refine sepWP_of_pre_eq ?_ (call_fg1 hfg _ (s0.sp - 56#64) ptr data.length (rnc1 len add data.length)
    off data rfl hnc0
    (by omega) hncb hoff hfit
    (((s0.sp - 32#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗ ((s0.sp - 24#64) ↦₆₄ u1) ∗
      ((s0.sp - 16#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗ ((s0.sp - 8#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗
      (vp ↦₆₄ BitVec.ofNat 64 data.length) ∗ ((vp + 8#64) ↦₆₄ ptr) ∗ J)
    0x2168d0#64 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [wp_norm]; ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro s1 hpc1 hrun1 hal1 hsp1 hcs1
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs1
  simp only [wp_norm] at hsp1 c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  try simp only [wp_norm]
  try rw [show s0.sp - 56#64 + 8#64 = s0.sp - 48#64 from by bv_omega,
    show s0.sp - 56#64 + 16#64 = s0.sp - 40#64 from by bv_omega]
  wp_sym_steps 9
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun1]) ⟨fun hmf => ?_, ?_, ?_⟩
  · refine Satisfies.mono (sepConj_mono_left ?_) hmf
    subst hJ
    simp only [doReserve1Spec, HeapAt, frame112]
    sep_frame_apply entails_frame_left (frame32 s0.sp (s0.readReg64 (.gpr 30#5)) u1
      (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5)))
    sep_frame_apply entails_frame_left (cells24 (s0.sp - 56#64) 0#64 (newPtr1 off)
      (1#64 * BitVec.ofNat 64 (rnc1 len add data.length)))
    first
      | sep_entail
      | (simp only [wp_norm]; sep_entail)
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [wp_norm, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv]

/-- A call to `do_reserve_and_handle`, by its contract. -/
theorem call_dr1 (h : subroutine_ok Harness.Text.textProg 0x21687c#64 doReserve1Spec) (s : State)
    (vp ptr : BitVec 64) (cap len add off : Nat) (data : List (BitVec 8)) (hd : data.length = cap)
    (hcap : cap < 2 ^ 28) (hla : len + add < 2 ^ 28) (hoff : off < 2 ^ 32)
    (hfit : off + rnc1 len add cap ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21687c#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = vp)
    (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 len)
    (hx2 : s.readReg64 (.gpr 2#5) = BitVec.ofNat 64 add)
    (hx3 : s.readReg64 (.gpr 3#5) = 1#64) (hx4 : s.readReg64 (.gpr 4#5) = 1#64)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((vp ↦₆₄ BitVec.ofNat 64 (rnc1 len add cap)) ∗ ((vp + 8#64) ↦₆₄ newPtr1 off) ∗
         (newPtr1 off ↦ₛ data) ∗
         memRegion (newPtr1 off + BitVec.ofNat 64 (cap)) (rnc1 len add cap - cap) ∗
         (ptr ↦ₛ data) ∗ memRegion (0x244638#64 + BitVec.ofNat 64 off) (off - off) ∗
         HeapAt (off + rnc1 len add cap) ∗ stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((vp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((vp + 8#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗ HeapAt off ∗
        stackFrameAt s.sp 112 ∗ F) post := by
  refine SepWP.call_subroutine_frame h (x := (vp, ptr, cap, len, add, off, data)) (F := F) hpc hrun
    hal hlr ?_ ?_ ?_ ?_
  · intro R hm
    simp only [doReserve1Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hd, hcap, hla, hoff, hfit⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [doReserve1Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [doReserve1Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [doReserve1Spec, sepConj_assoc]

end Harness.Alloc
