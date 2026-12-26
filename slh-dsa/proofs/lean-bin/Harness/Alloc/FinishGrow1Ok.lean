/-
`fg1_ok`: `RawVecInner::finish_grow` (`0x21bd70`) for size and alignment 1 meets
`finishGrow1Spec`, given the `memcpy` contract, by `fg1_copy` and `fg1_fresh`.
-/
import Harness.Alloc.FinishGrow1
import Harness.Alloc.FinishGrowOk
open Arm64 ProofLib Harness.MemOps KeccakBin.Round

namespace Harness.Alloc

arm64_proof_prelude

/-- `finish_grow(res, oc, op, nc, 1, 1)`: `nc` bytes at the arena offset, holding a copy of the
old `oc` bytes at `op`. -/
def finishGrow1Spec : Spec (BitVec 64 × BitVec 64 × Nat × Nat × Nat × List (BitVec 8)) where
  pre := fun (res, op, oc, nc, off, data) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = res ∧ s0.readReg64 (.gpr 1#5) = BitVec.ofNat 64 oc ∧
      s0.readReg64 (.gpr 2#5) = op ∧ s0.readReg64 (.gpr 3#5) = BitVec.ofNat 64 nc ∧
      s0.readReg64 (.gpr 4#5) = 1#64 ∧ s0.readReg64 (.gpr 5#5) = 1#64 ∧
      data.length = oc ∧ 0 < nc ∧ oc < 2 ^ 32 ∧ nc < 2 ^ 32 ∧ off < 2 ^ 32 ∧
      off + nc ≤ 0x1000000⌝ ∗
    memRegion res 24 ∗ (0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗
    memRegion (newPtr1 off) data.length ∗ (op ↦ₛ data) ∗ stackFrameAt s0.sp 48
  post := fun (res, op, _, nc, off, data) s0 _ =>
    (res ↦₆₄ 0#64) ∗ ((res + 8#64) ↦₆₄ newPtr1 off) ∗
    ((res + 16#64) ↦₆₄ (1#64 * BitVec.ofNat 64 nc)) ∗
    (0x1244638#64 ↦₆₄ BitVec.ofNat 64 (off + nc)) ∗ (newPtr1 off ↦ₛ data) ∗ (op ↦ₛ data) ∗
    stackFrameAt s0.sp 48

set_option maxHeartbeats 16000000 in
theorem fg1_ok (hmc : MemcpyOk) : subroutine_ok Harness.Text.textProg 0x21bd70#64 finishGrow1Spec := by
  apply subroutine_ok_of_sepWP_init
  rintro ⟨res, op, oc, nc, off, data⟩ R s0 hpc hrun hpre hal
  simp only [finishGrow1Spec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hd, hnc0, hocb, hnc, hoff, hfit⟩, hm⟩ := hpre
  rw [vec_cells, show stackFrameAt s0.sp 48 = _ from stackFrameAt_eq_exists_pointsToWords64 s0.sp 6]
    at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨ws, r0, r1, r2, hm⟩ := hm
  have hm2 := Satisfies.mono (Entails.of_eq (by ac_rfl : _ = (⌜ws.length = 6⌝ ∗
    (((s0.sp - BitVec.ofNat 64 (8 * 6)) ↦₆₄* ws) ∗ (res ↦₆₄ r0) ∗ ((res + 8#64) ↦₆₄ r1) ∗
      ((res + 16#64) ↦₆₄ r2) ∗ (0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗
      memRegion (newPtr1 off) data.length ∗ (op ↦ₛ data) ∗ R)))) hm
  clear hm
  rw [satisfies_pure_sepConj] at hm2
  obtain ⟨hws, hm⟩ := hm2
  obtain ⟨w0, g, w2, w3, w4, w5, rfl⟩ : ∃ a b c d e f, ws = [a, b, c, d, e, f] := by
    match ws, hws with
    | [a, b, c, d, e, f], _ => exact ⟨a, b, c, d, e, f, rfl⟩
  rw [show s0.sp - BitVec.ofNat 64 (8 * 6) = s0.sp - 48#64 from rfl, sv_words] at hm
  refine ⟨_, Satisfies.mono (Entails.of_eq (by ac_rfl : _ = ((Sv s0.sp w0 g w2 w3 w4 w5 ∗
    (res ↦₆₄ r0) ∗ ((res + 8#64) ↦₆₄ r1) ∗ ((res + 16#64) ↦₆₄ r2) ∗
    (0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗ memRegion (newPtr1 off) data.length ∗ (op ↦ₛ data) ∗
    SepProp.emp) ∗ R))) hm, ?_⟩
  clear hm
  have hfin : ∀ (s' : State) (d : List (BitVec 8)),
      s'.sp = s0.sp → CalleeSavedPreserved s0 s' → d = data →
      (s'.mem ⊨ fgPost1 s0.sp (s0.readReg64 (.gpr 30#5)) g (s0.readReg64 (.gpr 22#5))
          (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5)) res op
          nc off d SepProp.emp ∗ R →
        s'.mem ⊨ finishGrow1Spec.post (res, op, oc, nc, off, data) s0 s' ∗ R) ∧
      s'.sp = s0.sp ∧ CalleeSavedPreserved s0 s' := by
    intro s' d hsp hcs hdd
    subst hdd
    refine ⟨fun hmf => Satisfies.mono (sepConj_mono_left ?_) hmf, hsp, hcs⟩
    simp only [finishGrow1Spec, fgPost1, sepConj_emp]
    sep_frame_apply entails_frame_left (sv_frame s0.sp (s0.readReg64 (.gpr 30#5)) g
      (s0.readReg64 (.gpr 22#5)) (s0.readReg64 (.gpr 21#5)) (s0.readReg64 (.gpr 20#5))
      (s0.readReg64 (.gpr 19#5)))
    sep_entail
  by_cases hoc : oc = 0
  · subst hoc
    have hd0 : data = [] := List.eq_nil_of_length_eq_zero (by rw [hd])
    subst hd0
    simp only [List.length_nil, memRegion_zero, pointsToBytes_nil, sepConj_emp]
    refine SepWP.weaken_pre (Entails.of_eq (by first | rfl | (simp only [sepConj_emp]; ac_rfl) | simp only [sepConj_emp]))
      (fg1_fresh s0 res op nc off g r0 r1 r2 w0 w2 w3 w4 w5 SepProp.emp _ hpc hrun hal hx0
        (by rw [hx1]; try rfl) hx3 hx4 hx5 hnc0 hnc hoff hfit ?_)
    intro s' _ _ hsp hcs
    exact hfin s' [] hsp hcs rfl
  · refine SepWP.weaken_pre (Entails.of_eq (by first | rfl | simp only [sepConj_emp]))
      (fg1_copy hmc s0 res op oc nc off data hd g r0 r1 r2 w0 w2 w3 w4 w5 SepProp.emp _ hpc hrun hal
        hx0 hx1 hx2 hx3 hx4 hx5 hoc hocb hnc hoff hfit ?_)
    intro s' _ _ hsp hcs
    exact hfin s' data hsp hcs rfl

/-- A call to `finish_grow`, by its contract. -/
theorem call_fg1 (h : subroutine_ok Harness.Text.textProg 0x21bd70#64 finishGrow1Spec) (s : State)
    (res op : BitVec 64) (oc nc off : Nat) (data : List (BitVec 8)) (hd : data.length = oc)
    (hnc0 : 0 < nc) (hocb : oc < 2 ^ 32) (hnc : nc < 2 ^ 32) (hoff : off < 2 ^ 32)
    (hfit : off + nc ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x21bd70#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = res)
    (hx1 : s.readReg64 (.gpr 1#5) = BitVec.ofNat 64 oc) (hx2 : s.readReg64 (.gpr 2#5) = op)
    (hx3 : s.readReg64 (.gpr 3#5) = BitVec.ofNat 64 nc) (hx4 : s.readReg64 (.gpr 4#5) = 1#64)
    (hx5 : s.readReg64 (.gpr 5#5) = 1#64)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((res ↦₆₄ 0#64) ∗ ((res + 8#64) ↦₆₄ newPtr1 off) ∗
         ((res + 16#64) ↦₆₄ (1#64 * BitVec.ofNat 64 nc)) ∗
         (0x1244638#64 ↦₆₄ BitVec.ofNat 64 (off + nc)) ∗ (newPtr1 off ↦ₛ data) ∗
         (op ↦ₛ data) ∗ stackFrameAt s.sp 48 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion res 24 ∗ (0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗
        memRegion (newPtr1 off) data.length ∗ (op ↦ₛ data) ∗ stackFrameAt s.sp 48 ∗ F) post := by
  refine SepWP.call_subroutine_frame h (x := (res, op, oc, nc, off, data)) (F := F) hpc hrun hal hlr
    ?_ ?_ ?_ ?_
  · intro R hm
    simp only [finishGrow1Spec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hx3, hx4, hx5, hd, hnc0, hocb, hnc, hoff, hfit⟩,
      by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [finishGrow1Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [finishGrow1Spec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [finishGrow1Spec, sepConj_assoc]

end Harness.Alloc
