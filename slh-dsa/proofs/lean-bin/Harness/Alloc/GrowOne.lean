/-
`go_ok`: `RawVec<u32>::grow_one` (`0x216818`) moves a full `Vec<u32>` buffer of capacity `cap`
to a fresh `4·ncOf cap`-byte block of the bump arena, where `ncOf cap = max(2·cap, 4)`. The old
buffer stays where it was (the arena never frees); the alignment gap is handed back.
-/
import Harness.Alloc.FinishGrowOk
import Harness.Alloc.GrowOneCode
open Arm64 ProofLib Harness.MemOps KeccakBin.Round

namespace Harness.Alloc

arm64_proof_prelude

/-- The capacity `grow_one` asks for. -/
abbrev ncOf (cap : Nat) : Nat := if 4 < 2 * cap then 2 * cap else 4

theorem ofNat_ncOf (cap : Nat) :
    BitVec.ofNat 64 (ncOf cap) = if 4 < 2 * cap then BitVec.ofNat 64 (2 * cap) else 4#64 := by
  unfold ncOf; split <;> rfl

theorem cap_eq (cap : Nat) (h : cap < 2 ^ 62) :
    (if (4#64).ult (BitVec.ofNat 64 cap <<< 1) = true then BitVec.ofNat 64 cap <<< 1 else 4#64) =
      BitVec.ofNat 64 (ncOf cap) := by
  have hs : BitVec.ofNat 64 cap <<< 1 = BitVec.ofNat 64 (2 * cap) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    omega
  rw [hs]
  unfold ncOf
  by_cases h4 : 4 < 2 * cap
  · rw [if_pos (by unfold BitVec.ult; simp only [decide_eq_true_eq, BitVec.toNat_ofNat]; omega),
      if_pos h4]
  · rw [if_neg (by unfold BitVec.ult; simp only [decide_eq_true_eq, BitVec.toNat_ofNat]; omega),
      if_neg h4]
    try rfl

/-- The arena's free tail, as the alignment gap, the `4·cap` bytes the copy fills, the rest of
the new block and what stays free. -/
theorem heap_alloc (off cap nc : Nat) (hcn : cap ≤ nc) (hoff : off < 2 ^ 32)
    (hfit : r4 off + 4 * nc ≤ 0x1000000) :
    memRegion (0x244638#64 + BitVec.ofNat 64 off) (0x1000000 - off) =
      memRegion (0x244638#64 + BitVec.ofNat 64 off) (r4 off - off) ∗
      memRegion (newPtr off) (4 * cap) ∗
      memRegion (newPtr off + BitVec.ofNat 64 (4 * cap)) (4 * nc - 4 * cap) ∗
      memRegion (0x244638#64 + BitVec.ofNat 64 (r4 off + 4 * nc)) (0x1000000 - (r4 off + 4 * nc)) := by
  rw [memRegion_split' (n := r4 off - off) (k := 0x1000000 - r4 off) (b' := newPtr off)
      (by unfold r4 at *; omega) (by unfold newPtr r4 at *; bv_omega) (by omega),
    memRegion_split' (b := newPtr off) (n := 4 * cap) (k := 0x1000000 - r4 off - 4 * cap)
      (b' := newPtr off + BitVec.ofNat 64 (4 * cap)) (by omega) rfl (by omega),
    memRegion_split' (b := newPtr off + BitVec.ofNat 64 (4 * cap)) (n := 4 * nc - 4 * cap)
      (k := 0x1000000 - (r4 off + 4 * nc))
      (b' := 0x244638#64 + BitVec.ofNat 64 (r4 off + 4 * nc)) (by omega)
      (by unfold newPtr r4 at *; bv_omega) (by omega)]

/-- `grow_one`'s 64 bytes over `finish_grow`'s 48. -/
theorem frame112 (sp : BitVec 64) :
    stackFrameAt sp 112 = stackFrameAt sp 32 ∗ memRegion (sp - 64#64) 8 ∗
      memRegion (sp - 56#64) 24 ∗ stackFrameAt (sp - 64#64) 48 := by
  rw [show (112 : Nat) = 32 + 80 from rfl, stackFrameAt_split sp 32 80,
    show (80 : Nat) = 32 + 48 from rfl, stackFrameAt_split _ 32 48,
    stackFrameAt_eq_memRegion (sp - 32#64) 32,
    show sp - 32#64 - BitVec.ofNat 64 32 = sp - 64#64 from by bv_omega,
    show memRegion (sp - 64#64) 32 = memRegion (sp - 64#64) (8 + 24) from rfl,
    memRegion_split (sp - 64#64) 8 24 (by decide),
    show sp - 64#64 + BitVec.ofNat 64 8 = sp - 56#64 from by bv_omega]
  simp only [sepConj_assoc]

theorem cells24 (a x y z : BitVec 64) :
    (a ↦₆₄ x) ∗ ((a + 8#64) ↦₆₄ y) ∗ ((a + 16#64) ↦₆₄ z) ⊢ memRegion a 24 := by
  rw [vec_cells]
  exact Entails.trans (Entails.trans
    (Entails.sepExists_intro (P := fun w2 => (a ↦₆₄ x) ∗ ((a + 8#64) ↦₆₄ y) ∗ ((a + 16#64) ↦₆₄ w2)) z)
    (Entails.sepExists_intro (P := fun w1 => ∃∗ w2, (a ↦₆₄ x) ∗ ((a + 8#64) ↦₆₄ w1) ∗
      ((a + 16#64) ↦₆₄ w2)) y))
    (Entails.sepExists_intro (P := fun w0 => ∃∗ w1, ∃∗ w2, (a ↦₆₄ w0) ∗ ((a + 8#64) ↦₆₄ w1) ∗
      ((a + 16#64) ↦₆₄ w2)) x)

theorem words4 (sp a b c d : BitVec 64) :
    ((sp - BitVec.ofNat 64 (8 * 4)) ↦₆₄* [a, b, c, d]) =
      (((sp - 32#64) ↦₆₄ a) ∗ ((sp - 24#64) ↦₆₄ b) ∗ ((sp - 16#64) ↦₆₄ c) ∗ ((sp - 8#64) ↦₆₄ d)) := by
  simp only [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp, BitVec.add_assoc,
    BitVec.reduceAdd]
  rw [show sp - BitVec.ofNat 64 (8 * 4) = sp - 32#64 from rfl,
    show sp - 32#64 + 8#64 = sp - 24#64 from by bv_omega,
    show sp - 32#64 + 16#64 = sp - 16#64 from by bv_omega,
    show sp - 32#64 + 24#64 = sp - 8#64 from by bv_omega]

theorem frame32 (sp a b c d : BitVec 64) :
    (((sp - 32#64) ↦₆₄ a) ∗ ((sp - 24#64) ↦₆₄ b) ∗ ((sp - 16#64) ↦₆₄ c) ∗ ((sp - 8#64) ↦₆₄ d)) ⊢
      stackFrameAt sp 32 := by
  rw [show stackFrameAt sp 32 = _ from stackFrameAt_eq_exists_pointsToWords64 sp 4]
  refine Entails.trans ?_ (Entails.sepExists_intro
    (P := fun ws => ⌜ws.length = 4⌝ ∗ ((sp - BitVec.ofNat 64 (8 * 4)) ↦₆₄* ws)) [a, b, c, d])
  refine Entails.pure_right rfl (Entails.of_eq ?_)
  rw [words4]

/-- `grow_one(&mut vec)`: `x0` points to `(cap, ptr)`; the buffer holds `4·cap` bytes. -/
def growOneSpec : Spec (BitVec 64 × BitVec 64 × Nat × Nat × List (BitVec 8)) where
  pre := fun (vp, ptr, cap, off, data) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = vp ∧ data.length = 4 * cap ∧ cap < 2 ^ 28 ∧ off < 2 ^ 32 ∧
      r4 off + 4 * ncOf cap ≤ 0x1000000⌝ ∗
    (vp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((vp + 8#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗ HeapAt off ∗
    stackFrameAt s0.sp 112
  post := fun (vp, ptr, cap, off, data) s0 _ =>
    (vp ↦₆₄ BitVec.ofNat 64 (ncOf cap)) ∗ ((vp + 8#64) ↦₆₄ newPtr off) ∗ (newPtr off ↦ₛ data) ∗
    memRegion (newPtr off + BitVec.ofNat 64 (4 * cap)) (4 * ncOf cap - 4 * cap) ∗ (ptr ↦ₛ data) ∗
    memRegion (0x244638#64 + BitVec.ofNat 64 off) (r4 off - off) ∗ HeapAt (r4 off + 4 * ncOf cap) ∗
    stackFrameAt s0.sp 112

set_option maxHeartbeats 32000000 in
theorem go_ok (hmc : MemcpyOk) : subroutine_ok Harness.Text.textProg 0x216818#64 growOneSpec := by
  have hfg := fg_ok hmc
  apply subroutine_ok_of_sepWP_init
  rintro ⟨vp, ptr, cap, off, data⟩ R s0 hpc hrun hpre hal
  simp only [growOneSpec] at hpre
  rw [sepConj_assoc, satisfies_pure_sepConj] at hpre
  obtain ⟨⟨hx0, hd, hcap, hoff, hfit⟩, hm⟩ := hpre
  have hcn : cap ≤ ncOf cap := by unfold ncOf; split <;> omega
  have hnc0 : 0 < ncOf cap := by unfold ncOf; split <;> omega
  have hncb : 4 * ncOf cap < 2 ^ 32 := by unfold ncOf; split <;> omega
  simp only [HeapAt] at hm
  rw [heap_alloc off cap (ncOf cap) hcn hoff hfit, frame112,
    show stackFrameAt s0.sp 32 = _ from stackFrameAt_eq_exists_pointsToWords64 s0.sp 4] at hm
  simp only [sepExists_sepConj_left, sepExists_sepConj_right, satisfies_sepExists] at hm
  obtain ⟨ws, hm⟩ := hm
  have hm2 := Satisfies.mono (Entails.of_eq (by ac_rfl : _ = (⌜ws.length = 4⌝ ∗
    (((s0.sp - BitVec.ofNat 64 (8 * 4)) ↦₆₄* ws) ∗ (vp ↦₆₄ BitVec.ofNat 64 cap) ∗
      ((vp + 8#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗ (0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗
      memRegion (newPtr off) (4 * cap) ∗ memRegion (s0.sp - 56#64) 24 ∗
      stackFrameAt (s0.sp - 64#64) 48 ∗
      (memRegion (0x244638#64 + BitVec.ofNat 64 off) (r4 off - off) ∗
        memRegion (newPtr off + BitVec.ofNat 64 (4 * cap)) (4 * ncOf cap - 4 * cap) ∗
        memRegion (0x244638#64 + BitVec.ofNat 64 (r4 off + 4 * ncOf cap))
          (0x1000000 - (r4 off + 4 * ncOf cap)) ∗ memRegion (s0.sp - 64#64) 8) ∗ R)))) hm
  clear hm
  rw [satisfies_pure_sepConj] at hm2
  obtain ⟨hws, hm⟩ := hm2
  obtain ⟨u0, u1, u2, u3, rfl⟩ : ∃ a b c d, ws = [a, b, c, d] := by
    match ws, hws with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  rw [words4] at hm
  generalize hJ : memRegion (0x244638#64 + BitVec.ofNat 64 off) (r4 off - off) ∗
    memRegion (newPtr off + BitVec.ofNat 64 (4 * cap)) (4 * ncOf cap - 4 * cap) ∗
    memRegion (0x244638#64 + BitVec.ofNat 64 (r4 off + 4 * ncOf cap))
      (0x1000000 - (r4 off + 4 * ncOf cap)) ∗ memRegion (s0.sp - 64#64) 8 = J at hm
  refine ⟨_, Satisfies.mono (Entails.of_eq (by ac_rfl : _ = ((((s0.sp - 32#64) ↦₆₄ u0) ∗
    ((s0.sp - 24#64) ↦₆₄ u1) ∗ ((s0.sp - 16#64) ↦₆₄ u2) ∗ ((s0.sp - 8#64) ↦₆₄ u3) ∗
    (vp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((vp + 8#64) ↦₆₄ ptr) ∗
    (memRegion (s0.sp - 56#64) 24 ∗ (0x1244638#64 ↦₆₄ BitVec.ofNat 64 off) ∗
      memRegion (newPtr off) (4 * cap) ∗ (ptr ↦ₛ data) ∗ stackFrameAt (s0.sp - 64#64) 48 ∗ J)) ∗
    R))) hm, ?_⟩
  clear hm
  have hcode := growOne_hasCode
  have hceq := cap_eq cap (by omega)
  wp_sym_steps 14
  rw [← hd]
  refine sepWP_of_pre_eq ?_ (call_fg hfg _ (s0.sp - 56#64) ptr cap (ncOf cap) off data hd hnc0 (by omega) hncb hoff hfit
    (((s0.sp - 32#64) ↦₆₄ s0.readReg64 (.gpr 30#5)) ∗ ((s0.sp - 24#64) ↦₆₄ u1) ∗
      ((s0.sp - 16#64) ↦₆₄ s0.readReg64 (.gpr 20#5)) ∗ ((s0.sp - 8#64) ↦₆₄ s0.readReg64 (.gpr 19#5)) ∗
      (vp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((vp + 8#64) ↦₆₄ ptr) ∗ J)
    0x216850#64 _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
    simp only [growOneSpec, HeapAt, frame112, ofNat_ncOf]
    sep_frame_apply entails_frame_left (frame32 s0.sp (s0.readReg64 (.gpr 30#5)) u1
      (s0.readReg64 (.gpr 20#5)) (s0.readReg64 (.gpr 19#5)))
    sep_frame_apply entails_frame_left (cells24 (s0.sp - 56#64) 0#64 (newPtr off)
      (4#64 * BitVec.ofNat 64 (ncOf cap)))
    first
      | sep_entail
      | (simp only [wp_norm]; sep_entail)
  · simp [wp_norm]
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [wp_norm, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv]

/-- A call to `grow_one`, by its contract. -/
theorem call_go (h : subroutine_ok Harness.Text.textProg 0x216818#64 growOneSpec) (s : State)
    (vp ptr : BitVec 64) (cap off : Nat) (data : List (BitVec 8)) (hd : data.length = 4 * cap)
    (hcap : cap < 2 ^ 28) (hoff : off < 2 ^ 32) (hfit : r4 off + 4 * ncOf cap ≤ 0x1000000)
    (F : SepProp) (ret target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x216818#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 (.gpr 0#5) = vp)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP Harness.Text.textProg target sf
        ((vp ↦₆₄ BitVec.ofNat 64 (ncOf cap)) ∗ ((vp + 8#64) ↦₆₄ newPtr off) ∗
         (newPtr off ↦ₛ data) ∗
         memRegion (newPtr off + BitVec.ofNat 64 (4 * cap)) (4 * ncOf cap - 4 * cap) ∗
         (ptr ↦ₛ data) ∗ memRegion (0x244638#64 + BitVec.ofNat 64 off) (r4 off - off) ∗
         HeapAt (r4 off + 4 * ncOf cap) ∗ stackFrameAt s.sp 112 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      ((vp ↦₆₄ BitVec.ofNat 64 cap) ∗ ((vp + 8#64) ↦₆₄ ptr) ∗ (ptr ↦ₛ data) ∗ HeapAt off ∗
        stackFrameAt s.sp 112 ∗ F) post := by
  refine SepWP.call_subroutine_frame h (x := (vp, ptr, cap, off, data)) (F := F) hpc hrun hal hlr
    ?_ ?_ ?_ ?_
  · intro R hm
    simp only [growOneSpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hd, hcap, hoff, hfit⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [growOneSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [growOneSpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    refine sepWP_of_pre_eq ?_ (hnext sf hpc' hrun' hal' hsp' hcs)
    simp only [growOneSpec, sepConj_assoc]

end Harness.Alloc
