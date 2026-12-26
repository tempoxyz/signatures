/-
`hash::start::<16>` whole: prologue, `memset` of the sponge, the body (`Start16Mid`), `memcpy`
of the sponge to the caller, epilogue.
-/
import Harness.Shake.Start16Mid
import Harness.MemOps
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps

namespace Harness.Shake.Start16

arm64_proof_prelude

/-- Kept by every part of the function (`x19..x23` are saved and restored instead). -/
abbrev KTop (s0 s : State) : Prop := KeepRegs [24#5, 25#5, 26#5, 27#5, 28#5] s0 s

theorem KTop.of_calleeSaved {a b : State} (h : CalleeSavedPreserved a b) : KTop a b :=
  KeepRegs.of_calleeSaved (by decide) h

theorem KTop.of_mid {a b : State} (h : KMid a b) : KTop a b := KeepRegs.mono (by decide) h

set_option maxHeartbeats 8000000 in
/-- Entry to the return from `memset`: the frame is opened, `x19..x23`, `fp` and `lr` saved,
and the sponge at `sp + 32` zeroed. -/
theorem pro (hms : MemsetOk) (s : State) (out src a : BitVec 64)
    (c34 c35 c36 c37 c38 c39 c40 c41 : BitVec 64) (F : SepProp) (target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22bfb8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = out) (hx1 : s.readReg64 (.gpr 1#5) = src)
    (hx2 : s.readReg64 (.gpr 2#5) = a)
    (hnext : ∀ s1 : State, s1.pc = 0x22bfec#64 → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 336#64 → s1.readReg64 (.gpr 19#5) = out →
      s1.readReg64 (.gpr 20#5) = a → s1.readReg64 (.gpr 21#5) = src →
      s1.readReg64 (.gpr 22#5) = s.sp - 336#64 + 32#64 → KTop s s1 →
      SepWP Harness.Text.textProg target s1
        (((s.sp - 336#64 + 32#64) ↦ₛ List.replicate 208 0#8) ∗
         ((s.sp - 64#64) ↦₆₄ s.readReg64 (.gpr 29#5)) ∗ ((s.sp - 56#64) ↦₆₄ c35) ∗
         ((s.sp - 48#64) ↦₆₄ s.readReg64 (.gpr 30#5)) ∗ ((s.sp - 40#64) ↦₆₄ s.readReg64 (.gpr 23#5)) ∗
         ((s.sp - 32#64) ↦₆₄ s.readReg64 (.gpr 22#5)) ∗ ((s.sp - 24#64) ↦₆₄ s.readReg64 (.gpr 21#5)) ∗
         ((s.sp - 16#64) ↦₆₄ s.readReg64 (.gpr 20#5)) ∗ ((s.sp - 8#64) ↦₆₄ s.readReg64 (.gpr 19#5)) ∗
         F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp - 336#64 + 32#64) 208 ∗
       ((s.sp - 64#64) ↦₆₄ c34) ∗ ((s.sp - 56#64) ↦₆₄ c35) ∗ ((s.sp - 48#64) ↦₆₄ c36) ∗
       ((s.sp - 40#64) ↦₆₄ c37) ∗ ((s.sp - 32#64) ↦₆₄ c38) ∗ ((s.sp - 24#64) ↦₆₄ c39) ∗
       ((s.sp - 16#64) ↦₆₄ c40) ∗ ((s.sp - 8#64) ↦₆₄ c41) ∗ F) post := by
  have hcode := start16_hasCode
  have e1 : s.sp - 336#64 + 272#64 = s.sp - 64#64 := by bv_omega
  have e2 : s.sp - 336#64 + 288#64 = s.sp - 48#64 := by bv_omega
  have e3 : s.sp - 336#64 + 296#64 = s.sp - 40#64 := by bv_omega
  have e4 : s.sp - 336#64 + 304#64 = s.sp - 32#64 := by bv_omega
  have e5 : s.sp - 336#64 + 312#64 = s.sp - 24#64 := by bv_omega
  have e6 : s.sp - 336#64 + 320#64 = s.sp - 16#64 := by bv_omega
  have e7 : s.sp - 336#64 + 328#64 = s.sp - 8#64 := by bv_omega
  have hd : s.sp - 336#64 + 32#64 = s.sp - 304#64 := by bv_omega
  rw [hd] at hnext ⊢
  wp_sym_steps 13
  refine call_memset hms _ (s.sp - 304#64) 0#8 208 (by decide) _ 0x22bfec#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  intro sf hpcf hrunf half hspf hcs _
  have hk := KTop.of_calleeSaved hcs
  obtain ⟨c19, c20, c21, c22, _⟩ := hcs
  refine hnext sf hpcf hrunf half (by rw [hspf]; simp [wp_norm]) ?_ ?_ ?_ ?_ ?_
  · rw [c19]; simp [wp_norm]
  · rw [c20]; simp [wp_norm]
  · rw [c21]; simp [wp_norm]
  · rw [c22]; simp [wp_norm]
  · obtain ⟨k1, k2, k3⟩ := hk
    refine ⟨fun r hr => ?_, ?_, ?_⟩
    · have h := k1 r hr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [wp_norm] at h ⊢ <;> exact h
    · simp [wp_norm] at k2 ⊢; exact k2
    · simp [wp_norm] at k3 ⊢; exact k3

set_option maxHeartbeats 8000000 in
/-- `memcpy` of the sponge to `out`, then the saved registers are restored and `start` returns. -/
theorem epi (hmc : MemcpyOk) (s : State) (b out : BitVec 64) (bs : List (BitVec 8))
    (hbs : bs.length = 208) (v29 v35 v30 v23 v22 v21 v20 v19 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22c1a8#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hsp : s.sp = b) (hx19 : s.readReg64 (.gpr 19#5) = out)
    (hnext : ∀ s' : State, s'.pc = v30 → s'.status = .Running → s'.sp = b + 336#64 →
      s'.readReg64 (.gpr 19#5) = v19 → s'.readReg64 (.gpr 20#5) = v20 →
      s'.readReg64 (.gpr 21#5) = v21 → s'.readReg64 (.gpr 22#5) = v22 →
      s'.readReg64 (.gpr 23#5) = v23 → s'.readReg64 Reg.fp = v29 →
      (∀ r ∈ [24#5, 25#5, 26#5, 27#5, 28#5], s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        ((out ↦ₛ bs) ∗ ((b + 32#64) ↦ₛ bs) ∗
         ((b + 272#64) ↦₆₄ v29) ∗ ((b + 280#64) ↦₆₄ v35) ∗ ((b + 288#64) ↦₆₄ v30) ∗
         ((b + 296#64) ↦₆₄ v23) ∗ ((b + 304#64) ↦₆₄ v22) ∗ ((b + 312#64) ↦₆₄ v21) ∗
         ((b + 320#64) ↦₆₄ v20) ∗ ((b + 328#64) ↦₆₄ v19) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion out 208 ∗ ((b + 32#64) ↦ₛ bs) ∗
       ((b + 272#64) ↦₆₄ v29) ∗ ((b + 280#64) ↦₆₄ v35) ∗ ((b + 288#64) ↦₆₄ v30) ∗
       ((b + 296#64) ↦₆₄ v23) ∗ ((b + 304#64) ↦₆₄ v22) ∗ ((b + 312#64) ↦₆₄ v21) ∗
       ((b + 320#64) ↦₆₄ v20) ∗ ((b + 328#64) ↦₆₄ v19) ∗ F) post := by
  have hcode := start16_hasCode
  subst hsp
  wp_sym_steps 4
  rw [← hbs]
  refine call_memcpy hmc _ out (s.sp + 32#64) bs (by omega) _ 0x22c1b8#64 target post
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm, hx19]
  · simp [wp_norm]
  · simp [wp_norm, hbs]
  intro sf hpcf hrunf half hspf hcs _
  have hk := KTop.of_calleeSaved hcs
  simp only [wp_norm] at hspf
  wp_sym_steps 6
  obtain ⟨k1, _, k3⟩ := hk
  refine hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals try simp [wp_norm, hrunf]
  · have h24 := k1 24#5 (by decide)
    have h25 := k1 25#5 (by decide)
    have h26 := k1 26#5 (by decide)
    have h27 := k1 27#5 (by decide)
    have h28 := k1 28#5 (by decide)
    simp only [wp_norm] at h24 h25 h26 h27 h28
    exact ⟨h24, h25, h26, h27, h28⟩
  · simp [wp_norm] at k3 ⊢; exact k3

/-! ## The frame -/

/-- `start`'s 336 bytes (saved registers, address buffer, sponge, scratch) over `permute`'s 176. -/
theorem frame_split (sp : BitVec 64) :
    stackFrameAt sp 512 =
      stackFrameAt sp 64 ∗ stackFrameAt (sp - 64#64) 32 ∗ memRegion (sp - 304#64) 208 ∗
        stackFrameAt (sp - 304#64) 32 ∗ stackFrameAt (sp - 336#64) 176 := by
  rw [show (512 : Nat) = 64 + 448 from rfl, stackFrameAt_split sp 64 448,
    show (448 : Nat) = 32 + 416 from rfl, stackFrameAt_split _ 32 416,
    show (416 : Nat) = 208 + 208 from rfl, stackFrameAt_split _ 208 208,
    stackFrameAt_eq_memRegion _ 208,
    show (208 : Nat) = 32 + 176 from rfl, stackFrameAt_split _ 32 176]
  have h1 : sp - BitVec.ofNat 64 64 = sp - 64#64 := rfl
  have h2 : sp - 64#64 - BitVec.ofNat 64 32 - BitVec.ofNat 64 208 = sp - 304#64 := by bv_omega
  have h3 : sp - 304#64 - BitVec.ofNat 64 32 = sp - 336#64 := by bv_omega
  rw [h1, h2, h3]

/-- Four words of a frame. -/
theorem frame32 (a : BitVec 64) :
    stackFrameAt a 32 = ∃∗ ws : List (BitVec 64), ⌜ws.length = 4⌝ ∗ ((a - 32#64) ↦₆₄* ws) :=
  stackFrameAt_eq_exists_pointsToWords64 a 4

/-- Eight words of a frame. -/
theorem frame64 (a : BitVec 64) :
    stackFrameAt a 64 = ∃∗ ws : List (BitVec 64), ⌜ws.length = 8⌝ ∗ ((a - 64#64) ↦₆₄* ws) :=
  stackFrameAt_eq_exists_pointsToWords64 a 8

/-! ## The contract -/

/-- The sponge `start` returns: `absorbL` of the seed and the address bytes, from zero. -/
abbrev result (seed : List (BitVec 8)) (layer : BitVec 32) (tree : BitVec 64)
    (typ kp w2 w3 : BitVec 32) : Sponge.Lanes × Nat :=
  Sponge.absorbL (Sponge.zeroLanes, 0) (seed ++ (toSpec layer tree typ kp w2 w3).bytes)

/-- `hash::start::<16>`: `x0` points to the 208-byte sponge to fill, `x1` to `PK.seed`, `x2` to
the address. -/
def start16Spec : Spec (BitVec 64 × BitVec 64 × BitVec 64 × List (BitVec 8) × BitVec 32 ×
    BitVec 64 × BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) where
  pre := fun (out, src, a, seed, layer, tree, typ, kp, w2, w3) s0 =>
    ⌜s0.readReg64 (.gpr 0#5) = out ∧ s0.readReg64 (.gpr 1#5) = src ∧
      s0.readReg64 (.gpr 2#5) = a ∧ seed.length = 16⌝ ∗
    memRegion out 208 ∗ (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ Tables ∗ rc ∗
    stackFrameAt s0.sp 512
  post := fun (out, src, a, seed, layer, tree, typ, kp, w2, w3) s0 _ =>
    (out ↦₆₄* (result seed layer tree typ kp w2 w3).1) ∗
    ((out + 200#64) ↦₆₄ BitVec.ofNat 64 (result seed layer tree typ kp w2 w3).2) ∗
    (src ↦ₛ seed) ∗ At a layer tree typ kp w2 w3 ∗ Tables ∗ rc ∗ stackFrameAt s0.sp 512

/-- Given the `memset` and `memcpy` contracts. -/
def Start16Ok : Prop :=
  MemsetOk → MemcpyOk → subroutine_ok Harness.Text.textProg 0x22bfb8#64 start16Spec

/-- The zeroed sponge, as lanes and rate position. -/
theorem zero_bytes (p : BitVec 64) :
    (p ↦ₛ List.replicate 208 0#8) = (p ↦₆₄* Sponge.zeroLanes) ∗ ((p + 200#64) ↦₆₄ 0#64) := by
  have h : List.replicate 208 0#8 = unpackL (Sponge.zeroLanes ++ [0#64]) := by decide
  rw [h, ← pointsToWords64_eq_pointsToBytes, pointsToWords64_append]
  simp [Sponge.zeroLanes, pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]

/-- The sponge as the 208 bytes `memcpy` copies. -/
theorem sponge_bytes (p : BitVec 64) (L : Sponge.Lanes) (hL : L.length = 25) (v : BitVec 64) :
    (p ↦₆₄* L) ∗ ((p + 200#64) ↦₆₄ v) = (p ↦ₛ unpackL (L ++ [v])) := by
  rw [← pointsToWords64_eq_pointsToBytes, pointsToWords64_append, hL]
  simp [pointsToWords64_cons, pointsToWords64_nil, sepConj_emp]

end Harness.Shake.Start16
