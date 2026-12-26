/-
Position-independent pilot: `slh_keygen_internal::<16>`'s blocks (`Kg16Frame`) restated for any
program holding `kg16Words` at any `base`. Branch targets are `base + offset`; the globals are a
parameter `q` (`SK.prf`; `PK.seed` is `q + 16`) tied to `base` by the `adrp`/`add` pair at
`base + 0x10`. The address-free pieces (`Saved6`, `lo4`, `gather_hw`, `saved80`, `keep_cs`) are
`Kg16Frame`'s.
-/
import Harness.Shake.Kg16Frame
open Arm64 ProofLib ProofLib.StdStartup KeccakBin KeccakBin.Round Harness.MemOps Harness.Shake.Xmss16
  Harness.Shake.Start16 Harness.Shake.Kg16

namespace Harness.Shake.Kg16Pi

arm64_proof_prelude

/-- What `adrp xd, #off` at `pc` computes: `pc`'s 4 KiB page plus `off`. -/
def adrpTarget (pc off : BitVec 64) : BitVec 64 := (pc &&& ~~~0xfff#64) + off

/-- The PC-relative immediates of `kg16Words`, as offsets: `bl xmss_node::<16>` reaches
`base + xmssOff`, `bl memcpy` `base + memcpyOff`; `adrp x23` at `base + 0x10` adds `pageOff` to its
page and the `add` after it `globLo`. A relink that changes them changes `kg16Words` and these four
constants (both generated), not the proofs. -/
abbrev xmssOff : BitVec 64 := 0xfc#64
abbrev memcpyOff : BitVec 64 := 0xa670#64
abbrev pageOff : BitVec 64 := 0x100c000#64
abbrev globLo : BitVec 64 := 0x1a#64

/-- `PK.seed` at `q + 16`, as the prologue reads it: eight halfwords. -/
def SeedG (q : BitVec 64) (h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 16) : SepProp :=
  ((q + 16#64) ↦₁₆ h0) ∗ ((q + 18#64) ↦₁₆ h1) ∗ ((q + 20#64) ↦₁₆ h2) ∗ ((q + 22#64) ↦₁₆ h3) ∗
  ((q + 24#64) ↦₁₆ h4) ∗ ((q + 26#64) ↦₁₆ h5) ∗ ((q + 28#64) ↦₁₆ h6) ∗ ((q + 30#64) ↦₁₆ h7)

theorem seedG_eq (q : BitVec 64) (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : BitVec 8) :
    ((q + 16#64) ↦ₛ [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]) =
      SeedG q (b1 ++ b0) (b3 ++ b2) (b5 ++ b4) (b7 ++ b6) (b9 ++ b8) (b11 ++ b10) (b13 ++ b12)
        (b15 ++ b14) := by
  simp only [SeedG, ← pointsToBytes2_eq_pointsTo16, pointsToBytes_cons, pointsToBytes_nil,
    sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]

/-- `call_memcpy` for `memcpy` at any address of any program. -/
theorem call_memcpyG {prog : Program} {mc : BitVec 64} (hmc : subroutine_ok prog mc stdMemcpySpec)
    (s : State) (dst src : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length < 2 ^ 64) (F : SepProp) (ret target : BitVec 64)
    (post : State → SepProp → Prop)
    (hpc : s.pc = mc) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hlr : s.readReg64 .lr = ret) (hx0 : s.readReg64 .x0 = dst) (hx1 : s.readReg64 .x1 = src)
    (hx2 : s.readReg64 .x2 = BitVec.ofNat 64 bs.length)
    (hnext : ∀ sf : State, sf.pc = ret → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf → sf.readReg64 .x0 = dst →
      SepWP prog target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP prog target s (memRegion dst bs.length ∗ (src ↦ₛ bs) ∗ F) post := by
  refine SepWP.call_subroutine_frame hmc (x := (dst, src, bs)) (F := F) hpc hrun hal hlr
    ?_ ?_ ?_ ?_
  · intro R hm
    simp only [stdMemcpySpec]
    rw [sepConj_assoc, satisfies_pure_sepConj]
    exact ⟨⟨hx0, hx1, hx2, hlen⟩, by simpa only [sepConj_assoc] using hm⟩
  · intro R' sf _ h
    simp only [stdMemcpySpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro R' code sf _ h
    simp only [stdMemcpySpec, satisfies_pure_sepConj] at h
    exact h.1
  · intro sf hpc' hrun' hsp' hcs
    have hal' : sf.spAligned = true := by unfold State.spAligned at *; rw [hsp']; exact hal
    simp only [stdMemcpySpec, sepConj_assoc]
    exact SepWP.pure_elim fun ⟨hx0', _⟩ => hnext sf hpc' hrun' hal' hsp' hcs hx0'

section
variable {prog : Program} {base : BitVec 64} (hcode : prog.hasCode base kg16Words)
include hcode

set_option maxHeartbeats 16000000 in
/-- `base` to the call of `xmss_node::<16>`: save, open the 80-byte frame, copy `PK.seed`
to `sp`, `x0 = sp + 16`, `x1 = SK.seed`, `w2 = 0`, `w3 = h'`, `x4 = sp`, `x5 = 0`, `w6 = d - 1`. -/
theorem kpro (q : BitVec 64) (hq : adrpTarget (base + 0x10#64) pageOff + globLo = q) (s : State) (h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 16)
    (w0 w1 w2 w3 w4 w5 v0 v1 : BitVec 64)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = base) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = (base + xmssOff) → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 80#64 → s1.readReg64 .lr = (base + 0x88#64) →
      s1.readReg64 (.gpr 0#5) = s.sp - 64#64 → s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 2#5) →
      (s1.readReg64 (.gpr 2#5)).truncate 32 = 0#32 →
      (s1.readReg64 (.gpr 3#5)).truncate 32 = (s.readReg64 (.gpr 1#5)).truncate 32 →
      s1.readReg64 (.gpr 4#5) = s.sp - 80#64 → s1.readReg64 (.gpr 5#5) = 0#64 →
      (s1.readReg64 (.gpr 6#5)).truncate 32 = (s.readReg64 (.gpr 0#5)).truncate 32 - 1#32 →
      s1.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 4#5) →
      s1.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 3#5) →
      s1.readReg64 (.gpr 21#5) = (q + 16#64) →
      s1.readReg64 (.gpr 22#5) = s.readReg64 (.gpr 2#5) →
      s1.readReg64 (.gpr 23#5) = q → KeepRegsV KP s s1 →
      SepWP prog target s1
        (Saved6 s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 30#5)) ∗
         ((s.sp - 80#64) ↦₆₄ lo4 h0 h1 h2 h3) ∗ ((s.sp - 72#64) ↦₆₄ lo4 h4 h5 h6 h7) ∗
         SeedG q h0 h1 h2 h3 h4 h5 h6 h7 ∗ F) post) :
    SepWP prog target s
      (((s.sp - 48#64) ↦₆₄ w0) ∗ ((s.sp - 40#64) ↦₆₄ w1) ∗ ((s.sp - 32#64) ↦₆₄ w2) ∗
       ((s.sp - 24#64) ↦₆₄ w3) ∗ ((s.sp - 16#64) ↦₆₄ w4) ∗ ((s.sp - 8#64) ↦₆₄ w5) ∗
       ((s.sp - 80#64) ↦₆₄ v0) ∗ ((s.sp - 72#64) ↦₆₄ v1) ∗ SeedG q h0 h1 h2 h3 h4 h5 h6 h7 ∗ F)
      post := by
  simp only [SeedG]
  simp only [adrpTarget, BitVec.reduceNot] at hq
  wp_sym_steps 34
  refine sepWP_of_pre_eq ?_ (hnext _ (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simp only [wp_norm]; exact spAligned_sub _ _ hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · simp only [wp_norm, Saved6, SeedG, lo4, sepConj_assoc]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KP, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

/-- `kpro` from the uninitialised frame. -/
theorem kpro_m (q : BitVec 64) (hq : adrpTarget (base + 0x10#64) pageOff + globLo = q) (s : State) (h0 h1 h2 h3 h4 h5 h6 h7 : BitVec 16)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = base) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s1 : State, s1.pc = (base + xmssOff) → s1.status = .Running → s1.spAligned = true →
      s1.sp = s.sp - 80#64 → s1.readReg64 .lr = (base + 0x88#64) →
      s1.readReg64 (.gpr 0#5) = s.sp - 64#64 → s1.readReg64 (.gpr 1#5) = s.readReg64 (.gpr 2#5) →
      (s1.readReg64 (.gpr 2#5)).truncate 32 = 0#32 →
      (s1.readReg64 (.gpr 3#5)).truncate 32 = (s.readReg64 (.gpr 1#5)).truncate 32 →
      s1.readReg64 (.gpr 4#5) = s.sp - 80#64 → s1.readReg64 (.gpr 5#5) = 0#64 →
      (s1.readReg64 (.gpr 6#5)).truncate 32 = (s.readReg64 (.gpr 0#5)).truncate 32 - 1#32 →
      s1.readReg64 (.gpr 19#5) = s.readReg64 (.gpr 4#5) →
      s1.readReg64 (.gpr 20#5) = s.readReg64 (.gpr 3#5) →
      s1.readReg64 (.gpr 21#5) = (q + 16#64) →
      s1.readReg64 (.gpr 22#5) = s.readReg64 (.gpr 2#5) →
      s1.readReg64 (.gpr 23#5) = q → KeepRegsV KP s s1 →
      SepWP prog target s1
        (Saved6 s.sp (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 21#5))
          (s.readReg64 (.gpr 22#5)) (s.readReg64 (.gpr 23#5)) (s.readReg64 (.gpr 30#5)) ∗
         ((s.sp - 80#64) ↦₆₄ lo4 h0 h1 h2 h3) ∗ ((s.sp - 72#64) ↦₆₄ lo4 h4 h5 h6 h7) ∗
         SeedG q h0 h1 h2 h3 h4 h5 h6 h7 ∗ F) post) :
    SepWP prog target s
      (memRegion (s.sp - 48#64) 8 ∗ memRegion (s.sp - 40#64) 8 ∗ memRegion (s.sp - 32#64) 8 ∗
       memRegion (s.sp - 24#64) 8 ∗ memRegion (s.sp - 16#64) 8 ∗ memRegion (s.sp - 8#64) 8 ∗
       memRegion (s.sp - 80#64) 8 ∗ memRegion (s.sp - 72#64) 8 ∗ SeedG q h0 h1 h2 h3 h4 h5 h6 h7 ∗ F)
      post := by
  rw [memRegion_eight (s.sp - 48#64), memRegion_eight (s.sp - 40#64), memRegion_eight (s.sp - 32#64),
    memRegion_eight (s.sp - 24#64), memRegion_eight (s.sp - 16#64), memRegion_eight (s.sp - 8#64),
    memRegion_eight (s.sp - 80#64), memRegion_eight (s.sp - 72#64)]
  simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine SepWP.exists_elim fun _ => SepWP.exists_elim fun _ => SepWP.exists_elim fun _ =>
    SepWP.exists_elim fun _ => SepWP.exists_elim fun _ => SepWP.exists_elim fun _ =>
    SepWP.exists_elim fun _ => SepWP.exists_elim fun _ => ?_
  exact kpro hcode q hq s h0 h1 h2 h3 h4 h5 h6 h7 _ _ _ _ _ _ _ _ F target post hpc hrun hal hnext

/-- The epilogue at `base + 0xe8`: restore, close the frame, return. -/
theorem kepi (s : State) (x19 x20 x21 x22 x23 x30 : BitVec 64)
    (F : SepProp) (post : State → SepProp → Prop)
    (hpc : s.pc = (base + 0xe8#64)) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = x30 → s'.status = .Running → s'.sp = s.sp + 80#64 →
      s'.readReg64 (.gpr 19#5) = x19 → s'.readReg64 (.gpr 20#5) = x20 →
      s'.readReg64 (.gpr 21#5) = x21 → s'.readReg64 (.gpr 22#5) = x22 →
      s'.readReg64 (.gpr 23#5) = x23 → KeepRegsV KP s s' →
      post s' (Saved6 (s.sp + 80#64) x19 x20 x21 x22 x23 x30 ∗ F)) :
    SepWP prog x30 s (Saved6 (s.sp + 80#64) x19 x20 x21 x22 x23 x30 ∗ F) post := by
  rw [saved80]
  wp_sym_steps 5
  refine SepWP.done (by simp [wp_norm]) (by simp [wp_norm, hrun]) ?_
  refine cast (congrArg (post _) ?_) (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [saved80]; try ac_rfl
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  all_goals try simp [wp_norm]
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KP, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
  · simp [wp_norm]

set_option maxHeartbeats 4000000 in
/-- `base + 0x88`: `memcpy(x0 = x20, x1 = x22, 16)`. -/
theorem cp1 (hmc : subroutine_ok prog (base + memcpyOff) stdMemcpySpec) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 16)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = (base + 0x88#64)) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 20#5) = dst) (hs : s.readReg64 (.gpr 22#5) = src)
    (hnext : ∀ sf : State, sf.pc = (base + 0x98#64) → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP prog target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP prog target s (memRegion dst 16 ∗ (src ↦ₛ bs) ∗ F) post := by
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpyG hmc _ (s.readReg64 (.gpr 20#5)) (s.readReg64 (.gpr 22#5)) bs (by omega) F (base + 0x98#64) target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩

set_option maxHeartbeats 4000000 in
/-- `base + 0x98`: `memcpy(x0 = x20 + 16#64, x1 = x23, 16)`. -/
theorem cp2 (hmc : subroutine_ok prog (base + memcpyOff) stdMemcpySpec) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 16)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = (base + 0x98#64)) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 20#5) + 16#64 = dst) (hs : s.readReg64 (.gpr 23#5) = src)
    (hnext : ∀ sf : State, sf.pc = (base + 0xa8#64) → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP prog target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP prog target s (memRegion dst 16 ∗ (src ↦ₛ bs) ∗ F) post := by
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpyG hmc _ (s.readReg64 (.gpr 20#5) + 16#64) (s.readReg64 (.gpr 23#5)) bs (by omega) F (base + 0xa8#64) target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩

set_option maxHeartbeats 4000000 in
/-- `base + 0xa8`: `memcpy(x0 = x20 + 32#64, x1 = x21, 16)`. -/
theorem cp3 (hmc : subroutine_ok prog (base + memcpyOff) stdMemcpySpec) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 16)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = (base + 0xa8#64)) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 20#5) + 32#64 = dst) (hs : s.readReg64 (.gpr 21#5) = src)
    (hnext : ∀ sf : State, sf.pc = (base + 0xb8#64) → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP prog target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP prog target s (memRegion dst 16 ∗ (src ↦ₛ bs) ∗ F) post := by
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpyG hmc _ (s.readReg64 (.gpr 20#5) + 32#64) (s.readReg64 (.gpr 21#5)) bs (by omega) F (base + 0xb8#64) target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩

set_option maxHeartbeats 4000000 in
/-- `base + 0xb8`: `memcpy(x0 = x20 + 48#64, x1 = s.sp + 16#64, 16)`. -/
theorem cp4 (hmc : subroutine_ok prog (base + memcpyOff) stdMemcpySpec) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 16)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = (base + 0xb8#64)) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 20#5) + 48#64 = dst) (hs : s.sp + 16#64 = src)
    (hnext : ∀ sf : State, sf.pc = (base + 0xc8#64) → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP prog target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP prog target s (memRegion dst 16 ∗ (src ↦ₛ bs) ∗ F) post := by
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpyG hmc _ (s.readReg64 (.gpr 20#5) + 48#64) (s.sp + 16#64) bs (by omega) F (base + 0xc8#64) target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩

set_option maxHeartbeats 4000000 in
/-- `base + 0xc8`: `memcpy(x0 = x19, x1 = x21, 16)`. -/
theorem cp5 (hmc : subroutine_ok prog (base + memcpyOff) stdMemcpySpec) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 16)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = (base + 0xc8#64)) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 19#5) = dst) (hs : s.readReg64 (.gpr 21#5) = src)
    (hnext : ∀ sf : State, sf.pc = (base + 0xd8#64) → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP prog target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP prog target s (memRegion dst 16 ∗ (src ↦ₛ bs) ∗ F) post := by
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpyG hmc _ (s.readReg64 (.gpr 19#5)) (s.readReg64 (.gpr 21#5)) bs (by omega) F (base + 0xd8#64) target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩

set_option maxHeartbeats 4000000 in
/-- `base + 0xd8`: `memcpy(x0 = x19 + 16#64, x1 = s.sp + 16#64, 16)`. -/
theorem cp6 (hmc : subroutine_ok prog (base + memcpyOff) stdMemcpySpec) (s : State) (bs : List (BitVec 8)) (hlen : bs.length = 16)
    (dst src : BitVec 64) (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = (base + 0xd8#64)) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hd : s.readReg64 (.gpr 19#5) + 16#64 = dst) (hs : s.sp + 16#64 = src)
    (hnext : ∀ sf : State, sf.pc = (base + 0xe8#64) → sf.status = .Running → sf.spAligned = true →
      sf.sp = s.sp → CalleeSavedPreserved s sf →
      SepWP prog target sf ((dst ↦ₛ bs) ∗ (src ↦ₛ bs) ∗ F) post) :
    SepWP prog target s (memRegion dst 16 ∗ (src ↦ₛ bs) ∗ F) post := by
  subst hd hs
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (call_memcpyG hmc _ (s.readReg64 (.gpr 19#5) + 16#64) (s.sp + 16#64) bs (by omega) F (base + 0xe8#64) target post
    (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal)
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hlen]) ?_)
  · rw [hlen]
  intro sf hpcf hrunf half hspf hcs _
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcs
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  exact hnext sf hpcf hrunf half hspf ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩

end

end Harness.Shake.Kg16Pi
