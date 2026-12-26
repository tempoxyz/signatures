/-
`xmss_pk_from_sig::<32>`'s climb setup (`0x231978`) and climb loop (`0x231b10`): one level of the
XMSS authentication path per pass, `thash_pair` over the node at `sp + 784` and the path block in the
order the index bit gives, the pair's output at `sp + 576` gathered back into the node.
-/
import Harness.Shake.Xpk32Tail
import Harness.Shake.Climb32
import Harness.Shake.Xmss32Node
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start32
open Harness.Shake.Xmss16 (Cells cells_at at_mem sepWP_mem28 atom_weaken TreeTyp)

namespace Harness.Shake.Xpk32

arm64_proof_prelude

theorem bnd_eq (siglen : Nat) (h1 : 2176 ≤ siglen) (h2 : siglen < 2 ^ 32) :
    ((if (2175#64).ult (BitVec.ofNat 64 siglen) = true then BitVec.ofNat 64 siglen else 2175#64) -
      2144#64) >>> 5 = BitVec.ofNat 64 ((siglen - 2144) / 32) := by
  have hu : (2175#64).ult (BitVec.ofNat 64 siglen) = true := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
  rw [if_pos hu]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

set_option maxHeartbeats 16000000 in
/-- `0x231978` to `0x231b10`: initialise the climb loop registers (`x19 = 2`, `x20 = 0`, `x25 = hp`,
`x28 = 1`, `x29 = sp + 576`, `x24 = (siglen - 2144) / 32`, `x23 = sigp + 2144`). -/
theorem xinit (s : State) (sigp : BitVec 64) (hp siglen : Nat) (hhp0 : 0 < hp) (hhp : hp < 2 ^ 32)
    (hsl1 : 2176 ≤ siglen) (hsl : siglen < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231978#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x231b10#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 19#5) = 2#64 → s'.readReg64 (.gpr 20#5) = 0#64 →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 hp → s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (0 + 1) →
      s'.readReg64 (.gpr 29#5) = s.sp + 576#64 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ((siglen - 2144) / 32) →
      s'.readReg64 (.gpr 23#5) = sigp + BitVec.ofNat 64 (2144 + 32 * 0) →
      KeepRegsV [21#5, 22#5, 26#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 20#64) ↦₃₂ BitVec.ofNat 32 hp) ∗ ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
         ((s.sp + 56#64) ↦₆₄ sigp) ∗ TreeTyp ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 20#64) ↦₃₂ BitVec.ofNat 32 hp) ∗ ((s.sp + 24#64) ↦₆₄ BitVec.ofNat 64 siglen) ∗
       ((s.sp + 56#64) ↦₆₄ sigp) ∗ TreeTyp ∗ F) post := by
  have hcode := xpk32_hasCode
  have hne : (BitVec.ofNat 32 hp == 0#32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  simp only [TreeTyp]
  wp_sym_steps 17
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
  · simp only [TreeTyp]
  · simp [wp_norm]
  · simp [wp_norm, hrun]
  · unfold State.spAligned at *; simpa [wp_norm] using hal
  · simp [wp_norm]
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq; simp; omega
  · simp [wp_norm]
  · simp [wp_norm]
  · simp only [wp_norm]; exact bnd_eq siglen hsl1 hsl
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h <;> subst h <;> simp [wp_norm]
    · trivial
    · simp [wp_norm]

set_option maxHeartbeats 32000000 in
/-- `0x231b10` to the `tbnz`: the path bounds check, `ti / 2`, the ADRS for this level at `sp + 368`,
its tree from the slot at `sp + 64` and its layer from `x26`. -/
theorem xhead (s : State) (layer : BitVec 32) (tree o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (j ti c : Nat) (hc0 : 0 < c) (hc : c < 2 ^ 64) (hj : j + 1 < 2 ^ 32) (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231b10#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h19 : s.readReg64 (.gpr 19#5) = 2#64) (h20 : s.readReg64 (.gpr 20#5) = 0#64)
    (h22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ti)
    (h24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 c)
    (h26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 layer)
    (h28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 1))
    (hnext : ∀ s1 : State, s1.pc = (if ti % 2 = 1 then 0x2319bc#64 else 0x231b40#64) →
      s1.status = .Running → s1.spAligned = true → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp + 576#64 → s1.readReg64 (.gpr 2#5) = s.sp + 368#64 →
      s1.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (ti / 2) →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 28#5, 29#5] s s1 →
      SepWP Harness.Text.textProg target s1
        (((s.sp + 64#64) ↦₆₄ tree) ∗
         At (s.sp + 368#64) layer tree 2#32 0#32 (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) ∗
         F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 64#64) ↦₆₄ tree) ∗ Cells (s.sp + 368#64) o0 o1 o2 o3 o4 o5 ∗ F) post := by
  have hcode := xpk32_hasCode
  have hne : (BitVec.ofNat 64 c == 0#64) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  simp only [Cells, BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 12
  rw [Climb16.trunc_ofNat (j + 1) hj, Climb16.lsr1_64 ti hti, Climb16.lsr1_32 ti hti, Climb16.lsb0]
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm]) ?_)
  · rw [← cells_at]; simp only [Cells, BitVec.add_assoc, BitVec.reduceAdd]
  · by_cases h : ti % 2 = 1 <;> simp [wp_norm, h]
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

theorem sub1_eq0 (rem : Nat) (h1 : 0 < rem) (h2 : rem < 2 ^ 64) :
    (BitVec.ofNat 64 rem - 1#64 == 0#64) = decide (rem = 1) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · intro h; subst h; rfl

/-- What the climb tail leaves alone. -/
abbrev KX : List (BitVec 5) := [19#5, 20#5, 21#5, 26#5, 29#5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x2319cc`, after `thash_pair`: the new node gathered from `sp + 576` into `sp + 784`, the
pointers and counters advanced, and the loop branch. -/
theorem xtail (s : State) (out node : List (BitVec 8)) (hout : out.length = 32)
    (hnode : node.length = 32) (q : BitVec 64) (j ti rem c : Nat)
    (hj : j + 2 < 2 ^ 32) (hrem0 : 0 < rem) (hrem : rem < 2 ^ 32) (hc0 : 0 < c) (hc : c < 2 ^ 64)
    (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2319cc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h23 : s.readReg64 (.gpr 23#5) = q)
    (h24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 c)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 rem)
    (h27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (ti / 2))
    (h28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 1))
    (h29 : s.readReg64 (.gpr 29#5) = s.sp + 576#64)
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x231b50#64 else 0x231b10#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 23#5) = q + 32#64 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (c - 1) →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 2) →
      KeepRegsV KX s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 576#64) ↦ₛ out) ∗ ((s.sp + 784#64) ↦ₛ out) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 576#64) ↦ₛ out) ∗ ((s.sp + 784#64) ↦ₛ node) ∗ F) post := by
  have hcode := xpk32_hasCode
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30, c31, rfl⟩ := Climb32.len32 out hout
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21, d22, d23, d24, d25, d26, d27, d28, d29, d30, d31, rfl⟩ := Climb32.len32 node hnode
  rw [Climb32.split32 (s.sp + 784#64), pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
    pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64]
  simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 81
  rw [sub1_eq0 rem hrem0 (by omega), pointsTo64_eq_pointsToBytes (s.sp + 784#64), Climb32.gather_lo,
    pointsTo64_eq_pointsToBytes (s.sp + 792#64), Climb32.gather_lo,
    pointsTo64_eq_pointsToBytes (s.sp + 800#64), Climb32.gather_lo,
    pointsTo64_eq_pointsToBytes (s.sp + 808#64), Climb32.gather_hi]
  refine SepWP.weaken_pre (Entails.of_eq ?_) (hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm]) ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [Climb32.split32 (s.sp + 784#64)]
    simp only [pointsToBytes_cons, pointsToBytes_nil, sepConj_emp, BitVec.add_assoc, BitVec.reduceAdd,
      sepConj_assoc]
  · by_cases h : rem = 1 <;> simp [wp_norm, h]
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq; simp; omega
  · simp [wp_norm]
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq; simp; omega
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq; simp; omega
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq; simp; omega
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KX, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

set_option maxHeartbeats 32000000 in
/-- `0x2319bc` (odd index): `thash_pair` over the path block then the node, then the gather. -/
theorem xodd (hpair : subroutine_ok Harness.Text.textProg 0x231b90#64 ThashPair32.thashPair32Spec)
    (s : State) (seedp q : BitVec 64) (seed node auth : List (BitVec 8))
    (hseed : seed.length = 32) (hnode : node.length = 32) (hauth : auth.length = 32)
    (layer w2 w3 : BitVec 32) (tree : BitVec 64) (j ti rem c : Nat)
    (hj : j + 2 < 2 ^ 32) (hrem0 : 0 < rem) (hrem : rem < 2 ^ 32) (hc0 : 0 < c) (hc : c < 2 ^ 64)
    (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x2319bc#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp + 576#64) (hx2 : s.readReg64 (.gpr 2#5) = s.sp + 368#64)
    (h21 : s.readReg64 (.gpr 21#5) = seedp)
    (h23 : s.readReg64 (.gpr 23#5) = q)
    (h24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 c)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 rem)
    (h27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (ti / 2))
    (h28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 1))
    (h29 : s.readReg64 (.gpr 29#5) = s.sp + 576#64)
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x231b50#64 else 0x231b10#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 23#5) = q + 32#64 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (c - 1) →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 2) →
      KeepRegsV KX s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 576#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ auth ++ node) 32) ∗
         ((s.sp + 784#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ auth ++ node) 32) ∗
         (seedp ↦ₛ seed) ∗ At (s.sp + 368#64) layer tree 2#32 0#32 w2 w3 ∗ (q ↦ₛ auth) ∗ Tables ∗
         rc ∗ stackFrameAt s.sp 1024 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 576#64) 32 ∗ (seedp ↦ₛ seed) ∗ At (s.sp + 368#64) layer tree 2#32 0#32 w2 w3 ∗
       ((s.sp + 784#64) ↦ₛ node) ∗ (q ↦ₛ auth) ∗ Tables ∗ rc ∗
       stackFrameAt s.sp 1024 ∗ F) post := by
  have hcode := xpk32_hasCode
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (Xmss32.call_pair32 hpair _ (s.sp + 576#64) seedp (s.sp + 368#64) q (s.sp + 784#64)
    seed hseed layer tree 2#32 0#32 w2 w3 auth node hauth hnode s.sp F 0x2319cc#64 target post
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx0]) (by simp [wp_norm, h21]) (by simp [wp_norm, hx2])
    (by simp [wp_norm, h23]) (by simp [wp_norm]) ?_)
  · ac_rfl
  intro sf hpcf hrunf half hspf hcsf
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  have hout : (Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ auth ++ node) 32).length = 32 := by
    simp [Spec.shake256_length]
  rw [← hspf]
  refine sepWP_of_pre_eq ?_ (xtail sf _ node hout hnode q j ti rem c hj hrem0 hrem hc0 hc hti
    ((seedp ↦ₛ seed) ∗ At (sf.sp + 368#64) layer tree 2#32 0#32 w2 w3 ∗ (q ↦ₛ auth) ∗ Tables ∗
      rc ∗ stackFrameAt sf.sp 1024 ∗ F)
    target post hpcf hrunf half (by rw [c23, h23]) (by rw [c24, h24]) (by rw [c25, h25])
    (by rw [c27, h27]) (by rw [c28, h28]) (by rw [cfp, h29, hspf]) ?_)
  · ac_rfl
  intro s' hpc' hrun' hal' hsp' e22 e23 e24 e25 e28 hk'
  rw [hspf] at *
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hspf) e22 e23 e24 e25 e28 ?_)
  · ac_rfl
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KX, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h <;> subst h <;> rw [hk'.1 _ (by simp [KX])] <;>
      simp [wp_norm, c19, c20, c21, c26, cfp]
  · rw [hk'.2.2]; simp [wp_norm, cv]

set_option maxHeartbeats 32000000 in
/-- `0x231b40` (even index): `thash_pair` over the node then the path block, then the gather. -/
theorem xeven (hpair : subroutine_ok Harness.Text.textProg 0x231b90#64 ThashPair32.thashPair32Spec)
    (s : State) (seedp q : BitVec 64) (seed node auth : List (BitVec 8))
    (hseed : seed.length = 32) (hnode : node.length = 32) (hauth : auth.length = 32)
    (layer w2 w3 : BitVec 32) (tree : BitVec 64) (j ti rem c : Nat)
    (hj : j + 2 < 2 ^ 32) (hrem0 : 0 < rem) (hrem : rem < 2 ^ 32) (hc0 : 0 < c) (hc : c < 2 ^ 64)
    (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231b40#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp + 576#64) (hx2 : s.readReg64 (.gpr 2#5) = s.sp + 368#64)
    (h21 : s.readReg64 (.gpr 21#5) = seedp)
    (h23 : s.readReg64 (.gpr 23#5) = q)
    (h24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 c)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 rem)
    (h27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (ti / 2))
    (h28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 1))
    (h29 : s.readReg64 (.gpr 29#5) = s.sp + 576#64)
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x231b50#64 else 0x231b10#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 23#5) = q + 32#64 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (c - 1) →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 2) →
      KeepRegsV KX s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 576#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ node ++ auth) 32) ∗
         ((s.sp + 784#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ node ++ auth) 32) ∗
         (seedp ↦ₛ seed) ∗ At (s.sp + 368#64) layer tree 2#32 0#32 w2 w3 ∗ (q ↦ₛ auth) ∗ Tables ∗
         rc ∗ stackFrameAt s.sp 1024 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 576#64) 32 ∗ (seedp ↦ₛ seed) ∗ At (s.sp + 368#64) layer tree 2#32 0#32 w2 w3 ∗
       ((s.sp + 784#64) ↦ₛ node) ∗ (q ↦ₛ auth) ∗ Tables ∗ rc ∗
       stackFrameAt s.sp 1024 ∗ F) post := by
  have hcode := xpk32_hasCode
  wp_sym_steps 5
  refine sepWP_of_pre_eq ?_ (Xmss32.call_pair32 hpair _ (s.sp + 576#64) seedp (s.sp + 368#64) (s.sp + 784#64) q
    seed hseed layer tree 2#32 0#32 w2 w3 node auth hnode hauth s.sp F 0x2319cc#64 target post
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx0]) (by simp [wp_norm, h21]) (by simp [wp_norm, hx2])
    (by simp [wp_norm]) (by simp [wp_norm, h23]) ?_)
  · ac_rfl
  intro sf hpcf hrunf half hspf hcsf
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  have hout : (Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ node ++ auth) 32).length = 32 := by
    simp [Spec.shake256_length]
  rw [← hspf]
  refine sepWP_of_pre_eq ?_ (xtail sf _ node hout hnode q j ti rem c hj hrem0 hrem hc0 hc hti
    ((seedp ↦ₛ seed) ∗ At (sf.sp + 368#64) layer tree 2#32 0#32 w2 w3 ∗ (q ↦ₛ auth) ∗ Tables ∗
      rc ∗ stackFrameAt sf.sp 1024 ∗ F)
    target post hpcf hrunf half (by rw [c23, h23]) (by rw [c24, h24]) (by rw [c25, h25])
    (by rw [c27, h27]) (by rw [c28, h28]) (by rw [cfp, h29, hspf]) ?_)
  · ac_rfl
  intro s' hpc' hrun' hal' hsp' e22 e23 e24 e25 e28 hk'
  rw [hspf] at *
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hspf) e22 e23 e24 e25 e28 ?_)
  · ac_rfl
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KX, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h <;> subst h <;> rw [hk'.1 _ (by simp [KX])] <;>
      simp [wp_norm, c19, c20, c21, c26, cfp]
  · rw [hk'.2.2]; simp [wp_norm, cv]

/-- The climb loop's memory with node `node`. -/
abbrev InvX (sp seedp sigp : BitVec 64) (seed sig : List (BitVec 8)) (tree : BitVec 64)
    (node : List (BitVec 8)) (F : SepProp) : SepProp :=
  ((sp + 64#64) ↦₆₄ tree) ∗ memRegion (sp + 368#64) 28 ∗ memRegion (sp + 576#64) 32 ∗
  ((sp + 784#64) ↦ₛ node) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗
  rc ∗ stackFrameAt sp 1024 ∗ F

/-- The climb loop's fixed registers. -/
structure RegsX (s : State) (sp seedp : BitVec 64) (layer : BitVec 32) : Prop where
  r19 : s.readReg64 (.gpr 19#5) = 2#64
  r20 : s.readReg64 (.gpr 20#5) = 0#64
  r21 : s.readReg64 (.gpr 21#5) = seedp
  r26 : s.readReg64 (.gpr 26#5) = BitVec.setWidth 64 layer
  r29 : s.readReg64 (.gpr 29#5) = sp + 576#64

theorem RegsX.of_keep {s s' : State} {sp seedp : BitVec 64} {layer : BitVec 32}
    (h : RegsX s sp seedp layer)
    (hk : ∀ r ∈ KX, s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) : RegsX s' sp seedp layer where
  r19 := by rw [hk _ (by decide), h.r19]
  r20 := by rw [hk _ (by decide), h.r20]
  r21 := by rw [hk _ (by decide), h.r21]
  r26 := by rw [hk _ (by decide), h.r26]
  r29 := by rw [hk _ (by decide), h.r29]

theorem qstep (sigp : BitVec 64) (j : Nat) (h : 2144 + 32 * (j + 1) < 2 ^ 64) :
    sigp + BitVec.ofNat 64 (2144 + 32 * j) + 32#64 = sigp + BitVec.ofNat 64 (2144 + 32 * (j + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- One climb level at height `j`, `0x231b10` back to itself (or out to `0x231b50`). -/
theorem xstep (hpair : subroutine_ok Harness.Text.textProg 0x231b90#64 ThashPair32.thashPair32Spec)
    (s : State) (seedp sigp : BitVec 64) (seed sig node : List (BitVec 8))
    (hseed : seed.length = 32) (hnode : node.length = 32) (layer : BitVec 32) (tree : BitVec 64)
    (j ti rem c : Nat) (hrem0 : 0 < rem) (hc : rem ≤ c) (hc64 : c < 2 ^ 64)
    (hsig : 2144 + 32 * (j + rem) ≤ sig.length) (hsl : sig.length < 2 ^ 32) (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x231b10#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hR : RegsX s s.sp seedp layer)
    (h22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ti)
    (h23 : s.readReg64 (.gpr 23#5) = (sigp + BitVec.ofNat 64 (2144 + 32 * j)))
    (h24 : s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 c)
    (h25 : s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 rem)
    (h28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 1))
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x231b50#64 else 0x231b10#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp → RegsX s' s.sp seedp layer →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 23#5) = sigp + BitVec.ofNat 64 (2144 + 32 * (j + 1)) →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (c - 1) →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 2) →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (InvX s.sp seedp sigp seed sig tree
          (Climb32.up seed layer tree 2#32 0#32 j ti node (ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32)) F) post) :
    SepWP Harness.Text.textProg target s (InvX s.sp seedp sigp seed sig tree node F) post := by
  have hoff : 2144 + 32 * j + 32 ≤ sig.length := by omega
  have hauth : (ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32).length = 32 :=
    ProofLib.ByteSlice.slice_length sig _ 32 hoff
  have hrem : rem < 2 ^ 32 := by omega
  unfold InvX
  rw [pointsToBytes_focus sigp sig (2144 + 32 * j) 32 hoff]
  wp_reframe [memRegion (s.sp + 368#64) 28]
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  wp_reframe [(s.sp + 64#64) ↦₆₄ tree]
  refine sepWP_of_pre_eq ?_ (xhead s layer tree o0 o1 o2 o3 o4 o5 j ti c (by omega) hc64 (by omega) hti
    (memRegion (s.sp + 576#64) 32 ∗ ((s.sp + 784#64) ↦ₛ node) ∗
     ((sigp + BitVec.ofNat 64 (2144 + 32 * j)) ↦ₛ ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32) ∗
     (sigp ↦ₛ sig.take (2144 + 32 * j)) ∗
     ((sigp + BitVec.ofNat 64 (2144 + 32 * j + 32)) ↦ₛ sig.drop (2144 + 32 * j + 32)) ∗
     (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1024 ∗ F)
    target post hpc hrun hal hR.r19 hR.r20 h22 h24 hR.r26 h28 ?_)
  · simp only [Tables, Cells]; ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 hx0 hx2 hx27 hk1
  have k21 := hk1.1 21#5 (by decide)
  have k23 := hk1.1 23#5 (by decide)
  have k24 := hk1.1 24#5 (by decide)
  have k25 := hk1.1 25#5 (by decide)
  have k28 := hk1.1 28#5 (by decide)
  have k29 := hk1.1 29#5 (by decide)
  have hR1 : RegsX s1 s.sp seedp layer := hR.of_keep fun r hr => hk1.1 r (by
    simp only [KX, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h | h | h | h <;> simp [h])
  rw [← hsp1]
  have fin : ∀ (va vb : List (BitVec 8)), (va ++ vb) =
      (if ti % 2 = 1 then ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32 ++ node
       else node ++ ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32) →
      ∀ s' : State, s'.pc = (if rem = 1 then 0x231b50#64 else 0x231b10#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s1.sp →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 23#5) = (sigp + BitVec.ofNat 64 (2144 + 32 * j)) + 32#64 →
      s'.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (c - 1) →
      s'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 2) →
      KeepRegsV KX s1 s' →
      SepWP Harness.Text.textProg target s'
        (((s1.sp + 576#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32
            (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2))).bytes ++ va ++ vb) 32) ∗
         ((s1.sp + 784#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32
            (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2))).bytes ++ va ++ vb) 32) ∗
         (seedp ↦ₛ seed) ∗
         At (s1.sp + 368#64) layer tree 2#32 0#32 (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) ∗
         ((sigp + BitVec.ofNat 64 (2144 + 32 * j)) ↦ₛ ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32) ∗
         Tables ∗ rc ∗ stackFrameAt s1.sp 1024 ∗
         (((s1.sp + 64#64) ↦₆₄ tree) ∗ (sigp ↦ₛ sig.take (2144 + 32 * j)) ∗
          ((sigp + BitVec.ofNat 64 (2144 + 32 * j + 32)) ↦ₛ sig.drop (2144 + 32 * j + 32)) ∗ F)) post := by
    intro va vb hvv s' hpc' hrun' hal' hsp' e22 e23 e24 e25 e28 hk'
    have hup : Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 (BitVec.ofNat 32 (j + 1))
        (BitVec.ofNat 32 (ti / 2))).bytes ++ va ++ vb) 32 =
        Climb32.up seed layer tree 2#32 0#32 j ti node (ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32) := by
      rw [Climb32.up, List.append_assoc _ va vb, hvv]
    have hul := Climb32.up_length seed layer tree 2#32 0#32 j ti node (ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32)
    rw [hup]
    wp_reframe [(s1.sp + 576#64) ↦ₛ Climb32.up seed layer tree 2#32 0#32 j ti node (ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32)]
    refine atom_weaken (pointsToBytes_entails_memRegion_of_length hul) ?_
    wp_reframe [At (s1.sp + 368#64) layer tree 2#32 0#32 (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2))]
    refine atom_weaken (at_mem _ _ _ _ _ _ _) ?_
    refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hsp1)
      (hR1.of_keep fun r hr => hk'.1 r hr) e22 (by rw [e23, qstep sigp j (by omega)])
      e24 e25 e28 (hk'.2.2.trans hk1.2.2))
    unfold InvX
    rw [hsp1, pointsToBytes_focus sigp sig (2144 + 32 * j) 32 hoff]
    simp only [Tables]; ac_rfl
  by_cases hodd : ti % 2 = 1
  · simp only [hodd, ite_true] at hpc1
    refine sepWP_of_pre_eq ?_ (xodd hpair s1 seedp (sigp + BitVec.ofNat 64 (2144 + 32 * j)) seed node
      (ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32) hseed hnode hauth layer
      (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) tree j ti rem c
      (by omega) hrem0 hrem (by omega) hc64 hti
      (((s1.sp + 64#64) ↦₆₄ tree) ∗ (sigp ↦ₛ sig.take (2144 + 32 * j)) ∗
       ((sigp + BitVec.ofNat 64 (2144 + 32 * j + 32)) ↦ₛ sig.drop (2144 + 32 * j + 32)) ∗ F)
      target post hpc1 hrun1 hal1 (by rw [hx0, hsp1]) (by rw [hx2, hsp1]) (by rw [k21, hR.r21])
      (by rw [k23, h23]) (by rw [k24, h24]) (by rw [k25, h25]) hx27 (by rw [k28, h28])
      (by rw [k29, hR.r29, hsp1]) (fin _ _ (by simp [hodd])))
    rw [hsp1]; simp only [Tables]; ac_rfl
  · simp only [hodd, ite_false] at hpc1
    refine sepWP_of_pre_eq ?_ (xeven hpair s1 seedp (sigp + BitVec.ofNat 64 (2144 + 32 * j)) seed node
      (ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32) hseed hnode hauth layer
      (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) tree j ti rem c
      (by omega) hrem0 hrem (by omega) hc64 hti
      (((s1.sp + 64#64) ↦₆₄ tree) ∗ (sigp ↦ₛ sig.take (2144 + 32 * j)) ∗
       ((sigp + BitVec.ofNat 64 (2144 + 32 * j + 32)) ↦ₛ sig.drop (2144 + 32 * j + 32)) ∗ F)
      target post hpc1 hrun1 hal1 (by rw [hx0, hsp1]) (by rw [hx2, hsp1]) (by rw [k21, hR.r21])
      (by rw [k23, h23]) (by rw [k24, h24]) (by rw [k25, h25]) hx27 (by rw [k28, h28])
      (by rw [k29, hR.r29, hsp1]) (fin _ _ (by simp [hodd])))
    rw [hsp1]; simp only [Tables]; ac_rfl

/-- The climb loop over `n + 1` levels starting at height `j`. -/
theorem xloop (hpair : subroutine_ok Harness.Text.textProg 0x231b90#64 ThashPair32.thashPair32Spec)
    (seedp sigp : BitVec 64) (seed sig : List (BitVec 8)) (hseed : seed.length = 32)
    (layer : BitVec 32) (tree : BitVec 64) (hsl : sig.length < 2 ^ 32) (n : Nat) :
    ∀ (s : State) (j : Nat) (node : List (BitVec 8)) (ti c : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    2144 + 32 * (j + (n + 1)) ≤ sig.length → n + 1 ≤ c → c < 2 ^ 64 →
    node.length = 32 → ti < 2 ^ 32 →
    s.pc = 0x231b10#64 → s.status = .Running → s.spAligned = true →
    RegsX s s.sp seedp layer →
    s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ti →
    s.readReg64 (.gpr 23#5) = (sigp + BitVec.ofNat 64 (2144 + 32 * j)) →
    s.readReg64 (.gpr 24#5) = BitVec.ofNat 64 c →
    s.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (n + 1) →
    s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (j + 1) →
    (∀ s' : State, s'.pc = 0x231b50#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → RegsX s' s.sp seedp layer → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (InvX s.sp seedp sigp seed sig tree
          (Climb32.climbR seed layer tree 2#32 0#32 sig 2144 j (n + 1) node ti).1 F) post) →
    SepWP Harness.Text.textProg target s (InvX s.sp seedp sigp seed sig tree node F) post := by
  induction n with
  | zero =>
    intro s j node ti c F target post hsig hc hc64 hnode hti hpc hrun hal hR h22 h23 h24 h25 h28 hnext
    refine xstep hpair s seedp sigp seed sig node hseed hnode layer tree j ti 1 c (by omega) hc hc64
      hsig hsl hti F target post hpc hrun hal hR h22 h23 h24 h25 h28 ?_
    intro s' hpc' hrun' hal' hsp' hR' _ _ _ _ _ hv'
    simp only [ite_true] at hpc'
    have hc : (Climb32.climbR seed layer tree 2#32 0#32 sig 2144 j 1 node ti).1 =
        Climb32.up seed layer tree 2#32 0#32 j ti node (ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32) := by
      simp [Climb32.climbR, Climb32.climbF]
    rw [← hc]
    exact hnext s' hpc' hrun' hal' hsp' (hsp' ▸ hR') hv'
  | succ n ih =>
    intro s j node ti c F target post hsig hc hc64 hnode hti hpc hrun hal hR h22 h23 h24 h25 h28 hnext
    refine xstep hpair s seedp sigp seed sig node hseed hnode layer tree j ti (n + 2) c (by omega) hc hc64
      hsig hsl hti F target post hpc hrun hal hR h22 h23 h24 h25 h28 ?_
    intro s' hpc' hrun' hal' hsp' hR' e22 e23 e24 e25 e28 hv'
    have hne : ¬ (n + 2 = 1) := by omega
    simp only [hne, ite_false] at hpc'
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub] at e25
    have hdiv : ti / 2 < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hti
    have := ih s' (j + 1)
      (Climb32.up seed layer tree 2#32 0#32 j ti node (ProofLib.ByteSlice.slice sig (2144 + 32 * j) 32))
      (ti / 2) (c - 1) F target post (by omega) (by omega) (by omega)
      (Climb32.up_length _ _ _ _ _ _ _ _ _) hdiv hpc' hrun' hal' (hsp' ▸ hR') e22 e23 e24 e25
      (by rw [e28])
      (fun s2 h1 h2 h3 h4 h5 h6 => by
        rw [hsp']
        have hcr := Climb32.climbR_succ seed layer tree 2#32 0#32 sig 2144 j (n + 1) node ti
        rw [← hcr]
        exact hnext s2 h1 h2 h3 (h4.trans hsp') (hsp' ▸ h5) (h6.trans hv'))
    rwa [hsp'] at this

end Harness.Shake.Xpk32
