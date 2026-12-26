/-
`xmss_pk_from_sig::<24>`'s climb setup (`0x22f2ec`) and climb loop (`0x22f420`): one level of the
XMSS authentication path per pass, `thash_pair` over the node and the path block in the order the
index bit gives.
-/
import Harness.Shake.Xpk24Tail
import Harness.Shake.Climb24
import Harness.Shake.Xmss24Frame
open Arm64 ProofLib KeccakBin KeccakBin.Round Harness.Sponge.Finish Harness.Adrs Harness.MemOps
  Harness.Shake.Start24
open Harness.Shake.Xmss16 (Cells cells_at at_mem sepWP_mem28 atom_weaken TreeTyp)

namespace Harness.Shake.Xpk24

arm64_proof_prelude

set_option maxHeartbeats 16000000 in
/-- `0x22f2ec` to `0x22f420`: initialise the climb loop registers (`x22=hp, x27=1, x21=2, x25=0,
x28=1248, x24=sigp+1224`). -/
theorem xinit (s : State) (sigp : BitVec 64) (hp : Nat) (hhp0 : 0 < hp) (hhp : hp < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22f2ec#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hnext : ∀ s' : State, s'.pc = 0x22f420#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → s'.readReg64 (.gpr 21#5) = 2#64 → s'.readReg64 (.gpr 25#5) = 0#64 →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 hp → s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (0 + 1) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (1224 + 24 * (0 + 1)) →
      s'.readReg64 (.gpr 24#5) = sigp + BitVec.ofNat 64 (1224 + 24 * 0) →
      KeepRegs [19#5, 20#5, 23#5, 26#5] s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 20#64) ↦₃₂ BitVec.ofNat 32 hp) ∗ ((s.sp + 56#64) ↦₆₄ sigp) ∗ TreeTyp ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 20#64) ↦₃₂ BitVec.ofNat 32 hp) ∗ ((s.sp + 56#64) ↦₆₄ sigp) ∗ TreeTyp ∗ F) post := by
  have hcode := xpk24_hasCode
  have hne : (BitVec.ofNat 32 hp == 0#32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]; omega
  simp only [TreeTyp]
  wp_sym_steps 11
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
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
  · simp [wp_norm]
  · refine ⟨fun r hr => ?_, ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]
    · simp [wp_norm]

set_option maxHeartbeats 32000000 in
/-- `0x22f420` to the `tbnz`: the path bounds check, `ti / 2`, the ADRS for this level. -/
theorem xhead (s : State) (layer : BitVec 32) (tree o0 : BitVec 64) (o1 o2 o3 o4 o5 : BitVec 32)
    (j ti B siglen : Nat) (hB : B ≤ siglen) (hsl : siglen < 2 ^ 32) (hj : j + 1 < 2 ^ 32)
    (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22f420#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h19 : s.readReg64 (.gpr 19#5) = tree)
    (h21 : s.readReg64 (.gpr 21#5) = 2#64)
    (h23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 ti)
    (h25 : s.readReg64 (.gpr 25#5) = 0#64)
    (h26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 siglen)
    (h27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (j + 1))
    (h28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 B)
    (hnext : ∀ s1 : State, s1.pc = (if ti % 2 = 1 then 0x22f318#64 else 0x22f454#64) →
      s1.status = .Running → s1.spAligned = true → s1.sp = s.sp →
      s1.readReg64 (.gpr 0#5) = s.sp + 360#64 → s1.readReg64 (.gpr 2#5) = s.sp + 568#64 →
      s1.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (ti / 2) →
      KeepRegsV [19#5, 20#5, 21#5, 22#5, 23#5, 24#5, 25#5, 26#5, 27#5, 28#5] s s1 →
      SepWP Harness.Text.textProg target s1
        (((s.sp + 68#64) ↦₃₂ layer) ∗
         At (s.sp + 568#64) layer tree 2#32 0#32 (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) ∗
         F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 68#64) ↦₃₂ layer) ∗ Cells (s.sp + 568#64) o0 o1 o2 o3 o4 o5 ∗ F) post := by
  have hcode := xpk24_hasCode
  have hlo : (BitVec.ofNat 64 siglen).ult (BitVec.ofNat 64 B) = false := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
  have hlo2 : (BitVec.ofNat 64 B).ule (BitVec.ofNat 64 siglen) = true := by
    simp only [BitVec.ule, BitVec.toNat_ofNat, decide_eq_true_eq]; omega
  simp only [Cells, BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 13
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

theorem sub1_eq0 (rem : Nat) (h1 : 0 < rem) (h2 : rem < 2 ^ 32) :
    (BitVec.ofNat 64 rem - 1#64 == 0#64) = decide (rem = 1) := by
  rw [Bool.eq_iff_iff]
  simp only [beq_iff_eq, decide_eq_true_eq]
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp at this; omega
  · intro h; subst h; rfl

/-- What the climb tail leaves alone. -/
abbrev KX : List (BitVec 5) := [19#5, 20#5, 21#5, 25#5, 26#5]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 64000000 in
/-- `0x22f328`, after `thash_pair`: the new node gathered into `sp + 328`, the pointers and
counters advanced, and the loop branch. -/
theorem xtail (s : State) (out node : List (BitVec 8)) (hout : out.length = 24)
    (hnode : node.length = 24) (q : BitVec 64) (j ti rem B : Nat)
    (hj : j + 2 < 2 ^ 32) (hrem0 : 0 < rem) (hrem : rem < 2 ^ 32) (hB : B + 24 < 2 ^ 64)
    (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22f328#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (h22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 rem)
    (h24 : s.readReg64 (.gpr 24#5) = q)
    (h27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (j + 1))
    (h28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 B)
    (h29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (ti / 2))
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x22f464#64 else 0x22f420#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 24#5) = q + 24#64 →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (j + 2) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (B + 24) →
      KeepRegsV KX s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 360#64) ↦ₛ out) ∗ ((s.sp + 328#64) ↦ₛ out) ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (((s.sp + 360#64) ↦ₛ out) ∗ ((s.sp + 328#64) ↦ₛ node) ∗ F) post := by
  have hcode := xpk24_hasCode
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16, c17, c18, c19,
    c20, c21, c22, c23, rfl⟩ := Climb24.len24 out hout
  obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, d14, d15, d16, d17, d18, d19,
    d20, d21, d22, d23, rfl⟩ := Climb24.len24 node hnode
  rw [Climb24.split24 (s.sp + 328#64), pointsToBytes8_eq_pointsTo64, pointsToBytes8_eq_pointsTo64,
    pointsToBytes8_eq_pointsTo64, bytes24]
  simp only [BitVec.add_assoc, BitVec.reduceAdd]
  wp_sym_steps 62
  have hbeq : (BitVec.ofNat 64 rem == 1#64) = decide (rem = 1) := by
    by_cases h : rem = 1
    · subst h; simp
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_ofNat]
      omega
  rw [hbeq, pointsTo64_eq_pointsToBytes (s.sp + 328#64), Climb24.gather_lo,
    pointsTo64_eq_pointsToBytes (s.sp + 336#64), Climb24.gather_lo,
    pointsTo64_eq_pointsToBytes (s.sp + 344#64), Climb24.gather_hi]
  refine sepWP_of_pre_eq ?_ (hnext _ ?_ (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm]) ?_ ?_ ?_ ?_ ?_ ?_)
  · rw [Climb24.split24 (s.sp + 328#64), bytes24]
    simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]
  · by_cases h : rem = 1 <;> simp [wp_norm, h]
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  · simp [wp_norm]
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  · simp only [wp_norm]; apply BitVec.eq_of_toNat_eq; simp <;> omega
  · refine ⟨fun r hr => ?_, trivial, ?_⟩
    · simp only [KX, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h <;> subst h <;> simp [wp_norm]
    · simp [wp_norm]

set_option maxHeartbeats 32000000 in
/-- `0x22f318` (odd index): `thash_pair` over the path block then the node, then the gather. -/
theorem xodd (hpair : subroutine_ok Harness.Text.textProg 0x22f4a4#64 ThashPair24.thashPair24Spec)
    (s : State) (seedp q : BitVec 64) (seed node auth : List (BitVec 8))
    (hseed : seed.length = 24) (hnode : node.length = 24) (hauth : auth.length = 24)
    (layer w2 w3 : BitVec 32) (tree : BitVec 64) (j ti rem B : Nat)
    (hj : j + 2 < 2 ^ 32) (hrem0 : 0 < rem) (hrem : rem < 2 ^ 32) (hB : B + 24 < 2 ^ 64)
    (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22f318#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp + 360#64) (hx2 : s.readReg64 (.gpr 2#5) = s.sp + 568#64)
    (h20 : s.readReg64 (.gpr 20#5) = seedp)
    (h22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 rem)
    (h24 : s.readReg64 (.gpr 24#5) = q)
    (h27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (j + 1))
    (h28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 B)
    (h29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (ti / 2))
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x22f464#64 else 0x22f420#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 24#5) = q + 24#64 →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (j + 2) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (B + 24) →
      KeepRegsV KX s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 360#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ auth ++ node) 24) ∗
         ((s.sp + 328#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ auth ++ node) 24) ∗
         (seedp ↦ₛ seed) ∗ At (s.sp + 568#64) layer tree 2#32 0#32 w2 w3 ∗ (q ↦ₛ auth) ∗ Tables ∗
         rc ∗ stackFrameAt s.sp 1024 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 360#64) 24 ∗ (seedp ↦ₛ seed) ∗ At (s.sp + 568#64) layer tree 2#32 0#32 w2 w3 ∗
       ((s.sp + 328#64) ↦ₛ node) ∗ (q ↦ₛ auth) ∗ Tables ∗ rc ∗
       stackFrameAt s.sp 1024 ∗ F) post := by
  have hcode := xpk24_hasCode
  wp_sym_steps 4
  refine sepWP_of_pre_eq ?_ (Xmss24.call_pair24 hpair _ (s.sp + 360#64) seedp (s.sp + 568#64) q (s.sp + 328#64)
    seed hseed layer tree 2#32 0#32 w2 w3 auth node hauth hnode s.sp F 0x22f328#64 target post
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx0]) (by simp [wp_norm, h20]) (by simp [wp_norm, hx2])
    (by simp [wp_norm, h24]) (by simp [wp_norm]) ?_)
  · ac_rfl
  intro sf hpcf hrunf half hspf hcsf
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  have hout : (Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ auth ++ node) 24).length = 24 := by
    simp [Spec.shake256_length]
  rw [← hspf]
  refine sepWP_of_pre_eq ?_ (xtail sf _ node hout hnode q j ti rem B hj hrem0 hrem hB hti
    ((seedp ↦ₛ seed) ∗ At (sf.sp + 568#64) layer tree 2#32 0#32 w2 w3 ∗ (q ↦ₛ auth) ∗ Tables ∗
      rc ∗ stackFrameAt sf.sp 1024 ∗ F)
    target post hpcf hrunf half (by rw [c22, h22]) (by rw [c24, h24]) (by rw [c27, h27])
    (by rw [c28, h28]) (by rw [cfp, h29]) ?_)
  · ac_rfl
  intro s' hpc' hrun' hal' hsp' e22 e23 e24 e27 e28 hk'
  rw [hspf] at *
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hspf) e22 e23 e24 e27 e28 ?_)
  · ac_rfl
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KX, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h <;> subst h <;> rw [hk'.1 _ (by simp [KX])] <;>
      simp [wp_norm, c19, c20, c21, c25, c26]
  · rw [hk'.2.2]; simp [wp_norm, cv]

set_option maxHeartbeats 32000000 in
/-- `0x22f454` (even index): `thash_pair` over the node then the path block, then the gather. -/
theorem xeven (hpair : subroutine_ok Harness.Text.textProg 0x22f4a4#64 ThashPair24.thashPair24Spec)
    (s : State) (seedp q : BitVec 64) (seed node auth : List (BitVec 8))
    (hseed : seed.length = 24) (hnode : node.length = 24) (hauth : auth.length = 24)
    (layer w2 w3 : BitVec 32) (tree : BitVec 64) (j ti rem B : Nat)
    (hj : j + 2 < 2 ^ 32) (hrem0 : 0 < rem) (hrem : rem < 2 ^ 32) (hB : B + 24 < 2 ^ 64)
    (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22f454#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hx0 : s.readReg64 (.gpr 0#5) = s.sp + 360#64) (hx2 : s.readReg64 (.gpr 2#5) = s.sp + 568#64)
    (h20 : s.readReg64 (.gpr 20#5) = seedp)
    (h22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 rem)
    (h24 : s.readReg64 (.gpr 24#5) = q)
    (h27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (j + 1))
    (h28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 B)
    (h29 : s.readReg64 (.gpr 29#5) = BitVec.ofNat 64 (ti / 2))
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x22f464#64 else 0x22f420#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 24#5) = q + 24#64 →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (j + 2) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (B + 24) →
      KeepRegsV KX s s' →
      SepWP Harness.Text.textProg target s'
        (((s.sp + 360#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ node ++ auth) 24) ∗
         ((s.sp + 328#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ node ++ auth) 24) ∗
         (seedp ↦ₛ seed) ∗ At (s.sp + 568#64) layer tree 2#32 0#32 w2 w3 ∗ (q ↦ₛ auth) ∗ Tables ∗
         rc ∗ stackFrameAt s.sp 1024 ∗ F) post) :
    SepWP Harness.Text.textProg target s
      (memRegion (s.sp + 360#64) 24 ∗ (seedp ↦ₛ seed) ∗ At (s.sp + 568#64) layer tree 2#32 0#32 w2 w3 ∗
       ((s.sp + 328#64) ↦ₛ node) ∗ (q ↦ₛ auth) ∗ Tables ∗ rc ∗
       stackFrameAt s.sp 1024 ∗ F) post := by
  have hcode := xpk24_hasCode
  wp_sym_steps 5
  refine sepWP_of_pre_eq ?_ (Xmss24.call_pair24 hpair _ (s.sp + 360#64) seedp (s.sp + 568#64) (s.sp + 328#64) q
    seed hseed layer tree 2#32 0#32 w2 w3 node auth hnode hauth s.sp F 0x22f328#64 target post
    (by simp [wp_norm]) (by simp [wp_norm]) (by simp [wp_norm, hrun])
    (by unfold State.spAligned at *; simpa [wp_norm] using hal) (by simp [wp_norm])
    (by simp [wp_norm, hx0]) (by simp [wp_norm, h20]) (by simp [wp_norm, hx2])
    (by simp [wp_norm]) (by simp [wp_norm, h24]) ?_)
  · ac_rfl
  intro sf hpcf hrunf half hspf hcsf
  obtain ⟨c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, cfp, cv⟩ := hcsf
  simp only [wp_norm] at hspf c19 c20 c21 c22 c23 c24 c25 c26 c27 c28 cfp cv
  have hout : (Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 w2 w3).bytes ++ node ++ auth) 24).length = 24 := by
    simp [Spec.shake256_length]
  rw [← hspf]
  refine sepWP_of_pre_eq ?_ (xtail sf _ node hout hnode q j ti rem B hj hrem0 hrem hB hti
    ((seedp ↦ₛ seed) ∗ At (sf.sp + 568#64) layer tree 2#32 0#32 w2 w3 ∗ (q ↦ₛ auth) ∗ Tables ∗
      rc ∗ stackFrameAt sf.sp 1024 ∗ F)
    target post hpcf hrunf half (by rw [c22, h22]) (by rw [c24, h24]) (by rw [c27, h27])
    (by rw [c28, h28]) (by rw [cfp, h29]) ?_)
  · ac_rfl
  intro s' hpc' hrun' hal' hsp' e22 e23 e24 e27 e28 hk'
  rw [hspf] at *
  refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hspf) e22 e23 e24 e27 e28 ?_)
  · ac_rfl
  refine ⟨fun r hr => ?_, trivial, ?_⟩
  · simp only [KX, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with h | h | h | h | h <;> subst h <;> rw [hk'.1 _ (by simp [KX])] <;>
      simp [wp_norm, c19, c20, c21, c25, c26]
  · rw [hk'.2.2]; simp [wp_norm, cv]

/-- The climb loop's memory with node `node`. -/
abbrev InvX (sp seedp sigp : BitVec 64) (layer : BitVec 32) (seed sig : List (BitVec 8))
    (node : List (BitVec 8)) (F : SepProp) : SepProp :=
  memRegion (sp + 568#64) 28 ∗ memRegion (sp + 360#64) 24 ∗
  ((sp + 328#64) ↦ₛ node) ∗ ((sp + 68#64) ↦₃₂ layer) ∗ (sigp ↦ₛ sig) ∗ (seedp ↦ₛ seed) ∗ Tables ∗
  rc ∗ stackFrameAt sp 1024 ∗ F

/-- The climb loop's fixed registers. -/
structure RegsX (s : State) (seedp tree : BitVec 64) (siglen : Nat) : Prop where
  r19 : s.readReg64 (.gpr 19#5) = tree
  r20 : s.readReg64 (.gpr 20#5) = seedp
  r21 : s.readReg64 (.gpr 21#5) = 2#64
  r25 : s.readReg64 (.gpr 25#5) = 0#64
  r26 : s.readReg64 (.gpr 26#5) = BitVec.ofNat 64 siglen

theorem RegsX.of_keep {s s' : State} {seedp tree : BitVec 64} {siglen : Nat}
    (h : RegsX s seedp tree siglen)
    (hk : ∀ r ∈ KX, s'.readReg64 (.gpr r) = s.readReg64 (.gpr r)) : RegsX s' seedp tree siglen where
  r19 := by rw [hk _ (by decide), h.r19]
  r20 := by rw [hk _ (by decide), h.r20]
  r21 := by rw [hk _ (by decide), h.r21]
  r25 := by rw [hk _ (by decide), h.r25]
  r26 := by rw [hk _ (by decide), h.r26]

theorem qstep (sigp : BitVec 64) (j : Nat) (h : 1224 + 24 * (j + 1) < 2 ^ 64) :
    sigp + BitVec.ofNat 64 (1224 + 24 * j) + 24#64 = sigp + BitVec.ofNat 64 (1224 + 24 * (j + 1)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 64000000 in
/-- One climb level at height `j`, `0x22f420` back to itself (or out to `0x22f464`). -/
theorem xstep (hpair : subroutine_ok Harness.Text.textProg 0x22f4a4#64 ThashPair24.thashPair24Spec)
    (s : State) (seedp sigp : BitVec 64) (seed sig node : List (BitVec 8))
    (hseed : seed.length = 24) (hnode : node.length = 24) (layer : BitVec 32) (tree : BitVec 64)
    (j ti rem : Nat) (hrem0 : 0 < rem)
    (hsig : 1224 + 24 * (j + rem) ≤ sig.length) (hsl : sig.length < 2 ^ 32) (hti : ti < 2 ^ 32)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop)
    (hpc : s.pc = 0x22f420#64) (hrun : s.status = .Running) (hal : s.spAligned = true)
    (hR : RegsX s seedp tree sig.length)
    (h22 : s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 rem)
    (h23 : s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 ti)
    (h24 : s.readReg64 (.gpr 24#5) = sigp + BitVec.ofNat 64 (1224 + 24 * j))
    (h27 : s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (j + 1))
    (h28 : s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (1224 + 24 * (j + 1)))
    (hnext : ∀ s' : State, s'.pc = (if rem = 1 then 0x22f464#64 else 0x22f420#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s.sp → RegsX s' seedp tree sig.length →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 24#5) = sigp + BitVec.ofNat 64 (1224 + 24 * (j + 1)) →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (j + 2) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (1224 + 24 * (j + 2)) →
      calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (InvX s.sp seedp sigp layer seed sig
          (Climb24.up seed layer tree 2#32 0#32 j ti node (ProofLib.ByteSlice.slice sig (1224 + 24 * j) 24))
          F) post) :
    SepWP Harness.Text.textProg target s (InvX s.sp seedp sigp layer seed sig node F) post := by
  have hoff : 1224 + 24 * j + 24 ≤ sig.length := by omega
  have hauth : (ProofLib.ByteSlice.slice sig (1224 + 24 * j) 24).length = 24 :=
    ProofLib.ByteSlice.slice_length sig _ 24 hoff
  have hrem : rem < 2 ^ 32 := by omega
  unfold InvX
  rw [pointsToBytes_focus sigp sig (1224 + 24 * j) 24 hoff]
  wp_reframe [memRegion (s.sp + 568#64) 28]
  refine sepWP_mem28 fun o0 o1 o2 o3 o4 o5 => ?_
  wp_reframe [(s.sp + 68#64) ↦₃₂ layer]
  refine sepWP_of_pre_eq ?_ (xhead s layer tree o0 o1 o2 o3 o4 o5 j ti (1224 + 24 * (j + 1)) sig.length
    (by omega) hsl (by omega) hti
    (memRegion (s.sp + 360#64) 24 ∗ ((s.sp + 328#64) ↦ₛ node) ∗
     ((sigp + BitVec.ofNat 64 (1224 + 24 * j)) ↦ₛ ProofLib.ByteSlice.slice sig (1224 + 24 * j) 24) ∗
     (sigp ↦ₛ sig.take (1224 + 24 * j)) ∗
     ((sigp + BitVec.ofNat 64 (1224 + 24 * j + 24)) ↦ₛ sig.drop (1224 + 24 * j + 24)) ∗
     (seedp ↦ₛ seed) ∗ Tables ∗ rc ∗ stackFrameAt s.sp 1024 ∗ F)
    target post hpc hrun hal hR.r19 hR.r21 h23 hR.r25 hR.r26 h27 h28 ?_)
  · simp only [Tables, Cells]; ac_rfl
  intro s1 hpc1 hrun1 hal1 hsp1 hx0 hx2 hx29 hk1
  have k20 := hk1.1 20#5 (by decide)
  have k22 := hk1.1 22#5 (by decide)
  have k24 := hk1.1 24#5 (by decide)
  have k27 := hk1.1 27#5 (by decide)
  have k28 := hk1.1 28#5 (by decide)
  have hR1 : RegsX s1 seedp tree sig.length := hR.of_keep fun r hr => hk1.1 r (by
    simp only [KX, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with h | h | h | h | h <;> simp [h])
  rw [← hsp1]
  have fin : ∀ (va vb : List (BitVec 8)), (va ++ vb) =
      (if ti % 2 = 1 then ProofLib.ByteSlice.slice sig (1224 + 24 * j) 24 ++ node
       else node ++ ProofLib.ByteSlice.slice sig (1224 + 24 * j) 24) →
      ∀ s' : State, s'.pc = (if rem = 1 then 0x22f464#64 else 0x22f420#64) →
      s'.status = .Running → s'.spAligned = true → s'.sp = s1.sp →
      s'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (rem - 1) →
      s'.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (ti / 2) →
      s'.readReg64 (.gpr 24#5) = sigp + BitVec.ofNat 64 (1224 + 24 * j) + 24#64 →
      s'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (j + 2) →
      s'.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (1224 + 24 * (j + 1) + 24) →
      KeepRegsV KX s1 s' →
      SepWP Harness.Text.textProg target s'
        (((s1.sp + 360#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32
            (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2))).bytes ++ va ++ vb) 24) ∗
         ((s1.sp + 328#64) ↦ₛ Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32
            (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2))).bytes ++ va ++ vb) 24) ∗
         (seedp ↦ₛ seed) ∗
         At (s1.sp + 568#64) layer tree 2#32 0#32 (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) ∗
         ((sigp + BitVec.ofNat 64 (1224 + 24 * j)) ↦ₛ ProofLib.ByteSlice.slice sig (1224 + 24 * j) 24) ∗
         Tables ∗ rc ∗ stackFrameAt s1.sp 1024 ∗
         (((s1.sp + 68#64) ↦₃₂ layer) ∗ (sigp ↦ₛ sig.take (1224 + 24 * j)) ∗
          ((sigp + BitVec.ofNat 64 (1224 + 24 * j + 24)) ↦ₛ sig.drop (1224 + 24 * j + 24)) ∗ F)) post := by
    intro va vb hvv s' hpc' hrun' hal' hsp' e22 e23 e24 e27 e28 hk'
    have hup : Spec.shake256 (seed ++ (toSpec layer tree 2#32 0#32 (BitVec.ofNat 32 (j + 1))
        (BitVec.ofNat 32 (ti / 2))).bytes ++ va ++ vb) 24 =
        Climb24.up seed layer tree 2#32 0#32 j ti node (ProofLib.ByteSlice.slice sig (1224 + 24 * j) 24) := by
      rw [Climb24.up, List.append_assoc _ va vb, hvv]
    have hul := Climb24.up_length seed layer tree 2#32 0#32 j ti node
      (ProofLib.ByteSlice.slice sig (1224 + 24 * j) 24)
    rw [hup]
    wp_reframe [(s1.sp + 360#64) ↦ₛ Climb24.up seed layer tree 2#32 0#32 j ti node
      (ProofLib.ByteSlice.slice sig (1224 + 24 * j) 24)]
    refine atom_weaken (pointsToBytes_entails_memRegion_of_length hul) ?_
    wp_reframe [At (s1.sp + 568#64) layer tree 2#32 0#32 (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2))]
    refine atom_weaken (at_mem _ _ _ _ _ _ _) ?_
    refine sepWP_of_pre_eq ?_ (hnext s' hpc' hrun' hal' (hsp'.trans hsp1)
      (hR1.of_keep fun r hr => hk'.1 r hr) e22 e23 (by rw [e24, qstep sigp j (by omega)])
      e27 (by rw [e28]; congr 1) (hk'.2.2.trans hk1.2.2))
    unfold InvX
    rw [hsp1, pointsToBytes_focus sigp sig (1224 + 24 * j) 24 hoff]
    simp only [Tables]; ac_rfl
  by_cases hodd : ti % 2 = 1
  · simp only [hodd, ite_true] at hpc1
    refine sepWP_of_pre_eq ?_ (xodd hpair s1 seedp (sigp + BitVec.ofNat 64 (1224 + 24 * j)) seed node
      (ProofLib.ByteSlice.slice sig (1224 + 24 * j) 24) hseed hnode hauth layer
      (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) tree j ti rem (1224 + 24 * (j + 1))
      (by omega) hrem0 hrem (by omega) hti
      (((s1.sp + 68#64) ↦₃₂ layer) ∗ (sigp ↦ₛ sig.take (1224 + 24 * j)) ∗
       ((sigp + BitVec.ofNat 64 (1224 + 24 * j + 24)) ↦ₛ sig.drop (1224 + 24 * j + 24)) ∗ F)
      target post hpc1 hrun1 hal1 (by rw [hx0, hsp1]) (by rw [hx2, hsp1]) (by rw [k20, hR.r20])
      (by rw [k22, h22]) (by rw [k24, h24]) (by rw [k27, h27]) (by rw [k28, h28]) hx29
      (fin _ _ (by simp [hodd])))
    rw [hsp1]; simp only [Tables]; ac_rfl
  · simp only [hodd, ite_false] at hpc1
    refine sepWP_of_pre_eq ?_ (xeven hpair s1 seedp (sigp + BitVec.ofNat 64 (1224 + 24 * j)) seed node
      (ProofLib.ByteSlice.slice sig (1224 + 24 * j) 24) hseed hnode hauth layer
      (BitVec.ofNat 32 (j + 1)) (BitVec.ofNat 32 (ti / 2)) tree j ti rem (1224 + 24 * (j + 1))
      (by omega) hrem0 hrem (by omega) hti
      (((s1.sp + 68#64) ↦₃₂ layer) ∗ (sigp ↦ₛ sig.take (1224 + 24 * j)) ∗
       ((sigp + BitVec.ofNat 64 (1224 + 24 * j + 24)) ↦ₛ sig.drop (1224 + 24 * j + 24)) ∗ F)
      target post hpc1 hrun1 hal1 (by rw [hx0, hsp1]) (by rw [hx2, hsp1]) (by rw [k20, hR.r20])
      (by rw [k22, h22]) (by rw [k24, h24]) (by rw [k27, h27]) (by rw [k28, h28]) hx29
      (fin _ _ (by simp [hodd])))
    rw [hsp1]; simp only [Tables]; ac_rfl

/-- The climb loop over `n + 1` levels starting at height `j`. -/
theorem xloop (hpair : subroutine_ok Harness.Text.textProg 0x22f4a4#64 ThashPair24.thashPair24Spec)
    (seedp sigp : BitVec 64) (seed sig : List (BitVec 8)) (hseed : seed.length = 24)
    (layer : BitVec 32) (tree : BitVec 64) (hsl : sig.length < 2 ^ 32) (n : Nat) :
    ∀ (s : State) (j : Nat) (node : List (BitVec 8)) (ti : Nat)
    (F : SepProp) (target : BitVec 64) (post : State → SepProp → Prop),
    1224 + 24 * (j + (n + 1)) ≤ sig.length →
    node.length = 24 → ti < 2 ^ 32 →
    s.pc = 0x22f420#64 → s.status = .Running → s.spAligned = true →
    RegsX s seedp tree sig.length →
    s.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (n + 1) →
    s.readReg64 (.gpr 23#5) = BitVec.ofNat 64 ti →
    s.readReg64 (.gpr 24#5) = sigp + BitVec.ofNat 64 (1224 + 24 * j) →
    s.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (j + 1) →
    s.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (1224 + 24 * (j + 1)) →
    (∀ s' : State, s'.pc = 0x22f464#64 → s'.status = .Running → s'.spAligned = true →
      s'.sp = s.sp → RegsX s' seedp tree sig.length → calleeSavedVRegs s' = calleeSavedVRegs s →
      SepWP Harness.Text.textProg target s'
        (InvX s.sp seedp sigp layer seed sig
          (Climb24.climbR seed layer tree 2#32 0#32 sig 1224 j (n + 1) node ti).1 F) post) →
    SepWP Harness.Text.textProg target s (InvX s.sp seedp sigp layer seed sig node F) post := by
  induction n with
  | zero =>
    intro s j node ti F target post hsig hnode hti hpc hrun hal hR h22 h23 h24 h27 h28 hnext
    refine xstep hpair s seedp sigp seed sig node hseed hnode layer tree j ti 1 (by omega)
      hsig hsl hti F target post hpc hrun hal hR h22 h23 h24 h27 h28 ?_
    intro s' hpc' hrun' hal' hsp' hR' _ _ _ _ _ hv'
    simp only [ite_true] at hpc'
    have hc : (Climb24.climbR seed layer tree 2#32 0#32 sig 1224 j 1 node ti).1 =
        Climb24.up seed layer tree 2#32 0#32 j ti node (ProofLib.ByteSlice.slice sig (1224 + 24 * j) 24) := by
      simp [Climb24.climbR, Climb24.climbF]
    rw [← hc]
    exact hnext s' hpc' hrun' hal' hsp' hR' hv'
  | succ n ih =>
    intro s j node ti F target post hsig hnode hti hpc hrun hal hR h22 h23 h24 h27 h28 hnext
    refine xstep hpair s seedp sigp seed sig node hseed hnode layer tree j ti (n + 2) (by omega)
      hsig hsl hti F target post hpc hrun hal hR h22 h23 h24 h27 h28 ?_
    intro s' hpc' hrun' hal' hsp' hR' e22 e23 e24 e27 e28 hv'
    have hne : ¬ (n + 2 = 1) := by omega
    simp only [hne, ite_false] at hpc'
    have hsub : n + 2 - 1 = n + 1 := by omega
    rw [hsub] at e22
    have hdiv : ti / 2 < 2 ^ 32 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hti
    have := ih s' (j + 1)
      (Climb24.up seed layer tree 2#32 0#32 j ti node (ProofLib.ByteSlice.slice sig (1224 + 24 * j) 24))
      (ti / 2) F target post (by omega)
      (Climb24.up_length _ _ _ _ _ _ _ _ _) hdiv hpc' hrun' hal' hR' e22 e23 e24 e27
      (by rw [e28])
      (fun s2 h1 h2 h3 h4 h5 h6 => by
        rw [hsp']
        have hcr := Climb24.climbR_succ seed layer tree 2#32 0#32 sig 1224 j (n + 1) node ti
        rw [← hcr]
        exact hnext s2 h1 h2 h3 (h4.trans hsp') h5 (h6.trans hv'))
    rwa [hsp'] at this

end Harness.Shake.Xpk24
